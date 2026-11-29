/*
 * TLS 1.3 over caller-supplied bytes, for S7CommPlus: the PLC carries TLS records as the
 * payload of COTP data units after InitSSL, so the TLS engine must not own the socket.
 * OpenSSL runs with two memory BIOs: the caller feeds the records it received and drains
 * the records to send. Certificate checking is left to the caller (it pins the PLC
 * certificate's SHA-256 fingerprint), so OpenSSL does not verify a chain here.
 */
#include <lean/lean.h>
#include <openssl/ssl.h>
#include <openssl/err.h>
#include <openssl/x509.h>
#include <string.h>

typedef struct {
  SSL_CTX *ctx;
  SSL *ssl;
  BIO *in;  /* records received from the PLC */
  BIO *out; /* records to send to the PLC */
} s7tls;

static void s7tls_finalize(void *p) {
  s7tls *t = (s7tls *)p;
  if (t->ssl) SSL_free(t->ssl); /* frees both BIOs */
  if (t->ctx) SSL_CTX_free(t->ctx);
  free(t);
}

static void s7tls_foreach(void *p, b_lean_obj_arg f) { (void)p; (void)f; }

static lean_external_class *s7tls_class = NULL;

static lean_external_class *get_class(void) {
  if (s7tls_class == NULL) s7tls_class = lean_register_external_class(s7tls_finalize, s7tls_foreach);
  return s7tls_class;
}

static s7tls *unbox(b_lean_obj_arg o) { return (s7tls *)lean_get_external_data(o); }

static lean_obj_res io_error(const char *what) {
  char buf[512];
  unsigned long code = ERR_get_error();
  if (code != 0) {
    char reason[256];
    ERR_error_string_n(code, reason, sizeof reason);
    snprintf(buf, sizeof buf, "%s: %s", what, reason);
  } else {
    snprintf(buf, sizeof buf, "%s", what);
  }
  ERR_clear_error();
  return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(buf)));
}

static lean_obj_res mk_bytes(const unsigned char *data, size_t n) {
  lean_object *arr = lean_alloc_sarray(1, n, n);
  if (n > 0) memcpy(lean_sarray_cptr(arr), data, n);
  return arr;
}

/* A new TLS 1.3 client engine, before its handshake. `server_name` may be empty. */
LEAN_EXPORT lean_obj_res s7tls_new(b_lean_obj_arg server_name, lean_obj_arg w) {
  (void)w;
  s7tls *t = calloc(1, sizeof(s7tls));
  if (t == NULL) return io_error("TLS: out of memory");
  t->ctx = SSL_CTX_new(TLS_client_method());
  if (t->ctx == NULL) { free(t); return io_error("TLS: SSL_CTX_new"); }
  SSL_CTX_set_min_proto_version(t->ctx, TLS1_3_VERSION);
  SSL_CTX_set_verify(t->ctx, SSL_VERIFY_NONE, NULL);
  t->ssl = SSL_new(t->ctx);
  if (t->ssl == NULL) { SSL_CTX_free(t->ctx); free(t); return io_error("TLS: SSL_new"); }
  t->in = BIO_new(BIO_s_mem());
  t->out = BIO_new(BIO_s_mem());
  if (t->in == NULL || t->out == NULL) { s7tls_finalize(t); return io_error("TLS: BIO_new"); }
  BIO_set_mem_eof_return(t->in, -1); /* an empty input BIO means "wait", not end of stream */
  SSL_set_bio(t->ssl, t->in, t->out);
  SSL_set_connect_state(t->ssl);
  const char *name = lean_string_cstr(server_name);
  if (name[0] != '\0') SSL_set_tlsext_host_name(t->ssl, name);
  return lean_io_result_mk_ok(lean_alloc_external(get_class(), t));
}

/* Run the handshake as far as the input allows: 0 = done, 1 = needs more input. */
LEAN_EXPORT lean_obj_res s7tls_handshake(b_lean_obj_arg o, lean_obj_arg w) {
  (void)w;
  s7tls *t = unbox(o);
  int r = SSL_do_handshake(t->ssl);
  if (r == 1) return lean_io_result_mk_ok(lean_box(0));
  int e = SSL_get_error(t->ssl, r);
  if (e == SSL_ERROR_WANT_READ || e == SSL_ERROR_WANT_WRITE) return lean_io_result_mk_ok(lean_box(1));
  return io_error("TLS handshake failed");
}

/* Give the engine records received from the PLC. */
LEAN_EXPORT lean_obj_res s7tls_feed(b_lean_obj_arg o, b_lean_obj_arg data, lean_obj_arg w) {
  (void)w;
  s7tls *t = unbox(o);
  size_t n = lean_sarray_size(data);
  if (n > 0 && BIO_write(t->in, lean_sarray_cptr(data), (int)n) != (int)n) return io_error("TLS: BIO_write");
  return lean_io_result_mk_ok(lean_box(0));
}

/* Take the records the engine wants sent to the PLC (possibly none). */
LEAN_EXPORT lean_obj_res s7tls_drain(b_lean_obj_arg o, lean_obj_arg w) {
  (void)w;
  s7tls *t = unbox(o);
  size_t n = (size_t)BIO_ctrl_pending(t->out);
  lean_object *arr = lean_alloc_sarray(1, n, n);
  if (n > 0 && BIO_read(t->out, lean_sarray_cptr(arr), (int)n) != (int)n) {
    lean_dec(arr);
    return io_error("TLS: BIO_read");
  }
  return lean_io_result_mk_ok(arr);
}

/* Encrypt application data; the records then wait in the output BIO for `drain`. */
LEAN_EXPORT lean_obj_res s7tls_write(b_lean_obj_arg o, b_lean_obj_arg data, lean_obj_arg w) {
  (void)w;
  s7tls *t = unbox(o);
  size_t n = lean_sarray_size(data);
  if (n == 0) return lean_io_result_mk_ok(lean_box(0));
  int r = SSL_write(t->ssl, lean_sarray_cptr(data), (int)n);
  if (r != (int)n) return io_error("TLS write failed");
  return lean_io_result_mk_ok(lean_box(0));
}

/* Decrypt whatever application data the fed records complete (possibly none). */
LEAN_EXPORT lean_obj_res s7tls_read(b_lean_obj_arg o, lean_obj_arg w) {
  (void)w;
  s7tls *t = unbox(o);
  unsigned char buf[16384];
  size_t total = 0, cap = 0;
  unsigned char *acc = NULL;
  for (;;) {
    int r = SSL_read(t->ssl, buf, sizeof buf);
    if (r > 0) {
      if (total + (size_t)r > cap) {
        cap = (total + (size_t)r) * 2;
        unsigned char *grown = realloc(acc, cap);
        if (grown == NULL) { free(acc); return io_error("TLS: out of memory"); }
        acc = grown;
      }
      memcpy(acc + total, buf, (size_t)r);
      total += (size_t)r;
      continue;
    }
    int e = SSL_get_error(t->ssl, r);
    if (e == SSL_ERROR_WANT_READ || e == SSL_ERROR_WANT_WRITE) break;
    if (e == SSL_ERROR_ZERO_RETURN) break; /* close_notify: the caller sees no more data */
    free(acc);
    return io_error("TLS read failed");
  }
  lean_object *res = mk_bytes(acc, total);
  free(acc);
  return lean_io_result_mk_ok(res);
}

/* The PLC certificate as DER, for pinning; empty before the handshake. */
LEAN_EXPORT lean_obj_res s7tls_peer_certificate(b_lean_obj_arg o, lean_obj_arg w) {
  (void)w;
  s7tls *t = unbox(o);
  X509 *cert = SSL_get1_peer_certificate(t->ssl);
  if (cert == NULL) return lean_io_result_mk_ok(mk_bytes(NULL, 0));
  unsigned char *der = NULL;
  int n = i2d_X509(cert, &der);
  X509_free(cert);
  if (n < 0) return io_error("TLS: i2d_X509");
  lean_object *res = mk_bytes(der, (size_t)n);
  OPENSSL_free(der);
  return lean_io_result_mk_ok(res);
}

/* The negotiated version and cipher suite, for logs. */
LEAN_EXPORT lean_obj_res s7tls_description(b_lean_obj_arg o, lean_obj_arg w) {
  (void)w;
  s7tls *t = unbox(o);
  char buf[128];
  snprintf(buf, sizeof buf, "%s %s", SSL_get_version(t->ssl), SSL_get_cipher_name(t->ssl));
  return lean_io_result_mk_ok(lean_mk_string(buf));
}

/* RFC 8446 exporter output (RFC 5705), for legitimation: `length` bytes for `label`
   with no context. */
LEAN_EXPORT lean_obj_res s7tls_export(b_lean_obj_arg o, b_lean_obj_arg label, uint32_t length, lean_obj_arg w) {
  (void)w;
  s7tls *t = unbox(o);
  lean_object *arr = lean_alloc_sarray(1, length, length);
  const char *l = lean_string_cstr(label);
  if (SSL_export_keying_material(t->ssl, lean_sarray_cptr(arr), length, l, strlen(l), NULL, 0, 0) != 1) {
    lean_dec(arr);
    return io_error("TLS: SSL_export_keying_material");
  }
  return lean_io_result_mk_ok(arr);
}
