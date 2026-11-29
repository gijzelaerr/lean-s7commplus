import Lake
open Lake DSL System

/-! The optional TLS part of lean-s7commplus: an OpenSSL engine behind a small C shim,
and an S7CommPlus client over it. Kept out of the main package so that the library,
its proofs and its CI need no native dependency. Linux only for now: it links the
system OpenSSL 3 (`libssl-dev`) and needs a C compiler (`cc`). -/

package «lean-s7commplus-tls»

require «lean-s7commplus» from ".."

def opensslLib : String := "/usr/lib/x86_64-linux-gnu"

target s7tls.o pkg : FilePath := do
  let oFile := pkg.buildDir / "c" / "s7tls.o"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "s7tls.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  buildO oFile srcJob weakArgs #["-fPIC", "-O2", "-Wall"] "cc" getLeanTrace

extern_lib libs7tls pkg := do
  let o ← s7tls.o.fetch
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "s7tls") #[o]

lean_lib LeanS7CommPlusTls

@[default_target]
lean_exe «lean-s7commplus-tls-cli» where
  root := `TlsCliMain
  -- Linked by path: a -L to the system library directory would pull in the system C
  -- runtime objects instead of Lean's. The system libssl needs newer glibc symbols than
  -- Lean's sysroot advertises; they resolve at run time from the system glibc.
  moreLinkArgs := #["-Wl,--allow-shlib-undefined", s!"{opensslLib}/libssl.so.3",
    s!"{opensslLib}/libcrypto.so.3"]
