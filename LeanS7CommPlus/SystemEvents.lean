import LeanS7CommPlus.Fragments

/-!
# SystemEvents between fragments

A controller can send SystemEvent frames (version `0xfe`) between the fragments of a
response; s7commplus skips them while it reassembles (`SessionCore._reassemble`).
`dropSystemEvents` removes the skippable ones from a received buffer before
`reassemble` reads it, and fails on a SystemEvent that may carry an error. An event may
come with its own trailer `72 fe 00 00` or without one.

`reassemble_dropSystemEvents` proves that dropping the events of any response with up
to `maxSystemEventsPerResponse` skippable events interleaved after its fragments, and
reassembling, gives the response's data.
-/

namespace LeanS7CommPlus

open LeanS7

/-- A SystemEvent the client may skip: one with a 16-byte payload, or one whose payload
    has no Struct after its 16 fixed bytes (an informational message such as LOGOUT).
    s7commplus `_system_event_return_value` treats both as non-fatal, and a CPU 1512SP F-1
    PN FW V2.6 sends a 16-byte one right before its reply to a SessionKey renewal
    (s7commplus-lean run of 2026-11-29). Any other SystemEvent may carry an error and is
    not skipped. -/
def systemEventSkippable (payload : ByteArray) : Bool :=
  payload.size == 16 ||
    (20 ≤ payload.size && (payload.extract 16 20).toList != [0x00, 0x00, 0x00, 0x17])

theorem systemEventSkippable_spec (payload : ByteArray) :
    systemEventSkippable payload = true ↔
      payload.size = 16 ∨
        (20 ≤ payload.size ∧ (payload.extract 16 20).toList ≠ [0x00, 0x00, 0x00, 0x17]) := by
  simp [systemEventSkippable, bne_iff_ne]

theorem systemEventSkippable_size {payload : ByteArray} (h : systemEventSkippable payload = true) :
    16 ≤ payload.size := by
  rw [systemEventSkippable_spec] at h; omega

/-- How many SystemEvents one response may carry, as in s7commplus
    (`_MAX_SYSTEM_EVENTS_PER_RESPONSE`). -/
def maxSystemEventsPerResponse : Nat := 16

/-- Walk the frames of `buffer`, keeping fragments and dropping skippable SystemEvents
    and their trailers, with at most `fuel` steps. The first frame that is no fragment
    (the trailer, or bytes that are no frame) ends the walk and is kept with everything
    after it, for `reassemble` to check. -/
def dropSystemEventsFrom : Nat → ByteArray → Except DecodeError ByteArray
  | 0, _ => .error (.invalidField 0 "too many fragments and SystemEvents")
  | fuel + 1, buffer =>
    match (buffer.extract 0 4).toList with
    | [b0, b1, b2, b3] =>
      let length := b2.toNat * 256 + b3.toNat
      let rest := buffer.extract (4 + length) buffer.size
      if b0 = protocolId ∧ b1 = FrameVersion.systemEvent.toByte then
        if buffer.size < 4 + length then .error (.unexpectedEnd 4 length (buffer.size - 4))
        else if systemEventSkippable (buffer.extract 4 (4 + length)) then
          if rest.extract 0 4 = frameTrailer .systemEvent then
            dropSystemEventsFrom fuel (rest.extract 4 rest.size)
          else dropSystemEventsFrom fuel rest
        else .error (.invalidField 0 "a SystemEvent between fragments may carry an error")
      else if length = 0 ∨ buffer.size < 4 + length then .ok buffer
      else match dropSystemEventsFrom fuel rest with
        | .ok kept => .ok (buffer.extract 0 (4 + length) ++ kept)
        | .error error => .error error
    | _ => .ok buffer

/-- Drop the skippable SystemEvents between the fragments of a received response. -/
def dropSystemEvents (buffer : ByteArray) : Except DecodeError ByteArray :=
  dropSystemEventsFrom (maxFragments + maxSystemEventsPerResponse + 1) buffer

/-! ## Facts -/

private theorem header_toList (version : FrameVersion) (length : UInt16) :
    (encodeFrameHeader version length).toList =
      [protocolId, version.toByte, UInt8.ofNat (length.toNat / 256), UInt8.ofNat length.toNat] := by
  simp [encodeFrameHeader, uint16BE, bytes, byteArray_toList_data]

private theorem length_bytes (n : Nat) (h : n < 65536) :
    (UInt8.ofNat ((UInt16.ofNat n).toNat / 256)).toNat * 256 + (UInt8.ofNat (UInt16.ofNat n).toNat).toNat = n := by
  have hn : (UInt16.ofNat n).toNat = n := by rw [UInt16.toNat_ofNat']; omega
  rw [hn]; simp [UInt8.toNat_ofNat']; omega

private theorem frame_split (version : FrameVersion) (data rest : ByteArray) :
    let buffer := encodeFragment version data ++ rest
    buffer.extract 0 4 = encodeFrameHeader version (UInt16.ofNat data.size) ∧
      buffer.extract (4 + data.size) buffer.size = rest ∧
      buffer.extract 0 (4 + data.size) = encodeFragment version data ∧
      buffer.extract 4 (4 + data.size) = data ∧ 4 + data.size ≤ buffer.size := by
  have h4 := encodeFrameHeader_size version (UInt16.ofNat data.size)
  simp only [encodeFragment, ByteArray.append_assoc]
  refine ⟨ByteArray.extract_append_eq_left h4.symm, ?_, ?_, ?_, ?_⟩
  · rw [← ByteArray.append_assoc]
    exact ByteArray.extract_append_eq_right (by simp [h4]) (by simp [h4] <;> omega)
  · rw [← ByteArray.append_assoc]
    exact ByteArray.extract_append_eq_left (by simp [h4])
  · rw [ByteArray.extract_append]
    simp only [h4, Nat.sub_self, Nat.add_sub_cancel_left]
    have he : (encodeFrameHeader version (UInt16.ofNat data.size)).extract 4 (4 + data.size) = ByteArray.empty := by
      ext1; simp [h4]
    rw [he, ByteArray.empty_append]
    exact ByteArray.extract_append_eq_left rfl
  · simp [h4]

theorem toByte_ne_systemEvent {version : FrameVersion} (h : version ≠ .systemEvent) :
    version.toByte ≠ FrameVersion.systemEvent.toByte := by
  cases version <;> simp_all [FrameVersion.toByte]

/-- A fragment is kept, and the walk goes on after it. -/
theorem dropSystemEventsFrom_fragment (fuel : Nat) (version : FrameVersion) (hv : version ≠ .systemEvent)
    (data rest : ByteArray) (hpos : 0 < data.size) (hsize : data.size < 65536) :
    dropSystemEventsFrom (fuel + 1) (encodeFragment version data ++ rest) =
      match dropSystemEventsFrom fuel rest with
      | .ok kept => .ok (encodeFragment version data ++ kept)
      | .error error => .error error := by
  obtain ⟨h0, hrest, hfrag, -, hle⟩ := frame_split version data rest
  rw [dropSystemEventsFrom, h0, header_toList]
  simp only [length_bytes _ hsize, hrest, hfrag]
  have hne := toByte_ne_systemEvent hv
  have hnz : ¬ (data = ByteArray.empty ∨ (encodeFragment version data).size + rest.size < 4 + data.size) := by
    have : data.size ≠ 0 := by omega
    simp only [ByteArray.size_append] at hle
    rintro (h | h)
    · exact this (by rw [h]; rfl)
    · omega
  simp [hne, hnz]

/-- The trailer ends the walk; it and everything after it are kept. -/
theorem dropSystemEventsFrom_trailer (fuel : Nat) (version : FrameVersion) (hv : version ≠ .systemEvent)
    (rest : ByteArray) :
    dropSystemEventsFrom (fuel + 1) (frameTrailer version ++ rest) = .ok (frameTrailer version ++ rest) := by
  have h0 : (frameTrailer version ++ rest).extract 0 4 = encodeFrameHeader version 0 :=
    ByteArray.extract_append_eq_left (frameTrailer_size version).symm
  rw [dropSystemEventsFrom, h0, header_toList]
  have hne := toByte_ne_systemEvent hv
  simp [hne]

private theorem event_steps (fuel : Nat) (payload rest : ByteArray) (hskip : systemEventSkippable payload = true)
    (hsize : payload.size < 65536) :
    dropSystemEventsFrom (fuel + 1) (encodeFragment .systemEvent payload ++ rest) =
      if rest.extract 0 4 = frameTrailer .systemEvent then dropSystemEventsFrom fuel (rest.extract 4 rest.size)
      else dropSystemEventsFrom fuel rest := by
  obtain ⟨h0, hrest, -, hpayload, hle⟩ := frame_split .systemEvent payload rest
  rw [dropSystemEventsFrom, h0, header_toList]
  simp only [length_bytes _ hsize, hrest, hpayload]
  have hnot : ¬ ((encodeFragment .systemEvent payload).size + rest.size < 4 + payload.size) := by
    simp only [ByteArray.size_append] at hle; omega
  simp [hnot, hskip]

/-- A skippable SystemEvent with its trailer is dropped. -/
theorem dropSystemEventsFrom_event (fuel : Nat) (payload rest : ByteArray)
    (hskip : systemEventSkippable payload = true) (hsize : payload.size < 65536) :
    dropSystemEventsFrom (fuel + 1) (encodeFrame .systemEvent payload ++ rest) = dropSystemEventsFrom fuel rest := by
  have he : encodeFrame .systemEvent payload ++ rest =
      encodeFragment .systemEvent payload ++ (frameTrailer .systemEvent ++ rest) := by
    simp [encodeFrame, encodeFragment, ByteArray.append_assoc]
  rw [he, event_steps fuel payload _ hskip hsize,
    ByteArray.extract_append_eq_left (frameTrailer_size _).symm]
  simp only [↓reduceIte]
  rw [ByteArray.size_append, ByteArray.extract_append_eq_right (frameTrailer_size _).symm rfl]

/-- A skippable SystemEvent without a trailer is dropped. -/
theorem dropSystemEventsFrom_event_bare (fuel : Nat) (payload rest : ByteArray)
    (hskip : systemEventSkippable payload = true) (hsize : payload.size < 65536)
    (hnext : rest.extract 0 4 ≠ frameTrailer .systemEvent) :
    dropSystemEventsFrom (fuel + 1) (encodeFragment .systemEvent payload ++ rest) = dropSystemEventsFrom fuel rest := by
  rw [event_steps fuel payload _ hskip hsize]
  simp only [hnext, ↓reduceIte]

/-! ## Responses with SystemEvents between their fragments -/

/-- A SystemEvent: its payload, and whether its own trailer follows it. -/
def encodeSystemEvent (event : ByteArray × Bool) : ByteArray :=
  if event.2 then encodeFrame .systemEvent event.1 else encodeFragment .systemEvent event.1

def encodeSystemEvents : List (ByteArray × Bool) → ByteArray
  | [] => ByteArray.empty
  | event :: rest => encodeSystemEvent event ++ encodeSystemEvents rest

/-- A response whose fragments are each followed by SystemEvents (none after the last). -/
def encodeInterleaved (version : FrameVersion) : List (ByteArray × List (ByteArray × Bool)) → ByteArray
  | [] => ByteArray.empty
  | [(data, _)] => encodeFragment version data ++ frameTrailer version
  | (data, events) :: next :: rest =>
    encodeFragment version data ++ (encodeSystemEvents events ++ encodeInterleaved version (next :: rest))

/-- The SystemEvents of an interleaved response, except any after the last fragment. -/
def interleavedEvents : List (ByteArray × List (ByteArray × Bool)) → List (ByteArray × Bool)
  | [] | [_] => []
  | (_, events) :: next :: rest => events ++ interleavedEvents (next :: rest)

theorem header_ne_eventTrailer (version : FrameVersion) (hv : version ≠ .systemEvent) (length : UInt16) :
    encodeFrameHeader version length ≠ frameTrailer .systemEvent := by
  intro h
  have := congrArg ByteArray.toList h
  rw [frameTrailer_eq_header, header_toList, header_toList] at this
  simp at this
  exact toByte_ne_systemEvent hv this.1

private theorem extract4_fragment (version : FrameVersion) (data rest : ByteArray) :
    (encodeFragment version data ++ rest).extract 0 4 = encodeFrameHeader version (UInt16.ofNat data.size) :=
  (frame_split version data rest).1

private theorem encodeSystemEvent_eq (event : ByteArray × Bool) :
    ∃ tail, encodeSystemEvent event = encodeFragment .systemEvent event.1 ++ tail := by
  unfold encodeSystemEvent
  split
  · exact ⟨frameTrailer .systemEvent, by simp [encodeFrame, encodeFragment, ByteArray.append_assoc]⟩
  · exact ⟨ByteArray.empty, by simp⟩

theorem dropSystemEventsFrom_events (events : List (ByteArray × Bool)) (tail : ByteArray)
    (hevents : ∀ event ∈ events, systemEventSkippable event.1 = true ∧ event.1.size < 65536)
    (htail : tail.extract 0 4 ≠ frameTrailer .systemEvent) (fuel : Nat) :
    dropSystemEventsFrom (fuel + events.length) (encodeSystemEvents events ++ tail) =
      dropSystemEventsFrom fuel tail := by
  induction events with
  | nil => simp [encodeSystemEvents]
  | cons event rest ih =>
    obtain ⟨hskip, hsize⟩ := hevents event (by simp)
    have ih := ih (fun e he => hevents e (by simp [he]))
    rw [List.length_cons, ← Nat.add_assoc, encodeSystemEvents, ByteArray.append_assoc]
    unfold encodeSystemEvent
    split
    · rw [dropSystemEventsFrom_event _ _ _ hskip hsize, ih]
    · rw [dropSystemEventsFrom_event_bare _ _ _ hskip hsize, ih]
      cases rest with
      | nil => simpa [encodeSystemEvents] using htail
      | cons next more =>
        obtain ⟨t, ht⟩ := encodeSystemEvent_eq next
        obtain ⟨hskip', hsize'⟩ := hevents next (by simp)
        rw [encodeSystemEvents, ht, ByteArray.append_assoc, ByteArray.append_assoc, extract4_fragment]
        intro h
        rw [frameTrailer_eq_header] at h
        have h16 := systemEventSkippable_size hskip'
        exact encodeFrameHeader_ne_trailer _ _ (ofNat_size_ne_zero _ (by omega) hsize')
          (by rw [frameTrailer_eq_header]; exact h)

private theorem extract4_interleaved (version : FrameVersion) (data : ByteArray)
    (events : List (ByteArray × Bool)) (rest : List (ByteArray × List (ByteArray × Bool))) :
    (encodeInterleaved version ((data, events) :: rest)).extract 0 4 =
      encodeFrameHeader version (UInt16.ofNat data.size) := by
  cases rest <;> simp only [encodeInterleaved] <;> exact extract4_fragment _ _ _

/-- Dropping the SystemEvents of a response that carries them between its fragments
    leaves the response without them. -/
theorem dropSystemEventsFrom_interleaved (version : FrameVersion) (hv : version ≠ .systemEvent) :
    ∀ (pieces : List (ByteArray × List (ByteArray × Bool))) (fuel : Nat),
      Fragmented (pieces.map Prod.fst) →
      (∀ event ∈ interleavedEvents pieces, systemEventSkippable event.1 = true ∧ event.1.size < 65536) →
      pieces.length + (interleavedEvents pieces).length + 1 ≤ fuel →
      dropSystemEventsFrom fuel (encodeInterleaved version pieces) =
        .ok (encodeFragments version (pieces.map Prod.fst))
  | [], _, hfrag, _, _ => by cases hfrag
  | [(data, events)], fuel, hfrag, _, hfuel => by
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 + 1 := ⟨fuel - 2, by simp [interleavedEvents] at hfuel; omega⟩
    cases hfrag with
    | single _ hsize =>
      simp only [encodeInterleaved, List.map_cons, List.map_nil, encodeFragments]
      by_cases hzero : data.size = 0
      · have h0 := extract4_fragment version data (frameTrailer version)
        rw [dropSystemEventsFrom, h0, header_toList]
        have hne := toByte_ne_systemEvent hv
        have hl : (UInt16.ofNat data.size).toNat = 0 := by rw [hzero]; rfl
        simp [hne, hl]
      · dsimp only at hsize
        have ht := dropSystemEventsFrom_trailer fuel version hv ByteArray.empty
        rw [ByteArray.append_empty] at ht
        rw [dropSystemEventsFrom_fragment _ _ hv _ _ (by omega) hsize, ht]
  | (data, events) :: next :: rest, fuel, hfrag, hevents, hfuel => by
    simp only [List.map_cons] at hfrag
    cases hfrag with
    | cons _ _ _ hsize hnonempty hnext tail =>
      simp only [interleavedEvents, List.length_append, List.length_cons] at hfuel
      obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + events.length + 1 := ⟨fuel - events.length - 1, by omega⟩
      have hall : ∀ event ∈ events, systemEventSkippable event.1 = true ∧ event.1.size < 65536 :=
        fun e he => hevents e (by simp [interleavedEvents, he])
      have hrest : ∀ event ∈ interleavedEvents (next :: rest),
          systemEventSkippable event.1 = true ∧ event.1.size < 65536 :=
        fun e he => hevents e (by simp [interleavedEvents, he])
      have htail : (encodeInterleaved version (next :: rest)).extract 0 4 ≠ frameTrailer .systemEvent := by
        obtain ⟨d, evs⟩ := next
        rw [extract4_interleaved]; exact header_ne_eventTrailer version hv _
      simp only [encodeInterleaved]
      rw [dropSystemEventsFrom_fragment _ _ hv _ _ hnonempty hsize,
        dropSystemEventsFrom_events events _ hall htail,
        dropSystemEventsFrom_interleaved version hv (next :: rest) fuel (by simpa using tail) hrest
          (by simp only [List.length_cons] at hfuel ⊢; omega)]
      simp [encodeFragments]

/-- Dropping the SystemEvents and reassembling gives the response's data. -/
theorem reassemble_dropSystemEvents (version : FrameVersion) (hv : version ≠ .systemEvent)
    (pieces : List (ByteArray × List (ByteArray × Bool))) (hpieces : Fragmented (pieces.map Prod.fst))
    (hevents : ∀ event ∈ interleavedEvents pieces, systemEventSkippable event.1 = true ∧ event.1.size < 65536)
    (hcount : pieces.length ≤ maxFragments) (hmany : (interleavedEvents pieces).length ≤ maxSystemEventsPerResponse) :
    (dropSystemEvents (encodeInterleaved version pieces)).bind reassemble =
      .ok (version, joinFragments (pieces.map Prod.fst)) := by
  rw [dropSystemEvents, dropSystemEventsFrom_interleaved version hv pieces _ hpieces hevents (by omega)]
  exact reassemble_encodeFragments version _ hpieces (by simpa using hcount)

theorem encodeInterleaved_none (version : FrameVersion) :
    ∀ pieces : List ByteArray,
      encodeInterleaved version (pieces.map fun data => (data, [])) = encodeFragments version pieces
  | [] => rfl
  | [_] => rfl
  | data :: next :: rest => by
    have ih := encodeInterleaved_none version (next :: rest)
    simp only [List.map_cons] at ih ⊢
    simp [encodeInterleaved, encodeFragments, encodeSystemEvents, ih]

private theorem interleavedEvents_none :
    ∀ pieces : List ByteArray, interleavedEvents (pieces.map fun data => (data, [])) = []
  | [] | [_] => rfl
  | _ :: next :: rest => by
    simpa [interleavedEvents] using interleavedEvents_none (next :: rest)

/-- A response without SystemEvents passes unchanged. -/
theorem dropSystemEvents_encodeFragments (version : FrameVersion) (hv : version ≠ .systemEvent)
    (pieces : List ByteArray) (hpieces : Fragmented pieces) (hcount : pieces.length ≤ maxFragments) :
    dropSystemEvents (encodeFragments version pieces) = .ok (encodeFragments version pieces) := by
  have h := dropSystemEventsFrom_interleaved version hv (pieces.map fun data => (data, []))
    (maxFragments + maxSystemEventsPerResponse + 1)
    (by simpa [List.map_map, Function.comp_def] using hpieces)
    (by simp [interleavedEvents_none])
    (by simp [interleavedEvents_none]; omega)
  rw [encodeInterleaved_none] at h
  simpa [dropSystemEvents, List.map_map, Function.comp_def] using h

end LeanS7CommPlus
