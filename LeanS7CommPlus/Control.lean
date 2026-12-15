import LeanS7CommPlus.Session
import LeanS7CommPlus.CpuState
import LeanS7CommPlus.Identification

/-!
# CPU control and the clock

The two writes that change the controller, as s7commplus sends them:

- an operating-state request: SetVariable of a DINT to CPUexecUnit.OperatingStateREQ
  (attribute `0x877` of object 52), s7commplus `request_operating_state` and
  `set_plc_operating_state`. s7commplus records STOP and RUN as confirmed on five CPUs (a
  CPU 1211C FW V4.7, a CPU 1511-1 PN FW V2.9, a CPU 1512C-1 PN FW V2.9, two CPU 1512SP
  F-1 PN at FW V2.6 and V4.1; s7commplus#8), and a CPU 1512C-1 PN refusing the value as a
  USINT. RESET_RETENTIVE and RUN_REDUNDANT are untested, and `setOperatingState` refuses
  them as s7commplus does;
- a clock write: SetVariable of a Timestamp (nanoseconds since 1970, UTC) to attribute
  2421 of object 50, s7commplus `set_plc_time`, as TIA Portal V21 sends it to a CPU 1211C
  FW V4.5.2 and a CPU 1512SP F-1 PN FW V1.8.4.

The payloads are `setVariablePayload` around a PValue; `integration/fuzz.py` compares them
with s7commplus byte for byte (`opstate`, `clockset`). Neither is run against a controller
by this repository's CI: the emulator does not model the CPU.
-/

namespace LeanS7CommPlus

open LeanS7

/-- s7commplus `OperatingStateRequest`. -/
inductive OperatingStateRequest where
  | stop
  | resetRetentive
  | run
  | runRedundant
  deriving BEq, DecidableEq, Repr

def OperatingStateRequest.code : OperatingStateRequest → Int32
  | .stop => 1
  | .resetRetentive => 2
  | .run => 3
  | .runRedundant => 4

/-- CPUexecUnit.OperatingStateREQ (s7commplus `Ids.CPU_EXEC_UNIT_OPERATING_STATE_REQ`). -/
def operatingStateRequestAddress : UInt32 := 0x877

/-- The SetVariable payload of an operating-state request with value `code`. -/
def operatingStatePayload (code : Int32) : ByteArray :=
  setVariablePayload cpuExecUnitId operatingStateRequestAddress (PValue.dint code).encode

/-- The value of a clock write: a Timestamp PValue. -/
def clockWritePayloadValue (nanoseconds : UInt64) : ByteArray := (PValue.timestamp nanoseconds).encode

/-- The SetVariable payload of a clock write (s7commplus `clock_write_payload`). -/
def clockWritePayload (nanoseconds : UInt64) : ByteArray :=
  setVariablePayload cpuCommonObject clockAddress (PValue.timestamp nanoseconds).encode

/-- The state an accepted request leads to, for the two requests that are allowed;
    `none` for the untested ones (s7commplus `_operating_state_target`). -/
def OperatingStateRequest.target : OperatingStateRequest → Option CpuState
  | .stop => some .stop
  | .run => some .run
  | _ => none

/-- The layout of a SetVariable payload: the object id, one item, the address, the
    value, the VLQ object qualifier, a zero byte and four fill bytes. -/
theorem setVariablePayload_layout (objectId address : UInt32) (value : ByteArray) :
    setVariablePayload objectId address value =
      uint32BE objectId ++ Vlq.encodeUInt32 1 ++ Vlq.encodeUInt32 address ++ value ++
        (encodeObjectQualifier .vlq 0 ++ bytes #[0x00] ++ uint32BE 0) := by
  simp [setVariablePayload, ByteArray.append_assoc]

/-- The value of an operating-state request reads back as the DINT `code`. -/
theorem operatingStatePayload_value (code : Int32) :
    ∃ pre suffix, operatingStatePayload code = pre ++ ((PValue.dint code).encode ++ suffix) ∧
      decodePValue { data := operatingStatePayload code, offset := pre.size } =
        .ok (.dint code, { data := operatingStatePayload code, offset := pre.size + (PValue.dint code).encode.size }) := by
  refine ⟨uint32BE cpuExecUnitId ++ Vlq.encodeUInt32 1 ++ Vlq.encodeUInt32 operatingStateRequestAddress,
    encodeObjectQualifier .vlq 0 ++ bytes #[0x00] ++ uint32BE 0, ?_, ?_⟩
  · simp [operatingStatePayload, setVariablePayload_layout, ByteArray.append_assoc]
  · have h : operatingStatePayload code =
        (uint32BE cpuExecUnitId ++ Vlq.encodeUInt32 1 ++ Vlq.encodeUInt32 operatingStateRequestAddress) ++
          ((PValue.dint code).encode ++ (encodeObjectQualifier .vlq 0 ++ bytes #[0x00] ++ uint32BE 0)) := by
      simp [operatingStatePayload, setVariablePayload_layout, ByteArray.append_assoc]
    rw [h]
    exact decodePValue_encode _ (by simp [PValue.LengthsFit]) _ _

/-- The value of a clock write reads back as the Timestamp written. -/
theorem clockWritePayload_value (nanoseconds : UInt64) :
    ∃ pre suffix, clockWritePayload nanoseconds = pre ++ ((PValue.timestamp nanoseconds).encode ++ suffix) ∧
      decodePValue { data := clockWritePayload nanoseconds, offset := pre.size } =
        .ok (.timestamp nanoseconds,
          { data := clockWritePayload nanoseconds, offset := pre.size + (PValue.timestamp nanoseconds).encode.size }) := by
  refine ⟨uint32BE cpuCommonObject ++ Vlq.encodeUInt32 1 ++ Vlq.encodeUInt32 clockAddress,
    encodeObjectQualifier .vlq 0 ++ bytes #[0x00] ++ uint32BE 0, ?_, ?_⟩
  · simp [clockWritePayload, setVariablePayload_layout, ByteArray.append_assoc]
  · have h : clockWritePayload nanoseconds =
        (uint32BE cpuCommonObject ++ Vlq.encodeUInt32 1 ++ Vlq.encodeUInt32 clockAddress) ++
          ((PValue.timestamp nanoseconds).encode ++ (encodeObjectQualifier .vlq 0 ++ bytes #[0x00] ++ uint32BE 0)) := by
      simp [clockWritePayload, setVariablePayload_layout, ByteArray.append_assoc]
    rw [h]
    exact decodePValue_encode _ (by simp [PValue.LengthsFit]) _ _

/-- Only STOP and RUN have a target: the untested requests are never waited for. -/
theorem OperatingStateRequest.target_some (request : OperatingStateRequest) (state : CpuState)
    (h : request.target = some state) :
    (request = .stop ∧ state = .stop) ∨ (request = .run ∧ state = .run) := by
  cases request <;> simp [OperatingStateRequest.target] at h <;> simp [h]

end LeanS7CommPlus
