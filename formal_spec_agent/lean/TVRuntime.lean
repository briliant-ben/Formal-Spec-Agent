/- Generic 64-bit signed integer and runtime primitive semantics for c99-lib-v1
   translation validation (`fsa_lib_runtime.h`). No protocol-specific logic. -/
import Foundation
import ValueOps

namespace FormalSpecAgent.TVRuntime

open FormalSpecAgent

def Int64Min : Int := -9223372036854775808
def Int64Max : Int := 9223372036854775807

def inI64 (x : Int) : Prop := Int64Min ≤ x ∧ x ≤ Int64Max

instance decidableInI64 (x : Int) : Decidable (inI64 x) := by
  unfold inI64 Int64Min Int64Max
  infer_instance

def FSA_OK : Int := 0
def FSA_ERR_OVERFLOW : Int := 1
def FSA_ERR_BYTE_CAP : Int := 2
def FSA_ERR_ARENA_CAP : Int := 3
def FSA_ERR_UNCOVERED : Int := 5
def FSA_ERR_CONFLICT : Int := 6
def FSA_ERR_INVARIANT : Int := 7
def FSA_ERR_TIMER_DELAY : Int := 8
def FSA_ERR_NONMONOTONIC : Int := 9
def FSA_ERR_TIMER_STEPS : Int := 10
def FSA_ERR_INVALID_ARG : Int := 11

/-- Mirrors `fsa_add` in `fsa_lib_runtime.h` lines 339-345. -/
def fsaAdd (a b err : Int) : Int × Int :=
  if (b > 0 ∧ a > Int64Max - b) ∨ (b < 0 ∧ a < Int64Min - b) then
    (0, if err == 0 then FSA_ERR_OVERFLOW else err)
  else
    (a + b, err)

/-- Mirrors `fsa_sub` in `fsa_lib_runtime.h` lines 347-353. -/
def fsaSub (a b err : Int) : Int × Int :=
  if (b > 0 ∧ a < Int64Min + b) ∨ (b < 0 ∧ a > Int64Max + b) then
    (0, if err == 0 then FSA_ERR_OVERFLOW else err)
  else
    (a - b, err)

/-- Mirrors fast-mode `fsa_rt_add_cert` (`return a + b;`): `none` models C signed overflow UB. -/
def fsaAddCertFast (a b err : Int) : Option (Int × Int) :=
  if inI64 a ∧ inI64 b ∧ inI64 (a + b) then some (a + b, err) else none

/-- Mirrors fast-mode `fsa_rt_sub_cert` (`return a - b;`): `none` models C signed overflow UB. -/
def fsaSubCertFast (a b err : Int) : Option (Int × Int) :=
  if inI64 a ∧ inI64 b ∧ inI64 (a - b) then some (a - b, err) else none

theorem fsaAdd_no_overflow (a b : Int) (hsum : inI64 (a + b)) :
    fsaAdd a b FSA_OK = (a + b, FSA_OK) := by
  unfold fsaAdd inI64 Int64Min Int64Max FSA_OK at *
  split
  · omega
  · rfl

theorem fsaAdd_overflow (a b : Int) (ha : inI64 a) (hb : inI64 b) (hover : ¬ inI64 (a + b)) :
    fsaAdd a b FSA_OK = (0, FSA_ERR_OVERFLOW) := by
  unfold fsaAdd inI64 Int64Min Int64Max FSA_OK FSA_ERR_OVERFLOW at *
  split
  · simp
  · omega

theorem fsaSub_no_overflow (a b : Int) (hdiff : inI64 (a - b)) :
    fsaSub a b FSA_OK = (a - b, FSA_OK) := by
  unfold fsaSub inI64 Int64Min Int64Max FSA_OK at *
  split
  · omega
  · rfl

theorem fsaSub_overflow (a b : Int) (ha : inI64 a) (hb : inI64 b) (hover : ¬ inI64 (a - b)) :
    fsaSub a b FSA_OK = (0, FSA_ERR_OVERFLOW) := by
  unfold fsaSub inI64 Int64Min Int64Max FSA_OK FSA_ERR_OVERFLOW at *
  split
  · simp
  · omega

theorem fsaAddCertFast_eq_fsaAdd (a b : Int) (ha : inI64 a) (hb : inI64 b) (hsum : inI64 (a + b)) :
    fsaAddCertFast a b FSA_OK = some (a + b, FSA_OK) ∧
    fsaAdd a b FSA_OK = (a + b, FSA_OK) := by
  refine ⟨?_, fsaAdd_no_overflow a b hsum⟩
  unfold fsaAddCertFast
  simp [ha, hb, hsum]

theorem fsaSubCertFast_eq_fsaSub (a b : Int) (ha : inI64 a) (hb : inI64 b) (hdiff : inI64 (a - b)) :
    fsaSubCertFast a b FSA_OK = some (a - b, FSA_OK) ∧
    fsaSub a b FSA_OK = (a - b, FSA_OK) := by
  refine ⟨?_, fsaSub_no_overflow a b hdiff⟩
  unfold fsaSubCertFast
  simp [ha, hb, hdiff]

theorem fsaAddCertFast_ub_when_overflow (a b err : Int) (hover : ¬ inI64 (a + b)) :
    fsaAddCertFast a b err = none := by
  unfold fsaAddCertFast
  simp [hover]

/-- Mirrors `fsa_norm_event_args` for timer-free zero-field scalar event modules. -/
def fsaNormEventArgsZero (event numEvents : Int) (evOrigin evNfields : List Int) (nargs : Int) : Int :=
  if event ≥ 0 then
    if event ≥ numEvents ∨ evOrigin.getD event.toNat 1 ≠ 0 ∨ nargs ≠ evNfields.getD event.toNat (-1) then
      FSA_ERR_INVALID_ARG
    else
      FSA_OK
  else if nargs ≠ 0 then
    FSA_ERR_INVALID_ARG
  else
    FSA_OK

/-! ### Extended byte/pack/slice/concat/checksum primitives (`fsa_lib_runtime.h`) -/

/-- Mirrors `fsa_rt_len_cap` in `fsa_lib_runtime.h`. -/
def fsaLenCap (byteCap : Nat) (total err : Int) : Int × Int :=
  if err ≠ FSA_OK then (0, err)
  else if total > Int.ofNat byteCap then (0, FSA_ERR_BYTE_CAP)
  else (total, FSA_OK)

theorem fsaLenCap_ok (byteCap : Nat) (total : Int) (hle : total ≤ Int.ofNat byteCap) :
    fsaLenCap byteCap total FSA_OK = (total, FSA_OK) := by
  unfold fsaLenCap FSA_OK
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  split <;> first | rfl | omega

theorem fsaLenCap_exceed (byteCap : Nat) (total : Int) (hgt : total > Int.ofNat byteCap) :
    fsaLenCap byteCap total FSA_OK = (0, FSA_ERR_BYTE_CAP) := by
  unfold fsaLenCap FSA_OK
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  split <;> first | rfl | omega

/-- Unsigned byte extraction matching `(uint8_t)(((uint64_t)(x) >> shift) & 0xFF)` for `0 ≤ x < 2^63`. -/
def fsaByteExtract (x : Int) (shift : Nat) : Byte :=
  ⟨((x.toNat / 2 ^ shift) % 256), Nat.mod_lt _ (by decide)⟩

theorem fsaByteExtract_eq_byteMod (x : Int) (shift : Nat) (hx : 0 ≤ x) :
    fsaByteExtract x shift = ValueOps.byteMod (x / Int.ofNat (2 ^ shift)) := by
  apply Fin.ext
  unfold fsaByteExtract ValueOps.byteMod
  dsimp only
  have hcast : Int.ofNat (x.toNat / 2 ^ shift) = x / Int.ofNat (2 ^ shift) := by
    have hxn : Int.ofNat x.toNat = x := Int.toNat_of_nonneg hx
    have h := (Int.natCast_ediv x.toNat (2 ^ shift))
    rw [Int.ofNat_eq_natCast, h, ← Int.ofNat_eq_natCast, hxn]
    rfl
  have hmod_cast : Int.ofNat ((x.toNat / 2 ^ shift) % 256) = (x / Int.ofNat (2 ^ shift)) % 256 := by
    rw [← hcast]
    exact Int.natCast_emod (x.toNat / 2 ^ shift) 256
  have hto : (x / Int.ofNat (2 ^ shift) % 256).toNat = (x.toNat / 2 ^ shift) % 256 := by
    rw [← hmod_cast]
    rfl
  rw [hto, Nat.mod_mod]

/-- Mirrors `fsa_pk8`, `fsa_pk16`, `fsa_pk32` in `fsa_lib_runtime.h` (big-endian). -/
def fsaPack8 (n : Int) : Bytes := [fsaByteExtract n 0]
def fsaPack16 (n : Int) : Bytes := [fsaByteExtract n 8, fsaByteExtract n 0]
def fsaPack32 (n : Int) : Bytes :=
  [fsaByteExtract n 24, fsaByteExtract n 16, fsaByteExtract n 8, fsaByteExtract n 0]

theorem fsaPack8_eq_pack8 (n : Int) (hn : 0 ≤ n) :
    fsaPack8 n = ValueOps.pack8 n := by
  unfold fsaPack8 ValueOps.pack8
  rw [fsaByteExtract_eq_byteMod n 0 hn]
  simp

theorem fsaPack16_eq_pack16 (n : Int) (hn : 0 ≤ n) :
    fsaPack16 n = ValueOps.pack16 n := by
  unfold fsaPack16 ValueOps.pack16
  rw [fsaByteExtract_eq_byteMod n 8 hn, fsaByteExtract_eq_byteMod n 0 hn]
  simp

theorem fsaPack32_eq_pack32 (n : Int) (hn : 0 ≤ n) :
    fsaPack32 n = ValueOps.pack32 n := by
  unfold fsaPack32 ValueOps.pack32
  rw [fsaByteExtract_eq_byteMod n 24 hn, fsaByteExtract_eq_byteMod n 16 hn,
      fsaByteExtract_eq_byteMod n 8 hn, fsaByteExtract_eq_byteMod n 0 hn]
  simp

/-- Mirrors `fsa_slice_eq`. -/
def fsaSliceEq (a b : Bytes) : Bool := decide (a = b)

/-- Mirrors `fsa_slice_sub` / `fsa_rt_slice` in `fsa_lib_runtime.h`. -/
def fsaSliceSub (byteCap : Nat) (a : Bytes) (offset count err : Int) : Bytes × Int :=
  if a.length > byteCap then
    ([], if err == FSA_OK then FSA_ERR_BYTE_CAP else err)
  else
    let start : Nat := if offset < 0 then 0 else min offset.toNat a.length
    let avail : Nat := a.length - start
    let n : Nat := if count < 0 then 0 else min count.toNat avail
    ((a.drop start).take n, err)

private theorem take_min_len (xs : List α) (n : Nat) :
    xs.take (min n xs.length) = xs.take n := by
  by_cases h : n ≤ xs.length
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega), List.take_length, List.take_of_length_le (by omega)]

theorem fsaSliceSub_eq_byteSlice (byteCap : Nat) (a : Bytes) (offset count : Int)
    (hcap : a.length ≤ byteCap) :
    fsaSliceSub byteCap a offset count FSA_OK = (byteSlice a offset count, FSA_OK) := by
  unfold fsaSliceSub byteSlice
  have hnotgt : ¬ a.length > byteCap := by omega
  simp only [hnotgt, ↓reduceIte, Prod.mk.injEq, and_true]
  by_cases hoff : offset < 0
  · have hto : offset.toNat = 0 := Int.toNat_of_nonpos (Int.le_of_lt hoff)
    simp only [hoff, hto, ↓reduceIte, List.drop_zero]
    by_cases hcnt : count < 0
    · have hcto : count.toNat = 0 := Int.toNat_of_nonpos (Int.le_of_lt hcnt)
      simp [hcnt, hcto]
    · simp only [hcnt, ↓reduceIte]
      rw [Nat.sub_zero, take_min_len]
  · simp only [hoff, ↓reduceIte]
    by_cases hmin : offset.toNat ≤ a.length
    · rw [Nat.min_eq_left hmin]
      by_cases hcnt : count < 0
      · have hcto : count.toNat = 0 := Int.toNat_of_nonpos (Int.le_of_lt hcnt)
        simp [hcnt, hcto]
      · simp only [hcnt, ↓reduceIte]
        have hlen : (a.drop offset.toNat).length = a.length - offset.toNat := List.length_drop
        rw [← hlen, take_min_len]
    · have hge : a.length ≤ offset.toNat := by omega
      rw [Nat.min_eq_right hge, List.drop_eq_nil_of_le hge, List.take_nil]
      simp

/-- Mirrors `fsa_concatv` / `fsa_rt_cat*` in `fsa_lib_runtime.h` (pure functional contract). -/
def fsaConcatv (byteCap : Nat) (parts : List Bytes) (err : Int) : Bytes × Int :=
  if err ≠ FSA_OK then ([], err)
  else
    let flat := parts.flatten
    if flat.length > byteCap then ([], FSA_ERR_BYTE_CAP)
    else (flat, FSA_OK)

theorem fsaConcatv_ok (byteCap : Nat) (parts : List Bytes) (hcap : parts.flatten.length ≤ byteCap) :
    fsaConcatv byteCap parts FSA_OK = (parts.flatten, FSA_OK) := by
  unfold fsaConcatv FSA_OK
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  split <;> first | rfl | omega

theorem fsaConcatv_exceed (byteCap : Nat) (parts : List Bytes) (hgt : parts.flatten.length > byteCap) :
    fsaConcatv byteCap parts FSA_OK = ([], FSA_ERR_BYTE_CAP) := by
  unfold fsaConcatv FSA_OK
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  split <;> first | rfl | omega

/-- Mirrors `fsa_checksum16v` / `fsa_rt_csum*` in `fsa_lib_runtime.h` (contract aligned with `ValueOps.checksum`). -/
def fsaChecksum16v (byteCap : Nat) (parts : List Bytes) (err : Int) : Int × Int :=
  if err ≠ FSA_OK then (0, err)
  else
    let flat := parts.flatten
    if flat.length > byteCap then (0, FSA_ERR_BYTE_CAP)
    else (ValueOps.checksum flat, FSA_OK)

theorem fsaChecksum16v_ok (byteCap : Nat) (parts : List Bytes) (hcap : parts.flatten.length ≤ byteCap) :
    fsaChecksum16v byteCap parts FSA_OK = (ValueOps.checksum parts.flatten, FSA_OK) := by
  unfold fsaChecksum16v FSA_OK
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  split <;> first | rfl | omega

theorem fsaChecksum16v_exceed (byteCap : Nat) (parts : List Bytes) (hgt : parts.flatten.length > byteCap) :
    fsaChecksum16v byteCap parts FSA_OK = (0, FSA_ERR_BYTE_CAP) := by
  unfold fsaChecksum16v FSA_OK
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  split <;> first | rfl | omega

/-- Mirrors `fsa_buf_assign` / `fsa_rt_assign` in `fsa_lib_runtime.h`. -/
def fsaAssignBvar (cap : Nat) (old src : Bytes) (err : Int) : Bytes × Int :=
  if src.length > cap then
    (old, if err == FSA_OK then FSA_ERR_BYTE_CAP else err)
  else
    (src, err)

theorem fsaAssignBvar_ok (cap : Nat) (old src : Bytes) (hcap : src.length ≤ cap) :
    fsaAssignBvar cap old src FSA_OK = (src, FSA_OK) := by
  unfold fsaAssignBvar
  have hnotgt : ¬ src.length > cap := by omega
  simp [hnotgt]

theorem fsaAssignBvar_exceed (cap : Nat) (old src : Bytes) (hgt : src.length > cap) :
    fsaAssignBvar cap old src FSA_OK = (old, FSA_ERR_BYTE_CAP) := by
  unfold fsaAssignBvar
  simp [hgt]

/-! ### Timer arming helper (`<pfx>_arm_tmr` in generated C99) -/

/-- Mirrors `<pfx>_arm_tmr`:
    `if (*rt->err) return; if (delay <= 0) { *rt->err = FSA_ERR_TIMER_DELAY; return; }`
    `m->due[ti] = fsa_rt_add(rt, m->now_ms, delay); if (!*rt->err) m->active[ti] = 1U;` -/
def fsaArmTimerVal (nowMs delay err : Int) (oldActive : Bool) (oldDue : Int) : Bool × Int × Int :=
  if err ≠ FSA_OK then (oldActive, oldDue, err)
  else if delay ≤ 0 then (oldActive, oldDue, FSA_ERR_TIMER_DELAY)
  else
    let (nd, e1) := fsaAdd nowMs delay err
    if e1 ≠ FSA_OK then (oldActive, nd, e1)
    else (true, nd, FSA_OK)

theorem fsaArmTimerVal_ok (nowMs delay : Int) (oldActive : Bool) (oldDue : Int)
    (hpos : 0 < delay) (hsum : inI64 (nowMs + delay)) :
    fsaArmTimerVal nowMs delay FSA_OK oldActive oldDue = (true, nowMs + delay, FSA_OK) := by
  unfold fsaArmTimerVal
  have hnotle : ¬ delay ≤ 0 := by omega
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, hnotle]
  rw [fsaAdd_no_overflow nowMs delay hsum]
  simp

theorem fsaArmTimerVal_bad_delay (nowMs delay : Int) (oldActive : Bool) (oldDue : Int)
    (hle : delay ≤ 0) :
    fsaArmTimerVal nowMs delay FSA_OK oldActive oldDue = (oldActive, oldDue, FSA_ERR_TIMER_DELAY) := by
  unfold fsaArmTimerVal
  simp [hle]

theorem fsaArmTimerVal_overflow (nowMs delay : Int) (oldActive : Bool) (oldDue : Int)
    (hpos : 0 < delay) (hnow : inI64 nowMs) (hdel : inI64 delay) (hover : ¬ inI64 (nowMs + delay)) :
    fsaArmTimerVal nowMs delay FSA_OK oldActive oldDue = (oldActive, 0, FSA_ERR_OVERFLOW) := by
  unfold fsaArmTimerVal
  have hnotle : ¬ delay ≤ 0 := by omega
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, hnotle]
  rw [fsaAdd_overflow nowMs delay hnow hdel hover]
  simp [FSA_OK, FSA_ERR_OVERFLOW]

theorem fsaConcatv_ok_of_le (byteCap : Nat) (parts : List Bytes) (hcap : parts.flatten.length ≤ byteCap) :
    fsaConcatv byteCap parts FSA_OK = (parts.flatten, FSA_OK) :=
  fsaConcatv_ok byteCap parts hcap

end FormalSpecAgent.TVRuntime
