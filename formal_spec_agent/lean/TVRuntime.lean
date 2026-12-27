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

/-- Unsigned byte extraction matching `(uint8_t)(((uint64_t)(int64_t)(x) >> shift) & 0xFF)` (total two's-complement for `shift ≤ 56`, equal to Euclidean `byteMod (x / 2^shift)` for all `x : Int`). -/
def fsaByteExtract (x : Int) (shift : Nat) : Byte :=
  if 0 ≤ x then ⟨((x.toNat / 2 ^ shift) % 256), Nat.mod_lt _ (by decide)⟩
  else ValueOps.byteMod (x / Int.ofNat (2 ^ shift))

theorem fsaByteExtract_eq_byteMod_all (x : Int) (shift : Nat) :
    fsaByteExtract x shift = ValueOps.byteMod (x / Int.ofNat (2 ^ shift)) := by
  unfold fsaByteExtract
  by_cases hx : 0 ≤ x
  · simp only [hx, ↓reduceIte]
    apply Fin.ext
    unfold ValueOps.byteMod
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
  · simp only [hx, ↓reduceIte]

theorem fsaByteExtract_eq_byteMod (x : Int) (shift : Nat) (_hx : 0 ≤ x) :
    fsaByteExtract x shift = ValueOps.byteMod (x / Int.ofNat (2 ^ shift)) :=
  fsaByteExtract_eq_byteMod_all x shift

/-- Mirrors `fsa_pk8`, `fsa_pk16`, `fsa_pk32` in `fsa_lib_runtime.h` (big-endian). -/
def fsaPack8 (n : Int) : Bytes := [fsaByteExtract n 0]
def fsaPack16 (n : Int) : Bytes := [fsaByteExtract n 8, fsaByteExtract n 0]
def fsaPack32 (n : Int) : Bytes :=
  [fsaByteExtract n 24, fsaByteExtract n 16, fsaByteExtract n 8, fsaByteExtract n 0]

theorem fsaPack8_eq_pack8_all (n : Int) :
    fsaPack8 n = ValueOps.pack8 n := by
  unfold fsaPack8 ValueOps.pack8
  rw [fsaByteExtract_eq_byteMod_all n 0]
  simp

theorem fsaPack16_eq_pack16_all (n : Int) :
    fsaPack16 n = ValueOps.pack16 n := by
  unfold fsaPack16 ValueOps.pack16
  rw [fsaByteExtract_eq_byteMod_all n 8, fsaByteExtract_eq_byteMod_all n 0]
  simp

theorem fsaPack32_eq_pack32_all (n : Int) :
    fsaPack32 n = ValueOps.pack32 n := by
  unfold fsaPack32 ValueOps.pack32
  rw [fsaByteExtract_eq_byteMod_all n 24, fsaByteExtract_eq_byteMod_all n 16,
      fsaByteExtract_eq_byteMod_all n 8, fsaByteExtract_eq_byteMod_all n 0]
  simp

theorem fsaPack8_eq_pack8 (n : Int) (_hn : 0 ≤ n) :
    fsaPack8 n = ValueOps.pack8 n :=
  fsaPack8_eq_pack8_all n

theorem fsaPack16_eq_pack16 (n : Int) (_hn : 0 ≤ n) :
    fsaPack16 n = ValueOps.pack16 n :=
  fsaPack16_eq_pack16_all n

theorem fsaPack32_eq_pack32 (n : Int) (_hn : 0 ≤ n) :
    fsaPack32 n = ValueOps.pack32 n :=
  fsaPack32_eq_pack32_all n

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
  simp [FSA_OK]

/-! ### Extended arithmetic, byte-read, append, bitwise, and `seq32` primitives (M3d / M3ef) -/

/-- Mirrors `fsa_mul` in `fsa_lib_runtime.h`. -/
def fsaMul (a b err : Int) : Int × Int :=
  if inI64 a ∧ inI64 b ∧ inI64 (a * b) then
    (a * b, err)
  else
    (0, if err == 0 then FSA_ERR_OVERFLOW else err)

/-- Mirrors fast-mode `fsa_rt_mul_cert` (`return a * b;`): `none` models C signed overflow UB. -/
def fsaMulCertFast (a b err : Int) : Option (Int × Int) :=
  if inI64 a ∧ inI64 b ∧ inI64 (a * b) then some (a * b, err) else none

theorem fsaMul_no_overflow (a b : Int) (ha : inI64 a) (hb : inI64 b) (hprod : inI64 (a * b)) :
    fsaMul a b FSA_OK = (a * b, FSA_OK) := by
  unfold fsaMul
  simp [ha, hb, hprod]

theorem fsaMulCertFast_eq_fsaMul (a b : Int) (ha : inI64 a) (hb : inI64 b) (hprod : inI64 (a * b)) :
    fsaMulCertFast a b FSA_OK = some (a * b, FSA_OK) ∧
    fsaMul a b FSA_OK = (a * b, FSA_OK) := by
  refine ⟨?_, fsaMul_no_overflow a b ha hb hprod⟩
  unfold fsaMulCertFast
  simp [ha, hb, hprod]

theorem fsaMulCertFast_ub_when_overflow (a b err : Int) (hover : ¬ inI64 (a * b)) :
    fsaMulCertFast a b err = none := by
  unfold fsaMulCertFast
  simp [hover]

/-- Mirrors `fsa_min` in `fsa_lib_runtime.h`. -/
def fsaMin (a b : Int) : Int := if a < b then a else b

theorem fsaMin_eq_min (a b : Int) : fsaMin a b = min a b := by
  unfold fsaMin
  omega

/-- Mirrors `fsa_slice_at_or_zero` / `fsa_rt_at` in `fsa_lib_runtime.h`. -/
def fsaAtOrZero (byteCap : Nat) (a : Bytes) (offset err : Int) : Int × Int :=
  if a.length > byteCap then
    (0, if err == FSA_OK then FSA_ERR_BYTE_CAP else err)
  else if offset < 0 ∨ offset ≥ Int.ofNat a.length then
    (0, err)
  else
    match a[offset.toNat]? with
    | some b => (Int.ofNat b.val, err)
    | none => (0, err)

theorem fsaAtOrZero_eq_byteAt (byteCap : Nat) (a : Bytes) (offset : Int)
    (hcap : a.length ≤ byteCap) :
    fsaAtOrZero byteCap a offset FSA_OK = (FormalSpecAgent.byteAt a offset, FSA_OK) := by
  unfold fsaAtOrZero FormalSpecAgent.byteAt
  have hnotgt : ¬ a.length > byteCap := by omega
  simp only [hnotgt, ↓reduceIte]
  by_cases hoff : offset < 0
  · simp [hoff]
  · simp only [hoff, false_or, ↓reduceIte]
    by_cases hge : offset ≥ Int.ofNat a.length
    · have hlen_le : a.length ≤ offset.toNat := by
        simp only [Int.ofNat_eq_natCast] at hge
        omega
      have hnone : a[offset.toNat]? = none := List.getElem?_eq_none hlen_le
      simp only [hge, ↓reduceIte, Prod.mk.injEq, and_true]
      rw [List.getD_eq_getElem?_getD, hnone]
      rfl
    · have hlt : offset.toNat < a.length := by
        simp only [Int.ofNat_eq_natCast] at hge
        omega
      have hnot_le : ¬ (a.length : Int) ≤ offset := by
        simp only [Int.ofNat_eq_natCast] at hge
        omega
      simp only [hge, ↓reduceIte, List.getElem?_eq_getElem hlt]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]

/-- Mirrors `fsa_read_u16be` / `fsa_rt_u16be` in `fsa_lib_runtime.h`. -/
def fsaReadU16be (byteCap : Nat) (a : Bytes) (offset err : Int) : Int × Int :=
  let (b0, e1) := fsaAtOrZero byteCap a offset err
  let (off1, e2) := fsaAdd offset 1 e1
  let (b1, e3) := fsaAtOrZero byteCap a off1 e2
  (b0 * 256 + b1, e3)

theorem fsaReadU16be_ok (byteCap : Nat) (a : Bytes) (offset : Int)
    (hcap : a.length ≤ byteCap) (hsum : inI64 (offset + 1)) :
    fsaReadU16be byteCap a offset FSA_OK =
      (FormalSpecAgent.byteAt a offset * 256 + FormalSpecAgent.byteAt a (offset + 1), FSA_OK) := by
  unfold fsaReadU16be
  rw [fsaAtOrZero_eq_byteAt byteCap a offset hcap]
  dsimp only
  rw [fsaAdd_no_overflow offset 1 hsum]
  dsimp only
  rw [fsaAtOrZero_eq_byteAt byteCap a (offset + 1) hcap]

/-- Mirrors `fsa_read_u32be` / `fsa_rt_u32be` in `fsa_lib_runtime.h`. -/
def fsaReadU32be (byteCap : Nat) (a : Bytes) (offset err : Int) : Int × Int :=
  let (hi, e1) := fsaReadU16be byteCap a offset err
  let (off2, e2) := fsaAdd offset 2 e1
  let (lo, e3) := fsaReadU16be byteCap a off2 e2
  (hi * 65536 + lo, e3)

theorem fsaReadU32be_ok (byteCap : Nat) (a : Bytes) (offset : Int)
    (hcap : a.length ≤ byteCap) (h1 : inI64 (offset + 1)) (h2 : inI64 (offset + 2)) (h3 : inI64 (offset + 3)) :
    fsaReadU32be byteCap a offset FSA_OK =
      ((FormalSpecAgent.byteAt a offset * 256 + FormalSpecAgent.byteAt a (offset + 1)) * 65536 +
       (FormalSpecAgent.byteAt a (offset + 2) * 256 + FormalSpecAgent.byteAt a (offset + 3)), FSA_OK) := by
  unfold fsaReadU32be
  rw [fsaReadU16be_ok byteCap a offset hcap h1]
  dsimp only
  rw [fsaAdd_no_overflow offset 2 h2]
  dsimp only
  have h21 : inI64 ((offset + 2) + 1) := by rwa [Int.add_assoc]
  rw [fsaReadU16be_ok byteCap a (offset + 2) hcap h21]
  simp [Int.add_assoc]

/-- Mirrors `fsa_rt_bvar_append` in `fsa_lib_runtime.h`. -/
def fsaAppendBvar (byteCap cap maxLen : Nat) (old rhs : Bytes) (err : Int) : Bytes × Int :=
  if err ≠ FSA_OK then (old, err)
  else if old.length > byteCap ∨ rhs.length > byteCap - old.length then (old, FSA_ERR_BYTE_CAP)
  else
    let sum := old.length + rhs.length
    let take := if sum ≤ maxLen then sum else maxLen
    if take > cap then (old, FSA_ERR_BYTE_CAP)
    else (if take ≤ old.length then old.take take else old ++ rhs.take (take - old.length), FSA_OK)

theorem fsaAppendBvar_ok (byteCap cap maxLen : Nat) (old rhs : Bytes)
    (h1 : old.length ≤ byteCap) (h2 : old.length + rhs.length ≤ byteCap)
    (h3 : min (old.length + rhs.length) maxLen ≤ cap) :
    fsaAppendBvar byteCap cap maxLen old rhs FSA_OK =
      ((old ++ rhs).take maxLen, FSA_OK) := by
  unfold fsaAppendBvar FSA_OK
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  have hno1 : ¬ old.length > byteCap := by omega
  have hno2 : ¬ rhs.length > byteCap - old.length := by omega
  simp only [hno1, hno2, or_self, ↓reduceIte]
  by_cases hsum : old.length + rhs.length ≤ maxLen
  · have ht : ¬ old.length + rhs.length > cap := by omega
    simp only [hsum, ↓reduceIte, ht]
    have htake_all : (old ++ rhs).take maxLen = old ++ rhs :=
      List.take_of_length_le (by simp only [List.length_append]; omega)
    rw [htake_all]
    by_cases hle : old.length + rhs.length ≤ old.length
    · have hr0 : rhs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hr0; simp
    · rw [ite_eq_right hle, show old.length + rhs.length - old.length = rhs.length by omega, List.take_length]
  · have ht : ¬ maxLen > cap := by omega
    simp only [hsum, ↓reduceIte, ht]
    rw [List.take_append]
    by_cases hle : maxLen ≤ old.length
    · rw [ite_eq_left hle, show maxLen - old.length = 0 by omega, List.take_zero, List.append_nil]
    · have htake_old : old.take maxLen = old := List.take_of_length_le (by omega)
      rw [ite_eq_right hle, htake_old]

def fsaTruncU (modulus : Nat) (a : Int) : Int :=
  if modulus = 0 then 0 else a % Int.ofNat modulus

theorem fsaTruncU_eq_emod (modulus : Nat) (a : Int) (hm : modulus ≠ 0) :
    fsaTruncU modulus a = a % Int.ofNat modulus := by
  unfold fsaTruncU; simp [hm]

/-- Unsigned 32-bit/64-bit bitwise helpers matching C casts in generated expressions. -/
def fsaBitAndU32 (a b : Int) : Int := Int.ofNat (Nat.land (a.toNat % 4294967296) (b.toNat % 4294967296))
def fsaBitAndU64 (a b : Int) : Int := Int.ofNat (Nat.land a.toNat b.toNat)
def fsaBitOr (a b : Int) : Int := Int.ofNat (Nat.lor a.toNat b.toNat)
def fsaShl (a : Int) (shift : Nat) : Int := Int.ofNat (a.toNat <<< shift)
def fsaShr (a : Int) (shift : Nat) : Int := Int.ofNat (a.toNat >>> shift)

theorem fsaBitAndU64_eq_mod (a : Int) (k : Nat) (ha : 0 ≤ a) :
    fsaBitAndU64 a (Int.ofNat (2 ^ k - 1)) = a % Int.ofNat (2 ^ k) := by
  unfold fsaBitAndU64
  change Int.ofNat (a.toNat &&& (2 ^ k - 1)) = a % Int.ofNat (2 ^ k)
  rw [Nat.and_two_pow_sub_one_eq_mod]
  simp only [Int.ofNat_eq_natCast]
  rw [Int.natCast_emod, Int.toNat_of_nonneg ha]

theorem fsaBitAndU32_eq_mod (a : Int) (k : Nat) (ha : 0 ≤ a) (hk : k ≤ 32) :
    fsaBitAndU32 a (Int.ofNat (2 ^ k - 1)) = a % Int.ofNat (2 ^ k) := by
  unfold fsaBitAndU32
  change Int.ofNat ((a.toNat % 4294967296) &&& ((2 ^ k - 1) % 4294967296)) = a % Int.ofNat (2 ^ k)
  have hlt : 2 ^ k - 1 < 4294967296 := by
    have : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hk
    omega
  rw [Nat.mod_eq_of_lt hlt, Nat.and_two_pow_sub_one_eq_mod]
  have hdvd : 2 ^ k ∣ 4294967296 := by
    change 2 ^ k ∣ 2 ^ 32
    exact Nat.pow_dvd_pow 2 hk
  rw [Nat.mod_mod_of_dvd a.toNat hdvd]
  simp only [Int.ofNat_eq_natCast]
  rw [Int.natCast_emod, Int.toNat_of_nonneg ha]

theorem fsaShr_eq_div (a : Int) (k : Nat) (ha : 0 ≤ a) :
    fsaShr a k = a / Int.ofNat (2 ^ k) := by
  unfold fsaShr
  rw [Nat.shiftRight_eq_div_pow]
  simp only [Int.ofNat_eq_natCast]
  rw [Int.natCast_ediv, Int.toNat_of_nonneg ha]

theorem fsaMod8_cascade_eq_mod (x : Int) (h0 : 0 ≤ x) (h1 : x ≤ 255) :
    let x1 := if x ≥ 128 then x - 128 else x
    let x2 := if x1 ≥ 64 then x1 - 64 else x1
    let x3 := if x2 ≥ 32 then x2 - 32 else x2
    let x4 := if x3 ≥ 16 then x3 - 16 else x3
    (if x4 ≥ 8 then x4 - 8 else x4) = x % 8 := by
  dsimp only
  repeat (split <;> try omega)

theorem fsaBitAndU64_7_eq_mod8 (x : Int) (hx : 0 ≤ x) :
    fsaBitAndU64 x 7 = x % 8 := by
  simpa using fsaBitAndU64_eq_mod x 3 hx

theorem fsaMod8_cascade_le_eq_mod (x : Int) (h0 : 0 ≤ x) (h1 : x ≤ 255) :
    (if
        8 ≤
          if
              16 ≤
                if
                    32 ≤
                      if 64 ≤ if 128 ≤ x then x - 128 else x then
                        (if 128 ≤ x then x - 128 else x) - 64
                      else if 128 ≤ x then x - 128 else x then
                  (if 64 ≤ if 128 ≤ x then x - 128 else x then
                      (if 128 ≤ x then x - 128 else x) - 64
                    else if 128 ≤ x then x - 128 else x) - 32
                else
                  if 64 ≤ if 128 ≤ x then x - 128 else x then
                    (if 128 ≤ x then x - 128 else x) - 64
                  else if 128 ≤ x then x - 128 else x then
              (if
                  32 ≤
                    if 64 ≤ if 128 ≤ x then x - 128 else x then
                      (if 128 ≤ x then x - 128 else x) - 64
                    else if 128 ≤ x then x - 128 else x then
                (if 64 ≤ if 128 ≤ x then x - 128 else x then
                    (if 128 ≤ x then x - 128 else x) - 64
                  else if 128 ≤ x then x - 128 else x) - 32
              else
                if 64 ≤ if 128 ≤ x then x - 128 else x then
                  (if 128 ≤ x then x - 128 else x) - 64
                else if 128 ≤ x then x - 128 else x) - 16
            else
              if
                  32 ≤
                    if 64 ≤ if 128 ≤ x then x - 128 else x then
                      (if 128 ≤ x then x - 128 else x) - 64
                    else if 128 ≤ x then x - 128 else x then
                (if 64 ≤ if 128 ≤ x then x - 128 else x then
                    (if 128 ≤ x then x - 128 else x) - 64
                  else if 128 ≤ x then x - 128 else x) - 32
              else
                if 64 ≤ if 128 ≤ x then x - 128 else x then
                  (if 128 ≤ x then x - 128 else x) - 64
                else if 128 ≤ x then x - 128 else x then
        (if
            16 ≤
              if
                  32 ≤
                    if 64 ≤ if 128 ≤ x then x - 128 else x then
                      (if 128 ≤ x then x - 128 else x) - 64
                    else if 128 ≤ x then x - 128 else x then
                (if 64 ≤ if 128 ≤ x then x - 128 else x then
                    (if 128 ≤ x then x - 128 else x) - 64
                  else if 128 ≤ x then x - 128 else x) - 32
              else
                if 64 ≤ if 128 ≤ x then x - 128 else x then
                  (if 128 ≤ x then x - 128 else x) - 64
                else if 128 ≤ x then x - 128 else x then
          (if
              32 ≤
                if 64 ≤ if 128 ≤ x then x - 128 else x then
                  (if 128 ≤ x then x - 128 else x) - 64
                else if 128 ≤ x then x - 128 else x then
            (if 64 ≤ if 128 ≤ x then x - 128 else x then
                (if 128 ≤ x then x - 128 else x) - 64
              else if 128 ≤ x then x - 128 else x) - 32
          else
            if 64 ≤ if 128 ≤ x then x - 128 else x then
              (if 128 ≤ x then x - 128 else x) - 64
            else if 128 ≤ x then x - 128 else x) - 16
        else
          if
              32 ≤
                if 64 ≤ if 128 ≤ x then x - 128 else x then
                  (if 128 ≤ x then x - 128 else x) - 64
                else if 128 ≤ x then x - 128 else x then
            (if 64 ≤ if 128 ≤ x then x - 128 else x then
                (if 128 ≤ x then x - 128 else x) - 64
              else if 128 ≤ x then x - 128 else x) - 32
          else
            if 64 ≤ if 128 ≤ x then x - 128 else x then
              (if 128 ≤ x then x - 128 else x) - 64
            else if 128 ≤ x then x - 128 else x) - 8
      else
        if
            16 ≤
              if
                  32 ≤
                    if 64 ≤ if 128 ≤ x then x - 128 else x then
                      (if 128 ≤ x then x - 128 else x) - 64
                    else if 128 ≤ x then x - 128 else x then
                (if 64 ≤ if 128 ≤ x then x - 128 else x then
                    (if 128 ≤ x then x - 128 else x) - 64
                  else if 128 ≤ x then x - 128 else x) - 32
              else
                if 64 ≤ if 128 ≤ x then x - 128 else x then
                  (if 128 ≤ x then x - 128 else x) - 64
                else if 128 ≤ x then x - 128 else x then
          (if
              32 ≤
                if 64 ≤ if 128 ≤ x then x - 128 else x then
                  (if 128 ≤ x then x - 128 else x) - 64
                else if 128 ≤ x then x - 128 else x then
            (if 64 ≤ if 128 ≤ x then x - 128 else x then
                (if 128 ≤ x then x - 128 else x) - 64
              else if 128 ≤ x then x - 128 else x) - 32
          else
            if 64 ≤ if 128 ≤ x then x - 128 else x then
              (if 128 ≤ x then x - 128 else x) - 64
            else if 128 ≤ x then x - 128 else x) - 16
        else
          if
              32 ≤
                if 64 ≤ if 128 ≤ x then x - 128 else x then
                  (if 128 ≤ x then x - 128 else x) - 64
                else if 128 ≤ x then x - 128 else x then
            (if 64 ≤ if 128 ≤ x then x - 128 else x then
                (if 128 ≤ x then x - 128 else x) - 64
              else if 128 ≤ x then x - 128 else x) - 32
          else
            if 64 ≤ if 128 ≤ x then x - 128 else x then
              (if 128 ≤ x then x - 128 else x) - 64
            else if 128 ≤ x then x - 128 else x) = x % 8 := by
  by_cases h128 : 128 ≤ x <;> simp only [h128, ↓reduceIte]
  · by_cases h64 : 64 ≤ x - 128 <;> simp only [h64, ↓reduceIte]
    · by_cases h32 : 32 ≤ x - 128 - 64 <;> simp only [h32, ↓reduceIte]
      · by_cases h16 : 16 ≤ x - 128 - 64 - 32 <;> simp only [h16, ↓reduceIte]
        · by_cases h8 : 8 ≤ x - 128 - 64 - 32 - 16 <;> simp only [h8, ↓reduceIte] <;> omega
        · by_cases h8 : 8 ≤ x - 128 - 64 - 32 <;> simp only [h8, ↓reduceIte] <;> omega
      · by_cases h16 : 16 ≤ x - 128 - 64 <;> simp only [h16, ↓reduceIte]
        · by_cases h8 : 8 ≤ x - 128 - 64 - 16 <;> simp only [h8, ↓reduceIte] <;> omega
        · by_cases h8 : 8 ≤ x - 128 - 64 <;> simp only [h8, ↓reduceIte] <;> omega
    · by_cases h32 : 32 ≤ x - 128 <;> simp only [h32, ↓reduceIte]
      · by_cases h16 : 16 ≤ x - 128 - 32 <;> simp only [h16, ↓reduceIte]
        · by_cases h8 : 8 ≤ x - 128 - 32 - 16 <;> simp only [h8, ↓reduceIte] <;> omega
        · by_cases h8 : 8 ≤ x - 128 - 32 <;> simp only [h8, ↓reduceIte] <;> omega
      · by_cases h16 : 16 ≤ x - 128 <;> simp only [h16, ↓reduceIte]
        · by_cases h8 : 8 ≤ x - 128 - 16 <;> simp only [h8, ↓reduceIte] <;> omega
        · by_cases h8 : 8 ≤ x - 128 <;> simp only [h8, ↓reduceIte] <;> omega
  · by_cases h64 : 64 ≤ x <;> simp only [h64, ↓reduceIte]
    · by_cases h32 : 32 ≤ x - 64 <;> simp only [h32, ↓reduceIte]
      · by_cases h16 : 16 ≤ x - 64 - 32 <;> simp only [h16, ↓reduceIte]
        · by_cases h8 : 8 ≤ x - 64 - 32 - 16 <;> simp only [h8, ↓reduceIte] <;> omega
        · by_cases h8 : 8 ≤ x - 64 - 32 <;> simp only [h8, ↓reduceIte] <;> omega
      · by_cases h16 : 16 ≤ x - 64 <;> simp only [h16, ↓reduceIte]
        · by_cases h8 : 8 ≤ x - 64 - 16 <;> simp only [h8, ↓reduceIte] <;> omega
        · by_cases h8 : 8 ≤ x - 64 <;> simp only [h8, ↓reduceIte] <;> omega
    · by_cases h32 : 32 ≤ x <;> simp only [h32, ↓reduceIte]
      · by_cases h16 : 16 ≤ x - 32 <;> simp only [h16, ↓reduceIte]
        · by_cases h8 : 8 ≤ x - 32 - 16 <;> simp only [h8, ↓reduceIte] <;> omega
        · by_cases h8 : 8 ≤ x - 32 <;> simp only [h8, ↓reduceIte] <;> omega
      · by_cases h16 : 16 ≤ x <;> simp only [h16, ↓reduceIte]
        · by_cases h8 : 8 ≤ x - 16 <;> simp only [h8, ↓reduceIte] <;> omega
        · by_cases h8 : 8 ≤ x <;> simp only [h8, ↓reduceIte] <;> omega

theorem fsaAdd_eq_or_overflow (a b : Int) (ha : inI64 a) (hb : inI64 b) :
    fsaAdd a b FSA_OK = (a + b, FSA_OK) ∨ fsaAdd a b FSA_OK = (0, FSA_ERR_OVERFLOW) := by
  by_cases h : inI64 (a + b)
  · left; exact fsaAdd_no_overflow a b h
  · right; exact fsaAdd_overflow a b ha hb h

theorem fsaSub_eq_or_overflow (a b : Int) (ha : inI64 a) (hb : inI64 b) :
    fsaSub a b FSA_OK = (a - b, FSA_OK) ∨ fsaSub a b FSA_OK = (0, FSA_ERR_OVERFLOW) := by
  by_cases h : inI64 (a - b)
  · left; exact fsaSub_no_overflow a b h
  · right; exact fsaSub_overflow a b ha hb h

theorem fsaMod8_byte_eq (x : Int) (h0 : 0 ≤ x) (h1 : x ≤ 255) :
    fsaBitAndU64 x 7 =
      (let x1 := if decide (x ≥ 128) = true then x - 128 else x
       let x2 := if decide (x1 ≥ 64) = true then x1 - 64 else x1
       let x3 := if decide (x2 ≥ 32) = true then x2 - 32 else x2
       let x4 := if decide (x3 ≥ 16) = true then x3 - 16 else x3
       if decide (x4 ≥ 8) = true then x4 - 8 else x4) := by
  have h := fsaBitAndU64_eq_mod x 3 h0
  change fsaBitAndU64 x 7 = x % 8 at h
  rw [h]
  simp only [decide_eq_true_eq]
  exact (fsaMod8_cascade_eq_mod x h0 h1).symm

theorem fsaSub_mod8_u16_eq (x : Int) (h0 : 0 ≤ x) (h1 : x ≤ 65535) :
    x - fsaBitAndU64 (fsaBitAndU32 (fsaTruncU 65536 x) 255) 7 = x - x % 8 := by
  have ht : fsaTruncU 65536 x = x := by
    unfold fsaTruncU; simp only [show (65536 : Nat) ≠ 0 by decide, ↓reduceIte, Int.ofNat_eq_natCast]; omega
  rw [ht]
  have h32 := fsaBitAndU32_eq_mod x 8 h0 (by decide)
  change fsaBitAndU32 x 255 = x % 256 at h32
  rw [h32]
  have h64 := fsaBitAndU64_eq_mod (x % 256) 3 (by omega)
  change fsaBitAndU64 (x % 256) 7 = (x % 256) % 8 at h64
  rw [h64]
  omega

theorem fsaDiv16_u16_eq (x : Int) (h0 : 0 ≤ x) (h1 : x ≤ 255) :
    fsaShr (fsaTruncU 65536 (x * 16)) 8 = x / 16 := by
  have ht : fsaTruncU 65536 (x * 16) = x * 16 := by
    unfold fsaTruncU; simp only [show (65536 : Nat) ≠ 0 by decide, ↓reduceIte, Int.ofNat_eq_natCast]; omega
  rw [ht, fsaShr_eq_div (x * 16) 8 (by omega)]
  change (x * 16) / 256 = x / 16
  omega

theorem fsaTruncU8_mul64_eq (x : Int) (_h0 : 0 ≤ x) :
    fsaTruncU 256 (x * 64) = (x * 64) % 256 := by
  unfold fsaTruncU; simp only [show (256 : Nat) ≠ 0 by decide, ↓reduceIte]
  rfl

/-- Mirrors `fsa_seq_dist`, `fsa_seq_add`, `fsa_seq_lt`, `fsa_seq_le`, `fsa_seq_comparable`. -/
def fsaSeqDist (a b : Int) : Int := ((b - a) % 4294967296)
def fsaSeqAdd (a b : Int) : Int := ((a + b) % 4294967296)
def fsaSeqLt (a b : Int) : Int := let d := fsaSeqDist a b; if d > 0 ∧ d < 2147483648 then 1 else 0
def fsaSeqLe (a b : Int) : Int := if fsaSeqDist a b < 2147483648 then 1 else 0
def fsaSeqComparable (a b : Int) : Int := if fsaSeqDist a b ≠ 2147483648 then 1 else 0

theorem fsaSeqDist_eq (a b : ValueOps.Seq32) :
    fsaSeqDist a.val b.val = ValueOps.seqDistance a b := rfl

theorem fsaSeqAdd_eq (a : ValueOps.Seq32) (off : Int) :
    fsaSeqAdd a.val off = (ValueOps.seqAdd a off).val := by
  unfold fsaSeqAdd ValueOps.seqAdd
  dsimp only
  have hnn : 0 ≤ (↑a.val + off) % 4294967296 := Int.emod_nonneg _ (by decide)
  have hlt : (↑a.val + off) % 4294967296 < 4294967296 := Int.emod_lt_of_pos _ (by decide)
  omega

theorem fsaSeqLt_eq (a b : ValueOps.Seq32) :
    (fsaSeqLt a.val b.val != 0) = ValueOps.seqLt a b := by
  unfold fsaSeqLt ValueOps.seqLt fsaSeqDist ValueOps.seqDistance
  by_cases h : ((b.val : Int) - (a.val : Int)) % 4294967296 > 0 ∧ ((b.val : Int) - (a.val : Int)) % 4294967296 < 2147483648 <;> simp [h]

theorem fsaSeqLe_eq (a b : ValueOps.Seq32) :
    (fsaSeqLe a.val b.val != 0) = ValueOps.seqLe a b := by
  unfold fsaSeqLe ValueOps.seqLe fsaSeqDist ValueOps.seqDistance
  by_cases h : ((b.val : Int) - (a.val : Int)) % 4294967296 < 2147483648 <;> simp [h]

theorem fsaSeqComparable_eq (a b : ValueOps.Seq32) :
    (fsaSeqComparable a.val b.val != 0) = ValueOps.seqComparable a b := by
  unfold fsaSeqComparable ValueOps.seqComparable fsaSeqDist ValueOps.seqDistance
  by_cases h : ((b.val : Int) - (a.val : Int)) % 4294967296 ≠ 2147483648 <;> simp [h]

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
