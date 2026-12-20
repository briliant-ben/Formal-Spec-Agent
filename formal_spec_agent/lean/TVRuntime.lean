/- Generic 64-bit signed integer and runtime primitive semantics for c99-lib-v1
   translation validation (`fsa_lib_runtime.h`). No protocol-specific logic. -/
namespace FormalSpecAgent.TVRuntime

def Int64Min : Int := -9223372036854775808
def Int64Max : Int := 9223372036854775807

def inI64 (x : Int) : Prop := Int64Min ≤ x ∧ x ≤ Int64Max

instance decidableInI64 (x : Int) : Decidable (inI64 x) := by
  unfold inI64 Int64Min Int64Max
  infer_instance

def FSA_OK : Int := 0
def FSA_ERR_OVERFLOW : Int := 1
def FSA_ERR_UNCOVERED : Int := 5
def FSA_ERR_CONFLICT : Int := 6
def FSA_ERR_INVARIANT : Int := 7
def FSA_ERR_NONMONOTONIC : Int := 9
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

end FormalSpecAgent.TVRuntime
