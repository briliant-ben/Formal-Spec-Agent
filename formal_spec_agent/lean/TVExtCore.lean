import Foundation
import ValueOps
import TypedIR
import TypedMachine
import BatchMachine
import BatchTotality
import TVRuntime

/- Generic c99-lib-v1 extended EFSM semantics for modules with byte variables,
   event fields, emit buffers, commit-before-emit discipline, guard memoization,
   and shared pure helpers. No protocol-specific logic. -/
namespace FormalSpecAgent.TVExtCore

open FormalSpecAgent
open FormalSpecAgent.TVRuntime
open FormalSpecAgent.TypedIR
open FormalSpecAgent.TypedMachine
open FormalSpecAgent.BatchMachine

inductive CExtVal where
  | int (v : Int)
  | bytes (bs : Bytes)
  deriving DecidableEq, Repr

structure CEmit where
  msgId : Nat
  fields : List CExtVal
  deriving DecidableEq, Repr

structure CExtRuntimeCfg where
  strictArith : Bool
  checkConflicts : Bool
  atomicRollback : Bool
  checkInvariants : Bool
  deriving DecidableEq, Repr

structure CExtMachine where
  state : Nat
  nowMs : Int
  svars : Nat → Int
  bvars : Nat → Bytes
  active : Nat → Bool := fun _ => false
  due : Nat → Int := fun _ => 0

def setExtSVar (m : CExtMachine) (slot : Nat) (val : Int) : CExtMachine :=
  { m with svars := fun i => if i = slot then val else m.svars i }

def setExtBVar (m : CExtMachine) (slot : Nat) (bs : Bytes) : CExtMachine :=
  { m with bvars := fun i => if i = slot then bs else m.bvars i }

def setExtActive (m : CExtMachine) (ti : Nat) (flag : Bool) : CExtMachine :=
  { m with active := fun i => if i = ti then flag else m.active i }

def setExtTimer (m : CExtMachine) (ti : Nat) (flag : Bool) (dueMs : Int) : CExtMachine :=
  { m with
    active := fun i => if i = ti then flag else m.active i,
    due := fun i => if i = ti then dueMs else m.due i }

@[simp] theorem setExtSVar_nowMs (m : CExtMachine) (slot : Nat) (val : Int) :
    (setExtSVar m slot val).nowMs = m.nowMs := rfl
@[simp] theorem setExtBVar_nowMs (m : CExtMachine) (slot : Nat) (bs : Bytes) :
    (setExtBVar m slot bs).nowMs = m.nowMs := rfl
@[simp] theorem setExtActive_nowMs (m : CExtMachine) (ti : Nat) (flag : Bool) :
    (setExtActive m ti flag).nowMs = m.nowMs := rfl
@[simp] theorem setExtTimer_nowMs (m : CExtMachine) (ti : Nat) (flag : Bool) (dueMs : Int) :
    (setExtTimer m ti flag dueMs).nowMs = m.nowMs := rfl

def zeroCExtMachine : CExtMachine :=
  { state := 0, nowMs := 0, svars := fun _ => 0, bvars := fun _ => [],
    active := fun _ => false, due := fun _ => 0 }

/-- Execution environment during one action / guard evaluation: event args + local temporaries. -/
structure CExtEnv where
  evInt : Nat → Int
  evBytes : Nat → Bytes
  locInt : Nat → Int
  locBytes : Nat → Bytes

def setLocInt (env : CExtEnv) (id : Nat) (v : Int) : CExtEnv :=
  { env with locInt := fun i => if i = id then v else env.locInt i }

def setLocBytes (env : CExtEnv) (id : Nat) (bs : Bytes) : CExtEnv :=
  { env with locBytes := fun i => if i = id then bs else env.locBytes i }

mutual
  inductive CExtIExpr where
    | litInt (v : Int)
    | stateVar (slot : Nat)
    | evInt (slot : Nat)
    | locInt (id : Nat)
    | bytesLen (b : CExtBExpr)
    | notE (a : CExtIExpr)
    | negE (a : CExtIExpr)
    | addE (a b : CExtIExpr)
    | subE (a b : CExtIExpr)
    | eqE (a b : CExtIExpr)
    | neE (a b : CExtIExpr)
    | ltE (a b : CExtIExpr)
    | leE (a b : CExtIExpr)
    | gtE (a b : CExtIExpr)
    | geE (a b : CExtIExpr)
    | andE (a b : CExtIExpr)
    | orE (a b : CExtIExpr)
    | iteE (c t e : CExtIExpr)
    | sliceEq (a b : CExtBExpr)
    | rtAdd (a b : CExtIExpr)
    | rtSub (a b : CExtIExpr)
    | rtAddCert (a b : CExtIExpr)
    | rtSubCert (a b : CExtIExpr)
    | mulE (a b : CExtIExpr)
    | minE (a b : CExtIExpr)
    | rtMul (a b : CExtIExpr)
    | rtMulCert (a b : CExtIExpr)
    | rtAt (a : CExtBExpr) (off : CExtIExpr)
    | rtU16be (a : CExtBExpr) (off : CExtIExpr)
    | rtU32be (a : CExtBExpr) (off : CExtIExpr)
    | bitAndU32 (a b : CExtIExpr)
    | bitAndU64 (a b : CExtIExpr)
    | bitOr (a b : CExtIExpr)
    | shl (a : CExtIExpr) (shift : Nat)
    | shr (a : CExtIExpr) (shift : Nat)
    | truncU (modulus : Nat) (a : CExtIExpr)
    | seqAdd (a b : CExtIExpr)
    | seqDist (a b : CExtIExpr)
    | seqComparable (a b : CExtIExpr)
    | seqLt (a b : CExtIExpr)
    | seqLe (a b : CExtIExpr)
    | rtLenCap (a : CExtIExpr)
    | rtCsum (a : CExtBExpr)
    | rtCsumv (parts : List CExtBExpr)
    | memoI (slot : Nat) (body : CExtIExpr)
    deriving Repr

  inductive CExtBExpr where
    | litBytes (bs : Bytes)
    | bvar (slot : Nat)
    | evBytes (slot : Nat)
    | locBytes (id : Nat)
    | iteB (c : CExtIExpr) (t e : CExtBExpr)
    | rtSlice (a : CExtBExpr) (off cnt : CExtIExpr)
    | rtConcatv (parts : List CExtBExpr)
    | pack8 (a : CExtIExpr)
    | pack16 (a : CExtIExpr)
    | pack32 (a : CExtIExpr)
    | packParts (elems : List (CExtIExpr × Nat))
    deriving Repr
end

/-- Value-kind tag matching `enum fsa_kind` in `fsa_lib_runtime.h`. -/
def KIND_INT : Nat := 0
def KIND_BOOL : Nat := 1
def KIND_SEQ32 : Nat := 2
def KIND_BYTES : Nat := 3
def KIND_STRING : Nat := 4

inductive CExtFieldExpr where
  | iVal (e : CExtIExpr)
  | bVal (e : CExtBExpr)
  deriving Repr

inductive CExtStmt where
  | assignSVar (slot : Nat) (rhs : CExtIExpr)
  | assignBVar (slot : Nat) (rhs : CExtBExpr)
  | appendBVar (slot : Nat) (rhs : CExtBExpr) (maxLen : Nat)
  | ifAppendBVar (cond : CExtIExpr) (slot : Nat) (rhs : CExtBExpr) (maxLen : Nat)
  | zeroSVars (slots : List Nat)
  | letInt (id : Nat) (rhs : CExtIExpr)
  | letBytes (id : Nat) (rhs : CExtBExpr)
  | pushEmit (msgId : Nat) (fields : List CExtFieldExpr)
  | armTimer (ti : Nat) (delay : CExtIExpr)
  | cancelTimer (ti : Nat)
  deriving Repr

structure CExtModule where
  numStates : Nat
  numSVars : Nat
  numBVars : Nat
  numEvents : Nat
  numMessages : Nat
  numRules : Nat
  byteCap : Nat
  bvarCaps : List Nat
  eventOrigin : List Nat
  eventNfields : List Nat
  eventKinds : List (List Nat)
  commitBeforeEmit : Bool
  invariants : List CExtIExpr
  guards : List CExtIExpr
  actions : List (List CExtStmt)
  ruleGidx : List Nat
  ruleAidx : List Nat
  ruleToState : List Nat
  bktRules : List Nat
  bktOff : List Nat
  bktLen : List Nat
  seBkt : List (List Int)
  numTimers : Nat := 0
  timerEvents : List Nat := []
  timerNames : List String := []
  cToIrTimer : List Nat := []
  dueGtStrict : Bool := true
  tieBreakLt : Bool := true
  maxTimerSteps : Nat := 4096
  expiringCancelsActive : Bool := true
  deriving Repr

/-- Guard memoization cache state (`valid` mask + cached `Int` values). -/
structure MemoState where
  valid : Nat → Bool
  vals : Nat → Int

def emptyMemo : MemoState := { valid := fun _ => false, vals := fun _ => 0 }

def setMemo (ms : MemoState) (slot : Nat) (v : Int) : MemoState :=
  { valid := fun i => if i = slot then true else ms.valid i,
    vals := fun i => if i = slot then v else ms.vals i }

def evalPackElems (evalI : CExtIExpr → Option (Int × Int)) :
    List (CExtIExpr × Nat) → Option (Bytes × Int)
  | [] => some ([], FSA_OK)
  | (e, shift) :: rest => do
      let (ve, _) ← evalI e
      let (tl, _) ← evalPackElems evalI rest
      some (fsaByteExtract ve shift :: tl, FSA_OK)

mutual
  def evalExtI (cfg : CExtRuntimeCfg) (byteCap : Nat) (m : CExtMachine) (env : CExtEnv)
      (err : Int) (e : CExtIExpr) : Option (Int × Int) :=
    match e with
    | .litInt v => some (v, err)
    | .stateVar slot => some (m.svars slot, err)
    | .evInt slot => some (env.evInt slot, err)
    | .locInt id => some (env.locInt id, err)
    | .bytesLen b => do
        let (bs, e1) ← evalExtB cfg byteCap m env err b
        some (Int.ofNat bs.length, e1)
    | .notE a => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        some (if va == 0 then 1 else 0, e1)
    | .negE a => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        if inI64 (-va) then some (-va, e1) else none
    | .addE a b => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        let (vb, e2) ← evalExtI cfg byteCap m env e1 b
        if inI64 va ∧ inI64 vb ∧ inI64 (va + vb) then some (va + vb, e2) else none
    | .subE a b => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        let (vb, e2) ← evalExtI cfg byteCap m env e1 b
        if inI64 va ∧ inI64 vb ∧ inI64 (va - vb) then some (va - vb, e2) else none
    | .eqE a b => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        let (vb, e2) ← evalExtI cfg byteCap m env e1 b
        some (if va == vb then 1 else 0, e2)
    | .neE a b => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        let (vb, e2) ← evalExtI cfg byteCap m env e1 b
        some (if va != vb then 1 else 0, e2)
    | .ltE a b => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        let (vb, e2) ← evalExtI cfg byteCap m env e1 b
        some (if va < vb then 1 else 0, e2)
    | .leE a b => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        let (vb, e2) ← evalExtI cfg byteCap m env e1 b
        some (if va ≤ vb then 1 else 0, e2)
    | .gtE a b => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        let (vb, e2) ← evalExtI cfg byteCap m env e1 b
        some (if va > vb then 1 else 0, e2)
    | .geE a b => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        let (vb, e2) ← evalExtI cfg byteCap m env e1 b
        some (if va ≥ vb then 1 else 0, e2)
    | .andE a b => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        if va == 0 then some (0, e1)
        else
          let (vb, e2) ← evalExtI cfg byteCap m env e1 b
          some (if vb != 0 then 1 else 0, e2)
    | .orE a b => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        if va != 0 then some (1, e1)
        else
          let (vb, e2) ← evalExtI cfg byteCap m env e1 b
          some (if vb != 0 then 1 else 0, e2)
    | .iteE c t f => do
        let (vc, e1) ← evalExtI cfg byteCap m env err c
        if vc != 0 then evalExtI cfg byteCap m env e1 t else evalExtI cfg byteCap m env e1 f
    | .sliceEq a b => do
        let (ba, e1) ← evalExtB cfg byteCap m env err a
        let (bb, e2) ← evalExtB cfg byteCap m env e1 b
        some (if fsaSliceEq ba bb then 1 else 0, e2)
    | .rtAdd a b => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        let (vb, e2) ← evalExtI cfg byteCap m env e1 b
        some (fsaAdd va vb e2)
    | .rtSub a b => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        let (vb, e2) ← evalExtI cfg byteCap m env e1 b
        some (fsaSub va vb e2)
    | .rtAddCert a b => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        let (vb, e2) ← evalExtI cfg byteCap m env e1 b
        if cfg.strictArith then some (fsaAdd va vb e2) else fsaAddCertFast va vb e2
    | .rtSubCert a b => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        let (vb, e2) ← evalExtI cfg byteCap m env e1 b
        if cfg.strictArith then some (fsaSub va vb e2) else fsaSubCertFast va vb e2
    | .mulE a b => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        let (vb, e2) ← evalExtI cfg byteCap m env e1 b
        if inI64 va ∧ inI64 vb ∧ inI64 (va * vb) then some (va * vb, e2) else none
    | .minE a b => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        let (vb, e2) ← evalExtI cfg byteCap m env e1 b
        some (fsaMin va vb, e2)
    | .rtMul a b => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        let (vb, e2) ← evalExtI cfg byteCap m env e1 b
        some (fsaMul va vb e2)
    | .rtMulCert a b => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        let (vb, e2) ← evalExtI cfg byteCap m env e1 b
        if cfg.strictArith then some (fsaMul va vb e2) else fsaMulCertFast va vb e2
    | .rtAt a off => do
        let (ba, e1) ← evalExtB cfg byteCap m env err a
        let (vo, e2) ← evalExtI cfg byteCap m env e1 off
        some (fsaAtOrZero byteCap ba vo e2)
    | .rtU16be a off => do
        let (ba, e1) ← evalExtB cfg byteCap m env err a
        let (vo, e2) ← evalExtI cfg byteCap m env e1 off
        some (fsaReadU16be byteCap ba vo e2)
    | .rtU32be a off => do
        let (ba, e1) ← evalExtB cfg byteCap m env err a
        let (vo, e2) ← evalExtI cfg byteCap m env e1 off
        some (fsaReadU32be byteCap ba vo e2)
    | .bitAndU32 a b => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        let (vb, e2) ← evalExtI cfg byteCap m env e1 b
        some (fsaBitAndU32 va vb, e2)
    | .bitAndU64 a b => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        let (vb, e2) ← evalExtI cfg byteCap m env e1 b
        some (fsaBitAndU64 va vb, e2)
    | .bitOr a b => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        let (vb, e2) ← evalExtI cfg byteCap m env e1 b
        some (fsaBitOr va vb, e2)
    | .shl a sh => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        some (fsaShl va sh, e1)
    | .shr a sh => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        some (fsaShr va sh, e1)
    | .truncU modulus a => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        some (fsaTruncU modulus va, e1)
    | .seqAdd a b => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        let (vb, e2) ← evalExtI cfg byteCap m env e1 b
        some (fsaSeqAdd va vb, e2)
    | .seqDist a b => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        let (vb, e2) ← evalExtI cfg byteCap m env e1 b
        some (fsaSeqDist va vb, e2)
    | .seqComparable a b => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        let (vb, e2) ← evalExtI cfg byteCap m env e1 b
        some (fsaSeqComparable va vb, e2)
    | .seqLt a b => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        let (vb, e2) ← evalExtI cfg byteCap m env e1 b
        some (fsaSeqLt va vb, e2)
    | .seqLe a b => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        let (vb, e2) ← evalExtI cfg byteCap m env e1 b
        some (fsaSeqLe va vb, e2)
    | .rtLenCap a => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        some (fsaLenCap byteCap va e1)
    | .rtCsum a => do
        let (ba, e1) ← evalExtB cfg byteCap m env err a
        some (fsaChecksum16v byteCap [ba] e1)
    | .rtCsumv parts => do
        let (ps, e1) ← evalExtBList cfg byteCap m env err parts
        some (fsaChecksum16v byteCap ps e1)
    | .memoI _ body => evalExtI cfg byteCap m env err body

  def evalExtB (cfg : CExtRuntimeCfg) (byteCap : Nat) (m : CExtMachine) (env : CExtEnv)
      (err : Int) (e : CExtBExpr) : Option (Bytes × Int) :=
    match e with
    | .litBytes bs => some (bs, err)
    | .bvar slot => some (m.bvars slot, err)
    | .evBytes slot => some (env.evBytes slot, err)
    | .locBytes id => some (env.locBytes id, err)
    | .iteB c t f => do
        let (vc, e1) ← evalExtI cfg byteCap m env err c
        if vc != 0 then evalExtB cfg byteCap m env e1 t else evalExtB cfg byteCap m env e1 f
    | .rtSlice a off cnt => do
        let (ba, e1) ← evalExtB cfg byteCap m env err a
        let (vo, e2) ← evalExtI cfg byteCap m env e1 off
        let (vc, e3) ← evalExtI cfg byteCap m env e2 cnt
        some (fsaSliceSub byteCap ba vo vc e3)
    | .rtConcatv parts => do
        let (ps, e1) ← evalExtBList cfg byteCap m env err parts
        some (fsaConcatv byteCap ps e1)
    | .pack8 a => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        some (fsaPack8 va, e1)
    | .pack16 a => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        some (fsaPack16 va, e1)
    | .pack32 a => do
        let (va, e1) ← evalExtI cfg byteCap m env err a
        some (fsaPack32 va, e1)
    | .packParts elems =>
        evalExtPackList cfg byteCap m env err elems

  def evalExtPackList (cfg : CExtRuntimeCfg) (byteCap : Nat) (m : CExtMachine) (env : CExtEnv)
      (err : Int) (elems : List (CExtIExpr × Nat)) : Option (Bytes × Int) :=
    match elems with
    | [] => some ([], err)
    | (ei, sh) :: rest => do
        let (ve, e1) ← evalExtI cfg byteCap m env err ei
        let (tl, e2) ← evalExtPackList cfg byteCap m env e1 rest
        some (fsaByteExtract ve sh :: tl, e2)

  def evalExtBList (cfg : CExtRuntimeCfg) (byteCap : Nat) (m : CExtMachine) (env : CExtEnv)
      (err : Int) (parts : List CExtBExpr) : Option (List Bytes × Int) :=
    match parts with
    | [] => some ([], err)
    | hd :: tl => do
        let (bh, e1) ← evalExtB cfg byteCap m env err hd
        let (bt, e2) ← evalExtBList cfg byteCap m env e1 tl
        some (bh :: bt, e2)
end

/-- Soundness of pure guard memoization: a valid cached entry equals fresh evaluation when `err = FSA_OK`. -/
theorem evalExtMemo_sound (cfg : CExtRuntimeCfg) (byteCap : Nat) (m : CExtMachine) (env : CExtEnv)
    (ms : MemoState) (slot : Nat) (body : CExtIExpr)
    (hvalid : ms.valid slot = true → evalExtI cfg byteCap m env FSA_OK body = some (ms.vals slot, FSA_OK))
    (hmem : ms.valid slot = true) :
    evalExtI cfg byteCap m env FSA_OK (.memoI slot body) = some (ms.vals slot, FSA_OK) := by
  simpa [evalExtI] using hvalid hmem

def evalExtFields (cfg : CExtRuntimeCfg) (byteCap : Nat) (m : CExtMachine) (env : CExtEnv)
    (err : Int) : List CExtFieldExpr → Option (List CExtVal × Int)
  | [] => some ([], err)
  | .iVal e :: rest => do
      let (v, e1) ← evalExtI cfg byteCap m env err e
      let (tl, e2) ← evalExtFields cfg byteCap m env e1 rest
      some (.int v :: tl, e2)
  | .bVal e :: rest => do
      let (bs, e1) ← evalExtB cfg byteCap m env err e
      let (tl, e2) ← evalExtFields cfg byteCap m env e1 rest
      some (.bytes bs :: tl, e2)

def evalExtStmts (cfg : CExtRuntimeCfg) (cm : CExtModule) (m : CExtMachine) (env : CExtEnv)
    (emits : List CEmit) (err : Int) : List CExtStmt → Option (CExtMachine × List CEmit × Int)
  | [] => some (m, emits, err)
  | .assignSVar slot rhs :: rest => do
      let (v, e1) ← evalExtI cfg cm.byteCap m env err rhs
      evalExtStmts cfg cm (setExtSVar m slot v) env emits e1 rest
  | .assignBVar slot rhs :: rest => do
      let (bs, e1) ← evalExtB cfg cm.byteCap m env err rhs
      let cap := cm.bvarCaps.getD slot 0
      let (bs', e2) := fsaAssignBvar cap (m.bvars slot) bs e1
      evalExtStmts cfg cm (setExtBVar m slot bs') env emits e2 rest
  | .appendBVar slot rhs maxLen :: rest => do
      let (bs, e1) ← evalExtB cfg cm.byteCap m env err rhs
      let cap := cm.bvarCaps.getD slot 0
      let (bs', e2) := fsaAppendBvar cm.byteCap cap maxLen (m.bvars slot) bs e1
      evalExtStmts cfg cm (setExtBVar m slot bs') env emits e2 rest
  | .ifAppendBVar cond slot rhs maxLen :: rest => do
      let (vc, e1) ← evalExtI cfg cm.byteCap m env err cond
      if vc != 0 then
        let (bs, e2) ← evalExtB cfg cm.byteCap m env e1 rhs
        let cap := cm.bvarCaps.getD slot 0
        let (bs', e3) := fsaAppendBvar cm.byteCap cap maxLen (m.bvars slot) bs e2
        evalExtStmts cfg cm (setExtBVar m slot bs') env emits e3 rest
      else
        evalExtStmts cfg cm m env emits e1 rest
  | .zeroSVars slots :: rest =>
      let m' := slots.foldl (fun acc sl => setExtSVar acc sl 0) m
      evalExtStmts cfg cm m' env emits err rest
  | .letInt id rhs :: rest => do
      let (v, e1) ← evalExtI cfg cm.byteCap m env err rhs
      evalExtStmts cfg cm m (setLocInt env id v) emits e1 rest
  | .letBytes id rhs :: rest => do
      let (bs, e1) ← evalExtB cfg cm.byteCap m env err rhs
      evalExtStmts cfg cm m (setLocBytes env id bs) emits e1 rest
  | .pushEmit msgId fields :: rest => do
      if err ≠ FSA_OK then
        evalExtStmts cfg cm m env emits err rest
      else
        let (fs, e1) ← evalExtFields cfg cm.byteCap m env err fields
        if e1 ≠ FSA_OK then
          evalExtStmts cfg cm m env emits e1 rest
        else
          evalExtStmts cfg cm m env (emits ++ [{ msgId := msgId, fields := fs }]) e1 rest
  | .armTimer ti delay :: rest => do
      let (vd, e1) ← evalExtI cfg cm.byteCap m env err delay
      let (act', due', e2) := fsaArmTimerVal m.nowMs vd e1 (m.active ti) (m.due ti)
      evalExtStmts cfg cm (setExtTimer m ti act' due') env emits e2 rest
  | .cancelTimer ti :: rest =>
      evalExtStmts cfg cm (setExtActive m ti false) env emits err rest

def evalExtInvs (cfg : CExtRuntimeCfg) (byteCap : Nat) (m : CExtMachine) (env : CExtEnv)
    (err : Int) : List CExtIExpr → Option (Bool × Int)
  | [] => some (err == FSA_OK, err)
  | inv :: rest => do
      let (v, e1) ← evalExtI cfg byteCap m env err inv
      if v == 0 then
        some (false, if e1 == FSA_OK then FSA_ERR_INVARIANT else e1)
      else if e1 != FSA_OK then
        some (false, e1)
      else
        evalExtInvs cfg byteCap m env e1 rest

def evalExtGuard (cfg : CExtRuntimeCfg) (cm : CExtModule) (m : CExtMachine) (env : CExtEnv)
    (err : Int) (gidx : Nat) : Option (Bool × Int) :=
  match cm.guards[gidx]? with
  | none => some (false, err)
  | some g => do
      let (v, e1) ← evalExtI cfg cm.byteCap m env err g
      some (v != 0, e1)

def emptyEnv : CExtEnv :=
  { evInt := fun _ => 0, evBytes := fun _ => [], locInt := fun _ => 0, locBytes := fun _ => [] }

/-- Mirrors `<pfx>_run_action` with explicit `commitBeforeEmit` discipline.
    When `commitBeforeEmit = true`, pending emits are flushed strictly after error and
    invariant checks succeed; on failure the emitted list is guaranteed `[]`. -/
def evalExtRunAction (cfg : CExtRuntimeCfg) (cm : CExtModule) (m : CExtMachine) (env : CExtEnv)
    (err : Int) (aidx nextSt : Nat) : Option (Bool × CExtMachine × List CEmit × Int) :=
  match cm.actions[aidx]? with
  | none => some (false, m, [], FSA_ERR_INVALID_ARG)
  | some stmts => do
      let (m1, pending, e1) ← evalExtStmts cfg cm m env [] err stmts
      let flushedOnFail := if cm.commitBeforeEmit then [] else pending
      if e1 != FSA_OK then
        some (false, m1, flushedOnFail, e1)
      else
        let m2 := { m1 with state := nextSt }
        if cfg.checkInvariants then
          let (okInv, e2) ← evalExtInvs cfg cm.byteCap m2 emptyEnv e1 cm.invariants
          if !okInv then
            some (false, m2, flushedOnFail, e2)
          else
            some (true, m2, pending, e2)
        else
          some (true, m2, pending, e1)

/-- Generic structural commit-before-emit theorem:
    if `commitBeforeEmit = true`, any failing `evalExtRunAction` releases zero external emits. -/
theorem commit_before_emit_empty_on_err (cfg : CExtRuntimeCfg) (cm : CExtModule)
    (m m' : CExtMachine) (env : CExtEnv) (err err' : Int) (aidx nextSt : Nat) (emits : List CEmit)
    (hcbe : cm.commitBeforeEmit = true)
    (hrun : evalExtRunAction cfg cm m env err aidx nextSt = some (false, m', emits, err')) :
    emits = [] := by
  unfold evalExtRunAction at hrun
  cases hact : cm.actions[aidx]? with
  | none =>
      simp only [hact, Option.some.injEq, Prod.mk.injEq] at hrun
      exact hrun.2.2.1.symm
  | some stmts =>
      simp only [hact, hcbe, ↓reduceIte, bind, Option.bind] at hrun
      cases hst : evalExtStmts cfg cm m env [] err stmts with
      | none => simp [hst] at hrun
      | some res =>
          rcases res with ⟨m1, pending, e1⟩
          simp only [hst] at hrun
          split at hrun
          · simp only [Option.some.injEq, Prod.mk.injEq] at hrun
            exact hrun.2.2.1.symm
          · split at hrun
            · cases hinv : evalExtInvs cfg cm.byteCap { m1 with state := nextSt } emptyEnv e1 cm.invariants with
              | none => simp [hinv] at hrun
              | some ires =>
                  rcases ires with ⟨okInv, e2⟩
                  simp only [hinv] at hrun
                  split at hrun
                  · simp only [Option.some.injEq, Prod.mk.injEq] at hrun
                    exact hrun.2.2.1.symm
                  · simp at hrun
            · simp at hrun

def evalExtBucketAux (cfg : CExtRuntimeCfg) (cm : CExtModule) (m : CExtMachine) (env : CExtEnv)
    (err : Int) (rlist : List Nat) (matchIdx count : Int) : Option (Int × Int × Int) :=
  match rlist with
  | [] => some (matchIdx, count, err)
  | r :: rest => do
      let gidx := cm.ruleGidx.getD r 0
      let (hit, e1) ← evalExtGuard cfg cm m env err gidx
      if hit then
        if cfg.checkConflicts then
          evalExtBucketAux cfg cm m env e1 rest (Int.ofNat r) (count + 1)
        else
          some (Int.ofNat r, count, e1)
      else
        evalExtBucketAux cfg cm m env e1 rest matchIdx count

private theorem fsa_err_pres_add (a b err : Int) (hne : err ≠ FSA_OK) :
    (fsaAdd a b err).2 = err := by
  unfold fsaAdd FSA_OK at *; split <;> simp_all

private theorem fsa_err_pres_sub (a b err : Int) (hne : err ≠ FSA_OK) :
    (fsaSub a b err).2 = err := by
  unfold fsaSub FSA_OK at *; split <;> simp_all

private theorem fsa_err_pres_mul (a b err : Int) (hne : err ≠ FSA_OK) :
    (fsaMul a b err).2 = err := by
  unfold fsaMul FSA_OK at *; split <;> simp_all

private theorem fsa_err_pres_at (cap : Nat) (bs : Bytes) (off err : Int) (hne : err ≠ FSA_OK) :
    (fsaAtOrZero cap bs off err).2 = err := by
  unfold fsaAtOrZero FSA_OK at *
  split
  · simp_all
  · split
    · rfl
    · cases bs[off.toNat]? <;> rfl

private theorem fsa_err_pres_u16 (cap : Nat) (bs : Bytes) (off err : Int) (hne : err ≠ FSA_OK) :
    (fsaReadU16be cap bs off err).2 = err := by
  unfold fsaReadU16be
  have h1 := fsa_err_pres_at cap bs off err hne
  have h2 := fsa_err_pres_add off 1 (fsaAtOrZero cap bs off err).2 (by rwa [h1])
  have h3 := fsa_err_pres_at cap bs (fsaAdd off 1 (fsaAtOrZero cap bs off err).2).1
    (fsaAdd off 1 (fsaAtOrZero cap bs off err).2).2 (by rw [h2, h1]; exact hne)
  rw [h3, h2, h1]

private theorem fsa_err_pres_u32 (cap : Nat) (bs : Bytes) (off err : Int) (hne : err ≠ FSA_OK) :
    (fsaReadU32be cap bs off err).2 = err := by
  unfold fsaReadU32be
  have h1 := fsa_err_pres_u16 cap bs off err hne
  have h2 := fsa_err_pres_add off 2 (fsaReadU16be cap bs off err).2 (by rwa [h1])
  have h3 := fsa_err_pres_u16 cap bs (fsaAdd off 2 (fsaReadU16be cap bs off err).2).1
    (fsaAdd off 2 (fsaReadU16be cap bs off err).2).2 (by rw [h2, h1]; exact hne)
  rw [h3, h2, h1]

private theorem fsa_err_pres_slice (cap : Nat) (bs : Bytes) (off cnt err : Int) (hne : err ≠ FSA_OK) :
    (fsaSliceSub cap bs off cnt err).2 = err := by
  unfold fsaSliceSub FSA_OK at *; split <;> simp_all

private theorem fsa_err_pres_concatv (cap : Nat) (ps : List Bytes) (err : Int) (hne : err ≠ FSA_OK) :
    (fsaConcatv cap ps err).2 = err := by
  unfold fsaConcatv; simp [hne]

private theorem fsa_err_pres_csumv (cap : Nat) (ps : List Bytes) (err : Int) (hne : err ≠ FSA_OK) :
    (fsaChecksum16v cap ps err).2 = err := by
  unfold fsaChecksum16v; simp [hne]

private theorem fsa_err_pres_lencap (cap : Nat) (v err : Int) (hne : err ≠ FSA_OK) :
    (fsaLenCap cap v err).2 = err := by
  unfold fsaLenCap; simp [hne]

mutual
  theorem evalExtI_preserves_err (cfg : CExtRuntimeCfg) (byteCap : Nat) (m : CExtMachine)
      (env : CExtEnv) (err : Int) (hne : err ≠ FSA_OK) (e : CExtIExpr) {v e' : Int}
      (h : evalExtI cfg byteCap m env err e = some (v, e')) : e' = err := by
    cases e with
    | litInt _ | stateVar _ | evInt _ | locInt _ => simp [evalExtI] at h; exact h.2.symm
    | bytesLen b =>
      unfold evalExtI at h
      cases hb : evalExtB cfg byteCap m env err b with
      | none => simp [hb] at h
      | some p => simp [hb] at h; rw [← h.2]; exact evalExtB_preserves_err cfg byteCap m env err hne b hb
    | notE a | negE a | shl a _ | shr a _ | truncU _ a | memoI _ a =>
      unfold evalExtI at h
      cases ha : evalExtI cfg byteCap m env err a with
      | none => simp [ha] at h
      | some p =>
        simp [ha] at h
        have hp := evalExtI_preserves_err cfg byteCap m env err hne a ha
        first
        | (exact (congrArg Prod.snd h).symm.trans hp)
        | (exact h.2.symm.trans hp)
        | (exact h.2.2.symm.trans hp)
    | rtLenCap a =>
      unfold evalExtI at h
      cases ha : evalExtI cfg byteCap m env err a with
      | none => simp [ha] at h
      | some p =>
        simp only [ha, Option.bind, Bind.bind, Option.some.injEq] at h
        have hp := evalExtI_preserves_err cfg byteCap m env err hne a ha
        have h2 := congrArg Prod.snd h; dsimp only at h2
        rw [← h2, fsa_err_pres_lencap _ _ _ (by rwa [hp]), hp]
    | rtCsum a =>
      unfold evalExtI at h
      cases ha : evalExtB cfg byteCap m env err a with
      | none => simp [ha] at h
      | some p =>
        simp only [ha, Option.bind, Bind.bind, Option.some.injEq] at h
        have hp := evalExtB_preserves_err cfg byteCap m env err hne a ha
        have h2 := congrArg Prod.snd h; dsimp only at h2
        rw [← h2, fsa_err_pres_csumv _ _ _ (by rwa [hp]), hp]
    | rtCsumv ps =>
      unfold evalExtI at h
      cases ha : evalExtBList cfg byteCap m env err ps with
      | none => simp [ha] at h
      | some p =>
        simp only [ha, Option.bind, Bind.bind, Option.some.injEq] at h
        have hp := evalExtBList_preserves_err cfg byteCap m env err hne ps ha
        have h2 := congrArg Prod.snd h; dsimp only at h2
        rw [← h2, fsa_err_pres_csumv _ _ _ (by rwa [hp]), hp]
    | rtAt a off =>
      unfold evalExtI at h
      cases ha : evalExtB cfg byteCap m env err a with
      | none => simp [ha] at h
      | some p1 =>
        simp only [ha, Option.bind, Bind.bind] at h
        have hp1 := evalExtB_preserves_err cfg byteCap m env err hne a ha
        cases ho : evalExtI cfg byteCap m env p1.2 off with
        | none => simp [ho] at h
        | some p2 =>
          simp only [ho, Option.some.injEq] at h
          have hp2 := evalExtI_preserves_err cfg byteCap m env p1.2 (by rwa [hp1]) off ho
          have h2 := congrArg Prod.snd h; dsimp only at h2
          rw [← h2, fsa_err_pres_at _ _ _ _ (by rw [hp2, hp1]; exact hne), hp2, hp1]
    | rtU16be a off =>
      unfold evalExtI at h
      cases ha : evalExtB cfg byteCap m env err a with
      | none => simp [ha] at h
      | some p1 =>
        simp only [ha, Option.bind, Bind.bind] at h
        have hp1 := evalExtB_preserves_err cfg byteCap m env err hne a ha
        cases ho : evalExtI cfg byteCap m env p1.2 off with
        | none => simp [ho] at h
        | some p2 =>
          simp only [ho, Option.some.injEq] at h
          have hp2 := evalExtI_preserves_err cfg byteCap m env p1.2 (by rwa [hp1]) off ho
          have h2 := congrArg Prod.snd h; dsimp only at h2
          rw [← h2, fsa_err_pres_u16 _ _ _ _ (by rw [hp2, hp1]; exact hne), hp2, hp1]
    | rtU32be a off =>
      unfold evalExtI at h
      cases ha : evalExtB cfg byteCap m env err a with
      | none => simp [ha] at h
      | some p1 =>
        simp only [ha, Option.bind, Bind.bind] at h
        have hp1 := evalExtB_preserves_err cfg byteCap m env err hne a ha
        cases ho : evalExtI cfg byteCap m env p1.2 off with
        | none => simp [ho] at h
        | some p2 =>
          simp only [ho, Option.some.injEq] at h
          have hp2 := evalExtI_preserves_err cfg byteCap m env p1.2 (by rwa [hp1]) off ho
          have h2 := congrArg Prod.snd h; dsimp only at h2
          rw [← h2, fsa_err_pres_u32 _ _ _ _ (by rw [hp2, hp1]; exact hne), hp2, hp1]
    | sliceEq a b =>
      unfold evalExtI at h
      cases ha : evalExtB cfg byteCap m env err a with
      | none => simp [ha] at h
      | some p1 =>
        simp only [ha, Option.bind, Bind.bind] at h
        have hp1 := evalExtB_preserves_err cfg byteCap m env err hne a ha
        cases hb : evalExtB cfg byteCap m env p1.2 b with
        | none => simp [hb] at h
        | some p2 =>
          simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
          have hp2 := evalExtB_preserves_err cfg byteCap m env p1.2 (by rwa [hp1]) b hb
          rw [← h.2, hp2, hp1]
    | iteE c t f =>
      unfold evalExtI at h
      cases hc : evalExtI cfg byteCap m env err c with
      | none => simp [hc] at h
      | some p1 =>
        simp only [hc, Option.bind, Bind.bind] at h
        have hp1 := evalExtI_preserves_err cfg byteCap m env err hne c hc
        split at h
        · exact (evalExtI_preserves_err cfg byteCap m env p1.2 (by rwa [hp1]) t h).trans hp1
        · exact (evalExtI_preserves_err cfg byteCap m env p1.2 (by rwa [hp1]) f h).trans hp1
    | andE a b | orE a b =>
      unfold evalExtI at h
      cases ha : evalExtI cfg byteCap m env err a with
      | none => simp [ha] at h
      | some p1 =>
        simp only [ha, Option.bind, Bind.bind] at h
        have hp1 := evalExtI_preserves_err cfg byteCap m env err hne a ha
        split at h
        · simp at h; rw [← h.2, hp1]
        · cases hb : evalExtI cfg byteCap m env p1.2 b with
          | none => simp [hb] at h
          | some p2 =>
            simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
            have hp2 := evalExtI_preserves_err cfg byteCap m env p1.2 (by rwa [hp1]) b hb
            rw [← h.2, hp2, hp1]
    | addE a b | subE a b | mulE a b | eqE a b | neE a b | ltE a b | leE a b | gtE a b | geE a b
    | minE a b | bitAndU32 a b | bitAndU64 a b | bitOr a b
    | seqAdd a b | seqDist a b | seqComparable a b | seqLt a b | seqLe a b =>
      unfold evalExtI at h
      cases ha : evalExtI cfg byteCap m env err a with
      | none => simp [ha] at h
      | some p1 =>
        simp only [ha, Option.bind, Bind.bind] at h
        have hp1 := evalExtI_preserves_err cfg byteCap m env err hne a ha
        cases hb : evalExtI cfg byteCap m env p1.2 b with
        | none => simp [hb] at h
        | some p2 =>
          simp only [hb] at h
          have hp2 := evalExtI_preserves_err cfg byteCap m env p1.2 (by rwa [hp1]) b hb
          first
          | (simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2, hp2, hp1])
          | (split at h <;> simp_all)
    | rtAdd a b | rtSub a b | rtMul a b =>
      unfold evalExtI at h
      cases ha : evalExtI cfg byteCap m env err a with
      | none => simp [ha] at h
      | some p1 =>
        simp only [ha, Option.bind, Bind.bind] at h
        have hp1 := evalExtI_preserves_err cfg byteCap m env err hne a ha
        cases hb : evalExtI cfg byteCap m env p1.2 b with
        | none => simp [hb] at h
        | some p2 =>
          simp only [hb, Option.some.injEq] at h
          have hp2 := evalExtI_preserves_err cfg byteCap m env p1.2 (by rwa [hp1]) b hb
          have h2 := congrArg Prod.snd h; dsimp only at h2
          first
          | rw [← h2, fsa_err_pres_add _ _ _ (by rw [hp2, hp1]; exact hne), hp2, hp1]
          | rw [← h2, fsa_err_pres_sub _ _ _ (by rw [hp2, hp1]; exact hne), hp2, hp1]
          | rw [← h2, fsa_err_pres_mul _ _ _ (by rw [hp2, hp1]; exact hne), hp2, hp1]
    | rtAddCert a b | rtSubCert a b | rtMulCert a b =>
      unfold evalExtI at h
      cases ha : evalExtI cfg byteCap m env err a with
      | none => simp [ha] at h
      | some p1 =>
        simp only [ha, Option.bind, Bind.bind] at h
        have hp1 := evalExtI_preserves_err cfg byteCap m env err hne a ha
        cases hb : evalExtI cfg byteCap m env p1.2 b with
        | none => simp [hb] at h
        | some p2 =>
          simp only [hb] at h
          have hp2 := evalExtI_preserves_err cfg byteCap m env p1.2 (by rwa [hp1]) b hb
          split at h
          · simp only [Option.some.injEq] at h
            have h2 := congrArg Prod.snd h; dsimp only at h2
            first
            | rw [← h2, fsa_err_pres_add _ _ _ (by rw [hp2, hp1]; exact hne), hp2, hp1]
            | rw [← h2, fsa_err_pres_sub _ _ _ (by rw [hp2, hp1]; exact hne), hp2, hp1]
            | rw [← h2, fsa_err_pres_mul _ _ _ (by rw [hp2, hp1]; exact hne), hp2, hp1]
          · first
            | (unfold fsaAddCertFast at h; split at h <;> simp_all)
            | (unfold fsaSubCertFast at h; split at h <;> simp_all)
            | (unfold fsaMulCertFast at h; split at h <;> simp_all)

  theorem evalExtB_preserves_err (cfg : CExtRuntimeCfg) (byteCap : Nat) (m : CExtMachine)
      (env : CExtEnv) (err : Int) (hne : err ≠ FSA_OK) (e : CExtBExpr) {bs : Bytes} {e' : Int}
      (h : evalExtB cfg byteCap m env err e = some (bs, e')) : e' = err := by
    cases e with
    | litBytes _ | bvar _ | evBytes _ | locBytes _ => simp [evalExtB] at h; exact h.2.symm
    | iteB c t f =>
      unfold evalExtB at h
      cases hc : evalExtI cfg byteCap m env err c with
      | none => simp [hc] at h
      | some p1 =>
        simp only [hc, Option.bind, Bind.bind] at h
        have hp1 := evalExtI_preserves_err cfg byteCap m env err hne c hc
        split at h
        · exact (evalExtB_preserves_err cfg byteCap m env p1.2 (by rwa [hp1]) t h).trans hp1
        · exact (evalExtB_preserves_err cfg byteCap m env p1.2 (by rwa [hp1]) f h).trans hp1
    | rtSlice a off cnt =>
      unfold evalExtB at h
      cases ha : evalExtB cfg byteCap m env err a with
      | none => simp [ha] at h
      | some p1 =>
        simp only [ha, Option.bind, Bind.bind] at h
        have hp1 := evalExtB_preserves_err cfg byteCap m env err hne a ha
        cases ho : evalExtI cfg byteCap m env p1.2 off with
        | none => simp [ho] at h
        | some p2 =>
          simp only [ho] at h
          have hp2 := evalExtI_preserves_err cfg byteCap m env p1.2 (by rwa [hp1]) off ho
          cases hc : evalExtI cfg byteCap m env p2.2 cnt with
          | none => simp [hc] at h
          | some p3 =>
            simp only [hc, Option.some.injEq] at h
            have hp3 := evalExtI_preserves_err cfg byteCap m env p2.2 (by rw [hp2, hp1]; exact hne) cnt hc
            have h2 := congrArg Prod.snd h; dsimp only at h2
            rw [← h2, fsa_err_pres_slice _ _ _ _ _ (by rw [hp3, hp2, hp1]; exact hne), hp3, hp2, hp1]
    | rtConcatv ps =>
      unfold evalExtB at h
      cases hp : evalExtBList cfg byteCap m env err ps with
      | none => simp [hp] at h
      | some p1 =>
        simp only [hp, Option.bind, Bind.bind, Option.some.injEq] at h
        have hp1 := evalExtBList_preserves_err cfg byteCap m env err hne ps hp
        have h2 := congrArg Prod.snd h; dsimp only at h2
        rw [← h2, fsa_err_pres_concatv _ _ _ (by rwa [hp1]), hp1]
    | pack8 a | pack16 a | pack32 a =>
      unfold evalExtB at h
      cases ha : evalExtI cfg byteCap m env err a with
      | none => simp [ha] at h
      | some p1 =>
        simp only [ha, Option.bind, Bind.bind, Option.some.injEq, Prod.mk.injEq] at h
        have hp1 := evalExtI_preserves_err cfg byteCap m env err hne a ha
        exact h.2.symm.trans hp1
    | packParts elems =>
      exact evalExtPackList_preserves_err cfg byteCap m env err hne elems h

  theorem evalExtPackList_preserves_err (cfg : CExtRuntimeCfg) (byteCap : Nat) (m : CExtMachine)
      (env : CExtEnv) (err : Int) (hne : err ≠ FSA_OK) (elems : List (CExtIExpr × Nat))
      {bs : Bytes} {e' : Int}
      (h : evalExtPackList cfg byteCap m env err elems = some (bs, e')) : e' = err := by
    cases elems with
    | nil => simp [evalExtPackList] at h; exact h.2.symm
    | cons hd tl =>
      rcases hd with ⟨ei, sh⟩
      unfold evalExtPackList at h
      cases ha : evalExtI cfg byteCap m env err ei with
      | none => simp [ha] at h
      | some p1 =>
        simp only [ha, Option.bind, Bind.bind] at h
        have hp1 := evalExtI_preserves_err cfg byteCap m env err hne ei ha
        cases hr : evalExtPackList cfg byteCap m env p1.2 tl with
        | none => simp [hr] at h
        | some p2 =>
          simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
          exact (evalExtPackList_preserves_err cfg byteCap m env p1.2 (by rwa [hp1]) tl hr).trans hp1 |>.symm.trans h.2 |>.symm

  theorem evalExtBList_preserves_err (cfg : CExtRuntimeCfg) (byteCap : Nat) (m : CExtMachine)
      (env : CExtEnv) (err : Int) (hne : err ≠ FSA_OK) (parts : List CExtBExpr)
      {bss : List Bytes} {e' : Int}
      (h : evalExtBList cfg byteCap m env err parts = some (bss, e')) : e' = err := by
    cases parts with
    | nil => simp [evalExtBList] at h; exact h.2.symm
    | cons hd tl =>
      unfold evalExtBList at h
      cases hb : evalExtB cfg byteCap m env err hd with
      | none => simp [hb] at h
      | some p1 =>
        simp only [hb, Option.bind, Bind.bind] at h
        have hp1 := evalExtB_preserves_err cfg byteCap m env err hne hd hb
        cases hr : evalExtBList cfg byteCap m env p1.2 tl with
        | none => simp [hr] at h
        | some p2 =>
          simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
          have hp2 := evalExtBList_preserves_err cfg byteCap m env p1.2 (by rwa [hp1]) tl hr
          rw [← h.2, hp2, hp1]
end

theorem evalExtGuard_preserves_err (cfg : CExtRuntimeCfg) (cm : CExtModule) (m : CExtMachine)
    (env : CExtEnv) (err : Int) (hne : err ≠ FSA_OK) (gi : Nat) {b : Bool} {e' : Int}
    (h : evalExtGuard cfg cm m env err gi = some (b, e')) : e' = err := by
  unfold evalExtGuard at h
  cases hg : cm.guards[gi]? with
  | none => simp [hg] at h; exact h.2.symm
  | some g =>
    simp only [hg, Option.bind, Bind.bind] at h
    cases he : evalExtI cfg cm.byteCap m env err g with
    | none => simp [he] at h
    | some p =>
      simp only [he, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]
      exact evalExtI_preserves_err cfg cm.byteCap m env err hne g he

theorem evalExtBucketAux_preserves_err (cfg : CExtRuntimeCfg) (cm : CExtModule) (m : CExtMachine)
    (env : CExtEnv) (err : Int) (hne : err ≠ FSA_OK) (rlist : List Nat) (mi cnt : Int)
    {mi' cnt' e' : Int}
    (h : evalExtBucketAux cfg cm m env err rlist mi cnt = some (mi', cnt', e')) : e' = err := by
  induction rlist generalizing mi cnt with
  | nil => simp [evalExtBucketAux] at h; exact h.2.2.symm
  | cons r rest ih =>
    unfold evalExtBucketAux at h
    cases hg : evalExtGuard cfg cm m env err (cm.ruleGidx.getD r 0) with
    | none =>
      rw [List.getD_eq_getElem?_getD] at hg
      simp [hg] at h
    | some p =>
      simp only [hg, Option.bind, Bind.bind] at h
      have hp := evalExtGuard_preserves_err cfg cm m env err hne _ hg
      rw [hp] at h
      cases hf : p.1 with
      | false =>
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
        exact ih mi cnt h
      | true =>
        simp only [hf, ↓reduceIte] at h
        split at h
        · exact ih (Int.ofNat r) (cnt + 1) h
        · simp at h; exact h.2.2.symm

def evalExtFire (cfg : CExtRuntimeCfg) (cm : CExtModule) (m : CExtMachine) (env : CExtEnv)
    (event : Int) (err : Int) : Option (Bool × CExtMachine × List CEmit × Int × Int) :=
  if m.state < cm.numStates ∧ event ≥ 0 ∧ event < Int.ofNat cm.numEvents then
    let row := cm.seBkt.getD m.state []
    let bid := row.getD event.toNat (-1)
    if bid ≥ 0 then do
      let off := cm.bktOff.getD bid.toNat 0
      let len := cm.bktLen.getD bid.toNat 0
      let rlist := (cm.bktRules.drop off).take len
      let (matchIdx, count, e1) ← evalExtBucketAux cfg cm m env err rlist (-1) 0
      if e1 != FSA_OK then
        some (false, m, [], -1, e1)
      else if cfg.checkConflicts then
        if count != 1 then
          some (false, m, [], -1, if count != 0 then FSA_ERR_CONFLICT else FSA_ERR_UNCOVERED)
        else
          let ri := matchIdx.toNat
          let aidx := cm.ruleAidx.getD ri 0
          let toSt := cm.ruleToState.getD ri 0
          let (okA, m', emits, e2) ← evalExtRunAction cfg cm m env e1 aidx toSt
          some (okA, m', emits, matchIdx, e2)
      else
        if matchIdx < 0 then
          some (false, m, [], -1, FSA_ERR_UNCOVERED)
        else
          let ri := matchIdx.toNat
          let aidx := cm.ruleAidx.getD ri 0
          let toSt := cm.ruleToState.getD ri 0
          let (okA, m', emits, e2) ← evalExtRunAction cfg cm m env e1 aidx toSt
          some (okA, m', emits, matchIdx, e2)
    else if cfg.checkConflicts then
      some (false, m, [], -1, FSA_ERR_UNCOVERED)
    else
      some (false, m, [], -1, FSA_ERR_UNCOVERED)
  else
    some (false, m, [], -1, FSA_ERR_UNCOVERED)

/-- Mirrors `fsa_norm_event_args` for timer-free extended modules with `int`/`bytes` event fields. -/
def fsaNormExtEventArgs (cm : CExtModule) (event : Int) (args : List CExtVal) : Int :=
  if event ≥ 0 then
    if event ≥ Int.ofNat cm.numEvents ∨
       cm.eventOrigin.getD event.toNat 1 ≠ 0 ∨
       args.length ≠ cm.eventNfields.getD event.toNat (args.length + 1) then
      FSA_ERR_INVALID_ARG
    else
      let krow := cm.eventKinds.getD event.toNat []
      let rec chk : List Nat → List CExtVal → Int
        | [], [] => FSA_OK
        | k :: ks, v :: vs =>
            match k, v with
            | 0, .int _ => chk ks vs
            | 1, .int x => if x == 0 ∨ x == 1 then chk ks vs else FSA_ERR_INVALID_ARG
            | 2, .int x => if 0 ≤ x ∧ x < 4294967296 then chk ks vs else FSA_ERR_INVALID_ARG
            | 3, .bytes bs => if bs.length > cm.byteCap then FSA_ERR_BYTE_CAP else chk ks vs
            | _, _ => FSA_ERR_INVALID_ARG
        | _, _ => FSA_ERR_INVALID_ARG
      chk krow args
  else if args.length ≠ 0 then
    FSA_ERR_INVALID_ARG
  else
    FSA_OK

def argsToEnv (args : List CExtVal) : CExtEnv :=
  { evInt := fun i => match args[i]? with | some (.int v) => v | _ => 0,
    evBytes := fun i => match args[i]? with | some (.bytes bs) => bs | _ => [],
    locInt := fun _ => 0,
    locBytes := fun _ => [] }

/-- Mirrors `<pfx>_step_ws` for timer-free extended modules.
    Returns `(rc, c', emits, lastRule)`. -/
def evalExtStepWs (cfg : CExtRuntimeCfg) (cm : CExtModule) (c : CExtMachine)
    (nowMs event : Int) (args : List CExtVal) : Option (Int × CExtMachine × List CEmit × Int) :=
  let nerr := fsaNormExtEventArgs cm event args
  if nerr != FSA_OK then
    some (-nerr, c, [], -1)
  else if nowMs < c.nowMs then
    some (-FSA_ERR_NONMONOTONIC, c, [], -1)
  else
    let c1 := { c with nowMs := nowMs }
    let env := argsToEnv args
    if event ≥ 0 then do
      let (okF, c2, emits, lastRule, errF) ← evalExtFire cfg cm c1 env event FSA_OK
      if okF then
        some (FSA_OK, c2, emits, lastRule)
      else
        let cOut := if cfg.atomicRollback then c else c2
        some (if errF != FSA_OK then -errF else -FSA_ERR_INVALID_ARG, cOut, emits, lastRule)
    else if cfg.checkInvariants then do
      let (okI, errI) ← evalExtInvs cfg cm.byteCap c1 emptyEnv FSA_OK cm.invariants
      if okI then
        some (FSA_OK, c1, [], -1)
      else
        let cOut := if cfg.atomicRollback then c else c1
        some (if errI != FSA_OK then -errI else -FSA_ERR_INVALID_ARG, cOut, [], -1)
    else
      some (FSA_OK, c1, [], -1)

def evalExtTickOneWs (cfg : CExtRuntimeCfg) (_cm : CExtModule) (c : CExtMachine)
    (upToMs : Int) : Option (Int × CExtMachine × Int) :=
  if upToMs < c.nowMs then
    let cOut := if cfg.atomicRollback then c else c
    some (-FSA_ERR_NONMONOTONIC, cOut, -1)
  else
    some (0, { c with nowMs := upToMs }, -1)

/-- State refinement relation covering state enum, clock, bounded scalar slots, and bounded byte slots. -/
def ExtStateRel (numSVars numBVars : Nat) (bvarCaps : List Nat) (c : CExtMachine) (s : Snapshot) : Prop :=
  c.state = s.state ∧
  c.nowMs = s.now ∧
  inI64 c.nowMs ∧
  s.timers = [] ∧
  (∀ i, i < numSVars → c.svars i = s.values.integers i ∧ inI64 (c.svars i)) ∧
  (∀ i, i < numBVars → c.bvars i = s.values.buffers i ∧ (c.bvars i).length ≤ bvarCaps.getD i 0)

/-- Compare a C emitted message against an IR `TypedMachine.Message`. -/
def fieldMatchesIR (ce : CExtVal) (fv : TypedMachine.FieldValue) : Prop :=
  match ce, fv with
  | .int v, ⟨_, .integer, iv⟩ => v = iv
  | .int v, ⟨_, .boolean, bv⟩ => v = if bv then 1 else 0
  | .int v, ⟨_, .sequence, sv⟩ => v = Int.ofNat sv.val
  | .bytes bs, ⟨_, .octets, bv⟩ => bs = bv
  | _, _ => False

def emitMatchesIR (ce : CEmit) (ie : TypedMachine.Message) : Prop :=
  ce.msgId = ie.name ∧
  ce.fields.length = ie.fields.length ∧
  ∀ idx, idx < ce.fields.length →
    match ce.fields[idx]?, ie.fields[idx]? with
    | some cv, some fv => fieldMatchesIR cv fv
    | _, _ => False

/-! ### Timed extended EFSM semantics (`next_due_ms`, `fire` with expiring, `advance_one`, `advance`, `step_ws`, `tick_one_ws`) -/

def evalExtPickNextTimer (cm : CExtModule) (c : CExtMachine) (useTieBreak : Bool) : Int :=
  (List.range cm.numTimers).foldl (fun best i =>
    if c.active i then
      if best < 0 then
        Int.ofNat i
      else
        let b := best.toNat
        if c.due i < c.due b then
          Int.ofNat i
        else if useTieBreak && c.due i == c.due b then
          let ni := cm.timerNames.getD i ""
          let nb := cm.timerNames.getD b ""
          let wins := if cm.tieBreakLt then (ni < nb) else (ni > nb)
          if wins then Int.ofNat i else best
        else
          best
    else
      best) (-1)

/-- Universal timer-picking loop invariant for `evalExtPickNextTimer`. -/
private def pickBestStep (cm : CExtModule) (c : CExtMachine) (useTieBreak : Bool) (best : Int) (i : Nat) : Int :=
  if c.active i then
    if best < 0 then
      Int.ofNat i
    else
      let b := best.toNat
      if c.due i < c.due b then
        Int.ofNat i
      else if useTieBreak && c.due i == c.due b then
        let ni := cm.timerNames.getD i ""
        let nb := cm.timerNames.getD b ""
        let wins := if cm.tieBreakLt then (ni < nb) else (ni > nb)
        if wins then Int.ofNat i else best
      else
        best
  else
    best

private theorem pickBestStep_ok (cm : CExtModule) (c : CExtMachine) (useTieBreak : Bool)
    (init : Int) (hd : Nat)
    (hhd : hd < cm.numTimers)
    (hinit : init = -1 ∨ (0 ≤ init ∧ init.toNat < cm.numTimers ∧ c.active init.toNat = true)) :
    let next := pickBestStep cm c useTieBreak init hd
    next = -1 ∨ (0 ≤ next ∧ next.toNat < cm.numTimers ∧ c.active next.toNat = true) := by
  dsimp only [pickBestStep]
  by_cases hact : c.active hd = true
  · simp only [hact, ↓reduceIte]
    by_cases hneg : init < 0
    · simp only [hneg, ↓reduceIte]; right; exact ⟨Int.natCast_nonneg _, hhd, hact⟩
    · simp only [hneg, ↓reduceIte]
      have hok : 0 ≤ init ∧ init.toNat < cm.numTimers ∧ c.active init.toNat = true := by
        rcases hinit with rfl | h; omega; exact h
      by_cases hdue : c.due hd < c.due init.toNat
      · simp only [hdue, ↓reduceIte]; right; exact ⟨Int.natCast_nonneg _, hhd, hact⟩
      · simp only [hdue, ↓reduceIte]
        by_cases htb : (useTieBreak && c.due hd == c.due init.toNat) = true
        · simp only [htb, ↓reduceIte]
          by_cases hw : (if cm.tieBreakLt then cm.timerNames.getD hd "" < cm.timerNames.getD init.toNat ""
                         else cm.timerNames.getD hd "" > cm.timerNames.getD init.toNat "")
          · simp only [hw, ↓reduceIte]; right; exact ⟨Int.natCast_nonneg _, hhd, hact⟩
          · simp only [hw, ↓reduceIte]; right; exact hok
        · simp only [htb, Bool.false_eq_true, ↓reduceIte]; right; exact hok
  · have hf : c.active hd = false := by cases h : c.active hd <;> simp_all
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    exact hinit

private theorem pickBestStep_eq_neg1 (cm : CExtModule) (c : CExtMachine) (useTieBreak : Bool)
    (init : Int) (hd : Nat)
    (hinit : init = -1 ∨ (0 ≤ init ∧ init.toNat < cm.numTimers ∧ c.active init.toNat = true))
    (hneg1 : pickBestStep cm c useTieBreak init hd = -1) :
    init = -1 ∧ c.active hd = false := by
  unfold pickBestStep at hneg1
  cases hact : c.active hd with
  | false =>
      simp only [hact, Bool.false_eq_true, ↓reduceIte] at hneg1
      exact ⟨hneg1, rfl⟩
  | true =>
      simp only [hact, ↓reduceIte] at hneg1
      exfalso
      by_cases hneg : init < 0
      · simp only [hneg, ↓reduceIte] at hneg1
        cases hneg1
      · simp only [hneg, ↓reduceIte] at hneg1
        have hok : 0 ≤ init := by rcases hinit with rfl | h; omega; exact h.1
        by_cases hdue : c.due hd < c.due init.toNat
        · simp only [hdue, ↓reduceIte] at hneg1; cases hneg1
        · simp only [hdue, ↓reduceIte] at hneg1
          by_cases htb : (useTieBreak && c.due hd == c.due init.toNat) = true
          · simp only [htb, ↓reduceIte] at hneg1
            by_cases hw : (if cm.tieBreakLt then cm.timerNames.getD hd "" < cm.timerNames.getD init.toNat ""
                           else cm.timerNames.getD hd "" > cm.timerNames.getD init.toNat "")
            · simp only [hw, ↓reduceIte] at hneg1; cases hneg1
            · simp only [hw, ↓reduceIte] at hneg1; omega
          · simp only [htb, Bool.false_eq_true, ↓reduceIte] at hneg1; omega

private theorem pickBestFold_inv (cm : CExtModule) (c : CExtMachine) (cToIr : Nat → Nat)
    (useTieBreak : Bool)
    (htie : useTieBreak = true → cm.tieBreakLt = true → ∀ i j, i < cm.numTimers → j < cm.numTimers →
      (cToIr i < cToIr j ↔ cm.timerNames.getD i "" < cm.timerNames.getD j ""))
    (htie_on : useTieBreak = true → cm.tieBreakLt = true)
    (ls : List Nat) (init : Int)
    (hls : ∀ i ∈ ls, i < cm.numTimers)
    (hinit : init = -1 ∨ (0 ≤ init ∧ init.toNat < cm.numTimers ∧ c.active init.toNat = true)) :
    let res := ls.foldl (pickBestStep cm c useTieBreak) init
    (res = -1 ∧ init = -1 ∧ ∀ i ∈ ls, c.active i = false) ∨
    (0 ≤ res ∧ res.toNat < cm.numTimers ∧ c.active res.toNat = true ∧
      (init = -1 ∨ c.due res.toNat < c.due init.toNat ∨
        (c.due res.toNat = c.due init.toNat ∧ (useTieBreak = true → cToIr res.toNat ≤ cToIr init.toNat))) ∧
      (∀ i ∈ ls, c.active i = true →
        c.due res.toNat < c.due i ∨
        (c.due res.toNat = c.due i ∧ (useTieBreak = true → cToIr res.toNat ≤ cToIr i)))) := by
  induction ls generalizing init with
  | nil =>
      dsimp only [List.foldl_nil]
      rcases hinit with rfl | ⟨h0, hlt, ha⟩
      · left; exact ⟨rfl, rfl, fun _ h => by simp at h⟩
      · right; refine ⟨h0, hlt, ha, Or.inr (Or.inr ⟨rfl, fun _ => Nat.le_refl _⟩), fun _ h => by simp at h⟩
  | cons hd tl ih =>
      dsimp only [List.foldl_cons]
      have hhd_lt : hd < cm.numTimers := hls hd (by simp)
      have htl_lt : ∀ i ∈ tl, i < cm.numTimers := fun i hi => hls i (by simp [hi])
      have hnext_ok := pickBestStep_ok cm c useTieBreak init hd hhd_lt hinit
      dsimp only at hnext_ok
      generalize hnext_def : pickBestStep cm c useTieBreak init hd = next at hnext_ok ⊢
      have hrec := ih next htl_lt hnext_ok
      dsimp only at hrec ⊢
      rcases hrec with ⟨hres, hnext_neg, htl_off⟩ | ⟨hres0, hres_lt, hres_act, hrel_next, htl_best⟩
      · left
        have ⟨hi_m1, hhd_off⟩ := pickBestStep_eq_neg1 cm c useTieBreak init hd hinit (hnext_def.trans hnext_neg)
        refine ⟨hres, hi_m1, fun i hi => ?_⟩
        rcases List.mem_cons.mp hi with rfl | hmem
        · exact hhd_off
        · exact htl_off i hmem
      · right
        have hstep_rel :
            (init = -1 ∨ c.due next.toNat < c.due init.toNat ∨
              (c.due next.toNat = c.due init.toNat ∧ (useTieBreak = true → cToIr next.toNat ≤ cToIr init.toNat))) ∧
            (c.active hd = true →
              c.due next.toNat < c.due hd ∨
              (c.due next.toNat = c.due hd ∧ (useTieBreak = true → cToIr next.toNat ≤ cToIr hd))) := by
          have hnd := hnext_def
          unfold pickBestStep at hnd
          by_cases hact : c.active hd = true
          · simp only [hact, ↓reduceIte] at hnd
            by_cases hneg : init < 0
            · simp only [hneg, ↓reduceIte] at hnd
              rw [← hnd]
              have hinit_m1 : init = -1 := by rcases hinit with rfl | ⟨h0, _, _⟩; rfl; omega
              exact ⟨Or.inl hinit_m1, fun _ => Or.inr ⟨rfl, fun _ => Nat.le_refl _⟩⟩
            · simp only [hneg, ↓reduceIte] at hnd
              have hok : 0 ≤ init ∧ init.toNat < cm.numTimers ∧ c.active init.toNat = true := by
                rcases hinit with rfl | h; omega; exact h
              by_cases hdue : c.due hd < c.due init.toNat
              · simp only [hdue, ↓reduceIte] at hnd
                rw [← hnd]
                exact ⟨Or.inr (Or.inl (by simpa using hdue)), fun _ => Or.inr ⟨rfl, fun _ => Nat.le_refl _⟩⟩
              · simp only [hdue, ↓reduceIte] at hnd
                by_cases heq_tb : (useTieBreak && c.due hd == c.due init.toNat) = true
                · simp only [heq_tb, ↓reduceIte] at hnd
                  have htb_true : useTieBreak = true := (Bool.and_eq_true _ _).mp heq_tb |>.1
                  have hdue_eq : c.due hd = c.due init.toNat := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp heq_tb).2
                  have htl_t : cm.tieBreakLt = true := htie_on htb_true
                  simp only [htl_t, ↓reduceIte] at hnd
                  by_cases hw : cm.timerNames.getD hd "" < cm.timerNames.getD init.toNat ""
                  · simp only [hw, ↓reduceIte] at hnd
                    rw [← hnd]
                    have hci : cToIr hd < cToIr init.toNat := (htie htb_true htl_t hd init.toNat hhd_lt hok.2.1).mpr hw
                    exact ⟨Or.inr (Or.inr ⟨by simpa using hdue_eq, fun _ => by simpa using Nat.le_of_lt hci⟩),
                           fun _ => Or.inr ⟨rfl, fun _ => Nat.le_refl _⟩⟩
                  · simp only [hw, ↓reduceIte] at hnd
                    rw [← hnd]
                    have hnot_lt : ¬ cToIr hd < cToIr init.toNat := fun h => hw ((htie htb_true htl_t hd init.toNat hhd_lt hok.2.1).mp h)
                    exact ⟨Or.inr (Or.inr ⟨rfl, fun _ => Nat.le_refl _⟩),
                           fun _ => Or.inr ⟨hdue_eq.symm, fun _ => Nat.le_of_not_lt hnot_lt⟩⟩
                · simp only [heq_tb, Bool.false_eq_true, ↓reduceIte] at hnd
                  rw [← hnd]
                  refine ⟨Or.inr (Or.inr ⟨rfl, fun _ => Nat.le_refl _⟩), fun _ => ?_⟩
                  by_cases hdeq : c.due hd = c.due init.toNat
                  · refine Or.inr ⟨hdeq.symm, fun htb => ?_⟩
                    simp [htb, hdeq] at heq_tb
                  · exact Or.inl (by omega)
          · have hf : c.active hd = false := by cases h : c.active hd <;> simp_all
            simp only [hf, Bool.false_eq_true, ↓reduceIte] at hnd
            rw [← hnd]
            exact ⟨Or.inr (Or.inr ⟨rfl, fun _ => Nat.le_refl _⟩), fun ht => by rw [hf] at ht; cases ht⟩
        refine ⟨hres0, hres_lt, hres_act, ?_, ?_⟩
        · rcases hrel_next with hnm | hlt_r | ⟨heq_r, hle_r⟩
          · rcases hstep_rel.1 with hi_m1 | _ | _
            · exact Or.inl hi_m1
            · have ⟨hi_m1', _⟩ := pickBestStep_eq_neg1 cm c useTieBreak init hd hinit (hnext_def.trans hnm)
              exact Or.inl hi_m1'
            · have ⟨hi_m1', _⟩ := pickBestStep_eq_neg1 cm c useTieBreak init hd hinit (hnext_def.trans hnm)
              exact Or.inl hi_m1'
          · rcases hstep_rel.1 with hi_m1 | hlt_s | ⟨heq_s, _⟩
            · exact Or.inl hi_m1
            · exact Or.inr (Or.inl (Int.lt_trans hlt_r hlt_s))
            · exact Or.inr (Or.inl (by omega))
          · rcases hstep_rel.1 with hi_m1 | hlt_s | ⟨heq_s, hle_s⟩
            · exact Or.inl hi_m1
            · exact Or.inr (Or.inl (by omega))
            · exact Or.inr (Or.inr ⟨heq_r.trans heq_s, fun htb => Nat.le_trans (hle_r htb) (hle_s htb)⟩)
        · intro i hi hia
          rcases List.mem_cons.mp hi with rfl | hmem
          · rcases hstep_rel.2 hia with hlt_s | ⟨heq_s, hle_s⟩
            · rcases hrel_next with hnm | hlt_r | ⟨heq_r, _⟩
              · have ⟨_, hhd_off⟩ := pickBestStep_eq_neg1 cm c useTieBreak init i hinit (hnext_def.trans hnm)
                rw [hhd_off] at hia; cases hia
              · exact Or.inl (Int.lt_trans hlt_r hlt_s)
              · exact Or.inl (by omega)
            · rcases hrel_next with hnm | hlt_r | ⟨heq_r, hle_r⟩
              · have ⟨_, hhd_off⟩ := pickBestStep_eq_neg1 cm c useTieBreak init i hinit (hnext_def.trans hnm)
                rw [hhd_off] at hia; cases hia
              · exact Or.inl (by omega)
              · exact Or.inr ⟨heq_r.trans heq_s, fun htb => Nat.le_trans (hle_r htb) (hle_s htb)⟩
          · exact htl_best i hmem hia

/-- Universal refinement of `evalExtPickNextTimer` under any timer-index bijection `cToIr`/`irToC`. -/
theorem evalExtPickNextTimer_perm_refines (cm : CExtModule) (c : CExtMachine) (s : Snapshot)
    (cToIr irToC : Nat → Nat)
    (htie_lt : cm.tieBreakLt = true)
    (hbij1 : ∀ i, i < cm.numTimers → cToIr i < cm.numTimers ∧ irToC (cToIr i) = i)
    (hbij2 : ∀ j, j < cm.numTimers → irToC j < cm.numTimers ∧ cToIr (irToC j) = j)
    (htie : ∀ i j, i < cm.numTimers → j < cm.numTimers →
      (cToIr i < cToIr j ↔ cm.timerNames.getD i "" < cm.timerNames.getD j ""))
    (hrel_fwd : ∀ te ∈ s.timers, te.timer < cm.numTimers ∧ c.active (irToC te.timer) = true ∧ c.due (irToC te.timer) = te.due)
    (hrel_bwd : ∀ i, i < cm.numTimers → c.active i = true → ∃ te ∈ s.timers, te.timer = cToIr i ∧ te.due = c.due i)
    (hnone_imp : nextTimer s = none → s.timers = [])
    (hsome_opt : ∀ te, nextTimer s = some te → te ∈ s.timers ∧ ∀ x ∈ s.timers, te.due < x.due ∨ (te.due = x.due ∧ te.timer ≤ x.timer)) :
    match nextTimer s with
    | none => evalExtPickNextTimer cm c true = -1
    | some te => evalExtPickNextTimer cm c true = Int.ofNat (irToC te.timer) ∧ c.due (irToC te.timer) = te.due := by
  have heq_fold : evalExtPickNextTimer cm c true = (List.range cm.numTimers).foldl (pickBestStep cm c true) (-1) := rfl
  rw [heq_fold]
  have hinv := pickBestFold_inv cm c cToIr true (fun _ _ => htie) (fun _ => htie_lt)
    (List.range cm.numTimers) (-1) (fun i hi => List.mem_range.mp hi) (Or.inl rfl)
  dsimp only at hinv
  cases hn : nextTimer s with
  | none =>
      dsimp only
      have hemp := hnone_imp hn
      rcases hinv with ⟨hres, _, _⟩ | ⟨_, hlt, hact, _, _⟩
      · exact hres
      · rcases hrel_bwd _ hlt hact with ⟨te, hmem, _⟩; simp [hemp] at hmem
  | some te =>
      dsimp only
      rcases hsome_opt te hn with ⟨hmem, hopt⟩
      rcases hrel_fwd te hmem with ⟨ht_lt, hta, htd⟩
      have hci_lt : irToC te.timer < cm.numTimers := (hbij2 te.timer ht_lt).1
      rcases hinv with ⟨_, _, hall_off⟩ | ⟨hres0, hres_lt, hres_act, _, hbest⟩
      · have := hall_off (irToC te.timer) (List.mem_range.mpr hci_lt)
        rw [hta] at this; cases this
      · rcases hrel_bwd _ hres_lt hres_act with ⟨te', hmem', hte'_t, hte'_d⟩
        have h1 := hbest (irToC te.timer) (List.mem_range.mpr hci_lt) hta
        have h2 := hopt te' hmem'
        have hct : cToIr (irToC te.timer) = te.timer := (hbij2 te.timer ht_lt).2
        have hc_eq : cToIr ((List.range cm.numTimers).foldl (pickBestStep cm c true) (-1)).toNat = te.timer := by
          rcases h1 with h1l | ⟨_, h1t⟩ <;> rcases h2 with h2l | ⟨_, h2t⟩ <;> try omega
          have := h1t rfl; omega
        have hi_eq : ((List.range cm.numTimers).foldl (pickBestStep cm c true) (-1)).toNat = irToC te.timer := by
          have := congrArg irToC hc_eq
          rw [(hbij1 _ hres_lt).2] at this
          exact this
        refine ⟨?_, htd⟩
        rw [← Int.toNat_of_nonneg hres0, hi_eq]; rfl

def evalExtNextDueMs (cm : CExtModule) (c : CExtMachine) : Int :=
  let next := evalExtPickNextTimer cm c false
  if next ≥ 0 then c.due next.toNat else -1

/-- Universal refinement of `evalExtNextDueMs` under any timer-index bijection `cToIr`/`irToC`. -/
theorem evalExtNextDueMs_perm_refines (cm : CExtModule) (c : CExtMachine) (s : Snapshot)
    (cToIr irToC : Nat → Nat)
    (hbij2 : ∀ j, j < cm.numTimers → irToC j < cm.numTimers ∧ cToIr (irToC j) = j)
    (hrel_fwd : ∀ te ∈ s.timers, te.timer < cm.numTimers ∧ c.active (irToC te.timer) = true ∧ c.due (irToC te.timer) = te.due)
    (hrel_bwd : ∀ i, i < cm.numTimers → c.active i = true → ∃ te ∈ s.timers, te.timer = cToIr i ∧ te.due = c.due i)
    (hnone_imp : nextTimer s = none → s.timers = [])
    (hsome_opt : ∀ te, nextTimer s = some te → te ∈ s.timers ∧ ∀ x ∈ s.timers, te.due < x.due ∨ (te.due = x.due ∧ te.timer ≤ x.timer)) :
    match nextTimer s with
    | none => evalExtNextDueMs cm c = -1
    | some te => evalExtNextDueMs cm c = te.due := by
  have heq_fold : evalExtPickNextTimer cm c false = (List.range cm.numTimers).foldl (pickBestStep cm c false) (-1) := rfl
  unfold evalExtNextDueMs
  rw [heq_fold]
  have hinv := pickBestFold_inv cm c cToIr false (fun h => by cases h) (fun h => by cases h)
    (List.range cm.numTimers) (-1) (fun i hi => List.mem_range.mp hi) (Or.inl rfl)
  dsimp only at hinv
  cases hn : nextTimer s with
  | none =>
      have hemp := hnone_imp hn
      rcases hinv with ⟨hres, _, _⟩ | ⟨_, hlt, hact, _, _⟩
      · simp [hres]
      · rcases hrel_bwd _ hlt hact with ⟨te, hmem, _⟩; simp [hemp] at hmem
  | some te =>
      rcases hsome_opt te hn with ⟨hmem, hopt⟩
      rcases hrel_fwd te hmem with ⟨ht_lt, hta, htd⟩
      have hci_lt : irToC te.timer < cm.numTimers := (hbij2 te.timer ht_lt).1
      rcases hinv with ⟨_, _, hall_off⟩ | ⟨hres0, hres_lt, hres_act, _, hbest⟩
      · have := hall_off (irToC te.timer) (List.mem_range.mpr hci_lt)
        rw [hta] at this; cases this
      · rcases hrel_bwd _ hres_lt hres_act with ⟨te', hmem', _, hte'_d⟩
        have h1 := hbest (irToC te.timer) (List.mem_range.mpr hci_lt) hta
        have h2 := hopt te' hmem'
        simp only [hres0, ↓reduceIte]
        rcases h1 with h1l | ⟨h1e, _⟩ <;> rcases h2 with h2l | ⟨h2e, _⟩ <;> omega

def evalExtFireTimed (cfg : CExtRuntimeCfg) (cm : CExtModule) (m : CExtMachine) (env : CExtEnv)
    (event expiring : Int) (err : Int) : Option (Bool × CExtMachine × List CEmit × Int × Int) :=
  if m.state < cm.numStates ∧ event ≥ 0 ∧ event < Int.ofNat cm.numEvents then
    let row := cm.seBkt.getD m.state []
    let bid := row.getD event.toNat (-1)
    if bid ≥ 0 then do
      let off := cm.bktOff.getD bid.toNat 0
      let len := cm.bktLen.getD bid.toNat 0
      let rlist := (cm.bktRules.drop off).take len
      let (matchIdx, count, e1) ← evalExtBucketAux cfg cm m env err rlist (-1) 0
      if e1 != FSA_OK then
        some (false, m, [], -1, e1)
      else if cfg.checkConflicts then
        if count != 1 then
          some (false, m, [], -1, if count != 0 then FSA_ERR_CONFLICT else FSA_ERR_UNCOVERED)
        else
          let ri := matchIdx.toNat
          let aidx := cm.ruleAidx.getD ri 0
          let toSt := cm.ruleToState.getD ri 0
          let m0 := if expiring ≥ 0 && cm.expiringCancelsActive then setExtActive m expiring.toNat false else m
          let (okA, m', emits, e2) ← evalExtRunAction cfg cm m0 env e1 aidx toSt
          some (okA, m', emits, matchIdx, e2)
      else
        if matchIdx < 0 then
          some (false, m, [], -1, FSA_ERR_UNCOVERED)
        else
          let ri := matchIdx.toNat
          let aidx := cm.ruleAidx.getD ri 0
          let toSt := cm.ruleToState.getD ri 0
          let m0 := if expiring ≥ 0 && cm.expiringCancelsActive then setExtActive m expiring.toNat false else m
          let (okA, m', emits, e2) ← evalExtRunAction cfg cm m0 env e1 aidx toSt
          some (okA, m', emits, matchIdx, e2)
    else
      some (false, m, [], -1, FSA_ERR_UNCOVERED)
  else
    some (false, m, [], -1, FSA_ERR_UNCOVERED)

/-- Mirrors `<pfx>_advance_one`. Returns `(rc, c', emits, lastRule, err)`.
    `rc = 1`: fired a timer; `rc = 0`: reached `atMs` with no due timer; `rc = -1`: error. -/
def evalExtAdvanceOne (cfg : CExtRuntimeCfg) (cm : CExtModule) (c : CExtMachine)
    (atMs : Int) : Option (Int × CExtMachine × List CEmit × Int × Int) :=
  if atMs < c.nowMs then
    some (-1, c, [], -1, FSA_ERR_NONMONOTONIC)
  else
    let next := evalExtPickNextTimer cm c true
    let notDue := if cm.dueGtStrict then c.due next.toNat > atMs else c.due next.toNat ≥ atMs
    if next < 0 || notDue then
      some (0, { c with nowMs := atMs }, [], -1, FSA_OK)
    else do
      let c1 := { c with nowMs := c.due next.toNat }
      let evId := Int.ofNat (cm.timerEvents.getD next.toNat 0)
      let (okF, c2, emits, lastRule, errF) ← evalExtFireTimed cfg cm c1 emptyEnv evId next FSA_OK
      if okF then
        some (1, c2, emits, lastRule, FSA_OK)
      else
        some (-1, c2, emits, lastRule, if errF != FSA_OK then errF else FSA_ERR_INVALID_ARG)

/-- Mirrors `<pfx>_advance` bounded by `fuel` steps (matching `steps >= maxTimerSteps`). -/
def evalExtAdvanceAux (cfg : CExtRuntimeCfg) (cm : CExtModule) (c : CExtMachine)
    (atMs : Int) (emitsAcc : List CEmit) : Nat → Option (Bool × CExtMachine × List CEmit × Int)
  | 0 =>
      let nd := evalExtNextDueMs cm c
      if nd ≥ 0 && nd ≤ atMs then
        some (false, c, emitsAcc, FSA_ERR_TIMER_STEPS)
      else
        match evalExtAdvanceOne cfg cm c atMs with
        | none => none
        | some (rc, c', ems, _, err) =>
            if rc < 0 then some (false, c', emitsAcc ++ ems, err)
            else if rc == 0 then some (true, c', emitsAcc ++ ems, FSA_OK)
            else some (false, c', emitsAcc ++ ems, FSA_ERR_TIMER_STEPS)
  | fuel + 1 =>
      match evalExtAdvanceOne cfg cm c atMs with
      | none => none
      | some (rc, c', ems, _, err) =>
          if rc < 0 then some (false, c', emitsAcc ++ ems, err)
          else if rc == 0 then some (true, c', emitsAcc ++ ems, FSA_OK)
          else evalExtAdvanceAux cfg cm c' atMs (emitsAcc ++ ems) fuel

def evalExtAdvance (cfg : CExtRuntimeCfg) (cm : CExtModule) (c : CExtMachine)
    (atMs : Int) : Option (Bool × CExtMachine × List CEmit × Int) :=
  evalExtAdvanceAux cfg cm c atMs [] cm.maxTimerSteps

/-- Mirrors `<pfx>_step_ws` for timed extended modules.
    Returns `(rc, c', emits, lastRule)`. -/
def evalExtStepWsTimed (cfg : CExtRuntimeCfg) (cm : CExtModule) (c : CExtMachine)
    (nowMs event : Int) (args : List CExtVal) : Option (Int × CExtMachine × List CEmit × Int) :=
  let nerr := fsaNormExtEventArgs cm event args
  if nerr != FSA_OK then
    some (-nerr, c, [], -1)
  else do
    let (advOk, c1, advEmits, advErr) ← evalExtAdvance cfg cm c nowMs
    if !advOk then
      let cOut := if cfg.atomicRollback then c else c1
      some (if advErr != FSA_OK then -advErr else -FSA_ERR_INVALID_ARG, cOut, advEmits, -1)
    else if event ≥ 0 then do
      let env := argsToEnv args
      let (okF, c2, evEmits, lastRule, errF) ← evalExtFireTimed cfg cm c1 env event (-1) FSA_OK
      if okF then
        some (FSA_OK, c2, advEmits ++ evEmits, lastRule)
      else
        let cOut := if cfg.atomicRollback then c else c2
        some (if errF != FSA_OK then -errF else -FSA_ERR_INVALID_ARG, cOut, advEmits ++ evEmits, lastRule)
    else if cfg.checkInvariants then do
      let (okI, errI) ← evalExtInvs cfg cm.byteCap c1 emptyEnv FSA_OK cm.invariants
      if okI then
        some (FSA_OK, c1, advEmits, -1)
      else
        let cOut := if cfg.atomicRollback then c else c1
        some (if errI != FSA_OK then -errI else -FSA_ERR_INVALID_ARG, cOut, advEmits, -1)
    else
      some (FSA_OK, c1, advEmits, -1)

/-- Mirrors `<pfx>_tick_one_ws` for timed extended modules.
    Returns `(rc, c', emits, lastRule)`. -/
def evalExtTickOneWsTimed (cfg : CExtRuntimeCfg) (cm : CExtModule) (c : CExtMachine)
    (upToMs : Int) : Option (Int × CExtMachine × List CEmit × Int) := do
  let (rc, c', ems, lastRule, err) ← evalExtAdvanceOne cfg cm c upToMs
  if rc < 0 then
    let cOut := if cfg.atomicRollback then c else c'
    some (if err != FSA_OK then -err else -FSA_ERR_INVALID_ARG, cOut, ems, lastRule)
  else
    some (rc, c', ems, lastRule)

/-- Timed state refinement relation covering state enum, clock, bounded scalar slots,
    bounded byte slots, and active timer table bijection. -/
def ExtTimedStateRel (numSVars numBVars numTimers : Nat) (bvarCaps : List Nat)
    (c : CExtMachine) (s : Snapshot) : Prop :=
  c.state = s.state ∧
  c.nowMs = s.now ∧
  inI64 c.nowMs ∧
  (∀ i, i < numSVars → c.svars i = s.values.integers i ∧ inI64 (c.svars i)) ∧
  (∀ i, i < numBVars → c.bvars i = s.values.buffers i ∧ (c.bvars i).length ≤ bvarCaps.getD i 0) ∧
  (s.timers.map TimerEntry.timer).Nodup ∧
  (∀ te ∈ s.timers, te.timer < numTimers ∧ c.active te.timer = true ∧ c.due te.timer = te.due ∧ inI64 (c.due te.timer)) ∧
  (∀ i, i < numTimers → c.active i = true → ∃ te ∈ s.timers, te.timer = i ∧ te.due = c.due i ∧ inI64 (c.due i))

theorem evalExtStepWsTimed_rollback_on_adv_err (cfg : CExtRuntimeCfg) (cm : CExtModule)
    (c c' : CExtMachine) (nowMs event rc lastRule : Int) (args : List CExtVal) (emits : List CEmit)
    (har : cfg.atomicRollback = true)
    (hneg : rc < 0)
    (hrun : evalExtStepWsTimed cfg cm c nowMs event args = some (rc, c', emits, lastRule)) :
    c' = c := by
  unfold evalExtStepWsTimed at hrun
  by_cases hnerr : (fsaNormExtEventArgs cm event args != FSA_OK) = true
  · simp only [hnerr, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrun
    exact hrun.2.1.symm
  · simp only [hnerr, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at hrun
    cases hadv : evalExtAdvance cfg cm c nowMs with
    | none => simp [hadv] at hrun
    | some ares =>
        rcases ares with ⟨advOk, c1, advEmits, advErr⟩
        simp only [hadv] at hrun
        cases advOk with
        | false =>
            simp only [Bool.not_false, ↓reduceIte, har, Option.some.injEq, Prod.mk.injEq] at hrun
            exact hrun.2.1.symm
        | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun
            by_cases hev : event ≥ 0
            · simp only [hev, ↓reduceIte] at hrun
              cases hf : evalExtFireTimed cfg cm c1 (argsToEnv args) event (-1) FSA_OK with
              | none => simp [hf] at hrun
              | some fres =>
                  rcases fres with ⟨okF, c2, evEmits, lr, errF⟩
                  simp only [hf] at hrun
                  cases okF with
                  | true =>
                      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrun
                      have : rc = FSA_OK := hrun.1.symm
                      unfold FSA_OK at this
                      omega
                  | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte, har, Option.some.injEq, Prod.mk.injEq] at hrun
                      exact hrun.2.1.symm
            · simp only [hev, ↓reduceIte] at hrun
              by_cases hci : cfg.checkInvariants = true
              · simp only [hci, ↓reduceIte] at hrun
                cases hi : evalExtInvs cfg cm.byteCap c1 emptyEnv FSA_OK cm.invariants with
                | none => simp [hi] at hrun
                | some ires =>
                    rcases ires with ⟨okI, errI⟩
                    simp only [hi] at hrun
                    cases okI with
                    | true =>
                        simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrun
                        have : rc = FSA_OK := hrun.1.symm
                        unfold FSA_OK at this
                        omega
                    | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte, har, Option.some.injEq, Prod.mk.injEq] at hrun
                        exact hrun.2.1.symm
              · simp only [hci, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrun
                have : rc = FSA_OK := hrun.1.symm
                unfold FSA_OK at this
                omega

end FormalSpecAgent.TVExtCore
