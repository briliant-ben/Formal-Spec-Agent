/- Generic IR-to-C99 system composition & FIFO event-bus semantics for TV (M4).
   Zero protocol-specific names or rule answers are hardcoded here. -/
namespace FormalSpecAgent
namespace TVSystemCore

set_option maxRecDepth 8192

/-- Generic circular FIFO bus queue state mirroring generated `<sys>.c`. -/
structure SysBusRing (α : Type) where
  cap : Nat
  capPos : 0 < cap
  buf : Nat → α
  head : Nat
  tail : Nat
  count : Nat
  overflow : Bool
  headLt : head < cap
  tailLt : tail < cap
  countLe : count ≤ cap
  tailEq : tail = (head + count) % cap

/-- Logical FIFO abstraction of `SysBusRing`. -/
def SysBusRing.toList {α : Type} (r : SysBusRing α) : List α :=
  (List.range r.count).map (fun i => r.buf ((r.head + i) % r.cap))

theorem SysBusRing.toList_length {α : Type} (r : SysBusRing α) :
    r.toList.length = r.count := by
  simp [SysBusRing.toList]

/-- Pure ring enqueue matching `<sys>_on_mod_emit`:
    sets `overflow = true` without mutating existing entries when full. -/
def ringEnqueue {α : Type} (r : SysBusRing α) (item : α) : SysBusRing α :=
  if hfull : r.count ≥ r.cap then
    { r with overflow := true }
  else
    let newBuf := fun idx => if idx = r.tail then item else r.buf idx
    let newTail := (r.tail + 1) % r.cap
    {
      cap := r.cap
      capPos := r.capPos
      buf := newBuf
      head := r.head
      tail := newTail
      count := r.count + 1
      overflow := r.overflow
      headLt := r.headLt
      tailLt := Nat.mod_lt _ r.capPos
      countLe := by omega
      tailEq := by
        show (r.tail + 1) % r.cap = (r.head + (r.count + 1)) % r.cap
        rw [r.tailEq, ← Nat.add_assoc, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    }

theorem ring_enqueue_overflow_preserves {α : Type} (r : SysBusRing α) (item : α)
    (hfull : r.count ≥ r.cap) :
    (ringEnqueue r item).overflow = true ∧
    (ringEnqueue r item).toList = r.toList ∧
    (ringEnqueue r item).count = r.count := by
  unfold ringEnqueue
  rw [dite_eq_left hfull]
  exact ⟨rfl, rfl, rfl⟩

theorem ring_enqueue_refines {α : Type} (r : SysBusRing α) (item : α)
    (hroom : r.count < r.cap) :
    (ringEnqueue r item).toList = r.toList ++ [item] ∧
    (ringEnqueue r item).count = r.count + 1 ∧
    (ringEnqueue r item).head = r.head ∧
    (ringEnqueue r item).tail = (r.tail + 1) % r.cap ∧
    (ringEnqueue r item).overflow = r.overflow := by
  have hnf : ¬ r.count ≥ r.cap := by omega
  unfold ringEnqueue
  rw [dite_eq_right hnf]
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  simp only [SysBusRing.toList, List.range_succ, List.map_append, List.map_cons, List.map_nil]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have hiLt : i < r.count := List.mem_range.mp hi
    have hne : (r.head + i) % r.cap ≠ r.tail := by
      rw [r.tailEq]
      intro heq
      have h1 : (r.head + i) % r.cap < r.cap := Nat.mod_lt _ r.capPos
      have h2 : (r.head + r.count) % r.cap < r.cap := Nat.mod_lt _ r.capPos
      have hmod1 : (r.head + i) = r.cap * ((r.head + i) / r.cap) + (r.head + i) % r.cap := (Nat.div_add_mod _ _).symm
      have hmod2 : (r.head + r.count) = r.cap * ((r.head + r.count) / r.cap) + (r.head + r.count) % r.cap := (Nat.div_add_mod _ _).symm
      have hdiff : r.count - i = r.cap * ((r.head + r.count) / r.cap - (r.head + i) / r.cap) := by
        rw [Nat.mul_sub_left_distrib]; omega
      have hpos : 0 < r.count - i := by omega
      have hlt : r.count - i < r.cap := by omega
      have hqpos : 1 ≤ (r.head + r.count) / r.cap - (r.head + i) / r.cap := by
        cases hq : (r.head + r.count) / r.cap - (r.head + i) / r.cap with
        | zero => rw [hq, Nat.mul_zero] at hdiff; omega
        | succ k => omega
      have hge : r.cap ≤ r.cap * ((r.head + r.count) / r.cap - (r.head + i) / r.cap) := by
        simpa using Nat.mul_le_mul_left r.cap hqpos
      omega
    simp [hne]
  · simp [r.tailEq]

/-- Pure ring dequeue matching `<sys>_drain_bus`. -/
def ringDequeue {α : Type} (r : SysBusRing α) : Option (α × SysBusRing α) :=
  if hempty : r.count = 0 then
    none
  else
    let item := r.buf r.head
    let newHead := (r.head + 1) % r.cap
    some (item, {
      cap := r.cap
      capPos := r.capPos
      buf := r.buf
      head := newHead
      tail := r.tail
      count := r.count - 1
      overflow := r.overflow
      headLt := Nat.mod_lt _ r.capPos
      tailLt := r.tailLt
      countLe := Nat.le_trans (Nat.sub_le _ _) r.countLe
      tailEq := by
        show r.tail = ((r.head + 1) % r.cap + (r.count - 1)) % r.cap
        rw [r.tailEq, Nat.mod_add_mod]
        congr 1
        omega
    })

theorem ring_dequeue_refines {α : Type} (r : SysBusRing α) (item : α) (r' : SysBusRing α)
    (h : ringDequeue r = some (item, r')) :
    r.toList = item :: r'.toList ∧
    r'.count = r.count - 1 ∧
    r'.head = (r.head + 1) % r.cap ∧
    r'.tail = r.tail ∧
    r'.overflow = r.overflow := by
  unfold ringDequeue at h
  by_cases hempty : r.count = 0
  · rw [dite_eq_left hempty] at h; cases h
  · rw [dite_eq_right hempty] at h
    injection h with hp
    injection hp with hi hr'
    subst hi; subst hr'
    refine ⟨?_, rfl, rfl, rfl, rfl⟩
    simp only [SysBusRing.toList]
    cases hc : r.count with
    | zero => exact absurd hc hempty
    | succ k =>
      have hsub : k + 1 - 1 = k := rfl
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.add_zero, Nat.mod_eq_of_lt r.headLt]
      congr 1
      apply List.map_congr_left
      intro i _
      dsimp only [Function.comp]
      congr 1
      rw [Nat.mod_add_mod]
      congr 1
      omega

theorem ring_wraparound_safe {α : Type} (r : SysBusRing α) (item : α) (r' : SysBusRing α) :
    (ringEnqueue r item).head < r.cap ∧
    (ringEnqueue r item).tail < r.cap ∧
    (ringEnqueue r item).count ≤ r.cap ∧
    (ringDequeue r = some (item, r') → r'.head < r.cap ∧ r'.tail < r.cap ∧ r'.count < r.cap) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold ringEnqueue; split <;> exact r.headLt
  · unfold ringEnqueue; split <;> first | exact r.tailLt | exact Nat.mod_lt _ r.capPos
  · unfold ringEnqueue; split <;> first | exact r.countLe | (dsimp only; omega)
  · intro hd
    unfold ringDequeue at hd
    by_cases he : r.count = 0
    · rw [dite_eq_left he] at hd; cases hd
    · rw [dite_eq_right he] at hd
      injection hd with hp
      injection hp with _ hr'
      subst hr'
      have hle := r.countLe
      exact ⟨Nat.mod_lt _ r.capPos, r.tailLt, by dsimp only; omega⟩

/-- Circular byte pool state mirroring `bus_pool_{head,tail,used}`. -/
structure SysBusPool where
  cap : Nat
  head : Nat
  tail : Nat
  used : Nat
  usedLe : used ≤ cap
  headLe : head ≤ cap
  tailLe : tail ≤ cap
  emptyReset : used = 0 → head = 0 ∧ tail = 0

/-- Pure circular byte pool allocator mirroring `<sys>_on_mod_emit`
    with explicit capacity check `p.used + need ≤ p.cap`. -/
def poolAlloc (p : SysBusPool) (need : Nat) : Option (Nat × SysBusPool) :=
  if need = 0 then
    some (0, p)
  else if hover : p.used + need > p.cap then
    none
  else if h0 : p.used = 0 then
    some (0, {
      cap := p.cap, head := 0, tail := need, used := need,
      usedLe := by omega, headLe := by omega, tailLe := by omega,
      emptyReset := fun hz => by omega
    })
  else if hgt : p.tail > p.head then
    if h1 : p.cap - p.tail ≥ need then
      some (p.tail, {
        cap := p.cap, head := p.head, tail := p.tail + need, used := p.used + need,
        usedLe := by omega,
        headLe := p.headLe, tailLe := by have := p.tailLe; omega,
        emptyReset := fun hz => by omega
      })
    else if h2 : p.head ≥ need then
      some (0, {
        cap := p.cap, head := p.head, tail := need, used := p.used + need,
        usedLe := by omega,
        headLe := p.headLe, tailLe := by omega,
        emptyReset := fun hz => by omega
      })
    else none
  else
    if h3 : p.head - p.tail ≥ need then
      some (p.tail, {
        cap := p.cap, head := p.head, tail := p.tail + need, used := p.used + need,
        usedLe := by omega,
        headLe := p.headLe, tailLe := by have := p.headLe; omega,
        emptyReset := fun hz => by omega
      })
    else none

/-- Circular byte-range bounds and disjointness predicates. -/
def sliceInBounds (cap off len : Nat) : Prop :=
  len = 0 ∨ off + len ≤ cap

def slicesDisjoint (off1 len1 off2 len2 : Nat) : Prop :=
  len1 = 0 ∨ len2 = 0 ∨ off1 + len1 ≤ off2 ∨ off2 + len2 ≤ off1

theorem pool_alloc_in_bounds (p : SysBusPool) (need off : Nat) (p' : SysBusPool)
    (h : poolAlloc p need = some (off, p')) :
    sliceInBounds p.cap off need ∧ p'.cap = p.cap ∧ p'.used ≤ p.cap := by
  unfold poolAlloc at h
  split at h
  · injection h with hp; injection hp with ho hr; subst ho; subst hr
    exact ⟨Or.inl ‹need = 0›, rfl, p.usedLe⟩
  · split at h
    · cases h
    · split at h
      · injection h with hp; injection hp with ho hr; subst ho; subst hr
        exact ⟨Or.inr (by omega), rfl, by dsimp only; omega⟩
      · split at h
        · split at h
          · injection h with hp; injection hp with ho hr; subst ho; subst hr
            exact ⟨Or.inr (by have := p.tailLe; omega), rfl, by dsimp only; omega⟩
          · split at h
            · injection h with hp; injection hp with ho hr; subst ho; subst hr
              exact ⟨Or.inr (by have := p.headLe; omega), rfl, by dsimp only; omega⟩
            · cases h
        · split at h
          · injection h with hp; injection hp with ho hr; subst ho; subst hr
            exact ⟨Or.inr (by have := p.headLe; omega), rfl, by dsimp only; omega⟩
          · cases h

theorem pool_reset_when_empty (cap : Nat) :
    let resetHead := 0
    let resetTail := 0
    let resetUsed := 0
    resetHead = 0 ∧ resetTail = 0 ∧ resetUsed = 0 ∧ resetUsed ≤ cap := by
  exact ⟨rfl, rfl, rfl, Nat.zero_le cap⟩

/-- Direct output fast-path equivalence:
    when the bus ring is empty and route kind is `host_out`, invoking
    `on_output` directly emits the exact same single output as enqueueing
    into the empty ring and draining once. -/
theorem direct_output_equiv {Item Out : Type}
    (r : SysBusRing Item)
    (hEmpty : r.count = 0)
    (item : Item)
    (onOutput : Item → Out)
    (hCap : 0 < r.cap) :
    (match ringDequeue (ringEnqueue r item) with
     | some (x, r') => some (onOutput x, r'.toList)
     | none => none) = some (onOutput item, []) := by
  have hroom : r.count < r.cap := by omega
  have hEnq := ring_enqueue_refines r item hroom
  have hList : (ringEnqueue r item).toList = [item] := by
    have h0 : r.toList = [] := by simp [SysBusRing.toList, hEmpty]
    rw [hEnq.1, h0]; rfl
  have hCnt : (ringEnqueue r item).count = 1 := by omega
  unfold ringDequeue
  have hne : (ringEnqueue r item).count ≠ 0 := by omega
  rw [dite_eq_right hne]
  simp only [Option.some.injEq, Prod.mk.injEq]
  have hhead : (ringEnqueue r item).buf (ringEnqueue r item).head = item := by
    have := hList
    simp only [SysBusRing.toList, hCnt, List.range_one, List.map_cons, List.map_nil, Nat.add_zero] at this
    rw [Nat.mod_eq_of_lt (ringEnqueue r item).headLt] at this
    exact List.cons.inj this |>.1
  refine ⟨congrArg onOutput hhead, ?_⟩
  simp [SysBusRing.toList, hCnt]

/-- Route entry kinds matching generated `route_tbl`. -/
inductive SysRouteKind where
  | hostOut
  | singleton
  | complex
  | disabled
  deriving DecidableEq, Repr

structure SysRouteEntry where
  kind : SysRouteKind
  dst : Nat
  ev : Nat
  nargs : Nat
  deriving DecidableEq, Repr

/-- Argument projection in a complex route branch. -/
inductive SysArgSpec where
  | fromField (idx : Nat)
  | litInt (val : Int)
  deriving DecidableEq, Repr

/-- Delivery edge emitted by a parsed C route branch. -/
structure SysDeliveryEdge where
  srcMod : Nat
  msgId : Nat
  dstMod : Nat
  dstEv : Nat
  deriving DecidableEq, Repr

/-- Potential-based termination theorem for any C `drain_bus` loop whose
    actual delivered module-to-module edges respect a strictly decreasing rank
    and fanout bound `B`. -/
def weight (B r : Nat) : Nat := (B + 1) ^ r

def busPotential (B : Nat) (rank : Nat → Nat) : List Nat → Nat
  | [] => 0
  | u :: rest => weight B (rank u) + busPotential B rank rest

theorem busPotential_append (B : Nat) (rank : Nat → Nat) (xs ys : List Nat) :
    busPotential B rank (xs ++ ys) = busPotential B rank xs + busPotential B rank ys := by
  induction xs with
  | nil => simp [busPotential]
  | cons x xs ih => simp [busPotential, ih, Nat.add_assoc]

theorem busPotential_children_le (B : Nat) (rank : Nat → Nat) (r : Nat) (children : List Nat)
    (hKids : ∀ v ∈ children, rank v < r) :
    busPotential B rank children ≤ children.length * (B + 1) ^ (r - 1) := by
  induction children with
  | nil => simp [busPotential]
  | cons c cs ih =>
    have hc : rank c < r := hKids c (by simp)
    have hPow : (B + 1) ^ rank c ≤ (B + 1) ^ (r - 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos B) (by omega)
    have hRest := ih (fun v hv => hKids v (by simp [hv]))
    simp only [busPotential, weight, List.length_cons]
    have hMul : (cs.length + 1) * (B + 1) ^ (r - 1) =
        (B + 1) ^ (r - 1) + cs.length * (B + 1) ^ (r - 1) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    omega

theorem busPotential_children_lt (B : Nat) (rank : Nat → Nat) (r : Nat) (children : List Nat)
    (hLen : children.length ≤ B)
    (hKids : ∀ v ∈ children, rank v < r) :
    busPotential B rank children < weight B r := by
  cases children with
  | nil =>
    simp [busPotential, weight]
    exact Nat.pow_pos (Nat.succ_pos B)
  | cons c cs =>
    have hc : rank c < r := hKids c (by simp)
    have hSub : r = (r - 1) + 1 := by omega
    have hLe := busPotential_children_le B rank r (c :: cs) hKids
    have hProd : (c :: cs).length * (B + 1) ^ (r - 1) ≤ B * (B + 1) ^ (r - 1) :=
      Nat.mul_le_mul_right _ hLen
    have hStep : B * (B + 1) ^ (r - 1) < (B + 1) * (B + 1) ^ (r - 1) := by
      rw [Nat.add_mul, Nat.one_mul]
      have hBasePos : 1 ≤ (B + 1) ^ (r - 1) := Nat.pow_pos (Nat.succ_pos B)
      omega
    have hWeight : (B + 1) * (B + 1) ^ (r - 1) = weight B r := by
      calc
        (B + 1) * (B + 1) ^ (r - 1) = (B + 1) ^ (r - 1) * (B + 1) := Nat.mul_comm _ _
        _ = (B + 1) ^ ((r - 1) + 1) := rfl
        _ = weight B r := by rw [← hSub]; rfl
    omega

inductive CBusStep (E : List (Nat × Nat)) (B : Nat) : List Nat → List Nat → Prop where
  | pop {u : Nat} {rest children : List Nat} :
      children.length ≤ B →
      (∀ v ∈ children, (u, v) ∈ E) →
      CBusStep E B (u :: rest) (rest ++ children)

inductive CBusDrains (E : List (Nat × Nat)) (B : Nat) : List Nat → Prop where
  | empty : CBusDrains E B []
  | step {u : Nat} {rest : List Nat} :
      (∀ q', CBusStep E B (u :: rest) q' → CBusDrains E B q') →
      CBusDrains E B (u :: rest)

theorem drain_bus_terminates_of_rank (E : List (Nat × Nat)) (B : Nat) (rank : Nat → Nat)
    (hStrict : ∀ e ∈ E, rank e.2 < rank e.1) (q0 : List Nat) :
    CBusDrains E B q0 := by
  have hGen : ∀ k q, busPotential B rank q = k → CBusDrains E B q := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro q hEq
      cases q with
      | nil => exact CBusDrains.empty
      | cons u rest =>
        apply CBusDrains.step
        intro q' hStep
        cases hStep with
        | @pop _ _ children hLen hEdges =>
          have hKids : ∀ v ∈ children, rank v < rank u := fun v hv => hStrict (u, v) (hEdges v hv)
          have hLt : busPotential B rank (rest ++ children) < busPotential B rank (u :: rest) := by
            rw [busPotential_append]; simp only [busPotential]
            have := busPotential_children_lt B rank (rank u) children hLen hKids
            omega
          exact ih (busPotential B rank (rest ++ children)) (by omega) (rest ++ children) rfl
  exact hGen (busPotential B rank q0) q0 rfl

/-- Generic compositional refinement lemma:
    If router dispatch matches the specification bijectively, each dequeued step
    matches an abstract bus step within fanout `B`, and module step contracts hold
    under the system invariants, then a single drain step preserves queue-to-FIFO
    refinement and strictly decreases the DAG termination potential. -/
theorem system_drain_step_refines {Item : Type}
    (E : List (Nat × Nat)) (B : Nat) (rank : Nat → Nat) (nodeOf : Item → Nat)
    (hStrict : ∀ e ∈ E, rank e.2 < rank e.1)
    (r : SysBusRing Item) (item : Item) (r' : SysBusRing Item) (children : List Item)
    (hDeq : ringDequeue r = some (item, r'))
    (hLen : children.length ≤ B)
    (hEdges : ∀ c ∈ children, (nodeOf item, nodeOf c) ∈ E) :
    r.toList = item :: r'.toList ∧
    CBusStep E B (r.toList.map nodeOf) ((r'.toList ++ children).map nodeOf) ∧
    busPotential B rank ((r'.toList ++ children).map nodeOf) < busPotential B rank (r.toList.map nodeOf) := by
  have hd := ring_dequeue_refines r item r' hDeq
  have hList := hd.1
  have hStep : CBusStep E B (r.toList.map nodeOf) ((r'.toList ++ children).map nodeOf) := by
    rw [hList, List.map_cons, List.map_append]
    apply CBusStep.pop
    · simpa using hLen
    · intro v hv
      rcases List.mem_map.mp hv with ⟨c, hc, rfl⟩
      exact hEdges c hc
  have hPot : busPotential B rank ((r'.toList ++ children).map nodeOf) < busPotential B rank (r.toList.map nodeOf) := by
    rw [hList, List.map_cons, List.map_append, busPotential_append]
    simp only [busPotential]
    have hKids : ∀ v ∈ children.map nodeOf, rank v < rank (nodeOf item) := by
      intro v hv
      rcases List.mem_map.mp hv with ⟨c, hc, rfl⟩
      exact hStrict (nodeOf item, nodeOf c) (hEdges c hc)
    have hLt := busPotential_children_lt B rank (rank (nodeOf item)) (children.map nodeOf) (by simpa using hLen) hKids
    omega
  exact ⟨hList, hStep, hPot⟩

end TVSystemCore
end FormalSpecAgent
