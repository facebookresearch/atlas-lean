/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.Basic
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Relation
import CSLibExt.TheoryOfComputation.CounterMachineHalting

/-!
# Undecidability for two identical communicating finite-state machines

`Cslib.CommunicatingFiniteStateMachines.not_tm2Decidable_boundedness_and_finiteReachabilityTree`
states the two undecidability results for arbitrary valid starting configurations and for empty
channels at the designated start state.
-/

@[expose] public section

namespace Cslib.CommunicatingFiniteStateMachines

open Cslib.Decidability (TM2Decidable)

/-- A transition `(p, (send, a), q)` moves from `p` to `q` by sending `a` if `send` is true,
or by receiving `a` otherwise.

Source: Finkel and McKenzie (1997), §2.1, doi:10.1016/S0304-3975(96)00026-6. The Boolean and
tuple encoding of their two action tags is defined here. -/
abbrev Transition := ℕ × (Bool × ℕ) × ℕ

/-- A finite machine, with its state and message names numbered separately from zero.

Source: Finkel and McKenzie (1997), §2.1, doi:10.1016/S0304-3975(96)00026-6. The numeric
enumeration and table-as-list representation of the finite sets are defined here. -/
structure Machine where
  /-- The number of states. -/
  stateCount : ℕ
  /-- The number of message symbols. -/
  alphabetSize : ℕ
  /-- The designated local start state. -/
  start : ℕ
  /-- The finite transition table. Repetition in this list does not change the relation. -/
  transitions : List Transition

/-- The machine is encoded by its three numeric fields and its finite list of transitions.

Source: The Lean encoding is defined here for the finite data of Finkel and McKenzie (1997),
§2.1, doi:10.1016/S0304-3975(96)00026-6. -/
instance instPrimcodableMachine : Primcodable Machine :=
  Primcodable.ofEquiv (ℕ × ℕ × ℕ × List Transition)
    { toFun := fun M ↦ (M.stateCount, M.alphabetSize, M.start, M.transitions)
      invFun := fun x ↦ ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- A local edge, ignoring whether a receive would be enabled in a global configuration.

Source: Finkel and McKenzie (1997), §2.1, doi:10.1016/S0304-3975(96)00026-6. The unlabelled
relation defined here forgets the action tag and message on each local transition. -/
def Machine.LocalStep (M : Machine) (p q : ℕ) : Prop :=
  ∃ (send : Bool) (a : ℕ), (p, (send, a), q) ∈ M.transitions

/-- An initial machine has a valid finite table and each locally accessible state can return
to the designated start by one or more transitions in the local graph.

Source: Finkel and McKenzie (1997), §2.1, doi:10.1016/S0304-3975(96)00026-6, definition of
an initial machine. The finite state and alphabet bounds specify validity of this encoding. -/
def Machine.IsInitial (M : Machine) : Prop :=
  M.start < M.stateCount ∧
    (∀ t ∈ M.transitions,
      t.1 < M.stateCount ∧ t.2.1.2 < M.alphabetSize ∧ t.2.2 < M.stateCount) ∧
    ∀ q, Relation.ReflTransGen M.LocalStep M.start q →
      Relation.TransGen M.LocalStep q M.start

/-- The local states of the left and right copies, followed by the left-to-right and
right-to-left channel words, each with its head at the beginning of the list.

Source: Finkel and McKenzie (1997), §2.1, doi:10.1016/S0304-3975(96)00026-6, definition of
a global state. The words are represented by lists here. -/
abbrev Configuration := ℕ × ℕ × List ℕ × List ℕ

/-- A configuration uses only state and symbol names in the machine's finite ranges.

Source: Finkel and McKenzie (1997), §2.1, doi:10.1016/S0304-3975(96)00026-6, the state and
alphabet domains of the global quadruple. Numeric range checks are specific to this encoding. -/
def Machine.ValidConfiguration (M : Machine) : Configuration → Prop
  | (p, q, u, v) =>
    p < M.stateCount ∧ q < M.stateCount ∧
      (∀ a ∈ u, a < M.alphabetSize) ∧ ∀ a ∈ v, a < M.alphabetSize

/-- The configuration with both copies at the designated start and both channels empty.

Source: Finkel and McKenzie (1997), §4 before Lemma 4.1 in the authors' copy,
doi:10.1016/S0304-3975(96)00026-6, their initial global state with both channel words empty. -/
def Machine.emptyStart (M : Machine) : Configuration := (M.start, M.start, [], [])

/-- One transition by either copy. Sending appends a symbol, receiving removes a matching
head, and the other local state and the other queue stay unchanged. Both copies use `M`.

Source: Finkel and McKenzie (1997), §2.1, doi:10.1016/S0304-3975(96)00026-6, the two cases of
one-step reachability. Each case here has a constructor for each choice of active machine. -/
inductive Step (M : Machine) : Configuration → Configuration → Prop where
  | sendLeft {p p' q a : ℕ} {u v : List ℕ} (h : (p, (true, a), p') ∈ M.transitions) :
      Step M (p, q, u, v) (p', q, u ++ [a], v)
  | sendRight {p q q' a : ℕ} {u v : List ℕ} (h : (q, (true, a), q') ∈ M.transitions) :
      Step M (p, q, u, v) (p, q', u, v ++ [a])
  | receiveLeft {p p' q a : ℕ} {u v : List ℕ} (h : (p, (false, a), p') ∈ M.transitions) :
      Step M (p, q, u, a :: v) (p', q, u, v)
  | receiveRight {p q q' a : ℕ} {u v : List ℕ} (h : (q, (false, a), q') ∈ M.transitions) :
      Step M (p, q, a :: u, v) (p, q', u, v)

/-- All configurations that can occur after finitely many steps from `c`, including `c`.

Source: Finkel and McKenzie (1997), §2.1, doi:10.1016/S0304-3975(96)00026-6, definition of
the reachability set. Here finite-step reachability is the reflexive transitive closure. -/
def reachableConfigurations (M : Machine) (c : Configuration) : Set Configuration :=
  {c' | Relation.ReflTransGen (Step M) c c'}

/-- The nodes of the reachability tree, encoded by finite paths from `c` with the initial
configuration omitted. The empty list encodes the root; paths with the same endpoint but
different histories are separate nodes.

Source: Finkel and McKenzie (1997), §2.1, doi:10.1016/S0304-3975(96)00026-6, definition of
the reachability tree. The representation of each node by its path from the root is given here. -/
def reachabilityTree (M : Machine) (c : Configuration) : Set (List Configuration) :=
  {path | (c :: path).IsChain (Step M)}

section Helpers

open Relation Cslib.Decidability
open Cslib.CounterMachineEquivalenceWanted (regBound instrReg instrReg_lt)

-- The number of steps remaining bounds all histories, including prefixes.
private def StepsBounded {α : Type*} (r : α → α → Prop) : ℕ → α → Prop
  | 0, a => ∀ b, ¬r a b
  | n + 1, a => ∀ b, r a b → StepsBounded r n b

private theorem length_le_of_stepsBounded {α : Type*} {r : α → α → Prop} {a : α}
    {n : ℕ} (h : StepsBounded r n a) {l : List α} (hl : (a :: l).IsChain r) :
    l.length ≤ n := by
  induction n generalizing a l with
  | zero =>
    cases l with
    | nil => simp
    | cons b l => exact (h b (List.isChain_cons_cons.mp hl).1).elim
  | succ n ih =>
    cases l with
    | nil => simp
    | cons b l =>
      obtain ⟨hab, htail⟩ := List.isChain_cons_cons.mp hl
      exact Nat.succ_le_succ (ih (h b hab) htail)

private theorem stepsBounded_of_terminal {α : Type*} {r : α → α → Prop}
    (det : ∀ a b c, r a b → r a c → b = c) {a b : α}
    (h : ReflTransGen r a b) (hb : ∀ c, ¬r b c) : ∃ n, StepsBounded r n a := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨0, hb⟩
  | head hab _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, fun c hac ↦ det _ _ _ hab hac ▸ hn⟩

private theorem finite_histories_of_bound {α : Type*} {r : α → α → Prop}
    (branch : ∀ a, {b | r a b}.Finite) {a : α} {n : ℕ} (h : StepsBounded r n a) :
    {l | (a :: l).IsChain r}.Finite := by
  induction n generalizing a with
  | zero =>
    refine (Set.finite_singleton []).subset ?_
    intro l hl
    cases l with
    | nil => simp
    | cons b l => exact (h b (List.isChain_cons_cons.mp hl).1).elim
  | succ n ih =>
    let s : α → Set (List α) := fun b ↦ List.cons b '' {l | (b :: l).IsChain r}
    refine ((Set.finite_singleton []).union ((branch a).biUnion
      fun b hb ↦ (ih (h b hb)).image (List.cons b))).subset ?_
    intro l hl
    cases l with
    | nil => exact Or.inl rfl
    | cons b l =>
      obtain ⟨hab, ht⟩ := List.isChain_cons_cons.mp hl
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨b, hab, show b :: l ∈ s b from ⟨l, ht, rfl⟩⟩)

private theorem finite_successors (M : Machine) (c : Configuration) :
    {d | Step M c d}.Finite := by
  rcases c with ⟨p, q, u, v⟩
  let next : Transition → List Configuration := fun t ↦
    [(t.2.2, q, u ++ [t.2.1.2], v), (p, t.2.2, u, v ++ [t.2.1.2]),
      (t.2.2, q, u, v.tail), (p, t.2.2, u.tail, v)]
  refine (List.finite_toSet (M.transitions.flatMap next)).subset ?_
  intro d hd
  change Step M _ d at hd
  cases hd with
  | sendLeft h => exact List.mem_flatMap.mpr ⟨_, h, by simp [next]⟩
  | sendRight h => exact List.mem_flatMap.mpr ⟨_, h, by simp [next]⟩
  | receiveLeft h => exact List.mem_flatMap.mpr ⟨_, h, by simp [next]⟩
  | receiveRight h => exact List.mem_flatMap.mpr ⟨_, h, by simp [next]⟩

private theorem finite_reachable_of_finite_histories {M : Machine} {c : Configuration}
    (h : (reachabilityTree M c).Finite) : (reachableConfigurations M c).Finite := by
  refine (h.image fun p ↦ (c :: p).getLast (by simp)).subset ?_
  intro d hd
  change ReflTransGen (Step M) c d at hd
  obtain ⟨l, hl, he⟩ := List.exists_isChain_cons_of_relationReflTransGen hd
  exact ⟨l, hl, he⟩

-- Messages 0, 1, and 2 are reserved for the return edges and the handshake.
-- A queue word is a sequence of register tokens and clock tokens followed by delimiter 3.
private abbrev Reader := ℕ × Bool
private abbrev Client := List ℕ × Reader

private def normalizedPC (prog : List CounterInstr) (p : ℕ) : ℕ := min p prog.length

private def drops : CounterInstr → Bool
  | .dec _ => true
  | _ => false

private def scanToken (ins : CounterInstr) (r : Reader) (a : ℕ) : Client :=
  let seen := instrReg ins + 5 == a
  (if drops ins && !r.2 && seen then [] else [a], r.1, r.2 || seen)

-- Each completed scan appends two clock tokens and deletes at most one register token.
private def closeScan (prog : List CounterInstr) (ins : CounterInstr) (r : Reader) : Client :=
  let next := normalizedPC prog (r.1 + 1)
  match ins with
  | .inc j => ([j + 5, 4, 4, 3], next, false)
  | .dec _ => ([4, 4, 3], next, false)
  | .jz _ q => ([4, 4, 3], if r.2 then next else normalizedPC prog q, false)

private def counterRead (prog : List CounterInstr) (r : Reader) (a : ℕ) : Option Client :=
  prog[r.1]?.map fun ins ↦ if a = 3 then closeScan prog ins r else scanToken ins r a

private inductive ClientStep (prog : List CounterInstr) :
    Client × List ℕ → Client × List ℕ → Prop where
  | write (a : ℕ) (w u : List ℕ) (r : Reader) :
      ClientStep prog ((a :: w, r), u) ((w, r), u ++ [a])
  | read {a : ℕ} {r : Reader} {d : Client} (u : List ℕ)
      (h : counterRead prog r a = some d) :
      ClientStep prog (([], r), a :: u) (d, u)

private theorem client_deterministic (prog : List CounterInstr) (a b c : Client × List ℕ)
    (hb : ClientStep prog a b) (hc : ClientStep prog a c) : b = c := by
  cases hb <;> cases hc
  · rfl
  · congr 1
    apply Option.some.inj
    exact ‹counterRead _ _ _ = some _›.symm.trans ‹counterRead _ _ _ = some _›

private theorem write_word (prog : List CounterInstr) (w u : List ℕ) (r : Reader) :
    ReflTransGen (ClientStep prog) ((w, r), u) (([], r), u ++ w) := by
  induction w generalizing u with
  | nil => simpa only [List.append_nil] using ReflTransGen.refl
  | cons a w ih =>
    exact (ReflTransGen.head (ClientStep.write a w u r)
      (by simpa only [List.append_assoc, List.singleton_append] using ih (u ++ [a])))

private theorem read_write {prog : List CounterInstr} {a : ℕ} {r r' : Reader}
    {w : List ℕ} (h : counterRead prog r a = some (w, r')) (u : List ℕ) :
    ReflTransGen (ClientStep prog) (([], r), a :: u) (([], r'), u ++ w) :=
  ReflTransGen.head (.read u h) (write_word prog w u r')

private def tokenWord (prog : List CounterInstr) (w : List ℕ) : Prop :=
  ∀ a ∈ w, 3 < a ∧ a < regBound prog + 5

private def afterScan (ins : CounterInstr) (seen : Bool) (w : List ℕ) : List ℕ :=
  if drops ins && !seen then w.erase (instrReg ins + 5) else w

private theorem scan_word {prog : List CounterInstr} {p : ℕ} {ins : CounterInstr}
    (hi : prog[p]? = some ins) {w : List ℕ} (hw : tokenWord prog w) (seen : Bool)
    (out : List ℕ) :
    ReflTransGen (ClientStep prog) (([], p, seen), w ++ 3 :: out)
      (([], p, seen || w.contains (instrReg ins + 5)), 3 :: (out ++ afterScan ins seen w)) := by
  induction w generalizing seen out with
  | nil => simpa [afterScan] using ReflTransGen.refl
  | cons a w ih =>
    have ha := hw a (List.mem_cons_self ..)
    have ht : tokenWord prog w := fun b hb ↦ hw b (List.mem_cons_of_mem _ hb)
    have hs : counterRead prog (p, seen) a = some (scanToken ins (p, seen) a) := by
      simp [counterRead, hi, show a ≠ 3 by omega]
    have h₁ := read_write hs (w ++ 3 :: out)
    have h₂ := ih ht (seen || instrReg ins + 5 == a)
      (out ++ (scanToken ins (p, seen) a).1)
    have hmerge : afterScan ins seen (a :: w) =
        (scanToken ins (p, seen) a).1 ++ afterScan ins (seen || instrReg ins + 5 == a) w := by
      simp only [afterScan, scanToken]
      by_cases he : a = instrReg ins + 5
      · subst a
        cases seen <;> cases hd : drops ins <;> simp_all
      · have he' : instrReg ins + 5 ≠ a := Ne.symm he
        cases seen <;> cases hd : drops ins <;> simp_all
    refine h₁.trans ?_
    rw [hmerge]
    simpa only [List.append_assoc, List.cons_append, List.contains_cons, Bool.or_assoc, scanToken]
      using h₂

private def represents (s : CounterState) (w : List ℕ) : Prop :=
  ∀ j, w.count (j + 5) = s.regs j

private theorem count_clock_tail (w : List ℕ) (j : ℕ) :
    (w ++ [4, 4]).count (j + 5) = w.count (j + 5) := by
  have h : 4 ≠ j + 5 := by omega
  have h' : j + 5 ≠ 4 := Ne.symm h
  simp_all

private theorem scan_round {prog : List CounterInstr} {s : CounterState} {w : List ℕ}
    (hpc : s.pc < prog.length) (hw : tokenWord prog w) (hr : represents s w) :
    ∃ v, tokenWord prog v ∧ represents (counterStep prog s) v ∧ w.length < v.length ∧
      ReflTransGen (ClientStep prog) (([], s.pc, false), w ++ [3])
        (([], normalizedPC prog (counterStep prog s).pc, false), v ++ [3]) := by
  let ins := prog[s.pc]
  have hi : prog[s.pc]? = some ins := List.getElem?_eq_getElem hpc
  have hb : instrReg ins < regBound prog := instrReg_lt (List.getElem_mem hpc)
  have h₁ := scan_word hi hw false []
  have hs : counterRead prog (s.pc, w.contains (instrReg ins + 5)) 3 =
      some (closeScan prog ins (s.pc, w.contains (instrReg ins + 5))) := by
    simp [counterRead, hi]
  simp only [Bool.false_or, List.nil_append] at h₁
  have h₂ := h₁.trans (read_write hs (afterScan ins false w))
  cases hint : ins with
  | inc j =>
    simp only [hint, instrReg] at hb
    refine ⟨w ++ [j + 5] ++ [4, 4], ?_, ?_, by simp, ?_⟩
    · intro a ha
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        at ha
      rcases ha with (ha | rfl) | rfl | rfl
      · exact hw a ha
      all_goals omega
    · intro k
      rw [count_clock_tail, List.count_append, hr]
      simp only [counterStep, hi, hint]
      by_cases hjk : k = j
      · subst k
        simp
      · simp [hjk, Ne.symm hjk]
    · simpa [counterStep, hi, hint, closeScan, afterScan, drops, List.append_assoc] using h₂
  | dec j =>
    refine ⟨w.erase (j + 5) ++ [4, 4], ?_, ?_, ?_, ?_⟩
    · intro a ha
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with ha | rfl | rfl
      · exact hw a (List.mem_of_mem_erase ha)
      all_goals omega
    · intro k
      rw [count_clock_tail]
      simp only [counterStep, hi, hint]
      by_cases hjk : k = j
      · subst k
        rw [List.count_erase_self, hr, Function.update_self]
      · have h : k + 5 ≠ j + 5 := by omega
        rw [List.count_erase_of_ne h, hr, Function.update_of_ne hjk]
    · have : w.length - 1 ≤ (w.erase (j + 5)).length := List.le_length_erase
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · simpa [counterStep, hi, hint, closeScan, afterScan, drops, instrReg, List.append_assoc]
        using h₂
  | jz j q =>
    refine ⟨w ++ [4, 4], ?_, ?_, by simp, ?_⟩
    · intro a ha
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with ha | rfl | rfl
      · exact hw a ha
      all_goals omega
    · intro k
      rw [count_clock_tail, hr]
      simp [counterStep, hi, hint]
    · have hzero : j + 5 ∉ w ↔ s.regs j = 0 := by
        rw [← hr, List.count_eq_zero]
      by_cases hm : j + 5 ∈ w
      · have hz : s.regs j ≠ 0 := fun he ↦ hzero.mpr he hm
        simpa [counterStep, hi, hint, closeScan, afterScan, drops, instrReg, hm, hz,
          List.append_assoc] using h₂
      · have hz := hzero.mp hm
        simpa [counterStep, hi, hint, closeScan, afterScan, drops, instrReg, hm, hz,
          List.append_assoc] using h₂

private def initialWord (x : ℕ) : List ℕ :=
  List.replicate x 5 ++ [3]

private theorem client_runs (prog : List CounterInstr) (x n : ℕ)
    (h : ∀ i < n, (counterExecN prog i (counterInit [x])).pc < prog.length) :
    ∃ w, tokenWord prog w ∧ represents (counterExecN prog n (counterInit [x])) w ∧
      x + n ≤ w.length ∧
      ReflTransGen (ClientStep prog) ((initialWord x, 0, false), [])
        (([], normalizedPC prog (counterExecN prog n (counterInit [x])).pc, false), w ++ [3]) := by
  induction n with
  | zero =>
    refine ⟨List.replicate x 5, ?_, ?_, by simp, ?_⟩
    · intro a ha
      obtain rfl := List.eq_of_mem_replicate ha
      simp [regBound]
    · intro j
      cases j with
      | zero => simp [counterExecN, counterInit]
      | succ j =>
        simp [counterExecN, counterInit, List.count_replicate]
    · simpa [normalizedPC, counterExecN, counterInit, initialWord]
        using write_word prog (initialWord x) [] (0, false)
  | succ n ih =>
    obtain ⟨w, hw, hr, hn, he⟩ := ih (fun i hi ↦ h i (by omega))
    have hpc := h n (by omega)
    simp only [normalizedPC, Nat.min_eq_left hpc.le] at he
    obtain ⟨v, hv, hrep, hlen, hrun⟩ := scan_round hpc hw hr
    refine ⟨v, hv, ?_, by omega, he.trans ?_⟩
    · simpa only [counterExecN, Function.iterate_succ_apply'] using hrep
    · simpa only [counterExecN, Function.iterate_succ_apply'] using hrun

private theorem client_halts {prog : List CounterInstr} {x : ℕ}
    (h : (counterEval prog [x]).Dom) :
    ∃ n, StepsBounded (ClientStep prog) n ((initialWord x, 0, false), []) := by
  have he := counterEval_dom_iff.mp h
  let n := Nat.find he
  have hn : prog.length ≤ (counterExecN prog n (counterInit [x])).pc := Nat.find_spec he
  have hlt : ∀ i < n, (counterExecN prog i (counterInit [x])).pc < prog.length :=
    fun i hi ↦ Nat.lt_of_not_ge (Nat.find_min he hi)
  obtain ⟨w, -, -, -, hw⟩ := client_runs prog x n hlt
  apply stepsBounded_of_terminal (client_deterministic prog) hw
  generalize w ++ [3] = u
  intro c hc
  cases hc with
  | read _ hread =>
    simp [counterRead, normalizedPC, Nat.min_eq_right hn] at hread

private inductive Location where
  | start
  | awaitReply
  | reply
  | relay
  | carry (a : ℕ)
  | client (c : Client)

private def Location.data : Location → ℕ × Client
  | .start => (0, [], 0, false)
  | .awaitReply => (1, [], 0, false)
  | .reply => (2, [], 0, false)
  | .relay => (3, [], 0, false)
  | .carry a => (4, [], a, false)
  | .client c => (5, c)

private def Location.code (s : Location) : ℕ := Encodable.encode s.data

private theorem Location.code_injective : Function.Injective Location.code := by
  intro a b h
  have h' := Encodable.encode_injective h
  cases a <;> cases b <;> simp_all [Location.data]

private abbrev Edge := Location × (Bool × ℕ) × Location

private def encodeEdge (e : Edge) : Transition := (e.1.code, e.2.1, e.2.2.code)

private def wireAlphabet (prog : List CounterInstr) : ℕ := regBound prog + 5

private def pushes (w : List ℕ) (r : Reader) : List Edge :=
  (List.range w.length).map fun k ↦
    let z := w.drop k
    (.client (z, r), (true, z.headI), .client (z.tail, r))

private def readerEdges (prog : List CounterInstr) (r : Reader) (a : ℕ) : List Edge :=
  (counterRead prog r a).toList.flatMap fun c ↦
    (.client ([], r), (false, a), .client c) :: pushes c.1 c.2

private def fixedEdges (prog : List CounterInstr) : List Edge :=
  let symbols := (List.range (wireAlphabet prog)).filter (3 ≤ ·)
  [(.start, (true, 1), .awaitReply), (.start, (false, 1), .reply),
    (.reply, (true, 2), .relay)] ++
    symbols.flatMap (fun a ↦ [(.relay, (false, a), .carry a), (.carry a, (true, a), .relay)]) ++
    (List.range prog.length).flatMap (fun p ↦
      [false, true].flatMap fun seen ↦ symbols.flatMap (readerEdges prog (p, seen)))

private def allEdges (prog : List CounterInstr) (x : ℕ) : List Edge :=
  (.awaitReply, (false, 2), .client (initialWord x, 0, false)) ::
    (pushes (initialWord x) (0, false) ++ fixedEdges prog)

-- The local graph can return to start on symbol 0, which no send edge produces.
private def addReturnEdges (edges : List Transition) : List Transition :=
  let s := Location.start.code
  (s, (false, 0), s) :: (edges ++ edges.flatMap fun e ↦
    [(e.1, (false, 0), s), (e.2.2, (false, 0), s)])

private def edgeWeight (e : Transition) : ℕ := e.1 + e.2.2

private def buildMachine (prog : List CounterInstr) (x : ℕ) : Machine :=
  let ts := addReturnEdges ((allEdges prog x).map encodeEdge)
  ⟨(ts.map edgeWeight).sum + 1, wireAlphabet prog, Location.start.code, ts⟩

private inductive LiveEdge (prog : List CounterInstr) (x : ℕ) : Edge → Prop where
  | hello : LiveEdge prog x (.start, (true, 1), .awaitReply)
  | accept : LiveEdge prog x (.start, (false, 1), .reply)
  | reply : LiveEdge prog x (.reply, (true, 2), .relay)
  | ready : LiveEdge prog x (.awaitReply, (false, 2), .client (initialWord x, 0, false))
  | receive {a} (h : 3 ≤ a ∧ a < wireAlphabet prog) :
      LiveEdge prog x (.relay, (false, a), .carry a)
  | echo {a} (h : 3 ≤ a ∧ a < wireAlphabet prog) :
      LiveEdge prog x (.carry a, (true, a), .relay)
  | write {a w r} (h : 3 ≤ a ∧ a < wireAlphabet prog) :
      LiveEdge prog x (.client (a :: w, r), (true, a), .client (w, r))
  | read {a r c} (h : 3 ≤ a ∧ a < wireAlphabet prog) (hc : counterRead prog r a = some c) :
      LiveEdge prog x (.client ([], r), (false, a), .client c)

private theorem allEdges_sound {prog : List CounterInstr} {x : ℕ} {e : Edge}
    (h : e ∈ allEdges prog x) : LiveEdge prog x e := by
  have hpush : ∀ {w r}, (∀ a ∈ w, 3 ≤ a ∧ a < wireAlphabet prog) →
      e ∈ pushes w r → LiveEdge prog x e := by
    intro w r hw he
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    have hlen : k < w.length := List.mem_range.mp hk
    cases hz : w.drop k with
    | nil => have hl := congrArg List.length hz; simp at hl; omega
    | cons a t =>
      simp only [List.headI_cons, List.tail_cons]
      exact .write (hw a (List.mem_of_mem_drop (hz.symm ▸ List.mem_cons_self ..)))
  simp only [allEdges, List.mem_cons, List.mem_append] at h
  rcases h with rfl | h | h
  · exact .ready
  · apply hpush (r := (0, false)) _ h
    simp only [initialWord, List.mem_append, List.mem_singleton, wireAlphabet]
    intro a ha
    rcases ha with ha | rfl
    · obtain rfl := List.eq_of_mem_replicate ha
      simp [regBound]
    · simp
  · simp only [fixedEdges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq] at h
    rcases h with ((rfl | rfl | rfl) | ⟨a, ha, rfl | rfl⟩) | ⟨p, hp, seen, _, a, ha, he⟩
    · exact .hello
    · exact .accept
    · exact .reply
    · exact .receive ha.symm
    · exact .echo ha.symm
    · cases hc : counterRead prog (p, seen) a with
      | none => simp [readerEdges, hc] at he
      | some c =>
        simp only [readerEdges, hc, Option.toList_some, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.mem_cons] at he
        rcases he with rfl | he
        · exact .read ha.symm hc
        · apply hpush _ he
          intro b hb
          have hi : ∃ ins, prog[p]? = some ins := by
            cases hi : prog[p]? <;> simp_all [counterRead]
          obtain ⟨ins, hi⟩ := hi
          have hj := instrReg_lt (List.mem_of_getElem? hi)
          by_cases hd : a = 3
          · subst a
            have hcc : c = closeScan prog ins (p, seen) := by simpa [counterRead, hi] using hc.symm
            subst c
            cases ins <;>
              simp only [closeScan, instrReg, List.mem_cons, List.not_mem_nil, or_false] at hb hj
            all_goals unfold wireAlphabet; omega
          · have hcc : c = scanToken ins (p, seen) a := by
              simpa [counterRead, hi, hd] using hc.symm
            subst c
            simp only [scanToken] at hb
            split at hb
            · simp at hb
            · obtain rfl := List.mem_singleton.mp hb
              exact ha.symm

private abbrev WireConfig := Location × Location × List ℕ × List ℕ

private def encodeConfig (c : WireConfig) : Configuration :=
  (c.1.code, c.2.1.code, c.2.2)

private inductive WireStep (prog : List CounterInstr) (x : ℕ) :
    WireConfig → WireConfig → Prop where
  | sendLeft {p q p' a u v} (h : LiveEdge prog x (p, (true, a), p')) :
      WireStep prog x (p, q, u, v) (p', q, u ++ [a], v)
  | sendRight {p q q' a u v} (h : LiveEdge prog x (q, (true, a), q')) :
      WireStep prog x (p, q, u, v) (p, q', u, v ++ [a])
  | receiveLeft {p q p' a u v} (h : LiveEdge prog x (p, (false, a), p')) :
      WireStep prog x (p, q, u, a :: v) (p', q, u, v)
  | receiveRight {p q q' a u v} (h : LiveEdge prog x (q, (false, a), q')) :
      WireStep prog x (p, q, a :: u, v) (p, q', u, v)

private def swapWire (c : WireConfig) : WireConfig := (c.2.1, c.1, c.2.2.2, c.2.2.1)

private theorem WireStep.swap {prog : List CounterInstr} {x : ℕ} {c d : WireConfig}
    (h : WireStep prog x c d) : WireStep prog x (swapWire c) (swapWire d) := by
  cases h with
  | sendLeft h => exact .sendRight h
  | sendRight h => exact .sendLeft h
  | receiveLeft h => exact .receiveRight h
  | receiveRight h => exact .receiveLeft h

private theorem bound_swap {prog : List CounterInstr} {x n : ℕ} {c : WireConfig}
    (h : StepsBounded (WireStep prog x) n c) :
    StepsBounded (WireStep prog x) n (swapWire c) := by
  induction n generalizing c with
  | zero => exact fun d hd ↦ h (swapWire d) hd.swap
  | succ n ih => exact fun d hd ↦ ih (h (swapWire d) hd.swap)

private theorem mem_buildMachine {prog : List CounterInstr} {x : ℕ} {e : Edge}
    (h : e ∈ allEdges prog x) : encodeEdge e ∈ (buildMachine prog x).transitions := by
  simp only [buildMachine, addReturnEdges, List.mem_cons, List.mem_append]
  exact Or.inr (Or.inl (List.mem_map_of_mem h))

private theorem edge_of_mem_machine {prog : List CounterInstr} {x : ℕ} {p q a : ℕ} {b : Bool}
    (h : (p, (b, a), q) ∈ (buildMachine prog x).transitions) :
    (b = false ∧ a = 0) ∨
      ∃ p' q', p'.code = p ∧ q'.code = q ∧ LiveEdge prog x (p', (b, a), q') := by
  simp only [buildMachine, addReturnEdges, List.mem_cons, List.mem_append, List.mem_flatMap,
    List.not_mem_nil, or_false] at h
  rcases h with h | h | ⟨e, _, h | h⟩
  · simp_all
  · obtain ⟨e, he, heq⟩ := List.mem_map.mp h
    obtain ⟨p', ⟨b', a'⟩, q'⟩ := e
    simp only [encodeEdge, Prod.mk.injEq] at heq
    obtain ⟨hp, ⟨rfl, rfl⟩, hq⟩ := heq
    exact Or.inr ⟨p', q', hp, hq, allEdges_sound he⟩
  · simp_all
  · simp_all

private theorem edge_at {prog : List CounterInstr} {x : ℕ} {p : Location} {q a : ℕ} {b : Bool}
    (hn : b = true ∨ a ≠ 0) (h : (p.code, (b, a), q) ∈ (buildMachine prog x).transitions) :
    ∃ q', q'.code = q ∧ LiveEdge prog x (p, (b, a), q') := by
  rcases edge_of_mem_machine h with ⟨rfl, rfl⟩ | ⟨p', q', hp, hq, he⟩
  · simp at hn
  · obtain rfl := Location.code_injective hp
    exact ⟨q', hq, he⟩

private theorem lift_wire_step {prog : List CounterInstr} {x : ℕ} {c : WireConfig}
    (hu : 0 ∉ c.2.2.1) (hv : 0 ∉ c.2.2.2) {d : Configuration}
    (h : Step (buildMachine prog x) (encodeConfig c) d) :
    ∃ c', WireStep prog x c c' ∧ encodeConfig c' = d := by
  obtain ⟨p, q, u, v⟩ := c
  change 0 ∉ u at hu
  change 0 ∉ v at hv
  change Step _ (p.code, q.code, u, v) d at h
  cases h with
  | sendLeft he =>
    obtain ⟨q', rfl, hs⟩ := edge_at (Or.inl rfl) he
    exact ⟨_, .sendLeft hs, rfl⟩
  | sendRight he =>
    obtain ⟨q', rfl, hs⟩ := edge_at (Or.inl rfl) he
    exact ⟨_, .sendRight hs, rfl⟩
  | receiveLeft he =>
    obtain ⟨q', rfl, hs⟩ := edge_at (Or.inr fun ha ↦ hv (ha ▸ List.mem_cons_self ..)) he
    exact ⟨_, .receiveLeft hs, rfl⟩
  | receiveRight he =>
    obtain ⟨q', rfl, hs⟩ := edge_at (Or.inr fun ha ↦ hu (ha ▸ List.mem_cons_self ..)) he
    exact ⟨_, .receiveRight hs, rfl⟩

private theorem LiveEdge.nonzero_send {prog : List CounterInstr} {x a : ℕ} {p q : Location}
    (h : LiveEdge prog x (p, (true, a), q)) : a ≠ 0 := by
  cases h <;> omega

private theorem bound_encode {prog : List CounterInstr} {x n : ℕ} {c : WireConfig}
    (h : StepsBounded (WireStep prog x) n c) (hu : 0 ∉ c.2.2.1) (hv : 0 ∉ c.2.2.2) :
    StepsBounded (Step (buildMachine prog x)) n (encodeConfig c) := by
  induction n generalizing c with
  | zero =>
    intro d hd
    obtain ⟨c', hc', -⟩ := lift_wire_step hu hv hd
    exact h c' hc'
  | succ n ih =>
    intro d hd
    obtain ⟨c', hc', rfl⟩ := lift_wire_step hu hv hd
    apply ih (h c' hc')
    all_goals
      cases hc' <;> rename_i he
      all_goals
        first
        | assumption
        | exact fun hm ↦ hu (List.mem_cons_of_mem _ hm)
        | exact fun hm ↦ hv (List.mem_cons_of_mem _ hm)
        | have hne := he.nonzero_send
          simp_all [eq_comm (a := 0)]

private def activeConfig (c : Client) (a : Option ℕ) (u v : List ℕ) : WireConfig :=
  (.client c, a.elim .relay .carry, u, v)

-- A relay receive and send cost two steps per outgoing symbol, or one for a held symbol.
private def pendingCost (a : Option ℕ) (u : List ℕ) : ℕ := 2 * u.length + a.toList.length

private theorem active_step {prog : List CounterInstr} {x : ℕ} {c : Client} {a : Option ℕ}
    {u v : List ℕ} {d : WireConfig} (h : WireStep prog x (activeConfig c a u v) d) :
    ∃ c' a' u' v', d = activeConfig c' a' u' v' ∧
      (ClientStep prog (c, v ++ a.toList ++ u) (c', v' ++ a'.toList ++ u') ∧
        pendingCost a' u' ≤ pendingCost a u + 2 ∨
      (c, v ++ a.toList ++ u) = (c', v' ++ a'.toList ++ u') ∧
        pendingCost a' u' < pendingCost a u) := by
  cases h with
  | sendLeft h =>
    cases h with
    | write _ =>
      refine ⟨_, a, _, v, rfl, Or.inl ⟨?_, by simp [pendingCost]; omega⟩⟩
      simpa only [List.append_assoc] using ClientStep.write _ _ (v ++ a.toList ++ u) _
  | receiveLeft h =>
    cases h with
    | read _ hr =>
      refine ⟨_, a, u, _, rfl, Or.inl ⟨?_, by omega⟩⟩
      exact ClientStep.read _ hr
  | sendRight h =>
    cases a with
    | none => cases h
    | some a =>
      cases h with
      | echo _ =>
        refine ⟨c, none, u, _, rfl, Or.inr ⟨?_, ?_⟩⟩ <;> simp [pendingCost]
  | receiveRight h =>
    cases a with
    | some a => cases h
    | none =>
      cases h with
      | receive _ =>
        refine ⟨c, some _, _, v, rfl, Or.inr ⟨?_, ?_⟩⟩
        · simp
        · simp [pendingCost]
          omega

private theorem active_bound {prog : List CounterInstr} {x n k : ℕ} {c : Client}
    {a : Option ℕ} {u v : List ℕ}
    (h : StepsBounded (ClientStep prog) n (c, v ++ a.toList ++ u))
    (hk : 3 * n + pendingCost a u ≤ k) :
    StepsBounded (WireStep prog x) k (activeConfig c a u v) := by
  induction k generalizing n c a u v with
  | zero =>
    intro d hd
    obtain ⟨c', a', u', v', rfl, ⟨hs, _⟩ | ⟨_, hc⟩⟩ := active_step hd
    · have hn : n = 0 := by omega
      subst n
      exact h _ hs
    · omega
  | succ k ih =>
    intro d hd
    obtain ⟨c', a', u', v', rfl, ⟨hs, hc⟩ | ⟨he, hc⟩⟩ := active_step hd
    · cases n with
      | zero => exact (h _ hs).elim
      | succ n => exact ih (h _ hs) (by omega)
    · exact ih (he ▸ h) (by omega)

-- If both copies send the greeting, neither receives the reply it needs to start.
private theorem empty_bound {prog : List CounterInstr} {x n : ℕ}
    (h : StepsBounded (ClientStep prog) n ((initialWord x, 0, false), [])) :
    StepsBounded (WireStep prog x) (3 * n + 4) (.start, .start, [], []) := by
  have hang : StepsBounded (WireStep prog x) (3 * n + 2) (.awaitReply, .awaitReply, [1], [1]) := by
    intro d hd
    cases hd <;> rename_i he <;> cases he
  have ready : StepsBounded (WireStep prog x) (3 * n + 1) (.awaitReply, .relay, [], [2]) := by
    intro d hd
    cases hd with
    | sendLeft he => cases he
    | sendRight he => cases he
    | receiveLeft he =>
      cases he
      exact active_bound (a := none) (u := []) (v := []) h (by simp [pendingCost])
  have reply : StepsBounded (WireStep prog x) (3 * n + 2) (.awaitReply, .reply, [], []) := by
    intro d hd
    cases hd with
    | sendLeft he => cases he
    | sendRight he => cases he; exact ready
  have sent : StepsBounded (WireStep prog x) (3 * n + 3) (.awaitReply, .start, [1], []) := by
    intro d hd
    cases hd with
    | sendLeft he => cases he
    | sendRight he => cases he; exact hang
    | receiveRight he => cases he; exact reply
  intro d hd
  cases hd with
  | sendLeft he => cases he; exact sent
  | sendRight he => cases he; exact bound_swap sent

private theorem mem_fixedEdges {prog : List CounterInstr} {x : ℕ} {e : Edge}
    (h : e ∈ fixedEdges prog) : e ∈ allEdges prog x := by
  exact List.mem_cons_of_mem _ (List.mem_append_right _ h)

private theorem mem_hello (prog : List CounterInstr) (x : ℕ) :
    (.start, (true, 1), .awaitReply) ∈ allEdges prog x :=
  mem_fixedEdges (by simp [fixedEdges])

private theorem mem_accept (prog : List CounterInstr) (x : ℕ) :
    (.start, (false, 1), .reply) ∈ allEdges prog x :=
  mem_fixedEdges (by simp [fixedEdges])

private theorem mem_reply (prog : List CounterInstr) (x : ℕ) :
    (.reply, (true, 2), .relay) ∈ allEdges prog x :=
  mem_fixedEdges (by simp [fixedEdges])

private theorem mem_ready (prog : List CounterInstr) (x : ℕ) :
    (.awaitReply, (false, 2), .client (initialWord x, 0, false)) ∈ allEdges prog x :=
  List.mem_cons_self ..

private theorem mem_relay {prog : List CounterInstr} {x a : ℕ}
    (ha : 3 ≤ a ∧ a < wireAlphabet prog) :
    (.relay, (false, a), .carry a) ∈ allEdges prog x ∧
      (.carry a, (true, a), .relay) ∈ allEdges prog x := by
  constructor <;> apply mem_fixedEdges
  all_goals
    refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, ?_, ?_⟩))
    · simp [ha.1, ha.2]
    · simp

private theorem mem_reader {prog : List CounterInstr} {x a : ℕ} {r : Reader} {c : Client}
    (ha : 3 ≤ a ∧ a < wireAlphabet prog) (hc : counterRead prog r a = some c) :
    (.client ([], r), (false, a), .client c) ∈ allEdges prog x ∧
      ∀ e ∈ pushes c.1 c.2, e ∈ allEdges prog x := by
  obtain ⟨p, seen⟩ := r
  have hp : p < prog.length := by
    by_contra! h
    simp [counterRead, List.getElem?_eq_none h] at hc
  have sub : ∀ e ∈ readerEdges prog (p, seen) a, e ∈ allEdges prog x := by
    intro e he
    apply mem_fixedEdges
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, by simp [hp], ?_⟩)
    refine List.mem_flatMap.mpr ⟨seen, by cases seen <;> simp, ?_⟩
    exact List.mem_flatMap.mpr ⟨a, by simp [ha.1, ha.2], he⟩
  constructor
  · apply sub
    simp [readerEdges, hc]
  · intro e he
    apply sub
    simp [readerEdges, hc, he]

private theorem mem_push_head (a : ℕ) (w : List ℕ) (r : Reader) :
    (.client (a :: w, r), (true, a), .client (w, r)) ∈ pushes (a :: w) r := by
  exact List.mem_map.mpr ⟨0, by simp, rfl⟩

private theorem mem_push_tail {a : ℕ} {w : List ℕ} {r : Reader} {e : Edge}
    (he : e ∈ pushes w r) : e ∈ pushes (a :: w) r := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
  have hk' := List.mem_range.mp hk
  refine List.mem_map.mpr ⟨k + 1, by simpa using hk', ?_⟩
  simp only [List.drop_succ_cons]

-- For the forward simulation, relay each outgoing message before the next client step.
private def canonicalConfig (c : Client × List ℕ) : Configuration :=
  encodeConfig (activeConfig c.1 none [] c.2)

private theorem reaches_initialClient (prog : List CounterInstr) (x : ℕ) :
    ReflTransGen (Step (buildMachine prog x)) (buildMachine prog x).emptyStart
      (canonicalConfig ((initialWord x, 0, false), [])) := by
  apply ReflTransGen.head (Step.sendLeft (mem_buildMachine (mem_hello prog x)))
  apply ReflTransGen.head (Step.receiveRight (mem_buildMachine (mem_accept prog x)))
  apply ReflTransGen.head (Step.sendRight (mem_buildMachine (mem_reply prog x)))
  exact ReflTransGen.single (Step.receiveLeft (mem_buildMachine (mem_ready prog x)))

private def Prepared (prog : List CounterInstr) (x : ℕ) (c : Client × List ℕ) : Prop :=
  (∀ e ∈ pushes c.1.1 c.1.2, e ∈ allEdges prog x) ∧
  ∀ a ∈ c.2, 3 ≤ a ∧ a < wireAlphabet prog

private theorem initial_prepared (prog : List CounterInstr) (x : ℕ) :
    Prepared prog x ((initialWord x, 0, false), []) :=
  ⟨fun _ he ↦ List.mem_cons_of_mem _ (List.mem_append_left _ he), by simp⟩

private theorem prepared_step {prog : List CounterInstr} {x : ℕ} {c d : Client × List ℕ}
    (hc : Prepared prog x c) (h : ClientStep prog c d) :
    Prepared prog x d ∧
      ReflTransGen (Step (buildMachine prog x)) (canonicalConfig c) (canonicalConfig d) := by
  cases h with
  | write a w u r =>
    have he := hc.1 _ (mem_push_head a w r)
    have ha : 3 ≤ a ∧ a < wireAlphabet prog := by cases allEdges_sound he; assumption
    have ⟨hr, hs⟩ := mem_relay (x := x) ha
    refine ⟨⟨fun _ hm ↦ hc.1 _ (mem_push_tail hm), ?_⟩, ?_⟩
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact hc.2 b hb
      · obtain rfl := List.mem_singleton.mp hb
        exact ha
    · exact ReflTransGen.head (Step.sendLeft (mem_buildMachine he))
        (ReflTransGen.head (Step.receiveRight (mem_buildMachine hr))
          (ReflTransGen.single (Step.sendRight (mem_buildMachine hs))))
  | read u h =>
    have ha := hc.2 _ (List.mem_cons_self ..)
    have ⟨he, hp⟩ := mem_reader (x := x) ha h
    exact ⟨⟨hp, fun _ hm ↦ hc.2 _ (List.mem_cons_of_mem _ hm)⟩,
      ReflTransGen.single (Step.receiveLeft (mem_buildMachine he))⟩

private theorem prepared_run {prog : List CounterInstr} {x : ℕ} {c d : Client × List ℕ}
    (hc : Prepared prog x c) (h : ReflTransGen (ClientStep prog) c d) :
    ReflTransGen (Step (buildMachine prog x)) (canonicalConfig c) (canonicalConfig d) := by
  suffices Prepared prog x d ∧
      ReflTransGen (Step (buildMachine prog x)) (canonicalConfig c) (canonicalConfig d) from this.2
  induction h with
  | refl => exact ⟨hc, .refl⟩
  | tail _ h ih =>
    obtain ⟨hwell, hstep⟩ := prepared_step ih.1 h
    exact ⟨hwell, ih.2.trans hstep⟩

private theorem halts_of_finite_configurations {prog : List CounterInstr} {x : ℕ}
    (h : (reachableConfigurations (buildMachine prog x) (buildMachine prog x).emptyStart).Finite) :
    (counterEval prog [x]).Dom := by
  classical
  by_contra hn
  rw [counterEval_dom_iff] at hn
  let s := (h.image fun c ↦ c.2.2.2.length).toFinset
  let n := s.sup id + 1
  have hlt : ∀ i < n, (counterExecN prog i (counterInit [x])).pc < prog.length :=
    fun i _ ↦ Nat.lt_of_not_ge fun hi ↦ hn ⟨i, hi⟩
  obtain ⟨w, -, -, hw, hrun⟩ := client_runs prog x n hlt
  have hreach := (reaches_initialClient prog x).trans (prepared_run (initial_prepared prog x) hrun)
  have hm : (w ++ [3]).length ∈ s := by
    have hmem : (w ++ [3]).length ∈
        (fun c : Configuration ↦ c.2.2.2.length) ''
          reachableConfigurations (buildMachine prog x) (buildMachine prog x).emptyStart :=
      ⟨_, hreach, rfl⟩
    simpa only [s, Set.Finite.mem_toFinset] using hmem
  have hs : (w ++ [3]).length ≤ s.sup id := Finset.le_sup (f := id) hm
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at hs
  omega

private theorem finite_tree_of_halts {prog : List CounterInstr} {x : ℕ}
    (h : (counterEval prog [x]).Dom) :
    (reachabilityTree (buildMachine prog x) (buildMachine prog x).emptyStart).Finite := by
  obtain ⟨n, hn⟩ := client_halts h
  exact finite_histories_of_bound (finite_successors _)
    (bound_encode (empty_bound hn) (by simp) (by simp))

private theorem machine_initial (prog : List CounterInstr) (x : ℕ) :
    (buildMachine prog x).IsInitial := by
  let M := buildMachine prog x
  let base := (allEdges prog x).map encodeEdge
  have hs : (M.start, (false, 0), M.start) ∈ M.transitions := List.mem_cons_self ..
  have hb : ∀ e ∈ M.transitions, edgeWeight e < M.stateCount := by
    intro e he
    change edgeWeight e < (M.transitions.map edgeWeight).sum + 1
    apply Nat.lt_succ_of_le
    have hm : edgeWeight e ∈ M.transitions.map edgeWeight := List.mem_map_of_mem he
    generalize M.transitions.map edgeWeight = l at hm ⊢
    induction l with
    | nil => simp at hm
    | cons a l ih =>
      rcases List.mem_cons.mp hm with h | h
      · rw [h, List.sum_cons]
        omega
      · have := ih h
        rw [List.sum_cons]
        omega
  have hstart : M.start < M.stateCount := by
    have h := hb _ hs
    unfold edgeWeight at h
    omega
  refine ⟨hstart, ?_, ?_⟩
  · rintro ⟨p, ⟨b, a⟩, q⟩ he
    have h := hb _ he
    change p + q < M.stateCount at h
    change p < M.stateCount ∧ a < M.alphabetSize ∧ q < M.stateCount
    refine ⟨by omega, ?_, by omega⟩
    rcases edge_of_mem_machine he with ⟨_, rfl⟩ | ⟨_, _, _, _, he'⟩
    · change 0 < wireAlphabet prog
      simp [wireAlphabet]
    · change a < wireAlphabet prog
      cases he' <;> simp_all [wireAlphabet]
  · intro q hq
    apply TransGen.single
    refine ⟨false, 0, ?_⟩
    cases hq with
    | refl => exact hs
    | tail _ ht =>
      obtain ⟨b, a, he⟩ := ht
      change (M.start, (false, 0), M.start) ∈ M.transitions at hs
      change (_, (b, a), q) ∈ addReturnEdges base at he
      simp only [addReturnEdges, List.mem_cons, List.mem_append, List.mem_flatMap,
        List.not_mem_nil, or_false] at he
      rcases he with he | he | ⟨e, _, he | he⟩
      · cases he
        exact hs
      · apply List.mem_cons_of_mem
        apply List.mem_append_right
        exact List.mem_flatMap.mpr ⟨_, he, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
      · cases he
        exact hs
      · cases he
        exact hs

private theorem primrec_initialWord : Primrec initialWord := by
  have h : Primrec fun n : ℕ ↦ List.replicate n (5 : ℕ) :=
    (Primrec.nat_rec₁ ([] : List ℕ)
      ((Primrec.list_cons.comp (Primrec.const 5) Primrec.snd).to₂)).of_eq fun n ↦ by
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [List.replicate_succ, ← ih]
  exact Primrec.list_append.comp h (Primrec.const [3])

private theorem primrec_client_code : Primrec fun c : Client ↦ (Location.client c).code :=
  Primrec.encode.comp ((Primrec.const 5).pair Primrec.id)

private theorem primrec_encoded_pushes :
    Primrec fun w : List ℕ ↦ (pushes w (0, false)).map encodeEdge := by
  have h := Primrec.list_drop.comp (α := List ℕ × ℕ) Primrec.snd Primrec.fst
  have hc : Primrec fun w : List ℕ × ℕ ↦ (Location.client (w.1.drop w.2, 0, false)).code :=
    primrec_client_code.comp (h.pair (Primrec.const (0, false)))
  have ht : Primrec fun w : List ℕ × ℕ ↦
      (Location.client ((w.1.drop w.2).tail, 0, false)).code :=
    primrec_client_code.comp ((Primrec.list_tail.comp h).pair (Primrec.const (0, false)))
  have he := hc.pair (((Primrec.const true).pair (Primrec.list_headI.comp h)).pair ht)
  simpa only [pushes, List.map_map, Function.comp_def, encodeEdge] using
    Primrec.list_map (Primrec.list_range.comp Primrec.list_length) he.to₂

private theorem primrec_addReturnEdges : Primrec addReturnEdges := by
  have hp {f : Transition → ℕ} (hf : Primrec f) :
      Primrec fun e ↦ (f e, (false, 0), Location.start.code) :=
    hf.pair (Primrec.const _)
  have he : Primrec₂ fun (_ : List Transition) (e : Transition) ↦
      [(e.1, (false, 0), Location.start.code), (e.2.2, (false, 0), Location.start.code)] :=
    (Primrec.list_cons.comp
      ((hp Primrec.fst).comp Primrec.snd)
      (Primrec.list_cons.comp ((hp (Primrec.snd.comp Primrec.snd)).comp Primrec.snd)
        (Primrec.const []))).to₂
  exact Primrec.list_cons.comp (Primrec.const _)
    (Primrec.list_append.comp Primrec.id (Primrec.list_flatMap Primrec.id he))

private theorem primrec_buildMachine (prog : List CounterInstr) : Primrec (buildMachine prog) := by
  have hs : Primrec fun x ↦ (allEdges prog x).map encodeEdge := by
    simp only [allEdges, List.map_cons, List.map_append]
    change Primrec fun x ↦
      (Location.awaitReply.code, (false, 2), (Location.client (initialWord x, 0, false)).code) ::
        ((pushes (initialWord x) (0, false)).map encodeEdge ++ (fixedEdges prog).map encodeEdge)
    exact Primrec.list_cons.comp
      ((Primrec.const Location.awaitReply.code).pair ((Primrec.const (false, 2)).pair
        (primrec_client_code.comp (primrec_initialWord.pair (Primrec.const (0, false))))))
      (Primrec.list_append.comp (primrec_encoded_pushes.comp primrec_initialWord)
        (Primrec.const _))
  have h := primrec_addReturnEdges.comp hs
  have hw : Primrec edgeWeight := Primrec.nat_add.comp Primrec.fst (Primrec.snd.comp Primrec.snd)
  have hs' := Primrec.succ.comp (Primrec.list_sum (Primrec.list_map h (hw.comp Primrec.snd).to₂))
  let e : Machine ≃ ℕ × ℕ × ℕ × List Transition :=
    { toFun := fun M ↦ (M.stateCount, M.alphabetSize, M.start, M.transitions)
      invFun := fun x ↦ ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (Primrec.of_equiv_symm (e := e)).comp
    (hs'.pair ((Primrec.const _).pair ((Primrec.const _).pair h)))

end Helpers

open Cslib.Decidability (counterEval tm2Decidable_of_manyOneReducible
  exists_not_tm2Decidable_dom_counterEval)

/-- **Undecidability for two identical initial communicating machines.** There is no algorithm
that decides whether the reachable configuration set is finite, and none that decides whether
the reachability tree is finite. Each claim is stated twice: for an input consisting of the
machine and an arbitrary valid initial global configuration, and for the restricted problem in
which the machine is the only input and its two copies start at its designated state with empty
channels. A multi-stack Turing machine need only give the right answer on the indicated valid
inputs; the total machine's answers on invalid encodings are unrestricted.

Source: A. Finkel and P. McKenzie, *Verifying identical communicating processes is undecidable*,
Theoret. Comput. Sci. 174 (1997), 217–230, doi:10.1016/S0304-3975(96)00026-6; Section 2.1 and
Theorems 3.9 and 4.2 in the authors' copy. -/
public theorem not_tm2Decidable_boundedness_and_finiteReachabilityTree :
    (¬ ∃ p : Machine × Configuration → Prop, TM2Decidable p ∧
      ∀ M c, M.IsInitial → M.ValidConfiguration c →
        (p (M, c) ↔ (reachableConfigurations M c).Finite)) ∧
    (¬ ∃ p : Machine × Configuration → Prop, TM2Decidable p ∧
      ∀ M c, M.IsInitial → M.ValidConfiguration c →
        (p (M, c) ↔ (reachabilityTree M c).Finite)) ∧
    (¬ ∃ p : Machine → Prop, TM2Decidable p ∧
      ∀ M, M.IsInitial → (p M ↔ (reachableConfigurations M M.emptyStart).Finite)) ∧
    (¬ ∃ p : Machine → Prop, TM2Decidable p ∧
      ∀ M, M.IsInitial → (p M ↔ (reachabilityTree M M.emptyStart).Finite))
    := by
  obtain ⟨prog, hprog⟩ := exists_not_tm2Decidable_dom_counterEval
  let M := buildMachine prog
  have hbounded (x : ℕ) :
      (counterEval prog [x]).Dom ↔ (reachableConfigurations (M x) (M x).emptyStart).Finite :=
    ⟨fun h ↦ finite_reachable_of_finite_histories (finite_tree_of_halts h),
      halts_of_finite_configurations⟩
  have htree (x : ℕ) :
      (counterEval prog [x]).Dom ↔ (reachabilityTree (M x) (M x).emptyStart).Finite :=
    ⟨finite_tree_of_halts, fun h ↦ halts_of_finite_configurations
      (finite_reachable_of_finite_histories h)⟩
  have hp : Primrec M := primrec_buildMachine prog
  have hpair : Primrec fun x ↦ (M x, (M x).emptyStart) :=
    hp.pair (Primrec.const (Location.start.code, Location.start.code, [], []))
  have hvalid (x : ℕ) : (M x).ValidConfiguration (M x).emptyStart :=
    ⟨(machine_initial prog x).1, (machine_initial prog x).1, by simp, by simp⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨p, hp', hc⟩
    exact hprog (tm2Decidable_of_manyOneReducible
      ⟨_, hpair.to_comp, fun x ↦ (hbounded x).trans
        (hc (M x) (M x).emptyStart (machine_initial prog x) (hvalid x)).symm⟩ hp')
  · rintro ⟨p, hp', hc⟩
    exact hprog (tm2Decidable_of_manyOneReducible
      ⟨_, hpair.to_comp, fun x ↦ (htree x).trans
        (hc (M x) (M x).emptyStart (machine_initial prog x) (hvalid x)).symm⟩ hp')
  · rintro ⟨p, hp', hc⟩
    exact hprog (tm2Decidable_of_manyOneReducible
      ⟨M, hp.to_comp, fun x ↦ (hbounded x).trans (hc (M x) (machine_initial prog x)).symm⟩ hp')
  · rintro ⟨p, hp', hc⟩
    exact hprog (tm2Decidable_of_manyOneReducible
      ⟨M, hp.to_comp, fun x ↦ (htree x).trans (hc (M x) (machine_initial prog x)).symm⟩ hp')

end Cslib.CommunicatingFiniteStateMachines
