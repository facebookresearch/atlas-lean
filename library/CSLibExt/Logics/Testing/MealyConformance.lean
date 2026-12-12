/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Transducers.Sequential
public import CSLibExt.Logics.Testing.TestAdequacy
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Mealy-machine conformance and bounded fault domains

For the classical bounded-state setup, see Peleska, *Complete property-oriented testing with
symbolic methods*, §1, p. 1. For completeness relative to a fault domain and the state bound,
see Kocsis and Rot, *Complete test suites for automata in monoidal closed categories*,
arXiv:2411.13412v2, Definition 2.2 and the following paragraph. We use the traditional Mealy
semantics discussed in §5.1: compare entire output words from the machines' start states.
The bound limits implementation states, not input word lengths or the specification's state
count. These definitions do not construct a suite or prove the W-method.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Automata.MealyMachine

variable {S T I O : Type*}

/-- A total deterministic Mealy machine produces one output letter per input letter. -/
theorem length_runOut (M : MealyMachine S I O) (s : S) (xs : List I) :
    (M.runOut s xs).length = xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [runOut_cons, List.length_cons, ih]

/-- An implementation conforms to a specification when their start-state output words agree
on every input word, regardless of the machines' state representations. -/
def Conforms (impl : MealyMachine T I O) (spec : MealyMachine S I O) : Prop :=
  ∀ xs, impl.transduce xs = spec.transduce xs

/-- An implementation passes a finite suite if its output word agrees with the specification's
on each input word in the suite. Each test starts both machines in their initial states. -/
def PassesSuite (impl : MealyMachine T I O) (spec : MealyMachine S I O)
    (suite : Finset (List I)) : Prop :=
  Cslib.Testing.Passes impl.transduce (fun xs ys => ys = spec.transduce xs) suite

/-- The fault domain at state bound `m` contains precisely the machines with finite state
space and at most `m` states. The explicit finiteness condition excludes infinite state spaces,
for which `Nat.card` is zero. Count all states, not just reachable ones. -/
def InFaultDomain (m : ℕ) (_ : MealyMachine T I O) : Prop :=
  Finite T ∧ Nat.card T ≤ m

/-- A suite is `m`-complete if every implementation with at most `m` states that passes it
conforms to the specification. The definition uses canonical carriers `Fin n`;
`MComplete.conforms_of_passes` transfers the guarantee to any finite state carrier. -/
def MComplete (spec : MealyMachine S I O) (m : ℕ) (suite : Finset (List I)) : Prop :=
  ∀ n ≤ m, ∀ impl : MealyMachine (Fin n) I O, impl.PassesSuite spec suite → impl.Conforms spec

private def reindex (M : MealyMachine T I O) (e : T ≃ S) : MealyMachine S I O where
  start := e M.start
  step s x := (e (M.step (e.symm s) x).1, (M.step (e.symm s) x).2)

private theorem runOut_reindex (M : MealyMachine T I O) (e : T ≃ S) (s : T) (xs : List I) :
    (reindex M e).runOut (e s) xs = M.runOut s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
      have hstep : (reindex M e).step (e s) x = (e (M.step s x).1, (M.step s x).2) := by
        simp only [reindex, Equiv.symm_apply_apply]
      rw [runOut_cons, runOut_cons, hstep]
      exact congrArg (List.cons (M.step s x).2) (ih (M.step s x).1)

private theorem transduce_reindex (M : MealyMachine T I O) (e : T ≃ S) (xs : List I) :
    (reindex M e).transduce xs = M.transduce xs :=
  runOut_reindex M e M.start xs

/-- Completeness transfers to every implementation in the bounded fault domain, even if its
state type lies in a different universe from the specification's state type. -/
theorem MComplete.conforms_of_passes {spec : MealyMachine S I O} {m : ℕ}
    {suite : Finset (List I)} (h : spec.MComplete m suite) (impl : MealyMachine T I O)
    (hdom : impl.InFaultDomain m) (hpass : impl.PassesSuite spec suite) : impl.Conforms spec := by
  have hpos : 0 < Nat.card T := Nat.card_pos_iff.mpr ⟨⟨impl.start⟩, hdom.1⟩
  let e := Nat.equivFinOfCardPos (Nat.ne_of_gt hpos)
  have hout (xs : List I) : (reindex impl e).transduce xs = impl.transduce xs :=
    transduce_reindex impl e xs
  have hpass' : (reindex impl e).PassesSuite spec suite :=
    fun xs hx => (hout xs).trans (hpass xs hx)
  have hconf := h (Nat.card T) hdom.2 (reindex impl e) hpass'
  exact fun xs => (hout xs).symm.trans (hconf xs)

/-- Completeness is equivalent to quantification over all implementations in the fault domain
whose state type is in `Type 0`. Use `MComplete.conforms_of_passes` for the forward implication
with a state type in any universe. -/
theorem mComplete_iff_forall_inFaultDomain (spec : MealyMachine S I O) (m : ℕ)
    (suite : Finset (List I)) : spec.MComplete m suite ↔
      ∀ (Q : Type) (impl : MealyMachine Q I O),
        impl.InFaultDomain m → impl.PassesSuite spec suite → impl.Conforms spec := by
  constructor
  · intro h _ impl
    exact h.conforms_of_passes impl
  · intro h n hn impl hpass
    exact h (Fin n) impl ⟨inferInstance, by simpa only [Nat.card_fin] using hn⟩ hpass

/-- **Completeness of a set of test words.** A set of inputs is complete at bound $m$ if,
for every implementation with at most $m$ states, agreement on that set implies agreement
on every input. The definition ranges over finite ordinal state carriers; the equivalence
below permits arbitrary state representations. Every test starts at the initial state and
compares the whole output word, and the set of tests need not be finite.

Sources: Peleska, [§1, p. 1](https://www.informatik.uni-bremen.de/agbs/projects/cpotsm/cpotsm.pdf#page=1),
for the bounded deterministic model. Kocsis and Rot,
[Definition 2.2, p. 4](https://arxiv.org/pdf/2411.13412v2#page=4), for the fault-domain
criterion, and [§5.1, p. 13](https://arxiv.org/pdf/2411.13412v2#page=13), for the distinction
between full output words and last-transition observations in Mealy testing. -/
def SetComplete (spec : MealyMachine S I O) (m : ℕ) (tests : Set (List I)) : Prop :=
  ∀ n ≤ m, ∀ impl : MealyMachine (Fin n) I O,
    (∀ xs ∈ tests, impl.transduce xs = spec.transduce xs) → impl.Conforms spec

universe u

/-- **Set-suite completeness is independent of state representation.** Quantifying over all
bounded implementations with state carrier in any fixed universe gives exactly the same
criterion as quantifying over finite ordinal carriers. The bound counts all states, even
unreachable ones. There is no restriction on the number of words in the suite.

Source: Kocsis and Rot, [Definition 2.2, p. 4](https://arxiv.org/pdf/2411.13412v2#page=4),
for completeness relative to a fault domain. Transport between state representations is
proved here for the full-output semantics of [§5.1, p. 13](https://arxiv.org/pdf/2411.13412v2#page=13). -/
theorem setComplete_iff_any_carrier (spec : MealyMachine S I O) (m : ℕ) (tests : Set (List I)) :
    spec.SetComplete m tests ↔ ∀ {Q : Type u} (impl : MealyMachine Q I O), impl.InFaultDomain m →
      (∀ xs ∈ tests, impl.transduce xs = spec.transduce xs) → impl.Conforms spec := by
  constructor
  · intro h Q impl hd pass
    have pos := Nat.card_pos_iff.mpr ⟨⟨impl.start⟩, hd.1⟩
    let e := Nat.equivFinOfCardPos (Nat.ne_of_gt pos)
    have conf := h _ hd.2 (reindex impl e)
      (fun w hw => (transduce_reindex impl e w).trans (pass w hw))
    exact fun w => (transduce_reindex impl e w).symm.trans (conf w)
  · intro h n hn impl pass
    let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    have hd : (reindex impl e).InFaultDomain m :=
      ⟨inferInstance, by simpa only [Nat.card_congr e.symm, Nat.card_fin] using hn⟩
    have conf := h (reindex impl e) hd (fun w hw => (transduce_reindex impl e w).trans (pass w hw))
    exact fun w => (transduce_reindex impl e w).symm.trans (conf w)

private abbrev Table (I O : Type*) (m : ℕ) :=
  Σ n : Fin (m + 1), Fin n.val × (Fin n.val → I → Fin n.val × O)

private def tableMachine {m : ℕ} (b : Table I O m) : MealyMachine (Fin b.1.val) I O :=
  ⟨b.2.2, b.2.1⟩

/-- **A finite subset preserves every bounded implementation’s test verdict.** For finite
input and output alphabets and a state bound $m$, every set of test words has a finite
subset accepted by exactly the same implementations with at most $m$ states. For alphabet
sizes $i,o$, at most $\sum_{n=0}^m n (no)^{ni}$ words suffice: the bound counts labeled
transition tables with a start state, not just inequivalent behaviors. No completeness of
the original set or bound on test length is assumed.

Source: Kocsis and Rot, [Definition 2.2, p. 4](https://arxiv.org/pdf/2411.13412v2#page=4),
for the bounded fault domain, and [§5.1, p. 13](https://arxiv.org/pdf/2411.13412v2#page=13),
for full-output Mealy semantics. Preservation for an arbitrary starting suite and the table
count are derived here. -/
theorem exists_finite_verdict_kernel [Finite I] [Finite O] (spec : MealyMachine S I O)
    (m : ℕ) (tests : Set (List I)) :
    ∃ F : Finset (List I), ↑F ⊆ tests ∧
      F.card ≤ ∑ n : Fin (m + 1), n.val * (n.val * Nat.card O) ^ (n.val * Nat.card I) ∧
      ∀ {Q : Type u} (impl : MealyMachine Q I O), impl.InFaultDomain m →
        (impl.PassesSuite spec F ↔ ∀ w ∈ tests, impl.transduce w = spec.transduce w) := by
  classical
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite O
  let B := Table I O m
  let bad : Finset B := Finset.univ.filter fun b =>
    ∃ w ∈ tests, (tableMachine b).transduce w ≠ spec.transduce w
  have fails (b : {b // b ∈ bad}) :
      ∃ w ∈ tests, (tableMachine b.val).transduce w ≠ spec.transduce w :=
    (Finset.mem_filter.mp b.property).2
  let witness (b : {b // b ∈ bad}) := (fails b).choose
  let F := bad.attach.image witness
  have sub : ↑F ⊆ tests := by
    rintro w hw; obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hw; exact (fails b).choose_spec.1
  refine ⟨F, sub, ?_, ?_⟩
  · calc F.card ≤ bad.attach.card := Finset.card_image_le
         _ = bad.card := Finset.card_attach
         _ ≤ Fintype.card B := Finset.card_le_univ _
         _ = _ := by simp [B, Table, Fintype.card_sigma, Nat.card_eq_fintype_card, ← pow_mul,
           Nat.mul_comm]
  · intro Q impl hd
    refine ⟨?_, fun pass w hw => pass w (sub hw)⟩
    intro pass w hw
    by_contra ne
    have pos := Nat.card_pos_iff.mpr ⟨⟨impl.start⟩, hd.1⟩
    let e := Nat.equivFinOfCardPos (Nat.ne_of_gt pos)
    let A := reindex impl e
    let b : B := ⟨⟨Nat.card Q, Nat.lt_succ_of_le hd.2⟩, A.start, A.step⟩
    have out (w) : (tableMachine b).transduce w = impl.transduce w := transduce_reindex impl e w
    have mem : b ∈ bad := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, w, hw, fun eq => ne ((out w).symm.trans eq)⟩
    let t : {b // b ∈ bad} := ⟨b, mem⟩
    have tested : witness t ∈ F := Finset.mem_image.mpr ⟨t, Finset.mem_attach _ _, rfl⟩
    exact (fails t).choose_spec.2 ((out _).trans (pass _ tested))

/-- **A complete suite contains a finite complete subsuite.** With finite alphabets a set
of Mealy tests is complete at bound $m$ if and only if it contains a finite suite that is
$m$-complete in the finite-suite sense. In particular no computability or prefix-closure
condition on the initial set of words is needed.

Sources: Peleska, [§1, p. 1](https://www.informatik.uni-bremen.de/agbs/projects/cpotsm/cpotsm.pdf#page=1),
for bounded-state complete testing; Kocsis and Rot,
[§5.1, p. 13](https://arxiv.org/pdf/2411.13412v2#page=13), for full output words. The
subsuite equivalence is derived here; it is not the W-method construction. -/
theorem setComplete_iff_exists_finset [Finite I] [Finite O] (spec : MealyMachine S I O)
    (m : ℕ) (tests : Set (List I)) :
    spec.SetComplete m tests ↔ ∃ F : Finset (List I), ↑F ⊆ tests ∧ spec.MComplete m F := by
  constructor
  · intro h
    obtain ⟨F, sub, _, verdict⟩ := exists_finite_verdict_kernel.{0} spec m tests
    refine ⟨F, sub, fun n hn impl pass => h n hn impl ((verdict impl ?_).mp pass)⟩
    exact ⟨inferInstance, by simpa only [Nat.card_fin] using hn⟩
  · rintro ⟨F, sub, complete⟩ n hn impl pass
    exact complete n hn impl (fun w hw => pass w (sub hw))

/-- **State conformance and bounded fault domains.** A deterministic, completely specified
Mealy machine over finite input and output alphabets produces one output letter per input
letter. The existing `Conforms` predicate compares output words from the respective initial
states on every input word. For `m ≥ 1`, the existing `InFaultDomain` predicate counts all
implementation states and requires their state space to be finite with cardinality at most `m`.
The requested completeness predicate accepts arbitrary sets of input words: a suite is
`m`-complete exactly when every implementation in the fault domain that agrees with the
specification on all tested words conforms to it. No finiteness restriction is placed on the
suite. Determinism and complete specification are encoded by the total `MealyMachine.step`.

Sources: J. Peleska, *Complete property-oriented testing with symbolic methods*, project report,
University of Bremen, §1, p. 1; T. S. Chow, "Testing software design modeled by finite-state
machines", IEEE Transactions on Software Engineering SE-4(3):178–187, 1978. -/
@[no_expose]
noncomputable def stateConformance {State In Out : Type*} [Finite State] [Finite In] [Finite Out]
    (M : MealyMachine State In Out) :
    { complete : ℕ → Set (List In) → Prop //
      (∀ xs : List In, (M.runOut M.start xs).length = xs.length) ∧
      (∀ {State' : Type u} (impl : MealyMachine State' In Out),
        impl.Conforms M ↔ ∀ xs : List In, impl.runOut impl.start xs = M.runOut M.start xs) ∧
      (∀ m : ℕ, 1 ≤ m → ∀ {State' : Type u} (impl : MealyMachine State' In Out),
        impl.InFaultDomain m ↔ Finite State' ∧ Nat.card State' ≤ m) ∧
      (∀ m : ℕ, 1 ≤ m → ∀ tests : Set (List In),
        complete m tests ↔ ∀ {State' : Type u} (impl : MealyMachine State' In Out),
          impl.InFaultDomain m →
          (∀ xs ∈ tests, impl.runOut impl.start xs = M.runOut M.start xs) → impl.Conforms M) } := by
  -- Present the specification on its canonical finite carrier; certify a finite subsuite
  -- there, while accepting an arbitrary set of words as input.
  have pos : 0 < Nat.card State := Nat.card_pos_iff.mpr ⟨⟨M.start⟩, inferInstance⟩
  let e := Nat.equivFinOfCardPos pos.ne'
  let A := reindex M e
  have out (w) : A.transduce w = M.transduce w := transduce_reindex M e w
  have cert (m) (F) : A.MComplete m F ↔ M.MComplete m F := by
    constructor
    · intro h n hn impl pass w
      exact (h n hn impl (fun x hx => (pass x hx).trans (out x).symm) w).trans (out w)
    · intro h n hn impl pass w
      exact (h n hn impl (fun x hx => (pass x hx).trans (out x)) w).trans (out w).symm
  refine ⟨fun m tests => ∃ F : Finset (List In), ↑F ⊆ tests ∧ A.MComplete m F,
    M.length_runOut M.start, fun {_} _ => Iff.rfl, fun _ _ {_} _ => Iff.rfl, ?_⟩
  intro m _ tests
  exact (exists_congr fun F => and_congr_right fun _ => cert m F).trans
    ((M.setComplete_iff_exists_finset m tests).symm.trans (M.setComplete_iff_any_carrier m tests))

-- Every test of length at most k sees only false, but the next transition emits true.
private def lateFault (k : ℕ) : MealyMachine (Fin (k + 1)) Unit Bool where
  start := ⟨k, Nat.lt_succ_self _⟩
  step q _ := (⟨q.val - 1, (Nat.sub_le _ _).trans_lt q.isLt⟩, decide (q.val = 0))

private theorem before_fault (k : ℕ) (xs : List Unit) (q : Fin (k + 1)) (h : xs.length ≤ q.val) :
    (lateFault k).runOut q xs = List.replicate xs.length false := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih =>
    have pos : q.val ≠ 0 := by simp only [List.length_cons] at h; omega
    rw [runOut_cons, List.length_cons, List.replicate_succ]
    simp only [lateFault, pos, decide_false]; congr 1; apply ih
    change xs.length ≤ q.val - 1; simp only [List.length_cons] at h; omega

private theorem at_fault (k : ℕ) (q : Fin (k + 1)) :
    (lateFault k).runOut q (List.replicate (q.val + 1) ()) =
      List.replicate q.val false ++ [true] := by
  generalize hn : q.val = n
  induction n generalizing q with
  | zero =>
    have eq : q = 0 := Fin.ext (by simpa only [Fin.val_zero] using hn)
    subst q; rfl
  | succ n ih =>
    rw [List.replicate_succ (a := ()) (n := n + 1), runOut_cons,
      List.replicate_succ (a := false) (n := n), List.cons_append]
    have hnext : ((lateFault k).step q ()).1.val = n := by change q.val - 1 = n; omega
    have hout : ((lateFault k).step q ()).2 = false := by
      change decide (q.val = 0) = false; simp [hn]
    rw [hout, ih _ hnext]

/-- **No finite set of tests covers arbitrarily many implementation states.** Consider a
unary-input specification that always outputs false. Every finite suite misses some finite
implementation: for a suite of maximum word length $k$ (zero for an empty suite), a machine
with $k+1$ states passes every test but fails on the word of length $k+1$.

Source: Peleska, [§1, p. 1](https://www.informatik.uni-bremen.de/agbs/projects/cpotsm/cpotsm.pdf#page=1),
for the role of a state bound in complete FSM testing. The specific delayed-output witness
and its state count are derived here. -/
theorem exists_late_fault (spec : MealyMachine S Unit Bool)
    (hs : ∀ w, spec.transduce w = List.replicate w.length false) (F : Finset (List Unit)) :
    let k := F.sup List.length
    ∃ impl : MealyMachine (Fin (k + 1)) Unit Bool, impl.PassesSuite spec F ∧
      impl.transduce (List.replicate (k + 1) ()) ≠ spec.transduce (List.replicate (k + 1) ()) := by
  intro k
  refine ⟨lateFault k, ?_, ?_⟩
  · intro w hw; rw [hs]; exact before_fault k w _ (Finset.le_sup (f := List.length) hw)
  · rw [hs, List.length_replicate]; change (lateFault k).runOut (lateFault k).start _ ≠ _
    have recorded : (lateFault k).runOut (lateFault k).start (List.replicate (k + 1) ()) =
        List.replicate k false ++ [true] := at_fault k _
    rw [recorded]
    intro eq
    have ht : true ∈ List.replicate (k + 1) false := eq ▸ List.mem_append_right _ (by simp)
    simp at ht

end Cslib.Automata.MealyMachine
