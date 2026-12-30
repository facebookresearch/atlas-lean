/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.Tree.BottomUp

import Mathlib.Data.Set.Finite.Lattice

/-!
# Determinization and Boolean closure for bottom-up finite tree automata

The subset construction turns a bottom-up finite tree automaton with state type `Q` into a
deterministic one with state type `Set Q`: the only state it reaches at the root of a ground term
is the set of the states that the given automaton can reach there. Since the subset automaton has
exactly one run on every ground term, exchanging its final and non-final states recognizes the
complement. With the product construction this makes the recognizable sets of ground terms over a
finite ranked alphabet closed under complement, intersection and union.

## Main definitions

* `BottomUpTreeAutomaton.rootStates`: the states at the root of the runs on a ground term.
* `BottomUpTreeAutomaton.subsetAutomaton`: the subset automaton.
* `BottomUpTreeAutomaton.prodAutomaton`: the product automaton.

## Main results

* `BottomUpTreeAutomaton.isRecognizable_singleton`: one-element sets are recognizable.
* `BottomUpTreeAutomaton.exists_deterministic_language_eq` and
  `BottomUpTreeAutomaton.IsRecognizable.exists_deterministic`: determinization.
* `BottomUpTreeAutomaton.IsRecognizable.compl`, `BottomUpTreeAutomaton.IsRecognizable.inter` and
  `BottomUpTreeAutomaton.IsRecognizable.union`: Boolean closure.

## References

* Hubert Comon, Max Dauchet, Rémi Gilleron, Florent Jacquemard, Denis Lugiez, Christof Löding,
  Sophie Tison and Marc Tommasi, *Tree Automata Techniques and Applications* (2008),
  Theorem 1.1.9 (determinization) and Theorem 1.3.1 (closure under union, complementation and
  intersection), <https://inria.hal.science/hal-03367725> (not read; unverified).
-/

@[expose] public section

namespace Cslib.Automata

open FirstOrder
open Unification.FirstOrderTerms (Symbol)

namespace BottomUpTreeAutomaton

variable {L : Language} {Q Q' : Type*} [Finite (Symbol L)] [Finite Q] [Finite Q']

/-- **States at the root of a ground term.** For a bottom-up finite tree automaton and a ground
term, the set of the states that label the root in some run of the automaton on the term. The run
need not be successful, and the set is empty when the term has no run. -/
def rootStates (A : BottomUpTreeAutomaton L Q) (t : L.Term Empty) : Set Q :=
  {q | ∃ r, A.IsRun t r ∧ r .root = q}

/-- **Root states of an application.** A state `q` is a root state of the ground term
`f(t₁, …, tₙ)` exactly when some transition on `f` leads to `q` from a tuple of child states whose
`i`-th entry is a root state of `tᵢ` for every `i`. For a nullary symbol only the transition is
needed. This is `exists_run_func_iff` in terms of root states. -/
theorem mem_rootStates_func (A : BottomUpTreeAutomaton L Q) {n : ℕ} (f : L.Functions n)
    (ts : Fin n → L.Term Empty) (q : Q) :
    q ∈ A.rootStates (.func f ts) ↔
      ∃ qs : Fin n → Q, A.step f qs q ∧ ∀ i, qs i ∈ A.rootStates (ts i) :=
  A.exists_run_func_iff f ts q

/-- **Acceptance through root states.** A ground term is in the language of a bottom-up finite
tree automaton exactly when one of its root states is final. This is `mem_language_iff` in terms of
root states. -/
theorem mem_language_iff_exists_mem_rootStates (A : BottomUpTreeAutomaton L Q)
    (t : L.Term Empty) : t ∈ A.language ↔ ∃ q ∈ A.final, q ∈ A.rootStates t :=
  A.mem_language_iff t

/-- **Recognition with states in any universe.** The language of a bottom-up automaton whose state
type is finite is recognizable, whatever the universe of the state type: the states can be
renamed `0, …, k - 1`. -/
theorem isRecognizable_language_of_finite (A : BottomUpTreeAutomaton L Q) :
    IsRecognizable A.language := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  let B : BottomUpTreeAutomaton L (Fin k) :=
    { final := {i | e.symm i ∈ A.final}
      step := fun f qs q ↦ A.step f (e.symm ∘ qs) (e.symm q) }
  have hroot : ∀ (t : L.Term Empty) (i : Fin k),
      i ∈ B.rootStates t ↔ e.symm i ∈ A.rootStates t := by
    intro t
    induction t with
    | var x => exact x.elim
    | func f ts ih =>
      intro i
      rw [mem_rootStates_func, mem_rootStates_func]
      constructor
      · rintro ⟨qs, hs, hc⟩
        exact ⟨e.symm ∘ qs, hs, fun j ↦ (ih j _).mp (hc j)⟩
      · rintro ⟨qs, hs, hc⟩
        refine ⟨e ∘ qs, ?_, fun j ↦ (ih j _).mpr (by simpa using hc j)⟩
        change A.step f (e.symm ∘ e ∘ qs) (e.symm i)
        simpa [← Function.comp_assoc] using hs
  refine ⟨Fin k, inferInstance, B, ?_⟩
  ext t
  rw [mem_language_iff_exists_mem_rootStates, mem_language_iff_exists_mem_rootStates]
  constructor
  · rintro ⟨i, hf, hi⟩
    exact ⟨e.symm i, hf, (hroot t i).mp hi⟩
  · rintro ⟨q, hf, hq⟩
    exact ⟨e q, by simpa [B] using hf, (hroot t _).mpr (by simpa using hq)⟩

/-- **One-element tree languages are recognizable.** Over a finite ranked alphabet, for every
ground term `t` the set `{t}` is recognizable. The proof uses an automaton whose states are finitely
many ground terms that include `t` and the children of each of them. -/
theorem isRecognizable_singleton (t : L.Term Empty) : IsRecognizable {t} := by
  have hsub : ∀ t : L.Term Empty, ∃ s : Set (L.Term Empty), s.Finite ∧ t ∈ s ∧
      ∀ {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term Empty),
        .func f ts ∈ s → ∀ i, ts i ∈ s := by
    intro t
    induction t with
    | var x => exact x.elim
    | func f ts ih =>
      choose s hfin hmem hclosed using ih
      refine ⟨insert (.func f ts) (⋃ i, s i), (Set.finite_iUnion hfin).insert _,
        Set.mem_insert _ _, ?_⟩
      intro m g us hg i
      rcases hg with hg | hg
      · cases hg
        exact Or.inr (Set.mem_iUnion.mpr ⟨i, hmem i⟩)
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hg
        exact Or.inr (Set.mem_iUnion.mpr ⟨j, hclosed j g us hj i⟩)
  obtain ⟨s, hfin, ht, hclosed⟩ := hsub t
  have : Finite s := hfin
  let A : BottomUpTreeAutomaton L s :=
    { final := {q | q.1 = t}
      step := fun f qs q ↦ q.1 = .func f fun i ↦ (qs i).1 }
  have hroot : ∀ (u : L.Term Empty) (q : s), q ∈ A.rootStates u ↔ q.1 = u := by
    intro u
    induction u with
    | var x => exact x.elim
    | func f ts ih =>
      intro q
      rw [mem_rootStates_func]
      constructor
      · rintro ⟨qs, hq, hc⟩
        exact Eq.trans hq (congrArg (Language.Term.func f) (funext fun i ↦ (ih i _).mp (hc i)))
      · intro hq
        exact ⟨fun i ↦ ⟨ts i, hclosed f ts (hq ▸ q.2) i⟩, hq, fun i ↦ (ih i _).mpr rfl⟩
  have hA : A.language = {t} := by
    ext u
    rw [mem_language_iff_exists_mem_rootStates, Set.mem_singleton_iff]
    constructor
    · rintro ⟨q, hq, hu⟩
      exact ((hroot u q).mp hu).symm.trans hq
    · rintro rfl
      exact ⟨⟨u, ht⟩, rfl, (hroot u _).mpr rfl⟩
  exact hA ▸ A.isRecognizable_language_of_finite

/-! ## Determinization -/

/-- **Subset automaton.** For a bottom-up finite tree automaton with state type `Q`, the automaton
whose states are the sets of states of the given one. On a symbol `f` and a tuple of sets
`S₁, …, Sₙ` its only transition leads to the set of all `q` for which the given automaton has a
transition on `f` to `q` from some `q₁ ∈ S₁, …, qₙ ∈ Sₙ`. A set is final when it contains a final
state of the given automaton. -/
def subsetAutomaton (A : BottomUpTreeAutomaton L Q) : BottomUpTreeAutomaton L (Set Q) where
  final := {S | (S ∩ A.final).Nonempty}
  step f Ss S := S = {q | ∃ qs, (∀ i, qs i ∈ Ss i) ∧ A.step f qs q}

/-- **The subset automaton is deterministic.** For every bottom-up finite tree automaton, its
subset automaton allows at most one parent state for each symbol and tuple of child states. -/
theorem deterministic_subsetAutomaton (A : BottomUpTreeAutomaton L Q) :
    A.subsetAutomaton.Deterministic :=
  fun _ _ _ _ _ h h' ↦ h.trans h'.symm

/-- **Root states of the subset automaton.** On every ground term the subset automaton of a
bottom-up finite tree automaton `A` has exactly one root state, the set of the root states of `A`
on that term. -/
theorem rootStates_subsetAutomaton (A : BottomUpTreeAutomaton L Q) (t : L.Term Empty) :
    A.subsetAutomaton.rootStates t = {A.rootStates t} := by
  induction t with
  | var x => exact x.elim
  | func f ts ih =>
    ext S
    rw [mem_rootStates_func, Set.mem_singleton_iff]
    have hset : {q | ∃ qs : Fin _ → Q, (∀ i, qs i ∈ A.rootStates (ts i)) ∧ A.step f qs q} =
        A.rootStates (.func f ts) := by
      ext q
      rw [mem_rootStates_func]
      exact exists_congr fun qs ↦ and_comm
    constructor
    · rintro ⟨Ss, hS, hc⟩
      obtain rfl : Ss = fun i ↦ A.rootStates (ts i) := funext fun i ↦ by simpa [ih i] using hc i
      exact hS.trans hset
    · rintro rfl
      exact ⟨fun i ↦ A.rootStates (ts i), hset.symm, fun i ↦ by simp [ih i]⟩

/-- **The subset automaton is equivalent to the given one.** A bottom-up finite tree automaton and
its subset automaton have the same language. -/
theorem language_subsetAutomaton (A : BottomUpTreeAutomaton L Q) :
    A.subsetAutomaton.language = A.language := by
  ext t
  rw [mem_language_iff_exists_mem_rootStates, mem_language_iff_exists_mem_rootStates,
    rootStates_subsetAutomaton]
  constructor
  · rintro ⟨S, ⟨q, hq, hf⟩, rfl⟩
    exact ⟨q, hf, hq⟩
  · rintro ⟨q, hf, hq⟩
    exact ⟨A.rootStates t, ⟨q, hq, hf⟩, rfl⟩

/-- **Determinization of bottom-up finite tree automata.** For every bottom-up finite tree
automaton over a finite ranked alphabet, with state type `Q`, there is a deterministic one with
the same language whose states are sets of elements of `Q`.

Source: H. Comon, M. Dauchet, R. Gilleron, F. Jacquemard, D. Lugiez, C. Löding, S. Tison and
M. Tommasi, *Tree Automata Techniques and Applications* (2008), Theorem 1.1.9,
<https://inria.hal.science/hal-03367725> (not read; unverified). -/
theorem exists_deterministic_language_eq (A : BottomUpTreeAutomaton L Q) :
    ∃ D : BottomUpTreeAutomaton L (Set Q), D.Deterministic ∧ D.language = A.language :=
  ⟨A.subsetAutomaton, A.deterministic_subsetAutomaton, A.language_subsetAutomaton⟩

/-- **Recognizable tree languages have deterministic automata.** Every recognizable set of ground
terms over a finite ranked alphabet is the language of a deterministic bottom-up finite tree
automaton, whose states can be taken to be the sets of states of a bottom-up finite tree automaton
that recognizes the set.

Source: H. Comon, M. Dauchet, R. Gilleron, F. Jacquemard, D. Lugiez, C. Löding, S. Tison and
M. Tommasi, *Tree Automata Techniques and Applications* (2008), Theorem 1.1.9,
<https://inria.hal.science/hal-03367725> (not read; unverified). -/
theorem IsRecognizable.exists_deterministic {K : Set (L.Term Empty)} (hK : IsRecognizable K) :
    ∃ (S : Type) (_ : Finite S) (A : BottomUpTreeAutomaton L S)
      (D : BottomUpTreeAutomaton L (Set S)),
      A.language = K ∧ D.Deterministic ∧ D.language = K := by
  obtain ⟨S, hS, A, rfl⟩ := hK
  obtain ⟨D, hD, hDA⟩ := A.exists_deterministic_language_eq
  exact ⟨S, hS, A, D, rfl, hD, hDA⟩

/-! ## Boolean closure -/

/-- **Complements of recognizable tree languages.** Over a finite ranked alphabet, the set of the
ground terms outside a recognizable set of ground terms is recognizable.

Source: H. Comon, M. Dauchet, R. Gilleron, F. Jacquemard, D. Lugiez, C. Löding, S. Tison and
M. Tommasi, *Tree Automata Techniques and Applications* (2008), Theorem 1.3.1,
<https://inria.hal.science/hal-03367725> (not read; unverified). -/
theorem IsRecognizable.compl {K : Set (L.Term Empty)} (hK : IsRecognizable K) :
    IsRecognizable Kᶜ := by
  obtain ⟨S, hS, A, rfl⟩ := hK
  let B : BottomUpTreeAutomaton L (Set S) :=
    { A.subsetAutomaton with final := A.subsetAutomaton.finalᶜ }
  have hroot : ∀ t, B.rootStates t = {A.rootStates t} := by
    intro t
    rw [← A.rootStates_subsetAutomaton t]
    induction t with
    | var x => exact x.elim
    | func f ts ih =>
      ext q
      rw [mem_rootStates_func, mem_rootStates_func]
      simp only [ih]
      rfl
  have hB : B.language = A.languageᶜ := by
    ext t
    rw [Set.mem_compl_iff, ← A.language_subsetAutomaton, mem_language_iff_exists_mem_rootStates,
      mem_language_iff_exists_mem_rootStates, hroot, rootStates_subsetAutomaton]
    simp [B]
  exact hB ▸ B.isRecognizable_language_of_finite

/-- **Product automaton.** For two bottom-up finite tree automata over the same finite ranked
alphabet, the automaton whose states are the pairs of a state of the first and a state of the
second. A transition leads to a pair from a tuple of pairs when the first automaton allows the
transition between the first components and the second automaton allows it between the second
components. A pair is final when both components are. -/
def prodAutomaton (A : BottomUpTreeAutomaton L Q) (B : BottomUpTreeAutomaton L Q') :
    BottomUpTreeAutomaton L (Q × Q') where
  final := A.final ×ˢ B.final
  step f qs q := A.step f (fun i ↦ (qs i).1) q.1 ∧ B.step f (fun i ↦ (qs i).2) q.2

/-- **Root states of the product automaton.** On every ground term, the root states of the product
of two bottom-up finite tree automata over the same finite ranked alphabet are the pairs of a root
state of the first and a root state of the second. -/
theorem rootStates_prodAutomaton (A : BottomUpTreeAutomaton L Q)
    (B : BottomUpTreeAutomaton L Q') (t : L.Term Empty) :
    (A.prodAutomaton B).rootStates t = A.rootStates t ×ˢ B.rootStates t := by
  induction t with
  | var x => exact x.elim
  | func f ts ih =>
    ext ⟨q, q'⟩
    rw [Set.mem_prod, mem_rootStates_func, mem_rootStates_func, mem_rootStates_func]
    simp only [ih, Set.mem_prod]
    constructor
    · rintro ⟨qs, ⟨h, h'⟩, hc⟩
      exact ⟨⟨_, h, fun i ↦ (hc i).1⟩, ⟨_, h', fun i ↦ (hc i).2⟩⟩
    · rintro ⟨⟨qs, h, hc⟩, ⟨qs', h', hc'⟩⟩
      exact ⟨fun i ↦ (qs i, qs' i), ⟨h, h'⟩, fun i ↦ ⟨hc i, hc' i⟩⟩

/-- **Language of the product automaton.** The product of two bottom-up finite tree automata over
the same finite ranked alphabet accepts the ground terms that both accept. -/
theorem language_prodAutomaton (A : BottomUpTreeAutomaton L Q)
    (B : BottomUpTreeAutomaton L Q') :
    (A.prodAutomaton B).language = A.language ∩ B.language := by
  ext t
  rw [Set.mem_inter_iff, mem_language_iff_exists_mem_rootStates,
    mem_language_iff_exists_mem_rootStates, mem_language_iff_exists_mem_rootStates,
    rootStates_prodAutomaton]
  constructor
  · rintro ⟨q, hf, hq⟩
    exact ⟨⟨q.1, hf.1, hq.1⟩, ⟨q.2, hf.2, hq.2⟩⟩
  · rintro ⟨⟨q, hf, hq⟩, ⟨q', hf', hq'⟩⟩
    exact ⟨(q, q'), ⟨hf, hf'⟩, ⟨hq, hq'⟩⟩

/-- **Intersections of recognizable tree languages.** Over a finite ranked alphabet, the
intersection of two recognizable sets of ground terms is recognizable.

Source: H. Comon, M. Dauchet, R. Gilleron, F. Jacquemard, D. Lugiez, C. Löding, S. Tison and
M. Tommasi, *Tree Automata Techniques and Applications* (2008), Theorem 1.3.1,
<https://inria.hal.science/hal-03367725> (not read; unverified). -/
theorem IsRecognizable.inter {K M : Set (L.Term Empty)} (hK : IsRecognizable K)
    (hM : IsRecognizable M) : IsRecognizable (K ∩ M) := by
  obtain ⟨S, hS, A, rfl⟩ := hK
  obtain ⟨S', hS', B, rfl⟩ := hM
  exact A.language_prodAutomaton B ▸ (A.prodAutomaton B).isRecognizable_language_of_finite

/-- **Unions of recognizable tree languages.** Over a finite ranked alphabet, the union of two
recognizable sets of ground terms is recognizable.

Source: H. Comon, M. Dauchet, R. Gilleron, F. Jacquemard, D. Lugiez, C. Löding, S. Tison and
M. Tommasi, *Tree Automata Techniques and Applications* (2008), Theorem 1.3.1,
<https://inria.hal.science/hal-03367725> (not read; unverified). -/
theorem IsRecognizable.union {K M : Set (L.Term Empty)} (hK : IsRecognizable K)
    (hM : IsRecognizable M) : IsRecognizable (K ∪ M) := by
  have h := (hK.compl.inter hM.compl).compl
  rwa [← Set.compl_union, compl_compl] at h

end BottomUpTreeAutomaton

end Cslib.Automata
