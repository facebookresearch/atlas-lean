/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.NFA
public import Mathlib.Data.Fintype.Powerset

/-! # Tests on the whole set of reachable NFA states -/

public section

namespace NFA

variable {α σ : Type*}

/-- **A test of the full reachable set is regular.** If a finite-state nondeterministic automaton
has reachable state set $R(w)$ after the word $w$, then $\{w:R(w)\in\mathcal F\}$ is regular
for any fixed family $\mathcal F$ of state sets. The initial set may be empty or have several
members, and the alphabet may be infinite.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 4, Exercise 2(a–c), pp. 15–16,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for regularity for three tests on final states, with a single initial state.
The arbitrary family of reachable-set tests and the unrestricted initial set and alphabet are
treated here. -/
theorem isRegular_reachableSet_test (M : NFA α σ) [Finite σ] (F : Set (Set σ)) :
    Language.IsRegular {w : List α | M.eval w ∈ F} := by
  classical
  exact Language.isRegular_iff.mpr
    ⟨Set σ, Fintype.ofFinite _, { M.toDFA with accept := F }, rfl⟩

/-- **All, only, or exactly the final states.** In an NFA with finitely many states, let $R(w)$
be the states reachable on $w$ and $A$ its final states. Each of $A\subseteq R(w)$,
$R(w)\subseteq A$, and $R(w)=A$ specifies a regular language. None of the tests requires
that an accepting run exist.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 4, Exercise 2(a–c), pp. 15–16,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for regularity under containment in either direction and equality with the
accepting set. The proof here allows any initial set and an arbitrary alphabet. -/
theorem isRegular_all_only_exact_final_states (M : NFA α σ) [Finite σ] :
    Language.IsRegular {w : List α | M.accept ⊆ M.eval w} ∧
    Language.IsRegular {w : List α | M.eval w ⊆ M.accept} ∧
    Language.IsRegular {w : List α | M.eval w = M.accept} :=
  ⟨M.isRegular_reachableSet_test {S | M.accept ⊆ S},
    M.isRegular_reachableSet_test {S | S ⊆ M.accept},
    M.isRegular_reachableSet_test {S | S = M.accept}⟩

private def unseenMachine (α : Type*) : NFA α α where
  start := Set.univ
  accept := ∅
  step q a := {r | r = q ∧ q ≠ a}

private theorem unseen_eval (w : List α) (q : α) : q ∈ (unseenMachine α).eval w ↔ q ∉ w := by
  induction w using List.reverseRecOn with
  | nil => simp [unseenMachine]
  | append_singleton w a ih =>
    rw [eval_append_singleton, mem_stepSet]
    change (∃ t ∈ (unseenMachine α).eval w, q = t ∧ t ≠ a) ↔ _
    simp [List.mem_append, ih]

private theorem unseen_empty (w : List α) :
    (unseenMachine α).eval w = ∅ ↔ ∀ a, a ∈ w := by
  classical
  rw [Set.eq_empty_iff_forall_notMem]
  simp [unseen_eval]

private theorem powerset_lower_bound [Fintype α] {τ : Type*} [Fintype τ] (D : DFA α τ)
    (h : ∀ w, w ∈ D.accepts ↔ ∀ a, a ∈ w) : 2 ^ Fintype.card α ≤ Fintype.card τ := by
  classical
  let q (S : Finset α) := D.eval S.toList
  have sub (S T : Finset α) (he : q S = q T) : S ⊆ T := by
    let u := (Finset.univ \ S).toList
    have hs : S.toList ++ u ∈ D.accepts := (h _).mpr fun a => by
      by_cases ha : a ∈ S <;> simp [u, ha]
    have ht : T.toList ++ u ∈ D.accepts := by
      rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append] at hs ⊢
      exact (congrArg (fun z => D.evalFrom z u ∈ D.accept) he).mp hs
    intro a ha
    simpa [u, ha] using (h _).mp ht a
  have inj : Function.Injective q := fun S T he =>
    Finset.Subset.antisymm (sub S T he) (sub T S he.symm)
  simpa only [Fintype.card_finset] using Fintype.card_le_of_injective q inj

/-- **The powerset state bound is sharp for the exact-set test.** For every $n$, there is an NFA
with $n$ states over an $n$-letter alphabet, allowing a set of initial states, such that every
DFA deciding whether its full reachable set equals its final set needs at least $2^n$ states.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 4, Exercise 2(c), p. 16,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks only for regularity of equality with the final-state set. The $2^n$ lower bound
on $n$ states with multiple initial states is proved here. -/
theorem exists_exact_final_states_lower_bound (n : ℕ) :
    ∃ M : NFA (Fin n) (Fin n), ∀ {τ : Type} [Fintype τ] (D : DFA (Fin n) τ),
      (∀ w, w ∈ D.accepts ↔ M.eval w = M.accept) → 2 ^ n ≤ Fintype.card τ := by
  refine ⟨unseenMachine (Fin n), ?_⟩
  intro τ _ D h
  simpa using powerset_lower_bound D (fun w => (h w).trans (unseen_empty w))

end NFA
