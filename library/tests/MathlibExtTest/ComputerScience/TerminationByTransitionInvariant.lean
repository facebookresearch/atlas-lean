/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ComputerScience.TerminationByTransitionInvariant

/-!
# Tests for termination by disjunctively well-founded transition invariants

These examples apply
`TransitionInvariant.not_exists_infinite_path_iff_exists_transitionInvariant` in both directions:

- counting down on the naturals terminates from every state, certified by the single invariant
  "the state decreases";
- counting up from `0` has an infinite path, so no finite union of well-founded relations is a
  transition invariant;
- on pairs of naturals, steps that decrease one coordinate and keep the other terminate,
  certified by two relations, one for each coordinate;
- conversely, counting down terminates, so it has a disjunctively well-founded transition
  invariant.
-/

namespace MathlibExtTest.ComputerScience.TerminationByTransitionInvariant

open Relation MathlibExt.ComputerScience.TransitionInvariant

-- One or more steps of counting down decrease the state.
private theorem lt_of_transGen_countDown {x y : ℕ} (h : TransGen (fun x y : ℕ => y + 1 = x) x y) :
    y < x := by
  induction h with
  | @single c h =>
    have h' : c + 1 = x := h
    omega
  | @tail b c _ h ih =>
    have h' : c + 1 = b := h
    omega

example : ¬ ∃ s : ℕ → ℕ,
    (∃ a ∈ (Set.univ : Set ℕ), ReflTransGen (fun x y : ℕ => y + 1 = x) a (s 0)) ∧
      ∀ n, s (n + 1) + 1 = s n :=
  (not_exists_infinite_path_iff_exists_transitionInvariant (fun x y : ℕ => y + 1 = x)
    Set.univ).mpr ⟨1, fun _ x y => y < x, fun _ => Nat.lt_wfRel.wf,
      fun _ _ _ _ hxy => ⟨0, lt_of_transGen_countDown hxy⟩⟩

example : ¬ ∃ (k : ℕ) (T : Fin k → ℕ → ℕ → Prop), (∀ l, WellFounded (Function.swap (T l))) ∧
    ∀ x y, (∃ a ∈ ({0} : Set ℕ), ReflTransGen (fun x y : ℕ => y = x + 1) a x) →
      (∃ a ∈ ({0} : Set ℕ), ReflTransGen (fun x y : ℕ => y = x + 1) a y) →
        TransGen (fun x y : ℕ => y = x + 1) x y → ∃ l, T l x y := fun h =>
  (not_exists_infinite_path_iff_exists_transitionInvariant (fun x y : ℕ => y = x + 1) {0}).mpr h
    ⟨id, ⟨0, rfl, ReflTransGen.refl⟩, fun _ => rfl⟩

-- One coordinate decreases and the other is kept.
private def step (p q : ℕ × ℕ) : Prop :=
  (q.1 < p.1 ∧ q.2 = p.2) ∨ (q.1 = p.1 ∧ q.2 < p.2)

-- The coordinate that the `l`-th relation of the invariant compares.
private def coord (l : Fin 2) (p : ℕ × ℕ) : ℕ :=
  if l = 0 then p.1 else p.2

private theorem le_and_lt_of_transGen {p q : ℕ × ℕ} (h : TransGen step p q) :
    (q.1 ≤ p.1 ∧ q.2 ≤ p.2) ∧ (q.1 < p.1 ∨ q.2 < p.2) := by
  induction h with
  | single h => rcases h with h | h <;> omega
  | tail _ h ih => rcases h with h | h <;> omega

example : ¬ ∃ s : ℕ → ℕ × ℕ, (∃ a ∈ (Set.univ : Set (ℕ × ℕ)), ReflTransGen step a (s 0)) ∧
    ∀ n, step (s n) (s (n + 1)) := by
  refine (not_exists_infinite_path_iff_exists_transitionInvariant step Set.univ).mpr
    ⟨2, fun l p q => coord l q < coord l p, fun l => InvImage.wf (coord l) Nat.lt_wfRel.wf,
      fun p q _ _ hpq => ?_⟩
  rcases (le_and_lt_of_transGen hpq).2 with h | h
  · exact ⟨0, by simpa [coord] using h⟩
  · exact ⟨1, by simpa [coord] using h⟩

-- Termination of counting down, shown directly, yields a transition invariant.
example : ∃ (k : ℕ) (T : Fin k → ℕ → ℕ → Prop), (∀ l, WellFounded (Function.swap (T l))) ∧
    ∀ x y, (∃ a ∈ (Set.univ : Set ℕ), ReflTransGen (fun x y : ℕ => y + 1 = x) a x) →
      (∃ a ∈ (Set.univ : Set ℕ), ReflTransGen (fun x y : ℕ => y + 1 = x) a y) →
        TransGen (fun x y : ℕ => y + 1 = x) x y → ∃ l, T l x y := by
  refine (not_exists_infinite_path_iff_exists_transitionInvariant (fun x y : ℕ => y + 1 = x)
    Set.univ).mp ?_
  rintro ⟨s, -, hs⟩
  have h (n : ℕ) : s n + n = s 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have h' : s (n + 1) + 1 = s n := hs n
      omega
  have := h (s 0 + 1)
  omega

end MathlibExtTest.ComputerScience.TerminationByTransitionInvariant
