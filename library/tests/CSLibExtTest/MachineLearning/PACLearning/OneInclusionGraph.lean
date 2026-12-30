/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.PACLearning.OneInclusionGraph

/-! Tests for seen points, ambiguous labels, and the outdegree error count. -/

namespace OneInclusion.Tests

private abbrev cube : Finset (Fin 2 → Bool) := Finset.univ
private def zeros : cube := ⟨fun _ => false, Finset.mem_univ _⟩
private def ones : cube := ⟨fun _ => true, Finset.mem_univ _⟩
private def bit (i : Fin 2) : cube := ⟨fun j => decide (j = i), Finset.mem_univ _⟩

-- Orient each edge of the square toward the endpoint where its changing bit is true.
private def up : Digraph cube where
  Adj f g := ∃ i, f.val i = false ∧ inDirection f.val g.val i

private theorem flip (i : Fin 2) : inDirection zeros.val (bit i).val i := by
  simp [inDirection, zeros, bit]

private theorem zeros_wrong (i : Fin 2) : hiddenLabel up zeros i = true := by
  classical
  have hit : ∃ g : cube, up.Adj zeros g ∧ inDirection zeros.val g.val i :=
    ⟨bit i, ⟨i, rfl, flip i⟩, flip i⟩
  rw [hiddenLabel, ite_eq_left hit]; rfl

-- In one ambiguous fiber, both possible completions predict the head label, not the tail's.
example (i : Fin 2) : hiddenLabel up zeros i = true ∧ hiddenLabel up (bit i) i = true := by
  classical
  refine ⟨zeros_wrong i, ?_⟩
  have no : ¬ ∃ g : cube, up.Adj (bit i) g ∧ inDirection (bit i).val g.val i := by
    rintro ⟨g, ⟨j, neg, hj⟩, hi⟩
    have ne : i ≠ j := fun e => by subst j; simp [bit] at neg
    exact hi.1 (hj.2 i ne)
  rw [hiddenLabel, ite_eq_right no]; simp [bit]

-- At the sink neither hidden bit is mistaken; at the source both are.
example : (∀ i, hiddenLabel up ones i = ones.val i) ∧
    (∀ i, hiddenLabel up zeros i ≠ zeros.val i) := by
  classical
  constructor
  · intro i
    have no : ¬ ∃ g : cube, up.Adj ones g ∧ inDirection ones.val g.val i := by
      rintro ⟨_, ⟨_, impossible, _⟩, _⟩; cases impossible
    rw [hiddenLabel, ite_eq_right no]
  · intro i; rw [zeros_wrong]; exact Bool.noConfusion

-- Count the whole square without enumerating hypotheses or invoking a PAC guarantee.
example : outdegree up zeros = 2 := by
  classical
  have arcs (f g : cube) (edge : up.Adj f g) : (graph cube).Adj f g := by
    obtain ⟨i, _, h⟩ := edge
    exact (adj_iff_unique_direction cube f g).mpr ⟨i, h,
      fun j hj => by_contra fun ne => hj.1 (h.2 j ne)⟩
  rw [← card_hiddenLabel_errors _ arcs]
  have allWrong : (Finset.univ.filter fun i => hiddenLabel up zeros i ≠ zeros.val i) =
      Finset.univ := by
    apply Finset.filter_true_of_mem
    intro i _; rw [zeros_wrong]; exact Bool.noConfusion
  rw [allWrong, Finset.card_univ, Fintype.card_fin]

-- Repeated observations agree by realizability. An unused orientation cannot override
-- a label already observed, even when there are distinct sample indices for the same point.
open Classical in
example {X : Type*} (x : X) {C : Set (X → Bool)} (hC : (fun _ => true) ∈ C)
    (D : ∀ U, Digraph (labelings C U))
    (ho : ∀ U, ∀ f g : labelings C U, (graph (labelings C U)).Adj f g ↔
      (D U).Adj f g ∨ (D U).Adj g f)
    (ha : ∀ U, ∀ f g : labelings C U, (D U).Adj f g → ¬(D U).Adj g f)
    (hb : ∀ U, ∀ f : labelings C U, outdegree (D U) f ≤ (positiveFamily (labelings C U)).vcDim) :
    (predictor C D ho ha hb).val 2 (fun _ => (x, true)) x = true := by
  exact ((predictor C D ho ha hb).property.2 2 (fun _ => (x, true)) x
    ⟨fun _ => true, hC, fun _ => rfl⟩).1 0 rfl

end OneInclusion.Tests
