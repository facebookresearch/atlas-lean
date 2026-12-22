/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultipleChoiceBranchingStronglyConnectedEqualWeightsMemNP

/-!
# Certificates for restricted MULTIPLE CHOICE BRANCHING

The two opposite arcs have the same class. One suffices for the threshold. Repeating an arc,
even with a different class, makes the input malformed.
-/

namespace CSLibExtTest.Complexity.NPComplete.MultipleChoiceBranchingStronglyConnectedEqualWeights

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MultipleChoiceBranching (MultipleChoiceBranchingInstance)
open MetaMathlibExt.Complexity.NPComplete.MultipleChoiceBranchingStronglyConnectedEqualWeights

private abbrev good : MultipleChoiceBranchingInstance :=
  (2, [(0, 1, 5, 7), (1, 0, 5, 7)], 5)

private abbrev repeated : MultipleChoiceBranchingInstance :=
  (2, [(0, 1, 5, 7), (1, 0, 5, 7), (0, 1, 5, 8)], 5)

private theorem accepted : multipleChoiceBranchingStronglyConnectedEqualWeightsDec
    (bitEncode good) = true := by
  simp only [multipleChoiceBranchingStronglyConnectedEqualWeightsDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  refine ⟨⟨?_, ?_, by decide⟩, [(1, 0, 5, 7)], by simp, by simp, by simp, ?_, by simp⟩
  · unfold MetaMathlibExt.Complexity.NPComplete.MultipleChoiceBranching.WellFormed
    decide
  · intro u hu v hv
    change u < 2 at hu
    change v < 2 at hv
    by_cases h : u = v
    · subst v; exact .refl
    apply Relation.ReflTransGen.single
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    omega
  · intro v h
    obtain ⟨_, ⟨a, ha, he, _⟩, _⟩ := Relation.TransGen.head'_iff.mp h
    obtain ⟨_, _, b, hb, _, he'⟩ := Relation.TransGen.tail'_iff.mp h
    simp only [List.mem_singleton] at ha hb
    subst a b
    exact absurd (he.trans he'.symm) (by decide)

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode good).length ∧ V (bitEncode good, w) = true) ∧
    ∀ x : List Bool, x = bitEncode repeated ∨ x = [true] →
      ¬ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ V (x, w) = true := by
  obtain ⟨p, V, hV, h⟩ := multipleChoiceBranchingStronglyConnectedEqualWeights_mem_NP
  refine ⟨p, V, hV, (h _).mp accepted, ?_⟩
  intro x hx
  rw [← h]
  rcases hx with rfl | rfl
  · simp only [multipleChoiceBranchingStronglyConnectedEqualWeightsDec, bitDecode_bitEncode,
      decide_eq_true_eq]
    exact fun h => (by decide : ¬ (repeated.2.1.map fun a => (a.1, a.2.1)).Nodup) h.1.1.1
  · exact Bool.false_ne_true

end CSLibExtTest.Complexity.NPComplete.MultipleChoiceBranchingStronglyConnectedEqualWeights
