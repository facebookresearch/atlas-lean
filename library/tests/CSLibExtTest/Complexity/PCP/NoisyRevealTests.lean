/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.PCP.NoisyReveal

/-! # Tests for the noisy reveal of an anchored game

For `0 < α < 1` and `0 ≤ η ≤ α`: summing the law clause over `D` shows that the pair of
questions has law `μ`; given a value of positive probability, the conditional independence clause
and the law clause are restated as quotients, the latter for Bavarian, Vidick and Yuen's choice
`η = α / 2`; and with `η = α` the revealed question is never the anchor.
-/

namespace Cslib.Complexity.PCP.TwoProverGame

open scoped ENNReal

variable {X Y A B : Type*} [Finite X] [Finite Y] [Finite A] [Finite B]

/-- Summing the law clause over `D`: under the noisy reveal, the pair of questions has law `μ`. -/
example (G : TwoProverGame X Y A B) {α η : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hη : η ∈ Set.Icc 0 α) :
    (G.noisyReveal α η hα hη).map (fun t => (t.1, t.2.1)) =
      (G.anchoredGame α (Set.Ioo_subset_Icc_self hα)).questionLaw := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  ext ⟨x, y⟩
  have hlaw := (noisyReveal_condIndep_and_law G hα hη).2 x y
  have hmap : (G.noisyReveal α η hα hη).map (fun t => (t.1, t.2.1)) =
      ((G.noisyReveal α η hα hη).map fun t => (t.1, t.2.1, t.2.2.isLeft)).map
        fun s => (s.1, s.2.1) := by
    rw [PMF.map_comp]
    rfl
  have hD : ∑ d, ((G.noisyReveal α η hα hη).map fun t => t.2.2.isLeft) d = 1 :=
    (tsum_fintype _).symm.trans (PMF.tsum_coe _)
  rw [hmap, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single x]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
    · simp only [ite_true, hlaw, ← Finset.sum_mul, hD, one_mul]
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

/-- The conditional independence clause as a quotient: given `(D, M) = z` with positive
probability, the joint law of `X` and `Y` is the product of their conditional laws. -/
example (G : TwoProverGame X Y A B) {α η : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hη : η ∈ Set.Icc 0 α) (x : Option X) (y : Option Y) (z : Option X ⊕ Option Y)
    (hz : ((G.noisyReveal α η hα hη).map fun t => t.2.2) z ≠ 0) :
    G.noisyReveal α η hα hη (x, y, z) =
      ((G.noisyReveal α η hα hη).map fun t => (t.1, t.2.2)) (x, z) *
        ((G.noisyReveal α η hα hη).map fun t => t.2) (y, z) /
          ((G.noisyReveal α η hα hη).map fun t => t.2.2) z := by
  rw [ENNReal.eq_div_iff hz (PMF.apply_ne_top _ _), mul_comm]
  exact (noisyReveal_condIndep_and_law G hα hη).1 x y z

/-- The law clause as a quotient for Bavarian, Vidick and Yuen's choice `η = α / 2`: given
`D = A`, the pair `(X, Y)` has law `μ`. -/
example (G : TwoProverGame X Y A B) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (x : Option X)
    (y : Option Y)
    (hA : ((G.noisyReveal α (α / 2) hα ⟨by linarith [hα.1], by linarith [hα.1]⟩).map
      fun t => t.2.2.isLeft) true ≠ 0) :
    ((G.noisyReveal α (α / 2) hα ⟨by linarith [hα.1], by linarith [hα.1]⟩).map
        fun t => (t.1, t.2.1, t.2.2.isLeft)) (x, y, true) /
      ((G.noisyReveal α (α / 2) hα ⟨by linarith [hα.1], by linarith [hα.1]⟩).map
        fun t => t.2.2.isLeft) true =
      (G.anchoredGame α (Set.Ioo_subset_Icc_self hα)).questionLaw (x, y) := by
  rw [(noisyReveal_condIndep_and_law G hα _).2 x y true, mul_comm,
    ENNReal.mul_div_cancel_right hA (PMF.apply_ne_top _ _)]

/-- With `η = α`, the question revealed for Alice is never the anchor. -/
example [DecidableEq X] (G : TwoProverGame X Y A B) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (x : Option X) (y : Option Y) :
    G.noisyReveal α α hα ⟨hα.1.le, le_rfl⟩ (x, y, Sum.inl none) = 0 := by
  rw [noisyReveal_apply_inl]
  simp

/-- With `η = α`, the question revealed for Bob is never the anchor. -/
example [DecidableEq Y] (G : TwoProverGame X Y A B) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (x : Option X) (y : Option Y) :
    G.noisyReveal α α hα ⟨hα.1.le, le_rfl⟩ (x, y, Sum.inr none) = 0 := by
  rw [noisyReveal_apply_inr]
  simp

end Cslib.Complexity.PCP.TwoProverGame
