/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.PBRStateExclusion
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

noncomputable section

open PBRExclusion Complex Real Matrix
open scoped Matrix ComplexOrder

namespace PBRStateExclusionExamples

/-- Boolean words of the indicated length. -/
private abbrev W (n : ℕ) := Fin n → Bool
private lemma normalized : (4/5 : ℝ)^2 + (3/5 : ℝ)^2 = 1 := by norm_num

-- One preparation has strictly positive minimum error, the two-state Helstrom value.
example : IsLeast {p : ℝ | ∃ E : POVM (W 1) (W 1), errorProbability _ _ normalized E = p}
    (1/50) := by
  convert (minimum_error 1 _ _ normalized (by norm_num) (by norm_num)).1 using 1; norm_num

-- Even with two preparations perfect exclusion can fail, and the diagonal dual then has
-- strictly positive trace: Δ=191/625 at c=24/25, s=7/25.
example : let hn : (24/25 : ℝ)^2 + (7/25 : ℝ)^2 = 1 := by norm_num
    IsLeast {p : ℝ | ∃ E : POVM (W 2) (W 2), errorProbability _ _ hn E = p} (36481/1562500) := by
  intro hn; convert (minimum_error 2 _ _ hn (by norm_num) (by norm_num)).1 using 1; norm_num

/-- A pair of conjugate phases with real part −7/24. -/
private def z : ℂ := ((-7 : ℂ) + (Real.sqrt 527 : ℝ) * I) / 24
private lemma z_norm : Complex.normSq z = 1 := by
  norm_num [z, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]

/-- Phase mask on the four computational words, including two nonreal entries. -/
private def phases (x : W 2) := if x 0 then (if x 1 then (-1:ℂ) else star z) else
  (if x 1 then z else 1)
private lemma unit_mask (x : W 2) : Complex.normSq (phases x) = 1 := by
  unfold phases; split_ifs <;> simp [z_norm]

-- At (4/5,3/5) two preparations suffice. Check a specific mask, rather than invoking the
-- existential attainment theorem: 16 + 12(z + conj z) − 9 vanishes.
example (i : W 2) : ((walshPOVM phases unit_mask).measure
    (MState.pure (preparation _ _ normalized i)) i : ℝ) = 0 := by
  rw [walsh_error]
  let f := fun x : W 2 ↦ (magnitude (4/5) (3/5) x : ℂ) * phases x
  have he : ∑ x, f x = 0 := by
    rw [← Equiv.sum_comp (finTwoArrowEquiv Bool).symm f]
    norm_num [f, Fintype.sum_prod_type, Fintype.sum_bool, magnitude, phases, Fin.prod_univ_two,
      finTwoArrowEquiv, z, Complex.ext_iff, Complex.mul_re, Complex.mul_im, map_ofNat]
    ring
  change Complex.normSq (∑ x, f x) / _ = 0; rw [he]; norm_num

private lemma equal_normalized : (Real.sqrt 2 / 2)^2 + (Real.sqrt 2 / 2)^2 = 1 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

-- The threshold is inclusive: equal amplitudes give an orthogonal one-qubit pair.
example : ∃ E : POVM (W 1) (W 1), ∀ i,
    (E.measure (MState.pure (preparation _ _ equal_normalized i)) i : ℝ) = 0 := by
  apply (perfect_exclusion_iff 1 _ _ equal_normalized (by positivity) le_rfl).2
  simp only [pow_one]; linarith

/-- A deterministic decoder that always excludes the all-zero label. -/
private def fixedDecoder : POVM (W 2) (W 2) where
  mats i := if i = (fun _ ↦ false) then 1 else 0
  nonneg i := by split_ifs <;> simp
  normalized := by simp

-- This decoder errs with certainty on one label and never on the other three: the objective
-- averages all four labels rather than taking the worst conditional error.
example : errorProbability _ _ normalized fixedDecoder = 1/4 := by
  have h (i : W 2) : (fixedDecoder.measure (MState.pure (preparation _ _ normalized i)) i : ℝ) =
      if i = (fun _ ↦ false) then 1 else 0 := by
    change inner ℝ (if i = (fun _ ↦ false) then (1 : HermitianMat (W 2) ℂ) else 0)
      (MState.pure (preparation _ _ normalized i)).M = _
    split_ifs <;> simp [HermitianMat.one_inner]
  unfold errorProbability; simp_rw [h]; norm_num

end PBRStateExclusionExamples
