/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Sampling.WithoutReplacementConvexOrder

/-!
# A sample without replacement is never more spread than one with replacement: tests

* The population `0, 0, 1` with samples of two units and the square of the sum: `2/3` without
  replacement and `8/9` with replacement.
* The same population with `|x - 2/3|` at the sum: `4/9` without replacement and `16/27` with
  replacement.
* The population `1, 1, 1` with samples of two units and the square of the sum: both sides are `4`.
-/

public section

namespace MathlibExtTest.Probability.Sampling.WithoutReplacementConvexOrderTests

open MathlibExt.Probability.Causality MathlibExt.Probability.Sampling Finset

-- The population `0, 0, 1`.
private def c : Fin 3 → ℝ := ![0, 0, 1]

-- The three sets of two units.
private theorem powersetCard_two :
    (univ : Finset (Fin 3)).powersetCard 2 = {{0, 1}, {0, 2}, {1, 2}} := by
  decide

-- The nine sequences of two units, through the first unit and the rest.
private theorem sum_fin_two (F : (Fin 2 → Fin 3) → ℝ) :
    ∑ w, F w = ∑ i, ∑ j, F ![i, j] := by
  rw [← (Fin.consEquiv fun _ ↦ Fin 3).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← (Fin.consEquiv fun _ ↦ Fin 3).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fintype.sum_unique]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg F ?_
  funext k
  fin_cases k <;> rfl

-- The square of the sum: `2/3 ≤ 8/9`.
example : randExp 2 (fun S ↦ (∑ i ∈ S, c i) ^ 2) = 2 / 3 ∧
    (∑ w : Fin 2 → Fin 3, (∑ j, c (w j)) ^ 2) / (Fintype.card (Fin 3) : ℝ) ^ 2 = 8 / 9 ∧
    randExp 2 (fun S ↦ (∑ i ∈ S, c i) ^ 2) ≤
      (∑ w : Fin 2 → Fin 3, (∑ j, c (w j)) ^ 2) / (Fintype.card (Fin 3) : ℝ) ^ 2 := by
  refine ⟨?_, ?_, randExp_convex_sum_le c (by simp) (Even.convexOn_pow even_two)⟩
  · rw [randExp, powersetCard_two, sum_insert (by decide), sum_insert (by decide), sum_singleton,
      sum_pair (by decide), sum_pair (by decide), sum_pair (by decide)]
    simp [c]
    norm_num
  · rw [sum_fin_two]
    simp [c, Fin.sum_univ_three]
    norm_num

-- The distance of the sum to `2/3`: `4/9 ≤ 16/27`.
example : randExp 2 (fun S ↦ |∑ i ∈ S, c i - 2 / 3|) = 4 / 9 ∧
    (∑ w : Fin 2 → Fin 3, |∑ j, c (w j) - 2 / 3|) / (Fintype.card (Fin 3) : ℝ) ^ 2 = 16 / 27 ∧
    randExp 2 (fun S ↦ |∑ i ∈ S, c i - 2 / 3|) ≤
      (∑ w : Fin 2 → Fin 3, |∑ j, c (w j) - 2 / 3|) / (Fintype.card (Fin 3) : ℝ) ^ 2 := by
  have hf : ConvexOn ℝ Set.univ (fun x : ℝ ↦ |x - 2 / 3|) := by
    have := (convexOn_norm (convex_univ (𝕜 := ℝ) (E := ℝ))).translate_left (-(2 / 3))
    simpa [Function.comp_def, ← sub_eq_add_neg] using this
  refine ⟨?_, ?_, randExp_convex_sum_le c (by simp) hf⟩
  · rw [randExp, powersetCard_two, sum_insert (by decide), sum_insert (by decide), sum_singleton,
      sum_pair (by decide), sum_pair (by decide), sum_pair (by decide)]
    simp [c]
    norm_num [abs_of_pos, abs_of_neg]
  · rw [sum_fin_two]
    simp [c, Fin.sum_univ_three]
    norm_num [abs_of_pos, abs_of_neg]

-- Equal values: both sides are `4`.
example : randExp 2 (fun S : Finset (Fin 3) ↦ (∑ _i ∈ S, (1 : ℝ)) ^ 2) = 4 ∧
    (∑ _w : Fin 2 → Fin 3, (∑ _j : Fin 2, (1 : ℝ)) ^ 2) / (Fintype.card (Fin 3) : ℝ) ^ 2 = 4 := by
  refine ⟨?_, ?_⟩
  · rw [randExp, powersetCard_two]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]
    simp
    norm_num
  · simp
    norm_num

end MathlibExtTest.Probability.Sampling.WithoutReplacementConvexOrderTests
