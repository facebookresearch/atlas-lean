/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HoradamCompositionSumRecurrence
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace MetaMathlibExt

section

open PowerSeries

private def detSample (n : ℕ) : ℚ :=
  if n = 0 then 2 else if n = 1 then 3 else if n = 2 then 5 else 0

private noncomputable def detSeries : PowerSeries ℚ :=
  mk fun n => if n = 0 then 0 else
    Matrix.det (fun i j : Fin n =>
      if (j : ℕ) ≤ (i : ℕ) + 1 then detSample ((i : ℕ) + 1 - (j : ℕ)) else 0)

private noncomputable def scaledSeries : PowerSeries ℚ :=
  C (detSample 0)⁻¹ * rescale (-detSample 0) (mk fun i => if i = 0 then 0 else detSample i)

-- The determinant coefficients are 0, 3, and 3² - 2·5 = -1; the rescaled coefficients
-- are 0, -3, and 10. The degree-two convolution on the left is 3·(-3) + (-1)·1 = -10.
example : coeff 2 (detSeries * (1 + scaledSeries)) = -10 ∧ coeff 2 (-scaledSeries) = -10 := by
  constructor
  · rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]
    norm_num [detSeries, scaledSeries, coeff_C_mul, coeff_one, detSample]
    erw [Matrix.det_fin_one, Matrix.det_fin_two]
    norm_num [Fin.val_zero, Fin.val_one]
  · norm_num [scaledSeries, coeff_C_mul, detSample]

example : detSeries * (1 + scaledSeries) = -scaledSeries :=
  toeplitzHessenberg_det_generatingFunction detSample (by norm_num [detSample])

end

private noncomputable def weightedSum (q d e : ℂ) (m : ℕ) : ℂ :=
  ∑ c : Composition m, d ^ (m - c.length) *
    ∏ i : Fin c.length, ((q + e) * (c.blocksFun i : ℂ) - e)

private lemma weightedSum_one : weightedSum 1 1 2 1 = 1 := by
  have huniv : (Finset.univ : Finset (Composition 1)) = {Composition.ones 1} := by
    ext c
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    apply (Composition.eq_ones_iff_length (c := c)).2
    have hle := c.length_le
    have hpos := c.length_pos_iff.2 (by decide)
    omega
  norm_num [weightedSum, huniv, Composition.ones_length, Composition.ones_blocksFun]

private lemma weightedSum_two : weightedSum 1 1 2 2 = 5 := by
  let a := Composition.single 2 (by decide)
  let b := Composition.ones 2
  have hab : a ≠ b := by
    intro h
    have hlen := congrArg Composition.length h
    norm_num [a, b, Composition.single_length, Composition.ones_length] at hlen
  have huniv : (Finset.univ : Finset (Composition 2)) = {a, b} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [composition_card, hab]
  rw [weightedSum, huniv, Finset.sum_insert (by simpa using hab)]
  norm_num [a, b, Composition.single_length, Composition.single_blocksFun,
    Composition.ones_length, Composition.ones_blocksFun]

section

open PowerSeries

private noncomputable def affineSampleDet (a : ℤ) : PowerSeries ℤ :=
  mk fun n => if n = 0 then 0 else Matrix.det (Matrix.of fun i j : Fin n =>
    let k := (i : ℕ) + 1 - (j : ℕ)
    if (j : ℕ) ≤ (i : ℕ) + 1 then (if k = 0 then a else (1 * (k : ℤ) + 2) * 3 ^ k) else 0)

private noncomputable def affineSampleLhs (a : ℤ) : PowerSeries ℤ :=
  affineSampleDet a * (1 + C (3 * (2 * a - 1 - 2)) * X + C (a * 3 ^ 2 * (a - 2)) * X ^ 2)

private noncomputable def affineSampleRhs (a : ℤ) : PowerSeries ℤ :=
  C 3 * X * (C (1 + 2) + C (a * 2 * 3) * X)

private theorem affineSampleDet_zero (a : ℤ) : coeff 0 (affineSampleDet a) = 0 := by
  simp [affineSampleDet]

private theorem affineSampleDet_one (a : ℤ) : coeff 1 (affineSampleDet a) = 9 := by
  rw [affineSampleDet, coeff_mk, ite_eq_right (by decide : (1 : ℕ) ≠ 0), Matrix.det_fin_one]
  norm_num

private theorem affineSampleDet_two (a : ℤ) : coeff 2 (affineSampleDet a) = 81 - a * 36 := by
  rw [affineSampleDet, coeff_mk, ite_eq_right (by decide : (2 : ℕ) ≠ 0), Matrix.det_fin_two]
  norm_num [Fin.val_zero, Fin.val_one]

-- The degree-one determinant is 9. The degree-one numerator is 3·(1 + 2).
example : coeff 1 (affineSampleLhs 2) = 9 ∧ coeff 1 (affineSampleRhs 2) = 9 := by
  constructor
  · rw [affineSampleLhs, mul_add, mul_add, mul_one, ← mul_assoc, ← mul_assoc]
    simp only [map_add (coeff _), coeff_succ_mul_X, coeff_mul_C, coeff_mul_X_pow',
      affineSampleDet_zero, affineSampleDet_one]
    norm_num
  · rw [affineSampleRhs, mul_assoc, coeff_C_mul, coeff_succ_X_mul, map_add,
      coeff_zero_C, coeff_zero_mul_X]
    norm_num

-- The degree-two determinant is 9² - 36a. Its contribution plus the linear cross-term
-- is 18a, also the degree-two numerator. In particular this is 36 at a = 2 and 0 at a = 0.
private theorem affineSample_second (a : ℤ) :
    coeff 2 (affineSampleLhs a) = 18 * a ∧ coeff 2 (affineSampleRhs a) = 18 * a := by
  constructor
  · rw [affineSampleLhs, mul_add, mul_add, mul_one, ← mul_assoc, ← mul_assoc]
    simp only [map_add (coeff _), coeff_succ_mul_X, coeff_mul_C, coeff_mul_X_pow',
      affineSampleDet_one, affineSampleDet_two]
    norm_num [affineSampleDet_zero]
    ring
  · rw [affineSampleRhs, mul_assoc, coeff_C_mul, coeff_succ_X_mul, map_add,
      coeff_C_of_ne_zero (by decide : (1 : ℕ) ≠ 0), coeff_succ_mul_X, coeff_zero_C]
    ring

example : coeff 2 (affineSampleLhs 2) = 36 ∧ coeff 2 (affineSampleRhs 2) = 36 := by
  simpa using affineSample_second 2

example : coeff 2 (affineSampleLhs 0) = 0 ∧ coeff 2 (affineSampleRhs 0) = 0 := by
  simpa using affineSample_second 0

example : affineSampleLhs 2 = affineSampleRhs 2 :=
  toeplitzHessenberg_det_linear_mul_pow_generatingFunction (2 : ℤ) 1 2 3

end

-- At the first valid index, the sums of degrees one and two give w₃ = 16.
example : weightedSum 1 1 2 3 = 16 := by
  have h := horadam_composition_sum_recurrence 2 1 3 1 (by norm_num) (by norm_num) 3 (by decide)
  have hrec : weightedSum 1 1 2 3 = 3 * weightedSum 1 1 2 2 + weightedSum 1 1 2 1 := by
    norm_num [weightedSum] at h ⊢
    exact h
  rw [hrec, weightedSum_two, weightedSum_one]
  norm_num

-- Negative scaling and a zero weight for singleton blocks.
example : weightedSum 0 (-2) (-3) 5 =
    (-4) * weightedSum 0 (-2) (-3) 4 + 2 * weightedSum 0 (-2) (-3) 3 := by
  have h := horadam_composition_sum_recurrence 3 0 (-4) 2 (by norm_num) (by norm_num) 5 (by decide)
  norm_num [weightedSum] at h ⊢
  exact h

private def sampleHoradam : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => 3 * sampleHoradam (n + 1) + sampleHoradam n

-- Compute the first three positive-index terms using only the sequence recurrence.
example : sampleHoradam 1 = 1 ∧ sampleHoradam 2 = 5 ∧ sampleHoradam 3 = 16 := by
  decide

-- Independently enumerate [3], [1,2], [2,1], [1,1,1]; the weights are 7, 4, 4, 1.
private lemma weightedSum_three_direct : weightedSum 1 1 2 3 = 16 := by
  let a : Composition 3 := Composition.single 3 (by decide)
  let b : Composition 3 := (Composition.ones 1).append (Composition.single 2 (by decide))
  let c : Composition 3 := (Composition.single 2 (by decide)).append (Composition.ones 1)
  let d : Composition 3 := Composition.ones 3
  have ha : a ∉ ({b, c, d} : Finset (Composition 3)) := by decide +revert
  have hb : b ∉ ({c, d} : Finset (Composition 3)) := by decide +revert
  have hc : c ∉ ({d} : Finset (Composition 3)) := by decide +revert
  have allComps : (Finset.univ : Finset (Composition 3)) = {a, b, c, d} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [Finset.card_insert_of_notMem, ha, hb, hc, composition_card]
  have blockProd (x : Composition 3) :
      ∏ i : Fin x.length, ((1 + 2) * (x.blocksFun i : ℂ) - 2) =
        (x.blocks.map (fun j : ℕ => (1 + 2) * (j : ℂ) - 2)).prod := by
    rw [← x.ofFn_blocksFun, List.map_ofFn, List.prod_ofFn]
    rfl
  simp only [weightedSum, one_pow, one_mul, blockProd, allComps, Finset.sum_insert ha,
    Finset.sum_insert hb, Finset.sum_insert hc, Finset.sum_singleton]
  norm_num [a, b, c, d, Composition.single_blocks, Composition.ones_blocks,
    Composition.append_blocks]

example : weightedSum 1 1 2 1 = 1 ∧ weightedSum 1 1 2 2 = 5 ∧ weightedSum 1 1 2 3 = 16 :=
  ⟨weightedSum_one, weightedSum_two, weightedSum_three_direct⟩

example : (sampleHoradam 3 : ℂ) = weightedSum 1 1 2 3 := by
  have hrec (k : ℕ) : (sampleHoradam (k + 2) : ℂ) =
      3 * (sampleHoradam (k + 1) : ℂ) + 1 * (sampleHoradam k : ℂ) := by
    simp [sampleHoradam]
  have h := horadam_eq_composition_sum 2 1 3 1 (by norm_num) (by norm_num)
    (fun k => (sampleHoradam k : ℂ)) (by norm_num [sampleHoradam]) (by norm_num [sampleHoradam])
    hrec 3 (by decide)
  norm_num [weightedSum] at h ⊢
  exact h

end MetaMathlibExt
