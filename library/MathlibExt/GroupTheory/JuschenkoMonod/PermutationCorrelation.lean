/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import MathlibExt.GroupTheory.JuschenkoMonod.ProfileBounds

/-! # Exact correlations under permutations of the integers

Expand the squared norm and inner product over finite subsets. For the asymmetric
one-site formula, the extra product cancels by invariance under a permutation of the sites.
-/

public section

namespace MathlibExt.GroupTheory.JuschenkoMonod

/-- Normalized correlation of the finite-subset vector with its reindexing by a permutation. -/
@[expose] noncomputable def permutationCorrelation (n : ℕ) (g : Equiv.Perm ℤ) : ℝ :=
  (∑' E : Finset ℤ, subsetWeight n E * subsetWeight n (E.map g.toEmbedding)) /
    ∑' E : Finset ℤ, subsetWeight n E ^ 2

private noncomputable def r (n : ℕ) (j : ℤ) := radialFactor n j.natAbs

private theorem factor (n : ℕ) (j : ℤ) : r n j =
    (1 - siteCoefficient n j) / (1 + siteCoefficient n j) := by
  simp [r, radialFactor, siteCoefficient]

private theorem products {n : ℕ} (hn : 0 < n) (g : Equiv.Perm ℤ) :
    let w := subsetWeight n
    let Z := ∑' E, w E ^ 2
    let P := ∑' E : Finset ℤ, w E * w (E.map g.toEmbedding)
    0 < Z ∧ 0 ≤ P ∧ HasProd (fun j => 1 + r n j ^ 2) Z ∧
      HasProd (fun j => 1 + r n j * r n (g j)) P := by
  dsimp only
  have hs : Summable (r n) := (siteFactor_summable hn).congr (fun j => (factor n j).symm)
  have ww (E : Finset ℤ) : subsetWeight n E = ∏ j ∈ E, r n j := by simp only [factor, subsetWeight]
  have pos (E : Finset ℤ) : 0 ≤ subsetWeight n E := by
    rw [ww]; exact Finset.prod_nonneg (fun j _ => (radialFactor_mem n j.natAbs).1)
  have norm := subsetWeight_square_summable hn
  refine ⟨norm.tsum_pos (fun _ => sq_nonneg _) ∅ (by simp [subsetWeight]),
    tsum_nonneg (fun E => mul_nonneg (pos _) (pos _)), ?_, ?_⟩
  · apply hasProd_one_add_of_hasSum_prod
    simpa only [ww, Finset.prod_pow] using norm.hasSum
  · have hmul : Summable (fun j => r n j * r n (g j)) := hs.of_nonneg_of_le
        (fun j => mul_nonneg (radialFactor_mem n j.natAbs).1 (radialFactor_mem n (g j).natAbs).1)
        (fun j => mul_le_of_le_one_right (radialFactor_mem n j.natAbs).1
          (radialFactor_mem n (g j).natAbs).2)
    apply hasProd_one_add_of_hasSum_prod
    have hs' := summable_finsetProd_of_summable_nonneg (f := fun j : ℤ => r n j * r n (g j))
      (fun j => mul_nonneg (radialFactor_mem n j.natAbs).1 (radialFactor_mem n (g j).natAbs).1) hmul
    simpa only [ww, Finset.prod_map, Finset.prod_mul_distrib, Equiv.toEmbedding_apply]
      using hs'.hasSum

/-- For positive `n` and any permutation of the integer sites, the normalized correlation
is the product of `(1 + a_j a_(g j))/(1 + a_j²)` over all integer sites. -/
theorem permutationCorrelation_product {n : ℕ} (hn : 0 < n) (g : Equiv.Perm ℤ) :
    permutationCorrelation n g = ∏' j, (1 + siteCoefficient n j * siteCoefficient n (g j)) /
      (1 + siteCoefficient n j ^ 2) := by
  obtain ⟨hZ, _, hd, hp⟩ := products hn g
  have hs : Summable (r n) := (siteFactor_summable hn).congr (fun j => (factor n j).symm)
  have hall := summable_finsetProd_of_summable_nonneg (f := r n)
    (fun j => (radialFactor_mem n j.natAbs).1) hs
  have hpos := hall.tsum_pos (fun _ => Finset.prod_nonneg (fun j _ => (radialFactor_mem ..).1))
    ∅ (by simp)
  have h1 := hasProd_one_add_of_hasSum_prod hall.hasSum
  have h3 := h1.div₀ (g.hasProd_iff.mpr h1) hpos.ne'
  have hh := (hp.div₀ hd hZ.ne').mul h3
  rw [div_self hpos.ne', mul_one] at hh
  apply Eq.symm
  apply HasProd.tprod_eq (hh.congr_fun ?_)
  intro j
  simp only [Function.comp_apply, factor]
  have ha : 0 < siteCoefficient n j := Real.exp_pos _
  have hb : 0 < siteCoefficient n (g j) := Real.exp_pos _
  field_simp
  ring

/-- The squared correlation has the symmetric site product that compares unit vectors
without any uncancelled normalization factors. -/
theorem permutationCorrelation_square_hasProd {n : ℕ} (hn : 0 < n) (g : Equiv.Perm ℤ) :
    HasProd (fun j : ℤ => (1 + radialFactor n j.natAbs * radialFactor n (g j).natAbs)^2 /
      ((1 + radialFactor n j.natAbs ^ 2) * (1 + radialFactor n (g j).natAbs ^ 2)))
      (permutationCorrelation n g ^ 2) := by
  obtain ⟨hz, _, hd, hp⟩ := products hn g
  have hh := (hp.mul hp).div₀ (hd.mul (g.hasProd_iff.mpr hd)) (mul_pos hz hz).ne'
  simpa only [permutationCorrelation, r, Function.comp_apply, ← sq, div_pow] using hh

/-- The normalized permutation correlation is nonnegative. -/
theorem permutationCorrelation_nonneg {n : ℕ} (hn : 0 < n) (g : Equiv.Perm ℤ) :
    0 ≤ permutationCorrelation n g :=
  div_nonneg (products hn g).2.1 (products hn g).1.le

end MathlibExt.GroupTheory.JuschenkoMonod
