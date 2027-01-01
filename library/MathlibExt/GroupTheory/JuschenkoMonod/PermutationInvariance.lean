/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.JuschenkoMonod.PermutationCorrelation
public import MathlibExt.GroupTheory.JuschenkoMonod.OrbitEmbedding
import MathlibExt.GroupTheory.JuschenkoMonod.FiniteCube
import MathlibExt.GroupTheory.JuschenkoMonod.RadialEnergy

/-! # Almost invariance under bounded-displacement permutations

In each finite window the deficit of the squared product correlation is bounded by a
sum of squared site changes. Passing to the unconditional product gives a bound of order
`B²/n` for displacement at most `B`, for the original, untruncated vectors.
-/

public section

namespace MathlibExt.GroupTheory.JuschenkoMonod

open Filter
open scoped Topology

private theorem site_ratio (a b : ℝ) :
    1 - (1+a*b)^2 / ((1+a^2)*(1+b^2)) = (a-b)^2 / ((1+a^2)*(1+b^2)) := by
  field_simp
  ring

/-- The normalized correlation of the original vectors with a permutation of displacement
at most `B` lies between `1 - 12 B²/n` and `1`, for positive `n`. -/
theorem permutationCorrelation_bounds {n : ℕ} (hn : 0 < n) (g : Equiv.Perm ℤ) (B : ℕ)
    (bd : ∀ j, (g j - j).natAbs ≤ B) :
    1 - (12 * (B : ℝ)^2) / n ≤ permutationCorrelation n g ∧ permutationCorrelation n g ≤ 1 := by
  let r (j : ℤ) := radialFactor n j.natAbs
  let c (j : ℤ) := (1 + r j * r (g j))^2 / ((1 + r j^2)*(1 + r (g j)^2))
  have clo (j : ℤ) : 0 ≤ c j := by dsimp [c]; positivity
  have divpos (a b : ℝ) : 1 ≤ (1+a^2)*(1+b^2) :=
    one_le_mul_of_one_le_of_one_le (by nlinarith [sq_nonneg a]) (by nlinarith [sq_nonneg b])
  have chi (j : ℤ) : c j ≤ 1 := by
    have h := site_ratio (r j) (r (g j))
    change 1-c j = _ at h
    linarith [div_nonneg (sq_nonneg (r j-r (g j))) (zero_le_one.trans (divpos (r j) (r (g j))))]
  have hprod : Tendsto (fun J : Finset ℤ => ∏ j ∈ J, c j) atTop
      (𝓝 (permutationCorrelation n g ^ 2)) := permutationCorrelation_square_hasProd hn g
  have upper : permutationCorrelation n g ^ 2 ≤ 1 := le_of_tendsto hprod
    (Eventually.of_forall fun J => by
      simpa only [Finset.prod_const_one] using Finset.prod_le_prod₀ (s := J)
        (fun j _ => clo j) (fun j _ => chi j))
  have lower : 1 - permutationCorrelation n g ^ 2 ≤ 6 * B^2 * (2/n) := by
    apply le_of_tendsto (hprod.const_sub 1) (Eventually.of_forall fun J => ?_)
    apply (prod_deficit J c clo chi).trans
    refine (Finset.sum_le_sum (g := fun j => (r j-r (g j))^2) (fun j _ => ?_)).trans ?_
    · rw [show 1 - c j = _ from site_ratio (r j) (r (g j))]
      exact div_le_self (sq_nonneg _) (divpos ..)
    · exact radial_displacement_energy (radialFactor n) (fun i => (radialFactor_mem n i).1)
        (fun i => (radialFactor_mem n i).2) (radialFactor_antitone n) (2/n) (by positivity)
        (radialFactor_step hn) g B bd J
  have h₀ := permutationCorrelation_nonneg hn g
  have h₁ : permutationCorrelation n g ≤ 1 := by nlinarith
  refine ⟨?_, h₁⟩
  simp only [div_eq_mul_inv] at lower ⊢
  nlinarith [mul_nonneg h₀ (sub_nonneg.mpr h₁)]

/-- The normalized inner product with any fixed bounded-displacement permutation tends
to one as `n → ∞`. -/
theorem permutationCorrelation_tendsto (g : wobblingGroup) :
    Tendsto (fun n => permutationCorrelation n g.val) atTop (𝓝 1) := by
  obtain ⟨B, hB⟩ := g.property
  have h0 := tendsto_const_div_atTop_nhds_zero_nat (12*(B : ℝ)^2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using h0.const_sub 1) tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      using (permutationCorrelation_bounds hn _ B hB).1
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      using (permutationCorrelation_bounds hn _ B hB).2

end MathlibExt.GroupTheory.JuschenkoMonod
