/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.GaltonWatsonImmigrationCoalescence.LimitMixture
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The mixed Laplace integrand at a macroscopic cut

For positive intensity shape and rate and a cut fraction `0 < u < 1`, the integral of the
cut kernel is a negative-binomial mixture of the expected shares for fixed survivor counts.
The mixture includes zero survivors at the cut.
-/

namespace WantedExt.Biology.GaltonWatsonImmigrationCoalescenceWanted

open MeasureTheory ProbabilityTheory Real Set Filter Topology

/-- Tilted integrand after splitting the population into old families and new immigration,
using `h = u/(1-u)` and measuring size in units of the time elapsed since the cut. -/
@[expose] public noncomputable def cutKernel (r γ h t : ℝ) :=
  let v := 1 + h * t / (r + t)
  t * (((r + t) / r) ^ (-γ) * (h * ((γ / r) * v ^ (-γ - 1)) * (2 * r ^ 2 / (r + t) ^ 3) +
    v ^ (-γ) * (γ / (r + t) ^ 2)))

private theorem weighted_series {p z γ : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    let q := p / (1 - (1 - p) * z)
    HasSum (fun j : ℕ => negBinomialPMF γ p j * z ^ j * j) (q ^ γ * (γ * (1 - p) * z /
      (1 - (1 - p) * z))) := by
  intro q
  have hd : 0 < 1 - (1 - p) * z := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hz1)]
  have hq : 0 < q := div_pos hp hd
  have H := (hasSum_negBinomialPMF_mul_pow (z := z) (r :=
    γ + 1) hp hp1 (by simpa [abs_of_nonneg hz] using hz1)).mul_left
    (γ * (1 - p) / p * z)
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, sub_zero]
  convert H using 1
  · funext j
    have h := succ_mul_negBinomialPMF_succ γ hp.ne' j
    rw [Nat.cast_add_one, pow_succ]
    linear_combination z ^ j * z * h
  · change q ^ γ * _ = _ * q ^ (γ + 1)
    rw [rpow_add_one hq.ne']; dsimp [q]; field_simp

private noncomputable abbrev kernel (r γ t : ℝ) (j : ℕ) :=
  (γ + 2 * j) * (t * (((r + t) / r) ^ (-(γ + j)) / (r + t) ^ 2))

/-- The integral of the cut kernel equals the negative-binomial mixture of the squared-share
values, so no limit in `u` and no endpoint convention for a positive-only count is needed. -/
public theorem cutKernel_integral {r γ u : ℝ} (hr : 0 < r) (hγ : 0 < γ) (hu : 0 < u) (hu1 : u < 1) :
    IntegrableOn (cutKernel r γ (u / (1 - u))) (Ioi 0) ∧
    (∫ t in Ioi 0, cutKernel r γ (u / (1 - u)) t) =
      ∑' j : ℕ, negBinomialPMF γ (1 - u) j * ((γ + 2 * j) / ((γ + j) * (γ + j + 1))) := by
  let p := 1 - u
  have hp : 0 < p := sub_pos.mpr hu1
  have hp1 : p ≤ 1 := sub_le_self _ hu.le
  let w := negBinomialPMF γ p
  have hw (j : ℕ) : 0 ≤ w j := negBinomialPMF_nonneg hγ hp.le hp1 j
  let v (j : ℕ) := (γ + 2 * j) / ((γ + j) * (γ + j + 1))
  let R := (volume : Measure ℝ).restrict (Ioi 0)
  have hInt (j : ℕ) : (∫ t, kernel r γ t j ∂R) = v j := by
    rw [integral_const_mul, ratio_kernel hr (show 0 < γ + (j : ℝ) by positivity)]; dsimp [v]; ring
  have hpos (j) : 0 < v j := by unfold v; positivity
  have hI (j : ℕ) : Integrable (fun t => kernel r γ t j) R := by
    by_contra hn
    exact (hpos j).ne' ((hInt j).symm.trans (integral_undef hn))
  let J (j : ℕ) (t : ℝ) := w j * kernel r γ t j
  have hint (j : ℕ) : Integrable (J j) R := (hI j).const_mul _
  have hn (j : ℕ) (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : 0 ≤ J j t := by
    dsimp [J, kernel]; exact mul_nonneg (hw j) (mul_nonneg (by positivity)
      (mul_nonneg ht.le (div_nonneg (rpow_nonneg (div_nonneg (add_nonneg hr.le ht.le) hr.le) _)
        (sq_nonneg _))))
  have hiv (j : ℕ) : (∫ t, J j t ∂R) = w j * v j := by
    unfold J; rw [integral_const_mul, hInt]
  have hnorm (j : ℕ) : (∫ t, ‖J j t‖ ∂R) = w j * v j := by
    refine (integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
      Real.norm_of_nonneg (hn j t ht))).trans (hiv j)
  have hsum : Summable (fun j => ∫ t, ‖J j t‖ ∂R) := by
    simp_rw [hnorm]
    have hle (j) : v j ≤ 2 := by
      apply (div_le_iff₀ (show 0 < (γ + j) * (γ + j + 1) by positivity)).2
      nlinarith [sq_nonneg (γ + (j : ℝ)), Nat.cast_nonneg (α := ℝ) j]
    exact ((hasSum_negBinomialPMF (r := γ) hp hp1).summable.mul_right 2).of_nonneg_of_le
      (fun j => mul_nonneg (hw j) (hpos j).le) (fun j => mul_le_mul_of_nonneg_left (hle j) (hw j))
  have hpoint (t : ℝ) (ht : 0 < t) : HasSum (fun j => J j t) (cutKernel r γ (u / (1 - u)) t) := by
    let z := r / (r + t)
    have hrt := add_pos hr ht
    have hz : 0 < z := div_pos hr hrt
    have hz1 : z ≤ 1 := (div_le_one hrt).2 (by linarith)
    let V := 1 + (u / p) * t / (r + t)
    have hV : 0 < V := by dsimp [V]; positivity
    have hden : 0 < 1 - u * z := by nlinarith [mul_nonneg hu.le (sub_nonneg.mpr hz1)]
    have hVE : V = (1 - u * z) / p := by dsimp [V, z, p]; field_simp; ring
    have hZE : p / (1 - (1 - p) * z) = V⁻¹ := by
      rw [hVE, inv_div]; congr 2; dsimp [p]; ring
    have hF := hasSum_negBinomialPMF_mul_pow (z := z) (r :=
      γ) hp hp1 (by simpa [abs_of_pos hz] using hz1)
    have hD := weighted_series (γ := γ) hp hp1 hz.le hz1
    dsimp only at hD
    rw [hZE, inv_rpow hV.le, ← rpow_neg hV.le] at hF hD
    let K := t * (((r + t) / r) ^ (-γ) / (r + t) ^ 2)
    have H := ((hF.mul_left γ).add (hD.mul_left 2)).mul_right K
    convert H using 1
    · funext j
      have hh : ((r + t) / r) ^ (-(γ + j)) = ((r + t) / r) ^ (-γ) * z ^ j := by
        rw [neg_add, rpow_add (div_pos hrt hr), rpow_neg (div_pos hrt hr).le (j : ℝ),
          rpow_natCast, ← inv_pow, inv_div]
      dsimp only [J, kernel, K, w]; rw [hh]; ring
    · change t * (((r + t) / r) ^ (-γ) * ((u / p) * ((γ / r) * V ^ (-γ - 1)) *
        (2 * r ^ 2 / (r + t) ^ 3) + V ^ (-γ) * (γ / (r + t) ^ 2))) = _
      rw [rpow_sub hV, rpow_one]
      have hd' : 1 - (1 - p) * z = V * p := by rw [hVE]; dsimp [p]; field_simp; ring
      rw [hd', show 1 - p = u by dsimp [p]; ring]
      dsimp [K, z]; field_simp [hr.ne', hrt.ne', hp.ne', hV.ne']; ring
  have hEq : (fun t => ∑' j, J j t) =ᵐ[R] cutKernel r γ (u / (1 - u)) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht => (hpoint t ht).tsum_eq
  have he := integral_tsum_of_summable_integral_norm hint hsum
  rw [integral_congr_ae hEq] at he
  simp_rw [hiv] at he
  refine ⟨?_, he.symm⟩
  by_contra hn'
  rw [integral_undef hn'] at he
  have hsum' : Summable (fun j => w j * v j) := by simpa only [hnorm] using hsum
  have hpositive : 0 < ∑' j, w j * v j := hsum'.tsum_pos (fun j => mul_nonneg (hw j) (hpos j).le)
    0 (mul_pos (by simpa [w, negBinomialPMF] using rpow_pos_of_pos hp γ) (hpos 0))
  exact hpositive.ne' he

end WantedExt.Biology.GaltonWatsonImmigrationCoalescenceWanted
