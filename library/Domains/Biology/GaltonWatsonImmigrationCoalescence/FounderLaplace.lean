/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.GaltonWatsonImmigrationCoalescence.FounderScale
public import Domains.Biology.GaltonWatsonImmigrationCoalescence.ExponentialFamilies
import MathlibExt.Probability.Distributions.ExponentialMoments

/-!
# Unconditional Laplace limits for one founder

Let `Xₙ` be the size at age `m(n)` of one critical founder divided by `n`, with offspring
variance `σ² > 0` finite and `m(n) / n → u > 0`. For `t > 0` and `r = 2 / σ²`, the unconditional
expectations `n E[1 - exp (-t Xₙ)]` and `n E[Xₙ² exp (-t Xₙ)]` tend to `r t / (r + t u)` and
`2 r² u / (r + t u)³`, respectively.
-/

namespace WantedExt.Biology.GaltonWatsonImmigrationCoalescenceWanted

open Filter Topology MeasureTheory ProbabilityTheory Real MathlibExt.Probability.GaltonWatson
open scoped BoundedContinuousFunction ProbabilityTheory

private noncomputable def deficit (t x : ℝ) := 1 - exp (-(t * max x 0))
private noncomputable def second (t x : ℝ) := exp (-(t * max x 0)) * (max x 0) ^ 2

private theorem deficit_bounds {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : 0 ≤ deficit t x ∧ deficit t x ≤ 1 :=
  ⟨sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht (le_max_right ..)))),
    sub_le_self _ (exp_pos _).le⟩

private theorem second_bounds {t : ℝ} (ht : 0 < t) (x : ℝ) :
    0 ≤ second t x ∧ second t x ≤ 2 / t ^ 2 := by
  let y := max x 0
  have hy : 0 ≤ y := le_max_right ..
  refine ⟨mul_nonneg (exp_pos _).le (sq_nonneg _), ?_⟩
  change exp (-(t * y)) * y ^ 2 ≤ _
  rw [exp_neg, mul_comm, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (sq_pos_of_pos ht)]
  have hb := Real.pow_div_factorial_le_exp (t * y) (mul_nonneg ht.le hy) 2
  norm_num [mul_pow] at hb
  linarith only [hb, mul_comm (t ^ 2) (y ^ 2)]

private noncomputable def boundedTest (f : ℝ → ℝ) (hf : Continuous f) (c : ℝ)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ c) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨f, hf⟩ c (fun x y => by
    change dist (f x) (f y) ≤ c
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [(hb x).1, (hb y).2], by linarith [(hb x).2, (hb y).1]⟩)

/-- Both single-founder factors for a cohort of age `m n` observable on the scale `n`.
The second moment is exponentially tilted, so no third offspring moment is needed. -/
public theorem tendsto_founder_laplace_factors (p : Measure ℕ) [IsProbabilityMeasure p]
    (hc : (∫ k : ℕ, (k : ℝ) ∂p) = 1) (hv : 0 < Var[fun k : ℕ => (k : ℝ); p])
    {m : ℕ → ℕ} {u t : ℝ} (hu : 0 < u) (ht : 0 < t)
    (hm : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 u)) :
    let r := 2 / Var[fun k : ℕ => (k : ℝ); p]
    Tendsto (fun n : ℕ => n * ∫ k : ℕ, (1 - exp (-(t * (k / (n : ℝ))))) ∂law p (m n))
      atTop (𝓝 (r * t / (r + t * u))) ∧
    Tendsto (fun n : ℕ => n * ∫ k : ℕ, exp (-(t * (k / (n : ℝ)))) * (k / (n : ℝ)) ^ 2 ∂law p (m n))
      atTop (𝓝 (2 * r ^ 2 * u / (r + t * u) ^ 3)) := by
  let r := 2 / Var[fun k : ℕ => (k : ℝ); p]
  have hr : 0 < r := div_pos (by norm_num) hv
  have hprob : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hrt : 0 < r + t * u := add_pos hr (mul_pos ht hu)
  have hprob' : IsProbabilityMeasure (expMeasure (r + t * u)) := isProbabilityMeasure_expMeasure hrt
  let g := boundedTest (deficit t) (by unfold deficit; fun_prop) 1 (deficit_bounds ht.le)
  let q := boundedTest (second t) (by unfold second; fun_prop) _ (second_bounds ht)
  have L := tendsto_founder_scaled_test p hc hv hu hm g (by simp [g, boundedTest, deficit])
  have T := tendsto_founder_scaled_test p hc hv hu hm q (by simp [q, boundedTest, second])
  have hp : ∀ᵐ y ∂expMeasure r, 0 ≤ y := ae_nonneg_gammaMeasure 1 r
  have hi : Integrable (fun y => exp (-((t * u) * y))) (expMeasure r) :=
    Integrable.of_bound (by fun_prop) 1 <| hp.mono fun y hy =>
      (Real.norm_of_nonneg (exp_pos _).le).trans_le (exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg (mul_nonneg ht.le hu.le) hy)))
  have h0 : (∫ y, exp (-((t * u) * y)) ∂expMeasure r) = r / (r + t * u) := by
    simpa only [mul_one, integral_const, probReal_univ, one_smul] using
      expMeasure_tilt hr (mul_nonneg ht.le hu.le) (fun _ => 1)
  have h1 : (∫ y, g (u * y) ∂expMeasure r) = 1 - r / (r + t * u) := by
    calc (∫ y, g (u * y) ∂expMeasure r) = ∫ y, 1 - exp (-((t * u) * y)) ∂expMeasure r := by
           apply integral_congr_ae
           filter_upwards [hp] with y hy
           change 1 - exp (-(t * max (u * y) 0)) = 1 - exp (-((t * u) * y))
           rw [max_eq_left (mul_nonneg hu.le hy), mul_assoc]
         _ = _ := by rw [integral_sub (integrable_const _) hi, h0]; simp
  have h2 : (∫ y, q (u * y) ∂expMeasure r) = u ^ 2 * (r / (r + t * u) * (2 / (r + t * u) ^ 2)) := by
    rw [← integral_sq_expMeasure hrt, ← expMeasure_tilt hr (mul_nonneg ht.le hu.le),
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hp] with y hy
    change exp (-(t * max (u * y) 0)) * (max (u * y) 0) ^ 2 = _
    rw [max_eq_left (mul_nonneg hu.le hy), mul_assoc, mul_pow]
    ring
  change Tendsto _ _ (𝓝 (r / u * ∫ y, g (u * y) ∂expMeasure r)) at L
  change Tendsto _ _ (𝓝 (r / u * ∫ y, q (u * y) ∂expMeasure r)) at T
  rw [h1, show r / u * (1 - r / (r + t * u)) = r * t / (r + t * u) by field_simp; ring] at L
  rw [h2, show r / u * (u ^ 2 * (r / (r + t * u) * (2 / (r + t * u) ^ 2))) = 2 *
    r ^ 2 * u / (r + t * u) ^ 3 by field_simp] at T
  have hge (n k : ℕ) : max ((k : ℝ) / n) 0 = (k : ℝ) / n := max_eq_left (by positivity)
  have hg (x : ℝ) : g x = deficit t x := rfl
  have hq (x : ℝ) : q x = second t x := rfl
  simpa only [hg, hq, deficit, second, hge] using And.intro L T

end WantedExt.Biology.GaltonWatsonImmigrationCoalescenceWanted
