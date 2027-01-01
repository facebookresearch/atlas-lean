/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.GaltonWatsonImmigrationCoalescence.CohortAsymptotics
public import Domains.Biology.GaltonWatsonImmigrationCoalescence.LaplaceParameter
public import Domains.Biology.GaltonWatsonImmigrationCoalescence.CutKernel

/-!
# Time scales at a macroscopic generation cut

If `k(n) / n → u ∈ (0, 1)`, then `k(n)` and `m(n) = n - k(n)` both diverge, `m(n) / n → 1 - u`,
and `k(n) / m(n) → u / (1 - u)`. For critical offspring with positive finite variance and tilt
`t > 0`, the module also gives the founder transform limits when age and scale both equal `m`.
-/

namespace WantedExt.Biology.GaltonWatsonImmigrationCoalescenceWanted

open MeasureTheory ProbabilityTheory MathlibExt.Probability MathlibExt.Probability.GaltonWatson
open Filter Topology Real Set Finset
open scoped ProbabilityTheory

private theorem grow {f : ℕ → ℕ} {v : ℝ} (hv : 0 < v)
    (hf : Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop (𝓝 v)) : Tendsto f atTop atTop := by
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  apply (hf.pos_mul_atTop hv tendsto_natCast_atTop_atTop).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')

/-- Both sides of an interior cut diverge, and the ratio of their lengths tends to `u/(1-u)`. -/
public theorem cut_scales {k : ℕ → ℕ} {u : ℝ} (hu : 0 < u) (hu1 : u < 1)
    (hk : Tendsto (fun n : ℕ => (k n : ℝ) / n) atTop (𝓝 u)) :
    let m (n : ℕ) := n - k n
    (∀ᶠ n in atTop, k n ≤ n) ∧ Tendsto k atTop atTop ∧ Tendsto m atTop atTop ∧
      Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 (1 - u)) ∧
      Tendsto (fun n : ℕ => (k n : ℝ) / m n) atTop (𝓝 (u / (1 - u))) := by
  intro m
  have hle : ∀ᶠ n in atTop, k n ≤ n := by
    filter_upwards [hk.eventually_lt_const hu1, eventually_gt_atTop 0] with n hh hn
    exact_mod_cast (show (k n : ℝ) ≤ n by linarith [(div_lt_iff₀ (Nat.cast_pos.mpr hn)).1 hh])
  have hkm : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 (1 - u)) := by
    apply (hk.const_sub 1).congr'
    filter_upwards [hle, eventually_gt_atTop 0] with n hkn hn
    rw [show (m n : ℝ) = (n : ℝ) - k n from Nat.cast_sub hkn, sub_div,
      div_self (Nat.cast_ne_zero.mpr hn.ne')]
  refine ⟨hle, grow hu hk, grow (sub_pos.mpr hu1) hkm, hkm,
    (hk.div hkm (sub_pos.mpr hu1).ne').congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  change ((k n : ℝ) / n) / ((m n : ℝ) / n) = _
  field_simp [Nat.cast_ne_zero.mpr hn.ne']

/-- A single founder of age `m` on the matching scale: normalizer, its logarithmic
deficit, and normalized tilted squared size. -/
public theorem diagonal_factors (p : Measure ℕ) [IsProbabilityMeasure p]
    (hc : (∫ i : ℕ, (i : ℝ) ∂p) = 1) (hv : 0 < Var[fun i : ℕ => (i : ℝ); p])
    {t : ℝ} (ht : 0 < t) :
    let r := 2 / Var[fun i : ℕ => (i : ℝ); p]
    let q (m : ℕ) := founderFactor p m t m
    Tendsto q atTop (𝓝 1) ∧ Tendsto (fun m : ℕ => -(m * log (q m))) atTop (𝓝 (r * t / (r + t))) ∧
      Tendsto (fun m : ℕ => m * founderSquare p m t m / q m) atTop (𝓝 (2 * r ^ 2 /
        (r + t) ^ 3)) := by
  intro r q
  have hId : Tendsto (fun n : ℕ => (n : ℝ) / n) atTop (𝓝 1) := tendsto_const_nhds.congr'
    ((eventually_gt_atTop 0).mono fun n hn => (div_self (Nat.cast_ne_zero.mpr hn.ne')).symm)
  obtain ⟨hD, hS⟩ := tendsto_founder_laplace_factors p hc hv zero_lt_one ht (m := id) hId
  simp only [id_eq, mul_one] at hD hS
  have hq0 (n : ℕ) : 1 - q n = ∫ i : ℕ, (1 - exp (-(t * (i / (n : ℝ))))) ∂law p n := by
    have hh : Integrable (fun i : ℕ => exp (-(t * (i / (n : ℝ))))) (law p n) :=
      Integrable.of_bound measurable_from_nat.aestronglyMeasurable 1 (ae_of_all _ fun i =>
        (Real.norm_of_nonneg (exp_pos _).le).trans_le (exp_le_one_iff.mpr (neg_nonpos.mpr
          (mul_nonneg ht.le (div_nonneg (Nat.cast_nonneg i) (Nat.cast_nonneg n))))))
    rw [integral_sub (integrable_const _) hh, integral_const, probReal_univ, one_smul]; rfl
  simp_rw [← hq0] at hD
  have hq : Tendsto q atTop (𝓝 1) := by
    have hh := (hD.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).const_sub 1
    rw [sub_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne'), sub_sub_cancel]
  refine ⟨hq, ?_, ?_⟩
  · have hh : Tendsto (fun m : ℕ => m * (q m - 1)) atTop (𝓝 (-(r * t / (r + t)))) := by
      simpa only [mul_sub, mul_one, neg_sub] using hD.neg
    simpa only [neg_neg] using (scaled_log hh).neg
  · simpa only [div_one, Pi.div_def, founderSquare] using hS.div hq one_ne_zero

/-- The limiting Laplace transform and its derivative for a gamma total of rate `r`, with
shape `γ`. -/
public theorem gammaTransform_deriv {r γ x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => ((r + y) / r) ^ (-γ)) (-(γ / r) * ((r + x) / r) ^ (-γ - 1)) x := by
  have hb := (((hasDerivAt_id x).const_add r).div_const r).rpow_const (p := -γ)
    (Or.inl (div_pos (add_pos hr hx) hr).ne')
  convert hb using 1 <;> simp only [id_eq]
  ring

end WantedExt.Biology.GaltonWatsonImmigrationCoalescenceWanted
