/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Geometry.KLSReverse.Gradient

/-!
# Iteration and variance contraction

Each full step propagates the gradient estimate twice, once for each conditional law. To
control the sum of covariance losses, evaluate Young's inequality with a positive continuous
weight at the observation point. This recovers the first power of the gradient in the limit.
-/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ContDiff Topology ProbabilityTheory

namespace MathlibExt.Probability.KLS.Reverse

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
variable {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] {h c : ℝ}
  {f g : EuclideanSpace ℝ (Fin n) → ℝ}

omit [IsProbabilityMeasure μ] in
private theorem avg_bound (hμ : Prior μ) (hh : 0 < h) {M : ℝ} (hb : ∀ x, ‖f x‖ ≤ M)
    (y : E) : ‖avg μ h f y‖ ≤ M := by
  have := hμ.prob hh y
  simpa [avg] using norm_integral_le_of_norm_le_const (μ := posterior μ h y) (ae_of_all _ hb)

omit [IsProbabilityMeasure μ] in
private theorem propagate (hμ : Prior μ) (hh : 0 < h) (hf : Test f) (hg : Continuous g)
    (hb : ∃ M, ∀ x, ‖g x‖ ≤ M) {t : ℝ} (ht : 0 ≤ t)
    (H : ∀ x, t * ‖fderiv ℝ f x‖ ^ 2 ≤ g x - f x ^ 2) (y : E) :
    (t + h) * ‖fderiv ℝ (avg μ h f) y‖ ^ 2 ≤ avg μ h g y - avg μ h f y ^ 2 := by
  let σ := posterior μ h y
  have hσ : IsProbabilityMeasure σ := hμ.prob hh y
  obtain ⟨M, hM⟩ := hb
  have hi : Integrable g σ := Integrable.of_bound hg.aestronglyMeasurable M (ae_of_all _ hM)
  have h₂ := (hf.memLp σ).integrable_sq
  have ht' : (∫ x, t * ‖fderiv ℝ f x‖ ^ 2 ∂σ) ≤ ∫ x, g x - f x ^ 2 ∂σ :=
    integral_mono_of_nonneg (ae_of_all _ fun _ => mul_nonneg ht (sq_nonneg _)) (hi.sub h₂)
      (ae_of_all _ H)
  rw [integral_const_mul, integral_sub hi h₂] at ht'
  obtain ⟨hu, hv⟩ := hμ.avg_variance hh hf y
  have ha := le_of_mul_le_mul_left (hu.trans hv) hh
  rw [variance_eq_sub (hf.memLp σ)] at hu
  simp only [Pi.pow_apply] at hu
  change h * ‖fderiv ℝ (avg μ h f) y‖ ^ 2 ≤ (∫ x, f x ^ 2 ∂σ) - avg μ h f y ^ 2 at hu
  change _ ≤ (∫ x, g x ∂σ) - avg μ h f y ^ 2
  change _ ≤ ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂σ at ha
  linarith [mul_le_mul_of_nonneg_left ha ht]

omit [IsProbabilityMeasure μ] in
private theorem iter_test (hμ : Prior μ) (hh : 0 < h) (hf : Test f) (j : ℕ) :
    Test ((step μ h)^[j] f) := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (ih.avg hμ hh).avg prior_volume hh

omit [IsProbabilityMeasure μ] in
private theorem gradient_iterate (hμ : Prior μ) (hh : 0 < h) (hf : Test f)
    (hg : Continuous g) (hb : ∀ x, ‖g x‖ ≤ 1) (hfg : ∀ x, f x ^ 2 ≤ g x) (j : ℕ) (x : E) :
    2 * j * h * ‖fderiv ℝ ((step μ h)^[j] f) x‖ ^ 2 ≤
      (step μ h)^[j] g x - ((step μ h)^[j] f x) ^ 2 := by
  have hg' (k : ℕ) : Continuous ((step μ h)^[k] g) ∧ ∀ z, ‖(step μ h)^[k] g z‖ ≤ 1 := by
    induction k with
    | zero => exact ⟨hg, hb⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have h₁ := (hμ.smooth_avg hh ih.1 ⟨1, ih.2⟩).continuous
      have h₂ := avg_bound hμ hh ih.2
      exact ⟨(prior_volume.smooth_avg hh h₁ ⟨1, h₂⟩).continuous, avg_bound prior_volume hh h₂⟩
  induction j generalizing x with
  | zero => simpa only [Function.iterate_zero_apply, Nat.cast_zero, mul_zero, zero_mul] using
      sub_nonneg.mpr (hfg x)
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Nat.cast_succ,
      show 2 * ((j : ℝ) + 1) * h = 2 * j * h + h + h by ring]
    have hu := iter_test hμ hh hf j
    have hv := hg' j
    have h₁ := propagate hμ hh hu hv.1 ⟨1, hv.2⟩ (by positivity) ih
    exact propagate prior_volume hh (hu.avg hμ hh) (hμ.smooth_avg hh hv.1 ⟨1, hv.2⟩).continuous
      ⟨1, avg_bound hμ hh hv.2⟩ (by positivity) h₁ x

private theorem stationary (hμ : Prior μ) (hh : 0 < h) (hf : Continuous f)
    (hb : ∃ M, ∀ x, ‖f x‖ ≤ M) : (∫ x, step μ h f x ∂μ) = ∫ x, f x ∂μ := by
  have h1 : avg volume h (fun _ : E => 1) = fun _ => 1 := by
    funext x
    have := prior_volume.prob hh x
    simp [avg]
  have he := adjoint hμ hh hf hb (g := fun _ => 1) continuous_const ⟨1, by simp⟩
  simpa only [step, h1, mul_one] using he.symm

private theorem contract (hμ : Prior μ) (hh : 0 < h) (hf : Test f) (hc : 0 < c)
    (hp : IsSmoothPoincareBound μ (ENNReal.ofReal c)) :
    (1 + 2 * h / c) * Var[step μ h f; μ] ≤ Var[f; μ] := by
  let u := step μ h f
  let g := fun x => f x ^ 2
  have hu : Test u := (hf.avg hμ hh).avg prior_volume hh
  have hg : Continuous g := hf.1.continuous.pow 2
  have hb (x) : ‖g x‖ ≤ 1 := by
    unfold g
    rw [norm_pow]
    simpa using pow_le_pow_left₀ (norm_nonneg _) (hf.bound x) 2
  have ha := (hμ.smooth_avg hh hg ⟨1, hb⟩).continuous
  have hd := avg_bound hμ hh hb
  have hi : Integrable (step μ h g) μ := Integrable.of_bound
    (prior_volume.smooth_avg hh ha ⟨1, hd⟩).continuous.aestronglyMeasurable 1
    (ae_of_all _ (avg_bound prior_volume hh hd))
  have hx (x) : 2 * h * ‖fderiv ℝ u x‖ ^ 2 ≤ step μ h g x - u x ^ 2 := by
    simpa only [Function.iterate_one, Nat.cast_one, mul_one] using
      gradient_iterate hμ hh hf hg hb (fun _ => le_rfl) 1 x
  have he : (∫ x, 2 * h * ‖fderiv ℝ u x‖ ^ 2 ∂μ) ≤ ∫ x, step μ h g x - u x ^ 2 ∂μ :=
    integral_mono_of_nonneg (ae_of_all _ fun _ => by dsimp; positivity)
      (hi.sub (hu.memLp μ).integrable_sq) (ae_of_all _ hx)
  rw [integral_const_mul, integral_sub hi (hu.memLp μ).integrable_sq,
    stationary hμ hh hg ⟨1, hb⟩] at he
  have hl : 2 * h * (∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ) ≤ Var[f; μ] - Var[u; μ] := by
    rw [variance_eq_sub (hf.memLp μ), variance_eq_sub (hu.memLp μ),
      show (∫ x, u x ∂μ) = ∫ x, f x ∂μ from stationary hμ hh hf.1.continuous ⟨1, hf.bound⟩]
    simp only [Pi.pow_apply, sub_sub_sub_cancel_right]
    exact he
  change (1 + 2 * h / c) * Var[u; μ] ≤ Var[f; μ]
  field_simp
  linarith [mul_le_mul_of_nonneg_left (hu.poincare hc hp) hh.le,
    mul_le_mul_of_nonneg_left hl hc.le]

omit [IsProbabilityMeasure μ] in
private theorem integrate_loss {A B P Q : E → ℝ} {k : ℝ} (hi : Integrable A μ)
    (hj : Integrable B μ) (hp : Integrable P μ) (hq : Integrable Q μ)
    (H : ∀ x, A x - B x ≤ k * (P x + Q x) / 2) :
    (∫ x, A x ∂μ) - (∫ x, B x ∂μ) ≤ k * ((∫ x, P x ∂μ) + ∫ x, Q x ∂μ) / 2 := by
  rw [← integral_sub hi hj, ← integral_add hp hq, ← integral_const_mul, ← integral_div]
  exact integral_mono (hi.sub hj) (((hp.add hq).const_mul k).div_const 2) H

private theorem twice_integrate_loss (hh : 0 < h) {A B P Q : E → ℝ} {k : ℝ}
    (ha : Continuous A) (hb : Continuous B) (hp : Continuous P) (hq : Continuous Q)
    {a b p q : ℝ} (hA : ∀ x, ‖A x‖ ≤ a) (hB : ∀ x, ‖B x‖ ≤ b)
    (hP : ∀ x, ‖P x‖ ≤ p) (hQ : ∀ x, ‖Q x‖ ≤ q)
    (H : ∀ x, A x - B x ≤ k * (P x + Q x) / 2) :
    (∫ x, avg volume h A x ∂μ) - (∫ x, avg volume h B x ∂μ) ≤
      k * ((∫ x, avg volume h P x ∂μ) + ∫ x, avg volume h Q x ∂μ) / 2 := by
  have hi (u : E → ℝ) (hu : Continuous u) {M : ℝ} (hM : ∀ x, ‖u x‖ ≤ M) :
      Integrable (avg volume h u) μ := Integrable.of_bound
    (prior_volume.smooth_avg hh hu ⟨M, hM⟩).continuous.aestronglyMeasurable M
    (ae_of_all _ (avg_bound prior_volume hh hM))
  refine integrate_loss (hi _ ha hA) (hi _ hb hB) (hi _ hp hP) (hi _ hq hQ) fun x => ?_
  have := prior_volume.prob hh x
  exact integrate_loss (μ := posterior volume h x)
    (Integrable.of_bound ha.aestronglyMeasurable a (ae_of_all _ hA))
    (Integrable.of_bound hb.aestronglyMeasurable b (ae_of_all _ hB))
    (Integrable.of_bound hp.aestronglyMeasurable p (ae_of_all _ hP))
    (Integrable.of_bound hq.aestronglyMeasurable q (ae_of_all _ hQ)) H

omit [IsProbabilityMeasure μ] in
private theorem point_loss (hμ : Prior μ) (hh : 0 < h) (hf : Test f) (hg : Test g)
    {L : ℝ} (hb : ∀ x, ‖fderiv ℝ g x‖ ≤ L) (y : E) {w : ℝ} (hw : 0 < w) :
    avg μ h (fun x => f x * g x) y - avg μ h f y * avg μ h g y ≤
      h * L * (w + avg μ h (fun x => ‖fderiv ℝ f x‖ ^ 2) y * w⁻¹) / 2 := by
  let σ := posterior μ h y
  have hσ : IsProbabilityMeasure σ := hμ.prob hh y
  have hL : 0 ≤ L := (norm_nonneg _).trans (hb y)
  let d := avg μ h (fun x => ‖fderiv ℝ f x‖ ^ 2) y
  have hd : 0 ≤ d := integral_nonneg fun _ => sq_nonneg _
  have hu : Var[g; σ] ≤ h * L ^ 2 := by
    refine (hμ.avg_variance hh hg y).2.trans (mul_le_mul_of_nonneg_left ?_ hh.le)
    have hi : (∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂σ) ≤ ∫ _ : E, L ^ 2 ∂σ :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (integrable_const _)
        (ae_of_all _ fun x => pow_le_pow_left₀ (norm_nonneg _) (hb x) 2)
    simpa [avg] using hi
  have hv := (cov_sq_le (hf.memLp σ) (hg.memLp σ)).trans
    (mul_le_mul (hμ.avg_variance hh hf y).2 hu (variance_nonneg _ _) (mul_nonneg hh.le hd))
  have hyoung : √d ≤ (w + d * w⁻¹) / 2 := by
    field_simp
    nlinarith [sq_nonneg (w - √d), sq_sqrt hd]
  have ht : cov[f, g; σ] ≤ h * L * √d := by
    apply le_trans (le_abs_self _)
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow, sq_sqrt hd]
    exact hv.trans_eq (by unfold d; ring)
  rw [covariance_eq_sub (hf.memLp σ) (hg.memLp σ)] at ht
  exact ht.trans ((mul_le_mul_of_nonneg_left hyoung (mul_nonneg hh.le hL)).trans_eq (by ring))

private theorem step_loss (hμ : Prior μ) (hh : 0 < h) (hf : Test f) (hg : Test g)
    {L : ℝ} (hb : ∀ x, ‖fderiv ℝ g x‖ ≤ L) {w : E → ℝ} (hw : Continuous w)
    {a b : ℝ} (ha : 0 < a) (hw' : ∀ x, w x ∈ Icc a b) :
    cov[f, g; μ] - cov[f, step μ h g; μ] ≤ h * L *
      ((∫ x, avg volume h w x ∂μ) +
       (∫ x, ‖fderiv ℝ f x‖ ^ 2 * avg volume h (fun z => (w z)⁻¹) x ∂μ)) / 2 := by
  obtain ⟨M, hM⟩ := hf.2.2
  let d (x : E) := ‖fderiv ℝ f x‖ ^ 2
  have hd : Continuous d := (hf.1.continuous_fderiv one_ne_zero).norm.pow 2
  have hd' (x) : ‖d x‖ ≤ M ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hM _) 2
  have hwp (x) : 0 < w x := ha.trans_le (hw' x).1
  have hwi : Continuous (fun x => (w x)⁻¹) := hw.inv₀ (fun x => (hwp x).ne')
  have hwib (x) : ‖(w x)⁻¹‖ ≤ a⁻¹ := by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hwp x).le)]
    exact inv_anti₀ ha (hw' x).1
  have hfg : Continuous (fun x => f x * g x) := hf.1.continuous.mul hg.1.continuous
  have hfgb (x) : ‖f x * g x‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf.bound x)).trans (hg.bound x)
  have ht := hf.avg hμ hh
  have hu := hg.avg hμ hh
  have hv : Test (step μ h g) := hu.avg prior_volume hh
  rw [covariance_eq_sub (hf.memLp μ) (hg.memLp μ), covariance_eq_sub (hf.memLp μ) (hv.memLp μ)]
  simp only [Pi.mul_apply]
  rw [stationary hμ hh hg.1.continuous ⟨1, hg.bound⟩, sub_sub_sub_cancel_right,
    ← stationary hμ hh hfg ⟨1, hfgb⟩]
  change (∫ x, step μ h (fun z => f z * g z) x ∂μ) - (∫ x, f x * avg volume h (avg μ h g) x ∂μ) ≤
    h * L * ((∫ x, avg volume h w x ∂μ) + (∫ x, d x * avg volume h (fun z => (w z)⁻¹) x ∂μ)) / 2
  rw [adjoint hμ hh hf.1.continuous ⟨1, hf.bound⟩ hu.1.continuous ⟨1, hu.bound⟩,
    adjoint hμ hh hd ⟨M ^ 2, hd'⟩ hwi ⟨a⁻¹, hwib⟩]
  refine twice_integrate_loss hh (hμ.smooth_avg hh hfg ⟨1, hfgb⟩).continuous
    (ht.1.continuous.mul hu.1.continuous) hw ((hμ.smooth_avg hh hd ⟨M ^ 2, hd'⟩).continuous.mul hwi)
    (avg_bound hμ hh hfgb) (b := 1) ?_ (p := b) ?_ (q := M ^ 2 * a⁻¹) ?_
    (fun y => point_loss hμ hh hf hg hb y (hwp y))
  · intro x
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ht.bound x)).trans (hu.bound x)
  · intro x
    rw [Real.norm_of_nonneg (hwp x).le]
    exact (hw' x).2
  · intro x
    rw [norm_mul]
    exact mul_le_mul (avg_bound hμ hh hd' x) (hwib x) (norm_nonneg _) (sq_nonneg _)

private theorem half_loss (hμ : Prior μ) (hh : 0 < h) (hf : Test f) (hc : 0 < c)
    (hp : IsSmoothPoincareBound μ (ENNReal.ofReal c)) {k : ℕ} (ht : (k + k : ℕ) * h = c) :
    Var[f; μ] / 2 ≤ Var[f; μ] - cov[f, (step μ h)^[k + k] f; μ] := by
  let u (j : ℕ) := (step μ h)^[j] f
  let r := 1 + 2 * h / c
  have hr : 0 < r := by unfold r; positivity
  have hv (j) : r ^ j * Var[u j; μ] ≤ Var[f; μ] := by
    induction j with
    | zero => simp [u]
    | succ j ih =>
      rw [pow_succ, mul_assoc, show u (j + 1) = step μ h (u j) from
        Function.iterate_succ_apply' _ _ _]
      exact (mul_le_mul_of_nonneg_left (contract hμ hh (iter_test hμ hh hf j) hc hp)
        (pow_nonneg hr.le j)).trans ih
  have hk : 2 ≤ r ^ k := by
    refine le_trans ?_ (one_add_mul_le_pow (a := 2 * h / c)
      (by linarith [show 0 < 2 * h / c by positivity]) k)
    push_cast at ht
    field_simp
    linarith
  have hr' : 4 ≤ r ^ (k + k) := by rw [pow_add]; nlinarith
  have hv' := (mul_le_mul_of_nonneg_right hr' (variance_nonneg (u (k + k)) μ)).trans (hv _)
  have hcov := cov_sq_le (hf.memLp μ) ((iter_test hμ hh hf (k + k)).memLp μ)
  have h0 := variance_nonneg f μ
  have hs := mul_le_mul_of_nonneg_left hv' h0
  unfold u at hs
  suffices cov[f, (step μ h)^[k + k] f; μ] ≤ Var[f; μ] / 2 by linarith
  exact le_of_sq_le_sq (by linarith) (by positivity)

omit [IsProbabilityMeasure μ] in
private theorem slope_iterate (hμ : Prior μ) (hh : 0 < h) (hf : Test f) (j : ℕ) (x : E) :
    ‖fderiv ℝ ((step μ h)^[j + 1] f) x‖ ≤
      (√(((j : ℝ) + 1) * h / 2) - √((j : ℝ) * h / 2)) / h := by
  let d := ‖fderiv ℝ ((step μ h)^[j + 1] f) x‖
  let a := √(((j : ℝ) + 1) * h / 2)
  let b := √((j : ℝ) * h / 2)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 ≤ b := sqrt_nonneg _
  have ha' : a ^ 2 = ((j : ℝ) + 1) * h / 2 := sq_sqrt (by positivity)
  have hb' : b ^ 2 = (j : ℝ) * h / 2 := sq_sqrt (by positivity)
  have hx (z) : f z ^ 2 ≤ f z := by nlinarith [(hf.2.1 z).1, (hf.2.1 z).2]
  have hv := gradient_iterate hμ hh hf hf.1.continuous hf.bound hx (j + 1) x
  push_cast at hv
  have hsq : (4 * a * d) ^ 2 ≤ 1 ^ 2 := by
    rw [mul_pow, mul_pow, ha']
    unfold d
    linarith [sq_nonneg ((step μ h)^[j + 1] f x - 1 / 2)]
  have hl := le_of_sq_le_sq hsq zero_le_one
  have hba : b ≤ a := le_of_sq_le_sq (by linarith) ha.le
  have hd : 0 ≤ d := norm_nonneg _
  have hu : d * (a + b) ≤ 1 / 2 := by nlinarith [mul_le_mul_of_nonneg_left hba hd]
  change d ≤ (a - b) / h
  rw [le_div_iff₀ hh]
  apply le_of_mul_le_mul_right _ (add_pos_of_pos_of_nonneg ha hb)
  linarith [mul_le_mul_of_nonneg_right hu hh.le]

private theorem many_steps (hμ : Prior μ) (hh : 0 < h) (hf : Test f) (hc : 0 < c)
    (hp : IsSmoothPoincareBound μ (ENNReal.ofReal c)) {k : ℕ} (hk : 0 < k)
    (ht : (k + k : ℕ) * h = c) {L : ℝ} (hb : ∀ x, ‖fderiv ℝ f x‖ ≤ L)
    {w : E → ℝ} (hw : Continuous w) {a b : ℝ} (ha : 0 < a) (hw' : ∀ x, w x ∈ Icc a b) :
    Var[f; μ] / 2 ≤ (h * L + √(c / 2)) *
      ((∫ x, avg volume h w x ∂μ) +
       (∫ x, ‖fderiv ℝ f x‖ ^ 2 * avg volume h (fun z => (w z)⁻¹) x ∂μ)) / 2 := by
  let D := (∫ x, avg volume h w x ∂μ) +
    (∫ x, ‖fderiv ℝ f x‖ ^ 2 * avg volume h (fun z => (w z)⁻¹) x ∂μ)
  have hw₀ (x) := ha.le.trans (hw' x).1
  have hD : 0 ≤ D := add_nonneg (integral_nonneg fun _ => integral_nonneg hw₀)
    (integral_nonneg fun _ => mul_nonneg (sq_nonneg _)
      (integral_nonneg fun z => inv_nonneg.mpr (hw₀ z)))
  have hr (j : ℕ) : Var[f; μ] - cov[f, (step μ h)^[j + 1] f; μ] ≤
      (h * L + √((j : ℝ) * h / 2)) * D / 2 := by
    induction j with
    | zero =>
      have h₀ := step_loss hμ hh hf hf hb hw ha hw'
      rw [covariance_self hf.1.continuous.measurable.aemeasurable] at h₀
      simpa only [D, zero_add, Function.iterate_one, Nat.cast_zero, zero_mul, zero_div,
        sqrt_zero, add_zero] using h₀
    | succ j ih =>
      have h₁ := step_loss hμ hh hf (iter_test hμ hh hf (j + 1))
        (slope_iterate hμ hh hf j) hw ha hw'
      rw [mul_div_cancel₀ _ hh.ne'] at h₁
      rw [Function.iterate_succ_apply']
      push_cast
      unfold D at ih ⊢
      linarith
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show k + k ≠ 0 by omega)
  refine (half_loss hμ hh hf hc hp ht).trans ?_
  rw [hj]
  refine (hr j).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (sqrt_le_sqrt ?_)) hD) (by norm_num))
  rw [hj, Nat.cast_succ] at ht
  linarith

private theorem weighted_limit (hf : Continuous f) (hg : Continuous g) {A B : ℝ}
    (hA : ∀ x, ‖f x‖ ≤ A) (hB : ∀ x, ‖g x‖ ≤ B) :
    Tendsto (fun h => ∫ x, f x * avg volume h g x ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x, f x * g x ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => A * B) ?_ ?_
    (integrable_const _) (ae_of_all _ fun x => (tendsto_gaussian_avg hg ⟨B, hB⟩ x).const_mul (f x))
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have hc := (prior_volume.smooth_avg (show 0 < h from hh) hg ⟨B, hB⟩).continuous
    exact (hf.mul hc).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact ae_of_all _ fun x => by
      rw [norm_mul]
      exact mul_le_mul (hA x) (avg_bound prior_volume (show 0 < h from hh) hB x)
        (norm_nonneg _) ((norm_nonneg (f x)).trans (hA x))

private theorem weighted_loss (hμ : Prior μ) (hf : Test f) (hc : 0 < c)
    (hp : IsSmoothPoincareBound μ (ENNReal.ofReal c)) {w : E → ℝ} (hw : Continuous w)
    {a b : ℝ} (ha : 0 < a) (hw' : ∀ x, w x ∈ Icc a b) :
    Var[f; μ] / 2 ≤ √(c / 2) * ((∫ x, w x ∂μ) +
      ∫ x, ‖fderiv ℝ f x‖ ^ 2 * (w x)⁻¹ ∂μ) / 2 := by
  obtain ⟨L, hL⟩ := hf.2.2
  have hwp (x) : 0 < w x := ha.trans_le (hw' x).1
  have hwb (x) : ‖w x‖ ≤ b := by rw [Real.norm_of_nonneg (hwp x).le]; exact (hw' x).2
  have ht := weighted_limit (μ := μ) (f := fun _ => 1) continuous_const hw
    (A := 1) (by simp) hwb
  simp only [one_mul] at ht
  have hb (x) : ‖‖fderiv ℝ f x‖ ^ 2‖ ≤ L ^ 2 := by
    rw [norm_pow, norm_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (hL x) 2
  have he := weighted_limit (μ := μ) (f := fun x => ‖fderiv ℝ f x‖ ^ 2)
    (g := fun x => (w x)⁻¹) ((hf.1.continuous_fderiv one_ne_zero).norm.pow 2)
    (hw.inv₀ fun x => (hwp x).ne') hb (B := a⁻¹) fun x => by
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (hwp x).le)]
      exact inv_anti₀ ha (hw' x).1
  let r (k : ℕ) := c / ((k + k : ℕ) : ℝ)
  have hr : Tendsto r atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun k => Nat.le_add_right k k)
        tendsto_id)), ?_⟩
    filter_upwards [eventually_gt_atTop 0] with k hk
    change 0 < r k
    unfold r; positivity
  have ht' : Tendsto (fun k => r k * L + √(c / 2)) atTop (𝓝 (√(c / 2))) := by
    simpa only [zero_mul, zero_add] using
      ((tendsto_nhdsWithin_iff.mp hr).1.mul_const L).add_const (√(c / 2))
  refine ge_of_tendsto ((ht'.mul ((ht.add he).comp hr)).div_const 2) ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hpos : 0 < r k := by unfold r; positivity
  exact many_steps hμ hpos hf hc hp hk (mul_div_cancel₀ _ (by positivity)) hL hw ha hw'

/-- If a probability measure with log-concave density has smooth Poincaré bound `c > 0`,
the variance of a C¹ unit-interval-valued function with bounded derivative is at most
`√(2c)` times the mean derivative norm. -/
public theorem variance_le_gradient (hμ : Prior μ) (hf : Test f) (hc : 0 < c)
    (hp : IsSmoothPoincareBound μ (ENNReal.ofReal c)) :
    Var[f; μ] / 2 ≤ √(c / 2) * ∫ x, ‖fderiv ℝ f x‖ ∂μ := by
  obtain ⟨L, hL⟩ := hf.2.2
  let d (x : E) := ‖fderiv ℝ f x‖
  have hd : Continuous d := (hf.1.continuous_fderiv one_ne_zero).norm
  have hi : Integrable d μ := Integrable.of_bound hd.aestronglyMeasurable L
    (ae_of_all _ fun x => by unfold d; rw [norm_norm]; exact hL x)
  have ht : Tendsto (fun a : ℝ => √(c / 2) * ((∫ x, d x ∂μ) + a)) (𝓝[>] 0)
      (𝓝 (√(c / 2) * ∫ x, d x ∂μ)) := by
    have hu : Continuous (fun a : ℝ => √(c / 2) * ((∫ x, d x ∂μ) + a)) := by fun_prop
    simpa using (hu.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha' : 0 < a := ha
  have hwa (x) : d x + a ∈ Icc a (L + a) :=
    ⟨le_add_of_nonneg_left (norm_nonneg _), add_le_add_left (hL x) a⟩
  have h := weighted_loss hμ hf hc hp (w := fun x => d x + a) (hd.add continuous_const) ha' hwa
  have hx : (∫ x, ‖fderiv ℝ f x‖ ^ 2 * (d x + a)⁻¹ ∂μ) ≤ ∫ x, d x ∂μ := by
    refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) hi (ae_of_all _ fun x => ?_)
    · change 0 ≤ d x ^ 2 * (d x + a)⁻¹
      have : 0 ≤ d x := norm_nonneg _
      positivity
    · change d x ^ 2 * (d x + a)⁻¹ ≤ d x
      have hx : 0 ≤ d x := norm_nonneg _
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      nlinarith
  rw [integral_add hi (integrable_const _), integral_const, probReal_univ, one_smul] at h
  linarith [mul_le_mul_of_nonneg_left hx (sqrt_nonneg (c / 2)),
    mul_nonneg (sqrt_nonneg (c / 2)) ha'.le]

end MathlibExt.Probability.KLS.Reverse
