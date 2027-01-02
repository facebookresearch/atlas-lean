/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.OperatorTheory.AlmostMathieu.Reducibility

/-!
# The spectrum of the almost Mathieu operator has no isolated points

Spectral projections of isolated points of the spectrum of a selfadjoint operator, simplicity of
the eigenvalues of discrete Schrödinger operators, and the absence of isolated points in the
spectrum of the almost Mathieu operator with irrational frequency.
-/

@[expose] public section

open Filter Topology Complex Set

namespace MathlibExt.Analysis.OperatorTheory.AlmostMathieu

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/- The spectral projection of an isolated point of the spectrum and the reduced resolvent. -/
private theorem exists_spectral_projection {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) {e r : ℝ}
    (hr : 0 < r) (hgap : ∀ s : ℝ, (s : ℂ) ∈ spectrum ℂ A → |s - e| < r → s = e) :
    ∃ P Q : E →L[ℂ] E, (∀ u, A (P u) = (e : ℂ) • P u) ∧
      (∀ u, Q (A u - (e : ℂ) • u) = u - P u) ∧ ∀ u, A (Q u) - (e : ℂ) • Q u = u - P u := by
  classical
  set f : ℝ → ℝ := fun t ↦ if t = e then 1 else 0 with hf
  set g : ℝ → ℝ := fun t ↦ if t = e then 0 else (t - e)⁻¹ with hg
  have hgap' : ∀ s ∈ spectrum ℝ A, |s - e| < r → s = e := fun s hs h ↦
    hgap s ((spectrum.algebraMap_mem_iff ℂ).mpr hs) h
  have hnear : ∀ (F : ℝ → ℝ), ContinuousWithinAt F (spectrum ℝ A) e := by
    intro F
    refine (continuousWithinAt_const (b := F e)).congr_of_eventuallyEq ?_ rfl
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds e hr)] with s hs h
    rw [hgap' s hs (by rwa [Metric.mem_ball, Real.dist_eq] at h)]
  have hfc : ContinuousOn f (spectrum ℝ A) := by
    intro t _
    by_cases ht : t = e
    · rw [ht]; exact hnear f
    · refine ((continuousAt_const (y := (0 : ℝ))).congr ?_).continuousWithinAt
      filter_upwards [isOpen_ne.mem_nhds ht] with s hs
      simp only [hf]
      rw [ite_eq_right hs]
  have hgc : ContinuousOn g (spectrum ℝ A) := by
    intro t _
    by_cases ht : t = e
    · rw [ht]; exact hnear g
    · have h1 : ContinuousAt (fun s : ℝ ↦ (s - e)⁻¹) t :=
        (continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr ht)
      refine (h1.congr ?_).continuousWithinAt
      filter_upwards [isOpen_ne.mem_nhds ht] with s hs
      simp only [hg]
      rw [ite_eq_right hs]
  have hlin : cfc (fun t : ℝ ↦ t - e) A = A - algebraMap ℝ (E →L[ℂ] E) e := by
    rw [cfc_sub (fun t : ℝ ↦ t) (fun _ ↦ e) A, cfc_id' ℝ A, cfc_const e A]
  have halg : ∀ u : E, (algebraMap ℝ (E →L[ℂ] E) e) u = (e : ℂ) • u := by
    intro u
    rw [Algebra.algebraMap_eq_smul_one]
    simp
  have hc1 : ContinuousOn (fun t : ℝ ↦ t - e) (spectrum ℝ A) := by fun_prop
  have e1 : (A - algebraMap ℝ (E →L[ℂ] E) e) * cfc f A = 0 := by
    rw [← hlin, ← cfc_mul _ f A hc1 hfc]
    have : (fun t : ℝ ↦ (t - e) * f t) = fun _ ↦ 0 := by
      funext t
      by_cases ht : t = e <;> simp [hf, ht]
    rw [this, cfc_const_zero]
  have hone : cfc (fun t : ℝ ↦ 1 - f t) A = 1 - cfc f A := by
    rw [cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) f A continuousOn_const hfc, cfc_const_one ℝ A]
  have hprod : (fun t : ℝ ↦ (t - e) * g t) = fun t ↦ 1 - f t := by
    funext t
    by_cases ht : t = e
    · simp [hf, hg, ht]
    · simp [hf, hg, ht, sub_ne_zero.mpr ht]
  have e2 : (A - algebraMap ℝ (E →L[ℂ] E) e) * cfc g A = 1 - cfc f A := by
    rw [← hlin, ← cfc_mul _ g A hc1 hgc, hprod, hone]
  have e3 : cfc g A * (A - algebraMap ℝ (E →L[ℂ] E) e) = 1 - cfc f A := by
    rw [← hlin, ← cfc_mul g _ A hgc hc1]
    have : (fun t : ℝ ↦ g t * (t - e)) = fun t ↦ 1 - f t := by
      rw [← hprod]; funext t; ring
    rw [this, hone]
  refine ⟨cfc f A, cfc g A, fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_⟩
  · have h1 := congrArg (fun T : E →L[ℂ] E ↦ T u) e1
    simp only [mul_apply_eq_comp, sub_apply, halg,
      zero_apply] at h1
    exact sub_eq_zero.mp h1
  · have h1 := congrArg (fun T : E →L[ℂ] E ↦ T u) e3
    simp only [mul_apply_eq_comp, sub_apply, halg,
      one_apply_eq_self] at h1
    exact h1
  · have h1 := congrArg (fun T : E →L[ℂ] E ↦ T u) e2
    simp only [mul_apply_eq_comp, sub_apply, halg,
      one_apply_eq_self] at h1
    exact h1

omit [CompleteSpace E] in
/- An isolated point of the spectrum is an eigenvalue. -/
private theorem exists_projection_ne_zero {A P Q : E →L[ℂ] E} {e : ℝ} (he : (e : ℂ) ∈ spectrum ℂ A)
    (h2 : ∀ u, Q (A u - (e : ℂ) • u) = u - P u) (h3 : ∀ u, A (Q u) - (e : ℂ) • Q u = u - P u) :
    ∃ u, P u ≠ 0 := by
  by_contra hcon
  push Not at hcon
  rw [spectrum.mem_iff] at he
  apply he
  have halg : ∀ u : E, (algebraMap ℂ (E →L[ℂ] E) e) u = (e : ℂ) • u := by
    intro u
    rw [Algebra.algebraMap_eq_smul_one]
    simp
  refine isUnit_iff_exists.mpr ⟨-Q, ?_, ?_⟩
  · ext u
    have h4 := h3 u
    rw [hcon u, sub_zero] at h4
    simp only [mul_apply_eq_comp, sub_apply, halg,
      one_apply_eq_self, neg_apply, map_neg]
    rw [neg_sub]
    exact h4
  · ext u
    have h4 := h2 u
    rw [hcon u, sub_zero] at h4
    simp only [mul_apply_eq_comp, sub_apply, halg,
      one_apply_eq_self, neg_apply]
    rw [← map_neg, neg_sub]
    exact h4

end Abstract

/-- The squares `‖u (n + q)‖ ^ 2`, `n ∈ ℤ`, of the moduli of the terms of a translate of `u ∈ ℓ²(ℤ)`
are summable. -/
theorem summable_shift (u : L2Z) (q : ℤ) : Summable fun n : ℤ ↦ ‖u (n + q)‖ ^ 2 :=
  (Equiv.addRight q).summable_iff.mpr (summable_norm_sq u)

/-- The translate `n ↦ u (n + q)` of an element `u` of `ℓ²(ℤ)`. -/
noncomputable def shiftL2 (q : ℤ) (u : L2Z) : L2Z := mkL2Z (fun n ↦ u (n + q)) (summable_shift u q)

private theorem shiftL2_apply (q : ℤ) (u : L2Z) (n : ℤ) : shiftL2 q u n = u (n + q) :=
  mkL2Z_apply _ _ _

private theorem norm_shiftL2 (q : ℤ) (u : L2Z) : ‖shiftL2 q u‖ = ‖u‖ := by
  have h1 := hasSum_norm_sq (shiftL2 q u)
  have h2 := (Equiv.addRight q).hasSum_iff.mpr (hasSum_norm_sq u)
  have h3 : (fun n ↦ ‖shiftL2 q u n‖ ^ 2) = (fun n ↦ ‖u n‖ ^ 2) ∘ Equiv.addRight q := by
    funext n
    simp [shiftL2_apply]
  rw [h3] at h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (h1.unique h2)

private theorem tendsto_apply_cofinite (u : L2Z) : Tendsto (fun n ↦ u n) cofinite (𝓝 0) := by
  have h1 := (summable_norm_sq u).tendsto_cofinite_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h2 := h1.sqrt
  simpa using h2

/-- Eigenspaces of a discrete Schrödinger operator with bounded real potential are at most
one-dimensional: if `u ≠ 0` and `w` are in `ℓ²(ℤ)` with `H u = e u` and `H w = e w`, then `w` is a
multiple of `u`. -/
theorem exists_smul_eq_of_eigen {V : ℤ → ℝ} {B : ℝ} (hB : ∀ n, |V n| ≤ B) {e : ℂ} {u w : L2Z}
    (hu : schrOp V u = e • u) (hw : schrOp V w = e • w) (hne : u ≠ 0) : ∃ s : ℂ, w = s • u := by
  have hrec : ∀ f : L2Z, schrOp V f = e • f →
      ∀ n : ℤ, f (n - 1) + f (n + 1) + ((V n : ℂ) - e) * f n = 0 := by
    intro f hf n
    have h1 := congrArg (fun g : L2Z ↦ g n) hf
    simp only [schrOp_apply hB] at h1
    have h2 : (e • f : L2Z) n = e * f n := rfl
    rw [h2] at h1
    linear_combination h1
  have hne' : ∃ n, u n ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hne
    ext n
    exact hcon n
  obtain ⟨s, hs⟩ := exists_eq_mul_of_recurrence (A := fun n ↦ u n) (B := fun n ↦ w n)
    (hrec u hu) (hrec w hw) (tendsto_apply_cofinite u) (tendsto_apply_cofinite w) hne'
  refine ⟨s, ?_⟩
  ext n
  exact hs n

private theorem abs_amoV_sub_le (lam a b : ℝ) :
    |amoV lam a - amoV lam b| ≤ 4 * Real.pi * |lam| * |a - b| := by
  have h2 : amoV lam a - amoV lam b =
      2 * lam * (Real.cos (2 * Real.pi * a) - Real.cos (2 * Real.pi * b)) := by
    rw [amoV, amoV]; ring
  have h3 : |Real.cos (2 * Real.pi * a) - Real.cos (2 * Real.pi * b)| ≤ 2 * Real.pi * |a - b| := by
    refine (Real.abs_cos_sub_cos_le _ _).trans (le_of_eq ?_)
    rw [← mul_sub, abs_mul, abs_of_pos Real.two_pi_pos]
  rw [h2, abs_mul, abs_mul, abs_two]
  calc 2 * |lam| * |Real.cos (2 * Real.pi * a) - Real.cos (2 * Real.pi * b)|
      ≤ 2 * |lam| * (2 * Real.pi * |a - b|) := by gcongr
    _ = _ := by ring

/-- The potential `n ↦ 2 λ cos (2 π (θ + n α))` of the almost Mathieu operator. -/
noncomputable def amoPot (lam α θ : ℝ) : ℤ → ℝ := fun n ↦ amoV lam (θ + n * α)

/-- The potential of the almost Mathieu operator with coupling `λ` has absolute value at most
`2 |λ|`. -/
theorem abs_amoPot_le (lam α θ : ℝ) (n : ℤ) : |amoPot lam α θ n| ≤ 2 * |lam| := abs_amoV_le _ _

/- Translates of an eigenvector along return times are approximate eigenvectors. -/
private theorem norm_schrOp_shift_sub_le {lam α θ e : ℝ} {u : L2Z}
    (hu : schrOp (amoPot lam α θ) u = (e : ℂ) • u) {p q : ℤ} {δ : ℝ} (hδ : |(q : ℝ) * α - p| ≤ δ) :
    ‖schrOp (amoPot lam α θ) (shiftL2 q u) - (e : ℂ) • shiftL2 q u‖ ≤
      4 * Real.pi * |lam| * δ * ‖u‖ := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hδ
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, ← norm_shiftL2 q u]
  refine norm_sq_mono fun n ↦ ?_
  have h1 : (schrOp (amoPot lam α θ) (shiftL2 q u) - (e : ℂ) • shiftL2 q u : L2Z) n =
      ((amoPot lam α θ n - amoPot lam α θ (n + q) : ℝ) : ℂ) * shiftL2 q u n := by
    have h2 := congrArg (fun g : L2Z ↦ g (n + q)) hu
    simp only [schrOp_apply (abs_amoPot_le lam α θ)] at h2
    have h3 : ((e : ℂ) • u : L2Z) (n + q) = e * u (n + q) := rfl
    have h4 : (schrOp (amoPot lam α θ) (shiftL2 q u) - (e : ℂ) • shiftL2 q u : L2Z) n =
        schrOp (amoPot lam α θ) (shiftL2 q u) n - e * shiftL2 q u n := rfl
    rw [h3] at h2
    rw [h4, schrOp_apply (abs_amoPot_le lam α θ), shiftL2_apply, shiftL2_apply, shiftL2_apply,
      show n + 1 + q = n + q + 1 by ring, show n - 1 + q = n + q - 1 by ring]
    push_cast
    linear_combination h2
  rw [h1, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
  gcongr
  have h5 : amoPot lam α θ (n + q) = amoV lam (θ + n * α + (q * α - p)) := by
    have h6 : θ + ((n + q : ℤ) : ℝ) * α = θ + n * α + (q * α - p) + p := by push_cast; ring
    have h7 : Function.Periodic (amoV lam) 1 := amoV_add_one lam
    have h8 := h7.int_mul p (θ + n * α + (q * α - p))
    rw [mul_one] at h8
    rw [amoPot, h6, h8]
  rw [h5, amoPot]
  refine (abs_amoV_sub_le lam _ _).trans ?_
  rw [show θ + n * α - (θ + n * α + (q * α - p)) = -(q * α - p) by ring, abs_neg]
  gcongr

/-- **No isolated points.** Let `α` be irrational and let the real number `e` be in the spectrum of
the almost Mathieu operator with frequency `α`, coupling `λ` and phase `θ`. For no `r > 0` is `e`
the only real point `s` of this spectrum with `|s - e| < r`. -/
theorem not_isolated {lam α θ e : ℝ} (hα : Irrational α)
    (he : (e : ℂ) ∈ spectrum ℂ (schrOp (amoPot lam α θ))) {r : ℝ} (hr : 0 < r)
    (hgap : ∀ s : ℝ, (s : ℂ) ∈ spectrum ℂ (schrOp (amoPot lam α θ)) → |s - e| < r → s = e) :
    False := by
  have hsa := isSelfAdjoint_schrOp (abs_amoPot_le lam α θ)
  obtain ⟨P, Q, h1, h2, h3⟩ := exists_spectral_projection hsa hr hgap
  obtain ⟨w, hw⟩ := exists_projection_ne_zero he h2 h3
  set u : L2Z := P w with hu
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hw
  have hue : schrOp (amoPot lam α θ) u = (e : ℂ) • u := h1 w
  obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hw
    ext n
    exact hcon n
  have hjn : 0 < ‖u j‖ := norm_pos_iff.mpr hj
  set D : ℝ := ‖Q‖ * (4 * Real.pi * |lam|) with hD
  have hD0 : 0 ≤ D := by positivity
  -- a large return time
  have hev : ∀ᶠ q : ℕ in atTop, ‖u (j + (q : ℤ))‖ < ‖u j‖ / 8 ∧ D / q ≤ 1 / 2 ∧
      D / q * ‖u‖ ≤ ‖u j‖ / 8 := by
    have t1 : Tendsto (fun q : ℕ ↦ j + (q : ℤ)) atTop cofinite := by
      rw [← Nat.cofinite_eq_atTop]
      refine Function.Injective.tendsto_cofinite fun a b hab ↦ ?_
      omega
    have t2 := ((tendsto_apply_cofinite u).comp t1).norm
    rw [norm_zero] at t2
    have t3 : Tendsto (fun q : ℕ ↦ D / (q : ℝ)) atTop (𝓝 0) :=
      tendsto_natCast_atTop_atTop.const_div_atTop D
    have t4 : Tendsto (fun q : ℕ ↦ D / (q : ℝ) * ‖u‖) atTop (𝓝 0) := by
      simpa using t3.mul_const ‖u‖
    filter_upwards [t2.eventually (gt_mem_nhds (show 0 < ‖u j‖ / 8 by positivity)),
      t3.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
      t4.eventually (ge_mem_nhds (show 0 < ‖u j‖ / 8 by positivity))] with q a1 a2 a3
    exact ⟨a1, a2, a3⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  obtain ⟨p, q, hNq, hq0, -, hpq⟩ := exists_coprime_approx hα N
  obtain ⟨b1, b2, b3⟩ := hN q hNq
  have hqpos : (0 : ℝ) < q := by positivity
  have hδ : |((q : ℤ) : ℝ) * α - p| ≤ 1 / q := by
    rw [Int.cast_natCast, show (q : ℝ) * α - p = q * (α - p / q) by field_simp, abs_mul,
      abs_of_pos hqpos]
    calc (q : ℝ) * |α - p / q| ≤ q * (1 / (q : ℝ) ^ 2) := by gcongr
      _ = 1 / q := by field_simp
  have h4 := norm_schrOp_shift_sub_le hue hδ
  set y : L2Z := shiftL2 (q : ℤ) u with hy
  have h5 : ‖y - P y‖ ≤ D / q * ‖u‖ := by
    rw [← h2 y]
    calc _ ≤ ‖Q‖ * ‖schrOp (amoPot lam α θ) y - (e : ℂ) • y‖ := Q.le_opNorm _
      _ ≤ ‖Q‖ * (4 * Real.pi * |lam| * (1 / q) * ‖u‖) := by gcongr
      _ = _ := by rw [hD]; ring
  obtain ⟨s, hs⟩ := exists_smul_eq_of_eigen (abs_amoPot_le lam α θ) hue (h1 y) hw
  rw [hs] at h5
  have h6 : 1 / 2 ≤ ‖s‖ := by
    have h7 : ‖u‖ ≤ ‖s‖ * ‖u‖ + D / q * ‖u‖ := by
      calc ‖u‖ = ‖y‖ := (norm_shiftL2 _ _).symm
        _ = ‖s • u + (y - s • u)‖ := by rw [add_sub_cancel]
        _ ≤ ‖s • u‖ + ‖y - s • u‖ := norm_add_le _ _
        _ ≤ _ := by rw [norm_smul]; gcongr
    have h8 : 1 ≤ ‖s‖ + D / q := by
      have : 1 * ‖u‖ ≤ (‖s‖ + D / q) * ‖u‖ := by linarith
      exact le_of_mul_le_mul_right this hun
    linarith
  have h7 : ‖s * u j‖ ≤ ‖u (j + (q : ℤ))‖ + D / q * ‖u‖ := by
    have h8 := (norm_apply_le (y - s • u) j).trans h5
    have h9 : (y - s • u : L2Z) j = u (j + (q : ℤ)) - s * u j := by
      have : (y - s • u : L2Z) j = y j - s * u j := rfl
      rw [this, hy, shiftL2_apply]
    rw [h9] at h8
    have h10 := norm_sub_norm_le (s * u j) (u (j + (q : ℤ)))
    rw [norm_sub_rev] at h10
    linarith
  rw [norm_mul] at h7
  have h8 : 1 / 2 * ‖u j‖ ≤ ‖s‖ * ‖u j‖ := by gcongr
  linarith

end MathlibExt.Analysis.OperatorTheory.AlmostMathieu
