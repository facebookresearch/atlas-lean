/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib

/-!
# Gluing bounded holomorphic functions across the real axis

A family of bounded functions which are holomorphic off the real axis, and whose jump across the
real axis tends to zero in mean, extends holomorphically across the real axis.
-/

@[expose] public section

open Filter Topology Complex Set MeasureTheory Metric
open scoped Interval

namespace MathlibExt.Analysis.OperatorTheory.AlmostMathieu

private theorem intervalIntegrable_of_continuousOn_diff_zero {f : ℝ → ℂ} {a b M : ℝ}
    (hf : ContinuousOn f (uIcc a b \ {0})) (hb : ∀ t ∈ uIcc a b, t ≠ 0 → ‖f t‖ ≤ M) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  have hae : (uIcc a b \ {0} : Set ℝ) =ᵐ[volume] uIcc a b :=
    sdiff_null_ae_eq_self (measure_singleton 0)
  have hm : MeasurableSet (uIcc a b \ {0} : Set ℝ) :=
    measurableSet_uIcc.diff (measurableSet_singleton 0)
  have h1 : IntegrableOn f (uIcc a b) := by
    rw [← integrableOn_congr_set_ae hae]
    have : IsFiniteMeasure (volume.restrict (uIcc a b \ {0} : Set ℝ)) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono sdiff_subset).trans_lt isCompact_uIcc.measure_lt_top⟩
    refine Integrable.of_bound (hf.aestronglyMeasurable hm) M ?_
    filter_upwards [ae_restrict_mem hm] with t ht
    exact hb t ht.1 ht.2
  exact h1.mono_set uIoc_subset_uIcc

section CauchyType

variable {c : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {a b M δ : ℝ} {Z : Set ℂ}

/- Continuity of integrals of Cauchy type with a bounded density depending on a parameter. -/
private theorem continuousOn_cauchyType (hγ : Continuous γ)
    (hct : ∀ x, ContinuousOn (c x) (uIcc a b \ {0}))
    (hcx : ∀ t ∈ uIcc a b, t ≠ 0 → Continuous fun x ↦ c x t)
    (hcb : ∀ x, ∀ t ∈ uIcc a b, t ≠ 0 → ‖c x t‖ ≤ M) (hδ : 0 < δ) (hZ : IsOpen Z)
    (hγZ : ∀ t ∈ uIcc a b, ∀ z ∈ Z, δ ≤ ‖γ t - z‖) :
    ContinuousOn (fun p : ℝ × ℂ ↦ ∫ t in a..b, c p.1 t / (γ t - p.2)) (univ ×ˢ Z) := by
  have hne : ∀ t ∈ uIcc a b, ∀ z ∈ Z, γ t - z ≠ 0 := fun t ht z hz h0 ↦ by
    have := hγZ t ht z hz
    rw [h0, norm_zero] at this
    linarith
  have h0ae : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
    have : volume ({0} : Set ℝ) = 0 := measure_singleton 0
    exact compl_mem_ae_iff.mpr this
  rintro ⟨x₀, z₀⟩ ⟨-, hz₀⟩
  apply ContinuousAt.continuousWithinAt
  have hnhds : (univ : Set ℝ) ×ˢ Z ∈ 𝓝 ((x₀, z₀) : ℝ × ℂ) :=
    (isOpen_univ.prod hZ).mem_nhds ⟨mem_univ _, hz₀⟩
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ M / δ) ?_ ?_ ?_ ?_
  · filter_upwards [hnhds] with p hp
    have h1 : ContinuousOn (fun t ↦ c p.1 t / (γ t - p.2)) (uIcc a b \ {0}) :=
      (hct p.1).div (hγ.continuousOn.sub continuousOn_const) fun t ht ↦ hne t ht.1 p.2 hp.2
    have h2 := intervalIntegrable_of_continuousOn_diff_zero (M := M / δ) h1 ?_
    · exact (intervalIntegrable_iff.mp h2).aestronglyMeasurable
    · intro t ht ht0
      rw [norm_div]
      have hM : 0 ≤ M := (norm_nonneg _).trans (hcb p.1 t ht ht0)
      exact div_le_div₀ hM (hcb p.1 t ht ht0) hδ (hγZ t ht p.2 hp.2)
  · filter_upwards [hnhds] with p hp
    filter_upwards [h0ae] with t ht0 ht
    have ht' := uIoc_subset_uIcc ht
    rw [norm_div]
    have hM : 0 ≤ M := (norm_nonneg _).trans (hcb p.1 t ht' ht0)
    exact div_le_div₀ hM (hcb p.1 t ht' ht0) hδ (hγZ t ht' p.2 hp.2)
  · exact intervalIntegrable_const
  · filter_upwards [h0ae] with t ht0 ht
    have ht' := uIoc_subset_uIcc ht
    have h1 : ContinuousAt (fun p : ℝ × ℂ ↦ c p.1 t) (x₀, z₀) :=
      ((hcx t ht' ht0).comp continuous_fst).continuousAt
    exact h1.div (by fun_prop) (hne t ht' z₀ hz₀)

/- Holomorphy of integrals of Cauchy type with a bounded density. -/
private theorem differentiableOn_cauchyType {c : ℝ → ℂ} (hγ : Continuous γ)
    (hct : ContinuousOn c (uIcc a b \ {0}))
    (hcb : ∀ t ∈ uIcc a b, t ≠ 0 → ‖c t‖ ≤ M) (hδ : 0 < δ) (hZ : IsOpen Z)
    (hγZ : ∀ t ∈ uIcc a b, ∀ z ∈ Z, δ ≤ ‖γ t - z‖) :
    DifferentiableOn ℂ (fun z ↦ ∫ t in a..b, c t / (γ t - z)) Z := by
  have hne : ∀ t ∈ uIcc a b, ∀ z ∈ Z, γ t - z ≠ 0 := fun t ht z hz h0 ↦ by
    have := hγZ t ht z hz
    rw [h0, norm_zero] at this
    linarith
  have h0ae : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
    have : volume ({0} : Set ℝ) = 0 := measure_singleton 0
    exact compl_mem_ae_iff.mpr this
  have hint : ∀ n : ℕ, ∀ z ∈ Z, IntervalIntegrable (fun t ↦ c t / (γ t - z) ^ n) volume a b := by
    intro n z hz
    refine intervalIntegrable_of_continuousOn_diff_zero (M := M / δ ^ n) ?_ ?_
    · exact hct.div ((hγ.continuousOn.sub continuousOn_const).pow n)
        fun t ht ↦ pow_ne_zero n (hne t ht.1 z hz)
    · intro t ht ht0
      rw [norm_div, norm_pow]
      have hM : 0 ≤ M := (norm_nonneg _).trans (hcb t ht ht0)
      exact div_le_div₀ hM (hcb t ht ht0) (by positivity)
        (pow_le_pow_left₀ hδ.le (hγZ t ht z hz) n)
  intro z₀ hz₀
  apply DifferentiableAt.differentiableWithinAt
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun z t ↦ c t / (γ t - z) ^ 2) (bound := fun _ ↦ M / δ ^ 2) (s := Z)
    (hZ.mem_nhds hz₀) ?_ ?_ ?_ ?_ ?_ ?_).2.differentiableAt
  · filter_upwards [hZ.mem_nhds hz₀] with z hz
    simpa using (intervalIntegrable_iff.mp (hint 1 z hz)).aestronglyMeasurable
  · simpa using hint 1 z₀ hz₀
  · exact (intervalIntegrable_iff.mp (hint 2 z₀ hz₀)).aestronglyMeasurable
  · filter_upwards [h0ae] with t ht0 ht z hz
    have ht' := uIoc_subset_uIcc ht
    rw [norm_div, norm_pow]
    have hM : 0 ≤ M := (norm_nonneg _).trans (hcb t ht' ht0)
    exact div_le_div₀ hM (hcb t ht' ht0) (by positivity)
      (pow_le_pow_left₀ hδ.le (hγZ t ht' z hz) 2)
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun t ht z hz ↦ ?_
    have ht' := uIoc_subset_uIcc ht
    have h1 : HasDerivAt (fun z : ℂ ↦ γ t - z) (-1) z := by
      simpa using (hasDerivAt_id z).const_sub (γ t)
    have h2 := (hasDerivAt_const z (c t)).div h1 (hne t ht' z hz)
    convert h2 using 1
    ring

end CauchyType

/-- The integral of `φ`, counterclockwise, over the boundary of the square of half-side `r` centred
at the real point `E₀`. -/
noncomputable def squareBdry (φ : ℂ → ℂ) (E₀ r : ℝ) : ℂ :=
  (∫ s in (E₀ - r)..(E₀ + r), φ (s + (-r : ℝ) * I)) -
    (∫ s in (E₀ - r)..(E₀ + r), φ (s + r * I)) +
    I * (∫ t in (-r)..r, φ ((E₀ + r : ℝ) + t * I)) -
    I * (∫ t in (-r)..r, φ ((E₀ - r : ℝ) + t * I))

section Square

variable {φ ψ : ℂ → ℂ} {U : Set ℂ} {E₀ r ε M : ℝ}

private theorem squareBdry_congr (hr : 0 ≤ r)
    (h1 : ∀ s ∈ Icc (E₀ - r) (E₀ + r), φ (s + (-r : ℝ) * I) = ψ (s + (-r : ℝ) * I))
    (h2 : ∀ s ∈ Icc (E₀ - r) (E₀ + r), φ (s + r * I) = ψ (s + r * I))
    (h3 : ∀ t ∈ Icc (-r) r, φ ((E₀ + r : ℝ) + t * I) = ψ ((E₀ + r : ℝ) + t * I))
    (h4 : ∀ t ∈ Icc (-r) r, φ ((E₀ - r : ℝ) + t * I) = ψ ((E₀ - r : ℝ) + t * I)) :
    squareBdry φ E₀ r = squareBdry ψ E₀ r := by
  have hu1 : uIcc (E₀ - r) (E₀ + r) = Icc (E₀ - r) (E₀ + r) := uIcc_of_le (by linarith)
  have hu2 : uIcc (-r) r = Icc (-r) r := uIcc_of_le (by linarith)
  unfold squareBdry
  rw [intervalIntegral.integral_congr (fun s hs ↦ h1 s (hu1 ▸ hs)),
    intervalIntegral.integral_congr (fun s hs ↦ h2 s (hu1 ▸ hs)),
    intervalIntegral.integral_congr (fun s hs ↦ h3 s (hu2 ▸ hs)),
    intervalIntegral.integral_congr (fun s hs ↦ h4 s (hu2 ▸ hs))]

/- Cauchy's theorem on the parts of a square above and below the real axis. -/
private theorem squareBdry_eq (hU : ∀ z : ℂ, |z.re - E₀| ≤ r → |z.im| ≤ r → z ∈ U)
    (hφ : DifferentiableOn ℂ φ (U ∩ {z | z.im ≠ 0})) (hε : 0 < ε) (hεr : ε < r)
    (hb1 : ∀ t ∈ Icc (-r) r, t ≠ 0 → ‖φ ((E₀ + r : ℝ) + t * I)‖ ≤ M)
    (hb2 : ∀ t ∈ Icc (-r) r, t ≠ 0 → ‖φ ((E₀ - r : ℝ) + t * I)‖ ≤ M) :
    squareBdry φ E₀ r = (∫ s in (E₀ - r)..(E₀ + r), φ (s + (-ε : ℝ) * I)) -
      (∫ s in (E₀ - r)..(E₀ + r), φ (s + ε * I)) +
      I * (∫ t in (-ε)..ε, φ ((E₀ + r : ℝ) + t * I)) -
      I * (∫ t in (-ε)..ε, φ ((E₀ - r : ℝ) + t * I)) := by
  have hr : 0 < r := hε.trans hεr
  have hup := Complex.integral_boundary_rect_eq_zero_of_differentiableOn φ
    (⟨E₀ - r, ε⟩ : ℂ) ⟨E₀ + r, r⟩ (hφ.mono ?_)
  swap
  · rintro z ⟨hz1, hz2⟩
    simp only [mem_preimage, uIcc_of_le (show E₀ - r ≤ E₀ + r by linarith), mem_Icc,
      uIcc_of_le hεr.le] at hz1 hz2
    refine ⟨hU z (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩), ?_⟩
    exact (hε.trans_le hz2.1).ne'
  have hlo := Complex.integral_boundary_rect_eq_zero_of_differentiableOn φ
    (⟨E₀ - r, -r⟩ : ℂ) ⟨E₀ + r, -ε⟩ (hφ.mono ?_)
  swap
  · rintro z ⟨hz1, hz2⟩
    simp only [mem_preimage, uIcc_of_le (show E₀ - r ≤ E₀ + r by linarith), mem_Icc,
      uIcc_of_le (show -r ≤ -ε by linarith)] at hz1 hz2
    refine ⟨hU z (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩), ?_⟩
    exact (hz2.2.trans_lt (by linarith)).ne
  simp only [smul_eq_mul] at hup hlo
  have hint : ∀ x₁ : ℝ, |x₁ - E₀| ≤ r →
      (∀ t ∈ Icc (-r) r, t ≠ 0 → ‖φ ((x₁ : ℝ) + t * I)‖ ≤ M) →
      ∀ a b : ℝ, a ∈ Icc (-r) r → b ∈ Icc (-r) r →
        IntervalIntegrable (fun t : ℝ ↦ φ ((x₁ : ℝ) + t * I)) volume a b := by
    intro x₁ hx₁ hb a b ha hb'
    have hsub : uIcc a b ⊆ Icc (-r) r := uIcc_subset_Icc ha hb'
    refine intervalIntegrable_of_continuousOn_diff_zero (M := M) ?_
      (fun t ht ht0 ↦ hb t (hsub ht) ht0)
    refine hφ.continuousOn.comp (by fun_prop) ?_
    rintro t ⟨ht, ht0⟩
    have ht' := hsub ht
    refine ⟨hU _ (by simpa using hx₁) (by simpa [abs_le] using ht'), ?_⟩
    simpa using ht0
  have hx1 : |E₀ + r - E₀| ≤ r := by rw [add_sub_cancel_left, abs_of_pos hr]
  have hx2 : |E₀ - r - E₀| ≤ r := by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hr]
  have m1 : (-r) ∈ Icc (-r) r := ⟨le_rfl, by linarith⟩
  have m2 : (-ε) ∈ Icc (-r) r := ⟨by linarith, by linarith⟩
  have m3 : ε ∈ Icc (-r) r := ⟨by linarith, by linarith⟩
  have m4 : r ∈ Icc (-r) r := ⟨by linarith, le_rfl⟩
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (hint _ hx1 hb1 _ _ m1 m2) (hint _ hx1 hb1 _ _ m2 m3)
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (hint _ hx1 hb1 _ _ m1 m3) (hint _ hx1 hb1 _ _ m3 m4)
  have hs3 := intervalIntegral.integral_add_adjacent_intervals
    (hint _ hx2 hb2 _ _ m1 m2) (hint _ hx2 hb2 _ _ m2 m3)
  have hs4 := intervalIntegral.integral_add_adjacent_intervals
    (hint _ hx2 hb2 _ _ m1 m3) (hint _ hx2 hb2 _ _ m3 m4)
  unfold squareBdry
  rw [← hs2, ← hs4, ← hs1, ← hs3]
  linear_combination hup + hlo

/- The boundary integral of a difference quotient is controlled by the jump of the function
across the real axis. -/
private theorem norm_squareBdry_slope_le {g : ℂ → ℂ} {B : ℝ} {z : ℂ} (hUo : IsOpen U) (hr : 0 < r)
    (hU : ∀ z : ℂ, |z.re - E₀| ≤ r → |z.im| ≤ r → z ∈ U)
    (hg : DifferentiableOn ℂ g (U ∩ {z | z.im ≠ 0}))
    (hB : ∀ ζ ∈ U, ζ.im ≠ 0 → ‖g ζ‖ ≤ B) (hz1 : |z.re - E₀| ≤ r / 2) (hz2 : |z.im| ≤ r / 2)
    (hz0 : z.im ≠ 0) (hε : 0 < ε) (hε1 : ε ≤ |z.im| / 2) :
    ‖squareBdry (fun ζ ↦ (g ζ - g z) / (ζ - z)) E₀ r‖ ≤
      2 / |z.im| * (∫ s in (E₀ - r)..(E₀ + r), ‖g (s + ε * I) - g (s + (-ε : ℝ) * I)‖) +
        (32 * r * B / |z.im| ^ 2 + 16 * B / r) * ε := by
  have him : 0 < |z.im| := abs_pos.mpr hz0
  have hzU : z ∈ U := hU z (by linarith) (by linarith)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB z hzU hz0)
  have hεr : ε < r := by linarith
  have hVo : IsOpen (U ∩ {z : ℂ | z.im ≠ 0}) :=
    hUo.inter (isOpen_ne_fun Complex.continuous_im continuous_const)
  have hφ : DifferentiableOn ℂ (dslope g z) (U ∩ {z | z.im ≠ 0}) :=
    (Complex.differentiableOn_dslope (hVo.mem_nhds ⟨hzU, hz0⟩)).mpr hg
  have hds : ∀ ζ, ζ ≠ z → dslope g z ζ = (g ζ - g z) / (ζ - z) := by
    intro ζ hζ
    rw [dslope_of_ne _ hζ, slope_def_field]
  -- bounds for the difference quotient
  have hbd : ∀ ζ ∈ U, ζ.im ≠ 0 → ∀ δ, 0 < δ → δ ≤ ‖ζ - z‖ → ‖dslope g z ζ‖ ≤ 2 * B / δ := by
    intro ζ hζ hζ0 δ hδ hδ1
    have hne : ζ ≠ z := by
      rintro rfl
      rw [sub_self, norm_zero] at hδ1
      linarith
    rw [hds ζ hne, norm_div]
    refine div_le_div₀ (by positivity) ?_ hδ hδ1
    calc ‖g ζ - g z‖ ≤ ‖g ζ‖ + ‖g z‖ := norm_sub_le _ _
      _ ≤ B + B := add_le_add (hB ζ hζ hζ0) (hB z hzU hz0)
      _ = 2 * B := by ring
  have hside : ∀ x₁ : ℝ, |x₁ - E₀| = r → ∀ t ∈ Icc (-r) r, t ≠ 0 →
      ‖dslope g z ((x₁ : ℝ) + t * I)‖ ≤ 4 * B / r := by
    intro x₁ hx₁ t ht ht0
    have h1 : ((x₁ : ℂ) + t * I) ∈ U :=
      hU _ (by simp [hx₁]) (by simpa [abs_le] using ht)
    have h2 : r / 2 ≤ ‖(x₁ : ℂ) + t * I - z‖ := by
      have h3 : |((x₁ : ℂ) + t * I - z).re| ≤ ‖(x₁ : ℂ) + t * I - z‖ := Complex.abs_re_le_norm _
      have h4 : ((x₁ : ℂ) + t * I - z).re = (x₁ - E₀) - (z.re - E₀) := by simp
      rw [h4] at h3
      have h5 := abs_sub_abs_le_abs_sub (x₁ - E₀) (z.re - E₀)
      linarith
    have h3 := hbd _ h1 (by simpa using ht0) (r / 2) (by positivity) h2
    calc ‖dslope g z ((x₁ : ℝ) + t * I)‖ ≤ 2 * B / (r / 2) := h3
      _ = 4 * B / r := by field_simp; ring
  have hx1 : |E₀ + r - E₀| = r := by rw [add_sub_cancel_left, abs_of_pos hr]
  have hx2 : |E₀ - r - E₀| = r := by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hr]
  have hcongr : squareBdry (fun ζ ↦ (g ζ - g z) / (ζ - z)) E₀ r =
      squareBdry (dslope g z) E₀ r := by
    have habs := abs_le.mp hz1
    have habs2 := abs_le.mp hz2
    refine squareBdry_congr hr.le ?_ ?_ ?_ ?_
    · intro s _
      refine (hds _ fun h ↦ ?_).symm
      have := congrArg Complex.im h
      simp at this
      linarith
    · intro s _
      refine (hds _ fun h ↦ ?_).symm
      have := congrArg Complex.im h
      simp at this
      linarith
    · intro s _
      refine (hds _ fun h ↦ ?_).symm
      have := congrArg Complex.re h
      simp at this
      linarith
    · intro s _
      refine (hds _ fun h ↦ ?_).symm
      have := congrArg Complex.re h
      simp at this
      linarith
  rw [hcongr, squareBdry_eq hU hφ hε hεr (hside _ hx1) (hside _ hx2)]
  -- the horizontal lines at height `± ε`
  have hline : ∀ η : ℝ, |η| = ε → ∀ s ∈ Icc (E₀ - r) (E₀ + r),
      ((s : ℂ) + η * I) ∈ U ∩ {z : ℂ | z.im ≠ 0} := by
    intro η hη s hs
    refine ⟨hU _ ?_ ?_, ?_⟩
    · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero]
      exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · simp [hη, hεr.le]
    · have : η ≠ 0 := by
        rintro rfl
        simp at hη
        linarith
      simpa using this
  have hεp : |ε| = ε := abs_of_pos hε
  have hεm : |-ε| = ε := by rw [abs_neg, hεp]
  have hle : E₀ - r ≤ E₀ + r := by linarith
  have hcontφ : ∀ η : ℝ, |η| = ε →
      ContinuousOn (fun s : ℝ ↦ dslope g z (s + η * I)) (uIcc (E₀ - r) (E₀ + r)) := by
    intro η hη
    rw [uIcc_of_le hle]
    exact hφ.continuousOn.comp (by fun_prop) (hline η hη)
  have hcontg : ∀ η : ℝ, |η| = ε →
      ContinuousOn (fun s : ℝ ↦ g (s + η * I)) (uIcc (E₀ - r) (E₀ + r)) := by
    intro η hη
    rw [uIcc_of_le hle]
    exact hg.continuousOn.comp (by fun_prop) (hline η hη)
  have hdist : ∀ η : ℝ, |η| = ε → ∀ s : ℝ, |z.im| / 2 ≤ ‖(s : ℂ) + η * I - z‖ := by
    intro η hη s
    have h3 : |((s : ℂ) + η * I - z).im| ≤ ‖(s : ℂ) + η * I - z‖ := Complex.abs_im_le_norm _
    have h4 : ((s : ℂ) + η * I - z).im = η - z.im := by simp
    rw [h4] at h3
    have h5 := abs_sub_abs_le_abs_sub z.im η
    rw [abs_sub_comm] at h5
    linarith
  have hjump : ‖(∫ s in (E₀ - r)..(E₀ + r), dslope g z (s + (-ε : ℝ) * I)) -
      (∫ s in (E₀ - r)..(E₀ + r), dslope g z (s + ε * I))‖ ≤
      2 / |z.im| * (∫ s in (E₀ - r)..(E₀ + r), ‖g (s + ε * I) - g (s + (-ε : ℝ) * I)‖) +
        16 * B * ε / |z.im| ^ 2 * (2 * r) := by
    rw [← intervalIntegral.integral_sub (hcontφ _ hεm).intervalIntegrable
      (hcontφ _ hεp).intervalIntegrable]
    have hjc : ContinuousOn (fun s : ℝ ↦ ‖g (s + ε * I) - g (s + (-ε : ℝ) * I)‖)
        (uIcc (E₀ - r) (E₀ + r)) := ((hcontg _ hεp).sub (hcontg _ hεm)).norm
    have hbound : ∀ᵐ s ∂volume, s ∈ Ioc (E₀ - r) (E₀ + r) →
        ‖dslope g z (s + (-ε : ℝ) * I) - dslope g z (s + ε * I)‖ ≤
        2 / |z.im| * ‖g (s + ε * I) - g (s + (-ε : ℝ) * I)‖ + 16 * B * ε / |z.im| ^ 2 := by
      refine Eventually.of_forall fun s hs ↦ ?_
      have hs' : s ∈ Icc (E₀ - r) (E₀ + r) := Ioc_subset_Icc_self hs
      set p : ℂ := s + ε * I with hp
      set m : ℂ := s + (-ε : ℝ) * I with hm
      have hp1 : |z.im| / 2 ≤ ‖p - z‖ := hdist ε hεp s
      have hm1 : |z.im| / 2 ≤ ‖m - z‖ := hdist (-ε) hεm s
      have hp0 : p - z ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hp1; linarith
      have hm0 : m - z ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hm1; linarith
      rw [hds p (sub_ne_zero.mp hp0), hds m (sub_ne_zero.mp hm0)]
      have h1 : (g m - g z) / (m - z) - (g p - g z) / (p - z) =
          -((g p - g m) / (m - z)) + (g p - g z) * (p - m) / ((m - z) * (p - z)) := by
        field_simp
        ring
      have h2 : ‖p - m‖ = 2 * ε := by
        have : p - m = ((2 * ε : ℝ) : ℂ) * I := by
          rw [hp, hm]; push_cast; ring
        rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity)]
      rw [h1]
      refine (norm_add_le _ _).trans ?_
      gcongr ?_ + ?_
      · rw [norm_neg, norm_div]
        calc ‖g p - g m‖ / ‖m - z‖ ≤ ‖g p - g m‖ / (|z.im| / 2) := by gcongr
          _ = 2 / |z.im| * ‖g p - g m‖ := by field_simp
      · rw [norm_div, norm_mul, norm_mul, h2]
        have h3 : ‖g p - g z‖ ≤ 2 * B := by
          calc ‖g p - g z‖ ≤ ‖g p‖ + ‖g z‖ := norm_sub_le _ _
            _ ≤ B + B := add_le_add (hB _ (hline ε hεp s hs').1 (hline ε hεp s hs').2)
                (hB z hzU hz0)
            _ = 2 * B := by ring
        calc ‖g p - g z‖ * (2 * ε) / (‖m - z‖ * ‖p - z‖)
            ≤ 2 * B * (2 * ε) / (|z.im| / 2 * (|z.im| / 2)) := by gcongr
          _ = 16 * B * ε / |z.im| ^ 2 := by field_simp; ring
    refine (intervalIntegral.norm_integral_le_of_norm_le hle hbound ?_).trans ?_
    · exact ((hjc.intervalIntegrable).const_mul _).add intervalIntegrable_const
    · rw [intervalIntegral.integral_add ((hjc.intervalIntegrable).const_mul _)
        intervalIntegrable_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul]
      apply le_of_eq
      ring
  have hv : ∀ x₁ : ℝ, |x₁ - E₀| = r →
      ‖I * ∫ t in (-ε)..ε, dslope g z ((x₁ : ℝ) + t * I)‖ ≤ 4 * B / r * (2 * ε) := by
    intro x₁ hx₁
    rw [norm_mul, Complex.norm_I, one_mul]
    have h0ae : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
      have : volume ({0} : Set ℝ) = 0 := measure_singleton 0
      exact compl_mem_ae_iff.mpr this
    refine (intervalIntegral.norm_integral_le_of_norm_le_const_ae (C := 4 * B / r) ?_).trans ?_
    · filter_upwards [h0ae] with t ht0 ht
      rw [uIoc_of_le (by linarith)] at ht
      exact hside x₁ hx₁ t ⟨by linarith [ht.1], by linarith [ht.2]⟩ ht0
    · rw [show ε - -ε = 2 * ε by ring, abs_of_pos (by positivity)]
  have h1 := hv _ hx1
  have h2 := hv _ hx2
  have hfin : ∀ a b c d : ℂ, ‖a - b + c - d‖ ≤ ‖a - b‖ + ‖c‖ + ‖d‖ := fun a b c d ↦
    (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  refine (hfin _ _ _ _).trans ((add_le_add (add_le_add hjump h1) h2).trans (le_of_eq ?_))
  field_simp
  ring

end Square

/-- Let `a ≤ b` and let `h : ℝ → ℝ → F`, with values in a real normed space, be such that
`(x, s) ↦ h x s` is continuous on `ℝ × [a, b]`. Then `x ↦ ∫ s in a..b, h x s` is continuous. -/
theorem continuous_intervalIntegral_param {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : ℝ → ℝ → F} {a b : ℝ} (hab : a ≤ b)
    (hh : ContinuousOn (fun p : ℝ × ℝ ↦ h p.1 p.2) (univ ×ˢ Icc a b)) :
    Continuous fun x ↦ ∫ s in a..b, h x s := by
  have h1 : (fun x ↦ ∫ s in a..b, h x s) = fun x ↦ ∫ s in a..b, h x (projIcc a b hab s) := by
    funext x
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hab] at hs
    simp only [projIcc_of_mem hab hs]
  rw [h1]
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ a b
  exact hh.comp_continuous
    (f := fun p : ℝ × ℝ ↦ ((p.1, ((projIcc a b hab p.2 : Icc a b) : ℝ)) : ℝ × ℝ))
    (continuous_fst.prodMk (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)))
    (fun p ↦ ⟨mem_univ _, (projIcc a b hab p.2).2⟩)

section Family

/-- A family of functions `C x` on `U`, indexed by `x ∈ ℝ`, which off the real axis are jointly
continuous, holomorphic and bounded by `B`. -/
structure OffRealFamily (C : ℝ → ℂ → ℂ) (U : Set ℂ) (B : ℝ) : Prop where
  /-- `C x z` is jointly continuous in `x ∈ ℝ` and in the points `z` of `U` off the real axis. -/
  cont : ContinuousOn (fun p : ℝ × ℂ ↦ C p.1 p.2) (univ ×ˢ (U ∩ {z | z.im ≠ 0}))
  /-- Every `C x` is complex differentiable on the set of points of `U` off the real axis. -/
  diff : ∀ x, DifferentiableOn ℂ (C x) (U ∩ {z | z.im ≠ 0})
  /-- The norm of `C x z` is at most `B` for all `x` and all points `z` of `U` off the real axis. -/
  bound : ∀ x, ∀ z ∈ U, z.im ≠ 0 → ‖C x z‖ ≤ B

variable {C : ℝ → ℂ → ℂ} {U : Set ℂ} {E₀ r B : ℝ}

private theorem square_sides (hr : 0 < r) (hU : ∀ z : ℂ, |z.re - E₀| ≤ r → |z.im| ≤ r → z ∈ U) :
    (∀ s ∈ uIcc (E₀ - r) (E₀ + r), ((s : ℂ) + (-r : ℝ) * I) ∈ U ∩ {z : ℂ | z.im ≠ 0}) ∧
    (∀ s ∈ uIcc (E₀ - r) (E₀ + r), ((s : ℂ) + (r : ℝ) * I) ∈ U ∩ {z : ℂ | z.im ≠ 0}) ∧
    (∀ t ∈ uIcc (-r) r, t ≠ 0 → (((E₀ + r : ℝ) : ℂ) + t * I) ∈ U ∩ {z : ℂ | z.im ≠ 0}) ∧
    (∀ t ∈ uIcc (-r) r, t ≠ 0 → (((E₀ - r : ℝ) : ℂ) + t * I) ∈ U ∩ {z : ℂ | z.im ≠ 0}) := by
  have hu1 : uIcc (E₀ - r) (E₀ + r) = Icc (E₀ - r) (E₀ + r) := uIcc_of_le (by linarith)
  have hu2 : uIcc (-r) r = Icc (-r) r := uIcc_of_le (by linarith)
  rw [hu1, hu2]
  refine ⟨fun s hs ↦ ⟨hU _ ?_ ?_, ?_⟩, fun s hs ↦ ⟨hU _ ?_ ?_, ?_⟩, fun t ht ht0 ↦ ⟨hU _ ?_ ?_, ?_⟩,
    fun t ht ht0 ↦ ⟨hU _ ?_ ?_, ?_⟩⟩
  · have : ((s : ℂ) + (-r : ℝ) * I).re = s := by simp
    rw [this]; exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · simp [abs_of_pos hr]
  · simp [hr.ne']
  · have : ((s : ℂ) + (r : ℝ) * I).re = s := by simp
    rw [this]; exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · simp [abs_of_pos hr]
  · simp [hr.ne']
  · have : (((E₀ + r : ℝ) : ℂ) + t * I).re = E₀ + r := by simp
    rw [this, add_sub_cancel_left, abs_of_pos hr]
  · simpa [abs_le] using ht
  · simpa using ht0
  · have : (((E₀ - r : ℝ) : ℂ) + t * I).re = E₀ - r := by simp
    rw [this, sub_sub_cancel_left, abs_neg, abs_of_pos hr]
  · simpa [abs_le] using ht
  · simpa using ht0

private theorem square_dist (z : ℂ) (hz : z ∈ ball (E₀ : ℂ) (r / 2)) :
    (∀ s : ℝ, r / 2 ≤ ‖(s : ℂ) + (-r : ℝ) * I - z‖) ∧
    (∀ s : ℝ, r / 2 ≤ ‖(s : ℂ) + (r : ℝ) * I - z‖) ∧
    (∀ t : ℝ, r / 2 ≤ ‖((E₀ + r : ℝ) : ℂ) + t * I - z‖) ∧
    (∀ t : ℝ, r / 2 ≤ ‖((E₀ - r : ℝ) : ℂ) + t * I - z‖) := by
  rw [mem_ball, dist_eq_norm] at hz
  have h1 : |z.re - E₀| < r / 2 := by
    have := (Complex.abs_re_le_norm (z - E₀)).trans_lt hz
    simpa using this
  have h2 : |z.im| < r / 2 := by
    have := (Complex.abs_im_le_norm (z - E₀)).trans_lt hz
    simpa using this
  rw [abs_lt] at h1 h2
  refine ⟨fun s ↦ ?_, fun s ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · refine le_trans ?_ (Complex.abs_im_le_norm _)
    have : ((s : ℂ) + (-r : ℝ) * I - z).im = -r - z.im := by simp
    rw [this, le_abs]; right; linarith
  · refine le_trans ?_ (Complex.abs_im_le_norm _)
    have : ((s : ℂ) + (r : ℝ) * I - z).im = r - z.im := by simp
    rw [this, le_abs]; left; linarith
  · refine le_trans ?_ (Complex.abs_re_le_norm _)
    have : (((E₀ + r : ℝ) : ℂ) + t * I - z).re = E₀ + r - z.re := by simp
    rw [this, le_abs]; left; linarith
  · refine le_trans ?_ (Complex.abs_re_le_norm _)
    have : (((E₀ - r : ℝ) : ℂ) + t * I - z).re = E₀ - r - z.re := by simp
    rw [this, le_abs]; right; linarith

/- Joint continuity and holomorphy of the Cauchy integral over the boundary of a square. -/
private theorem OffRealFamily.squareBdry_div (hC : OffRealFamily C U B) (hr : 0 < r)
    (hU : ∀ z : ℂ, |z.re - E₀| ≤ r → |z.im| ≤ r → z ∈ U) :
    ContinuousOn (fun p : ℝ × ℂ ↦ squareBdry (fun ζ ↦ C p.1 ζ / (ζ - p.2)) E₀ r)
      (univ ×ˢ ball (E₀ : ℂ) (r / 2)) ∧
    ∀ x, DifferentiableOn ℂ (fun z ↦ squareBdry (fun ζ ↦ C x ζ / (ζ - z)) E₀ r)
      (ball (E₀ : ℂ) (r / 2)) := by
  obtain ⟨s1, s2, s3, s4⟩ := square_sides hr hU
  have hr2 : 0 < r / 2 := by positivity
  have key : ∀ (γ : ℝ → ℂ), Continuous γ → ∀ a b : ℝ,
      (∀ t ∈ uIcc a b, t ≠ 0 → γ t ∈ U ∩ {z : ℂ | z.im ≠ 0}) →
      (∀ t, ∀ z ∈ ball (E₀ : ℂ) (r / 2), r / 2 ≤ ‖γ t - z‖) →
      ContinuousOn (fun p : ℝ × ℂ ↦ ∫ t in a..b, C p.1 (γ t) / (γ t - p.2))
        (univ ×ˢ ball (E₀ : ℂ) (r / 2)) ∧
      ∀ x, DifferentiableOn ℂ (fun z ↦ ∫ t in a..b, C x (γ t) / (γ t - z))
        (ball (E₀ : ℂ) (r / 2)) := by
    intro γ hγ a b h1 h2
    have hct : ∀ x, ContinuousOn (fun t ↦ C x (γ t)) (uIcc a b \ {0}) := fun x ↦
      (hC.diff x).continuousOn.comp hγ.continuousOn fun t ht ↦ h1 t ht.1 ht.2
    have hcb : ∀ x, ∀ t ∈ uIcc a b, t ≠ 0 → ‖C x (γ t)‖ ≤ B := fun x t ht ht0 ↦
      hC.bound x _ (h1 t ht ht0).1 (h1 t ht ht0).2
    refine ⟨continuousOn_cauchyType (c := fun x t ↦ C x (γ t)) (M := B) hγ hct ?_ hcb hr2
      isOpen_ball (fun t _ z hz ↦ h2 t z hz), fun x ↦ ?_⟩
    · intro t ht ht0
      exact hC.cont.comp_continuous (f := fun x : ℝ ↦ ((x, γ t) : ℝ × ℂ)) (by fun_prop)
        (fun x ↦ ⟨mem_univ _, h1 t ht ht0⟩)
    · exact differentiableOn_cauchyType (c := fun t ↦ C x (γ t)) (M := B) hγ (hct x) (hcb x) hr2
        isOpen_ball (fun t _ z hz ↦ h2 t z hz)
  have k1 := key (fun s ↦ (s : ℂ) + (-r : ℝ) * I) (by fun_prop) (E₀ - r) (E₀ + r)
    (fun t ht _ ↦ s1 t ht) (fun t z hz ↦ (square_dist z hz).1 t)
  have k2 := key (fun s ↦ (s : ℂ) + (r : ℝ) * I) (by fun_prop) (E₀ - r) (E₀ + r)
    (fun t ht _ ↦ s2 t ht) (fun t z hz ↦ (square_dist z hz).2.1 t)
  have k3 := key (fun t ↦ ((E₀ + r : ℝ) : ℂ) + t * I) (by fun_prop) (-r) r s3
    (fun t z hz ↦ (square_dist z hz).2.2.1 t)
  have k4 := key (fun t ↦ ((E₀ - r : ℝ) : ℂ) + t * I) (by fun_prop) (-r) r s4
    (fun t z hz ↦ (square_dist z hz).2.2.2 t)
  refine ⟨?_, fun x ↦ ?_⟩
  · exact ((k1.1.sub k2.1).add (continuousOn_const.mul k3.1)).sub (continuousOn_const.mul k4.1)
  · exact (((k1.2 x).sub (k2.2 x)).add ((differentiableOn_const _).mul (k3.2 x))).sub
      ((differentiableOn_const _).mul (k4.2 x))

/- Subtracting a constant from the density of a Cauchy integral. -/
private theorem OffRealFamily.squareBdry_sub_const (hC : OffRealFamily C U B) (hr : 0 < r)
    (hU : ∀ z : ℂ, |z.re - E₀| ≤ r → |z.im| ≤ r → z ∈ U) (x : ℝ) (c : ℂ) {z : ℂ}
    (hz : z ∈ ball (E₀ : ℂ) (r / 2)) :
    squareBdry (fun ζ ↦ (C x ζ - c) / (ζ - z)) E₀ r =
      squareBdry (fun ζ ↦ C x ζ / (ζ - z)) E₀ r -
        c * squareBdry (fun ζ ↦ 1 / (ζ - z)) E₀ r := by
  obtain ⟨s1, s2, s3, s4⟩ := square_sides hr hU
  have hr2 : 0 < r / 2 := by positivity
  have key : ∀ (γ : ℝ → ℂ), Continuous γ → ∀ a b : ℝ,
      (∀ t ∈ uIcc a b, t ≠ 0 → γ t ∈ U ∩ {z : ℂ | z.im ≠ 0}) → (∀ t, r / 2 ≤ ‖γ t - z‖) →
      ∫ t in a..b, (C x (γ t) - c) / (γ t - z) =
        (∫ t in a..b, C x (γ t) / (γ t - z)) - c * ∫ t in a..b, 1 / (γ t - z) := by
    intro γ hγ a b h1 h2
    have hne : ∀ t, γ t - z ≠ 0 := by
      intro t h0
      have := h2 t
      rw [h0, norm_zero] at this
      linarith
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
    · refine intervalIntegral.integral_congr fun t _ ↦ ?_
      ring
    · have h5 : ContinuousOn (fun t ↦ C x (γ t)) (uIcc a b \ {0}) :=
        (hC.diff x).continuousOn.comp hγ.continuousOn fun t ht ↦ h1 t ht.1 ht.2
      refine intervalIntegrable_of_continuousOn_diff_zero (M := B / (r / 2)) ?_ ?_
      · exact h5.div (hγ.continuousOn.sub continuousOn_const) fun t _ ↦ hne t
      · intro t ht ht0
        have h3 := hC.bound x _ (h1 t ht ht0).1 (h1 t ht ht0).2
        rw [norm_div]
        exact div_le_div₀ ((norm_nonneg _).trans h3) h3 hr2 (h2 t)
    · refine Continuous.intervalIntegrable ?_ _ _
      exact continuous_const.mul (continuous_const.div (hγ.sub continuous_const) hne)
  have d := square_dist z hz
  have k1 := key (fun s ↦ (s : ℂ) + (-r : ℝ) * I) (by fun_prop) (E₀ - r) (E₀ + r)
    (fun t ht _ ↦ s1 t ht) d.1
  have k2 := key (fun s ↦ (s : ℂ) + (r : ℝ) * I) (by fun_prop) (E₀ - r) (E₀ + r)
    (fun t ht _ ↦ s2 t ht) d.2.1
  have k3 := key (fun t ↦ ((E₀ + r : ℝ) : ℂ) + t * I) (by fun_prop) (-r) r s3 d.2.2.1
  have k4 := key (fun t ↦ ((E₀ - r : ℝ) : ℂ) + t * I) (by fun_prop) (-r) r s4 d.2.2.2
  unfold squareBdry
  rw [k1, k2, k3, k4]
  ring

private theorem offRealFamily_one (U : Set ℂ) : OffRealFamily (fun _ _ ↦ 1) U 1 :=
  ⟨continuousOn_const, fun _ ↦ differentiableOn_const _, fun _ _ _ _ ↦ by simp⟩

/- The integral of `1 / (ζ - E₀)` around the square centred at `E₀` does not vanish. -/
private theorem squareBdry_one_ne_zero (hr : 0 < r) :
    squareBdry (fun ζ ↦ 1 / (ζ - (E₀ : ℂ))) E₀ r ≠ 0 := by
  have hpos1 : 0 < ∫ s in (E₀ - r)..(E₀ + r), 2 * r / ((s - E₀) ^ 2 + r ^ 2) := by
    apply intervalIntegral.intervalIntegral_pos_of_pos _ _ (by linarith)
    · refine Continuous.intervalIntegrable ?_ _ _
      exact continuous_const.div (by fun_prop) fun s ↦ by positivity
    · intro s; positivity
  have hpos2 : 0 < ∫ t in (-r)..r, 2 * r / (r ^ 2 + t ^ 2) := by
    apply intervalIntegral.intervalIntegral_pos_of_pos _ _ (by linarith)
    · refine Continuous.intervalIntegrable ?_ _ _
      exact continuous_const.div (by fun_prop) fun s ↦ by positivity
    · intro s; positivity
  have hne : ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → (a : ℂ) + b * I ≠ 0 := by
    intro a b hab h0
    have h1 : a = 0 := by simpa using congrArg Complex.re h0
    have h2 : b = 0 := by simpa using congrArg Complex.im h0
    rcases hab with h | h
    · exact h h1
    · exact h h2
  have hE : squareBdry (fun ζ ↦ 1 / (ζ - (E₀ : ℂ))) E₀ r =
      I * (((∫ s in (E₀ - r)..(E₀ + r), 2 * r / ((s - E₀) ^ 2 + r ^ 2)) +
        ∫ t in (-r)..r, 2 * r / (r ^ 2 + t ^ 2) : ℝ) : ℂ) := by
    have e1 : ∀ s : ℝ, (s : ℂ) + (-r : ℝ) * I - E₀ = ((s - E₀ : ℝ) : ℂ) + (-r : ℝ) * I := by
      intro s; push_cast; ring
    have e2 : ∀ s : ℝ, (s : ℂ) + (r : ℝ) * I - E₀ = ((s - E₀ : ℝ) : ℂ) + (r : ℝ) * I := by
      intro s; push_cast; ring
    have e3 : ∀ t : ℝ, ((E₀ + r : ℝ) : ℂ) + t * I - E₀ = ((r : ℝ) : ℂ) + t * I := by
      intro s; push_cast; ring
    have e4 : ∀ t : ℝ, ((E₀ - r : ℝ) : ℂ) + t * I - E₀ = ((-r : ℝ) : ℂ) + t * I := by
      intro s; push_cast; ring
    have n1 : ∀ s : ℝ, ((s - E₀ : ℝ) : ℂ) + (-r : ℝ) * I ≠ 0 := fun s ↦
      hne _ _ (Or.inr (by linarith))
    have n2 : ∀ s : ℝ, ((s - E₀ : ℝ) : ℂ) + (r : ℝ) * I ≠ 0 := fun s ↦ hne _ _ (Or.inr hr.ne')
    have n3 : ∀ t : ℝ, ((r : ℝ) : ℂ) + t * I ≠ 0 := fun s ↦ hne _ _ (Or.inl hr.ne')
    have n4 : ∀ t : ℝ, ((-r : ℝ) : ℂ) + t * I ≠ 0 := fun s ↦ hne _ _ (Or.inl (by linarith))
    have hI : I ^ 2 = -1 := Complex.I_sq
    have hA : (∫ s in (E₀ - r)..(E₀ + r), 1 / (((s - E₀ : ℝ) : ℂ) + (-r : ℝ) * I)) -
        (∫ s in (E₀ - r)..(E₀ + r), 1 / (((s - E₀ : ℝ) : ℂ) + (r : ℝ) * I)) =
        I * ((∫ s in (E₀ - r)..(E₀ + r), 2 * r / ((s - E₀) ^ 2 + r ^ 2) : ℝ) : ℂ) := by
      have i1 : Continuous fun s : ℝ ↦ 1 / (((s - E₀ : ℝ) : ℂ) + (-r : ℝ) * I) :=
        continuous_const.div (by fun_prop) n1
      have i2 : Continuous fun s : ℝ ↦ 1 / (((s - E₀ : ℝ) : ℂ) + (r : ℝ) * I) :=
        continuous_const.div (by fun_prop) n2
      rw [← intervalIntegral.integral_sub (i1.intervalIntegrable _ _) (i2.intervalIntegrable _ _),
        ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have h1 : (((s - E₀ : ℝ) : ℂ)) ^ 2 + (r : ℂ) ^ 2 ≠ 0 := by
        have : (0 : ℝ) < (s - E₀) ^ 2 + r ^ 2 := by positivity
        exact_mod_cast this.ne'
      have h2 := mul_ne_zero (n1 s) (n2 s)
      rw [div_sub_div _ _ (n1 s) (n2 s)]
      push_cast at h1 h2 ⊢
      rw [mul_div_assoc', div_eq_div_iff h2 h1]
      linear_combination (2 * r ^ 3 * I) * hI
    have hB : I * (∫ t in (-r)..r, 1 / (((r : ℝ) : ℂ) + t * I)) -
        I * (∫ t in (-r)..r, 1 / (((-r : ℝ) : ℂ) + t * I)) =
        I * ((∫ t in (-r)..r, 2 * r / (r ^ 2 + t ^ 2) : ℝ) : ℂ) := by
      have i3 : Continuous fun t : ℝ ↦ 1 / (((r : ℝ) : ℂ) + t * I) :=
        continuous_const.div (by fun_prop) n3
      have i4 : Continuous fun t : ℝ ↦ 1 / (((-r : ℝ) : ℂ) + t * I) :=
        continuous_const.div (by fun_prop) n4
      rw [← mul_sub, ← intervalIntegral.integral_sub (i3.intervalIntegrable _ _)
        (i4.intervalIntegrable _ _),
        ← intervalIntegral.integral_ofReal]
      congr 1
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have h1 : (r : ℂ) ^ 2 + (t : ℂ) ^ 2 ≠ 0 := by
        have : (0 : ℝ) < r ^ 2 + t ^ 2 := by positivity
        exact_mod_cast this.ne'
      have h2 := mul_ne_zero (n3 t) (n4 t)
      rw [div_sub_div _ _ (n3 t) (n4 t)]
      push_cast at h2 ⊢
      rw [div_eq_div_iff h2 h1]
      linear_combination (-2 * r * t ^ 2) * hI
    unfold squareBdry
    simp only [e1, e2, e3, e4]
    rw [add_sub_assoc, hA, hB, ofReal_add, mul_add]
  rw [hE]
  refine mul_ne_zero Complex.I_ne_zero ?_
  exact_mod_cast (add_pos hpos1 hpos2).ne'

/- Vanishing of the boundary integrals of difference quotients when the jump across the real
axis tends to zero in mean. -/
private theorem OffRealFamily.squareBdry_slope_eq_zero (hC : OffRealFamily C U B) (hUo : IsOpen U)
    (hr : 0 < r) (hU : ∀ z : ℂ, |z.re - E₀| ≤ r → |z.im| ≤ r → z ∈ U) {ε : ℕ → ℝ}
    (hε : ∀ n, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0))
    (hj : Tendsto (fun n ↦ ∫ x in (0 : ℝ)..1, ∫ s in (E₀ - r)..(E₀ + r),
      ‖C x (s + ε n * I) - C x (s + (-ε n : ℝ) * I)‖) atTop (𝓝 0))
    {z : ℂ} (hz : z ∈ ball (E₀ : ℂ) (r / 2)) (hz0 : z.im ≠ 0) :
    ∀ x ∈ Icc (0 : ℝ) 1, squareBdry (fun ζ ↦ (C x ζ - C x z) / (ζ - z)) E₀ r = 0 := by
  have hz' := hz
  rw [mem_ball, dist_eq_norm] at hz'
  have hz1 : |z.re - E₀| ≤ r / 2 := by
    have := ((Complex.abs_re_le_norm (z - E₀)).trans_lt hz').le
    simpa using this
  have hz2 : |z.im| ≤ r / 2 := by
    have := ((Complex.abs_im_le_norm (z - E₀)).trans_lt hz').le
    simpa using this
  have hzU : z ∈ U := hU z (by linarith) (by linarith)
  have him : 0 < |z.im| := abs_pos.mpr hz0
  set Q : ℝ → ℂ := fun x ↦ squareBdry (fun ζ ↦ (C x ζ - C x z) / (ζ - z)) E₀ r with hQ
  have hCz : Continuous fun x ↦ C x z :=
    hC.cont.comp_continuous (f := fun x : ℝ ↦ ((x, z) : ℝ × ℂ)) (by fun_prop)
      (fun x ↦ ⟨mem_univ _, hzU, hz0⟩)
  have hC' : OffRealFamily (fun x ζ ↦ C x ζ - C x z) U (B + B) := by
    refine ⟨hC.cont.sub (hCz.comp continuous_fst).continuousOn,
      fun x ↦ (hC.diff x).sub_const _, fun x ζ hζ hζ0 ↦ ?_⟩
    exact (norm_sub_le _ _).trans (add_le_add (hC.bound x ζ hζ hζ0) (hC.bound x z hzU hz0))
  have hQc : Continuous Q :=
    (hC'.squareBdry_div hr hU).1.comp_continuous (f := fun x : ℝ ↦ ((x, z) : ℝ × ℂ))
      (by fun_prop) (fun x ↦ ⟨mem_univ _, hz⟩)
  set K : ℝ := 32 * r * B / |z.im| ^ 2 + 16 * B / r with hK
  have hle : E₀ - r ≤ E₀ + r := by linarith
  have hbound : ∀ᶠ n in atTop, ∫ x in (0 : ℝ)..1, ‖Q x‖ ≤
      2 / |z.im| * (∫ x in (0 : ℝ)..1, ∫ s in (E₀ - r)..(E₀ + r),
        ‖C x (s + ε n * I) - C x (s + (-ε n : ℝ) * I)‖) + K * ε n := by
    have h1 : ∀ᶠ n in atTop, ε n < |z.im| / 2 := hε0.eventually (gt_mem_nhds (by positivity))
    filter_upwards [h1] with n hn
    have hεr : ε n < r := by linarith
    have hline : ∀ η : ℝ, |η| = ε n → ContinuousOn (fun p : ℝ × ℝ ↦ C p.1 (p.2 + η * I))
        (univ ×ˢ Icc (E₀ - r) (E₀ + r)) := by
      intro η hη
      refine hC.cont.comp (f := fun p : ℝ × ℝ ↦ ((p.1, (p.2 : ℂ) + η * I) : ℝ × ℂ)) (by fun_prop) ?_
      rintro ⟨x, s⟩ ⟨-, hs⟩
      refine ⟨mem_univ _, hU _ ?_ ?_, ?_⟩
      · have : ((s : ℂ) + (η : ℂ) * I).re = s := by simp
        rw [this]
        exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      · simp [hη, hεr.le]
      · have : η ≠ 0 := by
          rintro rfl
          simp at hη
          linarith [hε n]
        simpa using this
    have hεp : |ε n| = ε n := abs_of_pos (hε n)
    have hεm : |-ε n| = ε n := by rw [abs_neg, hεp]
    have hJc : Continuous fun x ↦ ∫ s in (E₀ - r)..(E₀ + r),
        ‖C x (s + ε n * I) - C x (s + (-ε n : ℝ) * I)‖ :=
      continuous_intervalIntegral_param hle ((hline _ hεp).sub (hline _ hεm)).norm
    calc ∫ x in (0 : ℝ)..1, ‖Q x‖
        ≤ ∫ x in (0 : ℝ)..1, (2 / |z.im| * (∫ s in (E₀ - r)..(E₀ + r),
          ‖C x (s + ε n * I) - C x (s + (-ε n : ℝ) * I)‖) + K * ε n) := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (hQc.norm.intervalIntegrable _ _)
            (((hJc.const_mul _).add continuous_const).intervalIntegrable _ _) fun x _ ↦ ?_
          exact norm_squareBdry_slope_le hUo hr hU (hC.diff x) (hC.bound x) hz1 hz2 hz0 (hε n) hn.le
      _ = _ := by
          rw [intervalIntegral.integral_add ((hJc.const_mul _).intervalIntegrable _ _)
            intervalIntegrable_const, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const]
          simp
  have hlim : Tendsto (fun n ↦ 2 / |z.im| * (∫ x in (0 : ℝ)..1, ∫ s in (E₀ - r)..(E₀ + r),
        ‖C x (s + ε n * I) - C x (s + (-ε n : ℝ) * I)‖) + K * ε n) atTop (𝓝 0) := by
    simpa using (hj.const_mul (2 / |z.im|)).add (hε0.const_mul K)
  have hle0 : ∫ x in (0 : ℝ)..1, ‖Q x‖ ≤ 0 := ge_of_tendsto hlim hbound
  intro x hx
  by_contra hne
  have hpos : 0 < ∫ x in (0 : ℝ)..1, ‖Q x‖ :=
    intervalIntegral.integral_pos one_pos hQc.norm.continuousOn (fun _ _ ↦ norm_nonneg _)
      ⟨x, hx, norm_pos_iff.mpr hne⟩
  linarith

/-- **Gluing across the real axis.** Let `C x`, `x ∈ ℝ`, be a family of functions on an open set
`U`, `1`-periodic in `x`, which off the real axis are jointly continuous, holomorphic and bounded.
Let `U` contain the closed square of half-side `r > 0` centred at the real point `E₀`. If along some
sequence `ε n > 0` tending to zero the integral of `‖C x (s + i ε n) - C x (s - i ε n)‖` over
`x ∈ [0, 1]` and `s ∈ [E₀ - r, E₀ + r]` tends to zero, then on some disc centred at `E₀` all `C x`
agree off the real axis with holomorphic functions which are jointly continuous and `1`-periodic in
`x`. -/
theorem OffRealFamily.exists_extension (hC : OffRealFamily C U B) (hUo : IsOpen U)
    (hr : 0 < r) (hU : ∀ z : ℂ, |z.re - E₀| ≤ r → |z.im| ≤ r → z ∈ U)
    (hper : ∀ x, C (x + 1) = C x) {ε : ℕ → ℝ}
    (hε : ∀ n, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0))
    (hj : Tendsto (fun n ↦ ∫ x in (0 : ℝ)..1, ∫ s in (E₀ - r)..(E₀ + r),
      ‖C x (s + ε n * I) - C x (s + (-ε n : ℝ) * I)‖) atTop (𝓝 0)) :
    ∃ ρ > 0, ρ ≤ r / 2 ∧ ∃ D : ℝ → ℂ → ℂ,
      ContinuousOn (fun p : ℝ × ℂ ↦ D p.1 p.2) (univ ×ˢ ball (E₀ : ℂ) ρ) ∧
      (∀ x, DifferentiableOn ℂ (D x) (ball (E₀ : ℂ) ρ)) ∧ (∀ x, D (x + 1) = D x) ∧
      ∀ x, ∀ z ∈ ball (E₀ : ℂ) ρ, z.im ≠ 0 → D x z = C x z := by
  have h1 := (offRealFamily_one U).squareBdry_div hr hU
  have hW : ContinuousAt (fun z ↦ squareBdry (fun ζ ↦ 1 / (ζ - z)) E₀ r) (E₀ : ℂ) :=
    (h1.2 0).continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))
  have hW0 := hW.eventually_ne (squareBdry_one_ne_zero (E₀ := E₀) hr)
  obtain ⟨ρ', hρ', hρ'W⟩ := Metric.eventually_nhds_iff_ball.mp hW0
  have hsub : ball (E₀ : ℂ) (min ρ' (r / 2)) ⊆ ball (E₀ : ℂ) (r / 2) :=
    ball_subset_ball (min_le_right _ _)
  have hne : ∀ z ∈ ball (E₀ : ℂ) (min ρ' (r / 2)),
      squareBdry (fun ζ ↦ 1 / (ζ - z)) E₀ r ≠ 0 := fun z hz ↦
    hρ'W z (ball_subset_ball (min_le_left _ _) hz)
  have h2 := hC.squareBdry_div hr hU
  refine ⟨min ρ' (r / 2), lt_min hρ' (by positivity), min_le_right _ _,
    fun x z ↦ squareBdry (fun ζ ↦ C x ζ / (ζ - z)) E₀ r / squareBdry (fun ζ ↦ 1 / (ζ - z)) E₀ r,
    ?_, ?_, ?_, ?_⟩
  · refine (h2.1.mono (prod_mono_right hsub)).div ?_ fun p hp ↦ hne p.2 hp.2
    exact (((h1.2 0).continuousOn.mono hsub).comp continuousOn_snd fun p hp ↦ hp.2)
  · intro x
    exact ((h2.2 x).mono hsub).div ((h1.2 0).mono hsub) fun z hz ↦ hne z hz
  · intro x
    simp only [hper x]
  · intro x z hz hz0
    have hCper : Function.Periodic C 1 := hper
    obtain ⟨y, hy, hxy⟩ := hCper.exists_mem_Ico₀ one_pos x
    beta_reduce
    rw [hxy]
    have h3 := hC.squareBdry_slope_eq_zero hUo hr hU hε hε0 hj (hsub hz) hz0 y ⟨hy.1, hy.2.le⟩
    rw [hC.squareBdry_sub_const hr hU y (C y z) (hsub hz)] at h3
    rw [div_eq_iff (hne z hz)]
    exact sub_eq_zero.mp h3

end Family

end MathlibExt.Analysis.OperatorTheory.AlmostMathieu
