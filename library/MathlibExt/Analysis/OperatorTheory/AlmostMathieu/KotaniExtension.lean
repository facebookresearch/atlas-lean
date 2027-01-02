/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.OperatorTheory.AlmostMathieu.Gluing
public import MathlibExt.Analysis.OperatorTheory.AlmostMathieu.KotaniInequality

/-!
# Analytic continuation of the Weyl function across an interval of zero Lyapunov exponent

If the Lyapunov exponent `L (E + i ε)` tends to `0` as `ε ↓ 0` for almost every energy `E` of an
interval, then the Weyl function of the right half-line extends holomorphically across the
interval, with values in the upper half-plane, and its extension to the lower half-plane is the
reflected Weyl function of the left half-line.
-/

@[expose] public section

open Filter Topology Complex Set MeasureTheory Metric
open scoped ComplexConjugate

namespace MathlibExt.Analysis.OperatorTheory.AlmostMathieu

/-- If `f` has the complex derivative `f'` at `conj z`, then `w ↦ conj (f (conj w))` has the complex
derivative `conj f'` at `z`. -/
theorem hasDerivAt_conj_conj {f : ℂ → ℂ} {f' z : ℂ} (h : HasDerivAt f f' (conj z)) :
    HasDerivAt (fun w ↦ conj (f (conj w))) (conj f') z := by
  have := h.conj_conj
  rw [Complex.conj_conj] at this
  exact this

section

variable {v : ℝ → ℝ} {B : ℝ} {α : ℝ}

/-- Let `v` be continuous, `1`-periodic and bounded, let `E` be real and let `t > 0`. The function
`ε ↦ L (E + i ε)`, where `L` is the Lyapunov exponent, has at `t` the derivative
`Im ∫₀¹ G x (E + i t) dx`, where `G` is the diagonal Green function. -/
theorem hasDerivAt_lyap (hv : Continuous v) (hp : Function.Periodic v 1)
    (hB : ∀ x, |v x| ≤ B) (α E : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun ε : ℝ ↦ lyap v α (E + ε * I))
      (∫ x in (0 : ℝ)..1, greenG v α x (E + t * I)).im t := by
  have hz : 0 < ((E : ℂ) + t * I).im := by simpa using ht
  have h1 := hasDerivAt_logMean hv hp hB α hz
  have h2 : HasDerivAt (fun ε : ℂ ↦ (E : ℂ) + ε * I) I (t : ℂ) := by
    simpa using ((hasDerivAt_id (t : ℂ)).mul_const I).const_add (E : ℂ)
  have h3 : HasDerivAt (logMean v α ∘ fun ε : ℂ ↦ (E : ℂ) + ε * I)
      ((∫ x in (0 : ℝ)..1, greenG v α x (E + t * I)) * I) (t : ℂ) :=
    HasDerivAt.comp (t : ℂ) h1 h2
  have h4 := h3.real_of_complex.neg
  have h5 : -((∫ x in (0 : ℝ)..1, greenG v α x (E + t * I)) * I).re =
      (∫ x in (0 : ℝ)..1, greenG v α x (E + t * I)).im := by simp
  rw [h5] at h4
  refine h4.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with ε hε
  rw [Pi.neg_apply, Function.comp_apply, logMean_re hv hB α (by simpa using hε), neg_neg]

private theorem greenMean_im_nonneg (hv : Continuous v) (hB : ∀ x, |v x| ≤ B) (α : ℝ) {z : ℂ}
    (hz : 0 < z.im) : 0 ≤ (∫ x in (0 : ℝ)..1, greenG v α x z).im := by
  have hcG : Continuous fun x ↦ greenG v α x z :=
    continuous_of_continuousOn_prod (continuousOn_greenG_prod hv hB α) hz
  have h3 := Complex.imCLM.intervalIntegral_comp_comm (hcG.intervalIntegrable (μ := volume) 0 1)
  simp only [Complex.imCLM_apply] at h3
  rw [← h3]
  exact intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ (greenG_im_pos hB α x hz).le

/-- Let `v` be continuous, `1`-periodic and bounded, let `E` be real and let `0 < s ≤ t`. The
Lyapunov exponent at `E + i s` is at most the one at `E + i t`. -/
theorem lyap_mono (hv : Continuous v) (hp : Function.Periodic v 1)
    (hB : ∀ x, |v x| ≤ B) (α E : ℝ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    lyap v α (E + s * I) ≤ lyap v α (E + t * I) := by
  have h1 : MonotoneOn (fun ε : ℝ ↦ lyap v α (E + ε * I)) (Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
    · exact fun ε hε ↦ (hasDerivAt_lyap hv hp hB α E hε).continuousAt.continuousWithinAt
    · rw [interior_Ioi]
      exact fun ε hε ↦ (hasDerivAt_lyap hv hp hB α E hε).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro ε hε
      rw [(hasDerivAt_lyap hv hp hB α E hε).deriv]
      have hε' : (0 : ℝ) < ε := hε
      exact greenMean_im_nonneg hv hB α (by simpa using hε')
  exact h1 hs (hs.trans_le hst) hst

/-- Let `v` be continuous and bounded by `B`, and let `0 < ε ≤ 1`. If `Im z ≥ ε` and `‖z‖ ≤ R`, then
the Lyapunov exponent at `z` is at most `-log (imLower ε (R + B))`. -/
theorem lyap_le (hv : Continuous v) (hB : ∀ x, |v x| ≤ B) (α : ℝ) {z : ℂ} {ε R : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hz : ε ≤ z.im) (hR : ‖z‖ ≤ R) :
    lyap v α z ≤ -Real.log (imLower ε (R + B)) := by
  have hz0 : 0 < z.im := hε.trans_le hz
  have hB0 : 0 ≤ R + B :=
    add_nonneg ((norm_nonneg _).trans hR) ((abs_nonneg _).trans (hB 0))
  have hc : Continuous fun x ↦ Real.log ‖weylM v α x z‖ :=
    (continuous_weylM_left hv hB α hz0).norm.log
      fun x ↦ (norm_pos_iff.mpr (weylM_ne_zero hB α x hz0)).ne'
  have h1 : ∫ _x in (0 : ℝ)..1, Real.log (imLower ε (R + B)) ≤
      ∫ x in (0 : ℝ)..1, Real.log ‖weylM v α x z‖ := by
    refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
      (hc.intervalIntegrable _ _) fun x _ ↦ ?_
    refine Real.log_le_log (imLower_pos hε hB0) ?_
    exact (imLower_le_im_weylM hB α x hε hε1 hz hR).trans
      ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  rw [intervalIntegral.integral_const] at h1
  simp only [sub_zero, one_smul] at h1
  unfold lyap
  linarith

private theorem continuousOn_lyap (hv : Continuous v) (hB : ∀ x, |v x| ≤ B)
    (hp : Function.Periodic v 1) (α : ℝ) : ContinuousOn (lyap v α) {z | 0 < z.im} := by
  have h1 : ContinuousOn (fun z ↦ -(logMean v α z).re) {z | 0 < z.im} := by
    refine (Complex.continuous_re.comp_continuousOn fun z hz ↦ ?_).neg
    exact (hasDerivAt_logMean hv hp hB α hz).continuousAt.continuousWithinAt
  refine h1.congr fun z hz ↦ ?_
  change lyap v α z = -(logMean v α z).re
  rw [logMean_re hv hB α hz, neg_neg]

/- Convergence in mean of the Lyapunov exponent to zero from almost everywhere convergence. -/
private theorem tendsto_integral_lyap (hv : Continuous v) (hB : ∀ x, |v x| ≤ B)
    (hp : Function.Periodic v 1) (α : ℝ) {a b : ℝ} (hab : a ≤ b)
    (hL : ∀ᵐ E : ℝ, E ∈ Icc a b →
      Tendsto (fun ε : ℝ ↦ lyap v α (E + ε * I)) (𝓝[>] 0) (𝓝 0)) {ε : ℕ → ℝ}
    (hε : ∀ n, 0 < ε n) (hε1 : ∀ n, ε n ≤ 1) (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ E in a..b, lyap v α (E + ε n * I)) atTop (𝓝 0) := by
  have hzero : ∫ _E in a..b, (0 : ℝ) = 0 := by simp
  rw [← hzero]
  have hεw : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hε0, Eventually.of_forall hε⟩
  set R : ℝ := max |a| |b| + 1 with hR
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ -Real.log (imLower 1 (R + B))) ?_ ?_ intervalIntegrable_const ?_
  · refine Eventually.of_forall fun n ↦ Continuous.aestronglyMeasurable ?_
    exact (continuousOn_lyap hv hB hp α).comp_continuous (by fun_prop)
      fun E ↦ by simpa using hε n
  · refine Eventually.of_forall fun n ↦ Eventually.of_forall fun E hE ↦ ?_
    rw [uIoc_of_le hab] at hE
    have h1 : 0 ≤ lyap v α (E + ε n * I) := lyap_nonneg hv hp hB α (by simpa using hε n)
    rw [Real.norm_eq_abs, abs_of_nonneg h1]
    refine (lyap_mono hv hp hB α E (hε n) (hε1 n)).trans ?_
    refine lyap_le hv hB α one_pos le_rfl (by simp) ?_
    calc ‖(E : ℂ) + (1 : ℝ) * I‖ ≤ ‖(E : ℂ)‖ + ‖((1 : ℝ) : ℂ) * I‖ := norm_add_le _ _
      _ = |E| + 1 := by simp
      _ ≤ R := by
        rw [hR]
        gcongr
        exact abs_le_max_abs_abs hE.1.le hE.2
  · filter_upwards [hL] with E hE hE'
    rw [uIoc_of_le hab] at hE'
    exact (hE ⟨hE'.1.le, hE'.2⟩).comp hεw

end

/-- The function equal to `f z` above the real axis and to the complex conjugate of `g (conj z)`
elsewhere. -/
noncomputable def twoSided (f g : ℂ → ℂ) (z : ℂ) : ℂ :=
  if 0 < z.im then f z else conj (g (conj z))

private theorem twoSided_of_pos {f g : ℂ → ℂ} {z : ℂ} (hz : 0 < z.im) : twoSided f g z = f z := by
  simp [twoSided, hz]

private theorem twoSided_of_neg {f g : ℂ → ℂ} {z : ℂ} (hz : z.im < 0) :
    twoSided f g z = conj (g (conj z)) := by
  simp [twoSided, hz.le]

private theorem offRealFamily_twoSided {f g : ℝ → ℂ → ℂ} {U : Set ℂ} {B : ℝ}
    (hUc : ∀ z ∈ U, conj z ∈ U)
    (hf : ContinuousOn (fun p : ℝ × ℂ ↦ f p.1 p.2) (univ ×ˢ {z | 0 < z.im}))
    (hg : ContinuousOn (fun p : ℝ × ℂ ↦ g p.1 p.2) (univ ×ˢ {z | 0 < z.im}))
    (hfd : ∀ x, DifferentiableOn ℂ (f x) {z | 0 < z.im})
    (hgd : ∀ x, DifferentiableOn ℂ (g x) {z | 0 < z.im})
    (hfb : ∀ x, ∀ z ∈ U, 0 < z.im → ‖f x z‖ ≤ B) (hgb : ∀ x, ∀ z ∈ U, 0 < z.im → ‖g x z‖ ≤ B) :
    OffRealFamily (fun x ↦ twoSided (f x) (g x)) U B := by
  have hup : IsOpen {z : ℂ | 0 < z.im} := isOpen_upper
  have hlo : IsOpen {z : ℂ | z.im < 0} := isOpen_lt Complex.continuous_im continuous_const
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, z⟩ ⟨-, -, hz⟩
    apply ContinuousAt.continuousWithinAt
    rcases lt_or_gt_of_ne (show z.im ≠ 0 from hz) with h | h
    · have hcz : ((x, conj z) : ℝ × ℂ) ∈ (univ : Set ℝ) ×ˢ {z : ℂ | 0 < z.im} :=
        ⟨mem_univ _, by simpa using h⟩
      have h1 : ContinuousAt (fun p : ℝ × ℂ ↦ g p.1 p.2) (x, conj z) :=
        hg.continuousAt ((isOpen_univ.prod hup).mem_nhds hcz)
      have h2 : ContinuousAt (fun p : ℝ × ℂ ↦ ((p.1, conj p.2) : ℝ × ℂ)) (x, z) := by
        have : Continuous fun p : ℝ × ℂ ↦ ((p.1, conj p.2) : ℝ × ℂ) :=
          continuous_fst.prodMk (Complex.continuous_conj.comp continuous_snd)
        exact this.continuousAt
      have h3 : ContinuousAt (fun p : ℝ × ℂ ↦ conj (g p.1 (conj p.2))) (x, z) :=
        Complex.continuous_conj.continuousAt.comp
          (ContinuousAt.comp (f := fun p : ℝ × ℂ ↦ ((p.1, conj p.2) : ℝ × ℂ))
            (g := fun p : ℝ × ℂ ↦ g p.1 p.2) h1 h2)
      refine h3.congr ?_
      filter_upwards [(isOpen_univ.prod hlo).mem_nhds
        (show ((x, z) : ℝ × ℂ) ∈ (univ : Set ℝ) ×ˢ {z : ℂ | z.im < 0} from ⟨mem_univ _, h⟩)]
        with p hp
      exact (twoSided_of_neg hp.2).symm
    · have hcz : ((x, z) : ℝ × ℂ) ∈ (univ : Set ℝ) ×ˢ {z : ℂ | 0 < z.im} := ⟨mem_univ _, h⟩
      have h1 : ContinuousAt (fun p : ℝ × ℂ ↦ f p.1 p.2) (x, z) :=
        hf.continuousAt ((isOpen_univ.prod hup).mem_nhds hcz)
      refine h1.congr ?_
      filter_upwards [(isOpen_univ.prod hup).mem_nhds hcz] with p hp
      exact (twoSided_of_pos hp.2).symm
  · rintro x z ⟨-, hz⟩
    apply DifferentiableAt.differentiableWithinAt
    rcases lt_or_gt_of_ne (show z.im ≠ 0 from hz) with h | h
    · have h1 : DifferentiableAt ℂ (g x) (conj z) :=
        (hgd x).differentiableAt (hup.mem_nhds (by simpa using h))
      have h2 := (hasDerivAt_conj_conj h1.hasDerivAt).differentiableAt
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [hlo.mem_nhds h] with w hw
      exact twoSided_of_neg hw
    · refine ((hfd x).differentiableAt (hup.mem_nhds h)).congr_of_eventuallyEq ?_
      filter_upwards [hup.mem_nhds h] with w hw
      exact twoSided_of_pos hw
  · intro x z hz hz0
    rcases lt_or_gt_of_ne hz0 with h | h
    · rw [twoSided_of_neg h, RCLike.norm_conj]
      exact hgb x _ (hUc z hz) (by simpa using h)
    · rw [twoSided_of_pos h]
      exact hfb x z hz h

/-- The open square of half-side `r` centred at the real point `E₀`. -/
def openSquare (E₀ r : ℝ) : Set ℂ := {z | |z.re - E₀| < r ∧ |z.im| < r}

private theorem isOpen_openSquare (E₀ r : ℝ) : IsOpen (openSquare E₀ r) :=
  (isOpen_lt (f := fun z : ℂ ↦ |z.re - E₀|) (g := fun _ ↦ r) (by fun_prop) (by fun_prop)).inter
    (isOpen_lt (f := fun z : ℂ ↦ |z.im|) (g := fun _ ↦ r) (by fun_prop) (by fun_prop))

private theorem conj_mem_openSquare {E₀ r : ℝ} {z : ℂ} (hz : z ∈ openSquare E₀ r) :
    conj z ∈ openSquare E₀ r := by
  simpa [openSquare] using hz

section

variable {v : ℝ → ℝ} {B : ℝ} {α : ℝ}

private theorem norm_logMean_le (hv : Continuous v) (hB : ∀ x, |v x| ≤ B)
    (hp : Function.Periodic v 1) (α : ℝ) {E₀ : ℝ} {z : ℂ} (hz : z ∈ openSquare E₀ 1)
    (hz0 : 0 < z.im) :
    ‖logMean v α z‖ ≤ -Real.log (imLower 1 (|E₀| + 2 + B)) + Real.pi := by
  have h1 : lyap v α z ≤ -Real.log (imLower 1 (|E₀| + 2 + B)) := by
    have hz' : z = (z.re : ℂ) + (z.im : ℝ) * I := (Complex.re_add_im z).symm
    have him : z.im ≤ 1 := ((le_abs_self _).trans_lt hz.2).le
    rw [hz']
    refine (lyap_mono hv hp hB α z.re hz0 him).trans ?_
    refine lyap_le hv hB α one_pos le_rfl (by simp) ?_
    calc ‖(z.re : ℂ) + (1 : ℝ) * I‖ ≤ ‖(z.re : ℂ)‖ + ‖((1 : ℝ) : ℂ) * I‖ := norm_add_le _ _
      _ = |z.re| + 1 := by simp
      _ ≤ |E₀| + 2 := by
        have h2 := hz.1.le
        have h3 : |z.re| ≤ |z.re - E₀| + |E₀| := by
          calc |z.re| = |(z.re - E₀) + E₀| := by ring_nf
            _ ≤ |z.re - E₀| + |E₀| := abs_add_le _ _
        linarith
  have h2 : |(logMean v α z).re| ≤ -Real.log (imLower 1 (|E₀| + 2 + B)) := by
    rw [logMean_re hv hB α hz0, abs_neg, abs_of_nonneg (lyap_nonneg hv hp hB α hz0)]
    exact h1
  have h3 : |(logMean v α z).im| ≤ Real.pi := by
    have hc : Continuous fun x ↦ Complex.log (weylM v α x z) :=
      (continuous_weylM_left hv hB α hz0).clog fun x ↦ weylM_mem_slitPlane hB α x hz0
    have h4 := Complex.imCLM.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 1)
    simp only [Complex.imCLM_apply, Complex.log_im] at h4
    rw [logMean, ← h4, ← Real.norm_eq_abs]
    have h5 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (f := fun x ↦ (weylM v α x z).arg) (C := Real.pi) fun x _ ↦ Complex.abs_arg_le_pi _
    simpa using h5
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add h2 h3)

/- Holomorphic extension of the mean logarithm of the Weyl function across an interval on which
the Lyapunov exponent vanishes. -/
private theorem exists_logMean_extension (hv : Continuous v) (hB : ∀ x, |v x| ≤ B)
    (hp : Function.Periodic v 1) (α : ℝ) {a b : ℝ}
    (hL : ∀ᵐ E : ℝ, E ∈ Icc a b →
      Tendsto (fun ε : ℝ ↦ lyap v α (E + ε * I)) (𝓝[>] 0) (𝓝 0)) {E₀ : ℝ} (hE₀ : E₀ ∈ Ioo a b) :
    ∃ ρ > 0, ∃ D : ℂ → ℂ, DifferentiableOn ℂ D (ball (E₀ : ℂ) ρ) ∧
      (∀ z ∈ ball (E₀ : ℂ) ρ, 0 < z.im → D z = logMean v α z) ∧
      ∀ z ∈ ball (E₀ : ℂ) ρ, z.im < 0 → D z = -conj (logMean v α (conj z)) := by
  obtain ⟨r, hr, hr1, hra, hrb⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ a ≤ E₀ - r ∧ E₀ + r ≤ b := by
    refine ⟨min (1 / 2) (min (E₀ - a) (b - E₀)), ?_, ?_, ?_, ?_⟩
    · exact lt_min (by norm_num) (lt_min (by linarith [hE₀.1]) (by linarith [hE₀.2]))
    · exact (min_le_left _ _).trans_lt (by norm_num)
    · linarith [(min_le_right (1 / 2 : ℝ) (min (E₀ - a) (b - E₀))).trans (min_le_left _ _)]
    · linarith [(min_le_right (1 / 2 : ℝ) (min (E₀ - a) (b - E₀))).trans (min_le_right _ _)]
  set f : ℂ → ℂ := logMean v α with hf
  set g : ℂ → ℂ := fun z ↦ -logMean v α z with hg
  set C : ℝ := -Real.log (imLower 1 (|E₀| + 2 + B)) + Real.pi with hC
  have hfd : DifferentiableOn ℂ f {z | 0 < z.im} := fun z hz ↦
    (hasDerivAt_logMean hv hp hB α hz).differentiableAt.differentiableWithinAt
  have hfam : OffRealFamily (fun _ : ℝ ↦ twoSided f g) (openSquare E₀ 1) C := by
    refine offRealFamily_twoSided (f := fun _ ↦ f) (g := fun _ ↦ g)
      (fun z hz ↦ conj_mem_openSquare hz) ?_ ?_ (fun _ ↦ hfd) (fun _ ↦ hfd.neg) ?_ ?_
    · exact hfd.continuousOn.comp continuousOn_snd fun p hp ↦ hp.2
    · exact hfd.neg.continuousOn.comp continuousOn_snd fun p hp ↦ hp.2
    · exact fun _ z hz hz0 ↦ norm_logMean_le hv hB hp α hz hz0
    · intro _ z hz hz0
      rw [hg]
      beta_reduce
      rw [norm_neg]
      exact norm_logMean_le hv hB hp α hz hz0
  have hsq : ∀ z : ℂ, |z.re - E₀| ≤ r → |z.im| ≤ r → z ∈ openSquare E₀ 1 := fun z h1 h2 ↦
    ⟨h1.trans_lt hr1, h2.trans_lt hr1⟩
  have hεpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n ↦ Nat.one_div_pos_of_nat
  have hε1 : ∀ n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := fun n ↦ by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hL' : ∀ᵐ E : ℝ, E ∈ Icc (E₀ - r) (E₀ + r) →
      Tendsto (fun ε : ℝ ↦ lyap v α (E + ε * I)) (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [hL] with E hE hE'
    exact hE ⟨hra.trans hE'.1, hE'.2.trans hrb⟩
  have hlim := tendsto_integral_lyap hv hB hp α (show E₀ - r ≤ E₀ + r by linarith) hL' hεpos hε1
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hjump : ∀ n : ℕ, ∀ s : ℝ,
      ‖twoSided f g (s + (1 / ((n : ℝ) + 1) : ℝ) * I) -
        twoSided f g (s + (-(1 / ((n : ℝ) + 1)) : ℝ) * I)‖ =
      2 * lyap v α (s + (1 / ((n : ℝ) + 1) : ℝ) * I) := by
    intro n s
    obtain ⟨e, he⟩ : ∃ e : ℝ, e = 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
    have hepos : 0 < e := he ▸ hεpos n
    rw [← he]
    have h1 : 0 < ((s : ℂ) + (e : ℝ) * I).im := by simpa using hepos
    have h2 : ((s : ℂ) + (-e : ℝ) * I).im < 0 := by simpa using hepos
    have h3 : conj ((s : ℂ) + (-e : ℝ) * I) = (s : ℂ) + (e : ℝ) * I := by simp
    rw [twoSided_of_pos h1, twoSided_of_neg h2, h3, hf, hg]
    beta_reduce
    rw [map_neg, sub_neg_eq_add, Complex.add_conj, logMean_re hv hB α h1, Complex.norm_real,
      Real.norm_eq_abs, mul_neg, abs_neg, abs_of_nonneg]
    have := lyap_nonneg hv hp hB α h1
    positivity
  obtain ⟨ρ, hρ, -, D, -, hDd, -, hD⟩ := hfam.exists_extension (isOpen_openSquare E₀ 1) hr hsq
    (fun _ ↦ rfl) hεpos tendsto_one_div_add_atTop_nhds_zero_nat (by
      simp only [hjump, intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
        sub_zero, one_smul]
      simpa using hlim.const_mul 2)
  refine ⟨ρ, hρ, D 0, hDd 0, fun z hz hz0 ↦ ?_, fun z hz hz0 ↦ ?_⟩
  · rw [hD 0 z hz hz0.ne', twoSided_of_pos hz0]
  · rw [hD 0 z hz hz0.ne, twoSided_of_neg hz0, hg]
    exact map_neg _ _

/- A holomorphic function which is imaginary on a real interval has an imaginary derivative. -/
private theorem deriv_re_eq_zero {D : ℂ → ℂ} {E₀ ρ : ℝ}
    (hD : DifferentiableOn ℂ D (ball (E₀ : ℂ) ρ))
    (h : ∀ s : ℝ, (s : ℂ) ∈ ball (E₀ : ℂ) ρ → (D s).re = 0) :
    ∀ s : ℝ, (s : ℂ) ∈ ball (E₀ : ℂ) ρ → (deriv D s).re = 0 := by
  intro s hs
  have h1 : HasDerivAt (fun x : ℝ ↦ (D x).re) (deriv D s).re s :=
    (hD.differentiableAt (isOpen_ball.mem_nhds hs)).hasDerivAt.real_of_complex
  have h2 : HasDerivAt (fun x : ℝ ↦ (D x).re) 0 s := by
    refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
    have hc : ContinuousAt (fun x : ℝ ↦ (x : ℂ)) s := Complex.continuous_ofReal.continuousAt
    filter_upwards [hc (isOpen_ball.mem_nhds hs)] with x hx
    exact h x hx
  exact h1.unique h2

/- Near an interval of zero Lyapunov exponent, `L / ε - ∂ L / ∂ ε = O(ε²)`. -/
private theorem exists_kappa_bound (hv : Continuous v) (hB : ∀ x, |v x| ≤ B)
    (hp : Function.Periodic v 1) (α : ℝ) {a b : ℝ}
    (hL : ∀ᵐ E : ℝ, E ∈ Icc a b →
      Tendsto (fun ε : ℝ ↦ lyap v α (E + ε * I)) (𝓝[>] 0) (𝓝 0)) {E₀ : ℝ} (hE₀ : E₀ ∈ Ioo a b) :
    ∃ ρ > 0, ∃ C, 0 ≤ C ∧ ∀ E : ℝ, |E - E₀| < ρ → ∀ ε ∈ Ioo 0 ρ,
      lyap v α (E + ε * I) / ε - (∫ x in (0 : ℝ)..1, greenG v α x (E + ε * I)).im ≤ C * ε ^ 2 := by
  obtain ⟨ρ₀, hρ₀, D, hDd, hDu, hDl⟩ := exists_logMean_extension hv hB hp α hL hE₀
  have hD1 : DifferentiableOn ℂ (deriv D) (ball (E₀ : ℂ) ρ₀) := hDd.deriv isOpen_ball
  have hD2 : DifferentiableOn ℂ (deriv (deriv D)) (ball (E₀ : ℂ) ρ₀) := hD1.deriv isOpen_ball
  have hD3 : DifferentiableOn ℂ (deriv (deriv (deriv D))) (ball (E₀ : ℂ) ρ₀) :=
    hD2.deriv isOpen_ball
  have hre0 : ∀ s : ℝ, (s : ℂ) ∈ ball (E₀ : ℂ) ρ₀ → (D s).re = 0 := by
    intro s hs
    have hDc : ContinuousAt D s := (hDd.differentiableAt (isOpen_ball.mem_nhds hs)).continuousAt
    have t1 : Tendsto (fun ε : ℝ ↦ (s : ℂ) + (ε : ℝ) * I) (𝓝[>] 0) (𝓝 (s : ℂ)) := by
      have : Continuous fun ε : ℝ ↦ (s : ℂ) + (ε : ℝ) * I := by fun_prop
      have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using h
    have t2 : Tendsto (fun ε : ℝ ↦ (s : ℂ) + (-ε : ℝ) * I) (𝓝[>] 0) (𝓝 (s : ℂ)) := by
      have : Continuous fun ε : ℝ ↦ (s : ℂ) + (-ε : ℝ) * I := by fun_prop
      have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using h
    have l1 := hDc.tendsto.comp t1
    have l2 := hDc.tendsto.comp t2
    have l3 : Tendsto (fun ε : ℝ ↦ -conj (D ((s : ℂ) + (ε : ℝ) * I))) (𝓝[>] 0)
        (𝓝 (-conj (D s))) := ((Complex.continuous_conj.tendsto _).comp l1).neg
    have heq : (D ∘ fun ε : ℝ ↦ (s : ℂ) + (-ε : ℝ) * I) =ᶠ[𝓝[>] 0]
        fun ε : ℝ ↦ -conj (D ((s : ℂ) + (ε : ℝ) * I)) := by
      filter_upwards [t1 (isOpen_ball.mem_nhds hs), t2 (isOpen_ball.mem_nhds hs),
        self_mem_nhdsWithin] with ε h1 h2 h3
      have h3' : (0 : ℝ) < ε := h3
      have e1 : 0 < ((s : ℂ) + (ε : ℝ) * I).im := by simpa using h3'
      have e2 : ((s : ℂ) + (-ε : ℝ) * I).im < 0 := by simpa using h3'
      rw [Function.comp_apply, hDl _ h2 e2, hDu _ h1 e1]
      congr 3
      simp
    have h4 := tendsto_nhds_unique (l2.congr' heq) l3
    have h5 := congrArg Complex.re h4
    simp only [Complex.neg_re, Complex.conj_re] at h5
    linarith
  have hre1 := deriv_re_eq_zero hDd hre0
  have hre2 := deriv_re_eq_zero hD1 hre1
  obtain ⟨C, hC⟩ := (isCompact_closedBall (E₀ : ℂ) (ρ₀ / 2)).exists_bound_of_continuousOn
    (hD3.continuousOn.mono (closedBall_subset_ball (by linarith)))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC E₀ (mem_closedBall_self (by positivity)))
  refine ⟨ρ₀ / 4, by positivity, C, hC0, fun E hE ε hε ↦ ?_⟩
  have hmem : ∀ t ∈ Icc (0 : ℝ) ε, (E : ℂ) + t * I ∈ closedBall (E₀ : ℂ) (ρ₀ / 2) := by
    intro t ht
    rw [mem_closedBall, dist_eq_norm]
    calc ‖(E : ℂ) + t * I - E₀‖ = ‖((E - E₀ : ℝ) : ℂ) + t * I‖ := by
          congr 1; push_cast; ring
      _ ≤ ‖((E - E₀ : ℝ) : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
      _ = |E - E₀| + t := by
          rw [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1]
      _ ≤ ρ₀ / 2 := by linarith [ht.2, hε.2]
  have hsub : closedBall (E₀ : ℂ) (ρ₀ / 2) ⊆ ball (E₀ : ℂ) ρ₀ :=
    closedBall_subset_ball (by linarith)
  have hmem' : ∀ t ∈ Icc (0 : ℝ) ε, (E : ℂ) + t * I ∈ ball (E₀ : ℂ) ρ₀ := fun t ht ↦
    hsub (hmem t ht)
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) ε := ⟨le_rfl, hε.1.le⟩
  have hεmem : ε ∈ Icc (0 : ℝ) ε := ⟨hε.1.le, le_rfl⟩
  have hEball : (E : ℂ) ∈ ball (E₀ : ℂ) ρ₀ := by simpa using hmem' 0 h0mem
  have hEcb : (E : ℂ) ∈ closedBall (E₀ : ℂ) (ρ₀ / 2) := by simpa using hmem 0 h0mem
  -- the auxiliary function
  have hline : ∀ (F : ℂ → ℂ), DifferentiableOn ℂ F (ball (E₀ : ℂ) ρ₀) → ∀ t ∈ Icc (0 : ℝ) ε,
      HasDerivAt (fun x : ℝ ↦ (F (E + x * I)).re) (-(deriv F (E + t * I)).im) t ∧
      HasDerivAt (fun x : ℝ ↦ (F (E + x * I)).im) (deriv F (E + t * I)).re t := by
    intro F hF t ht
    have h1 := (hF.differentiableAt (isOpen_ball.mem_nhds (hmem' t ht))).hasDerivAt
    have h2 : HasDerivAt (fun ζ : ℂ ↦ (E : ℂ) + ζ * I) I (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const I).const_add (E : ℂ)
    have h3 : HasDerivAt (F ∘ fun ζ : ℂ ↦ (E : ℂ) + ζ * I) (deriv F (E + t * I) * I) (t : ℂ) :=
      HasDerivAt.comp (t : ℂ) h1 h2
    refine ⟨by simpa using h3.real_of_complex, ?_⟩
    have h4 : HasDerivAt (fun ζ : ℂ ↦ -I * F ((E : ℂ) + ζ * I))
        (-I * (deriv F (E + t * I) * I)) (t : ℂ) := h3.const_mul (-I)
    have h5 := h4.real_of_complex
    have e1 : (-I * (deriv F (E + t * I) * I)) = deriv F (E + t * I) := by
      linear_combination (-(deriv F (E + t * I))) * Complex.I_mul_I
    rw [e1] at h5
    simpa using h5
  set k : ℝ → ℝ := fun t ↦ t * (deriv D (E + t * I)).im + (D (E + t * I)).re with hk
  have hkd : ∀ t ∈ Icc (0 : ℝ) ε,
      HasDerivWithinAt k (t * (deriv (deriv D) (E + t * I)).re) (Icc 0 ε) t := by
    intro t ht
    have h1 := (hline D hDd t ht).1
    have h2 := (hline (deriv D) hD1 t ht).2
    have h3 : HasDerivAt k (1 * (deriv D (E + t * I)).im +
        t * (deriv (deriv D) (E + t * I)).re + -(deriv D (E + t * I)).im) t :=
      ((hasDerivAt_id t).mul h2).add h1
    have h4 : 1 * (deriv D (E + t * I)).im + t * (deriv (deriv D) (E + t * I)).re +
        -(deriv D (E + t * I)).im = t * (deriv (deriv D) (E + t * I)).re := by ring
    rw [h4] at h3
    exact h3.hasDerivWithinAt
  have hkb : ∀ t ∈ Icc (0 : ℝ) ε, ‖t * (deriv (deriv D) (E + t * I)).re‖ ≤ C * ε ^ 2 := by
    intro t ht
    have h1 : ‖deriv (deriv D) (E + t * I) - deriv (deriv D) E‖ ≤
        C * ‖(E : ℂ) + t * I - E‖ := by
      refine Convex.norm_image_sub_le_of_norm_deriv_le (s := closedBall (E₀ : ℂ) (ρ₀ / 2))
        (fun x hx ↦ hD2.differentiableAt (isOpen_ball.mem_nhds (hsub hx))) hC
        (convex_closedBall _ _) hEcb (hmem t ht)
    have h2 : |(deriv (deriv D) (E + t * I)).re| ≤ C * t := by
      calc |(deriv (deriv D) (E + t * I)).re|
          = |(deriv (deriv D) (E + t * I) - deriv (deriv D) E).re| := by
            rw [Complex.sub_re, hre2 E hEball, sub_zero]
        _ ≤ ‖deriv (deriv D) (E + t * I) - deriv (deriv D) E‖ := Complex.abs_re_le_norm _
        _ ≤ C * ‖(E : ℂ) + t * I - E‖ := h1
        _ = C * t := by
            rw [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg ht.1]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1]
    calc t * |(deriv (deriv D) (E + t * I)).re| ≤ ε * (C * ε) :=
          mul_le_mul ht.2 (h2.trans (mul_le_mul_of_nonneg_left ht.2 hC0)) (abs_nonneg _) hε.1.le
      _ = C * ε ^ 2 := by ring
  have hkε := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hkd hkb (convex_Icc 0 ε) h0mem
    hεmem
  have hk0 : k 0 = 0 := by
    simp only [hk, zero_mul, ofReal_zero, add_zero, zero_add]
    exact hre0 E hEball
  rw [hk0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hε.1] at hkε
  have him : 0 < ((E : ℂ) + ε * I).im := by simpa using hε.1
  have e1 : D (E + ε * I) = logMean v α (E + ε * I) := hDu _ (hmem' ε hεmem) him
  have e2 : deriv D (E + ε * I) = ∫ x in (0 : ℝ)..1, greenG v α x (E + ε * I) := by
    refine ((hasDerivAt_logMean hv hp hB α him).congr_of_eventuallyEq ?_).deriv
    filter_upwards [isOpen_ball.mem_nhds (hmem' ε hεmem), isOpen_upper.mem_nhds him] with w h1 h2
    exact hDu w h1 h2
  have e3 : k ε = ε * (∫ x in (0 : ℝ)..1, greenG v α x (E + ε * I)).im -
      lyap v α (E + ε * I) := by
    simp only [hk]
    rw [e2, e1, logMean_re hv hB α him]
    ring
  have h6 := (abs_le.mp hkε).1
  rw [e3] at h6
  have hε0 := hε.1
  rw [div_sub' hε0.ne', div_le_iff₀ hε0]
  linarith

end

/- Exchanging the order of integration over a rectangle for a continuous function. -/
private theorem intervalIntegral_swap_of_continuousOn {h : ℝ → ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b)
    (hcd : c ≤ d) (hh : ContinuousOn (fun p : ℝ × ℝ ↦ h p.1 p.2) (Icc a b ×ˢ Icc c d)) :
    ∫ x in a..b, ∫ s in c..d, h x s = ∫ s in c..d, ∫ x in a..b, h x s := by
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  refine integral_integral_swap ?_
  rw [Measure.prod_restrict]
  have h1 : IntegrableOn (fun p : ℝ × ℝ ↦ h p.1 p.2) (Icc a b ×ˢ Icc c d) (volume.prod volume) :=
    hh.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  exact h1.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

/-- The inverse Cayley transform `i (1 + w) / (1 - w)`. -/
noncomputable def icay (w : ℂ) : ℂ := I * (1 + w) / (1 - w)

private theorem one_sub_ne_zero_of_norm_lt {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := by
  intro h
  rw [← sub_eq_zero.mp h, norm_one] at hw
  exact lt_irrefl _ hw

private theorem icay_cay {m : ℂ} (hm : 0 ≤ m.im) : icay (cay m) = m := by
  have h1 := add_I_ne_zero hm
  have h2 : 1 - (m - I) / (m + I) = 2 * I / (m + I) := by field_simp; ring
  have h3 : 1 + (m - I) / (m + I) = 2 * m / (m + I) := by field_simp; ring
  rw [icay, cay, h2, h3]
  field_simp

private theorem icay_im_pos {w : ℂ} (hw : ‖w‖ < 1) : 0 < (icay w).im := by
  have h1 := one_sub_ne_zero_of_norm_lt hw
  have h2 : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.mpr h1
  have h3 : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
  rw [Complex.sq_norm, Complex.normSq_apply] at h3
  rw [icay, Complex.div_im, ← sub_div]
  refine div_pos ?_ h2
  simp only [mul_im, I_re, add_im, one_im, zero_add, zero_mul, I_im, add_re, one_re, one_mul,
    sub_re, mul_re, zero_sub, sub_im]
  nlinarith

private theorem conj_div_eq_cay (q : ℂ) : conj ((q + I) / (q - I)) = cay (conj q) := by
  rw [cay, map_div₀, map_add, map_sub, Complex.conj_I]
  ring_nf

section

variable {v : ℝ → ℝ} {B : ℝ} {α : ℝ}

/-- The Cayley transform of the Weyl function above the real axis, and of the reflected second
solution `weylStar` of the Riccati recursion below it. -/
noncomputable def cayFamily (v : ℝ → ℝ) (α x : ℝ) : ℂ → ℂ :=
  twoSided (fun z ↦ cay (weylM v α x z)) fun z ↦ (weylStar v α x z + I) / (weylStar v α x z - I)

private theorem weylStar_sub_I_ne_zero (hB : ∀ x, |v x| ≤ B) (α x : ℝ) {z : ℂ} (hz : 0 < z.im) :
    weylStar v α x z - I ≠ 0 := by
  intro h
  have h1 := weylStar_im_neg hB α x hz
  rw [sub_eq_zero.mp h] at h1
  simp at h1
  linarith

private theorem norm_weylStar_div_lt_one (hB : ∀ x, |v x| ≤ B) (α x : ℝ) {z : ℂ} (hz : 0 < z.im) :
    ‖(weylStar v α x z + I) / (weylStar v α x z - I)‖ < 1 := by
  rw [← RCLike.norm_conj, conj_div_eq_cay]
  apply norm_cay_lt_one
  rw [Complex.conj_im]
  linarith [weylStar_im_neg hB α x hz]

/-- If `v` is bounded, then `weylStar v α x` is holomorphic in the upper half-plane. -/
theorem differentiableOn_weylStar (hB : ∀ x, |v x| ≤ B) (α x : ℝ) :
    DifferentiableOn ℂ (weylStar v α x) {z | 0 < z.im} := by
  unfold weylStar
  exact (by fun_prop : Differentiable ℂ fun z : ℂ ↦ (v x : ℂ) - z).differentiableOn.sub
    (differentiableOn_weylM hB (-α) x)

private theorem offRealFamily_cayFamily (hv : Continuous v) (hB : ∀ x, |v x| ≤ B) (α : ℝ)
    (E₀ r : ℝ) : OffRealFamily (cayFamily v α) (openSquare E₀ r) 1 := by
  refine offRealFamily_twoSided (f := fun x z ↦ cay (weylM v α x z))
    (g := fun x z ↦ (weylStar v α x z + I) / (weylStar v α x z - I))
    (fun z hz ↦ conj_mem_openSquare hz) ?_ ?_ ?_ ?_ ?_ ?_
  · exact ((continuousOn_weylM_prod hv hB α).sub continuousOn_const).div
      ((continuousOn_weylM_prod hv hB α).add continuousOn_const)
      fun p hp ↦ add_I_ne_zero (weylM_im_pos hB α p.1 hp.2).le
  · exact ((continuousOn_weylStar_prod hv hB α).add continuousOn_const).div
      ((continuousOn_weylStar_prod hv hB α).sub continuousOn_const)
      fun p hp ↦ weylStar_sub_I_ne_zero hB α p.1 hp.2
  · exact fun x ↦ ((differentiableOn_weylM hB α x).sub_const _).div
      ((differentiableOn_weylM hB α x).add_const _)
      fun z hz ↦ add_I_ne_zero (weylM_im_pos hB α x hz).le
  · exact fun x ↦ ((differentiableOn_weylStar hB α x).add_const _).div
      ((differentiableOn_weylStar hB α x).sub_const _)
      fun z hz ↦ weylStar_sub_I_ne_zero hB α x hz
  · exact fun x z _ hz0 ↦ (norm_cay_lt_one (weylM_im_pos hB α x hz0)).le
  · exact fun x z _ hz0 ↦ (norm_weylStar_div_lt_one hB α x hz0).le

private theorem cayFamily_add_one (hp : Function.Periodic v 1) (α x : ℝ) :
    cayFamily v α (x + 1) = cayFamily v α x := by
  unfold cayFamily
  simp only [weylStar, weylM_add_one hp, hp x]

private theorem cayFamily_jump (v : ℝ → ℝ) (α x s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ‖cayFamily v α x (s + ε * I) - cayFamily v α x (s + (-ε : ℝ) * I)‖ =
      ‖cay (weylM v α x (s + ε * I)) - cay (conj (weylStar v α x (s + ε * I)))‖ := by
  have h1 : 0 < ((s : ℂ) + (ε : ℝ) * I).im := by simpa using hε
  have h2 : ((s : ℂ) + (-ε : ℝ) * I).im < 0 := by simpa using hε
  have h3 : conj ((s : ℂ) + (-ε : ℝ) * I) = (s : ℂ) + (ε : ℝ) * I := by simp
  rw [cayFamily, twoSided_of_pos h1, twoSided_of_neg h2, h3, conj_div_eq_cay]

/- The jump of the Cayley transforms across the real axis is small in mean. -/
private theorem exists_integral_jump_le (hv : Continuous v) (hB : ∀ x, |v x| ≤ B)
    (hp : Function.Periodic v 1) (he : ∀ x, v (-x) = v x) (α : ℝ) {a b : ℝ}
    (hL : ∀ᵐ E : ℝ, E ∈ Icc a b →
      Tendsto (fun ε : ℝ ↦ lyap v α (E + ε * I)) (𝓝[>] 0) (𝓝 0)) {E₀ : ℝ} (hE₀ : E₀ ∈ Ioo a b) :
    ∃ ρ > 0, ρ < 1 ∧ ∃ C, ∀ E : ℝ, |E - E₀| < ρ → ∀ ε ∈ Ioo 0 ρ,
      ∫ x in (0 : ℝ)..1, ‖cay (weylM v α x (E + ε * I)) - cay (conj (weylStar v α x (E + ε * I)))‖
        ≤ C * √ε := by
  obtain ⟨ρ, hρ, C, hC, hκ⟩ := exists_kappa_bound hv hB hp α hL hE₀
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  refine ⟨min ρ (1 / 2), lt_min hρ (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    4 * C + 2 + (B + (|E₀| + 2) + 2) + 2, fun E hE ε hε ↦ ?_⟩
  have hε0 : 0 < ε := hε.1
  have hε1 : ε ≤ 1 := (hε.2.trans_le (min_le_right _ _)).le.trans (by norm_num)
  have him : 0 < ((E : ℂ) + ε * I).im := by simpa using hε0
  have him' : ((E : ℂ) + ε * I).im = ε := by simp
  have hsq : 0 < √ε := Real.sqrt_pos.mpr hε0
  have hsqsq : √ε * √ε = ε := Real.mul_self_sqrt hε0.le
  have hsq1 : √ε ≤ 1 := Real.sqrt_le_one.mpr hε1
  have h1 := integral_norm_cay_sub_cay_le hv hp he hB α him (s := ε * √ε) (by positivity)
  rw [him'] at h1
  refine h1.trans ?_
  have h2 := hκ E (hE.trans_le (min_le_left _ _)) ε ⟨hε0, hε.2.trans_le (min_le_left _ _)⟩
  have hnorm : ‖(E : ℂ) + ε * I‖ ≤ |E₀| + 2 := by
    calc ‖(E : ℂ) + ε * I‖ ≤ ‖(E : ℂ)‖ + ‖(ε : ℂ) * I‖ := norm_add_le _ _
      _ = |E| + ε := by
        rw [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hε0]
      _ ≤ |E₀| + 2 := by
        have h3 : |E| ≤ |E - E₀| + |E₀| := by
          calc |E| = |(E - E₀) + E₀| := by ring_nf
            _ ≤ |E - E₀| + |E₀| := abs_add_le _ _
        have h4 := hE.trans_le (min_le_right _ _)
        linarith
  have t1 : 4 * (lyap v α (E + ε * I) / ε -
      (∫ x in (0 : ℝ)..1, greenG v α x (E + ε * I)).im) / (ε * √ε) ≤ 4 * C * √ε := by
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ 4 * (C * ε ^ 2) := by gcongr
      _ = 4 * C * √ε * (ε * √ε) := by
        rw [show 4 * C * √ε * (ε * √ε) = 4 * C * ε * (√ε * √ε) by ring, hsqsq]; ring
  have t2 : ε * √ε * (2 / ε + B + ‖(E : ℂ) + ε * I‖ + 2) ≤
      2 * √ε + (B + (|E₀| + 2) + 2) * √ε := by
    calc ε * √ε * (2 / ε + B + ‖(E : ℂ) + ε * I‖ + 2)
        = 2 * √ε + ε * √ε * (B + ‖(E : ℂ) + ε * I‖ + 2) := by field_simp; ring
      _ ≤ 2 * √ε + 1 * √ε * (B + (|E₀| + 2) + 2) := by gcongr
      _ = _ := by ring
  have t3 : 2 * ε ≤ 2 * √ε := by
    have : ε ≤ √ε := by
      calc ε = √ε * √ε := hsqsq.symm
        _ ≤ 1 * √ε := by gcongr
        _ = √ε := one_mul _
    linarith
  linarith

/-- `M` extends the Weyl function to the disc of radius `ρ` around the real energy `E₀`: it is
jointly continuous there, holomorphic in the energy, `1`-periodic in the phase, has values in the
upper half-plane and satisfies the Riccati recursion of the Weyl function. Above the real axis it is
the Weyl function, and below it is the reflection of `weylStar`. -/
structure KotExt (v : ℝ → ℝ) (α E₀ ρ : ℝ) (M : ℝ → ℂ → ℂ) : Prop where
  /-- `M x z` is jointly continuous in the phase `x ∈ ℝ` and the energy `z` in the disc. -/
  cont : ContinuousOn (fun p : ℝ × ℂ ↦ M p.1 p.2) (univ ×ˢ ball (E₀ : ℂ) ρ)
  /-- `M x` is complex differentiable on the disc at every phase `x`. -/
  diff : ∀ x, DifferentiableOn ℂ (M x) (ball (E₀ : ℂ) ρ)
  /-- `M x z` has positive imaginary part at every phase `x` and every point `z` of the disc. -/
  im_pos : ∀ x, ∀ z ∈ ball (E₀ : ℂ) ρ, 0 < (M x z).im
  /-- `M` is `1`-periodic in the phase. -/
  per : ∀ x, M (x + 1) = M x
  /-- `M` satisfies the Riccati recursion of the Weyl function at every phase and every point of the
  disc. -/
  ric : ∀ x, ∀ z ∈ ball (E₀ : ℂ) ρ, M x z * (z - v (x + α) + M (x + α) z) = -1
  /-- At the points of the disc above the real axis `M` is the Weyl function. -/
  up : ∀ x, ∀ z ∈ ball (E₀ : ℂ) ρ, 0 < z.im → M x z = weylM v α x z
  /-- At the points `z` of the disc below the real axis `M x z` is the complex conjugate of
  `weylStar v α x (conj z)`. -/
  low : ∀ x, ∀ z ∈ ball (E₀ : ℂ) ρ, z.im < 0 → M x z = conj (weylStar v α x (conj z))

/- A continuous function on a disc centred at a real point which vanishes off the real axis
vanishes. -/
private theorem eq_zero_of_im_ne_zero {F : ℂ → ℂ} {E₀ ρ : ℝ} (hF : ContinuousOn F (ball (E₀ : ℂ) ρ))
    (h : ∀ z ∈ ball (E₀ : ℂ) ρ, z.im ≠ 0 → F z = 0) : ∀ z ∈ ball (E₀ : ℂ) ρ, F z = 0 := by
  intro z hz
  rcases eq_or_ne z.im 0 with h0 | h0
  · have hc : ContinuousAt F z := hF.continuousAt (isOpen_ball.mem_nhds hz)
    have t1 : Tendsto (fun ε : ℝ ↦ z + (ε : ℝ) * I) (𝓝[>] 0) (𝓝 z) := by
      have : Continuous fun ε : ℝ ↦ z + (ε : ℝ) * I := by fun_prop
      have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using h
    have t2 := hc.tendsto.comp t1
    refine tendsto_nhds_unique t2 ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [t1 (isOpen_ball.mem_nhds hz), self_mem_nhdsWithin] with ε h1 h2
    have h2' : (0 : ℝ) < ε := h2
    refine (h _ h1 ?_).symm
    simp [h0, h2'.ne']
  · exact h z hz h0

/-- **Kotani's theorem.** Let `v` be continuous, bounded, `1`-periodic and even, let `α` be real and
`E₀ ∈ (a, b)`. If for almost every `E ∈ [a, b]` the Lyapunov exponent at `E + i ε` tends to zero as
`ε ↓ 0`, then the Weyl function extends to a disc around `E₀` in the sense of `KotExt`. -/
theorem exists_kotExt (hv : Continuous v) (hB : ∀ x, |v x| ≤ B)
    (hp : Function.Periodic v 1) (he : ∀ x, v (-x) = v x) (α : ℝ) {a b : ℝ}
    (hL : ∀ᵐ E : ℝ, E ∈ Icc a b →
      Tendsto (fun ε : ℝ ↦ lyap v α (E + ε * I)) (𝓝[>] 0) (𝓝 0)) {E₀ : ℝ} (hE₀ : E₀ ∈ Ioo a b) :
    ∃ ρ > 0, ∃ M : ℝ → ℂ → ℂ, KotExt v α E₀ ρ M := by
  obtain ⟨ρ₁, hρ₁, hρ₁1, C, hC⟩ := exists_integral_jump_le hv hB hp he α hL hE₀
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = ρ₁ / 2 := ⟨_, rfl⟩
  have hr : 0 < r := by rw [hrdef]; positivity
  have hfam := offRealFamily_cayFamily hv hB α E₀ 1
  have hsq : ∀ z : ℂ, |z.re - E₀| ≤ r → |z.im| ≤ r → z ∈ openSquare E₀ 1 := fun z h1 h2 ↦
    ⟨h1.trans_lt (by linarith), h2.trans_lt (by linarith)⟩
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℕ → ℝ, ε = fun n : ℕ ↦ r * (1 / ((n : ℝ) + 1)) := ⟨_, rfl⟩
  have hεpos : ∀ n, 0 < ε n := fun n ↦ by rw [hεdef]; positivity
  have hεr : ∀ n, ε n ≤ r := fun n ↦ by
    rw [hεdef]
    have : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    calc r * (1 / ((n : ℝ) + 1)) ≤ r * 1 := by gcongr
      _ = r := mul_one r
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    rw [hεdef]
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul r
  have hle : E₀ - r ≤ E₀ + r := by linarith
  have hjc : ∀ n, ContinuousOn (fun p : ℝ × ℝ ↦
      ‖cayFamily v α p.1 (p.2 + ε n * I) - cayFamily v α p.1 (p.2 + (-ε n : ℝ) * I)‖)
      (univ ×ˢ Icc (E₀ - r) (E₀ + r)) := by
    intro n
    have hline : ∀ η : ℝ, |η| = ε n → ContinuousOn
        (fun p : ℝ × ℝ ↦ cayFamily v α p.1 (p.2 + η * I)) (univ ×ˢ Icc (E₀ - r) (E₀ + r)) := by
      intro η hη
      refine hfam.cont.comp (f := fun p : ℝ × ℝ ↦ ((p.1, (p.2 : ℂ) + η * I) : ℝ × ℂ))
        (by fun_prop) ?_
      rintro ⟨x, s⟩ ⟨-, hs⟩
      refine ⟨mem_univ _, hsq _ ?_ ?_, ?_⟩
      · have : ((s : ℂ) + (η : ℂ) * I).re = s := by simp
        rw [this]
        exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      · simp [hη, hεr n]
      · have : η ≠ 0 := by
          rintro rfl
          simp at hη
          linarith [hεpos n]
        simpa using this
    have hεp : |ε n| = ε n := abs_of_pos (hεpos n)
    have hεm : |-ε n| = ε n := by rw [abs_neg, hεp]
    exact ((hline _ hεp).sub (hline _ hεm)).norm
  have hj : Tendsto (fun n ↦ ∫ x in (0 : ℝ)..1, ∫ s in (E₀ - r)..(E₀ + r),
      ‖cayFamily v α x (s + ε n * I) - cayFamily v α x (s + (-ε n : ℝ) * I)‖) atTop (𝓝 0) := by
    have hbound : ∀ n, ∫ x in (0 : ℝ)..1, ∫ s in (E₀ - r)..(E₀ + r),
        ‖cayFamily v α x (s + ε n * I) - cayFamily v α x (s + (-ε n : ℝ) * I)‖ ≤
        2 * r * (C * √(ε n)) := by
      intro n
      rw [intervalIntegral_swap_of_continuousOn zero_le_one hle
        ((hjc n).mono (prod_mono_left (subset_univ _)))]
      have hsw : Continuous fun s : ℝ ↦ ∫ x in (0 : ℝ)..1,
          ‖cay (weylM v α x (s + ε n * I)) - cay (conj (weylStar v α x (s + ε n * I)))‖ := by
        refine continuous_intervalIntegral_param zero_le_one ?_
        have hup : ∀ p : ℝ × ℝ, 0 < ((p.1 : ℂ) + ε n * I).im := fun p ↦ by simpa using hεpos n
        have hm : Continuous fun p : ℝ × ℝ ↦ ((p.2, (p.1 : ℂ) + ε n * I) : ℝ × ℂ) := by fun_prop
        have c1 : Continuous fun p : ℝ × ℝ ↦ weylM v α p.2 (p.1 + ε n * I) :=
          (continuousOn_weylM_prod hv hB α).comp_continuous hm fun p ↦ ⟨mem_univ _, hup p⟩
        have c2 : Continuous fun p : ℝ × ℝ ↦ conj (weylStar v α p.2 (p.1 + ε n * I)) :=
          Complex.continuous_conj.comp
            ((continuousOn_weylStar_prod hv hB α).comp_continuous hm fun p ↦ ⟨mem_univ _, hup p⟩)
        refine Continuous.continuousOn (Continuous.norm (Continuous.sub ?_ ?_))
        · exact (c1.sub continuous_const).div (c1.add continuous_const) fun p ↦
            add_I_ne_zero (weylM_im_pos hB α p.2 (hup p)).le
        · refine (c2.sub continuous_const).div (c2.add continuous_const) fun p ↦ add_I_ne_zero ?_
          rw [Complex.conj_im]
          linarith [weylStar_im_neg hB α p.2 (hup p)]
      calc ∫ s in (E₀ - r)..(E₀ + r), ∫ x in (0 : ℝ)..1,
            ‖cayFamily v α x (s + ε n * I) - cayFamily v α x (s + (-ε n : ℝ) * I)‖
          = ∫ s in (E₀ - r)..(E₀ + r), ∫ x in (0 : ℝ)..1,
            ‖cay (weylM v α x (s + ε n * I)) - cay (conj (weylStar v α x (s + ε n * I)))‖ := by
            simp only [cayFamily_jump v α _ _ (hεpos n)]
        _ ≤ ∫ _s in (E₀ - r)..(E₀ + r), C * √(ε n) := by
            refine intervalIntegral.integral_mono_on hle (hsw.intervalIntegrable _ _)
              intervalIntegrable_const fun s hs ↦ ?_
            refine hC s (abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩) (ε n)
              ⟨hεpos n, by linarith [hεr n]⟩
        _ = 2 * r * (C * √(ε n)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hlim : Tendsto (fun n ↦ 2 * r * (C * √(ε n))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ √(ε n)) atTop (𝓝 0) := by
        have := (Real.continuous_sqrt.tendsto 0).comp hε0
        simpa [Function.comp_def] using this
      simpa using (h1.const_mul C).const_mul (2 * r)
    refine squeeze_zero (fun n ↦ ?_) hbound hlim
    exact intervalIntegral.integral_nonneg zero_le_one fun x _ ↦
      intervalIntegral.integral_nonneg hle fun s _ ↦ norm_nonneg _
  obtain ⟨ρ, hρ, hρr, D, hDc, hDd, hDp, hD⟩ := hfam.exists_extension (isOpen_openSquare E₀ 1) hr hsq
    (cayFamily_add_one hp α) hεpos hε0 hj
  -- the extension takes values in the open unit disc
  have hsub : ∀ z ∈ ball (E₀ : ℂ) ρ, z ∈ openSquare E₀ 1 := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have h1 : |z.re - E₀| < ρ := by
      have := (Complex.abs_re_le_norm (z - E₀)).trans_lt hz
      simpa using this
    have h2 : |z.im| < ρ := by
      have := (Complex.abs_im_le_norm (z - E₀)).trans_lt hz
      simpa using this
    exact ⟨by linarith, by linarith⟩
  have hle1 : ∀ x, ∀ z ∈ ball (E₀ : ℂ) ρ, ‖D x z‖ ≤ 1 := by
    intro x z hz
    rcases eq_or_ne z.im 0 with h0 | h0
    · have hc : ContinuousAt (D x) z :=
        ((hDd x).differentiableAt (isOpen_ball.mem_nhds hz)).continuousAt
      have t1 : Tendsto (fun ε : ℝ ↦ z + (ε : ℝ) * I) (𝓝[>] 0) (𝓝 z) := by
        have : Continuous fun ε : ℝ ↦ z + (ε : ℝ) * I := by fun_prop
        have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa using h
      refine le_of_tendsto (hc.tendsto.comp t1).norm ?_
      filter_upwards [t1 (isOpen_ball.mem_nhds hz), self_mem_nhdsWithin] with e h1 h2
      have h2' : (0 : ℝ) < e := h2
      have h3 : (z + (e : ℝ) * I).im ≠ 0 := by simp [h0, h2'.ne']
      rw [Function.comp_apply, hD x _ h1 h3]
      exact hfam.bound x _ (hsub _ h1) h3
    · rw [hD x z hz h0]
      exact hfam.bound x z (hsub z hz) h0
  have hlt1 : ∀ x, ∀ z ∈ ball (E₀ : ℂ) ρ, ‖D x z‖ < 1 := by
    intro x z hz
    refine lt_of_le_of_ne (hle1 x z hz) fun heq ↦ ?_
    have hmax : IsMaxOn (norm ∘ D x) (ball (E₀ : ℂ) ρ) z := fun w hw ↦ by
      simp only [mem_ofPred_eq, Function.comp_apply, heq]
      exact hle1 x w hw
    have h1 := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn (convex_ball _ _).isPreconnected
      isOpen_ball (hDd x) hz hmax
    set w : ℂ := (E₀ : ℂ) + ((ρ / 2 : ℝ) : ℂ) * I with hw
    have hwb : w ∈ ball (E₀ : ℂ) ρ := by
      rw [mem_ball, dist_eq_norm, hw, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    have hwi : 0 < w.im := by rw [hw]; simpa using hρ
    have h2 := h1 hwb
    simp only [Function.comp_apply, Function.const_apply, heq] at h2
    rw [hD x w hwb hwi.ne', cayFamily, twoSided_of_pos hwi] at h2
    exact (norm_cay_lt_one (weylM_im_pos hB α x hwi)).ne h2
  have hup : ∀ x, ∀ z ∈ ball (E₀ : ℂ) ρ, 0 < z.im → icay (D x z) = weylM v α x z := by
    intro x z hz hz0
    rw [hD x z hz hz0.ne', cayFamily, twoSided_of_pos hz0]
    exact icay_cay (weylM_im_pos hB α x hz0).le
  have hlow : ∀ x, ∀ z ∈ ball (E₀ : ℂ) ρ, z.im < 0 →
      icay (D x z) = conj (weylStar v α x (conj z)) := by
    intro x z hz hz0
    have hz1 : 0 < (conj z).im := by simpa using hz0
    rw [hD x z hz hz0.ne, cayFamily, twoSided_of_neg hz0, conj_div_eq_cay]
    apply icay_cay
    rw [Complex.conj_im]
    linarith [weylStar_im_neg hB α x hz1]
  have hMd : ∀ x, DifferentiableOn ℂ (fun z ↦ icay (D x z)) (ball (E₀ : ℂ) ρ) := fun x ↦
    ((differentiableOn_const _).mul ((hDd x).const_add 1)).div ((hDd x).const_sub 1)
      fun z hz ↦ one_sub_ne_zero_of_norm_lt (hlt1 x z hz)
  refine ⟨ρ, hρ, fun x z ↦ icay (D x z), ?_, hMd, ?_, ?_, ?_, hup, hlow⟩
  · exact (continuousOn_const.mul (continuousOn_const.add hDc)).div (continuousOn_const.sub hDc)
      fun p hp ↦ one_sub_ne_zero_of_norm_lt (hlt1 p.1 p.2 hp.2)
  · exact fun x z hz ↦ icay_im_pos (hlt1 x z hz)
  · intro x
    simp only [hDp x]
  · intro x z hz
    have h1 : ∀ z ∈ ball (E₀ : ℂ) ρ,
        icay (D x z) * (z - v (x + α) + icay (D (x + α) z)) + 1 = 0 := by
      apply eq_zero_of_im_ne_zero
      · exact (((hMd x).continuousOn.mul ((continuousOn_id.sub continuousOn_const).add
          (hMd (x + α)).continuousOn)).add continuousOn_const)
      · intro z hz hz0
        rcases lt_or_gt_of_ne hz0 with h | h
        · have hz1 : 0 < (conj z).im := by simpa using h
          rw [hlow x z hz h, hlow (x + α) z hz h]
          have h2 := congrArg conj (weylStar_mul_eq hB α x hz1)
          rw [map_mul, map_add, map_sub, Complex.conj_conj, Complex.conj_ofReal, map_neg,
            map_one] at h2
          rw [h2]; ring
        · rw [hup x z hz h, hup (x + α) z hz h, weylM_mul_eq hB α x h]; ring
    have h2 := h1 z hz
    linear_combination h2

end

end MathlibExt.Analysis.OperatorTheory.AlmostMathieu
