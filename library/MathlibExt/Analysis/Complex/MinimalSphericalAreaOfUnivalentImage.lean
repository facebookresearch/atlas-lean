/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Minimal spherical area of univalent images of the disc (Hayman–Lingham Problem 6.78)

W. K. Hayman and E. F. Lingham, Research Problems in Function Theory, Problem 6.78 (Y. Avci): for `f
∈ S`, what is the minimal spherical area of the stereographic image of `f(𝔻)`, and what is the
extremal function?
-/

module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import MathlibExt.Analysis.UnivalentClassSSharedDefs
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.Complex.PoissonIntegralDirichlet

@[expose] public section

namespace MathlibExt.Analysis.MinimalSphericalAreaUnivalentAMR22Problem6078Wanted

/-!
# Spherical area of a normalized univalent image

This module gives a Lean proof of the formal statement that the image of the unit disc under a
normalized univalent function has spherical area at least half the sphere, with equality exactly
for the identity on the disc. For the unit sphere used here, the total area is `4π` and the bound
is `2π`.

The bound and equality case are credited to S. Yamashita (2000, Theorem 1) (not read; unverified).
J. Grahl, D. Kraus and O. Roth (2020) (not read; unverified) derive the result from an estimate of
Dufresnoy (1941) (not read; unverified).

Source: W. K. Hayman and E. F. Lingham, Research Problems in Function Theory, Fiftieth Anniversary
Edition (2019), arXiv:1809.07200, Problem 6.78 (Y. Avci). UnsolvedMath record UM-02306078
(`AMR-022-6078`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

/-- The spherical area of `E ⊆ ℂ` on the unit sphere (total area `4π`) under stereographic
projection: the integral of `4 / (1 + |w| ^ 2) ^ 2` over `E`. -/
noncomputable def sphericalArea (E : Set ℂ) : ℝ :=
  ∫ w in E, 4 / (1 + ‖w‖ ^ 2) ^ 2

/-- Compatibility forward for the class `S` predicate, now shared as
`UnivalentClassSShared.IsNormalizedUnivalent`. For new code, use that directly. -/
@[deprecated "Use `MathlibExt.Analysis.UnivalentClassSShared.IsNormalizedUnivalent` instead."
  (since := "2026-10-23")]
abbrev IsNormalizedUnivalent (f : ℂ → ℂ) : Prop :=
  UnivalentClassSShared.IsNormalizedUnivalent f

/--
**Minimal spherical area of the image of a univalent function.**
The formal statement is that if $f$ is holomorphic and injective on the unit disc $\mathbb{D}$,
with $f(0)=0$ and $f'(0)=1$, then the spherical area of $f(\mathbb{D})$ is at least half the sphere,
with equality exactly when $f(z)=z$ throughout $\mathbb{D}$. Under stereographic projection onto
the unit sphere the total area is $4\pi$, so the bound is $2\pi$.

The bound and equality case are credited to S. Yamashita (2000, Theorem 1) (not read; unverified).
J. Grahl, D. Kraus and O. Roth (2020) (not read; unverified) derive the result from an estimate of
Dufresnoy (1941) (not read; unverified).

Source: W. K. Hayman and E. F. Lingham, *Research Problems in Function Theory*, Fiftieth Anniversary
Edition (2019), arXiv:1809.07200v2, Problem 6.78 and Update 6.78, p. 145.
-/
def minimalSphericalAreaOfUnivalentImage : Prop :=
  ∀ f : ℂ → ℂ, UnivalentClassSShared.IsNormalizedUnivalent f →
    2 * Real.pi ≤ sphericalArea (f '' Metric.ball 0 1) ∧
      (sphericalArea (f '' Metric.ball 0 1) = 2 * Real.pi ↔ Set.EqOn f id (Metric.ball 0 1))

open Real Metric MeasureTheory Filter Set InnerProductSpace
open scoped Topology ComplexConjugate RealInnerProductSpace
open Complex (I)

noncomputable section

private def sqMean (g : ℂ → ℂ) (r : ℝ) := circleAverage (fun z => ‖g z‖ ^ 2) 0 r
private def pot (f : ℂ → ℂ) (z : ℂ) := log (1 + ‖f z‖ ^ 2)

variable {r R s : ℝ} {f g : ℂ → ℂ}

private lemma norm_on_sphere {z : ℂ} (hz : z ∈ sphere 0 r) : ‖z‖ = r := by
  simpa [mem_sphere] using hz

private lemma mean_inner (hg : DifferentiableOn ℂ g (ball 0 R)) (hr : 0 < r) (h : r < R)
    (w : ℂ) : circleAverage (fun z => ⟪w, g z⟫_ℝ) 0 r = ⟪w, g 0⟫_ℝ := by
  have hgc := (hg.continuousOn.mono (sphere_subset_ball h)).circleIntegrable hr.le
  have hg0 : circleAverage g 0 r = g 0 :=
    (hg.diffContOnCl_ball (closedBall_subset_ball (by rwa [abs_of_pos hr]))).circleAverage
  exact ((innerSL ℝ w).circleAverage_comp_comm hgc).trans (congrArg (innerSL ℝ w) hg0)

private lemma mean_sub (hg : DifferentiableOn ℂ g (ball 0 R)) (hr : 0 < r) (h : r < R) :
    sqMean (fun z => g z - g 0) r = sqMean g r - ‖g 0‖ ^ 2 := by
  have hc := hg.continuousOn.mono (sphere_subset_ball h)
  have hi : ContinuousOn (fun z => ⟪g 0, g z⟫_ℝ) (sphere 0 r) := continuousOn_const.inner hc
  have he (z : ℂ) : ‖g z - g 0‖ ^ 2 = ‖g z‖ ^ 2 - (2 : ℝ) • ⟪g 0, g z⟫_ℝ + ‖g 0‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm, smul_eq_mul]
  unfold sqMean
  simp_rw [he]
  have hi' : ContinuousOn (fun z => (2 : ℝ) • ⟪g 0, g z⟫_ℝ) (sphere 0 r) :=
    (continuousOn_const (c := (2 : ℝ))).smul hi
  have hpow : ContinuousOn (fun z => ‖g z‖ ^ 2) (sphere 0 r) := hc.norm.pow 2
  have hdiff : ContinuousOn (fun z => ‖g z‖ ^ 2 - (2 : ℝ) • ⟪g 0, g z⟫_ℝ) (sphere 0 r) :=
    hpow.sub hi'
  rw [circleAverage_fun_add (hdiff.circleIntegrable hr.le)
    ((continuousOn_const (c := ‖g 0‖ ^ 2)).circleIntegrable hr.le), circleAverage_const,
    circleAverage_fun_sub (hpow.circleIntegrable hr.le) (hi'.circleIntegrable hr.le),
    circleAverage_fun_smul, mean_inner hg hr h, real_inner_self_eq_norm_sq, smul_eq_mul]
  ring

-- The mean square splits into the constant coefficient and a scaled divided difference.
private lemma mean_slope (hg : DifferentiableOn ℂ g (ball 0 R)) (hr : 0 < r) (h : r < R) :
    sqMean g r = ‖g 0‖ ^ 2 + r ^ 2 * sqMean (dslope g 0) r := by
  have he : sqMean (fun z => g z - g 0) r = r ^ 2 * sqMean (dslope g 0) r := by
    unfold sqMean
    rw [← smul_eq_mul, ← circleAverage_fun_smul]
    apply circleAverage_congr_sphere
    intro z hz
    rw [abs_of_pos hr] at hz
    change ‖g z - g 0‖ ^ 2 = r ^ 2 • ‖dslope g 0 z‖ ^ 2
    rw [← sub_smul_dslope g 0 z, sub_zero, norm_smul, norm_on_sphere hz, mul_pow, smul_eq_mul]
  rw [mean_sub hg hr h] at he
  linarith

-- Completing a square with the Poisson kernel gives the sub-mean bound at any interior point.
private lemma submean (hg : DifferentiableOn ℂ g (ball 0 R)) (hr : 0 < r) (h : r < R)
    {w : ℂ} (hw : w ∈ ball 0 r) :
    ‖g w‖ ^ 2 ≤ circleAverage (fun z => poissonKernel 0 w z * ‖g z‖ ^ 2) 0 r := by
  have hk : ContinuousOn (poissonKernel 0 w) (sphere 0 r) := by
    have hnot : w ∉ sphere 0 |r| := by
      rw [abs_of_pos hr, mem_sphere]; exact (mem_ball.mp hw).ne
    simpa only [abs_of_pos hr] using continuousOn_poissonKernel hnot
  have hc := hg.continuousOn.mono (sphere_subset_ball h)
  let G := poissonKernel 0 w • g
  have hG : ContinuousOn G (sphere 0 r) := hk.smul hc
  have hi : ContinuousOn (fun z => (2 : ℝ) • ⟪g w, G z⟫_ℝ) (sphere 0 r) :=
    (continuousOn_const (c := (2 : ℝ))).smul (continuousOn_const.inner hG)
  have hj : ContinuousOn (fun z => (‖g w‖ ^ 2) • poissonKernel 0 w z) (sphere 0 r) :=
    (continuousOn_const (c := ‖g w‖ ^ 2)).smul hk
  have le := circleAverage_mono
    (f₁ := fun z => (2 : ℝ) • ⟪g w, G z⟫_ℝ - (‖g w‖ ^ 2) • poissonKernel 0 w z)
    (f₂ := fun z => poissonKernel 0 w z * ‖g z‖ ^ 2)
    ((hi.sub hj).circleIntegrable hr.le)
    ((hk.mul (hc.norm.pow 2)).circleIntegrable hr.le) (by
      intro z hz
      rw [abs_of_pos hr] at hz
      have hh := mul_nonneg (poissonKernel_nonneg hz hw) (sq_nonneg ‖g w - g z‖)
      rw [norm_sub_sq_real] at hh
      change (2 : ℝ) • ⟪g w, poissonKernel 0 w z • g z⟫_ℝ - (‖g w‖ ^ 2) • poissonKernel 0 w z ≤ _
      simp only [real_inner_smul_right, smul_eq_mul]
      linarith)
  have hm : circleAverage G 0 r = g w :=
    (hg.diffContOnCl_ball (closedBall_subset_ball h)).circleAverage_poissonKernel_smul hw
  have he : circleAverage (fun z => ⟪g w, G z⟫_ℝ) 0 r = ‖g w‖ ^ 2 := by
    change circleAverage ((innerSL ℝ (g w)) ∘ G) 0 r = _
    rw [ContinuousLinearMap.circleAverage_comp_comm _ (hG.circleIntegrable hr.le), hm]
    exact real_inner_self_eq_norm_sq (g w)
  rw [circleAverage_fun_sub (hi.circleIntegrable hr.le) (hj.circleIntegrable hr.le),
    circleAverage_fun_smul, circleAverage_fun_smul, he, circleAverage_poissonKernel hw,
    smul_eq_mul, smul_eq_mul] at le
  linarith

private lemma mean_mono (hg : DifferentiableOn ℂ g (ball 0 R)) (hr : 0 < r)
    (hrs : r < s) (hs : s < R) : sqMean g r ≤ sqMean g s := by
  have hs0 := hr.trans hrs
  let u : ℂ → ℝ := fun z => ‖g z‖ ^ 2
  let H := Complex.poissonExtension u 0 s
  have hcu : ContinuousOn u (sphere 0 s) :=
    (hg.continuousOn.mono (sphere_subset_ball hs)).norm.pow 2
  obtain ⟨hH, hHs⟩ := Complex.dirichletProblem_poissonExtension hs0 hcu
  have hrH : HarmonicOnNhd H (closedBall 0 |r|) :=
    hH.harmonicOnNhd.mono (closedBall_subset_ball (by rwa [abs_of_pos hr]))
  have hsH : HarmonicContOnCl H (ball 0 |s|) := by rwa [abs_of_pos hs0]
  calc
    sqMean g r ≤ circleAverage H 0 r := by
      apply circleAverage_mono
        (((hg.continuousOn.mono (sphere_subset_ball (hrs.trans hs))).norm.pow 2)
          |>.circleIntegrable hr.le)
        ((hH.continuousOn.mono ((sphere_subset_ball hrs).trans subset_closure))
          |>.circleIntegrable hr.le)
      intro w hw
      rw [abs_of_pos hr] at hw
      have hw' := sphere_subset_ball hrs hw
      rw [← hH.circleAverage_poissonKernel_smul hw']
      refine (submean hg hs0 hs hw').trans_eq (circleAverage_congr_sphere ?_)
      intro z hz
      rw [abs_of_pos hs0] at hz
      change poissonKernel 0 w z * u z = poissonKernel 0 w z * Complex.poissonExtension u 0 s z
      rw [hHs hz]
    _ = H 0 := hrH.circleAverage_eq
    _ = circleAverage H 0 s := hsH.circleAverage_eq.symm
    _ = sqMean g s := circleAverage_congr_sphere (by rwa [abs_of_pos hs0])

private lemma continuous_pot (hf : DifferentiableOn ℂ f (ball 0 1)) :
    ContinuousOn (pot f) (ball 0 1) :=
  ((continuousOn_const (c := (1 : ℝ))).add (hf.continuousOn.norm.pow 2)).log (fun z _ => by
    exact (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg ‖f z‖)).ne')

-- Normalize the pair (1, f) on a smaller disc by a holomorphic scalar a. Its phase need not
-- extend to the boundary: only the squared norm of (a, af) needs a continuous extension.
private lemma analytic_lift (hf : DifferentiableOn ℂ f (ball 0 1)) (hR : 0 < R) (hR' : R < 1) :
    ∃ (a : ℂ → ℂ) (H : ℂ → ℝ), DifferentiableOn ℂ a (ball 0 R) ∧
      HarmonicContOnCl H (ball 0 R) ∧ EqOn H (pot f) (sphere 0 R) ∧
      ∀ z ∈ ball 0 R, ‖a z‖ ^ 2 + ‖a z * f z‖ ^ 2 = exp (pot f z - H z) := by
  have hp := (continuous_pot hf).mono (sphere_subset_ball hR')
  obtain ⟨hH, he⟩ := Complex.dirichletProblem_poissonExtension hR hp
  obtain ⟨F, hF, hFe⟩ := hH.harmonicOnNhd.exists_analyticOnNhd_ball_re_eq
  refine ⟨fun z => Complex.exp (-F z / 2), _, ?_, hH, he, ?_⟩
  · exact (hF.differentiableOn.neg.div_const _).cexp
  intro z hz
  have hFz : (F z).re = _ := hFe hz
  rw [norm_mul, mul_pow, Complex.norm_exp, Complex.div_ofNat_re, Complex.neg_re, hFz,
    sq, ← exp_add, exp_sub, pot, exp_log (by positivity)]
  rw [show -Complex.poissonExtension (pot f) 0 R z / 2 +
      -Complex.poissonExtension (pot f) 0 R z / 2 =
    -Complex.poissonExtension (pot f) 0 R z by ring, exp_neg]
  ring

private lemma sqMean_pair (ha : DifferentiableOn ℂ g (ball 0 R))
    (hf : DifferentiableOn ℂ f (ball 0 R)) (hr : 0 < r) (h : r < R) :
    circleAverage (fun z => ‖g z‖ ^ 2 + ‖f z‖ ^ 2) 0 r = sqMean g r + sqMean f r :=
  circleAverage_fun_add
    (((ha.continuousOn.mono (sphere_subset_ball h)).norm.pow 2).circleIntegrable hr.le)
    (((hf.continuousOn.mono (sphere_subset_ball h)).norm.pow 2).circleIntegrable hr.le)

-- Apply monotonicity to the two divided differences and let the outer radius tend to R.
private lemma lift_bound {a b : ℂ → ℂ} {P : ℂ → ℝ}
    (ha : DifferentiableOn ℂ a (ball 0 R)) (hb : DifferentiableOn ℂ b (ball 0 R))
    (hb0 : b 0 = 0) (hP : ContinuousOn P (closedBall 0 R))
    (hp : ∀ z ∈ ball 0 R, ‖a z‖ ^ 2 + ‖b z‖ ^ 2 = exp (P z))
    (he : ∀ z ∈ sphere 0 R, P z = 0) (hr : 0 < r) (hrR : r < R) :
    R ^ 2 * (sqMean (dslope a 0) r + sqMean (dslope b 0) r) ≤ 1 - ‖a 0‖ ^ 2 := by
  have hR := hr.trans hrR
  have heq : circleAverage (fun z => exp (P z)) 0 R = 1 := by
    apply circleAverage_const_on_circle
    rw [abs_of_pos hR]
    exact fun z hz => by rw [he z hz, exp_zero]
  have hc : ContinuousOn (circleAverage (fun z => exp (P z)) 0) (Icc 0 R) := by
    refine Real.ContinuousOn.circleAverage (s := Icc 0 R) ?_ (fun x hx => hx.1)
    exact (Real.continuous_exp.comp_continuousOn hP).mono
      (fun z hz => mem_closedBall.mpr (by rw [dist_eq_norm]; exact hz.2))
  have ht := (hc R (right_mem_Icc.mpr hR.le)).tendsto.mono_left
    (show 𝓝[<] R ≤ 𝓝[Icc 0 R] R from nhdsWithin_le_iff.mpr
      (mem_of_superset (Ioo_mem_nhdsLT hR) Ioo_subset_Icc_self))
  rw [heq] at ht
  apply le_of_tendsto_of_tendsto
    ((tendsto_id.mono_left nhdsWithin_le_nhds).pow 2 |>.mul_const _) (ht.sub_const _)
  filter_upwards [Ioo_mem_nhdsLT hrR] with s hs
  have hs0 := hr.trans hs.1
  have hm : circleAverage (fun z => exp (P z)) 0 s = sqMean a s + sqMean b s := by
    rw [← sqMean_pair ha hb hs0 hs.2]
    apply circleAverage_congr_sphere
    rw [abs_of_pos hs0]
    exact fun z hz => (hp z (sphere_subset_ball hs.2 hz)).symm
  rw [hm, mean_slope ha hs0 hs.2, mean_slope hb hs0 hs.2, hb0, norm_zero]
  have aux (u : ℂ → ℂ) (hu : DifferentiableOn ℂ u (ball 0 R)) :=
    mean_mono (((hu.analyticOnNhd isOpen_ball).dslope 0).differentiableOn) hr hs.1 hs.2
  dsimp only [id]
  linarith [mul_le_mul_of_nonneg_left (add_le_add (aux a ha) (aux b hb)) (sq_nonneg s)]

-- The inequality 1 + x ≤ exp x transfers the bound to the mean of the logarithm.
-- Both sides agree on the outer circle, so the estimate controls the left derivative.
private lemma lift_tangent {a b : ℂ → ℂ} {H : ℂ → ℝ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hR : 0 < R) (hR' : R < 1)
    (ha : DifferentiableOn ℂ a (ball 0 R)) (hb : DifferentiableOn ℂ b (ball 0 R))
    (hb0 : b 0 = 0) (hH : HarmonicContOnCl H (ball 0 R)) (he : EqOn H (pot f) (sphere 0 R))
    (hp : ∀ z ∈ ball 0 R, ‖a z‖ ^ 2 + ‖b z‖ ^ 2 = exp (pot f z - H z))
    (hr : 0 < r) (hrR : r < R) :
    circleAverage (pot f) 0 r - circleAverage (pot f) 0 R ≤
      (r ^ 2 / R ^ 2 - 1) * (1 - ‖a 0‖ ^ 2) := by
  have hcH : ContinuousOn H (closedBall 0 R) := by
    rw [← closure_ball (0 : ℂ) hR.ne']; exact hH.continuousOn
  have hc := (continuous_pot hf).mono (closedBall_subset_ball hR')
  have hP : ContinuousOn (fun z => pot f z - H z) (closedBall 0 R) := hc.sub hcH
  have hle := lift_bound ha hb hb0 hP hp (fun z hz => sub_eq_zero.mpr (he hz).symm) hr hrR
  have hh : circleAverage H 0 r = circleAverage (pot f) 0 R := by
    have hHr : HarmonicOnNhd H (closedBall 0 |r|) :=
      hH.harmonicOnNhd.mono (closedBall_subset_ball (by rwa [abs_of_pos hr]))
    have hHR : HarmonicContOnCl H (ball 0 |R|) := by rwa [abs_of_pos hR]
    rw [hHr.circleAverage_eq, ← hHR.circleAverage_eq]
    exact circleAverage_congr_sphere (by rwa [abs_of_pos hR])
  have hsub := (sphere_subset_ball (x := (0 : ℂ)) hrR).trans ball_subset_closedBall
  have hh' : circleAverage (fun z => pot f z - H z + 1) 0 r ≤
      circleAverage (fun z => ‖a z‖ ^ 2 + ‖b z‖ ^ 2) 0 r := by
    apply circleAverage_mono
    · exact (((hP.mono hsub).add continuousOn_const).circleIntegrable hr.le)
    · exact ((((ha.continuousOn.mono (sphere_subset_ball hrR)).norm.pow 2).add
        ((hb.continuousOn.mono (sphere_subset_ball hrR)).norm.pow 2)).circleIntegrable hr.le)
    intro z hz
    rw [abs_of_pos hr] at hz
    rw [hp z (sphere_subset_ball hrR hz)]
    exact add_one_le_exp _
  rw [circleAverage_fun_add ((hP.mono hsub).circleIntegrable hr.le)
      ((continuousOn_const (c := (1 : ℝ))).circleIntegrable hr.le), circleAverage_const,
    circleAverage_fun_sub ((hc.mono hsub).circleIntegrable hr.le)
      ((hcH.mono hsub).circleIntegrable hr.le), hh, sqMean_pair ha hb hr hrR,
    mean_slope ha hr hrR, mean_slope hb hr hrR, hb0, norm_zero] at hh'
  field_simp
  linarith [mul_le_mul_of_nonneg_left hle (sq_nonneg r),
    mul_le_mul_of_nonneg_left hh' (sq_nonneg R)]

private lemma half_le_at_zero {A v : ℝ} {U : ℝ → ℝ} (hR : 0 < R)
    (hd : HasDerivAt U v R) (hv : R * v ≤ 1)
    (hle : ∀ r, 0 < r → r < R → U r - U R ≤ (r ^ 2 / R ^ 2 - 1) * (1 - A)) :
    1 / 2 ≤ A := by
  have ht : Tendsto (slope U R) (𝓝[<] R) (𝓝 v) :=
    hd.tendsto_slope.mono_left (nhdsWithin_mono _ (fun _ h => mem_compl_singleton_iff.mpr h.ne))
  have hh : (R + R) / R ^ 2 * (1 - A) ≤ v := by
    apply le_of_tendsto_of_tendsto
      ((((tendsto_id.mono_left nhdsWithin_le_nhds).add_const R).div_const (R ^ 2)).mul_const _) ht
    filter_upwards [Ioo_mem_nhdsLT hR] with r hr
    rw [slope_def_field, le_div_iff_of_neg (sub_neg.mpr hr.2)]
    refine (hle r hr.1 hr.2).trans_eq ?_
    dsimp only [id]; field_simp; ring
  field_simp at hh
  linarith

private lemma eval_bound {w : ℂ} (hw : w ∈ ball 0 r) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ} {g : ℂ → ℂ}, r < R → DifferentiableOn ℂ g (ball 0 R) →
      ‖g w‖ ^ 2 ≤ C * sqMean g r := by
  have hr := pos_of_mem_ball hw
  have hk : ContinuousOn (poissonKernel 0 w) (sphere 0 r) := by
    have hnot : w ∉ sphere 0 |r| := by
      rw [abs_of_pos hr, mem_sphere]; exact (mem_ball.mp hw).ne
    simpa only [abs_of_pos hr] using continuousOn_poissonKernel hnot
  obtain ⟨M, hM⟩ := (isCompact_sphere 0 r).exists_bound_of_continuousOn hk
  refine ⟨max 1 M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro R g hrR hg
  refine (submean hg hr hrR hw).trans ?_
  unfold sqMean
  rw [← smul_eq_mul, ← circleAverage_fun_smul]
  have hc := (hg.continuousOn.mono (sphere_subset_ball hrR)).norm.pow 2
  apply circleAverage_mono ((hk.mul hc).circleIntegrable hr.le)
    (((continuousOn_const (c := max 1 M)).smul hc).circleIntegrable hr.le)
  intro z hz
  rw [abs_of_pos hr] at hz
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans ((hM z hz).trans (le_max_right _ _)))
    (sq_nonneg _)

private lemma residual_estimate (x y u : ℂ) :
    ‖y - x * u‖ ^ 2 ≤ 2 * (1 + ‖u‖ ^ 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h := norm_sub_le y (x * u)
  rw [norm_mul] at h
  have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖y‖ - ‖x‖ * ‖u‖), sq_nonneg (‖u‖ * ‖y‖)]

-- A small area forces ‖a 0‖² ≥ 1/2. Since (af)′(0) = a(0), the constant and linear
-- terms then exhaust the mean-square bound as R tends to one. Evaluate the residual
-- at a fixed interior point to recover f there, without taking a limit of the lifts.
private lemma rigidity (hf : UnivalentClassSShared.IsNormalizedUnivalent f)
    (hd : ∀ R : ℝ, 0 < R → R < 1 → ∃ v : ℝ,
      HasDerivAt (circleAverage (pot f) 0) v R ∧ R * v ≤ 1) : EqOn f id (ball 0 1) := by
  intro w hw
  by_cases hw0 : w = 0
  · simpa [hw0] using hf.2.2.1
  obtain ⟨r, hwr, hr⟩ := exists_between (mem_ball.mp hw)
  have hw' := mem_ball.mpr hwr
  have hr0 := pos_of_mem_ball hw'
  obtain ⟨C, hC, hCb⟩ := eval_bound hw'
  let d := dslope f 0 w - 1
  let K := 2 * (1 + ‖f w‖ ^ 2) * C
  have hv : ‖d‖ ^ 2 / 2 ≤ K * (1 - (1 : ℝ) ^ 2) := by
    have ht : Tendsto (fun R : ℝ => R ^ 2) (𝓝[<] 1) (𝓝 (1 ^ 2)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).pow _
    have hleft : Tendsto (fun R : ℝ => R ^ 2 * (‖d‖ ^ 2 / 2)) (𝓝[<] 1) (𝓝 (‖d‖ ^ 2 / 2)) := by
      simpa using ht.mul_const (‖d‖ ^ 2 / 2)
    apply le_of_tendsto_of_tendsto hleft ((ht.const_sub 1).const_mul K)
    filter_upwards [Ioo_mem_nhdsLT hr] with R hR
    have hR0 := hr0.trans hR.1
    obtain ⟨a, H, ha, hH, he, hp⟩ := analytic_lift hf.1 hR0 hR.2
    let b := fun z => a z * f z
    have hb : DifferentiableOn ℂ b (ball 0 R) := ha.mul (hf.1.mono (ball_subset_ball hR.2.le))
    have hb0 : b 0 = 0 := by simp [b, hf.2.2.1]
    have hb' : dslope b 0 0 = a 0 := by
      rw [dslope_same, show b = a * f from rfl, deriv_mul
        (ha.differentiableAt (ball_mem_nhds _ hR0))
        (hf.1.differentiableAt (ball_mem_nhds _ zero_lt_one)), hf.2.2.1, hf.2.2.2]
      ring
    obtain ⟨v, hv, hle⟩ := hd R hR0 hR.2
    have hq := half_le_at_zero hR0 hv hle (fun _ => lift_tangent hf.1 hR0 hR.2 ha hb hb0 hH he hp)
    have hcH : ContinuousOn H (closedBall 0 R) := by
      rw [← closure_ball (0 : ℂ) hR0.ne']; exact hH.continuousOn
    have hP : ContinuousOn (fun z => pot f z - H z) (closedBall 0 R) :=
      ((continuous_pot hf.1).mono (closedBall_subset_ball hR.2)).sub hcH
    have hbound := lift_bound ha hb hb0 hP hp (fun z hz => sub_eq_zero.mpr (he hz).symm) hr0 hR.1
    have hda := ((ha.analyticOnNhd isOpen_ball).dslope 0).differentiableOn
    have hdb := ((hb.analyticOnNhd isOpen_ball).dslope 0).differentiableOn
    have h1 := hCb hR.1 hda
    have h2 := hCb hR.1 (hdb.sub (differentiableOn_const (c := dslope b 0 0)))
    change ‖dslope b 0 w - dslope b 0 0‖ ^ 2 ≤
      C * sqMean (fun z => dslope b 0 z - dslope b 0 0) r at h2
    rw [mean_sub hdb hr0 hR.1, hb'] at h2
    have heq : dslope b 0 w - a 0 - dslope a 0 w * f w = a 0 * d := by
      simp only [d, dslope_of_ne _ hw0, slope_def_field, sub_zero, hf.2.2.1, b]
      field_simp; ring
    have h3 := residual_estimate (dslope a 0 w) (dslope b 0 w - a 0) (f w)
    rw [heq, norm_mul, mul_pow] at h3
    have h4 : ‖d‖ ^ 2 / 2 ≤ K * (sqMean (dslope a 0) r + sqMean (dslope b 0) r - ‖a 0‖ ^ 2) := by
      unfold K
      linarith [mul_le_mul_of_nonneg_right hq (sq_nonneg ‖d‖),
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (show 0 ≤ 2 * (1 + ‖f w‖ ^ 2) by positivity)]
    refine (mul_le_mul_of_nonneg_left h4 (sq_nonneg R)).trans ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (show 0 ≤ K by unfold K; positivity)
    nlinarith [mul_le_mul_of_nonneg_left hq (sq_nonneg R), pow_le_one₀ hR0.le hR.2.le (n := 2)]
  have hd0 : d = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg d])
  have hd1 : dslope f 0 w = 1 := sub_eq_zero.mp hd0
  simpa [hd1, hf.2.2.1] using (sub_smul_dslope f 0 w).symm

private def density (f : ℂ → ℂ) (z : ℂ) := 4 * ‖deriv f z‖ ^ 2 / (1 + ‖f z‖ ^ 2) ^ 2

private lemma image_integral (hf : DifferentiableOn ℂ f (ball 0 s))
    (hi : InjOn f (ball 0 s)) (h : R < s) :
    sphericalArea (f '' ball 0 R) = ∫ z in ball 0 R, density f z := by
  have hd (z : ℂ) (hz : z ∈ ball 0 R) :=
    (hf.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball h.le hz))).hasDerivAt
      |>.complexToReal_fderiv.hasFDerivWithinAt (s := ball 0 R)
  unfold sphericalArea
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball hd
    (hi.mono (ball_subset_ball h.le))]
  apply setIntegral_congr_fun measurableSet_ball
  intro z _
  have hdet : (deriv f z • (1 : ℂ →L[ℝ] ℂ)).det = ‖deriv f z‖ ^ 2 := by
    change LinearMap.det (LinearMap.restrictScalars ℝ (deriv f z • (LinearMap.id : ℂ →ₗ[ℂ] ℂ))) = _
    rw [LinearMap.det_restrictScalars, LinearMap.det_smul, LinearMap.det_id, Module.finrank_self,
      pow_one, mul_one, Algebra.norm_complex_eq]
    exact Complex.normSq_eq_norm_sq _
  dsimp only
  rw [hdet, abs_of_nonneg (sq_nonneg _), smul_eq_mul, density]
  ring

private def flux (f : ℂ → ℂ) (z : ℂ) :=
  2 * (deriv f z * conj (f z)) * (1 + f z * conj (f z))⁻¹

private lemma denom (u : ℂ) : 1 + u * conj u = ((1 + ‖u‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj', Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow]

-- The coefficient of the conjugate-linear part of the derivative is half the density.
private lemma flux_diff {z : ℂ} (hf : AnalyticAt ℂ f z) :
    DifferentiableAt ℝ (flux f) z ∧ ∃ c : ℂ, ∀ v : ℂ,
      fderiv ℝ (flux f) z v = c * v + (density f z : ℂ) / 2 * conj v := by
  have hd := hf.differentiableAt.hasDerivAt.complexToReal_fderiv
  have hd' := hf.deriv.differentiableAt.hasDerivAt.complexToReal_fderiv
  have hconj := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hd
  have hden := (hd.mul hconj).const_add 1
  have hn : 1 + f z * conj (f z) ≠ 0 := by rw [denom, Complex.ofReal_ne_zero]; positivity
  have hinv := (hasDerivAt_inv hn).complexToReal_fderiv.comp z hden
  have htot := ((hd'.mul hconj).const_mul 2).mul hinv
  let D : ℂ := 1 + f z * conj (f z)
  refine ⟨htot.differentiableAt,
    2 * (deriv (deriv f) z * conj (f z)) / D -
      2 * (deriv f z * conj (f z)) * (deriv f z * conj (f z)) / D ^ 2, ?_⟩
  intro v
  have hff : fderiv ℝ (flux f) z = _ := htot.fderiv
  rw [hff]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, one_apply_eq_self, Complex.conjCLE_apply,
    ContinuousLinearEquiv.coe_coe, Pi.mul_apply, Function.comp_apply, smul_eq_mul,
    map_mul, density, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_pow, ← Complex.mul_conj', ← denom, D]
  field_simp
  ring

private def phase (p : ℝ × ℝ) := Complex.exp (p.2 * I)
private def point (p : ℝ × ℝ) := (p.1 : ℂ) * phase p
private def wave (f : ℂ → ℂ) (p : ℝ × ℝ) := phase p * flux f (point p)
private def radial (f : ℂ → ℂ) (p : ℝ × ℝ) := ((p.1 : ℂ) * wave f p).re
private def angular (f : ℂ → ℂ) (p : ℝ × ℝ) := (I * wave f p).re

-- In polar coordinates the radial and angular derivatives cancel the complex-linear
-- part of the differential of the flux.
private lemma wave_diff (p : ℝ × ℝ) (hf : AnalyticAt ℂ f (point p)) :
    DifferentiableAt ℝ (radial f) p ∧ DifferentiableAt ℝ (angular f) p ∧
    fderiv ℝ (radial f) p (1, 0) + fderiv ℝ (angular f) p (0, 1) = p.1 * density f (point p) := by
  obtain ⟨hg, c, hc⟩ := flux_diff hf
  have hx := Complex.ofRealCLM.hasFDerivAt.comp p hasFDerivAt_fst
  have hy := Complex.ofRealCLM.hasFDerivAt.comp p hasFDerivAt_snd
  have hE := (hy.mul_const I).cexp
  have hz := hx.mul hE
  have hB := hE.mul (hg.hasFDerivAt.comp p hz)
  have hF := Complex.reCLM.hasFDerivAt.comp p (hx.mul hB)
  have hQ := Complex.reCLM.hasFDerivAt.comp p (hB.const_mul I)
  refine ⟨hF.differentiableAt, hQ.differentiableAt, ?_⟩
  have heF : fderiv ℝ (radial f) p = _ := hF.fderiv
  have heQ : fderiv ℝ (angular f) p = _ := hQ.fderiv
  rw [heF, heQ]
  have fst (x : ℝ × ℝ) : ContinuousLinearMap.fst ℝ ℝ ℝ x = x.1 := rfl
  have snd (x : ℝ × ℝ) : ContinuousLinearMap.snd ℝ ℝ ℝ x = x.2 := rfl
  simp only [ContinuousLinearMap.comp_apply, smul_apply, add_apply, fst, snd,
    Complex.ofRealCLM_apply, Complex.ofReal_one, Complex.ofReal_zero, smul_eq_mul, mul_zero,
    mul_one, add_zero, zero_add, Function.comp_apply, Complex.reCLM_apply,
    ← Complex.add_re, Pi.mul_apply, hc, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have he : phase p * conj (phase p) = 1 := by
    rw [Complex.mul_conj', phase, Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_pow]
  rw [← Complex.ofReal_re (p.1 * density f (point p))]
  apply congrArg Complex.re
  rw [Complex.ofReal_mul]
  unfold phase at he
  generalize Complex.exp (↑p.2 * I) = e at he ⊢
  ring_nf
  rw [Complex.I_sq]
  linear_combination (p.1 : ℂ) * (density f (point p) : ℂ) * he

private lemma polar_ball (d : ℂ → ℝ) (R : ℝ) :
    (∫ z in ball 0 R, d z) = ∫ p in Icc (0, -π) (R, π), p.1 * d (point p) := by
  let T := Ioo 0 R ×ˢ Ioo (-π) π
  have hT : MeasurableSet T := measurableSet_Ioo.prod measurableSet_Ioo
  have hsub : T ⊆ Ioi 0 ×ˢ Ioo (-π) π := prod_mono Ioo_subset_Ioi_self (Subset.refl _)
  rw [← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm,
    polarCoord_target]
  have he : EqOn (fun p : ℝ × ℝ => p.1 • (ball (0 : ℂ) R).indicator d (Complex.polarCoord.symm p))
      (T.indicator (fun p => p.1 * d (point p))) (Ioi 0 ×ˢ Ioo (-π) π) := by
    intro p hp
    have hpe : Complex.polarCoord.symm p = point p := by
      rw [Complex.polarCoord_symm_apply, point, phase, Complex.exp_mul_I, Complex.ofReal_cos,
        Complex.ofReal_sin]
    have hp0 : 0 < p.1 := hp.1
    have hiff : Complex.polarCoord.symm p ∈ ball 0 R ↔ p ∈ T := by
      rw [mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hp0]
      exact ⟨fun hh => ⟨⟨hp0, hh⟩, hp.2⟩, fun hh => hh.1.2⟩
    by_cases h : p ∈ T
    · have hmem : point p ∈ ball 0 R := hpe ▸ hiff.mpr h
      simp only [indicator_of_mem h, indicator_of_mem hmem, hpe, smul_eq_mul]
    · simp only [indicator_of_notMem h, indicator_of_notMem (mt hiff.mp h), smul_zero]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) he,
    setIntegral_indicator hT, inter_eq_right.mpr hsub]
  have hrect : Icc (0, -π) (R, π) = Icc 0 R ×ˢ Icc (-π) π := by
    ext p; simp only [mem_Icc, Prod.le_def, mem_prod]; tauto
  unfold T
  rw [hrect, Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
    Measure.restrict_congr_set Ioo_ae_eq_Icc, Measure.restrict_congr_set Ioo_ae_eq_Icc]

private lemma norm_point (p : ℝ × ℝ) : ‖point p‖ = |p.1| := by
  rw [point, norm_mul, phase, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

-- Use the divergence theorem on the polar rectangle. The angular sides cancel and the
-- radial flux vanishes at the origin.
private lemma integral_radial (hf : DifferentiableOn ℂ f (ball 0 s))
    (hR : 0 < R) (h : R < s) :
    (∫ z in ball 0 R, density f z) = ∫ θ in -π..π, radial f (R, θ) := by
  let S := Icc (0, -π) (R, π)
  have hm : MapsTo point S (ball 0 s) := by
    intro p hp
    rw [mem_ball, dist_zero_right, norm_point, abs_of_nonneg (show 0 ≤ p.1 from hp.1.1)]
    exact lt_of_le_of_lt hp.2.1 h
  have hpc : Continuous point := by unfold point phase; fun_prop
  have ha (p : ℝ × ℝ) (hp : p ∈ S) := wave_diff p (hf.analyticOnNhd isOpen_ball _ (hm hp))
  have hD : ContinuousOn (density f) (ball 0 s) := by
    have hd := (hf.analyticOnNhd isOpen_ball).deriv.continuousOn
    exact (continuousOn_const.mul (hd.norm.pow 2)).div
      (((continuousOn_const (c := (1 : ℝ))).add (hf.continuousOn.norm.pow 2)).pow 2)
      (fun z _ => pow_ne_zero _ (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg ‖f z‖)).ne')
  have heq : EqOn (fun p => fderiv ℝ (radial f) p (1, 0) + fderiv ℝ (angular f) p (0, 1))
      (fun p => p.1 * density f (point p)) S := fun p hp => (ha p hp).2.2
  have hint : IntegrableOn (fun p => fderiv ℝ (radial f) p (1, 0) +
      fderiv ℝ (angular f) p (0, 1)) S := by
    exact ((continuous_fst.continuousOn.mul (hD.comp hpc.continuousOn hm)).congr heq)
      |>.integrableOn_compact isCompact_Icc
  have hsub : Ioo 0 R ×ˢ Ioo (-π) π ⊆ S := fun _ hp =>
    ⟨⟨hp.1.1.le, hp.2.1.le⟩, ⟨hp.1.2.le, hp.2.2.le⟩⟩
  have hd := integral_divergence_prod_Icc_of_hasFDerivAt_of_le (radial f) (angular f)
    (fderiv ℝ (radial f)) (fderiv ℝ (angular f)) (0, -π) (R, π)
    ⟨hR.le, neg_le_self pi_pos.le⟩
    (fun p hp => (ha p hp).1.continuousAt.continuousWithinAt)
    (fun p hp => (ha p hp).2.1.continuousAt.continuousWithinAt)
    (fun p hp => (ha p (hsub hp)).1.hasFDerivAt)
    (fun p hp => (ha p (hsub hp)).2.1.hasFDerivAt) hint
  have han (x : ℝ) : angular f (x, π) = angular f (x, -π) := by
    simp only [angular, wave, point, phase, Complex.ofReal_neg, neg_mul, Complex.exp_pi_mul_I,
      Complex.exp_neg_pi_mul_I]
  have hr0 (t : ℝ) : radial f (0, t) = 0 := by simp [radial]
  rw [polar_ball, ← setIntegral_congr_fun measurableSet_Icc heq, hd]
  simp only [han, hr0, sub_self, zero_add, intervalIntegral.integral_zero, sub_zero]

private lemma area_unit : sphericalArea (ball 0 1) = 2 * π := by
  have hd : DifferentiableOn ℂ (id : ℂ → ℂ) (ball 0 2) := differentiableOn_id
  have he := image_integral hd (injOn_id _) (show (1 : ℝ) < 2 by norm_num)
  rw [image_id, integral_radial hd zero_lt_one (by norm_num)] at he
  have hrad (θ : ℝ) : radial id (1, θ) = 1 := by
    have h : phase (1, θ) * conj (phase (1, θ)) = 1 := by
      rw [Complex.mul_conj', phase, Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_pow]
    simp only [radial, wave, point, flux, Complex.ofReal_one, one_mul, deriv_id, id_eq, h]
    rw [← mul_assoc, mul_left_comm, h]
    norm_num
  simp only [he, hrad, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  ring

private lemma pot_deriv (t : ℝ) (hf : DifferentiableAt ℂ f (point (r, t))) :
    HasDerivAt (fun x : ℝ => pot f (point (x, t))) (wave f (r, t)).re r := by
  have hx : HasDerivAt (fun x : ℝ => point (x, t)) (phase (r, t)) r := by
    change HasDerivAt (fun x : ℝ => (x : ℂ) * phase (r, t)) (phase (r, t)) r
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
      (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (phase (r, t))
  have h := hf.hasDerivAt.complexToReal_fderiv.comp_hasDerivAt r hx
  have h₁ := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r h
  have h₂ := Complex.imCLM.hasFDerivAt.comp_hasDerivAt r h
  have h₃ := ((h₁.mul h₁).add (h₂.mul h₂)).const_add 1
  have hv : HasDerivAt (fun x : ℝ => 1 + ‖f (point (x, t))‖ ^ 2)
      (2 * (deriv f (point (r, t)) * phase (r, t) * conj (f (point (r, t)))).re) r := by
    simp only [Complex.sq_norm, Complex.normSq_apply]
    convert h₃ using 1 <;> try rfl
    simp only [Complex.reCLM_apply, Complex.imCLM_apply, smul_apply, one_apply_eq_self,
      Function.comp_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im]
    ring
  have hlog := hv.log (by dsimp; positivity)
  convert hlog using 1 <;> try rfl
  rw [wave, flux, denom, ← mul_assoc, ← div_eq_mul_inv, Complex.div_ofReal_re]
  congr 1
  rw [show ∀ a b c : ℂ, a * (2 * (b * c)) = 2 * (b * a * c) by intros; ring,
    two_mul, Complex.add_re, two_mul]

private lemma pot_average (f : ℂ → ℂ) (r : ℝ) :
    circleAverage (pot f) 0 r = (2 * π)⁻¹ * ∫ t in -π..π, pot f (point (r, t)) := by
  rw [circleAverage_eq_integral_add (-π), smul_eq_mul]
  have h (θ : ℝ) : circleMap 0 r (θ + -π) = point (r, θ + -π) := circleMap_zero _ _
  simp_rw [h]
  rw [intervalIntegral.integral_comp_add_right (fun t => pot f (point (r, t))) (-π),
    zero_add, show 2 * π + -π = π by ring]

private lemma area_deriv (hf : UnivalentClassSShared.IsNormalizedUnivalent f)
    (hR : 0 < R) (hR' : R < 1) :
    ∃ v : ℝ, HasDerivAt (circleAverage (pot f) 0) v R ∧
      sphericalArea (f '' ball 0 R) = 2 * π * (R * v) := by
  obtain ⟨s, hrs, hs⟩ := exists_between hR'
  have hmem (x : ℝ) (hx : x ∈ Ioo 0 s) (t : ℝ) : point (x, t) ∈ closedBall 0 s := by
    rw [mem_closedBall, dist_zero_right, norm_point, abs_of_pos hx.1]; exact hx.2.le
  have hF : ContinuousOn (flux f) (closedBall 0 s) := fun z hz =>
    (flux_diff (hf.1.analyticOnNhd isOpen_ball z
      (closedBall_subset_ball hs hz))).1.continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_closedBall 0 s).exists_bound_of_continuousOn hF
  have hRmem : R ∈ Ioo 0 s := ⟨hR, hrs⟩
  have hpoint (x : ℝ) : Continuous (fun t => point (x, t)) := by unfold point phase; fun_prop
  have hc (x : ℝ) (hx : x ∈ Ioo 0 s) : Continuous (fun t => pot f (point (x, t))) :=
    (continuous_pot hf.1).comp_continuous (hpoint x)
      (fun t => closedBall_subset_ball hs (hmem x hx t))
  have hb : Continuous (fun t => (wave f (R, t)).re) := by
    have hE : Continuous (fun t => phase (R, t)) := by unfold phase; fun_prop
    exact Complex.continuous_re.comp (hE.mul (hF.comp_continuous (hpoint R) (hmem R hRmem)))
  have hd := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
    (a := -π) (b := π) (μ := volume) (bound := fun _ => M)
    (F := fun x t => pot f (point (x, t))) (F' := fun x t => (wave f (x, t)).re)
    (Ioo_mem_nhds hR hrs)
    (by filter_upwards [Ioo_mem_nhds hR hrs] with x hx using (hc x hx).aestronglyMeasurable)
    ((hc R hRmem).intervalIntegrable _ _) hb.aestronglyMeasurable
    (by
      refine Eventually.of_forall fun t _ x hx => ?_
      apply (Complex.abs_re_le_norm _).trans
      rw [wave, norm_mul, phase, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact hM _ (hmem x hx t))
    intervalIntegrable_const
    (Eventually.of_forall fun t _ x hx => pot_deriv t (hf.1.differentiableAt
      (isOpen_ball.mem_nhds (closedBall_subset_ball hs (hmem x hx t)))))
  refine ⟨(2 * π)⁻¹ * ∫ t in -π..π, (wave f (R, t)).re, ?_, ?_⟩
  · rw [show circleAverage (pot f) 0 = _ from funext (pot_average f)]
    exact hd.2.const_mul _
  rw [image_integral hf.1 hf.2.1 hR', integral_radial hf.1 hR hR']
  have hrad (t : ℝ) : radial f (R, t) = R * (wave f (R, t)).re := by
    simp [radial, Complex.mul_re]
  simp_rw [hrad]
  rw [intervalIntegral.integral_const_mul]
  field_simp

private lemma area_mono (f : ℂ → ℂ) (hR' : R < 1) :
    sphericalArea (f '' ball 0 R) ≤ sphericalArea (f '' ball 0 1) := by
  have hi : Integrable (fun z : ℂ => (4 : ℝ) / (1 + ‖z‖ ^ 2) ^ 2) := by
    have h := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure ℂ)) (r := 4)
      (by norm_num [Complex.finrank_real_complex])
    convert h.const_mul 4 using 1
    ext z
    rw [show (-(4 : ℝ) / 2) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg (by positivity),
      rpow_natCast, div_eq_mul_inv]
  exact setIntegral_mono_set hi.integrableOn (ae_of_all _ (fun z => by positivity))
    (Eventually.of_forall (image_mono (ball_subset_ball hR'.le)))

end

/--
**Spherical area of a normalized univalent image: the bound and equality case.**
This is a Lean proof of the following formal statement. Let $f$ be holomorphic and injective on
the unit disc $\mathbb{D}$, with $f(0)=0$ and $f'(0)=1$. The spherical area of $f(\mathbb{D})$
is at least half the sphere, with equality if and only if $f(z)=z$ for every $z\in\mathbb{D}$.
For stereographic projection onto the unit sphere, half the sphere has area $2\pi$.

The bound and equality case are credited to S. Yamashita (2000, Theorem 1) (not read; unverified).
J. Grahl, D. Kraus and O. Roth (2020) (not read; unverified) derive the result from an estimate of
Dufresnoy (1941) (not read; unverified).

Source: W. K. Hayman and E. F. Lingham, *Research Problems in Function Theory*, Fiftieth Anniversary
Edition (2019), arXiv:1809.07200v2, Problem 6.78 and Update 6.78, p. 145.
-/
public theorem minimalSphericalAreaOfUnivalentImage_holds :
    minimalSphericalAreaOfUnivalentImage := by
  intro f hf
  have he : EqOn f id (ball 0 1) → sphericalArea (f '' ball 0 1) = 2 * π := by
    intro h
    rw [h.image_eq, image_id, area_unit]
  have hr : sphericalArea (f '' ball 0 1) ≤ 2 * π → EqOn f id (ball 0 1) := by
    intro h
    apply rigidity hf
    intro R hR hR'
    obtain ⟨v, hv, heq⟩ := area_deriv hf hR hR'
    refine ⟨v, hv, ?_⟩
    apply le_of_mul_le_mul_left _ (show 0 < 2 * π by positivity)
    rw [← heq, mul_one]
    exact (area_mono f hR').trans h
  exact ⟨le_of_not_gt fun h => h.ne (he (hr h.le)), fun h => hr h.le, he⟩

end MathlibExt.Analysis.MinimalSphericalAreaUnivalentAMR22Problem6078Wanted
