/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.NutrientEnergyEvolution.Neumann
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Endpoint estimate for the nutrient model

After normalizing the sixth moment, apply the scaled Nash inequality to smooth cutoffs
on dyadic levels. Their derivatives have disjoint supports. The normalization permits a
single choice of smoothing scale at each level, with no dependence on the function.
-/

@[expose] public noncomputable section

namespace Domains.Biology.CancerGenomics.NutrientEnergyEvolution.Neumann

open MeasureTheory Filter Set Topology Metric
open scoped RealInnerProductSpace ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open Domains.Biology.CancerGenomics.NonlocalCahnHilliardNutrient

variable {Ω : Set (E 3)}

private def bump : ContDiffBump (0 : ℝ) := ⟨1, 3 / 2, one_pos, by norm_num⟩
private def cutoff (s : ℝ) := 1 - bump s
private def level (M : ℝ) (j : ℕ) := M * 2 ^ j
private def band (r : ℝ) (f : E 3 → ℝ) (x : E 3) := cutoff (r⁻¹ * f x)

private theorem cutoff_smooth : ContDiff ℝ ∞ cutoff := contDiff_const.sub bump.contDiff
private theorem cutoff_zero {s : ℝ} (h : |s| ≤ 1) : cutoff s = 0 := by
  unfold cutoff
  rw [bump.one_of_mem_closedBall (by simpa [mem_closedBall, bump] using h), sub_self]

private theorem cutoff_one {s : ℝ} (h : 3 / 2 ≤ |s|) : cutoff s = 1 := by
  unfold cutoff
  rw [bump.zero_of_le_dist (by simpa [bump] using h), sub_zero]

private theorem band_smooth (r : ℝ) {f : E 3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (band r f) := cutoff_smooth.comp (contDiff_const.mul hf)

private theorem deriv_support {s : ℝ} (hs : deriv cutoff s ≠ 0) : 1 ≤ |s| ∧ |s| ≤ 3 / 2 := by
  constructor
  · by_contra! h
    have he : cutoff =ᶠ[𝓝 s] fun _ => 0 :=
      ((isOpen_lt continuous_abs continuous_const).eventually_mem h).mono fun x hx =>
        cutoff_zero (le_of_lt hx)
    exact hs (he.deriv_eq.trans (deriv_const _ _))
  · by_contra! h
    have he : cutoff =ᶠ[𝓝 s] fun _ => 1 :=
      ((isOpen_lt continuous_const continuous_abs).eventually_mem h).mono fun x hx =>
        cutoff_one (le_of_lt hx)
    exact hs (he.deriv_eq.trans (deriv_const _ _))

private theorem band_deriv {f : E 3 → ℝ} (hf : ContDiff ℝ ∞ f) (r : ℝ) (x : E 3) (i : Fin 3) :
    partialDeriv i (band r f) x = deriv cutoff (r⁻¹ * f x) * (r⁻¹ * partialDeriv i f x) := by
  have h := (hf.differentiable (by simp) x).hasFDerivAt.const_mul r⁻¹
  have hd := (cutoff_smooth.differentiable (by simp) (r⁻¹ * f x)).hasDerivAt.comp_hasFDerivAt x h
  exact congrArg (fun L : E 3 →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) hd.fderiv

private theorem disjoint_levels : ∃ L > (0 : ℝ), ∀ M > (0 : ℝ), ∀ s : ℝ, ∀ n : ℕ,
    ∑ j ∈ Finset.range n, (deriv cutoff ((level M j)⁻¹ * s)) ^ 2 ≤ L := by
  obtain ⟨B, hB⟩ := bump.hasCompactSupport.deriv.exists_bound_of_continuous
    ((show ContDiff ℝ ∞ (⇑bump) from bump.contDiff).continuous_deriv (by simp))
  refine ⟨B ^ 2 + 1, by positivity, fun M hM s n => ?_⟩
  let d (j : ℕ) := deriv cutoff ((level M j)⁻¹ * s)
  have hpos (j) : 0 < level M j := by unfold level; positivity
  have hs (j) (hj : d j ≠ 0) : level M j ≤ |s| ∧ |s| ≤ level M j * (3 / 2) := by
    have h := deriv_support hj
    rw [abs_mul, abs_inv, abs_of_pos (hpos j), le_inv_mul_iff₀ (hpos j), mul_one,
      inv_mul_le_iff₀ (hpos j)] at h
    exact h
  have lt (i j : ℕ) (h : i < j) : level M i * (3 / 2) < level M j := by
    have le : level M i * 2 ≤ level M j := by
      unfold level
      rw [mul_assoc, ← pow_succ]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) hM.le
    linarith [hpos i]
  by_cases h : ∃ j ∈ Finset.range n, d j ≠ 0
  · obtain ⟨j, hj, hd⟩ := h
    rw [Finset.sum_eq_single_of_mem j hj]
    · unfold cutoff
      rw [deriv_const_sub, neg_sq, ← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (by simpa using hB ((level M j)⁻¹ * s)) 2).trans
        (le_add_of_nonneg_right zero_le_one)
    · intro i _ hi
      have hz : d i = 0 := by
        by_contra hn
        rcases lt_or_gt_of_ne hi with h | h
        · exact (lt i j h).not_ge ((hs j hd).1.trans (hs i hn).2)
        · exact (lt j i h).not_ge ((hs i hn).1.trans (hs j hd).2)
      exact pow_eq_zero_of_le (by decide : 1 ≤ 2) (by simpa using hz : d i ^ 1 = 0)
  · push Not at h
    change ∑ j ∈ Finset.range n, d j ^ 2 ≤ _
    rw [Finset.sum_eq_zero (fun j hj => by rw [h j hj]; norm_num)]
    positivity

private theorem cover_levels {M : ℝ} (hM : 0 < M) (s : ℝ) (n : ℕ) (hs : |s| ≤ 2 * level M n) :
    s ^ 6 ≤ (2 * M) ^ 4 * s ^ 2 + 4 ^ 6 *
      ∑ j ∈ Finset.range n, level M j ^ 6 * cutoff ((level M j)⁻¹ * s) ^ 2 := by
  have p (i) : 0 < level M i := by unfold level; positivity
  induction n with
  | zero =>
    simp only [level, pow_zero, mul_one] at hs
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hs 4) (sq_nonneg s)
    rw [(show Even 4 by decide).pow_abs] at h
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    linarith
  | succ n ih =>
    rw [Finset.sum_range_succ]
    by_cases hn : |s| ≤ 2 * level M n
    · exact (ih hn).trans (by gcongr; exact le_add_of_nonneg_right (by positivity))
    · have hc : 3 / 2 ≤ |(level M n)⁻¹ * s| := by
        rw [abs_mul, abs_inv, abs_of_pos (p n), le_inv_mul_iff₀ (p n)]
        linarith [p n]
      rw [cutoff_one hc, one_pow, mul_one, mul_add]
      have h : |s| ≤ 4 * level M n := by
        unfold level at hs ⊢
        rw [pow_succ] at hs
        linarith
      have hle := pow_le_pow_left₀ (abs_nonneg _) h 6
      rw [(show Even 6 by decide).pow_abs, mul_pow] at hle
      exact hle.trans ((le_add_of_nonneg_left (by positivity)).trans
        (le_add_of_nonneg_left (by positivity)))

private theorem sq_field {f : E 3 → ℝ} (h : MemLp f 2 (volume.restrict Ω)) :
    ‖h.toLp f‖ ^ 2 = ∫ x in Ω, f x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, pairing h.coeFn_toLp h.coeFn_toLp]
  simp only [sq]

private theorem band_mass (hb : Bornology.IsBounded Ω) {f : E 3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (h1 : ∫ x in Ω, f x ^ 6 = 1) {r : ℝ} (hr : 0 < r) :
    r ^ 6 * (∫ x in Ω, |band r f x|) ^ 2 ≤ ∫ x in Ω, band r f x ^ 2 := by
  let u (x) := |f x| ^ 3
  let g (x) := |band r f x|
  have hu : MemLp u 2 (volume.restrict Ω) := by
    have h : Continuous u := hf.continuous.abs.pow 3
    exact (memLp_two_iff_integrable_sq h.aestronglyMeasurable).2
      (((h.pow 2).continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure)
  have hg : MemLp g 2 (volume.restrict Ω) := (smooth_weak hb (band_smooth r hf)).1.abs
  have hu' : ‖hu.toLp u‖ = 1 := by
    have h := sq_field hu
    simp only [u, ← pow_mul, show 3 * 2 = 6 by decide, (show Even 6 by decide).pow_abs, h1] at h
    nlinarith [norm_nonneg (hu.toLp u)]
  have h : r ^ 3 * (∫ x in Ω, g x) ≤ ‖hg.toLp g‖ := by
    rw [← integral_const_mul]
    refine le_trans (b := ⟪hu.toLp u, hg.toLp g⟫) ?_ ((le_abs_self _).trans
      ((abs_real_inner_le_norm _ _).trans (by rw [hu', one_mul])))
    rw [pairing hu.coeFn_toLp hg.coeFn_toLp]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (by positivity) (abs_nonneg _))
      (hu.integrable_mul hg) ?_
    filter_upwards with x
    by_cases h : |f x| ≤ r
    · have hz : |r⁻¹ * f x| ≤ 1 := by
        rw [abs_mul, abs_inv, abs_of_pos hr, inv_mul_le_iff₀ hr, mul_one]; exact h
      simp [g, band, cutoff_zero hz]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le (le_of_not_ge h) 3) (abs_nonneg _)
  have hh := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hr.le 3)
    (integral_nonneg (fun x => abs_nonneg (band r f x)) (μ := volume.restrict Ω))) h 2
  rw [mul_pow, ← pow_mul, sq_field hg] at hh
  simpa only [g, sq_abs] using hh

private theorem band_estimate (hΩ : IsBoundedC2Domain Ω) :
    ∃ M ≥ (1 : ℝ), ∃ A > (0 : ℝ), ∀ f : E 3 → ℝ, ∀ hf : ContDiff ℝ ∞ f,
      (∫ x in Ω, f x ^ 6) = 1 → ∀ r ≥ M,
        r ^ 6 * (∫ x in Ω, band r f x ^ 2) ≤
          A * (r ^ 2 * dirichlet (smooth hΩ.2.1 ⟨band r f, band_smooth r hf⟩)) := by
  obtain ⟨C, hc, hn⟩ := nash hΩ
  let M := 1 + 2 * C
  have hp : 0 < M := by unfold M; positivity
  have hm : 1 ≤ M := by unfold M; linarith
  have hm3 : 2 * C ≤ M ^ 3 := by
    have h := pow_le_pow_right₀ hm (by decide : 1 ≤ 3)
    rw [pow_one] at h
    unfold M at *; linarith
  refine ⟨M, hm, 2 * C * M ^ 2, by positivity, fun f hf h1 r hr => ?_⟩
  have hr' := hp.trans_le hr
  have ht : M / r ^ 2 ∈ Ioc (0 : ℝ) 1 := by
    refine ⟨by positivity, (div_le_iff₀ (by positivity)).2 ?_⟩
    nlinarith
  let v := smooth hΩ.2.1 ⟨band r f, band_smooth r hf⟩
  let w := ∫ x in Ω, band r f x ^ 2
  let b := ∫ x in Ω, |band r f x|
  have hval := (smooth_weak hΩ.2.1 (band_smooth r hf)).1
  have hv : ‖value Ω v‖ ^ 2 = w := sq_field hval
  have he : (∫ x in Ω, |value Ω v x|) = b := integral_congr_ae (hval.coeFn_toLp.fun_comp abs)
  have h := hn (M / r ^ 2) ht v
  rw [hv, he] at h
  have hw : 0 ≤ w := hv ▸ sq_nonneg _
  have hb : r ^ 6 * b ^ 2 ≤ w := band_mass hΩ.2.1 hf h1 hr'
  have e : r ^ 6 * (C * ((M / r ^ 2) ^ 2 * dirichlet v + b ^ 2 / (M / r ^ 2) ^ 3)) =
      C * M ^ 2 * (r ^ 2 * dirichlet v) + r ^ 6 * (C * (r ^ 6 * b ^ 2) / M ^ 3) := by
    field_simp
  have hle := mul_le_mul_of_nonneg_left h (pow_nonneg hr'.le 6)
  rw [e] at hle
  have ha : C * (r ^ 6 * b ^ 2) / M ^ 3 ≤ w / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hb hc.le, mul_le_mul_of_nonneg_left hm3 hw]
  change r ^ 6 * w ≤ 2 * C * M ^ 2 * (r ^ 2 * dirichlet v)
  linarith only [hle, mul_le_mul_of_nonneg_left ha (pow_nonneg hr'.le 6)]

private theorem sum_energy (hb : Bornology.IsBounded Ω) :
    ∃ L > (0 : ℝ), ∀ M > (0 : ℝ), ∀ f : E 3 → ℝ, ∀ hf : ContDiff ℝ ∞ f, ∀ n : ℕ,
      ∑ j ∈ Finset.range n, level M j ^ 2 *
        dirichlet (smooth hb ⟨band (level M j) f, band_smooth _ hf⟩) ≤
      L * dirichlet (smooth hb ⟨f, hf⟩) := by
  obtain ⟨L, hl, hd⟩ := disjoint_levels
  refine ⟨L, hl, fun M hm f hf n => ?_⟩
  have eq {g : E 3 → ℝ} (hg : ContDiff ℝ ∞ g) (i) :
      ‖grad Ω i (smooth hb ⟨g, hg⟩)‖ ^ 2 = ∫ x in Ω, partialDeriv i g x ^ 2 :=
    sq_field ((smooth_weak hb hg).2 i).1
  have hi {g : E 3 → ℝ} (hg : ContDiff ℝ ∞ g) (i) :
      IntegrableOn (fun x => partialDeriv i g x ^ 2) Ω := by
    have h := ((smooth_weak hb hg).2 i).1
    exact (memLp_two_iff_integrable_sq h.aestronglyMeasurable).1 h
  unfold dirichlet
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  let G (j : ℕ) (x : E 3) := level M j ^ 2 * partialDeriv i (band (level M j) f) x ^ 2
  have hG (j : ℕ) (_ : j ∈ Finset.range n) : IntegrableOn (G j) Ω :=
    (hi (band_smooth (level M j) hf) i).const_mul _
  simp_rw [eq, ← integral_const_mul]
  rw [← integral_finsetSum _ hG]
  apply integral_mono (integrable_finsetSum _ hG) ((hi hf i).const_mul L)
  intro x
  refine le_trans (b := (∑ j ∈ Finset.range n, (deriv cutoff ((level M j)⁻¹ * f x)) ^ 2) *
      partialDeriv i f x ^ 2) ?_ (mul_le_mul_of_nonneg_right (hd M hm (f x) n) (sq_nonneg _))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  have hp : 0 < level M j := by unfold level; positivity
  unfold G
  rw [band_deriv hf]
  exact le_of_eq (by field_simp)

private theorem normalized (hΩ : IsBoundedC2Domain Ω) :
    ∃ A > (0 : ℝ), ∀ f : E 3 → ℝ, ∀ hf : ContDiff ℝ ∞ f, (∫ x in Ω, f x ^ 6) = 1 →
      1 ≤ A * ‖smooth hΩ.2.1 ⟨f, hf⟩‖ ^ 2 := by
  have hb := hΩ.2.1
  obtain ⟨M, hm, A, ha, h⟩ := band_estimate hΩ
  obtain ⟨L, hl, he⟩ := sum_energy hb
  have hp := zero_lt_one.trans_le hm
  refine ⟨(2 * M) ^ 4 + 4 ^ 6 * A * L, by positivity, fun f hf h1 => ?_⟩
  obtain ⟨B, hB⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B (by norm_num : (1 : ℝ) < 2)
  let r := level M
  have hr (j : ℕ) : M ≤ r j := le_mul_of_one_le_right hp.le (one_le_pow₀ (by norm_num))
  have hC (j : ℕ) : Continuous (band (r j) f) := (band_smooth _ hf).continuous
  have hi {g : E 3 → ℝ} (hg : Continuous g) : IntegrableOn g Ω :=
    (hg.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  let W (j : ℕ) (x : E 3) := r j ^ 6 * band (r j) f x ^ 2
  have hw (j) (_ : j ∈ Finset.range n) : IntegrableOn (W j) Ω :=
    (hi ((hC j).pow 2)).const_mul _
  have hi2 : IntegrableOn (fun x => f x ^ 2) Ω := hi (hf.continuous.pow 2)
  have hi6 : IntegrableOn (fun x => f x ^ 6) Ω := hi (hf.continuous.pow 6)
  have hcover : 1 ≤ (2 * M) ^ 4 * (∫ x in Ω, f x ^ 2) +
      4 ^ 6 * ∑ j ∈ Finset.range n, r j ^ 6 * (∫ x in Ω, band (r j) f x ^ 2) := by
    rw [← h1]
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ hw, ← integral_const_mul,
      ← integral_add (hi2.const_mul ((2 * M) ^ 4))
        ((integrable_finsetSum _ hw).const_mul (4 ^ 6))]
    refine setIntegral_mono_on hi6
      ((hi2.const_mul _).add ((integrable_finsetSum _ hw).const_mul _))
      (domain hΩ).1.measurableSet fun x hx => cover_levels hp _ n ?_
    have hh := hB x (subset_closure hx)
    rw [Real.norm_eq_abs] at hh
    have hpow : 0 ≤ (2 : ℝ) ^ n := by positivity
    exact (hh.trans hn.le).trans (by unfold level; nlinarith)
  let v := smooth hb ⟨f, hf⟩
  have hs := Finset.sum_le_sum (s := Finset.range n) (fun j _ => h f hf h1 (r j) (hr j))
  rw [← Finset.mul_sum] at hs
  have hz := hs.trans (mul_le_mul_of_nonneg_left (he M hp f hf n) ha.le)
  have hv : ‖value Ω v‖ ^ 2 = ∫ x in Ω, f x ^ 2 := sq_field (smooth_weak hb hf).1
  have hd : 0 ≤ dirichlet v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← hv] at hcover
  change 1 ≤ _ * ‖v‖ ^ 2
  rw [norm_sq]
  change 1 ≤ _ * (‖value Ω v‖ ^ 2 + dirichlet v)
  have ht := mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ 4 ^ 6)
  have hv' : 0 ≤ 4 ^ 6 * A * L * ‖value Ω v‖ ^ 2 := by positivity
  have hd' : 0 ≤ (2 * M) ^ 4 * dirichlet v := by positivity
  linarith only [hcover, ht, hv', hd']

private theorem sixth_smooth (hΩ : IsBoundedC2Domain Ω) :
    ∃ C > (0 : ℝ), ∀ f : E 3 → ℝ, ∀ hf : ContDiff ℝ ∞ f,
      (∫ x in Ω, f x ^ 6) ≤ C * ‖smooth hΩ.2.1 ⟨f, hf⟩‖ ^ 6 := by
  obtain ⟨A, ha, h⟩ := normalized hΩ
  refine ⟨A ^ 3, by positivity, fun f hf => ?_⟩
  let I := ∫ x in Ω, f x ^ 6
  let v := smooth hΩ.2.1 ⟨f, hf⟩
  by_cases hi : 0 < I
  · let a := I ^ ((1 : ℝ) / 6)
    have hp : 0 < a := Real.rpow_pos_of_pos hi _
    have he : a ^ 6 = I := by
      unfold a
      rw [← Real.rpow_mul_natCast hi.le]; norm_num
    let g (x : E 3) := a⁻¹ * f x
    have hg : ContDiff ℝ ∞ g := contDiff_const.mul hf
    have hI : ∫ x in Ω, g x ^ 6 = 1 := by
      simp only [g, mul_pow, integral_const_mul, inv_pow, he]
      exact inv_mul_cancel₀ hi.ne'
    have hw : smooth hΩ.2.1 ⟨g, hg⟩ = a⁻¹ • v := by
      apply value_injective (domain hΩ).1
      rw [map_smul]
      apply Lp.ext
      exact (smooth_weak hΩ.2.1 hg).1.coeFn_toLp.trans ((Lp.coeFn_smul a⁻¹ (value Ω v)).trans
        ((smooth_weak hΩ.2.1 hf).1.coeFn_toLp.const_smul a⁻¹)).symm
    have hm := h g hg hI
    rw [hw, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ a⁻¹), mul_pow, inv_pow,
      ← mul_assoc, mul_comm A, mul_assoc, le_inv_mul_iff₀ (sq_pos_of_pos hp), mul_one] at hm
    have hn := pow_le_pow_left₀ (sq_nonneg a) hm 3
    rw [← pow_mul, mul_pow, ← pow_mul, show 2 * 3 = 6 by decide, he] at hn
    exact hn
  · exact (not_lt.1 hi).trans (by positivity)

/-- On a bounded connected regular `C²` sublevel set in three dimensions, each graph value
has integrable sixth power, with sixth moment bounded by a fixed positive constant times
the sixth power of the graph norm. -/
theorem sixth (hΩ : IsBoundedC2Domain Ω) :
    ∃ C > (0 : ℝ), ∀ v : V Ω, IntegrableOn (fun x => value Ω v x ^ 6) Ω ∧
      (∫ x in Ω, value Ω v x ^ 6) ≤ C * ‖v‖ ^ 6 := by
  obtain ⟨C, hc, he⟩ := sixth_smooth hΩ
  refine ⟨C, hc, fun v => ?_⟩
  obtain ⟨w, hw, hlim⟩ := mem_closure_iff_seq_limit.1 (dense hΩ v)
  have hL := ((value Ω).continuous.tendsto v).comp hlim
  obtain ⟨p, hp, hpt⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ENNReal) ≠ 0)
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun n => value Ω (w n)) (value Ω v)).1 hL)
    ).exists_seq_tendsto_ae
  let F (n : ℕ) (x : E 3) := ENNReal.ofReal (value Ω (w (p n)) x ^ 6)
  have hm (n) : Measurable (F n) :=
    ENNReal.continuous_ofReal.measurable.comp ((Lp.stronglyMeasurable _).measurable.pow_const 6)
  have hn (f : E 3 → ℝ) : 0 ≤ᵐ[volume.restrict Ω] fun x => f x ^ 6 :=
    ae_of_all _ fun _ => (show Even 6 by decide).pow_nonneg _
  have hu (n) : (∫⁻ x in Ω, F n x) ≤ ENNReal.ofReal (C * ‖w (p n)‖ ^ 6) := by
    obtain ⟨g, hg⟩ := hw (p n)
    have hrep : ⇑(value Ω (w (p n))) =ᵐ[volume.restrict Ω] g.val := by
      rw [← hg]
      exact (smooth_weak hΩ.2.1 g.2).1.coeFn_toLp
    have hi : IntegrableOn (fun x => g.val x ^ 6) Ω :=
      ((g.2.continuous.pow 6).continuousOn.integrableOn_compact hΩ.2.1.isCompact_closure).mono_set
        subset_closure
    refine le_trans (le_of_eq (lintegral_congr_ae
      (hrep.fun_comp (fun t => ENNReal.ofReal (t ^ 6))))) ?_
    simp only [Function.comp_apply]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (hn _), ← hg]
    exact ENNReal.ofReal_le_ofReal (he g.val g.2)
  have hv : (∫⁻ x in Ω, ENNReal.ofReal (value Ω v x ^ 6)) ≤ ENNReal.ofReal (C * ‖v‖ ^ 6) := by
    have htop := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (((hlim.comp hp.tendsto_atTop).norm.pow 6).const_mul C)
    refine le_trans ?_ ((liminf_le_liminf (Eventually.of_forall hu)).trans_eq htop.liminf_eq)
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (lintegral_liminf_le hm)
    filter_upwards [hpt] with x hx
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hx.pow 6)).liminf_eq.symm
  have hm' := (Lp.stronglyMeasurable (value Ω v)).measurable.pow_const 6
  refine ⟨⟨hm'.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (hn _)).2
    (hv.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (hn _) hm'.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hv).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end Domains.Biology.CancerGenomics.NutrientEnergyEvolution.Neumann
