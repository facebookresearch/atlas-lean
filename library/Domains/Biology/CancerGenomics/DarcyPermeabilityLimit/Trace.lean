/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DarcyPermeabilityLimit.Averages
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Boundary restriction in square mean

On an inward patch the error estimate and the average bound at scale one control the boundary
restriction of a smooth function by its first Sobolev norm. Sum over the finite cover before
passing to limits, so that the approximating functions have a single global trace.
-/

open Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal ContDiff

namespace Domains.Biology.CancerGenomics.DarcyPermeabilityLimit

local notation "X" => E 3

variable {Ω : Set X} {u : X → ℝ}

private theorem patch_restriction (hΩ : IsBoundedC3Domain Ω) (U : Set X) (hU : IsOpen U)
    (p : Profile) (hin : ∀ z ∈ closure Ω ∩ U, ∀ v ∈ ball p.center p.radius,
      ∀ t ∈ Ioc (0 : ℝ) 1, z + t • v ∈ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : X → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ z in U, f z ^ 2 ∂surfaceMeasure Ω) ≤ C * ((∫ z in Ω, f z ^ 2) +
        ∫ z in Ω, ∑ i, (partialDeriv i f z) ^ 2) := by
  have := finite_surfaceMeasure hΩ
  let μ := (surfaceMeasure Ω).restrict U
  obtain ⟨B, hB, hg⟩ := surfaceMeasure_ball_le hΩ
  have hμ (y : X) (r : ℝ) (hr : 0 < r) : μ.real (ball y r) ≤ B.toReal * r ^ 2 := by
    rw [Measure.real_def]
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top hB (ENNReal.pow_ne_top
      ENNReal.ofReal_ne_top)) ((Measure.restrict_le_self _).trans (hg y r hr))).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le]
  have hfront : ∀ᵐ z ∂surfaceMeasure Ω, z ∈ frontier Ω :=
    Measure.ae_smul_measure (ae_restrict_mem isClosed_frontier.measurableSet) _
  have he : ∀ᵐ z ∂μ, ∀ v ∈ ball p.center p.radius, ∀ t ∈ Ioc (0 : ℝ) 1, z + t • v ∈ Ω := by
    filter_upwards [ae_restrict_of_ae hfront, ae_restrict_mem hU.measurableSet] with z hz hz'
    exact hin z ⟨frontier_subset_closure hz, hz'⟩
  obtain ⟨C, hC, h⟩ := p.patch_estimates ENNReal.toReal_nonneg hμ he
  refine ⟨2 * C, by positivity, fun f hf hc => ?_⟩
  obtain ⟨herr, hav⟩ := h 1 ⟨zero_lt_one, le_rfl⟩ f hf hc
  rw [mul_one] at herr
  rw [div_one] at hav
  have ha : MemLp (p.average 1 f) 2 μ := by
    have hm : MemLp f 2 (volume.restrict Ω) := hf.continuous.memLp_of_hasCompactSupport hc
    obtain ⟨hs, hk⟩ := p.smooth_average zero_lt_one hΩ hm
    apply (hs.continuous.memLp_of_hasCompactSupport hk).ae_eq
    filter_upwards [he] with z hz
    apply integral_congr_ae
    refine Eventually.of_forall fun v => ?_
    by_cases hv : v ∈ tsupport p.density
    · simp only [indicator_of_mem (hz v (p.supported hv) 1 ⟨zero_lt_one, le_rfl⟩)]
    · simp [image_eq_zero_of_notMem_tsupport hv]
  have hm : MemLp f 2 μ := hf.continuous.memLp_of_hasCompactSupport hc
  have hd := (ha.sub hm).integrable_sq
  have ha₂ := ha.integrable_sq
  calc
    _ ≤ ∫ z, 2 * ((p.average 1 f z - f z) ^ 2 + (p.average 1 f z) ^ 2) ∂μ := by
      apply integral_mono hm.integrable_sq ((hd.add ha₂).const_mul 2)
      intro z
      simp only [Pi.add_apply, Pi.sub_apply]
      nlinarith [sq_nonneg (2 * p.average 1 f z - f z)]
    _ ≤ _ := by
      rw [integral_const_mul, integral_add (f := fun z => (p.average 1 f z - f z) ^ 2)
        hd ha₂]
      linarith

private theorem sum_patches {ι : Type} (s : Finset ι) (U : ι → Set X) (ho : ∀ i, IsOpen (U i))
    (hcov : closure Ω ⊆ ⋃ i ∈ s, U i) (hu : MemLp u 2 (surfaceMeasure Ω)) :
    (∫ z, u z ^ 2 ∂surfaceMeasure Ω) ≤ ∑ i ∈ s, ∫ z in U i, u z ^ 2 ∂surfaceMeasure Ω := by
  let g := fun i => (U i).indicator (fun z => u z ^ 2)
  have hi (i) (_ : i ∈ s) : Integrable (g i) (surfaceMeasure Ω) :=
    hu.integrable_sq.indicator (ho i).measurableSet
  have hfront : ∀ᵐ z ∂surfaceMeasure Ω, z ∈ frontier Ω :=
    Measure.ae_smul_measure (ae_restrict_mem isClosed_frontier.measurableSet) _
  refine (integral_mono_ae hu.integrable_sq (integrable_finsetSum s hi) ?_).trans_eq ?_
  · filter_upwards [hfront] with z hz
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hcov (frontier_subset_closure hz))
    refine le_trans (le_of_eq (indicator_of_mem hzi (fun z => u z ^ 2)).symm)
      (Finset.single_le_sum (f := fun j => g j z) ?_ hi)
    exact fun j _ => indicator_nonneg (fun _ _ => sq_nonneg _) _
  · rw [integral_finsetSum s hi]
    exact Finset.sum_congr rfl fun j _ => integral_indicator (ho j).measurableSet

/-- On a bounded three-dimensional domain with `C³` boundary, the boundary integral of the square
of a smooth compactly supported function is bounded by a common nonnegative constant times
the sum of the integrals of the squared function and squared first partials over the domain.
The boundary measure is the normalized Hausdorff measure `surfaceMeasure Ω`. -/
public theorem smooth_trace_bound (hΩ : IsBoundedC3Domain Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : X → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ z, f z ^ 2 ∂surfaceMeasure Ω) ≤ C * ((∫ z in Ω, f z ^ 2) +
        ∑ i, ∫ z in Ω, (partialDeriv i f z) ^ 2) := by
  classical
  have := finite_surfaceMeasure hΩ
  obtain ⟨s, r, hr, hcov, hin⟩ := exists_inward_cover hΩ
  let U := fun i : closure Ω => ball i.val (2 * r i)
  have ho (i) : IsOpen (U i) := isOpen_ball
  have hcov' : closure Ω ⊆ ⋃ i ∈ s, U i := by
    refine hcov.trans (iUnion₂_mono fun i _ => ball_subset_ball ?_)
    rw [two_mul]
    exact le_add_of_nonneg_left (hr i).le
  have h (i : closure Ω) (hi : i ∈ s) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ f : X → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
        (∫ z in U i, f z ^ 2 ∂surfaceMeasure Ω) ≤ C * ((∫ z in Ω, f z ^ 2) +
          ∫ z in Ω, ∑ j, (partialDeriv j f z) ^ 2) := by
    obtain ⟨a, δ, hδ, he⟩ := hin i hi
    exact patch_restriction hΩ (U i) (ho i) (Profile.inBall a hδ) he
  choose! C hC hb using h
  refine ⟨∑ i ∈ s, C i, Finset.sum_nonneg hC, fun f hf hc => ?_⟩
  have hm : MemLp f 2 (surfaceMeasure Ω) := hf.continuous.memLp_of_hasCompactSupport hc
  have hi (i) (_ : i ∈ (Finset.univ : Finset (Fin 3))) :
      IntegrableOn (fun z => (partialDeriv i f z) ^ 2) Ω := by
    have hd : Continuous (partialDeriv i f) :=
      (hf.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (hd.memLp_of_hasCompactSupport (p := 2) (hc.fderiv_apply ℝ _)).integrable_sq
  rw [← integral_finsetSum _ hi, Finset.sum_mul]
  exact (sum_patches s U ho hcov' hm).trans (Finset.sum_le_sum fun i hi => hb i hi f hf hc)

/-! ### Jointly measurable limits of square-mean Cauchy families -/

variable {f : ℕ → ℝ → X → ℝ}

/-- For a jointly measurable real function of time and position, the spatial `L²` seminorm
is a measurable extended-real function of time for any s-finite spatial measure. -/
public theorem measurable_slice_norm (μ : Measure X) [SFinite μ] {w : ℝ → X → ℝ}
    (hw : Measurable (Function.uncurry w)) : Measurable fun t => eLpNorm (w t) 2 μ := by
  simp_rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by simp) hw.of_uncurry_left.aestronglyMeasurable]
  exact (Measurable.lintegral_prod_right' (ν := μ) (hw.eNorm.pow_const _)).pow_const _

private theorem fast_selector (μ : Measure X) [SFinite μ]
    (hf : ∀ j, Measurable (Function.uncurry (f j))) (n : ℕ) :
    ∃ k : ℝ → ℕ, Measurable k ∧ ∀ t, n ≤ k t ∧
      (Tendsto (fun p : ℕ × ℕ => eLpNorm (f p.1 t - f p.2 t) 2 μ) atTop (𝓝 0) →
        ∀ a b, k t ≤ a → k t ≤ b → eLpNorm (f a t - f b t) 2 μ < (2⁻¹ : ℝ≥0∞) ^ n) := by
  classical
  let B := (2⁻¹ : ℝ≥0∞) ^ n
  let P := fun t (k : ℕ) => ∀ a b, k ≤ a → k ≤ b → eLpNorm (f a t - f b t) 2 μ < B
  have hP (k) : MeasurableSet {t | P t k} := by
    simp only [P, ofPred_forall]
    refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_lt (measurable_slice_norm (w := fun t => f a t - f b t)
      μ ((hf a).sub (hf b))) measurable_const
  let Q := fun t k => P t k ∨ ¬∃ j, P t j
  have hm (k) : MeasurableSet {t | Q t k} := by
    have hex : MeasurableSet {t | ∃ j, P t j} := by
      rw [ofPred_exists]
      exact MeasurableSet.iUnion hP
    exact (hP k).union hex.compl
  have h (t) : ∃ k, Q t k := by
    by_cases ht : ∃ j, P t j
    · exact ⟨ht.choose, .inl ht.choose_spec⟩
    · exact ⟨0, .inr ht⟩
  refine ⟨fun t => max n (Nat.find (h t)), measurable_const.max (measurable_find h hm),
    fun t => ⟨le_max_left _ _, fun ht a b ha hb => ?_⟩⟩
  have ex : ∃ k, P t k := eventually_atTop_prod_self.mp
    (ht.eventually (gt_mem_nhds (show 0 < B from pos_iff_ne_zero.mpr
      (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by simp))))))
  exact ((Nat.find_spec (h t)).resolve_right (not_not.mpr ex)) a b
    ((le_max_right _ _).trans ha) ((le_max_right _ _).trans hb)

private theorem measurable_limit (μ : Measure X) [SFinite μ]
    (hf : ∀ j, Measurable (Function.uncurry (f j))) :
    ∃ g : ℝ → X → ℝ, Measurable (Function.uncurry g) ∧ ∀ t,
      (∀ j, MemLp (f j t) 2 μ) →
      Tendsto (fun p : ℕ × ℕ => eLpNorm (f p.1 t - f p.2 t) 2 μ) atTop (𝓝 0) →
      MemLp (g t) 2 μ ∧ ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
        Tendsto (fun j => eLpNorm (f (k j) t - g t) 2 μ) atTop (𝓝 0) := by
  choose k hk hs using fast_selector μ hf
  let F := fun n t => f (k n t) t
  let g := fun t x => limsup (fun n => F n t x) atTop
  have hm (n) : Measurable (Function.uncurry (F n)) := by
    have hG : Measurable (fun z : (ℝ × X) × ℕ => f z.2 z.1.1 z.1.2) :=
      measurable_from_prod_countable_left fun j => hf j
    exact hG.comp (measurable_id.prodMk ((hk n).comp measurable_fst))
  refine ⟨g, Measurable.limsup hm, fun t hmem ht => ?_⟩
  let B := fun n : ℕ => (2⁻¹ : ℝ≥0∞) ^ n
  have hB : ∑' n, B n ≠ ⊤ := ENNReal.tsum_geometric_two.trans_ne ENNReal.ofNat_ne_top
  have hmono : Antitone B := fun _ _ h => pow_le_pow_of_le_one zero_le
    (ENNReal.inv_le_one.mpr (by norm_num)) h
  have hc (N n m : ℕ) (hn : N ≤ n) (hm : N ≤ m) :
      eLpNorm (F n t - F m t) 2 μ < B N := by
    rcases le_total (k n t) (k m t) with h | h
    · exact ((hs n t).2 ht _ _ le_rfl h).trans_le (hmono hn)
    · exact ((hs m t).2 ht _ _ h le_rfl).trans_le (hmono hm)
  have hf' (n) : AEStronglyMeasurable (F n t) μ := (hmem _).aestronglyMeasurable
  have hl : ∀ᵐ x ∂μ, Tendsto (fun n => F n t x) atTop (𝓝 (g t x)) := by
    filter_upwards [Lp.ae_tendsto_of_cauchy_eLpNorm hf' (by norm_num) hB hc] with x hx
    obtain ⟨a, ha⟩ := hx
    unfold g
    rw [ha.limsup_eq]
    exact ha
  have hlim := Lp.cauchy_tendsto_of_tendsto hf' (g t) hB hc hl
  exact ⟨Lp.memLp_of_cauchy_tendsto (by norm_num) (fun n => hmem (k n t)) _ hlim,
    fun n => k n t, tendsto_atTop_mono (fun n => (hs n t).1) tendsto_id, hlim⟩

private theorem boundary_cauchy (hΩ : IsBoundedC3Domain Ω) {ψ : ℕ → X → ℝ}
    {d : Fin 3 → X → ℝ} (hψ : ∀ j, ContDiff ℝ ∞ (ψ j) ∧ HasCompactSupport (ψ j))
    (h : Tendsto (fun j => eLpNorm (ψ j - u) 2 (volume.restrict Ω)) atTop (𝓝 0))
    (hd : ∀ i : Fin 3, Tendsto (fun j => eLpNorm (partialDeriv i (ψ j) - d i) 2
      (volume.restrict Ω)) atTop (𝓝 0)) :
    Tendsto (fun p : ℕ × ℕ => eLpNorm (ψ p.1 - ψ p.2) 2 (surfaceMeasure Ω)) atTop (𝓝 0) := by
  have := finite_surfaceMeasure hΩ
  have hnorm {ν : Measure X} {v : X → ℝ} (hv : MemLp v 2 ν) :
      eLpNorm v 2 ν = ENNReal.ofReal (Real.sqrt (∫ z, v z ^ 2 ∂ν)) := by
    rw [hv.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)]
    simp [Real.sqrt_eq_rpow, sq_abs, one_div]
  have hsq {v : ℕ → X → ℝ} {w : X → ℝ} (hm : ∀ n, MemLp (v n) 2 (volume.restrict Ω))
      (hv : Tendsto (fun n => eLpNorm (v n - w) 2 (volume.restrict Ω)) atTop (𝓝 0)) :
      Tendsto (fun p : ℕ × ℕ => ∫ z in Ω, ((v p.1 - v p.2) z) ^ 2) atTop (𝓝 0) := by
    have hpair : Tendsto (fun p : ℕ × ℕ => eLpNorm (v p.1 - v p.2) 2 (volume.restrict Ω))
        atTop (𝓝 0) := by
      rw [← prod_atTop_atTop_eq]
      have H := (hv.comp (tendsto_fst (g := (atTop : Filter ℕ)))).add
        (hv.comp (tendsto_snd (f := (atTop : Filter ℕ))))
      rw [add_zero] at H
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H (fun _ => zero_le) ?_
      intro p
      simpa only [sub_sub_sub_cancel_right, Function.comp_apply] using
        eLpNorm_sub_le (f := v p.1 - w) (g := v p.2 - w) (μ := volume.restrict Ω)
          (show (1 : ℝ≥0∞) ≤ 2 by norm_num)
    have H := (ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp hpair).pow 2
    simp only [ENNReal.toReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at H
    refine H.congr' (Eventually.of_forall fun p => ?_)
    dsimp only [Function.comp_apply]
    rw [hnorm ((hm _).sub (hm _)), ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  have hv := hsq (fun j => (hψ j).1.continuous.memLp_of_hasCompactSupport (hψ j).2) h
  have hi (i : Fin 3) := hsq (v := fun n => partialDeriv i (ψ n)) (w := d i) (fun n =>
    (((hψ n).1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((hψ n).2.fderiv_apply ℝ _)) (hd i)
  obtain ⟨C, _, hC⟩ := smooth_trace_bound hΩ
  have H := (hv.add (tendsto_finsetSum Finset.univ (fun i _ => hi i))).const_mul C
  simp only [Finset.sum_const_zero, add_zero, mul_zero] at H
  have ht : Tendsto (fun p : ℕ × ℕ => ∫ z, ((ψ p.1 - ψ p.2) z) ^ 2 ∂surfaceMeasure Ω)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H
      (fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
    intro p
    have hp := hC (ψ p.1 - ψ p.2) ((hψ p.1).1.sub (hψ p.2).1) ((hψ p.1).2.sub (hψ p.2).2)
    simpa only [partialDeriv, fderiv_sub ((hψ p.1).1.differentiable (by simp) _)
      ((hψ p.2).1.differentiable (by simp) _), sub_apply, Pi.sub_apply] using hp
  have hl := ENNReal.tendsto_ofReal ht.sqrt
  rw [Real.sqrt_zero, ENNReal.ofReal_zero] at hl
  exact hl.congr' (Eventually.of_forall fun p => (hnorm
    (((hψ p.1).1.continuous.sub (hψ p.2).1.continuous).memLp_of_hasCompactSupport
      ((hψ p.1).2.sub (hψ p.2).2))).symm)

/-- On a bounded three-dimensional domain with `C³` boundary, a jointly measurable family
of functions has a jointly measurable boundary representative that satisfies the sequential
`IsTraceOn 2` condition at every time with an `H¹` witness, for every such witness. -/
public theorem measurable_trace (hΩ : IsBoundedC3Domain Ω) {w : ℝ → X → ℝ}
    (hw : Measurable (Function.uncurry w)) :
    ∃ g : ℝ → X → ℝ, Measurable (Function.uncurry g) ∧ ∀ t (D : (Fin 3 → ℕ) → X → ℝ),
      IsSobolevWitness 1 2 Ω (w t) D → IsTraceOn 2 Ω (w t) D (g t) := by
  have := finite_surfaceMeasure hΩ
  obtain ⟨S, hm, hs⟩ := smooth_approximation hΩ
  obtain ⟨g, hg, h⟩ := measurable_limit (f := fun j t => S j (w t))
    (surfaceMeasure Ω) (fun j => hm j w hw)
  refine ⟨g, hg, fun t D ht => ?_⟩
  obtain ⟨hc, hv, hd⟩ := hs (w t) D ht
  have he := boundary_cauchy (ψ := fun j => S j (w t)) (u := w t) hΩ
    (d := fun i => D (Pi.single i 1)) hc hv hd
  obtain ⟨hmem, k, hk, hlim⟩ := h t
    (fun j => (hc j).1.continuous.memLp_of_hasCompactSupport (hc j).2) he
  exact ⟨hmem, fun j => S (k j) (w t), fun j => hc (k j), hv.comp hk,
    fun i => (hd i).comp hk, hlim⟩

end Domains.Biology.CancerGenomics.DarcyPermeabilityLimit
