/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.DiffusiveFear.Error
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Initial values of the reflected approximation

The two integrals use opposite changes of variable. At a boundary point,
normalize by the sum of the diffusion length and the absolute defining function.
After passing to a subsequence, the two membership tests have complementary limits
almost everywhere: opposite half-spaces for positive limiting length ratio, and the
whole space and the empty set for ratio zero. No boundary trace of the datum is needed.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Dynamics.DiffusiveFear

open Set Filter Topology InnerProductSpace Metric Real MeasureTheory Asymptotics
open scoped RealInnerProductSpace ContDiff
open MathlibExt.Analysis.PDE.HeatKernel

variable {n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "D" => fderiv ℝ
variable {Ω : Set (EuclideanSpace ℝ (Fin n))} {ρ f : EuclideanSpace ℝ (Fin n) → ℝ}
  {d M t : ℝ} {x : EuclideanSpace ℝ (Fin n)}

private lemma rescale {h : ℝ} (hh : 0 < h) (z : X) :
    (√h) ^ Module.finrank ℝ X * heatKernel X h (√h • z) = heatKernel X 1 z := by
  let N := Module.finrank ℝ X
  have hr : (√h) ^ N = h ^ ((N : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hh.le]
    congr 1; ring
  unfold heatKernel
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hh.le,
    show -(h * ‖z‖ ^ 2) / (4 * h) = -‖z‖ ^ 2 / (4 * 1) by field_simp,
    Real.mul_rpow (by positivity : 0 ≤ 4 * π) hh.le, mul_one, hr]
  rw [← mul_assoc, mul_left_comm, ← Real.rpow_add hh]
  simp [N, neg_div]

/-- The whole-space convolution at positive time can be evaluated using the kernel at
unit time and the translated, rescaled datum. -/
private lemma convolution_scale {h : ℝ} (hh : 0 < h) (f : X → ℝ) (x : X) :
    heatConvolution n f h x = ∫ z, f (x - √h • z) * heatKernel X 1 z := by
  let F := fun y => f (x - y) * heatKernel X h y
  have he : heatConvolution n f h x = ∫ y, F y := by
    unfold heatConvolution
    rw [← integral_sub_left_eq_self (fun y => f y * heatKernel X h (x - y)) volume x]
    simp only [sub_sub_cancel, F]
  rw [he]
  have hs := Measure.integral_comp_smul_of_nonneg (volume : Measure X) F (√h)
    (hR := Real.sqrt_nonneg _)
  have hp := pow_ne_zero (Module.finrank ℝ X) (Real.sqrt_pos.mpr hh).ne'
  calc
    _ = (√h) ^ Module.finrank ℝ X * ∫ z, F (√h • z) := by
      rw [hs, smul_eq_mul, mul_inv_cancel_left₀ hp]
    _ = _ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only [F]
      rw [mul_left_comm, rescale hh]

private lemma quotient {u : ℕ → X} {r : ℕ → ℝ} {v : ℕ → X} {w : X}
    (h : ContDiff ℝ ∞ ρ) (hu : Tendsto u atTop (𝓝 x)) (hr : Tendsto r atTop (𝓝 0))
    (hp : ∀ i, 0 < r i) (hv : Tendsto v atTop (𝓝 w)) :
    Tendsto (fun i => (ρ (u i + r i • v i) - ρ (u i)) / r i) atTop (𝓝 (D ρ x w)) := by
  let y := fun i => u i + r i • v i
  have hy : Tendsto y atTop (𝓝 x) := by simpa [y] using hu.add (hr.smul hv)
  have hl := (h.hasStrictFDerivAt (x := x) (by simp)).isLittleO.comp_tendsto (hy.prodMk_nhds hu)
  have hb : (fun i => y i - u i) =O[atTop] r := by
    refine IsBigO.of_bound (‖w‖ + 1) ?_
    filter_upwards [hv.norm.eventually (gt_mem_nhds (lt_add_one ‖w‖))] with i hi
    simp only [y, add_sub_cancel_left, norm_smul]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hi.le (norm_nonneg _)
  have hlim := (hl.trans_isBigO hb).tendsto_div_nhds_zero.add
    ((D ρ x).continuous.continuousAt.tendsto.comp hv)
  rw [zero_add] at hlim
  refine hlim.congr' (Eventually.of_forall fun i => ?_)
  simp only [Function.comp_apply, y, add_sub_cancel_left, map_smul, smul_eq_mul]
  have hi := hp i
  field_simp
  ring

private lemma level_null {L : X →L[ℝ] ℝ} (h : L ≠ 0) (a : ℝ) :
    ∀ᵐ z, L z ≠ a := by
  have hn : LinearMap.ker L.toLinearMap ≠ ⊤ := by
    intro he
    exact h (ContinuousLinearMap.ext fun z => LinearMap.mem_ker.mp
      (show z ∈ LinearMap.ker L.toLinearMap by rw [he]; trivial))
  by_cases ha : ∃ y, L y = a
  · obtain ⟨y,rfl⟩ := ha
    have he := measure_preimage_add_right (volume : Measure X) (-y)
      (LinearMap.ker L.toLinearMap : Set X)
    rw [Measure.addHaar_submodule _ _ hn] at he
    rw [ae_iff]
    refine measure_mono_null ?_ he
    intro z hz
    exact LinearMap.mem_ker.mpr (show L (z + -y) = 0 by
      rw [map_add, map_neg, of_not_not hz, add_neg_cancel])
  · exact Eventually.of_forall fun z hz => ha ⟨z,hz⟩

namespace Collar

variable (c : Collar Ω ρ)

include c in
/-- A continuous function on the closure is a bounded measurable datum for some
nonnegative bound. -/
lemma data_of_continuous (hf : ContinuousOn f (closure Ω)) : ∃ M, Data Ω M f := by
  obtain ⟨M,hM⟩ := c.compact.exists_bound_of_continuousOn hf
  exact ⟨|M|, abs_nonneg _, (hf.mono subset_closure).aestronglyMeasurable c.isOpen.measurableSet,
    fun x hx => (hM x (subset_closure hx)).trans (le_abs_self _)⟩

private lemma shifted {u : ℕ → X} {r : ℕ → ℝ} {s : ℝ} (hx : x ∈ frontier Ω)
    (hu : Tendsto u atTop (𝓝 x)) (hr : Tendsto r atTop (𝓝 0))
    (hp : ∀ i, 0 < r i - ρ (u i))
    (hs : Tendsto (fun i => r i / (r i - ρ (u i))) atTop (𝓝 s)) (z : X) :
    Tendsto (fun i => ρ (u i + r i • z) / (r i - ρ (u i))) atTop (𝓝 (s - 1 + s * D ρ x z)) ∧
    Tendsto (fun i => ρ (c.R (u i) - r i • z) / (r i - ρ (u i))) atTop
      (𝓝 (-(s - 1 + s * D ρ x z))) := by
  let a := fun i => r i - ρ (u i)
  let b := fun i => r i / a i
  have hρ : Tendsto (fun i => ρ (u i)) atTop (𝓝 0) :=
    zero_frontier c.smooth c.domain x hx ▸ c.smooth.continuous.continuousAt.tendsto.comp hu
  have ha : Tendsto a atTop (𝓝 0) := by simpa only [sub_zero] using hr.sub hρ
  have hb : Tendsto (fun i => ρ (u i) / a i) atTop (𝓝 (s - 1)) := by
    refine (hs.sub_const 1).congr' (Eventually.of_forall fun i => ?_)
    have := hp i
    unfold a
    field_simp
    ring
  have hv : Tendsto (fun i => c.V (u i)) atTop (𝓝 (c.V x)) :=
    c.smoothV.continuous.continuousAt.tendsto.comp hu
  have hV : D ρ x (c.V x) = 2 := by
    obtain ⟨hn, he⟩ := c.formula x (subset_tsupport _ (show c.χ x ≠ 0 by
      rw [(c.near x hx).eq_of_nhds]; exact one_ne_zero))
    rw [he, map_smul, smul_eq_mul, ← inner_gradient_left, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))]
  have hrb : ∀ i, a i * b i = r i := fun i => mul_div_cancel₀ _ (hp i).ne'
  have h₁ := hb.add (quotient c.smooth hu ha hp (hs.smul_const z))
  have h₂ := hb.add (quotient c.smooth hu ha hp ((hb.smul hv).neg.sub (hs.smul_const z)))
  rw [map_smul, smul_eq_mul] at h₁
  rw [map_sub, map_neg, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hV,
    show s - 1 + (-((s - 1) * 2) - s * D ρ x z) = -(s - 1 + s * D ρ x z) by ring] at h₂
  constructor
  · refine h₁.congr' (Eventually.of_forall fun i => ?_)
    change ρ (u i) / a i + (ρ (u i + a i • b i • z) - ρ (u i)) / a i = _
    rw [smul_smul, hrb, ← add_div, add_sub_cancel]
  · refine h₂.congr' (Eventually.of_forall fun i => ?_)
    change ρ (u i) / a i + (ρ (u i + a i • (-((ρ (u i) / a i) • c.V (u i)) - b i • z)) -
      ρ (u i)) / a i = _
    rw [smul_sub, smul_neg, smul_smul, mul_div_cancel₀ _ (show a i ≠ 0 from (hp i).ne'),
      smul_smul, hrb, ← add_div, add_sub_cancel, ← add_sub_assoc, ← sub_eq_add_neg]
    rfl

private lemma samples {u : ℕ → X} {r : ℕ → ℝ} (hx : x ∈ closure Ω)
    (hu : Tendsto u atTop (𝓝 x)) (hΩ : ∀ i, u i ∈ closure Ω) (hr : Tendsto r atTop (𝓝 0))
    (hp : ∀ i, 0 < r i) (hf : ContinuousOn f (closure Ω)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ z, Tendsto (fun i =>
      Ω.indicator f (u (φ i) + r (φ i) • z) +
        c.χ (u (φ i)) * Ω.indicator f (c.R (u (φ i)) - r (φ i) • z)) atTop (𝓝 (f x)) := by
  have hcont : ∀ {a : ℕ → X}, Tendsto a atTop (𝓝 x) → (∀ᶠ i in atTop, a i ∈ Ω) →
      Tendsto (fun i => f (a i)) atTop (𝓝 (f x)) := fun ha ha' =>
    (hf x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ha,ha'.mono fun _ hi => subset_closure hi⟩)
  have hR : Tendsto (fun i => c.R (u i)) atTop (𝓝 (c.R x)) :=
    c.smoothR.continuous.continuousAt.tendsto.comp hu
  have plus : ∀ z : X, Tendsto (fun i => u i + r i • z) atTop (𝓝 x) :=
    fun z => by simpa using hu.add (hr.smul_const z)
  have minus : ∀ z : X, Tendsto (fun i => c.R (u i) - r i • z) atTop (𝓝 (c.R x)) :=
    fun z => by simpa using hR.sub (hr.smul_const z)
  by_cases hi : x ∈ Ω
  · refine ⟨id, strictMono_id, Eventually.of_forall fun z => ?_⟩
    have h₁ := (plus z).eventually (c.isOpen.mem_nhds hi)
    refine (hcont (plus z) h₁).congr' ?_
    by_cases hc : x ∈ tsupport c.χ
    · have hn : c.R x ∉ closure Ω := by
        intro hm
        have hsep := c.sep x hx hc _ hm
        have hneg : ρ x < 0 := by rwa [c.domain] at hi
        change |ρ x| ≤ c.L * ‖c.R x - c.R x‖ at hsep
        rw [sub_self, norm_zero, mul_zero, abs_of_neg hneg] at hsep
        linarith
      filter_upwards [h₁, (minus z).eventually (isClosed_closure.isOpen_compl.mem_nhds hn)]
        with i h₁' h₂'
      have h₂ : c.R (u i) - r i • z ∉ Ω := fun h => h₂' (subset_closure h)
      simp [indicator_of_mem h₁', indicator_of_notMem h₂]
    · filter_upwards [h₁, hu.eventually (notMem_tsupport_iff_eventuallyEq.mp hc)] with i h₁' hχ
      simp [indicator_of_mem h₁', hχ]
  have hfr : x ∈ frontier Ω := by rw [c.isOpen.frontier_eq]; exact ⟨hx,hi⟩
  have hpos : ∀ i, 0 < r i - ρ (u i) := fun i =>
    sub_pos.mpr (lt_of_le_of_lt (nonpos_closure c.smooth c.domain _ (hΩ i)) (hp i))
  have hratio : ∀ i, r i / (r i - ρ (u i)) ∈ Icc (0 : ℝ) 1 := by
    intro i
    exact ⟨(div_pos (hp i) (hpos i)).le, (div_le_one (hpos i)).mpr
      (by linarith [nonpos_closure c.smooth c.domain _ (hΩ i)])⟩
  obtain ⟨s, -, φ, hφ, hs⟩ := isCompact_Icc.tendsto_subseq hratio
  have hne : D ρ x ≠ 0 := by
    have h := (c.formula x (subset_tsupport _ (show c.χ x ≠ 0 by
      rw [(c.near x hfr).eq_of_nhds]; exact one_ne_zero))).1
    rw [← toDual_gradient]
    exact (map_ne_zero_iff _ (toDual ℝ X).injective).mpr h
  refine ⟨φ,hφ,?_⟩
  filter_upwards [level_null hne ((1 - s) / s)] with z hz
  have hsep : s - 1 + s * D ρ x z ≠ 0 := by
    by_cases h : s = 0
    · simp [h]
    · intro he
      exact hz ((eq_div_iff h).mpr (by linarith))
  have hφt := hφ.tendsto_atTop
  obtain ⟨hl,hr'⟩ := c.shifted hfr (hu.comp hφt) (hr.comp hφt) (fun i => hpos (φ i)) hs z
  have ha := (plus z).comp hφt
  have hb := (minus z).comp hφt
  rw [(c.boundary hfr).1] at hb
  have hχ := (hu.comp hφt).eventually (c.near x hfr)
  have neg : ∀ {v : ℕ → X} {a : ℝ}, a < 0 →
      Tendsto (fun i => ρ (v i) / (r (φ i) - ρ (u (φ i)))) atTop (𝓝 a) →
      ∀ᶠ i in atTop, v i ∈ Ω := by
    intro v a ha' hv
    filter_upwards [hv.eventually (gt_mem_nhds ha')] with i h
    rw [c.domain]
    change ρ (v i) < 0
    simpa only [zero_mul] using (div_lt_iff₀ (hpos (φ i))).mp h
  have pos : ∀ {v : ℕ → X} {a : ℝ}, 0 < a →
      Tendsto (fun i => ρ (v i) / (r (φ i) - ρ (u (φ i)))) atTop (𝓝 a) →
      ∀ᶠ i in atTop, v i ∉ Ω := by
    intro v a ha' hv
    filter_upwards [hv.eventually (lt_mem_nhds ha')] with i h
    rw [c.domain]
    exact not_lt.mpr ((div_pos_iff_of_pos_right (hpos _)).mp h).le
  rcases lt_or_gt_of_ne hsep with h | h
  · have h₁ := neg (v := fun i => u (φ i) + r (φ i) • z) h hl
    have h₂ := pos (v := fun i => c.R (u (φ i)) - r (φ i) • z) (neg_pos.mpr h) hr'
    refine (hcont ha h₁).congr' ?_
    filter_upwards [h₁,h₂] with i h₁' h₂'
    simp [indicator_of_mem h₁', indicator_of_notMem h₂']
  · have h₁ := pos (v := fun i => u (φ i) + r (φ i) • z) h hl
    have h₂ := neg (v := fun i => c.R (u (φ i)) - r (φ i) • z) (neg_lt_zero.mpr h) hr'
    refine (hcont hb h₂).congr' ?_
    filter_upwards [h₁,h₂,hχ] with i h₁' h₂' hχ'
    change c.χ (u (φ i)) = 1 at hχ'
    simp [indicator_of_notMem h₁', indicator_of_mem h₂', hχ']

include c in
private lemma scaled_integrable {h : ℝ} (hf : ContinuousOn f (closure Ω)) (x : X) :
    Integrable (fun z => Ω.indicator f (x - h • z) * heatKernel X 1 z) ∧
    Integrable (fun z => Ω.indicator f (x + h • z) * heatKernel X 1 z) := by
  classical
  obtain ⟨M,hM⟩ := c.data_of_continuous hf
  have hm : Measurable (Ω.indicator f) := by
    change Measurable (Ω.piecewise f (fun _ => (0 : ℝ)))
    exact (hf.mono subset_closure).measurable_piecewise continuousOn_const c.isOpen.measurableSet
  have hi : ∀ g : X → X, Continuous g → Integrable (fun z => Ω.indicator f (g z) *
      heatKernel X 1 z) := by
    intro g hg
    refine ((integrable_heatKernel zero_lt_one).const_mul M).mono'
      ((hm.comp hg.measurable).aestronglyMeasurable.mul
        (integrable_heatKernel zero_lt_one).aestronglyMeasurable) ?_
    refine Eventually.of_forall fun z => ?_
    rw [norm_mul, Real.norm_of_nonneg (heatKernel_pos zero_lt_one z).le]
    apply mul_le_mul_of_nonneg_right _ (heatKernel_pos zero_lt_one z).le
    by_cases hz : g z ∈ Ω
    · rw [indicator_of_mem hz]; exact hM.bound _ hz
    · rw [indicator_of_notMem hz, norm_zero]; exact hM.nonneg
  exact ⟨hi _ (by fun_prop), hi _ (by fun_prop)⟩

private lemma scaled_split (hd : 0 < d) (ht : 0 < t) (hf : ContinuousOn f (closure Ω)) (x : X) :
    act Ω (c.kernel d) f t x = ∫ z, (Ω.indicator f (x + √(d * t) • z) +
      c.χ x * Ω.indicator f (c.R x - √(d * t) • z)) * heatKernel X 1 z := by
  obtain ⟨M,hM⟩ := c.data_of_continuous hf
  have hh := mul_pos hd ht
  rw [c.act_split hd hM ht, c.act_direct, convolution_scale hh, convolution_scale hh]
  have he : (∫ z, Ω.indicator f (x - √(d * t) • z) * heatKernel X 1 z) =
      ∫ z, Ω.indicator f (x + √(d * t) • z) * heatKernel X 1 z := by
    rw [← integral_neg_eq_self (fun z => Ω.indicator f (x - √(d * t) • z) * heatKernel X 1 z)]
    simp only [smul_neg, sub_neg_eq_add, heatKernel, norm_neg]
  rw [he, ← integral_const_mul,
    ← integral_add (c.scaled_integrable hf x).2 ((c.scaled_integrable hf (c.R x)).1.const_mul _)]
  simp only [add_mul, mul_assoc]

/-- For continuous data on the closed domain and positive diffusivity, the sum kernel
recovers the initial datum jointly as time decreases to zero and the evaluation point
converges in the closed domain, including on the boundary. -/
theorem initial {u : ℕ → X} {τ : ℕ → ℝ} (hd : 0 < d) (hx : x ∈ closure Ω)
    (hu : Tendsto u atTop (𝓝 x)) (hΩ : ∀ i, u i ∈ closure Ω) (ht : Tendsto τ atTop (𝓝 0))
    (hp : ∀ i, 0 < τ i) (hf : ContinuousOn f (closure Ω)) :
    Tendsto (fun i => act Ω (c.kernel d) f (τ i) (u i)) atTop (𝓝 (f x)) := by
  obtain ⟨M, hM⟩ := c.data_of_continuous hf
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  let r := fun i => √(d * τ (ns i))
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := d) |>.mul (ht.comp hns)).sqrt
  obtain ⟨φ, hφ, hlim⟩ := c.samples hx (hu.comp hns) (fun i => hΩ _) hr
    (fun i => Real.sqrt_pos.mpr (mul_pos hd (hp _))) hf
  refine ⟨φ, ?_⟩
  simp only [fun i => c.scaled_split hd (hp i) hf]
  have he : (∫ z : X, f x * heatKernel X 1 z) = f x := by
    rw [integral_const_mul, integral_heatKernel zero_lt_one, mul_one]
  conv_rhs => rw [← he]
  refine tendsto_integral_of_dominated_convergence (fun z => 2 * M * heatKernel X 1 z) ?_
    ((integrable_heatKernel zero_lt_one).const_mul _) ?_ ?_
  · intro i
    have h₁ := (c.scaled_integrable (h := r (φ i)) hf (u (ns (φ i)))).2
    have h₂ := (c.scaled_integrable (h := r (φ i)) hf (c.R (u (ns (φ i))))).1
    simp only [add_mul, mul_assoc]
    exact (h₁.add (h₂.const_mul _)).aestronglyMeasurable
  · intro i
    have hb : ∀ y, ‖Ω.indicator f y‖ ≤ M := by
      intro y
      by_cases hy : y ∈ Ω
      · rw [indicator_of_mem hy]; exact hM.bound y hy
      · rw [indicator_of_notMem hy, norm_zero]; exact hM.nonneg
    refine Eventually.of_forall fun z => ?_
    rw [norm_mul, Real.norm_of_nonneg (heatKernel_pos zero_lt_one z).le]
    apply mul_le_mul_of_nonneg_right _ (heatKernel_pos zero_lt_one z).le
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Real.norm_of_nonneg (c.rangeχ _).1, two_mul]
    exact add_le_add (hb _) ((mul_le_of_le_one_left (norm_nonneg _) (c.rangeχ _).2).trans (hb _))
  · filter_upwards [hlim] with z hz using hz.mul_const _

section MeasurableTrace

include c

/-- By `IntegrableOn.of_bound`, bounded a.e. strongly measurable data on a domain
with a reflection collar are integrable there. -/
lemma data_integrable (hf : Data Ω M f) : IntegrableOn f Ω :=
  IntegrableOn.of_bound (lt_top_iff_ne_top.mpr c.finite) hf.meas M
    ((ae_restrict_mem c.isOpen.measurableSet).mono fun _ h => hf.bound _ h)

private lemma action_integrable {K : ℝ → X → X → ℝ} (hk : Regular K) (ht : 0 < t)
    (hf : Data Ω M f) : IntegrableOn (act Ω K f t) Ω := by
  have hh : Continuous (act Ω K f t) := continuous_iff_continuousAt.mpr fun x =>
    (c.act_space hk hf ht x).continuousAt
  exact hh.continuousOn.integrableOn_of_subset_isCompact c.compact c.isOpen.measurableSet
    subset_closure c.finite

private lemma direct_L1 (hd : 0 < d) (ht : 0 < t) (hf : Data Ω M f) :
    (∫ x in Ω, ‖act Ω (direct d) f t x‖) ≤ ∫ x in Ω, ‖f x‖ := by
  let μ := (volume : Measure X).restrict Ω
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr c.finite
  let G := heatKernel X (d * t)
  have hh := mul_pos hd ht
  have hg : ContDiff ℝ ∞ G := contDiff_const.mul ((contDiff_norm_sq ℝ).neg.div_const _).exp
  have hk : Regular (direct (n := n) d) := fun _ h => smooth_direct hd h
  let F := fun x y => ‖f y‖ * G (x - y)
  have hi : Integrable (Function.uncurry F) (μ.prod μ) := by
    have hj : Integrable f μ := c.data_integrable hf
    have hc : Continuous (fun p : X × X => G (p.1 - p.2)) :=
      hg.continuous.comp (continuous_fst.sub continuous_snd)
    refine (hj.norm.comp_snd μ).mul_bdd hc.aestronglyMeasurable
      (c := (4 * π * (d * t)) ^ (-(Module.finrank ℝ X : ℝ) / 2)) ?_
    refine Eventually.of_forall fun p => ?_
    rw [Real.norm_of_nonneg (heatKernel_pos hh _).le]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  calc
    _ ≤ ∫ x, ∫ y, F x y ∂μ ∂μ := by
      refine integral_mono (c.action_integrable hk ht hf).norm hi.integral_prod_left fun x => ?_
      have hj := c.integrable hk hf ht x
      have hnorm : (fun y => ‖f y • direct d t x y‖) = F x := by
        funext y
        rw [norm_smul, direct, Real.norm_of_nonneg (heatKernel_pos hh _).le]
      rw [← hnorm]
      exact norm_integral_le_integral_norm _
    _ = ∫ y, ∫ x, F x y ∂μ ∂μ := integral_integral_swap hi
    _ ≤ _ := by
      refine integral_mono hi.integral_prod_right (c.data_integrable hf).norm fun y => ?_
      unfold F
      rw [integral_const_mul]
      apply mul_le_of_le_one_right (norm_nonneg _)
      refine (setIntegral_le_integral ((integrable_heatKernel hh).comp_sub_right y)
        (Eventually.of_forall fun _ => (heatKernel_pos hh _).le)).trans ?_
      rw [integral_sub_right_eq_self (heatKernel X (d * t)) y, integral_heatKernel hh]

private lemma image_L1 (hd : 0 < d) (hf : Data Ω M f) :
    Tendsto (fun t => ∫ x in Ω, ‖act Ω (c.mirror d) f t x‖) (𝓝[>] 0) (𝓝 0) := by
  have hm : Regular (c.mirror d) := fun _ h _ _ => c.smooth_mirror hd (Or.inl h)
  have he : (∫ _ in Ω, (0 : ℝ)) = 0 := integral_zero _ _
  conv_rhs => rw [← he]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_
    (integrableOn_const c.finite) ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht using
      (c.action_integrable hm ht hf).norm.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    have hh := mul_pos hd ht
    refine Eventually.of_forall fun x => ?_
    rw [norm_norm]
    have hi := (integrable_heatKernel hh).comp_sub_left (c.R x)
    refine (c.act_le hf hi.integrableOn ?_).trans (mul_le_of_le_one_right hf.nonneg ?_)
    · intro y _
      have hp := heatKernel_pos hh (c.R x - y)
      simp only [mirror, ite_eq_left ht, reflected, norm_mul, Real.norm_of_nonneg hp.le,
        Real.norm_of_nonneg (c.rangeχ x).1]
      exact mul_le_of_le_one_left hp.le (c.rangeχ x).2
    · refine (setIntegral_le_integral hi (Eventually.of_forall fun _ =>
        (heatKernel_pos hh _).le)).trans ?_
      rw [integral_sub_left_eq_self (heatKernel X (d * t)) volume _, integral_heatKernel hh]
  · filter_upwards [ae_restrict_mem c.isOpen.measurableSet] with x hx
    have hc : ContinuousOn (fun p : ℝ × X => c.mirror d p.1 x p.2) (Icc 0 1 ×ˢ closure Ω) := by
      intro p hp
      have hs := c.smooth_mirror (t := p.1) hd (Or.inr ⟨hx,hp.2⟩)
      unfold SmoothAt at hs
      have hh := hs.comp (f := fun q : ℝ × X => (q.1,x,q.2)) p (by fun_prop)
      exact hh.continuousAt.continuousWithinAt
    obtain ⟨L,hL⟩ := (isCompact_Icc.prod c.compact).exists_bound_of_continuousOn hc
    suffices h : Tendsto (fun t => act Ω (c.mirror d) f t x) (𝓝[>] 0) (𝓝 0) by
      simpa only [norm_zero] using h.norm
    conv_rhs => rw [← he]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M * L) ?_ ?_
      (integrableOn_const c.finite) ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht using
        (c.integrable hm hf ht x).aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
      filter_upwards [ae_restrict_mem c.isOpen.measurableSet] with y hy
      rw [norm_smul]
      exact mul_le_mul (hf.bound _ hy) (hL (t,y) ⟨Ioc_subset_Icc_self ht, subset_closure hy⟩)
        (norm_nonneg _) hf.nonneg
    · filter_upwards [ae_restrict_mem c.isOpen.measurableSet] with y hy
      have hs := c.smooth_mirror (t := 0) hd (Or.inr ⟨hx,subset_closure hy⟩)
      unfold SmoothAt at hs
      have hh : ContinuousAt (fun t => c.mirror d t x y) 0 :=
        (hs.comp (f := fun t => (t,x,y)) 0 (by fun_prop)).continuousAt
      simpa [mirror] using (hh.continuousWithinAt (s := Ioi 0)).tendsto.const_smul (f y)

private lemma continuous_L1 (hd : 0 < d) (hf : ContinuousOn f (closure Ω)) :
    Tendsto (fun t => ∫ x in Ω, ‖act Ω (c.kernel d) f t x - f x‖) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨B,hB⟩ := c.data_of_continuous hf
  have hk : Regular (c.kernel d) := fun _ h => c.smooth_kernel hd h
  have he : (∫ _ in Ω, (0 : ℝ)) = 0 := integral_zero _ _
  conv_rhs => rw [← he]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * B + B) ?_ ?_
    (integrableOn_const c.finite) ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht using
      ((c.action_integrable hk ht hB).sub (c.data_integrable hB)).norm.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [ae_restrict_mem c.isOpen.measurableSet] with x hx
    rw [norm_norm]
    exact (norm_sub_le _ _).trans (add_le_add (c.act_kernel_le hd hB ht x) (hB.bound _ hx))
  · filter_upwards [ae_restrict_mem c.isOpen.measurableSet] with x hx
    refine tendsto_iff_seq_tendsto.mpr fun τ hτ => ?_
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hτ.eventually self_mem_nhdsWithin)
    rw [← tendsto_add_atTop_iff_nat N]
    have h := c.initial hd (subset_closure hx) tendsto_const_nhds (fun _ => subset_closure hx)
      ((tendsto_nhdsWithin_iff.mp hτ).1.comp (tendsto_add_atTop_nat N))
      (fun i => hN _ (Nat.le_add_left N i)) hf
    simpa only [Function.comp_apply, sub_self, norm_zero] using (h.sub_const (f x)).norm

/-- For positive diffusivity, the action of the sum kernel on any bounded measurable
datum converges to that datum in `L¹(Ω)` as time tends to zero from above. -/
theorem initial_L1 (hd : 0 < d) (hf : Data Ω M f) :
    Tendsto (fun t => ∫ x in Ω, |act Ω (c.kernel d) f t x - f x|) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun t =>
    lt_of_lt_of_le ha (integral_nonneg fun _ => abs_nonneg _), fun ε hε => ?_⟩
  have hε' : 0 < ε / 5 := by positivity
  obtain ⟨g,hg,hgi⟩ := (c.data_integrable hf).exists_boundedContinuous_integral_sub_le hε'
  obtain ⟨N,hN⟩ := c.data_of_continuous g.continuous.continuousOn
  have hfg : Data Ω (M + N) (f - ⇑g) := ⟨add_nonneg hf.nonneg hN.nonneg, hf.meas.sub hN.meas,
    fun y hy => (norm_sub_le _ _).trans (add_le_add (hf.bound _ hy) (hN.bound _ hy))⟩
  have hk : Regular (c.kernel d) := fun _ h => c.smooth_kernel hd h
  have hm : Regular (c.mirror d) := fun _ h _ _ => c.smooth_mirror hd (Or.inl h)
  have hr : Regular (direct (n := n) d) := fun _ h => smooth_direct hd h
  filter_upwards [(c.continuous_L1 hd g.continuous.continuousOn).eventually (gt_mem_nhds hε'),
    (c.image_L1 hd hfg).eventually (gt_mem_nhds hε'), self_mem_nhdsWithin] with t ht₁ ht₂ ht
  change 0 < t at ht
  have h₁ := (c.action_integrable hr ht hfg).norm
  have h₂ := (c.action_integrable hm ht hfg).norm
  have h₃ := ((c.action_integrable hk ht hN).sub hgi).norm
  have h₄ := (c.data_integrable hfg).norm
  have hi := ((c.action_integrable hk ht hf).sub (c.data_integrable hf)).abs
  refine lt_of_le_of_lt (integral_mono hi (((h₁.add h₂).add h₃).add h₄) ?_) ?_
  · intro x
    have he : act Ω (c.kernel d) f t x - act Ω (c.kernel d) g t x =
        act Ω (direct d) (f - ⇑g) t x + act Ω (c.mirror d) (f - ⇑g) t x := by
      rw [c.act_sub hk hf hN ht]
      unfold act
      simp only [kernel, smul_add]
      exact integral_add (c.integrable hr hfg ht x) (c.integrable hm hfg ht x)
    simp only [Pi.add_apply, Pi.sub_apply, Real.norm_eq_abs]
    grind [abs_le]
  · rw [integral_add' (h₁.add h₂ |>.add h₃) h₄, integral_add' (h₁.add h₂) h₃,
      integral_add' h₁ h₂]
    have hh := c.direct_L1 hd ht hfg
    simp only [Pi.sub_apply] at hh ⊢
    linarith

end MeasurableTrace

end Collar

end Domains.Biology.Dynamics.DiffusiveFear
