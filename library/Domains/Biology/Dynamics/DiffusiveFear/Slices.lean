/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.DiffusiveFear.Comparison
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Baire.Lemmas

/-!
# Positive-time slices and restarting the solution

The flow from a continuous initial slice is continuous down to its starting time.
Approximation in integral norm and stability at positive times therefore give the
same invariant box for merely measurable input. We use this flow also to compare
solutions across intervals of joint continuity.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Dynamics.DiffusiveFear

open Set Filter Topology Metric Real MeasureTheory InnerProductSpace Laplacian
open scoped NNReal ContDiff

variable {n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Y" => Fin 2 → ℝ
local notation "D" => fderiv ℝ
variable {Ω : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
  {p : Model} {a b t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
  {f : EuclideanSpace ℝ (Fin n) → Fin 2 → ℝ}
  {u v : ℝ → EuclideanSpace ℝ (Fin n) → Fin 2 → ℝ}

/-- A solution slice is continuous on the closed domain. -/
lemma SolvesAt.cont (h : SolvesAt Ω ρ p u t) : ContinuousOn (u t) (closure Ω) :=
  continuousOn_pi.mpr fun i => (h.component i).closed.continuousOn

/-- A time translation carries a solution slice to a solution slice at the translated time. -/
lemma SolvesAt.translate (a : ℝ) (h : SolvesAt Ω ρ p u (a + t)) :
    SolvesAt Ω ρ p (fun r => u (a + r)) t := by
  constructor
  · intro i x hx
    exact (h.joint i x hx).comp (f := fun z : ℝ × X => (a + z.1,z.2)) (t,x) (by fun_prop)
  · intro i
    have he := h.component i
    refine ⟨he.space,he.closed,fun x hx => ?_,he.normal⟩
    exact ((he.time x hx).comp t ((hasDerivAt_id' t).const_add a)).congr_deriv (mul_one _)

/-- Admissible data that are continuous on the closure have both values in the box
throughout the closure, not just on the open domain. -/
lemma Model.Box.closed (hf : p.Box Ω f) (hc : ContinuousOn f (closure Ω)) (hx : x ∈ closure Ω)
    (i : Fin 2) : f x i ∈ Icc 0 p.L := by
  have hb : MapsTo (fun y => f y i) Ω (Icc 0 p.L) := by
    intro y hy
    exact ⟨(hf i).2 y hy,(le_abs_self _).trans ((hf i).1.bound _ hy)⟩
  exact isClosed_Icc.closure_subset
    (hb.closure_of_continuousOn (continuousOn_pi.mp hc i) hx)

/-- A sequence converging in integral norm to an integrable function has a subsequence
converging almost everywhere on the domain, provided the terms are integrable there.
Apply `TendstoInMeasure.exists_seq_tendsto_ae` to the restricted volume. -/
lemma subsequence_L1 {V : Type*} [NormedAddCommGroup V] {F : ℕ → X → V} {g : X → V}
    (hF : ∀ j, IntegrableOn (F j) Ω) (hg : IntegrableOn g Ω)
    (h : Tendsto (fun j => ∫ y in Ω, ‖F j y - g y‖) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ y ∂volume.restrict Ω,
      Tendsto (fun j => F (φ j) y) atTop (𝓝 (g y)) := by
  apply TendstoInMeasure.exists_seq_tendsto_ae
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
  have he := ENNReal.tendsto_ofReal h
  rw [ENNReal.ofReal_zero] at he
  exact he.congr' (Eventually.of_forall fun j => by
    dsimp only
    rw [eLpNorm_one_eq_lintegral_eNorm, ← ofReal_integral_norm_eq_lintegral_eNorm
      ((hF j).sub hg)]
    · rfl
    · exact ((hF j).sub hg).aestronglyMeasurable)

namespace Collar

variable (c : Collar Ω ρ)

include c in
/-- A continuous slice with values in the box on the domain is admissible. -/
lemma box_of_cont (hc : ContinuousOn f (closure Ω))
    (hf : ∀ x ∈ Ω, ∀ i, f x i ∈ Icc 0 p.L) : p.Box Ω f := by
  intro i
  refine ⟨⟨zero_le_one.trans p.one, ((continuousOn_pi.mp hc i).mono
    subset_closure).aestronglyMeasurable c.isOpen.measurableSet,fun y hy => ?_⟩,
      fun y hy => (hf _ hy i).1⟩
  rw [Real.norm_of_nonneg (hf y hy i).1]
  exact (hf y hy i).2

include c in
/-- Solution at a given time depends only on the values on the closed domain for
times in a neighborhood of that time. -/
lemma solves_congr (hu : SolvesAt Ω ρ p u t) (he : ∀ᶠ s in 𝓝 t, EqOn (v s) (u s) (closure Ω)) :
    SolvesAt Ω ρ p v t := by
  have h := he.self_of_nhds
  have he' : ∀ i : Fin 2, EqOn (fun y => v t y i) (fun y => u t y i) (closure Ω) :=
    fun i _ hy => congrFun (h hy) i
  constructor
  · intro i x hx
    refine (hu.joint i x hx).congr_of_eventuallyEq ?_
    have h₁ : ∀ᶠ z : ℝ × X in 𝓝 (t,x), EqOn (v z.1) (u z.1) (closure Ω) :=
      (continuous_fst.tendsto (t,x)).eventually he
    have h₂ : ∀ᶠ z : ℝ × X in 𝓝 (t,x), z.2 ∈ Ω :=
      continuous_snd.continuousAt.tendsto (c.isOpen.mem_nhds hx)
    filter_upwards [h₁,h₂] with z hz hz' using congrFun (hz (subset_closure hz')) i
  · intro i
    have hf := hu.component i
    refine ⟨hf.space.congr (fun _ hx => he' i (subset_closure hx)),
      hf.closed.congr (fun _ hx => he' i hx),fun x hx => ?_,fun x hx => ?_⟩
    · have hs : (fun y => v t y i) =ᶠ[𝓝 x] (fun y => u t y i) := by
        filter_upwards [c.isOpen.mem_nhds hx] with y hy using he' i (subset_closure hy)
      rw [(laplacian_congr_nhds hs).eq_of_nhds, h (subset_closure hx)]
      exact (hf.time x hx).congr_of_eventuallyEq (he.mono fun _ hs =>
        congrFun (hs (subset_closure hx)) i)
    · rw [fderivWithin_congr (he' i) (he' i (frontier_subset_closure hx))]
      exact hf.normal x hx

include c in
private lemma continuous_approx (hf : p.Box Ω f) :
    ∃ F : ℕ → X → Fin 2 → ℝ, (∀ j, p.Box Ω (F j)) ∧ (∀ j, Continuous (F j)) ∧
      ∀ᵐ y ∂volume.restrict Ω, Tendsto (fun j => F j y) atTop (𝓝 (f y)) := by
  have hm : AEMeasurable f (volume.restrict Ω) :=
    AEMeasurable.of_eval fun i => (hf i).1.meas.aemeasurable
  have hi : IntegrableOn f Ω := by
    refine (integrableOn_const (C := p.L) c.finite).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem c.isOpen.measurableSet] with y hy
    exact (pi_norm_le_iff_of_nonneg (zero_le_one.trans p.one)).mpr fun i => (hf i).1.bound _ hy
  choose F hF hI using fun j : ℕ => hi.exists_boundedContinuous_integral_sub_le
    (show (0 : ℝ) < 1 / (j + 1 : ℝ) by positivity)
  have he : Tendsto (fun j => ∫ y in Ω, ‖F j y - f y‖) atTop (𝓝 0) := by
    refine tendsto_const_nhds.squeeze tendsto_one_div_add_atTop_nhds_zero_nat
      (fun j => integral_nonneg fun y => norm_nonneg _) ?_
    intro j
    simpa only [norm_sub_rev (f _)] using hF j
  obtain ⟨φ,_,ha⟩ := subsequence_L1 (F := fun j => ⇑(F j)) hI hi he
  have hc := fun j => p.clip_lip.continuous.comp (F (φ j)).continuous
  refine ⟨fun j y => p.clip (F (φ j) y), fun j => c.box_of_cont (hc j).continuousOn
    (fun x _ i => p.clip_mem _ _),hc,?_⟩
  filter_upwards [ae_restrict_mem c.isOpen.measurableSet,ha] with y hy h
  have hz : ∀ i, f y i ∈ Icc 0 p.L := fun i =>
    ⟨(hf i).2 _ hy,(le_abs_self _).trans ((hf i).1.bound _ hy)⟩
  have hh := (p.clip_lip.continuous.tendsto _).comp h
  rw [p.clip_eq hz] at hh
  exact hh

namespace Solver

variable {c : Collar Ω ρ} (w : c.Solver p)

/-- The solver's corrected state off time zero, with value `f` at time zero. -/
def flow (f : X → Fin 2 → ℝ) (t : ℝ) : X → Fin 2 → ℝ :=
  if t = 0 then f else c.state p f (w.G f) t

/-- The flow at time zero equals its initial datum. -/
lemma start (f : X → Fin 2 → ℝ) : w.flow f 0 = f := by simp [flow]

/-- Throughout the open time window the flow of any admissible datum solves the
clipped model. -/
lemma flow_solves (hf : p.Box Ω f) (ht : t ∈ Ioo 0 w.length) : SolvesAt Ω ρ p (w.flow f) t := by
  refine c.solves_congr ((w.solves f hf).solves hf w.small.2 ht) ?_
  filter_upwards [lt_mem_nhds ht.1] with r hr
  rw [flow,ite_eq_right hr.ne']
  exact fun _ _ => rfl

/-- For admissible initial data the flow is jointly continuous on the positive-time
window times the closed domain. -/
lemma cont (hf : p.Box Ω f) :
    ContinuousOn (Function.uncurry (w.flow f)) (Ioc 0 w.length ×ˢ closure Ω) := by
  exact ((w.solves f hf).cont hf w.small.2).congr fun z hz => by
    simp [Function.uncurry, flow,hz.1.1.ne']

/-- Stability of the flow at positive times under almost everywhere convergence of
admissible data and convergence of time and position within the positive-time cylinder. -/
lemma stable_flow {F : ℕ → X → Fin 2 → ℝ} (hf : p.Box Ω f) (hF : ∀ j, p.Box Ω (F j))
    (ha : ∀ᵐ y ∂volume.restrict Ω, Tendsto (fun j => F j y) atTop (𝓝 (f y)))
    {r : ℕ → ℝ} {z : ℕ → X} (ht : t ∈ Ioc 0 w.length) (hx : x ∈ closure Ω)
    (he : ∀ j, r j ∈ Ioc 0 w.length ∧ z j ∈ closure Ω) (hr : Tendsto r atTop (𝓝 t))
    (hz : Tendsto z atTop (𝓝 x)) :
    Tendsto (fun j => w.flow (F j) (r j) (z j)) atTop (𝓝 (w.flow f t x)) := by
  rw [flow,ite_eq_right ht.1.ne']
  refine (w.stable hf hF ha ht hx he hr hz).congr' (Eventually.of_forall fun j => ?_)
  simp [flow,(he j).1.1.ne']

/-- Stability as positive times tend to zero for admissible data tending uniformly
on the domain to a function continuous on the closure and converging closed-domain
observation points. -/
private lemma stable_zero {F : ℕ → X → Fin 2 → ℝ} (hF : ∀ j, p.Box Ω (F j))
    (hf : ContinuousOn f (closure Ω)) (ha : TendstoUniformlyOn F f atTop Ω)
    {r : ℕ → ℝ} {z : ℕ → X} (hx : x ∈ closure Ω)
    (he : ∀ j, r j ∈ Ioc 0 w.length ∧ z j ∈ closure Ω) (hr : Tendsto r atTop (𝓝 0))
    (hz : Tendsto z atTop (𝓝 x)) :
    Tendsto (fun j => w.flow (F j) (r j) (z j)) atTop (𝓝 (f x)) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  have hv : TendstoUniformlyOn (fun j y => F j y i) (fun y => f y i) atTop Ω := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp ha ε hε] with j hj y hy using
      (dist_le_pi_dist _ _ i).trans_lt (hj y hy)
  have h₁ := c.initial_vary (p.hd i) hx hz (fun j => (he j).2) hr (fun j => (he j).1.1)
    (continuousOn_pi.mp hf i) (fun j => ⟨_,(hF j i).1⟩) hv
  have h₂ : Tendsto (fun j => past Ω (c.kernel (p.d i))
      (fun s y => w.G (F j) s y i) (r j) (z j)) atTop (𝓝 0) := by
    have hl : Tendsto (fun j => 4 * √(r j) * w.size) atTop (𝓝 0) := by
      simpa using (hr.sqrt.const_mul 4).mul_const w.size
    exact squeeze_zero_norm (fun j => c.past_kernel_le (p.hd i)
      ((w.solves _ (hF j)).source i) (he j).1 (z j)) hl
  rw [← add_zero (f x i)]
  refine (h₁.add h₂).congr' (Eventually.of_forall fun j => ?_)
  simp only [flow,ite_eq_right (he j).1.1.ne',state]

/-- For an admissible datum continuous on the closure the flow is jointly continuous
down to time zero on the full closed cylinder. -/
private lemma cont_start (hf : p.Box Ω f) (hc : ContinuousOn f (closure Ω)) :
    ContinuousOn (Function.uncurry (w.flow f)) (Icc 0 w.length ×ˢ closure Ω) := by
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  rcases ht.1.eq_or_lt with he | hpos
  · change 0 = t at he
    subst t
    rw [← Ioc_union_left w.small.1.le,union_prod]
    apply ContinuousWithinAt.union
    · change Tendsto _ _ _
      refine tendsto_iff_seq_tendsto.mpr fun q hq => ?_
      obtain ⟨hlim,hm⟩ := tendsto_nhdsWithin_iff.mp hq
      obtain ⟨N,hN⟩ := eventually_atTop.mp hm
      rw [← tendsto_add_atTop_iff_nat N]
      have hq' := hlim.comp (tendsto_add_atTop_nat N)
      have hu : TendstoUniformlyOn (fun _ : ℕ => f) f atTop Ω :=
        Metric.tendstoUniformlyOn_iff.mpr fun ε hε => Eventually.of_forall fun _ _ _ => by simp [hε]
      simp only [Function.uncurry,Function.comp_apply,w.start]
      exact w.stable_zero (fun _ => hf) hc hu hx (fun i => hN _ (Nat.le_add_left N i))
        ((continuous_fst.tendsto _).comp hq') ((continuous_snd.tendsto _).comp hq')
    · have h : ContinuousOn (fun q : ℝ × X => f q.2) ({0} ×ˢ closure Ω) :=
        hc.comp continuous_snd.continuousOn (fun _ h => h.2)
      refine (h.congr (g := Function.uncurry (w.flow f)) ?_) _ ⟨rfl,hx⟩
      rintro ⟨s,y⟩ ⟨hs,_⟩
      change s = 0 at hs
      simp [Function.uncurry,hs,w.start]
  · refine (w.cont hf (t,x) ⟨⟨hpos,ht.2⟩,hx⟩).mono_of_mem_nhdsWithin ?_
    have hh : ∀ᶠ q : ℝ × X in 𝓝 (t,x), 0 < q.1 :=
      continuous_fst.continuousAt.tendsto.eventually (lt_mem_nhds hpos)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hh] with q hq h' using
      ⟨⟨h',hq.1.2⟩,hq.2⟩

/-- The short-time flow of an admissible datum stays in the box at every time
strictly between zero and the end of the time window, on the entire closed domain. -/
lemma bounds (hf : p.Box Ω f) (ht : t ∈ Ioo 0 w.length) (hx : x ∈ closure Ω) (i : Fin 2) :
    w.flow f t x i ∈ Icc 0 p.L := by
  obtain ⟨F,hF,hcont,ha⟩ := c.continuous_approx hf
  have hlim := w.stable_flow hf hF ha (Ioo_subset_Ioc_self ht) hx
    (fun _ => ⟨Ioo_subset_Ioc_self ht,hx⟩) tendsto_const_nhds tendsto_const_nhds
  refine isClosed_Icc.mem_of_tendsto (tendsto_pi_nhds.mp hlim i) (Eventually.of_forall fun j => ?_)
  have hj := (hcont j).continuousOn (s := closure Ω)
  refine c.invariant ((w.cont_start (hF j) hj).mono (prod_mono_left
    (Icc_subset_Icc_right ht.2.le))) ?_ ?_ t ⟨ht.1.le,le_rfl⟩ x hx i
  · intro y hy k
    rw [w.start]
    exact (hF j).closed hj hy k
  · exact fun s hs => w.flow_solves (hF j) ⟨hs.1,hs.2.trans_lt ht.2⟩

/-- Each component of the short-time flow from admissible data converges in integral
norm on the open domain to the prescribed initial component. -/
lemma trace (hf : p.Box Ω f) (i : Fin 2) :
    Tendsto (fun t => ∫ x in Ω, |w.flow f t x i - f x i|) (𝓝[>] 0) (𝓝 0) := by
  let u := fun t x => act Ω (c.kernel (p.d i)) (fun y => f y i) t x
  have h₁ := c.initial_L1 (p.hd i) (hf i).1
  have h₂ : Tendsto (fun t => volume.real Ω * (4 * √t * w.size)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (((h.sqrt.const_mul 4).mul_const w.size).const_mul (volume.real Ω))
  have hsum := h₁.add h₂
  rw [add_zero] at hsum
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun _ => ha.trans_le
    (integral_nonneg fun _ => abs_nonneg _), fun a ha => ?_⟩
  filter_upwards [hsum.eventually (gt_mem_nhds ha),Ioc_mem_nhdsGT w.small.1] with t ht ht'
  have hF := continuousOn_pi.mp ((w.cont hf).uncurry_left t ht') i
  have hI := hF.integrableOn_of_subset_isCompact c.compact c.isOpen.measurableSet
    subset_closure c.finite
  have hJ := c.data_integrable (hf i).1
  have hU : Continuous (u t) := continuous_iff_continuousAt.mpr fun y =>
    (c.act_space (c.estimate_kernel (p.hd i) Ω).reg (hf i).1 ht'.1 y).continuousAt
  have hi := hU.continuousOn.integrableOn_of_subset_isCompact c.compact c.isOpen.measurableSet
    subset_closure c.finite
  have hk := integrableOn_const (C := 4 * √t * w.size) c.finite
  refine lt_of_le_of_lt ?_ ht
  change _ ≤ (∫ x in Ω, |u t x - f x i|) + volume.real Ω * (4 * √t * w.size)
  have hj : IntegrableOn (fun x => |u t x - f x i|) Ω := (hi.sub hJ).abs
  rw [← smul_eq_mul, ← setIntegral_const, ← integral_add hj hk]
  refine integral_mono ((hI.sub hJ).abs) (hj.add hk) fun x => ?_
  have hb := c.past_kernel_le (p.hd i) ((w.solves _ hf).source i) ht' x
  simp only [flow,ite_eq_right ht'.1.ne',state]
  rw [add_sub_right_comm]
  exact (abs_add_le _ _).trans (add_le_add le_rfl hb)

end Solver
end Collar

/-! ## Joint continuity of competing solutions -/

/-- Solution slices on an open set of times, with a common box. Joint continuity
on the lateral boundary is not part of this condition. -/
structure Slab (Ω : Set X) (ρ : X → ℝ) (p : Model) (I : Set ℝ)
    (u : ℝ → X → Fin 2 → ℝ) : Prop where
  /-- Time set on which each component is classical in the interior. -/
  openTime : IsOpen I
  /-- Both equations hold on each slice. -/
  solves : ∀ t ∈ I, SolvesAt Ω ρ p u t
  /-- A common admissible box. -/
  box : ∀ t ∈ I, p.Box Ω (u t)

variable {I S : Set ℝ} {C : ℝ}

private def goodTimes (Ω : Set X) (u : ℝ → X → Fin 2 → ℝ) : Set ℝ :=
  {t | ∀ x ∈ closure Ω, ContinuousWithinAt (Function.uncurry u) (univ ×ˢ closure Ω) (t,x)}

private def GradBound (Ω : Set X) (u : ℝ → X → Fin 2 → ℝ) (C t : ℝ) :=
  ∀ i, ∀ x ∈ Ω, ‖D (fun y => u t y i) x‖ ≤ C

namespace Slab

private lemma inside (h : Slab Ω ρ p I u) (ht : t ∈ I) (hx : x ∈ Ω) :
    ContinuousAt (Function.uncurry u) (t,x) := by
  exact continuousAt_pi.mpr fun i => ((h.solves t ht).joint i x hx).continuousAt

private lemma grad_cont (h : Slab Ω ρ p I u) (ht : t ∈ I) (hx : x ∈ Ω) (i : Fin 2) :
    ContinuousAt (fun s => D (fun y => u s y i) x) t := by
  let F := fun z : ℝ × X => u z.1 z.2 i
  let L := ContinuousLinearMap.inr ℝ ℝ X
  have hf := ((h.solves t ht).joint i x hx).continuousAt_fderiv one_ne_zero
  have he : (fun s => D (fun y => u s y i) x) =ᶠ[𝓝 t] fun s => (D F (s,x)).comp L := by
    filter_upwards [h.openTime.mem_nhds ht] with s hs
    exact ((((h.solves s hs).joint i x hx).differentiableAt one_ne_zero).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right s x)).fderiv
  exact ((hf.comp (f := fun s => (s,x)) (by fun_prop)).clm_comp
    continuousAt_const).congr_of_eventuallyEq he

variable (c : Collar Ω ρ)

include c in
private lemma grad_bound (h : Slab Ω ρ p I u) (ht : t ∈ I) :
    ∃ N : ℕ, GradBound Ω u N t := by
  choose A hA using fun i => c.compact.exists_bound_of_continuousOn
    (((h.solves t ht).component i).closed.continuousOn_fderivWithin c.uniqueDiff le_rfl)
  obtain ⟨k,hk⟩ := Finite.exists_max A
  obtain ⟨N,hN⟩ := exists_nat_ge (A k)
  refine ⟨N,fun i x hx => ?_⟩
  have h' := hA i x (subset_closure hx)
  rw [fderivWithin_of_mem_nhds (mem_of_superset (c.isOpen.mem_nhds hx) subset_closure)] at h'
  exact h'.trans ((hk i).trans hN)

include c in
private lemma baire_piece (h : Slab Ω ρ p I u) (hS : IsLocallyClosed S) (hi : S ⊆ I)
    (hne : S.Nonempty) : ∃ t ∈ S, ∃ N : ℕ, ∃ U ∈ 𝓝 t, ∀ s ∈ S ∩ U, GradBound Ω u N s := by
  have : Nonempty S := hne.to_subtype
  have : LocallyCompactSpace S := hS.locallyCompactSpace
  let F := fun N : ℕ => {s : S | GradBound Ω u N s}
  have hc : ∀ N, IsClosed (F N) := by
    intro N
    have he : F N = ⋂ (i : Fin 2) (x : Ω),
        {s : S | ‖D (fun y => u s y i) x‖ ≤ (N : ℝ)} := by
      ext s
      simp only [F,GradBound,mem_ofPred_eq,mem_iInter]
      exact ⟨fun h i x => h i _ x.2,fun h i x hx => h i ⟨x,hx⟩⟩
    rw [he]
    refine isClosed_iInter fun i => isClosed_iInter fun x => isClosed_le ?_ continuous_const
    exact continuous_iff_continuousAt.mpr fun s =>
      ((h.grad_cont (hi s.2) x.2 i).comp continuous_subtype_val.continuousAt).norm
  have hcover : ⋃ N, F N = univ := eq_univ_of_forall fun s =>
    mem_iUnion.mpr (h.grad_bound c (hi s.2))
  obtain ⟨N,s,hs⟩ := nonempty_interior_of_iUnion_of_closed hc hcover
  obtain ⟨U,hu,he⟩ := isOpen_induced_iff.mp (show IsOpen (interior (F N)) from isOpen_interior)
  refine ⟨s,s.2,N,U,hu.mem_nhds (show (s : ℝ) ∈ U from
    show s ∈ (Subtype.val : S → ℝ) ⁻¹' U by rwa [he]),?_⟩
  intro r hr
  exact interior_subset (show (⟨r,hr.1⟩ : S) ∈ interior (F N) by rw [← he]; exact hr.2)

include c in
private lemma inward_segment (hx : x ∈ frontier Ω) :
    ∃ v : X, ∃ r > 0, ∀ z ∈ ball x r, z ∈ closure Ω →
      ∀ s ∈ Ioc (0 : ℝ) r, z + s • v ∈ Ω := by
  let v := -gradient ρ x
  have hn := (c.formula x (subset_tsupport _ (show c.χ x ≠ 0 by
    rw [(c.near x hx).eq_of_nhds]; exact one_ne_zero))).1
  have hneg : D ρ x v < 0 := by
    rw [show v = -gradient ρ x from rfl,map_neg,← inner_gradient_left,real_inner_self_eq_norm_sq]
    exact neg_lt_zero.mpr (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn))
  have hc : Continuous (fun p : X × ℝ => D ρ (p.1 + p.2 • v) v) :=
    ((c.smooth.continuous_fderiv (by simp)).comp
      (continuous_fst.add (continuous_snd.smul continuous_const))).clm_apply continuous_const
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp
    ((hc.tendsto (x,0)).eventually (gt_mem_nhds (a := (0 : ℝ)) (by simpa using hneg)))
  refine ⟨v,δ,hδ,fun z hz hz' s hs => ?_⟩
  have hd : ∀ r : ℝ, HasDerivAt (fun r : ℝ => ρ (z + r • v)) (D ρ (z + r • v) v) r := by
    intro r
    have hr : HasDerivAt (fun q : ℝ => z + q • v) v r := by
      simpa using ((hasDerivAt_id' r).smul_const v).const_add z
    exact (c.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r hr
  obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope _ _ hs.1
    (fun r _ => (hd r).continuousAt.continuousWithinAt) (fun r _ => hd r)
  have hl : D ρ (z + r • v) v < 0 := hb (y := (z,r)) (max_lt hz (by
    simpa [Real.dist_eq,abs_of_pos hr.1] using hr.2.trans_le hs.2))
  rw [he,zero_smul,add_zero,sub_zero,div_lt_iff₀ hs.1,zero_mul] at hl
  rw [c.domain]
  exact (sub_neg.mp hl).trans_le (nonpos_closure c.smooth c.domain _ hz')

include c in
private lemma shift_bound (h : Slab Ω ρ p I u) (ht : t ∈ I) (hC : GradBound Ω u C t)
    {v z : X} {r : ℝ} (hr : 0 < r) (hz : z ∈ closure Ω)
    (hs : ∀ s ∈ Ioc (0 : ℝ) r, z + s • v ∈ Ω) (i : Fin 2) :
    dist (u t (z + r • v) i) (u t z i) ≤ C * ‖v‖ * r := by
  let f := fun y => u t y i
  have hf := (h.solves t ht).component i
  have hm : MapsTo (fun s : ℝ => z + s • v) (Icc 0 r) (closure Ω) := by
    intro s h'
    rcases h'.1.eq_or_lt with he | hp
    · simpa [← he] using hz
    · exact subset_closure (hs s ⟨hp,h'.2⟩)
  have hd : ∀ s ∈ Ioo 0 r, HasDerivAt (fun s : ℝ => f (z + s • v)) (D f (z + s • v) v) s := by
    intro s hs'
    have h₁ : HasDerivAt (fun q : ℝ => z + q • v) v s := by
      simpa using ((hasDerivAt_id' s).smul_const v).const_add z
    have h₂ := hf.space.contDiffAt (c.isOpen.mem_nhds (hs s (Ioo_subset_Ioc_self hs')))
    exact (h₂.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s h₁
  obtain ⟨s,hs',he⟩ := exists_hasDerivAt_eq_slope _ _ hr
    (hf.closed.continuousOn.comp (by fun_prop) hm) hd
  have hb := ((D f (z + s • v)).le_opNorm v).trans (mul_le_mul_of_nonneg_right
    (hC i _ (hs s (Ioo_subset_Ioc_self hs'))) (norm_nonneg _))
  rw [he,Function.comp_apply,Function.comp_apply,zero_smul,add_zero,sub_zero,
    norm_div,Real.norm_of_nonneg hr.le,div_le_iff₀ hr] at hb
  rw [dist_eq_norm_sub]
  exact hb

include c in
private lemma bounded_cont (h : Slab Ω ρ p I u) (hi : S ⊆ I)
    (hC : ∀ t ∈ S, GradBound Ω u C t) :
    ContinuousOn (Function.uncurry u) (S ×ˢ closure Ω) := by
  refine continuousOn_pi.mpr fun i => ?_
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  by_cases hx' : x ∈ Ω
  · exact ((h.solves t (hi ht)).joint i x hx').continuousAt.continuousWithinAt
  have hfr : x ∈ frontier Ω := by rw [c.isOpen.frontier_eq]; exact ⟨hx,hx'⟩
  obtain ⟨v,r,hr,hs⟩ := inward_segment c hfr
  refine Metric.continuousWithinAt_iff.mpr fun ε hε => ?_
  have hε' : 0 < ε / 3 := by positivity
  have hv : Tendsto (fun s : ℝ => C * ‖v‖ * s) (𝓝[>] 0) (𝓝 0) := by
    have h₀ : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using h₀.const_mul (C * ‖v‖)
  obtain ⟨a,ha,ha'⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT hr)).and
    (hv.eventually (gt_mem_nhds hε'))).exists
  have hsx := hs x (mem_ball_self hr) hx
  have he : ContinuousAt (fun p : ℝ × X => u p.1 (p.2 + a • v) i) (t,x) :=
    (((h.solves t (hi ht)).joint i _ (hsx a ha)).comp (t,x)
      (f := fun p : ℝ × X => (p.1,p.2 + a • v)) (by fun_prop)).continuousAt
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp he _ hε'
  refine ⟨min δ r,lt_min hδ hr,?_⟩
  rintro ⟨s,y⟩ ⟨hs',hy⟩ hdist
  have hm := hd (lt_min_iff.mp hdist).1
  have hy' : y ∈ ball x r := (max_lt_iff.mp (lt_min_iff.mp hdist).2).2
  have h₁ := (h.shift_bound c (hi hs') (hC s hs') ha.1 hy
    (fun b hb => hs y hy' hy b ⟨hb.1,hb.2.trans ha.2⟩) i).trans_lt ha'
  have h₂ := (h.shift_bound c (hi ht) (hC t ht) ha.1 hx
    (fun b hb => hsx b ⟨hb.1,hb.2.trans ha.2⟩) i).trans_lt ha'
  rw [dist_comm] at h₁
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add h₁ ((dist_triangle _ _ _).trans_lt
    (add_lt_add hm h₂))).trans_eq (by ring))

end Slab

namespace Collar.Solver

variable {c : Collar Ω ρ} (w : c.Solver p)

/-- On a closed interval `[a,b]` of length less than the solver window and contained
in an open slab of solution slices, joint continuity on `[a,b]` times the closed domain
identifies the slice at `b` with the flow from `a` evaluated at `b - a` on the closure. -/
lemma restart (h : Slab Ω ρ p I u) (hi : Icc a b ⊆ I) (hab : a ≤ b) (hl : b - a < w.length)
    (hc : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ closure Ω)) :
    EqOn (u b) (w.flow (u a) (b - a)) (closure Ω) := by
  let v := fun r => u (a + r)
  have ha := hi (left_mem_Icc.mpr hab)
  have hf := h.box a ha
  have hv : ContinuousOn (Function.uncurry v) (Icc 0 (b - a) ×ˢ closure Ω) := by
    refine hc.comp (f := fun z : ℝ × X => (a + z.1,z.2)) (by fun_prop) ?_
    intro z hz
    exact ⟨⟨le_add_of_nonneg_right hz.1.1,by linarith [hz.1.2]⟩,hz.2⟩
  have hw := (w.cont_start hf (h.solves a ha).cont).mono (prod_mono_left
    (Icc_subset_Icc_right hl.le))
  have hs : ∀ t ∈ Ioc 0 (b - a), SolvesAt Ω ρ p v t := by
    intro t ht
    apply SolvesAt.translate
    exact h.solves _ (hi ⟨le_add_of_nonneg_right ht.1.le,by linarith [ht.2]⟩)
  have he := c.comparison hv hw (fun x _ => by simp [v,w.start]) hs
    (fun t ht => w.flow_solves hf ⟨ht.1,ht.2.trans_lt hl⟩) (b - a)
    (right_mem_Icc.mpr (sub_nonneg.mpr hab))
  intro x hx
  simpa only [v,add_sub_cancel] using he x hx

private lemma gap (h : Slab Ω ρ p I u) (hi : Icc a b ⊆ I) (hab : a < b) (hl : b - a < w.length)
    (hc : Ioc a b ⊆ goodTimes Ω u) : EqOn (u b) (w.flow (u a) (b - a)) (closure Ω) := by
  have ha := hi (left_mem_Icc.mpr hab.le)
  obtain ⟨z,_,hz,hlim⟩ := exists_seq_strictAnti_tendsto a
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hab))
  let r := fun j => z (j + N)
  have hr : ∀ j, r j ∈ Ioo a b := fun j => ⟨hz _,hN _ (Nat.le_add_left _ _)⟩
  have hr' : Tendsto r atTop (𝓝 a) := hlim.comp (tendsto_add_atTop_nat N)
  have hrI := fun j => hi (Ioo_subset_Icc_self (hr j))
  have hstart : ∀ᵐ y ∂volume.restrict Ω, Tendsto (fun j => u (r j) y) atTop (𝓝 (u a y)) := by
    filter_upwards [ae_restrict_mem c.isOpen.measurableSet] with y hy
    exact (h.inside ha hy).tendsto.comp (hr'.prodMk_nhds tendsto_const_nhds)
  have he : ∀ j, EqOn (u b) (w.flow (u (r j)) (b - r j)) (closure Ω) := by
    intro j
    refine w.restart h ((Icc_subset_Icc_left (hr j).1.le).trans hi) (hr j).2.le
      (by linarith [(hr j).1]) ?_
    intro q hq
    exact (hc (show q.1 ∈ Ioc a b from ⟨(hr j).1.trans_le hq.1.1,hq.1.2⟩) q.2 hq.2).mono
      (prod_mono_left (subset_univ _))
  intro y hy
  have hw := w.stable_flow (F := fun j => u (r j)) (h.box _ ha) (fun j => h.box _ (hrI j))
    hstart ⟨sub_pos.mpr hab,hl.le⟩ hy (r := fun j => b - r j) (z := fun _ => y)
    (fun j => ⟨⟨sub_pos.mpr (hr j).2,by linarith [(hr j).1]⟩,hy⟩)
    (tendsto_const_nhds.sub hr') tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds
    (hw.congr' (Eventually.of_forall fun j => (he j hy).symm))

private lemma fill_limit (h : Slab Ω ρ p I u) (hi : Icc a b ⊆ I) (hl : b - a < w.length)
    (hs : S ⊆ Icc a b) (hS : IsCompact S) (hc : ContinuousOn (Function.uncurry u) (S ×ˢ closure Ω))
    {v r : ℕ → ℝ} {z : ℕ → X} {s : ℝ} (ht : t ∈ Icc a b) (hx : x ∈ closure Ω)
    (hs' : s ∈ S) (hv : Tendsto v atTop (𝓝 t)) (hr : Tendsto r atTop (𝓝 s))
    (hz : Tendsto z atTop (𝓝 x)) (hm : ∀ j, v j ∈ Icc a b ∧ z j ∈ closure Ω ∧ r j ∈ S ∧ r j < v j)
    (he : ∀ j, EqOn (u (v j)) (w.flow (u (r j)) (v j - r j)) (closure Ω)) :
    Tendsto (fun j => u (v j) (z j)) atTop (𝓝 (u t x)) := by
  have hsI := hi (hs hs')
  have hF := fun j => h.box _ (hi (hs (hm j).2.2.1))
  have hle : s ≤ t := le_of_tendsto_of_tendsto hr hv
    (Eventually.of_forall fun j => (hm j).2.2.2.le)
  have hshort : t - s < w.length := by linarith [ht.2,(hs hs').1]
  have hw : ∀ j, v j - r j ∈ Ioc 0 w.length := fun j =>
    ⟨sub_pos.mpr (hm j).2.2.2,by linarith [(hm j).1.2,(hs (hm j).2.2.1).1]⟩
  have hlim : TendstoUniformlyOn (fun j => u (r j)) (u s) atTop Ω := by
    have hU := (hS.prod c.compact).uniformContinuousOn_of_continuous hc
    have he := hU.tendstoUniformlyOn hs'
    have hr' : Tendsto r atTop (𝓝[S] s) := tendsto_nhdsWithin_iff.mpr
      ⟨hr,Eventually.of_forall fun j => (hm j).2.2.1⟩
    exact Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
      (hr'.eventually (Metric.tendstoUniformlyOn_iff.mp he ε hε)).mono fun j hj y hy =>
        hj y (subset_closure hy)
  refine Tendsto.congr' (f₁ := fun j => w.flow (u (r j)) (v j - r j) (z j))
    (Eventually.of_forall fun j => (he j (hm j).2.1).symm) ?_
  rcases hle.eq_or_lt with hst | hst
  · subst s
    exact w.stable_zero hF (h.solves _ hsI).cont hlim hx (fun j => ⟨hw j,(hm j).2.1⟩)
      (by simpa only [sub_self] using hv.sub hr) hz
  have ha : ∀ᵐ y ∂volume.restrict Ω, Tendsto (fun j => u (r j) y) atTop (𝓝 (u s y)) :=
    (ae_restrict_mem c.isOpen.measurableSet).mono fun _ hy => hlim.tendsto_at hy
  have hst' : t - s ∈ Ioc 0 w.length := ⟨sub_pos.mpr hst,hshort.le⟩
  have heq : EqOn (u t) (w.flow (u s) (t-s)) Ω := by
    intro y hy
    have h₁ : Tendsto (fun j => u (v j) y) atTop (𝓝 (u t y)) :=
      (h.inside (hi ht) hy).tendsto.comp (hv.prodMk_nhds tendsto_const_nhds)
    have h₂ := w.stable_flow (h.box _ hsI) hF ha hst' (subset_closure hy)
      (r := fun j => v j - r j) (z := fun _ => y)
      (fun j => ⟨hw j,subset_closure hy⟩) (hv.sub hr) tendsto_const_nhds
    exact tendsto_nhds_unique h₁ (h₂.congr' (Eventually.of_forall fun j =>
      (he j (subset_closure hy)).symm))
  have he' := heq.of_subset_closure (h.solves _ (hi ht)).cont
    ((w.cont (h.box _ hsI)).uncurry_left _ hst') subset_closure Subset.rfl
  rw [he' hx]
  exact w.stable_flow (h.box _ hsI) hF ha hst' hx (fun j => ⟨hw j,(hm j).2.1⟩) (hv.sub hr) hz

private lemma fill (h : Slab Ω ρ p I u) (hi : Icc a b ⊆ I) (hl : b - a < w.length)
    (hs : S ⊆ Icc a b) (hS : IsCompact S) (ha : a ∈ S) (hg : Icc a b \ S ⊆ goodTimes Ω u)
    (hc : ContinuousOn (Function.uncurry u) (S ×ˢ closure Ω)) :
    ContinuousOn (Function.uncurry u) (Icc a b ×ˢ closure Ω) := by
  have hlast : ∀ t ∈ Icc a b, t ∉ S → ∃ s ∈ S, s < t ∧
      EqOn (u t) (w.flow (u s) (t - s)) (closure Ω) := by
    intro t ht hn
    obtain ⟨s,⟨hs',hst⟩,hm⟩ := (hS.inter_right (isClosed_Iic (a := t))).exists_isGreatest
      ⟨a,ha,ht.1⟩
    have hst' : s < t := lt_of_le_of_ne hst (fun he => hn (he ▸ hs'))
    refine ⟨s,hs',hst',w.gap h ((Icc_subset_Icc (hs hs').1 ht.2).trans hi) hst'
      (by linarith [(hs hs').1,ht.2]) ?_⟩
    intro r hr
    exact hg ⟨⟨(hs hs').1.trans hr.1.le,hr.2.trans ht.2⟩,fun hr' => hr.1.not_ge (hm ⟨hr',hr.2⟩)⟩
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  change Tendsto _ _ _
  refine tendsto_of_subseq_tendsto fun q hq => ?_
  obtain ⟨hq',he⟩ := tendsto_nhdsWithin_iff.mp hq
  by_cases hfreq : ∃ᶠ j in atTop, (q j).1 ∈ S
  · obtain ⟨φ,hφ,hmem⟩ := exists_seq_forall_of_frequently hfreq
    have hl := hq'.comp hφ
    have htin := hS.isClosed.mem_of_tendsto hl.fst_nhds (Eventually.of_forall hmem)
    refine ⟨φ,(hc (t,x) ⟨htin,hx⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hl,?_⟩)⟩
    filter_upwards [hφ.eventually he] with j hj using ⟨hmem j,hj.2⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (he.and (not_frequently.mp hfreq))
  let k := fun j => j + N
  have hm := fun j => hN _ (Nat.le_add_left N j)
  choose r hr hlt heq using fun j => hlast _ (hm j).1.1 (hm j).2
  obtain ⟨s,hs',φ,hφ,hφ'⟩ := hS.tendsto_subseq hr
  have hz := hq'.comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop)
  refine ⟨fun j => k (φ j), w.fill_limit h hi hl hs hS hc ht hx hs' hz.fst_nhds hφ'
    hz.snd_nhds ?_ (fun j => heq (φ j))⟩
  exact fun j => ⟨(hm _).1.1,(hm _).1.2,hr _,hlt _⟩

include w in
private lemma no_bad (h : Slab Ω ρ p I u) : I ⊆ interior (goodTimes Ω u) := by
  let A := interior (goodTimes Ω u)
  let S := I ∩ Aᶜ
  by_contra hn
  have hne : S.Nonempty := not_subset.mp hn
  have hS : IsLocallyClosed S := h.openTime.isLocallyClosed.inter
    isOpen_interior.isClosed_compl.isLocallyClosed
  obtain ⟨s,hs,N,V,hV,hN⟩ := h.baire_piece c hS inter_subset_left hne
  have hh := w.small.1
  obtain ⟨δ,hδ,hU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (h.openTime.mem_nhds hs.1) hV)
  let r := min δ (w.length / 3)
  have hr : 0 < r := lt_min hδ (by positivity)
  let a := s - r
  let b := s + r
  have hab : a < b := by dsimp [a,b]; linarith
  have hl : b - a < w.length := by
    dsimp [a,b]
    linarith [show r ≤ w.length / 3 from min_le_right _ _]
  have hsub : Icc a b ⊆ I ∩ V := by
    intro z hz
    apply hU
    rw [mem_closedBall,Real.dist_eq,abs_le]
    obtain ⟨h₁,h₂⟩ := hz
    dsimp [a,b] at h₁ h₂
    constructor <;> linarith [show r ≤ δ from min_le_left _ _]
  have hi := hsub.trans inter_subset_left
  let T := insert a (Icc a b ∩ Aᶜ)
  have hT : IsCompact T := (isCompact_Icc.inter_right isOpen_interior.isClosed_compl).insert a
  have hti : T ⊆ Icc a b := insert_subset (left_mem_Icc.mpr hab.le) inter_subset_left
  obtain ⟨M,hM⟩ := h.grad_bound c (hi (left_mem_Icc.mpr hab.le))
  have hgrad : ∀ t ∈ T, GradBound Ω u (max (M : ℝ) N) t := by
    rintro t (rfl | ht) i x hx
    · exact (hM i x hx).trans (le_max_left _ _)
    · exact (hN t ⟨⟨hi ht.1,ht.2⟩,(hsub ht.1).2⟩ i x hx).trans (le_max_right _ _)
  have hgood : Icc a b \ T ⊆ goodTimes Ω u := by
    intro t ht
    apply interior_subset
    by_contra h'
    exact ht.2 (Or.inr ⟨ht.1,h'⟩)
  have hc := w.fill h hi hl hti hT (mem_insert _ _) hgood
    (h.bounded_cont c (hti.trans hi) hgrad)
  apply hs.2
  refine mem_interior_iff_mem_nhds.mpr (mem_of_superset
    (Ioo_mem_nhds (show a < s by unfold a; linarith) (show s < b by unfold b; linarith)) ?_)
  intro t ht x hx
  refine (hc (t,x) ⟨Ioo_subset_Icc_self ht,hx⟩).mono_of_mem_nhdsWithin ?_
  have htime : ∀ᶠ z : ℝ × X in 𝓝 (t,x), z.1 ∈ Icc a b :=
    (continuous_fst.tendsto _).eventually (Icc_mem_nhds ht.1 ht.2)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds htime] with z hz ht' using
    ⟨ht',hz.2⟩

include w in
/-- A solution on an open set of times with a common admissible box is jointly
continuous up to the lateral boundary. The proof uses relative Baire on times
without a neighborhood of joint continuity, and restarts the flow in the gaps. -/
theorem joint_closure (h : Slab Ω ρ p I u) :
    ContinuousOn (Function.uncurry u) (I ×ˢ closure Ω) := by
  intro q hq
  exact (interior_subset (w.no_bad h hq.1) q.2 hq.2).mono (prod_mono_left (subset_univ _))

end Collar.Solver

end Domains.Biology.Dynamics.DiffusiveFear
