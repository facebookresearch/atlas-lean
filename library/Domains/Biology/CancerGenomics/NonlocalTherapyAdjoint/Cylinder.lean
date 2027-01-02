/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.NonlocalTherapyAdjoint.Inward
public import Domains.Biology.CancerGenomics.NonlocalTherapyAdjoint.Evolution
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

/-!
# Square-integrable fields and paths of spatial fields

For finite measures and a real Hilbert target with second countable spatial `L²`,
slicing a square-integrable field gives an isometry into the space of `L²` paths.
Its range contains the simple paths and is closed, so every path has a square-integrable
representative on the product. The two almost-everywhere statements are kept separate:
evaluating arbitrary representatives of the slices need not give a jointly measurable field.
-/

open MeasureTheory Filter Set Topology Function
open scoped RealInnerProductSpace ContDiff ENNReal
open Domains.Biology.CancerGenomics.NonlocalCahnHilliardTherapy

namespace Domains.Biology.CancerGenomics.NonlocalTherapyAdjoint

noncomputable section

section Slices

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [NormedAddCommGroup E]

private lemma measurable_distances {Y : Type*} [MetricSpace Y] [SecondCountableTopology Y]
    [Nonempty Y] {p : α → Y} (hp : ∀ y, AEStronglyMeasurable (fun t => dist (p t) y) μ) :
    AEStronglyMeasurable p μ := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq Y
  let e (y : Y) (n : ℕ) := dist y (d n)
  have hi : IsInducing e := by
    rw [isInducing_iff_nhds]
    intro y
    refine le_antisymm (map_le_iff_le_comap.mp ((continuous_pi
      (fun n => continuous_id.dist (continuous_const (y := d n)))).tendsto y)) ?_
    change Tendsto id (comap e (𝓝 (e y))) (𝓝 y)
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n, hn⟩ := hd.exists_dist_lt y (half_pos hε)
    have ht := tendsto_pi_nhds.mp (tendsto_comap : Tendsto e (comap e (𝓝 (e y))) (𝓝 (e y))) n
    filter_upwards [ht.eventually (gt_mem_nhds hn)] with z hz
    exact (dist_triangle_right z y (d n)).trans_lt (by change dist z (d n) < ε / 2 at hz; linarith)
  apply hi.isEmbedding.aestronglyMeasurable_comp_iff.mp
  exact (aemeasurable_pi_iff.mpr fun n => (hp (d n)).aemeasurable).aestronglyMeasurable

variable [InnerProductSpace ℝ E] [IsFiniteMeasure μ] [IsFiniteMeasure ν]

omit [IsFiniteMeasure ν] in
private lemma square_integral (u : Lp E 2 ν) : ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

omit [InnerProductSpace ℝ E] in
/-- For a square-integrable field on a product of finite measures, almost every first
coordinate gives a square-integrable slice with respect to the second measure. -/
public theorem slice_mem {f : α × β → E} (hf : MemLp f 2 (μ.prod ν)) :
    ∀ᵐ t ∂μ, MemLp (fun x => f (t, x)) 2 ν := by
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  filter_upwards [hf.aestronglyMeasurable.prodMk_left, hi.prod_right_ae] with t hm ht
  exact (memLp_two_iff_integrable_sq_norm hm).mpr ht

/-- A square-integrable field on a product of finite measures gives a square-integrable
path of spatial `L²` elements when spatial `L²` is second countable. The representatives
agree almost everywhere on almost every slice. -/
public theorem slice_path [SecondCountableTopology (Lp E 2 ν)]
    {f : α × β → E} (hf : MemLp f 2 (μ.prod ν)) :
    ∃ p : Lp (Lp E 2 ν) 2 μ, ∀ᵐ t ∂μ, (p t : β → E) =ᵐ[ν] fun x => f (t, x) := by
  classical
  let p (t : α) : Lp E 2 ν := if h : MemLp (fun x => f (t, x)) 2 ν then h.toLp _ else 0
  have he : ∀ᵐ t ∂μ, (p t : β → E) =ᵐ[ν] fun x => f (t, x) := by
    filter_upwards [slice_mem hf] with t ht
    simp only [p, dite_eq_left ht]
    exact ht.coeFn_toLp
  have hp : AEStronglyMeasurable p μ := by
    apply measurable_distances
    intro y
    have h₁ := (hf.sub ((Lp.memLp y).comp_snd μ)).aestronglyMeasurable
    have h₂ := Real.continuous_sqrt.comp_aestronglyMeasurable (h₁.norm.pow 2).integral_prod_right'
    apply h₂.congr
    filter_upwards [he] with t ht
    change Real.sqrt (∫ x, ‖f (t, x) - y x‖ ^ 2 ∂ν) = dist (p t) y
    have h : (∫ x, ‖f (t, x) - y x‖ ^ 2 ∂ν) = ‖p t - y‖ ^ 2 := by
      rw [square_integral]
      apply integral_congr_ae
      filter_upwards [ht, Lp.coeFn_sub (p t) y] with x hx hy
      rw [hy, Pi.sub_apply, hx]
    rw [h, Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
  have hm : MemLp p 2 μ := by
    rw [memLp_two_iff_integrable_sq_norm hp]
    have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
    apply hi.integral_prod_left.congr
    filter_upwards [he] with t ht
    rw [square_integral]
    apply integral_congr_ae
    filter_upwards [ht] with x hx
    rw [hx]
  refine ⟨hm.toLp p, ?_⟩
  filter_upwards [he, hm.coeFn_toLp] with t ht hp'
  rw [hp']
  exact ht

/-- Pairing paths in iterated `L²` agrees with integrating the pointwise inner product
of their square-integrable representatives on the product of two finite measures. -/
public theorem slice_inner {f g : α × β → E} {p q : Lp (Lp E 2 ν) 2 μ}
    (hf : MemLp f 2 (μ.prod ν)) (hg : MemLp g 2 (μ.prod ν))
    (hp : ∀ᵐ t ∂μ, (p t : β → E) =ᵐ[ν] fun x => f (t, x))
    (hq : ∀ᵐ t ∂μ, (q t : β → E) =ᵐ[ν] fun x => g (t, x)) :
    ⟪p, q⟫ = ∫ z, ⟪f z, g z⟫ ∂μ.prod ν := by
  have hi : Integrable (fun z => ⟪f z, g z⟫) (μ.prod ν) := by
    refine (L2.integrable_inner (𝕜 := ℝ) (hf.toLp _) (hg.toLp _)).congr ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z hz hz'
    rw [hz, hz']
  rw [L2.inner_def, integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [hp, hq] with t ht ht'
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ht, ht'] with x hx hx'
  rw [hx, hx']

private lemma slicing_surjective [CompleteSpace E]
    (S : Lp E 2 (μ.prod ν) → Lp (Lp E 2 ν) 2 μ)
    (hS : ∀ f, ∀ᵐ t ∂μ, (S f t : β → E) =ᵐ[ν] fun x => f (t, x)) :
    Surjective S := by
  have hi : Isometry S := by
    apply Isometry.of_dist_eq
    intro f g
    have h (a b : Lp E 2 (μ.prod ν)) : ⟪S a, S b⟫ = ⟪a, b⟫ :=
      slice_inner (Lp.memLp a) (Lp.memLp b) (hS a) (hS b)
    rw [dist_eq_norm, dist_eq_norm]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sub_sq_real, norm_sub_sq_real, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, h, h, h, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
  have hr : ∀ p, p ∈ range S := by
    apply Lp.induction (by norm_num) (motive := fun p => p ∈ range S)
    · intro c s hs hμs
      rw [Lp.simpleFunc.coe_indicatorConst]
      let f : α × β → E := (Prod.fst ⁻¹' s).indicator fun z => c z.2
      have hf : MemLp f 2 (μ.prod ν) := ((Lp.memLp c).comp_snd μ).indicator
        (hs.preimage measurable_fst).nullMeasurableSet
      refine ⟨hf.toLp f, Lp.ext ?_⟩
      filter_upwards [hS (hf.toLp _), Measure.ae_ae_of_ae_prod hf.coeFn_toLp,
        indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne) (c := c)] with t ht hy hz
      rw [hz]
      apply Lp.ext
      have ht' : (fun x => hf.toLp f (t, x)) =ᵐ[ν] fun x => f (t, x) := hy
      refine ht.trans (ht'.trans ?_)
      by_cases h : t ∈ s
      · simp [f, h]
      · filter_upwards [Lp.coeFn_zero E 2 ν] with x hx
        simpa only [f, indicator_of_notMem h, Set.indicator_of_notMem
          (show (t, x) ∉ Prod.fst ⁻¹' s from h), Pi.zero_apply] using hx.symm
    · rintro f g hf hg _ ⟨a, ha⟩ ⟨b, hb⟩
      rw [← ha, ← hb]
      refine ⟨a + b, Lp.ext ?_⟩
      filter_upwards [hS (a + b), hS a, hS b, Measure.ae_ae_of_ae_prod (Lp.coeFn_add a b),
        Lp.coeFn_add (S a) (S b)] with t ht h₁ h₂ h₃ h₄
      rw [h₄, Pi.add_apply]
      apply Lp.ext
      filter_upwards [ht, h₁, h₂, h₃, Lp.coeFn_add (S a t) (S b t)] with x hx hy hz hu hv
      rw [hx, hu, hv, Pi.add_apply, Pi.add_apply, hy, hz]
    · exact hi.isClosedEmbedding.isClosed_range
  exact hr

/-- For finite measures and a real Hilbert target with second countable spatial `L²`,
each `L²` path of spatial `L²` fields admits a square-integrable representative on the
product, with equality almost everywhere on almost every slice. -/
public theorem realize_path [SecondCountableTopology (Lp E 2 ν)] [CompleteSpace E]
    (p : Lp (Lp E 2 ν) 2 μ) :
    ∃ f : α × β → E, MemLp f 2 (μ.prod ν) ∧
      ∀ᵐ t ∂μ, (p t : β → E) =ᵐ[ν] fun x => f (t, x) := by
  choose S hS using fun f : Lp E 2 (μ.prod ν) => slice_path (Lp.memLp f)
  obtain ⟨f, rfl⟩ := slicing_surjective S hS p
  exact ⟨f, Lp.memLp f, hS f⟩

end Slices

variable {N : ℕ} {T : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
local notation "X" => EuclideanSpace ℝ (Fin N)
local notation "ν" => volume.restrict Ω
local notation "μ" => volume.restrict (Ioo 0 T)
local notation "H" => Lp ℝ 2 ν
local notation "G" => Lp X 2 ν
local notation "V" => energySpace Ω
local notation "Q" => cylinder Ω T
variable [IsFiniteMeasure (volume.restrict Ω)]

/-- A path in the weak-gradient graph is represented by square-integrable fields on the
cylinder if the two spatial representatives agree on almost every time slice. -/
@[expose] public def Represents (Ω : Set X) (T : ℝ)
    (z : Lp (energySpace Ω) 2 (volume.restrict (Ioo 0 T)))
    (f : ℝ → X → ℝ) (g : ℝ → X → X) : Prop :=
  MemLp (uncurry f) 2 (cylinder Ω T) ∧ MemLp (uncurry g) 2 (cylinder Ω T) ∧
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), (value Ω (z t) : X → ℝ) =ᵐ[volume.restrict Ω] f t ∧
      (slope Ω (z t) : X → X) =ᵐ[volume.restrict Ω] g t

variable {f : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
  {g : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}

private lemma subspace_path {Y Z : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] (U : Submodule ℝ (WithLp 2 (Y × Z)))
    (p : Lp Y 2 μ) (q : Lp Z 2 μ) (hu : ∀ᵐ t ∂μ, WithLp.toLp 2 (p t, q t) ∈ U) :
    ∃ z : Lp U 2 μ, ∀ᵐ t ∂μ, (z t).val = WithLp.toLp 2 (p t, q t) := by
  classical
  let y (t : ℝ) := WithLp.toLp 2 (p t, q t)
  let z (t : ℝ) : U := if h : y t ∈ U then ⟨y t, h⟩ else 0
  have he : ∀ᵐ t ∂μ, (z t).val = y t := by
    filter_upwards [hu] with t ht
    change y t ∈ U at ht
    simp [z, ht]
  have hm : AEStronglyMeasurable z μ := by
    apply IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff.mp
    refine AEStronglyMeasurable.congr ?_ (EventuallyEq.symm he)
    exact (WithLp.prod_continuous_toLp 2 Y Z).comp_aestronglyMeasurable
      ((Lp.memLp p).aestronglyMeasurable.prodMk (Lp.memLp q).aestronglyMeasurable)
  have hz : MemLp z 2 μ := by
    rw [memLp_two_iff_integrable_sq_norm hm]
    have hi := (memLp_two_iff_integrable_sq_norm (Lp.memLp p).aestronglyMeasurable).mp (Lp.memLp p)
    have hj := (memLp_two_iff_integrable_sq_norm (Lp.memLp q).aestronglyMeasurable).mp (Lp.memLp q)
    apply (hi.add hj).congr
    filter_upwards [he] with t ht
    change ‖p t‖ ^ 2 + ‖q t‖ ^ 2 = ‖(z t).val‖ ^ 2
    rw [ht, WithLp.prod_norm_sq_eq_of_L2]
    rfl
  refine ⟨hz.toLp z, ?_⟩
  filter_upwards [he, hz.coeFn_toLp] with t ht ht'
  rw [ht']
  exact ht

set_option maxHeartbeats 1450000 in
-- Forming a graph element from both iterated L² projections requires extra reductions.
/-- Square-integrable cylinder data satisfying the spatial weak gradient identity at
almost every time on a finite-volume set determine an energy path. -/
public theorem energy_path (hf : MemLp (uncurry f) 2 Q) (hg : MemLp (uncurry g) 2 Q)
    (hw : ∀ᵐ t ∂μ, IsWeakGradientOn Ω (f t) (g t)) :
    ∃ z : Lp V 2 μ, Represents Ω T z f g := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have hi : MemLp (uncurry f) 2 ((μ).prod ν) := hf
  have hj : MemLp (uncurry g) 2 ((μ).prod ν) := hg
  obtain ⟨p, hp⟩ := slice_path hi
  obtain ⟨q, hq⟩ := slice_path hj
  have hm : ∀ᵐ t ∂μ, WithLp.toLp 2 (p t, q t) ∈ V := by
    filter_upwards [hp, hq, hw] with t ht ht' hw'
    apply (mem_energy_iff (WithLp.toLp 2 (p t, q t))).mpr
    change IsWeakGradientOn Ω (p t) (q t)
    exact weak_congr (v := (p t : X → ℝ)) (b := (q t : X → X)) hw'
      (EventuallyEq.symm ht) (EventuallyEq.symm ht')
  obtain ⟨z, hz⟩ := subspace_path V p q hm
  refine ⟨z, hf, hg, ?_⟩
  filter_upwards [hp, hq, hz] with t ht ht' hy
  change ((z t).val.fst : X → ℝ) =ᵐ[ν] f t ∧ ((z t).val.snd : X → X) =ᵐ[ν] g t
  rw [hy]
  exact ⟨ht, ht'⟩

/-- On a finite-volume set a supplied pivot path agreeing with the energy path almost
everywhere can be represented at every time, without changing the cylinder data outside
a null set. -/
public theorem represent_energy (z : Lp V 2 μ) (p : ℝ → H) (hp : ∀ᵐ t ∂μ, p t = value Ω (z t)) :
    ∃ (f : ℝ → X → ℝ) (g : ℝ → X → X), Represents Ω T z f g ∧
      ∀ t, (p t : X → ℝ) =ᵐ[ν] f t := by
  classical
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨a, ha, h₁⟩ := realize_path ((value Ω).compLp z)
  obtain ⟨b, hb, h₂⟩ := realize_path ((slope Ω).compLp z)
  let ok (t : ℝ) := (p t : X → ℝ) =ᵐ[ν] fun x => a (t, x)
  have hok : ∀ᵐ t ∂μ, ok t := by
    filter_upwards [h₁, hp, (value Ω).coeFn_compLp z] with t h₁' hp' hv
    unfold ok
    rw [hp', ← hv]
    exact h₁'
  let f (t : ℝ) : X → ℝ := if ok t then fun x => a (t, x) else p t
  have he (t) : (p t : X → ℝ) =ᵐ[ν] f t := by
    by_cases ht : ok t
    · simp only [f, ite_eq_left ht]
      exact ht
    · simp [f, ht]
  have hf : MemLp (uncurry f) 2 Q := by
    apply ha.ae_eq
    filter_upwards [(Measure.quasiMeasurePreserving_fst («ν» := ν)).ae hok] with z hz
    change ok z.1 at hz
    simp only [uncurry, f, ite_eq_left hz]
  refine ⟨f, curry b, ⟨hf, hb, ?_⟩, he⟩
  filter_upwards [hp, h₂, (slope Ω).coeFn_compLp z] with t ht ht' hs
  rw [← ht, ← hs]
  exact ⟨he t, ht'⟩

set_option maxHeartbeats 800000 in
-- Comparing the continuous path with both components of the graph requires extra reductions.
/-- On a finite-volume set, a weak-class field and its gradient give an energy path
and a continuous pivot representative on the closed interval, agreeing with the
prescribed field on every slice of that interval. -/
public theorem weak_path (hf : IsWeakClass Ω T f g) :
    ∃ (z : Lp V 2 μ) (p : ℝ → H), Represents Ω T z f g ∧ ContinuousOn p (Icc 0 T) ∧
      (∀ᵐ t ∂μ, p t = value Ω (z t)) ∧ ∀ t ∈ Icc 0 T, (p t : X → ℝ) =ᵐ[ν] f t := by
  classical
  obtain ⟨z, hz⟩ := energy_path (Ω := Ω) (T := T) (f := f) (g := g) hf.1 hf.2.1 hf.2.2.1
  let p (t : ℝ) : H := if h : t ∈ Icc 0 T then (hf.2.2.2.1 t h).toLp _ else 0
  have he (t : ℝ) (ht : t ∈ Icc 0 T) : (p t : X → ℝ) =ᵐ[ν] f t := by
    simp only [p, dite_eq_left ht]
    exact (hf.2.2.2.1 t ht).coeFn_toLp
  refine ⟨z, p, hz, ?_, ?_, he⟩
  · intro t ht
    rw [ContinuousWithinAt, Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    apply (hf.2.2.2.2.1 t ht).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact eLpNorm_congr_ae ((he s hs).symm.sub (he t ht).symm)
  · filter_upwards [hz.2.2, ae_restrict_mem measurableSet_Ioo] with t ht hs
    exact Lp.ext ((he t (Ioo_subset_Icc_self hs)).trans ht.1.symm)

/-- An energy path on a finite-volume set, with a continuous pivot representative
agreeing with the given field at every time of the closed interval, supplies all the
weak-class requirements except finiteness of the time-derivative norm, here assumed. -/
public theorem weak_of_path {z : Lp V 2 μ} {p : ℝ → H} (hz : Represents Ω T z f g)
    (hp : ContinuousOn p (Icc 0 T)) (he : ∀ t ∈ Icc 0 T, (p t : X → ℝ) =ᵐ[ν] f t)
    (ht : timeDerivDualNorm Ω T f < ⊤) : IsWeakClass Ω T f g := by
  refine ⟨hz.1, hz.2.1, ?_, fun t ht => (Lp.memLp _).ae_eq (he t ht), ?_, ht⟩
  · filter_upwards [hz.2.2] with t h
    exact weak_congr ((mem_energy_iff _).mp (z t).property) h.1 h.2
  · intro t ht
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' p (p t)).mp (hp t ht)
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact eLpNorm_congr_ae ((he s hs).sub (he t ht))

private lemma slice_limit {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {p : ι → H} {q : H} {f : ι → X → ℝ} {g : X → ℝ}
    (hp : ∀ t, (p t : X → ℝ) =ᵐ[ν] f t) (hq : (q : X → ℝ) =ᵐ[ν] g)
    {C : ℝ} (hb : ∀ᶠ t in l, ∀ x, ‖f t x‖ ≤ C) (hg : ∀ x, ‖g x‖ ≤ C)
    (ht : ∀ x, Tendsto (fun t => f t x) l (𝓝 (g x))) : Tendsto p l (𝓝 q) := by
  have he (t : ι) : ‖p t - q‖ ^ 2 = ∫ x in Ω, ‖f t x - g x‖ ^ 2 := by
    rw [square_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (p t) q, hp t, hq] with x hx hy hz
    rw [hx, Pi.sub_apply, hy, hz]
  have h : Tendsto (fun t => ∫ x in Ω, ‖f t x - g x‖ ^ 2) l (𝓝 (∫ _x in Ω, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (C + C) ^ 2)
      ?_ ?_ (integrable_const _) ?_
    · filter_upwards with t
      have h₁ := ((Lp.memLp _).ae_eq (hp t)).aestronglyMeasurable
      have h₂ := ((Lp.memLp _).ae_eq hq).aestronglyMeasurable
      exact (h₁.sub h₂).norm.pow 2
    · filter_upwards [hb] with t ht'
      filter_upwards with x
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (ht' x) (hg x))) _
    · filter_upwards with x
      simpa using (((ht x).sub (tendsto_const_nhds (x := g x))).norm.pow 2)
  simp_rw [← he, integral_zero] at h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto _).comp h

private lemma time_slice_derivative {ψ : ℝ × X → ℝ} (hc : ContDiff ℝ ∞ ψ)
    (hs : HasCompactSupport ψ) {p q : ℝ → H}
    (hp : ∀ t, (p t : X → ℝ) =ᵐ[ν] fun x => ψ (t, x))
    (hq : ∀ t, (q t : X → ℝ) =ᵐ[ν] fun x => fderiv ℝ ψ (t, x) (1, 0)) :
    ContDiff ℝ 1 p ∧ ∀ t, HasDerivAt p (q t) t := by
  let d (z : ℝ × X) := fderiv ℝ ψ z (1, 0)
  have hd : Continuous d := (hc.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨C, hb⟩ := (hs.fderiv_apply (𝕜 := ℝ) ((1 : ℝ), (0 : X))).exists_bound_of_continuous hd
  have hD (x : X) (t : ℝ) : HasDerivAt (fun s => ψ (s, x)) (d (t, x)) t :=
    (hc.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  have hq' : Continuous q := by
    rw [continuous_iff_continuousAt]
    intro t
    apply slice_limit hq (hq t) (Eventually.of_forall fun s x => hb (s, x)) (fun x => hb (t, x))
    intro x
    exact (hd.comp (continuous_id.prodMk (continuous_const (y := x)))).tendsto t
  have he (t : ℝ) : HasDerivAt p (q t) t := by
    rw [hasDerivAt_iff_tendsto_slope]
    let S (s : ℝ) (x : X) := _root_.slope (fun a => ψ (a, x)) t s
    have hs' (s : ℝ) : (_root_.slope p t s : X → ℝ) =ᵐ[ν] S s := by
      rw [slope_def_module]
      filter_upwards [Lp.coeFn_smul (s - t)⁻¹ (p s - p t), Lp.coeFn_sub (p s) (p t),
        hp s, hp t] with x hx hy hz hw
      simp only [S, slope_def_module, hx, Pi.smul_apply, hy, Pi.sub_apply, hz, hw]
    refine slice_limit hs' (hq t) ?_ (fun x => hb (t, x))
      (fun x => hasDerivAt_iff_tendsto_slope.mp (hD x t))
    filter_upwards [self_mem_nhdsWithin] with s hs''
    intro x
    have hne : s - t ≠ 0 := sub_ne_zero.mpr hs''
    have hb' : ‖ψ (s, x) - ψ (t, x)‖ ≤ C * ‖s - t‖ :=
      convex_univ.norm_image_sub_le_of_norm_deriv_le (fun r _ => (hD x r).differentiableAt)
        (fun r _ => by rw [(hD x r).deriv]; exact hb _) (mem_univ t) (mem_univ s)
    unfold S
    rw [slope_def_module, norm_smul, norm_inv]
    exact (inv_mul_le_iff₀ (norm_pos_iff.mpr hne)).mpr (hb'.trans_eq (mul_comm _ _))
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun t => (he t).differentiableAt, ?_⟩, he⟩
  rw [deriv_eq he]
  exact hq'

set_option maxHeartbeats 2300000 in
-- Comparing the iterated and product L² norms expands both projections of the energy graph.
private lemma test_path_norm {z : Lp V 2 μ} {ψ : ℝ × X → ℝ}
    (hc : ContDiff ℝ ∞ ψ) (hz : Represents Ω T z (curry ψ) (fun t => gradient (curry ψ t))) :
    ENNReal.ofReal ‖z‖ ≤ testNormL2H1 Ω T ψ := by
  let u := (value Ω).compLp z
  let v := (slope Ω).compLp z
  let a : ℝ × X → X := fun w => gradient (curry ψ w.1) w.2
  have he : ∀ᵐ t ∂μ, (u t : X → ℝ) =ᵐ[ν] fun x => ψ (t, x) := by
    filter_upwards [(value Ω).coeFn_compLp z, hz.2.2] with t ht ht'
    unfold u
    rw [ht]
    exact ht'.1
  have hd : ∀ᵐ t ∂μ, (v t : X → X) =ᵐ[ν] fun x => a (t, x) := by
    filter_upwards [(slope Ω).coeFn_compLp z, hz.2.2] with t ht ht'
    unfold v
    rw [ht]
    exact ht'.2
  have hn : ‖z‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    have hi := (memLp_two_iff_integrable_sq_norm (Lp.memLp u).aestronglyMeasurable).mp (Lp.memLp u)
    have hj := (memLp_two_iff_integrable_sq_norm (Lp.memLp v).aestronglyMeasurable).mp (Lp.memLp v)
    rw [square_integral z, square_integral u, square_integral v, ← integral_add hi hj]
    apply integral_congr_ae
    filter_upwards [(value Ω).coeFn_compLp z, (slope Ω).coeFn_compLp z] with t ht ht'
    change ‖z t‖ ^ 2 = ‖u t‖ ^ 2 + ‖v t‖ ^ 2
    exact (norm_sq (z t)).trans (congrArg₂ (· + ·)
      (congrArg (fun w : H => ‖w‖ ^ 2) ht.symm)
      (congrArg (fun w : G => ‖w‖ ^ 2) ht'.symm))
  have h₁ : MemLp ψ 2 ((μ).prod ν) := hz.1
  have h₂ : MemLp a 2 ((μ).prod ν) := hz.2.1
  have hu : ‖u‖ = ‖h₁.toLp _‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, slice_inner h₁ h₁ he he,
      ← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h₁.coeFn_toLp] with x hx
    rw [hx]
  have hv : ‖v‖ = ‖h₂.toLp _‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, slice_inner h₂ h₂ hd hd,
      ← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h₂.coeFn_toLp] with x hx
    rw [hx]
  have hgrad (w : ℝ × X) : ‖a w‖ = ‖(fderiv ℝ ψ w).comp (ContinuousLinearMap.inr ℝ ℝ X)‖ := by
    have h := (hc.differentiable (by simp) w).hasFDerivAt.comp w.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) w.1 w.2)
    change ‖(InnerProductSpace.toDual ℝ X).symm (fderiv ℝ (curry ψ w.1) w.2)‖ = _
    rw [LinearIsometryEquiv.norm_map, show fderiv ℝ (curry ψ w.1) w.2 = _ from h.fderiv]
  have hle : ‖z‖ ≤ ‖u‖ + ‖v‖ := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    nlinarith [mul_nonneg (norm_nonneg u) (norm_nonneg v)]
  unfold testNormL2H1 cylinder
  simp_rw [← hgrad]
  rw [eLpNorm_norm a h₂.aestronglyMeasurable]
  refine (ENNReal.ofReal_le_ofReal hle).trans ?_
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), hu, hv,
    Lp.norm_toLp, Lp.norm_toLp, ENNReal.ofReal_toReal h₁.eLpNorm_ne_top,
    ENNReal.ofReal_toReal h₂.eLpNorm_ne_top]

set_option maxHeartbeats 1500000 in
-- Elaboration of the joint and sliced representatives uses multiple nested L² spaces.
/-- A smooth test compactly supported in the open time interval times the full Euclidean
space gives a forward test for the spatial energy embedding on a finite-volume set. The
terminal value vanishes, the time derivative is the indicated directional derivative,
and the graph path norm is bounded by the sum defining `testNormL2H1`. -/
public theorem cylinder_test {ψ : ℝ × X → ℝ} (hc : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ)
    (ht : tsupport ψ ⊆ Ioo 0 T ×ˢ univ) :
    ∃ (z : Lp V 2 μ) (y : Lp H 2 μ), ForwardTest (value Ω) T z y 0 ∧
      ENNReal.ofReal ‖z‖ ≤ testNormL2H1 Ω T ψ ∧
      MemLp (fun z => fderiv ℝ ψ z (1, 0)) 2 Q ∧
      ∀ᵐ t ∂μ, (y t : X → ℝ) =ᵐ[ν] fun x => fderiv ℝ ψ (t, x) (1, 0) := by
  let d (w : ℝ × X) := fderiv ℝ ψ w (1, 0)
  let a (w : ℝ × X) := gradient (curry ψ w.1) w.2
  have hdf := hc.continuous_fderiv (by simp)
  have hdc : Continuous d := hdf.clm_apply continuous_const
  have ha : a = fun w => (InnerProductSpace.toDual ℝ X).symm
      ((fderiv ℝ ψ w).comp (ContinuousLinearMap.inr ℝ ℝ X)) := by
    funext w
    exact congrArg (InnerProductSpace.toDual ℝ X).symm
      ((hc.differentiable (by simp) w).hasFDerivAt.comp w.2
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) w.1 w.2)).fderiv
  have hac : Continuous a := by
    rw [ha]
    exact (InnerProductSpace.toDual ℝ X).symm.continuous.comp (hdf.clm_comp continuous_const)
  have has : HasCompactSupport a := by
    apply exists_compact_iff_hasCompactSupport.mp
    refine ⟨tsupport ψ, hs.isCompact, fun w hw => ?_⟩
    have he : fderiv ℝ ψ w = 0 := by_contra fun hn => hw (support_fderiv_subset ℝ hn)
    simp [ha, he]
  have : IsFiniteMeasure Q := by unfold cylinder; infer_instance
  have hm : MemLp ψ 2 Q := hc.continuous.memLp_of_hasCompactSupport hs
  have hg : MemLp a 2 Q := hac.memLp_of_hasCompactSupport has
  have h₁ (t : ℝ) : MemLp (curry ψ t) 2 ν := by
    obtain ⟨B, hB⟩ := hs.exists_bound_of_continuous hc.continuous
    have hfun : Continuous (fun x : X => (t, x)) := continuous_const.prodMk continuous_id
    exact MemLp.of_bound (hc.continuous.comp hfun).aestronglyMeasurable
      B (Eventually.of_forall fun x => hB (t, x))
  have h₂ (t : ℝ) : MemLp (curry d t) 2 ν := by
    obtain ⟨B, hB⟩ := (hs.fderiv_apply (𝕜 := ℝ) ((1 : ℝ), (0 : X))).exists_bound_of_continuous hdc
    exact MemLp.of_bound (hdc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      B (Eventually.of_forall fun x => hB (t, x))
  let p (t : ℝ) := (h₁ t).toLp _
  let q (t : ℝ) := (h₂ t).toLp _
  have hd : MemLp d 2 Q := hdc.memLp_of_hasCompactSupport (hs.fderiv_apply (𝕜 := ℝ) (1, 0))
  have hweak (t : ℝ) : IsWeakGradientOn Ω (curry ψ t) (gradient (curry ψ t)) := by
    have hφ : ContDiff ℝ ∞ (curry ψ t) := hc.comp (contDiff_const.prodMk contDiff_id)
    exact isWeakGradientOn_of_hasFDerivAt
      (fun x => (hφ.differentiable (by simp) x).hasGradientAt.hasFDerivAt)
      (hac.comp (continuous_const.prodMk continuous_id)) Ω
  obtain ⟨z, hz⟩ := energy_path (Ω := Ω) (T := T) (f := curry ψ)
    (g := fun t => gradient (curry ψ t)) hm hg (Eventually.of_forall hweak)
  have hh := time_slice_derivative (Ω := Ω) (p := p) (q := q) hc hs
    (fun t => (h₁ t).coeFn_toLp) (fun t => (h₂ t).coeFn_toLp)
  have hzero (t : ℝ) (h : t ∉ Ioo 0 T) : p t = 0 := by
    apply Lp.ext
    refine ((h₁ t).coeFn_toLp.trans ?_).trans (Lp.coeFn_zero ℝ 2 ν).symm
    exact Eventually.of_forall fun x => image_eq_zero_of_notMem_tsupport (f := ψ)
      (x := (t, x)) fun hw => h (ht hw).1
  have hmd : MemLp d 2 ((μ).prod ν) := hd
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨y, hy⟩ := slice_path hmd
  refine ⟨z, y, ⟨p, hh.1.contDiffOn.absolutelyContinuousOnInterval, hzero 0 (by simp),
    hzero T (by simp), ?_, ?_⟩, test_path_norm hc hz, hd, hy⟩
  · filter_upwards [hz.2.2] with t h
    exact Lp.ext ((h₁ t).coeFn_toLp.trans h.1.symm)
  · filter_upwards [hy] with t h
    have he : q t = y t := Lp.ext ((h₂ t).coeFn_toLp.trans h.symm)
    rw [← he]
    exact hh.2 t

/-- For a scalar field represented by an `L²` path on a finite-volume cylinder, a bound
by the graph norm for the pairing with every forward test derivative with zero terminal
value gives finiteness of the time derivative dual norm, including zero-norm tests. -/
public theorem finite_dual {p : Lp H 2 μ} {f : ℝ → X → ℝ} (hf : MemLp (uncurry f) 2 Q)
    (hp : ∀ᵐ t ∂μ, (p t : X → ℝ) =ᵐ[ν] f t) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ (z : Lp V 2 μ) (y : Lp H 2 μ), ForwardTest (value Ω) T z y 0 →
      |⟪p, y⟫| ≤ C * ‖z‖) : timeDerivDualNorm Ω T f < ⊤ := by
  apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := C))
  unfold timeDerivDualNorm
  refine iSup_le fun ψ => iSup_le fun hψ => ?_
  obtain ⟨z, y, hy, hn, hd, he⟩ := cylinder_test (Ω := Ω) hψ.1 hψ.2.1 hψ.2.2
  have heq : ⟪p, y⟫ = ∫ w, f w.1 w.2 * fderiv ℝ ψ w (1, 0) ∂Q := by
    rw [slice_inner (f := uncurry f) (g := fun w => fderiv ℝ ψ w (1, 0)) hf hd hp he]
    simp only [Real.inner_apply, uncurry, cylinder]
  rw [← heq]
  have hle : ENNReal.ofReal |⟪p, y⟫| ≤ ENNReal.ofReal C * testNormL2H1 Ω T ψ := by
    refine (ENNReal.ofReal_le_ofReal (hb z y hy)).trans ?_
    rw [ENNReal.ofReal_mul hc]
    exact mul_le_mul_right hn _
  by_cases h0 : testNormL2H1 Ω T ψ = 0
  · rw [h0, mul_zero] at hle
    rw [nonpos_iff_eq_zero.mp hle, ENNReal.zero_div]
    exact bot_le
  by_cases htop : testNormL2H1 Ω T ψ = ⊤
  · simp [htop]
  exact (ENNReal.div_le_iff h0 htop).mpr hle

end

end Domains.Biology.CancerGenomics.NonlocalTherapyAdjoint
