/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.FoodChainInvasion.Block
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Process.FiniteDimensionalLaws
import MathlibExt.Probability.BrownianMotionExistence
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Independent Brownian inputs and the log transition probabilities

A measurable modification with everywhere continuous paths gives a random variable
in the space of continuous functions. The log flow depends continuously on its
input on each finite interval. Independence of increments and restart then imply
the semigroup identity, without postulating joint measurability of a solution family.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Ecology.StochasticLotkaVolterraFoodChain.FoodChainParams

open Set Filter Topology ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal

variable {p : FoodChainParams} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- One real continuous path per independent noise coordinate. -/
abbrev Paths (p : FoodChainParams) := Fin p.n → C(ℝ≥0, ℝ)

/-- A measurable random vector of independent continuous Brownian paths starting at
zero everywhere, on the probability space with measure `P`. -/
structure Driver (p : FoodChainParams) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) where
  paths : Ω → p.Paths
  measurable : Measurable paths
  zero : ∀ ω i, paths ω i 0 = 0
  brownian : ∀ i, IsBrownianReal (fun t ω => paths ω i t) P
  indep : iIndepFun (fun i ω => paths ω i) P

private lemma path_comap {Z : Type*} (f : Z → C(ℝ≥0, ℝ)) :
    MeasurableSpace.comap f inferInstance =
      MeasurableSpace.comap (fun z t => f z t) inferInstance := by
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup,
    MeasurableSpace.comap_process_pi (fun t z => f z t)]
  simp only [MeasurableSpace.comap_comp, Function.comp_def]

private lemma continuous_version [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) :
    ∃ w : Ω → C(ℝ≥0, ℝ), Measurable w ∧ (∀ ω, w ω 0 = 0) ∧
      (∀ᵐ ω ∂P, ∀ t, B t ω = w ω t) := by
  let V (t : ℝ≥0) := (hB.aemeasurable t).mk (B t)
  have hv (t) : B t =ᵐ[P] V t := (hB.aemeasurable t).ae_eq_mk
  obtain ⟨W, hm, hc, he, _⟩ := (hB.toIsPreBrownianReal.congr hv).exists_isBrownianReal_modification
    (fun t => (hB.aemeasurable t).measurable_mk)
  let w (ω : Ω) : C(ℝ≥0, ℝ) := ⟨fun t => W t ω - W 0 ω, (hc ω).sub continuous_const⟩
  refine ⟨w, ContinuousMap.measurable_iff_eval.mpr fun t => (hm t).sub (hm 0),
    fun ω => sub_self _, ?_⟩
  let d := TopologicalSpace.denseSeq ℝ≥0
  have h (t) : B t =ᵐ[P] W t := (hv t).trans (he t).symm
  have h' : ∀ᵐ ω ∂P, ∀ n, B (d n) ω = W (d n) ω := ae_all_iff.mpr fun n => h _
  filter_upwards [h', hB.cont, h 0, hB.eval_zero_ae_eq_zero] with ω hd hc' h0 hzero
  have heq : (fun t => B t ω) = (fun t => W t ω) :=
    (TopologicalSpace.denseRange_denseSeq ℝ≥0).equalizer hc' (hc ω) (funext hd)
  intro t
  change B t ω = W t ω - W 0 ω
  rw [← h0, hzero, sub_zero]
  exact congrFun heq _

/-- Independent Brownian motions on a probability space have measurable versions on
continuous path space that agree almost surely at every coordinate and time at once. -/
theorem driver_exists [IsProbabilityMeasure P] (B : Fin p.n → ℝ≥0 → Ω → ℝ)
    (hB : ∀ k, IsBrownianReal (B k) P)
    (hi : iIndepFun (fun k ω t => B k t ω) P) :
    ∃ D : p.Driver P, ∀ᵐ ω ∂P, ∀ k t, B k t ω = D.paths ω k t := by
  choose w hm hz he using fun i => continuous_version (hB i)
  have hw (i) : IsBrownianReal (fun t ω => w i ω t) P := by
    refine ⟨(hB i).toIsPreBrownianReal.congr (fun t => ?_),
      Eventually.of_forall (fun ω => (w i ω).continuous)⟩
    filter_upwards [he i] with ω h using h t
  have hraw : iIndepFun (fun i ω t => w i ω t) P := hi.congr fun i =>
    (he i).mono fun ω h => funext h
  have hind : iIndepFun w P := by
    rw [iIndepFun_iff_iIndep]
    simp_rw [path_comap]
    exact hraw.iIndep
  exact ⟨⟨fun ω i => w i ω, Measurable.of_eval hm, fun ω i => hz i ω, hw, hind⟩,
    ae_all_iff.mpr he⟩

namespace Driver

variable (D : p.Driver P)

/-- Applying the same measurable function to each Brownian path gives the product of
its coordinate laws, by `iIndepFun.comp` and `iIndepFun.map_fun_eq_pi_map`. -/
theorem map_coords {X : Type*} [MeasurableSpace X] {f : C(ℝ≥0, ℝ) → X} (hf : Measurable f) :
    P.map (fun ω i => f (D.paths ω i)) =
      Measure.pi (fun i => P.map (fun ω => f (D.paths ω i))) := by
  exact (D.indep.comp (fun _ => f) (fun _ => hf)).map_fun_eq_pi_map
    (fun i => (hf.comp ((measurable_pi_apply i).comp D.measurable)).aemeasurable)

/-- For a probability driver, if two measurable functions of a single continuous path
are independent for each coordinate, the joint law of their vectors is the product
of their laws. -/
theorem split_law [IsProbabilityMeasure P] {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : C(ℝ≥0, ℝ) → X} {g : C(ℝ≥0, ℝ) → Y} (hf : Measurable f) (hg : Measurable g)
    (hi : ∀ i, IndepFun (fun ω => f (D.paths ω i)) (fun ω => g (D.paths ω i)) P) :
    P.map (fun ω => (fun i => f (D.paths ω i), fun i => g (D.paths ω i))) =
      (P.map (fun ω i => f (D.paths ω i))).prod (P.map (fun ω i => g (D.paths ω i))) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow X Y (Fin p.n)
  let k (w : C(ℝ≥0, ℝ)) := (f w, g w)
  have hk : Measurable k := hf.prodMk hg
  have hm (i) := (measurable_pi_apply i).comp D.measurable
  have hp (i) : P.map (fun ω => k (D.paths ω i)) =
      (P.map (fun ω => f (D.paths ω i))).prod (P.map (fun ω => g (D.paths ω i))) :=
    (hi i).map_prod_eq_prod_map_map (hf.comp (hm i)).aemeasurable (hg.comp (hm i)).aemeasurable
  rw [D.map_coords hf, D.map_coords hg]
  change P.map (e ∘ fun ω i => k (D.paths ω i)) = _
  have hm' : Measurable (fun ω i => k (D.paths ω i)) := Measurable.of_eval fun i => hk.comp (hm i)
  rw [← Measure.map_map e.measurable hm', D.map_coords hk]
  simp_rw [hp]
  exact (measurePreserving_arrowProdEquivProdArrow X Y (Fin p.n)
    (fun i => P.map (fun ω => f (D.paths ω i))) (fun i => P.map (fun ω => g (D.paths ω i)))).map_eq

end Driver

private def stopped (s : ℝ≥0) (w : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun t => w (min t s), by fun_prop⟩

private def future (s : ℝ≥0) (w : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun t => w (s + t) - w s, by fun_prop⟩

private lemma stopped_measurable (s : ℝ≥0) : Measurable (stopped s) :=
  ContinuousMap.measurable_iff_eval.mpr fun t => ContinuousMap.measurable_eval (min t s)

private lemma future_measurable (s : ℝ≥0) : Measurable (future s) :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    (ContinuousMap.measurable_eval (s + t)).sub (ContinuousMap.measurable_eval s)

private lemma future_law [IsProbabilityMeasure P] (D : p.Driver P) (s : ℝ≥0) :
    P.map (fun ω i => future s (D.paths ω i)) = P.map D.paths := by
  rw [D.map_coords (future_measurable s), show P.map D.paths =
    Measure.pi (fun i => P.map (fun ω => D.paths ω i)) from D.map_coords measurable_id]
  congr 1
  funext i
  let v (ω : Ω) := D.paths ω i
  let w (ω : Ω) := future s (v ω)
  have hv : Measurable v := (measurable_pi_apply i).comp D.measurable
  have hw : Measurable w := (future_measurable s).comp hv
  have hmv : Measurable (fun ω t => v ω t) := Measurable.of_eval fun t =>
    (ContinuousMap.measurable_eval t).comp hv
  have hmw : Measurable (fun ω t => w ω t) := Measurable.of_eval fun t =>
    (ContinuousMap.measurable_eval t).comp hw
  have hraw : P.map (fun ω t => w ω t) = P.map (fun ω t => v ω t) := by
    apply (map_eq_iff_forall_finset_map_restrict_eq (X := fun t ω => w ω t)
      (Y := fun t ω => v ω t) hmw.aemeasurable hmv.aemeasurable).mpr
    intro I
    exact (((D.brownian i).shift s).hasLaw I).map_eq.trans ((D.brownian i).hasLaw I).map_eq.symm
  change P.map w = P.map v
  ext S hS
  have hsc : MeasurableSet[MeasurableSpace.comap
      (fun z : C(ℝ≥0, ℝ) => fun t => z t) inferInstance] S := by
    rw [← path_comap (fun z : C(ℝ≥0, ℝ) => z)]
    change MeasurableSet[MeasurableSpace.comap id (inferInstance : MeasurableSpace C(ℝ≥0, ℝ))] S
    rw [MeasurableSpace.comap_id]
    exact hS
  obtain ⟨E, hE, rfl⟩ := hsc
  rw [Measure.map_apply hw hS, Measure.map_apply hv hS]
  have he := congrArg (fun μ : Measure (ℝ≥0 → ℝ) => μ E) hraw
  simp only [Measure.map_apply hmw hE, Measure.map_apply hmv hE] at he
  exact he

private lemma split_future [IsProbabilityMeasure P] (D : p.Driver P) (s : ℝ≥0) :
    P.map (fun ω => (fun i => stopped s (D.paths ω i), fun i => future s (D.paths ω i))) =
      (P.map (fun ω i => stopped s (D.paths ω i))).prod (P.map D.paths) := by
  refine (D.split_law (stopped_measurable s) (future_measurable s) ?_).trans ?_
  · intro i
    rw [IndepFun_iff_Indep, path_comap, path_comap]
    let f (x : Iic s → ℝ) (t : ℝ≥0) := x ⟨min t s, min_le_right _ _⟩
    have hf : Measurable f := Measurable.of_eval fun t => measurable_pi_apply _
    exact (IndepFun_iff_Indep _ _ _).mp
      (((D.brownian i).indepFun_shift s).symm.comp hf measurable_id)
  rw [future_law D s]

/-- Initial log levels plus the noise increments transformed by the transpose of the
noise matrix. Negative times use the value at zero. -/
def input (p : FoodChainParams) (z : State p) (w : p.Paths) (t : ℝ) : State p :=
  z + p.Gamma.transpose.mulVec (fun i => w i t.toNNReal - w i 0)

/-- The log input varies continuously with the initial vector, paths, and time. -/
theorem input_continuous (p : FoodChainParams) :
    Continuous (fun x : (State p × p.Paths) × ℝ => p.input x.1.1 x.1.2 x.2) := by
  apply continuous_pi
  intro i
  simp only [input, Pi.add_apply, Matrix.mulVec, dotProduct]
  fun_prop

/-- For fixed initial levels and paths, the log input is continuous in time. -/
theorem input_path (p : FoodChainParams) (z : State p) (w : p.Paths) : Continuous (p.input z w) :=
  p.input_continuous.comp ((continuous_const (y := (z, w))).prodMk continuous_id)

/-- A choice of cumulative path for the given initial log levels and continuous noise
up to horizon `t`. Values beyond the horizon do not enter the flow. -/
def cumulative (p : FoodChainParams) (t : ℝ≥0) (z : State p) (w : p.Paths) : ℝ → State p :=
  (p.segment_exists _ (p.input_path z w) t).choose

/-- Log levels at the specified time with continuous noise. -/
def drive (p : FoodChainParams) (t : ℝ≥0) (z : State p) (w : p.Paths) : State p :=
  p.levels (p.input z w) (p.cumulative t z w) t

/-- The chosen cumulative path solves the log equations through the horizon. -/
theorem cumulative_segment (p : FoodChainParams) (t : ℝ≥0) (z : State p) (w : p.Paths) :
    p.Segment (p.input z w) (p.cumulative t z w) t :=
  (p.segment_exists _ (p.input_path z w) t).choose_spec

private lemma cumulative_continuous (p : FoodChainParams) (t : ℝ≥0) :
    Continuous (fun x : State p × p.Paths => p.cumulative t x.1 x.2 t) := by
  let U (x : State p × p.Paths) : C(Icc (0 : ℝ) t, State p) :=
    ⟨fun s => p.input x.1 x.2 s, (p.input_path _ _).comp continuous_subtype_val⟩
  have hu : Continuous U := ContinuousMap.continuous_of_continuous_uncurry _
    (p.input_continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  rw [continuous_iff_continuousAt]
  intro a
  let R := ‖U a‖ + 1
  have hr : 0 ≤ R := by unfold R; positivity
  obtain ⟨K, hk, hK⟩ := p.segment_bound
  have bound (x : State p × p.Paths) (hx : ‖U x‖ ≤ R) (s) (hs : s ∈ Icc (0 : ℝ) t) (i) :
      p.levels (p.input x.1 x.2) (p.cumulative t x.1 x.2) s i ≤ R + K * (t + R) := by
    have hinput (r) (hr' : r ∈ Icc 0 s) (j) : p.input x.1 x.2 r j ≤ R := by
      have hn := (U x).norm_coe_le_norm ⟨r, hr'.1, hr'.2.trans hs.2⟩
      exact (le_abs_self _).trans ((norm_le_pi_norm _ j).trans (hn.trans hx))
    have hq := hK ((p.cumulative_segment t x.1 x.2).restrict hs.2) hs.1 hr hinput
    let v := p.cumulative t x.1 x.2 s
    have hi : p.logStep s v i ≤ ‖p.logStep s v‖ :=
      (le_abs_self _).trans (norm_le_pi_norm (p.logStep s v) i)
    change p.input x.1 x.2 s i + p.logStep s v i ≤ _
    change ‖v‖ + ‖p.logStep s v‖ ≤ _ at hq
    linarith [hinput s ⟨hs.1, le_rfl⟩ i, norm_nonneg v, mul_le_mul_of_nonneg_left hs.2 hk.le]
  obtain ⟨C, _, hC⟩ := p.segment_stability (R + K * (t + R)) t
  have hδ := ((hu.tendsto a).sub_const (U a)).norm
  simp only [sub_self, norm_zero] at hδ
  have hl := hδ.const_mul (C * (t : ℝ))
  rw [mul_zero] at hl
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hl
  filter_upwards [(hu.tendsto a).norm.eventually_lt_const (show ‖U a‖ < R by
    unfold R; linarith)] with x hx
  exact hC (p.cumulative_segment t x.1 x.2) (p.cumulative_segment t a.1 a.2) t.coe_nonneg
    le_rfl (norm_nonneg (U x - U a)) (fun s hs => (U x - U a).norm_coe_le_norm ⟨s, hs⟩)
    (bound x hx.le) (bound a (by unfold R; linarith))

/-- At any fixed time the log flow varies continuously with the initial levels and paths. -/
theorem drive_continuous (p : FoodChainParams) (t : ℝ≥0) :
    Continuous (Function.uncurry (p.drive t)) := by
  have hc := p.cumulative_continuous t
  have hu : Continuous (fun x : State p × p.Paths => p.input x.1 x.2 t) :=
    p.input_continuous.comp (continuous_id.prodMk continuous_const)
  let A := (p.chainMatrix p.n).mulVecLin.toContinuousLinearMap
  exact hu.add ((A.continuous.comp hc).sub (continuous_const
    (y := fun i => p.chainRHS p.n le_rfl i * t)))

private lemma drive_stopped (p : FoodChainParams) (s : ℝ≥0) (z : State p) (w : p.Paths) :
    p.drive s z (fun i => stopped s (w i)) = p.drive s z w := by
  let v := fun i => stopped s (w i)
  have hu (r : ℝ) (hr : r ∈ Icc (0 : ℝ) s) : p.input z v r = p.input z w r := by
    have he : r.toNNReal ≤ s := by simpa using Real.toNNReal_le_toNNReal hr.2
    simp [input, v, stopped, min_eq_left he]
  have hq := p.cumulative_segment s z v
  have hs : p.Segment (p.input z w) (p.cumulative s z v) s := by
    refine ⟨hq.start, fun t ht i => ?_⟩
    simpa only [levels, hu t ht] using hq.deriv t ht i
  have hm := right_mem_Icc.mpr s.coe_nonneg
  have he := hs.unique (p.cumulative_segment s z w) (p.input_path _ _) hm
  change p.levels (p.input z v) (p.cumulative s z v) s = _
  unfold drive levels
  rw [hu _ hm, he]

private lemma drive_add (p : FoodChainParams) (s t : ℝ≥0) (z : State p) (w : p.Paths) :
    p.drive (s + t) z w = p.drive t (p.drive s z w) (fun i => future s (w i)) := by
  let q := p.cumulative (s + t) z w
  let v := fun i => future s (w i)
  let y := p.drive s z w
  have hq : p.Segment (p.input z w) q ((s : ℝ) + t) := p.cumulative_segment (s + t) z w
  have hqs := (hq.restrict (le_add_of_nonneg_right t.coe_nonneg)).unique
    (p.cumulative_segment s z w) (p.input_path z w) (right_mem_Icc.mpr s.coe_nonneg)
  have hu (r : ℝ) (hr : 0 ≤ r) :
      p.input z w (s + r) + p.logStep s (q s) = p.input y v r := by
    have he : (fun i => w i (s + r.toNNReal) - w i 0) =
        (fun i => w i s - w i 0) + (fun i => w i (s + r.toNNReal) - w i s) := by
      funext i
      simp only [Pi.add_apply]
      ring
    simp only [hqs, v, y, drive, levels, input, Real.toNNReal_add s.coe_nonneg hr,
      Real.toNNReal_coe, future, ContinuousMap.coe_mk, add_zero, sub_self, sub_zero,
      he, Matrix.mulVec_add]
    abel
  have hrest := hq.restart s.coe_nonneg
  rw [add_sub_cancel_left] at hrest
  let r := fun l : ℝ => q (s + l) - q s
  have hr : p.Segment (p.input y v) r t := by
    refine ⟨hrest.start, fun l hl i => ?_⟩
    simpa only [levels, hu l hl.1] using hrest.deriv l hl i
  have hrt := hr.unique (p.cumulative_segment t y v) (p.input_path _ _)
    (right_mem_Icc.mpr t.coe_nonneg)
  change p.input z w (s + (t : ℝ)) + p.logStep (s + (t : ℝ)) (q (s + (t : ℝ))) =
    p.input y v t + p.logStep t (p.cumulative t y v t)
  rw [← hu t t.coe_nonneg, ← hrt]
  funext i
  simp only [r, logStep, Pi.add_apply, Matrix.mulVec_sub, Pi.sub_apply]
  ring

namespace Driver

variable (D : p.Driver P)

/-- Transition law of the log flow from `z`, at nonnegative time `t`. -/
def law (D : p.Driver P) (t : ℝ≥0) (z : State p) : Measure (State p) :=
  P.map fun ω => p.drive t z (D.paths ω)

/-- The log transition law is a probability when the driving measure is a probability. -/
instance isProbabilityMeasure_law [IsProbabilityMeasure P] (t : ℝ≥0) (z : State p) :
    IsProbabilityMeasure (D.law t z) := by
  have hm : Measurable (fun ω => p.drive t z (D.paths ω)) :=
    (p.drive_continuous t).measurable.comp (measurable_const.prodMk D.measurable)
  exact ⟨by rw [law, Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- For each nonnegative time the log transition law depends measurably on the initial
vector when the driving measure is a probability. -/
theorem law_measurable [IsProbabilityMeasure P] (t : ℝ≥0) : Measurable (D.law t) := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  have hm : Measurable (fun x : State p × Ω => p.drive t x.1 (D.paths x.2)) :=
    (p.drive_continuous t).measurable.comp
      (measurable_fst.prodMk (D.measurable.comp measurable_snd))
  have h (z : State p) : D.law t z S = P (Prod.mk z ⁻¹'
      ((fun x : State p × Ω => p.drive t x.1 (D.paths x.2)) ⁻¹' S)) :=
    Measure.map_apply (hm.comp measurable_prodMk_left) hS
  simp_rw [h]
  exact measurable_measure_prodMk_left (hm hS)

/-- The log flow at time zero has point mass at its initial vector for every probability
driver. -/
theorem law_zero [IsProbabilityMeasure P] (z : State p) : D.law 0 z = Measure.dirac z := by
  have he (ω) : p.drive 0 z (D.paths ω) = z := by
    funext i
    simp [drive, levels, input, logStep, (p.cumulative_segment 0 z (D.paths ω)).start,
      Matrix.mulVec, dotProduct]
  simp [law, he, Measure.map_const]

/-- For every probability driver the log transitions compose by adding the time intervals. -/
theorem law_add [IsProbabilityMeasure P] (s t : ℝ≥0) (z : State p) :
    D.law (s + t) z = (D.law s z).bind (D.law t) := by
  let W := fun ω i => stopped s (D.paths ω i)
  let Y := fun ω i => future s (D.paths ω i)
  let F (w : p.Paths × p.Paths) := p.drive t (p.drive s z w.1) w.2
  have hm : Measurable W := Measurable.of_eval fun i =>
    (stopped_measurable s).comp ((measurable_pi_apply i).comp D.measurable)
  have hy : Measurable Y := Measurable.of_eval fun i =>
    (future_measurable s).comp ((measurable_pi_apply i).comp D.measurable)
  have hs : Measurable (p.drive s z) := (p.drive_continuous s).measurable.comp
    (measurable_const.prodMk measurable_id)
  have hf : Measurable F := (p.drive_continuous t).measurable.comp
    ((hs.comp measurable_fst).prodMk measurable_snd)
  have hleft : D.law (s + t) z = ((P.map W).prod (P.map D.paths)).map F := by
    rw [show (P.map W).prod (P.map D.paths) = P.map (fun ω => (W ω, Y ω)) from
      (split_future D s).symm, Measure.map_map hf (hm.prodMk hy)]
    unfold law
    apply congrArg (fun f => P.map f)
    funext ω
    simp only [Function.comp_apply, F, W, Y, drive_stopped, drive_add]
  have hdrive : Measurable (fun ω => p.drive s z (D.paths ω)) := hs.comp D.measurable
  rw [hleft, Measure.map_prod_map _ _ hm D.measurable, Measure.map_map hf
    (hm.prodMap D.measurable), law, Measure.bind_map hdrive.aemeasurable
    (D.law_measurable t).aemeasurable]
  ext S hS
  rw [Measure.map_apply (hf.comp (hm.prodMap D.measurable)) hS,
    Measure.prod_apply ((hf.comp (hm.prodMap D.measurable)) hS),
    Measure.bind_apply hS (show Measurable (fun ω => D.law t (p.drive s z (D.paths ω))) from
      (D.law_measurable t).comp hdrive).aemeasurable]
  apply lintegral_congr
  intro ω
  have hmeas : Measurable (fun ω' => p.drive t (p.drive s z (D.paths ω)) (D.paths ω')) :=
    (p.drive_continuous t).measurable.comp (measurable_const.prodMk D.measurable)
  rw [law, Measure.map_apply hmeas hS]
  simp only [preimage_preimage, Function.comp_def, F, Prod.map, W, drive_stopped]

end Driver

end Domains.Biology.Ecology.StochasticLotkaVolterraFoodChain.FoodChainParams
