/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.Loewner.Defs
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Two-boundary Wiener diffusion decision process -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace WantedExt.Biology.TwoBoundaryWienerDiffusionWanted

/-- The free evidence `X_t = z + v t + s W_t` at time `t ≥ 0`, with start `z`, constant drift
`v`, diffusion coefficient `s` and driver `W`. -/
noncomputable def freeEvidence {Ω : Type*} (v z s : ℝ) (W : ℝ → Ω → ℝ) :
    ℝ≥0 → Ω → ℝ :=
  fun t ω => z + v * (t : ℝ) + s * W t ω

/-- The decision time: the first time `t ≥ 0`, time zero included, at which the free evidence
lies outside the open interval `(0, a)`, and `⊤` if there is no such time. -/
noncomputable def decisionTime {Ω : Type*} (v a z s : ℝ) (W : ℝ → Ω → ℝ) :
    Ω → ℝ≥0∞ :=
  hittingAfter (freeEvidence v z s W) (Set.Ioo 0 a)ᶜ 0

/-- The free evidence stopped at the decision time, so an attained boundary is absorbing. -/
noncomputable def absorbedEvidence {Ω : Type*} (v a z s : ℝ) (W : ℝ → Ω → ℝ) :
    ℝ≥0 → Ω → ℝ :=
  stoppedProcess (freeEvidence v z s W) (decisionTime v a z s W)

/-- Specification of the random pair `D = (C, T)` of boundary choice and decision time, with
`Sum.inl true` for the upper boundary, `Sum.inl false` for the lower one and `Sum.inr ()` for an
undefined choice. `D` is almost everywhere measurable, and `T` is the decision time at every
outcome. Almost surely: `X_0 = z`; the choice is undefined exactly when `T = ⊤`; at a finite `T`
the choice is upper if and only if `X_T = a` and lower if and only if `X_T = 0`; from time `T`
on, the stopped evidence stays at the chosen boundary; and `D = (lower, 0)` if `z = 0` and
`D = (upper, 0)` if `z = a`. For all `t, h ≥ 0`, `X_{t + h} - X_t` is Gaussian with mean `v h`
and variance `s² h`. -/
structure IsDecisionProcess {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (v a z s : ℝ) (W : ℝ → Ω → ℝ) (D : Ω → (Bool ⊕ Unit) × ℝ≥0∞) : Prop where
  measurable : AEMeasurable D P
  decision_time : ∀ ω, (D ω).2 = decisionTime v a z s W ω
  initial_evidence : ∀ᵐ ω ∂P, freeEvidence v z s W 0 ω = z
  infinite_choice : ∀ᵐ ω ∂P, (D ω).1 = Sum.inr () ↔ (D ω).2 = ⊤
  finite_choice : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (D ω).2 = (t : ℝ≥0∞) →
    ((D ω).1 = Sum.inl true ↔ freeEvidence v z s W t ω = a) ∧
      ((D ω).1 = Sum.inl false ↔ freeEvidence v z s W t ω = 0)
  absorbing : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (D ω).2 ≤ (t : ℝ≥0∞) →
    ((D ω).1 = Sum.inl true → absorbedEvidence v a z s W t ω = a) ∧
      ((D ω).1 = Sum.inl false → absorbedEvidence v a z s W t ω = 0)
  lower_start : z = 0 → ∀ᵐ ω ∂P, D ω = (Sum.inl false, 0)
  upper_start : z = a → ∀ᵐ ω ∂P, D ω = (Sum.inl true, 0)
  increment_law : ∀ t h : ℝ≥0,
    HasLaw (fun ω => freeEvidence v z s W (t + h) ω - freeEvidence v z s W t ω)
      (gaussianReal (v * (h : ℝ)) (s ^ 2 * (h : ℝ)).toNNReal) P

end WantedExt.Biology.TwoBoundaryWienerDiffusionWanted

end

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace WantedExt.Biology.TwoBoundaryWienerDiffusionWanted

-- First exit as a functional of a single path. It is defined even on discontinuous paths.
private noncomputable def exit (a : ℝ) (f : ℝ≥0 → ℝ) : ℝ≥0∞ :=
  hittingAfter (fun t (_ : Unit) => f t) (Ioo 0 a)ᶜ 0 ()

private lemma exit_le {a : ℝ} {f : ℝ≥0 → ℝ} {t : ℝ≥0} (h : f t ∉ Ioo 0 a) : exit a f ≤ t :=
  hittingAfter_le_of_mem (u := fun t (_ : Unit) => f t) (ω := ()) (s := (Ioo 0 a)ᶜ) zero_le h

private lemma before_exit {a : ℝ} {f : ℝ≥0 → ℝ} {t : ℝ≥0} (h : (t : ℝ≥0∞) < exit a f) :
    f t ∈ Ioo 0 a := by
  by_contra hn
  exact h.not_ge (exit_le hn)

private lemma outside_at_exit {a : ℝ} {f : ℝ≥0 → ℝ} (hc : Continuous f) {t : ℝ≥0}
    (ht : exit a f = t) : f t ∉ Ioo 0 a := by
  classical
  change (if ∃ j : ℝ≥0, 0 ≤ j ∧ f j ∈ (Ioo 0 a)ᶜ then
    ((sInf {i : ℝ≥0 | 0 ≤ i ∧ f i ∈ (Ioo 0 a)ᶜ} : ℝ≥0) : ℝ≥0∞) else ⊤) = ↑t at ht
  split_ifs at ht with hex
  · have hclosed : IsClosed {i : ℝ≥0 | 0 ≤ i ∧ f i ∈ (Ioo 0 a)ᶜ} :=
      isClosed_Ici.inter (isOpen_Ioo.isClosed_compl.preimage hc)
    have hmem := hclosed.csInf_mem hex ⟨0, fun _ hi => hi.1⟩
    exact (ENNReal.coe_injective ht) ▸ hmem.2
  · exact (ENNReal.coe_ne_top ht.symm).elim

private lemma boundary_at_exit {a : ℝ} {f : ℝ≥0 → ℝ} (hc : Continuous f) (h₀ : f 0 ∈ Icc 0 a)
    {t : ℝ≥0} (ht : exit a f = t) : f t = 0 ∨ f t = a := by
  have early (u : ℝ≥0) (hu : u < t) : f u ∈ Ioo 0 a :=
    before_exit (by rw [ht]; exact_mod_cast hu)
  have hclosed : f t ∈ Icc 0 a := by
    constructor
    · by_contra! h
      obtain ⟨u, hu, he⟩ := intermediate_value_Icc' (a := (0 : ℝ≥0)) (b := t) zero_le
        hc.continuousOn ⟨h.le, h₀.1⟩
      have hl : u < t := lt_of_le_of_ne hu.2 (fun e => h.ne (e ▸ he))
      exact (early u hl).1.ne' he
    · by_contra! h
      obtain ⟨u, hu, he⟩ := intermediate_value_Icc (a := (0 : ℝ≥0)) (b := t) zero_le
        hc.continuousOn ⟨h₀.2, h.le⟩
      have hl : u < t := lt_of_le_of_ne hu.2 (fun e => h.ne' (e ▸ he))
      exact (early u hl).2.ne he
  have ho := outside_at_exit hc ht
  by_contra! h
  exact ho ⟨lt_of_le_of_ne hclosed.1 h.1.symm, lt_of_le_of_ne hclosed.2 h.2⟩

-- Strict survival beyond t is a compact-open condition, not merely survival at rational times.
-- In particular it detects a path touching a boundary and turning around there.
private lemma exit_measurable (a : ℝ) : Measurable (fun f : C(ℝ≥0, ℝ) => exit a f) := by
  apply measurable_of_Ioi
  intro r
  rcases eq_or_ne r ⊤ with rfl | hr
  · simp
  lift r to ℝ≥0 using hr with t
  have eq : (fun f : C(ℝ≥0, ℝ) => exit a f) ⁻¹' Ioi (t : ℝ≥0∞) =
      {f : C(ℝ≥0, ℝ) | MapsTo (⇑f) (Icc 0 t) (Ioo 0 a)} := by
    ext f
    constructor
    · intro h u hu
      exact before_exit (lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hu.2) h)
    · intro h
      by_contra hle
      change ¬ (t : ℝ≥0∞) < exit a f at hle
      have he : exit a f ≤ t := le_of_not_gt hle
      have hf : exit a f ≠ ⊤ := fun htop => by simp [htop] at he
      let u := (exit a f).toNNReal
      have hu : exit a f = u := (ENNReal.coe_toNNReal hf).symm
      exact outside_at_exit f.continuous hu (h ⟨zero_le, ENNReal.coe_le_coe.mp (hu ▸ he)⟩)
  rw [eq]
  exact (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc isOpen_Ioo).measurableSet

private noncomputable def response (a : ℝ) (f : ℝ≥0 → ℝ) : (Bool ⊕ Unit) × ℝ≥0∞ :=
  (if exit a f = ⊤ then Sum.inr () else
    if f (exit a f).toNNReal = a then Sum.inl true else Sum.inl false, exit a f)

private lemma response_measurable (a : ℝ) : Measurable (fun f : C(ℝ≥0, ℝ) => response a f) := by
  have he := exit_measurable a
  have ev : Measurable (fun p : C(ℝ≥0, ℝ) × ℝ≥0 => p.1 p.2) := Continuous.measurable (by fun_prop)
  have hval := ev.comp (measurable_id.prodMk (ENNReal.measurable_toNNReal.comp he))
  refine Measurable.prodMk (Measurable.ite (measurableSet_eq_fun he measurable_const)
    measurable_const (Measurable.ite ?_ measurable_const measurable_const)) he
  exact measurableSet_eq_fun hval measurable_const

private lemma response_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (a : ℝ)
    (X : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (X t))
    (hc : ∀ᵐ w ∂P, Continuous fun t => X t w) : AEMeasurable (fun w => response a (X · w)) P := by
  classical
  obtain ⟨S, hS, hSm, hs⟩ := hc.exists_measurable_mem
  let path (w : Ω) : C(ℝ≥0, ℝ) := if h : w ∈ S then ⟨fun t => X t w, hs w h⟩ else 0
  have mp : Measurable path := ContinuousMap.measurable_iff_eval.mpr fun t => by
    have eq : (fun w => path w t) = S.indicator (X t) := by
      funext w
      by_cases h : w ∈ S <;> simp [path, h, indicator]
    rw [eq]
    exact (hm t).indicator hSm
  apply ((response_measurable a).comp mp).aemeasurable.congr
  filter_upwards [hS] with w hw
  simp [path, hw]

private lemma choice_finite {a : ℝ} (ha : 0 < a) {f : ℝ≥0 → ℝ} (hc : Continuous f)
    (h₀ : f 0 ∈ Icc 0 a) {t : ℝ≥0} (ht : exit a f = t) :
    ((response a f).1 = Sum.inl true ↔ f t = a) ∧
      ((response a f).1 = Sum.inl false ↔ f t = 0) := by
  obtain hl | hu := boundary_at_exit hc h₀ ht
  · simp [response, ht, hl, ha.ne]
  · simp [response, ht, hu, ha.ne']

private lemma affine_increment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (v z s : ℝ)
    (hs : 0 < s) (W : ℝ → Ω → ℝ) (hW : StatMech.SLE.IsStandardBrownianMotion W P) (t h : ℝ≥0) :
    HasLaw (fun w => freeEvidence v z s W (t + h) w - freeEvidence v z s W t w)
      (gaussianReal (v * (h : ℝ)) (s ^ 2 * (h : ℝ)).toNNReal) P := by
  -- A zero-length observation window has the point mass at zero.
  obtain rfl | _ := eq_or_ne h 0
  · simp only [add_zero, sub_self, NNReal.coe_zero, mul_zero, Real.toNNReal_zero,
      gaussianReal_zero_var]
    exact ⟨measurable_const.aemeasurable, by simp⟩
  let c := s.toNNReal
  have cs : (c : ℝ) = s := Real.coe_toNNReal _ hs.le
  let Z (w : Ω) := W ((t + h : ℝ≥0) : ℝ) w - W (t : ℝ) w
  have hZ : HasLaw Z (gaussianReal 0 h) P := by
    simpa [Z] using hW.increment_law (t : ℝ) ((t + h : ℝ≥0) : ℝ) (by simp)
  let F (x : ℝ) := v * (h : ℝ) + (c : ℝ) * x
  have eq : (fun w => freeEvidence v z s W (t + h) w - freeEvidence v z s W t w) = F ∘ Z := by
    funext w
    simp only [F, Z, Function.comp_apply, freeEvidence, NNReal.coe_add, cs]
    ring
  rw [eq]
  apply HasLaw.comp (X := Z) _ hZ
  refine ⟨by dsimp [F]; fun_prop, ?_⟩
  change (gaussianReal 0 h).map ((fun x => v * (h : ℝ) + x) ∘ (fun x => (c : ℝ) * x)) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add, mul_zero, zero_add]
  congr 1
  apply NNReal.eq
  simp [cs, Real.coe_toNNReal _ (mul_nonneg (sq_nonneg s) h.coe_nonneg)]

private lemma specification {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (v a z s : ℝ)
    (ha : 0 < a) (hz : z ∈ Icc 0 a) (hs : 0 < s) (W : ℝ → Ω → ℝ)
    (hW : StatMech.SLE.IsStandardBrownianMotion W P) :
    IsDecisionProcess P v a z s W (fun w => response a (fun t => freeEvidence v z s W t w)) := by
  let X := freeEvidence v z s W
  have hc : ∀ᵐ w ∂P, Continuous (fun t => X t w) := by
    filter_upwards [hW.continuous_paths] with w hw
    exact (continuous_const.add (continuous_const.mul NNReal.continuous_coe)).add
      (continuous_const.mul (hw.comp NNReal.continuous_coe))
  have start : ∀ᵐ w ∂P, X 0 w = z := hW.start.mono fun w hw => by simp [X, freeEvidence, hw]
  have hm (t : ℝ≥0) : Measurable (X t) :=
    measurable_const.add (measurable_const.mul (hW.measurable _))
  refine ⟨response_ae a X hm hc, fun _ => rfl, start, ?_, ?_, ?_, ?_, ?_,
    affine_increment P v z s hs W hW⟩
  · apply ae_of_all; intro w
    change (response a (X · w)).1 = Sum.inr () ↔ exit a (X · w) = ⊤
    unfold response; split_ifs <;> simp_all
  · filter_upwards [hc, start] with w hw hi
    exact fun _ ht => choice_finite ha hw (hi ▸ hz) ht
  · filter_upwards [hc, start] with w hw hi
    intro t ht
    change exit a (X · w) ≤ t at ht
    have hn : exit a (X · w) ≠ ⊤ := fun htop => by simp [htop] at ht
    let u := (exit a (X · w)).toNNReal
    have hu : exit a (X · w) = u := (ENNReal.coe_toNNReal hn).symm
    have dec := choice_finite ha hw (hi ▸ hz) hu
    have stop : absorbedEvidence v a z s W t w = X u w := by
      change X ((min (t : ℝ≥0∞) (exit a (X · w))).untopA) w = _
      rw [min_eq_right ht, hu]; rfl
    rw [stop]; exact ⟨dec.1.mp, dec.2.mp⟩
  · intro hz₀; filter_upwards [start] with w hw
    have h : X 0 w = 0 := hw.trans hz₀
    have te : exit a (X · w) = 0 := nonpos_iff_eq_zero.mp (exit_le (t := 0) (by simp [h]))
    change response a (X · w) = _
    simp [response, te, h, ha.ne]
  · intro hza; filter_upwards [start] with w hw
    have h : X 0 w = a := hw.trans hza
    have te : exit a (X · w) = 0 := nonpos_iff_eq_zero.mp (exit_le (t := 0) (by simp [h]))
    change response a (X · w) = _
    simp [response, te, h]

/- Notes on the construction; the docstring below stays as in the wanted declaration.

On continuous path space, surviving past a finite time means that a compact time interval is
mapped into the open evidence interval; this is an open condition. The construction uses this
fact for measurability but keeps the actual first exit time on *every* outcome. It does not
include an extra nondecision-time delay or assert a density for the response time. -/
/-- The two-boundary Wiener diffusion decision process with constant real drift `v`,
separation `a > 0`, start `z ∈ [0,a]`, diffusion coefficient `s > 0`, and a standard
Brownian driver. It is the random pair of boundary choice and first exit time of
`X_t = z + v*t + s*W_t`, with evidence stopped at that time. This is also the integrated
form of `dX_t = v dt + s dW_t`, with initial value `z`. Free increments have mean `v*h`
and variance `s²*h`. Boundary starts terminate immediately. Zero drift is allowed;
a time-varying drift is outside this definition.

The probability-measure condition makes the random-pair interpretation explicit.
Measurability and path conclusions are almost sure because the Brownian prerequisite
only requires continuous paths and the initial value almost surely. Choice is undefined
when the exit time is infinite. The noise coefficient is a standard deviation per square
root of unit time: `s = 0.1` and `s = 1` are common conventions, whose parameter values
must be rescaled before comparison; neither convention restricts the positive parameter.

Sources: R. Ratcliff and G. McKoon, "The diffusion decision model: Theory and data for
two-choice decision tasks", Neural Computation 20(4) (2008), 873–922, Section 2 and Figure 1,
https://pmc.ncbi.nlm.nih.gov/articles/PMC2474742/;
R. P. P. P. Grasman, E.-J. Wagenmakers and H. L. J. van der Maas, "On the mean and variance
of response times under the diffusion model with an application to parameter estimation",
Journal of Mathematical Psychology 53(2) (2009), 55–68, Equation (1) and Section 3.1;
D. J. Navarro and I. G. Fuss, "Fast and accurate calculations for first-passage times in
Wiener diffusion models", Journal of Mathematical Psychology 53(4) (2009), 222–230,
Section 1 and footnote 1; R. Ratcliff and F. Tuerlinckx, "Estimating parameters of the
diffusion model: Approaches to dealing with contaminant reaction times and parameter
variability", Psychonomic Bulletin & Review 9(3) (2002), 438–481, "The Diffusion Model". -/
public noncomputable def twoBoundaryWienerDiffusionDecisionProcess
    (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (v a z s : ℝ) (ha : 0 < a) (hz : z ∈ Set.Icc 0 a) (hs : 0 < s)
    (W : ℝ → Ω → ℝ) (hW : StatMech.SLE.IsStandardBrownianMotion W P) :
    {D : Ω → (Bool ⊕ Unit) × ℝ≥0∞ // IsDecisionProcess P v a z s W D} :=
  ⟨fun w => response a (fun t => freeEvidence v z s W t w), specification P v a z s ha hz hs W hW⟩

end WantedExt.Biology.TwoBoundaryWienerDiffusionWanted
