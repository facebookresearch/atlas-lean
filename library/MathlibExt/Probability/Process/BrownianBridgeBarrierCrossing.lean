/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Topology.Algebra.Order.Field

import Mathlib.Basic.Real.Pointwise
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.ProjIcc
import MathlibExt.Probability.Process.BrownianStrongMarkovMapISupEqMapAbs

/-!
# Barrier crossing probability of a Brownian bridge

Let `W` be a standard real Brownian motion (`IsBrownianReal`) whose paths are all continuous.
For `T > 0`, `σ > 0` and `x y : ℝ`, the process
`X t = x + t / T * (y - x) + σ * W t - t / T * (σ * W T)` on `[0, T]` is the Brownian bridge
from `x` to `y` with variance rate `σ ^ 2` built from `W`. For a level `b` above both endpoints
it reaches `b` with probability `exp (-2 (b - x) (b - y) / (σ ^ 2 T))`.

## Main results

* `ProbabilityTheory.IsBrownianReal.bridge_barrier_crossing`: the crossing probability, for the
  non-strict and the strict crossing, the survival probability, the variance rate `σ ^ 2`, the
  boundary cases, the limits as `T → ∞` and `T ↓ 0`, and the probability of reaching a level
  below both endpoints.

## Implementation notes

The bridge is the explicit process built from `W`, as in `IsBrownianReal.exists_brownianBridge`
of `WantedExt`, which identifies its law with the continuous version of the law of `x + W`
given `x + W T`. Write `M = max_{[0, T]} W` and, for `u : ℝ`, `g u` for the probability that the
bridge from `0` to `u` reaches a level `a ≥ 0`. The bridge part `W t - t / T * W T` is a Gaussian
process uncorrelated with, hence independent of, `W T`
(`IsGaussianProcess.indepFun_of_covariance_eq_zero`), so the law of `(M, W T)` is the mixture
`P(a ≤ M, W T ≤ c) = ∫_{u ≤ c} g u dN(0, T)`. The reflection principle
`MathlibExt.Probability.BrownianStrongMarkovWanted.IsBrownianReal.reflection_principle` gives
`P(a ≤ M, W T ≤ c) = P(2a - c ≤ W T)` for `c ≤ a`, the lower tail at `c` of `N(2a, T)`. The two
finite measures on `(-∞, a]` agree on every `(-∞, c]`, so their densities agree almost
everywhere, which gives `g u = exp (-2a(a - u)/T)` for almost every `u ≤ a`. As `g` is monotone
and the formula is continuous, the identity holds for every `u < a`. Suprema over `[0, T]` are
taken over the rational points of `[0, T]` to stay measurable.

## References

* M. Giles, *Module 4: Monte Carlo path simulation*, lecture slides, University of Oxford,
  slides 33 and 34 ("Barrier crossing"), read in the PDF on the author's web page.
* P. V. Shevchenko, "Addressing the bias in Monte Carlo pricing of multi-asset options with
  multiple barriers through discrete sampling", *Journal of Computational Finance* 6(3) (2003),
  1–20, read as arXiv:0904.1157v1, §2.3, equations (10) and (11).
* K. Siegrist, *Random: Probability, Mathematical Statistics, Stochastic Processes*
  (randomservices.org), chapter "Brownian Motion", section "The Brownian Bridge", subsections
  "Definition and Constructions" and "The General Brownian Bridge".
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

-- A countable family of times whose range is dense in `[0, T]`.
private noncomputable def ratPt (T : ℝ≥0) (q : ℚ) : Set.Icc (0 : ℝ≥0) T :=
  Set.projIcc 0 T (zero_le : (0 : ℝ≥0) ≤ T) (Real.toNNReal q)

private theorem denseRange_ratPt (T : ℝ≥0) : DenseRange (ratPt T) := by
  have hsurj : Function.Surjective
      (fun r : ℝ ↦ Set.projIcc (0 : ℝ≥0) T (zero_le : (0 : ℝ≥0) ≤ T) (Real.toNNReal r)) := by
    intro s
    refine ⟨((s : ℝ≥0) : ℝ), ?_⟩
    simp only [Real.toNNReal_coe]
    exact Set.projIcc_val (zero_le : (0 : ℝ≥0) ≤ T) s
  exact hsurj.denseRange.comp Rat.denseRange_cast
    ((continuous_projIcc).comp continuous_real_toNNReal)

-- The supremum over `[0, T]` of a continuous function is its supremum over the rational points.
private theorem ciSup_eq_ciSup_ratPt {T : ℝ≥0} {g : Set.Icc (0 : ℝ≥0) T → ℝ}
    (hg : Continuous g) : ⨆ s, g s = ⨆ q : ℚ, g (ratPt T q) := by
  have hbdd : BddAbove (range g) := (isCompact_range hg).bddAbove
  have hbdd' : BddAbove (range fun q ↦ g (ratPt T q)) :=
    hbdd.mono (range_comp_subset_range _ _)
  have : Nonempty (Set.Icc (0 : ℝ≥0) T) := ⟨⟨0, le_rfl, zero_le⟩⟩
  apply le_antisymm
  · refine ciSup_le fun s ↦ ?_
    have hclosed : IsClosed {s | g s ≤ ⨆ q : ℚ, g (ratPt T q)} :=
      isClosed_le hg continuous_const
    have hsub : range (ratPt T) ⊆ {s | g s ≤ ⨆ q : ℚ, g (ratPt T q)} := by
      rintro _ ⟨q, rfl⟩
      exact le_ciSup hbdd' q
    have hs : s ∈ closure (range (ratPt T)) := by
      rw [(denseRange_ratPt T).closure_range]
      exact mem_univ s
    exact hclosed.closure_subset_iff.mpr hsub hs
  · exact ciSup_le fun q ↦ le_ciSup hbdd _

-- The running maximum on `[0, T]` of the bridge from `0` to `u` built from `W`.
private noncomputable def bridgeSup (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (u : ℝ) (ω : Ω) : ℝ :=
  ⨆ s : Set.Icc (0 : ℝ≥0) T,
    (W s ω - ((s : ℝ≥0) : ℝ) / T * W T ω + ((s : ℝ≥0) : ℝ) / T * u)

omit [MeasurableSpace Ω] in
private theorem continuous_bridge (hcont : ∀ ω, Continuous fun t ↦ W t ω) (T : ℝ≥0) (u : ℝ)
    (ω : Ω) : Continuous fun s : Set.Icc (0 : ℝ≥0) T ↦
      W s ω - ((s : ℝ≥0) : ℝ) / T * W T ω + ((s : ℝ≥0) : ℝ) / T * u := by
  have h1 : Continuous fun s : Set.Icc (0 : ℝ≥0) T ↦ W s ω :=
    (hcont ω).comp continuous_subtype_val
  have h2 : Continuous fun s : Set.Icc (0 : ℝ≥0) T ↦ ((s : ℝ≥0) : ℝ) :=
    NNReal.continuous_coe.comp continuous_subtype_val
  fun_prop

-- For a Brownian motion and `T > 0`, the bridge part of `W` on the rational points of `[0, T]`
-- is independent of `W T`.
private theorem indepFun_bridge (hW : IsBrownianReal W P) {T : ℝ≥0} (hT : 0 < T) :
    IndepFun (fun ω (q : ℚ) ↦ W (ratPt T q) ω - ((ratPt T q : ℝ≥0) : ℝ) / T * W T ω)
      (W T) P := by
  have mW t := hW.aemeasurable t
  have hind := IsGaussianProcess.indepFun_of_covariance_eq_zero (P := P)
    (X := fun (q : ℚ) ω ↦ W (ratPt T q) ω - ((ratPt T q : ℝ≥0) : ℝ) / T * W T ω)
    (Y := fun (_ : Unit) ω ↦ W T ω) ?_ ?_ ?_ ?_
  · exact hind.comp measurable_id (measurable_pi_apply ())
  · apply hW.isGaussianProcess.of_isGaussianProcess
    rintro (q | _)
    · exact ⟨{(ratPt T q : ℝ≥0), T},
        { toFun x := x ⟨ratPt T q, by simp⟩ - ((ratPt T q : ℝ≥0) : ℝ) / T * x ⟨T, by simp⟩
          map_add' x y := by simp only [Pi.add_apply]; ring
          map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring },
        by simp⟩
    · exact ⟨{T},
        { toFun x := x ⟨T, by simp⟩
          map_add' x y := by simp
          map_smul' c x := by simp }, by simp⟩
  · intro q
    exact (mW _).sub ((mW T).const_mul _)
  · intro _
    exact mW T
  · intro q _
    have := hW.isGaussianProcess.isProbabilityMeasure
    have hm t : MemLp (W t) 2 P := (hW.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
    rw [covariance_fun_sub_left (hm _) ((hm T).const_mul _) (hm T),
      covariance_const_mul_left, hW.covariance_eval, hW.covariance_eval,
      min_eq_left (ratPt T q).2.2, min_self]
    have hT' : ((T : ℝ≥0) : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
    field_simp
    ring

-- For continuous paths, the bridge suprema are monotone in the endpoint.
omit [MeasurableSpace Ω] in
private theorem bridgeSup_mono (hcont : ∀ ω, Continuous fun t ↦ W t ω) (T : ℝ≥0) {u u' : ℝ}
    (huu' : u ≤ u') (ω : Ω) : bridgeSup W T u ω ≤ bridgeSup W T u' ω := by
  have : Nonempty (Set.Icc (0 : ℝ≥0) T) := ⟨⟨0, le_rfl, zero_le⟩⟩
  refine ciSup_mono (isCompact_range (continuous_bridge hcont T u' ω)).bddAbove fun s ↦ ?_
  have hs : 0 ≤ ((s : ℝ≥0) : ℝ) / T := div_nonneg s.1.2 T.2
  have := mul_le_mul_of_nonneg_left huu' hs
  linarith

-- For a Brownian motion with continuous paths and `T > 0`, the law of `(max_{[0,T]} W, W T)` is
-- a mixture of the laws of the bridge suprema over the law of `W T`.
private theorem measure_reflection_event_eq_lintegral (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t ↦ W t ω) {T : ℝ≥0} (hT : 0 < T) (a c : ℝ) :
    P {ω | a ≤ ⨆ s : Set.Icc (0 : ℝ≥0) T, W s ω ∧ W T ω ≤ c} =
      ∫⁻ u in Iic c, P {ω | a ≤ bridgeSup W T u ω} ∂(gaussianReal 0 T) := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have mW t := hW.aemeasurable t
  set k : ℚ → ℝ := fun q ↦ ((ratPt T q : ℝ≥0) : ℝ) / T with hk
  set β : Ω → ℚ → ℝ := fun ω q ↦ W (ratPt T q) ω - k q * W T ω with hβdef
  have hβ : AEMeasurable β P :=
    AEMeasurable.of_eval fun q ↦ (mW _).sub ((mW T).const_mul _)
  have hmap : P.map (fun ω ↦ (β ω, W T ω)) = (P.map β).prod (gaussianReal 0 T) := by
    rw [← (hW.hasLaw_eval T).map_eq]
    exact (indepFun_iff_map_prod_eq_prod_map_map hβ (mW T)).mp (indepFun_bridge hW hT)
  set S : ℝ → Set (ℚ → ℝ) := fun u ↦ {f | a ≤ ⨆ q, (f q + k q * u)} with hSdef
  have hSmeas (u : ℝ) : MeasurableSet (S u) :=
    measurableSet_le measurable_const
      (Measurable.iSup fun q ↦ (measurable_pi_apply q).add measurable_const)
  set E : Set ((ℚ → ℝ) × ℝ) := {p | a ≤ ⨆ q, (p.1 q + k q * p.2) ∧ p.2 ≤ c} with hEdef
  have hEmeas : MeasurableSet E := by
    rw [hEdef, Set.ofPred_and]
    refine (measurableSet_le measurable_const (Measurable.iSup fun q ↦ ?_)).inter
      (measurableSet_le measurable_snd measurable_const)
    exact ((measurable_pi_apply q).comp measurable_fst).add (measurable_snd.const_mul _)
  have hsupW (ω : Ω) :
      ⨆ s : Set.Icc (0 : ℝ≥0) T, W s ω = ⨆ q, (β ω q + k q * W T ω) := by
    rw [ciSup_eq_ciSup_ratPt (g := fun s : Set.Icc (0 : ℝ≥0) T ↦ W s ω)
      ((hcont ω).comp continuous_subtype_val)]
    congr 1
    ext q
    simp only [hβdef, sub_add_cancel]
  have hsupB (u : ℝ) (ω : Ω) : bridgeSup W T u ω = ⨆ q, (β ω q + k q * u) := by
    rw [bridgeSup, ciSup_eq_ciSup_ratPt (continuous_bridge hcont T u ω)]
  have hpre : (fun ω ↦ (β ω, W T ω)) ⁻¹' E =
      {ω | a ≤ ⨆ s : Set.Icc (0 : ℝ≥0) T, W s ω ∧ W T ω ≤ c} := by
    ext ω
    simp only [mem_preimage, hEdef, mem_ofPred_eq, hsupW]
  rw [← hpre, ← Measure.map_apply_of_aemeasurable (hβ.prodMk (mW T)) hEmeas, hmap,
    Measure.prod_apply_symm hEmeas, ← lintegral_indicator measurableSet_Iic]
  congr 1
  ext u
  by_cases hu : u ≤ c
  · rw [indicator_of_mem (show u ∈ Iic c from hu)]
    have hsec : (fun f ↦ (f, u)) ⁻¹' E = S u := by
      ext f
      simp [hEdef, hSdef, hu]
    rw [hsec, Measure.map_apply_of_aemeasurable hβ (hSmeas u)]
    congr 1
    ext ω
    simp only [mem_preimage, hSdef, mem_ofPred_eq, hsupB]
  · rw [indicator_of_notMem (show u ∉ Iic c from hu)]
    have hsec : (fun f ↦ (f, u)) ⁻¹' E = ∅ := by
      ext f
      simp [hEdef, hu]
    rw [hsec, measure_empty]

-- For a nonzero variance, the ratio of the Gaussian densities centred at `2a` and at `0`.
private theorem gaussianPDFReal_two_mul (a u : ℝ) {T : ℝ≥0} (hT : T ≠ 0) :
    gaussianPDFReal (2 * a) T u =
      Real.exp (-(2 * a * (a - u)) / T) * gaussianPDFReal 0 T u := by
  simp only [gaussianPDFReal]
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  have hT' : ((T : ℝ≥0) : ℝ) ≠ 0 := by exact_mod_cast hT
  field_simp
  ring

-- The Gaussian upper tail at `2a - c` is the lower tail at `c` of the Gaussian centred at `2a`.
private theorem gaussianReal_Ici_eq (a c : ℝ) (T : ℝ≥0) :
    gaussianReal 0 T (Ici (2 * a - c)) = gaussianReal (2 * a) T (Iic c) := by
  have h : (gaussianReal 0 T).map (fun x ↦ 2 * a + -x) = gaussianReal (2 * a) T := by
    have hcomp : (fun x : ℝ ↦ 2 * a + -x) = (2 * a + ·) ∘ (fun x ↦ -x) := rfl
    rw [hcomp, ← Measure.map_map (measurable_const_add (2 * a)) measurable_neg,
      gaussianReal_map_neg, gaussianReal_map_const_add, neg_zero, zero_add]
  rw [← h, Measure.map_apply (by fun_prop : Measurable fun x : ℝ ↦ 2 * a + -x)
    measurableSet_Iic]
  congr 1
  ext x
  simp only [mem_Ici, mem_preimage, mem_Iic]
  constructor <;> intro hx <;> linarith

-- For a Brownian motion with continuous paths, `T > 0` and `a ≥ 0`, for almost every `u ≤ a` the
-- bridge from `0` to `u` reaches `a` with probability `exp (-2a(a - u)/T)`.
private theorem ae_bridge_crossing (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t ↦ W t ω) {T : ℝ≥0} (hT : 0 < T) {a : ℝ} (ha : 0 ≤ a) :
    ∀ᵐ u ∂(volume.restrict (Iic a)), P {ω | a ≤ bridgeSup W T u ω} =
      ENNReal.ofReal (Real.exp (-(2 * a * (a - u)) / T)) := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hT0 : T ≠ 0 := hT.ne'
  set G : ℝ → ℝ≥0∞ := fun u ↦ P {ω | a ≤ bridgeSup W T u ω} with hGdef
  have hGmono : Monotone G := fun u u' huu' ↦
    measure_mono fun ω (hω : a ≤ bridgeSup W T u ω) ↦ hω.trans (bridgeSup_mono hcont T huu' ω)
  have hGmeas : Measurable G := hGmono.measurable
  have hid (c : ℝ) (hc : c ≤ a) :
      ∫⁻ u in Iic c, gaussianPDF 0 T u * G u = ∫⁻ u in Iic c, gaussianPDF (2 * a) T u := by
    have h1 := measure_reflection_event_eq_lintegral hW hcont hT a c
    rw [MathlibExt.Probability.BrownianStrongMarkovWanted.IsBrownianReal.reflection_principle
      hW hcont hT ha hc] at h1
    have h2 : P {ω | 2 * a - c ≤ W T ω} = gaussianReal 0 T (Ici (2 * a - c)) := by
      rw [← (hW.hasLaw_eval T).map_eq,
        Measure.map_apply_of_aemeasurable (hW.aemeasurable T) measurableSet_Ici]
      rfl
    rw [h2, gaussianReal_Ici_eq, gaussianReal_of_var_ne_zero _ hT0,
      withDensity_apply _ measurableSet_Iic, gaussianReal_of_var_ne_zero _ hT0,
      restrict_withDensity measurableSet_Iic,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hGmeas] at h1
    exact h1.symm
  have hfin : ∫⁻ u, gaussianPDF (2 * a) T u ∂(volume.restrict (Iic a)) ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [lintegral_gaussianPDF_eq_one _ hT0]; exact ENNReal.one_ne_top)
      (setLIntegral_le_lintegral _ _)
  have : IsFiniteMeasure ((volume.restrict (Iic a)).withDensity (gaussianPDF (2 * a) T)) :=
    isFiniteMeasure_withDensity hfin
  have heq : (volume.restrict (Iic a)).withDensity (gaussianPDF (2 * a) T) =
      (volume.restrict (Iic a)).withDensity (fun u ↦ gaussianPDF 0 T u * G u) := by
    refine Measure.ext_of_Iic _ _ fun c ↦ ?_
    rw [withDensity_apply _ measurableSet_Iic, withDensity_apply _ measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, Iic_inter_Iic]
    exact (hid (min c a) (min_le_right c a)).symm
  have hae := (withDensity_eq_iff (measurable_gaussianPDF _ _).aemeasurable
    ((measurable_gaussianPDF _ _).mul hGmeas).aemeasurable hfin).mp heq
  filter_upwards [hae] with u hu
  have hpos : ENNReal.ofReal (gaussianPDFReal 0 T u) ≠ 0 := by
    simpa using gaussianPDFReal_pos 0 T u hT0
  simp only [gaussianPDF_def] at hu
  rw [gaussianPDFReal_two_mul a u hT0, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm] at hu
  exact ((ENNReal.mul_right_inj hpos ENNReal.ofReal_ne_top).mp hu).symm

-- For a Brownian motion with continuous paths, `T > 0`, `a ≥ 0` and `u < a`, the bridge from `0`
-- to `u` on `[0, T]` reaches `a` with probability `exp (-2a(a - u)/T)`.
private theorem bridge_crossing_core (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t ↦ W t ω) {T : ℝ≥0} (hT : 0 < T) {a u : ℝ} (ha : 0 ≤ a)
    (hu : u < a) :
    P {ω | a ≤ bridgeSup W T u ω} = ENNReal.ofReal (Real.exp (-(2 * a * (a - u)) / T)) := by
  set G : ℝ → ℝ≥0∞ := fun u ↦ P {ω | a ≤ bridgeSup W T u ω} with hGdef
  set F : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (Real.exp (-(2 * a * (a - u)) / T)) with hFdef
  have hF : Continuous F := ENNReal.continuous_ofReal.comp (by fun_prop)
  have hGmono : Monotone G := fun u u' huu' ↦
    measure_mono fun ω (hω : a ≤ bridgeSup W T u ω) ↦ hω.trans (bridgeSup_mono hcont T huu' ω)
  have hae := ae_bridge_crossing hW hcont hT ha
  rw [ae_restrict_iff' measurableSet_Iic] at hae
  have hgood (l r : ℝ) (hlr : l < r) (hra : r ≤ a) : ∃ v ∈ Ioo l r, G v = F v := by
    by_contra hne
    push Not at hne
    have hnull : volume (Ioo l r) = 0 := by
      refine measure_mono_null (fun v hv ↦ ?_) (ae_iff.mp hae)
      exact fun h ↦ hne v hv (h (le_of_lt (lt_of_lt_of_le hv.2 hra)))
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hnull
    linarith
  change G u = F u
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.mem_nhds_iff.mp ((isOpen_lt hF continuous_const).mem_nhds hlt)
    obtain ⟨v, hv, hGv⟩ := hgood u (min (u + δ) a) (lt_min (by linarith) hu) (min_le_right _ _)
    have hvball : v ∈ Metric.ball u δ := by
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [hv.1], lt_of_lt_of_le hv.2 (min_le_left _ _)⟩
    have h1 : F v < G u := hball hvball
    have h2 : G u ≤ G v := hGmono hv.1.le
    rw [hGv] at h2
    exact (not_lt.mpr h2) h1
  · by_contra hlt
    push Not at hlt
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.mem_nhds_iff.mp ((isOpen_lt continuous_const hF).mem_nhds hlt)
    obtain ⟨v, hv, hGv⟩ := hgood (u - δ) u (by linarith) hu.le
    have hvball : v ∈ Metric.ball u δ := by
      rw [Real.ball_eq_Ioo]
      exact ⟨hv.1, by linarith [hv.2]⟩
    have h1 : G u < F v := hball hvball
    have h2 : G v ≤ G u := hGmono hv.2.le
    rw [hGv] at h2
    exact (not_lt.mpr h2) h1

-- For a Brownian motion with continuous paths, the bridge suprema are almost everywhere
-- measurable.
private theorem aemeasurable_bridgeSup (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t ↦ W t ω) (T : ℝ≥0) (u : ℝ) :
    AEMeasurable (bridgeSup W T u) P := by
  have mW t := hW.aemeasurable t
  have h : bridgeSup W T u = fun ω ↦ ⨆ q : ℚ, (W (ratPt T q) ω -
      ((ratPt T q : ℝ≥0) : ℝ) / T * W T ω + ((ratPt T q : ℝ≥0) : ℝ) / T * u) := by
    funext ω
    exact ciSup_eq_ciSup_ratPt (continuous_bridge hcont T u ω)
  rw [h]
  exact AEMeasurable.iSup fun q ↦ ((mW _).sub ((mW T).const_mul _)).add aemeasurable_const

-- For continuous paths, `T > 0` and `σ > 0`, the maximum of the bridge from `x` to `y` with
-- variance rate `σ ^ 2`, through `bridgeSup`.
omit [MeasurableSpace Ω] in
private theorem iSup_bridge_eq (hcont : ∀ ω, Continuous fun t ↦ W t ω) {T : ℝ≥0} (hT : 0 < T)
    {σ : ℝ} (hσ : 0 < σ) (x y : ℝ) (ω : Ω) :
    ⨆ t : Set.Icc (0 : ℝ≥0) T, (x + ((t : ℝ≥0) : ℝ) / T * (y - x) + σ * W t ω -
        ((t : ℝ≥0) : ℝ) / T * (σ * W T ω)) =
      x + σ * bridgeSup W T ((y - x) / σ) ω := by
  have : Nonempty (Set.Icc (0 : ℝ≥0) T) := ⟨⟨0, le_rfl, zero_le⟩⟩
  have hbdd : BddAbove (range fun t : Set.Icc (0 : ℝ≥0) T ↦ σ * (W t ω -
      ((t : ℝ≥0) : ℝ) / T * W T ω + ((t : ℝ≥0) : ℝ) / T * ((y - x) / σ))) :=
    (isCompact_range (continuous_const.mul (continuous_bridge hcont T _ ω))).bddAbove
  rw [bridgeSup, Real.mul_iSup_of_nonneg hσ.le]
  have h := (OrderIso.addLeft x).map_ciSup hbdd
  simp only [OrderIso.addLeft_apply] at h
  rw [h]
  congr 1
  ext t
  field_simp
  ring

-- For a Brownian motion with continuous paths, `T > 0`, `σ > 0` and `x, y < b`, the crossing
-- probability of the bridge with variance rate `σ ^ 2`, in `ℝ≥0∞`.
private theorem bridge_crossing_scaled (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t ↦ W t ω) {T : ℝ≥0} (hT : 0 < T) {σ : ℝ} (hσ : 0 < σ)
    {x y b : ℝ} (hx : x < b) (hy : y < b) :
    P {ω | b ≤ ⨆ t : Set.Icc (0 : ℝ≥0) T, (x + ((t : ℝ≥0) : ℝ) / T * (y - x) + σ * W t ω -
        ((t : ℝ≥0) : ℝ) / T * (σ * W T ω))} =
      ENNReal.ofReal (Real.exp (-(2 * (b - x) * (b - y)) / (σ ^ 2 * T))) := by
  have hset : {ω | b ≤ ⨆ t : Set.Icc (0 : ℝ≥0) T, (x + ((t : ℝ≥0) : ℝ) / T * (y - x) +
      σ * W t ω - ((t : ℝ≥0) : ℝ) / T * (σ * W T ω))} =
      {ω | (b - x) / σ ≤ bridgeSup W T ((y - x) / σ) ω} := by
    ext ω
    simp only [mem_ofPred_eq, iSup_bridge_eq hcont hT hσ, div_le_iff₀ hσ]
    constructor <;> intro h <;> linarith
  have ha : 0 ≤ (b - x) / σ := div_nonneg (by linarith) hσ.le
  have hu : (y - x) / σ < (b - x) / σ := div_lt_div_of_pos_right (by linarith) hσ
  rw [hset, bridge_crossing_core hW hcont hT ha hu]
  congr 2
  have hT' : ((T : ℝ≥0) : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  field_simp
  ring

-- For a Brownian motion with continuous paths, `T > 0` and `σ > 0`, the maximum of the bridge is
-- almost everywhere measurable.
private theorem aemeasurable_iSup_bridge (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t ↦ W t ω) {T : ℝ≥0} (hT : 0 < T) {σ : ℝ} (hσ : 0 < σ)
    (x y : ℝ) :
    AEMeasurable (fun ω ↦ ⨆ t : Set.Icc (0 : ℝ≥0) T, (x + ((t : ℝ≥0) : ℝ) / T * (y - x) +
      σ * W t ω - ((t : ℝ≥0) : ℝ) / T * (σ * W T ω))) P := by
  simp only [iSup_bridge_eq hcont hT hσ]
  exact aemeasurable_const.add (aemeasurable_const.mul (aemeasurable_bridgeSup hW hcont T _))

-- For a Brownian motion with continuous paths, `T > 0`, `σ > 0` and `x, y < b`, the strict
-- crossing has the same probability.
private theorem bridge_crossing_strict (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t ↦ W t ω) {T : ℝ≥0} (hT : 0 < T) {σ : ℝ} (hσ : 0 < σ)
    {x y b : ℝ} (hx : x < b) (hy : y < b) :
    P {ω | b < ⨆ t : Set.Icc (0 : ℝ≥0) T, (x + ((t : ℝ≥0) : ℝ) / T * (y - x) + σ * W t ω -
        ((t : ℝ≥0) : ℝ) / T * (σ * W T ω))} =
      ENNReal.ofReal (Real.exp (-(2 * (b - x) * (b - y)) / (σ ^ 2 * T))) := by
  set M : Ω → ℝ := fun ω ↦ ⨆ t : Set.Icc (0 : ℝ≥0) T, (x + ((t : ℝ≥0) : ℝ) / T * (y - x) +
    σ * W t ω - ((t : ℝ≥0) : ℝ) / T * (σ * W T ω)) with hMdef
  set f : ℝ → ℝ≥0∞ := fun b' ↦ ENNReal.ofReal (Real.exp (-(2 * (b' - x) * (b' - y)) /
    (σ ^ 2 * T))) with hfdef
  have hunion : {ω | b < M ω} = ⋃ n : ℕ, {ω | b + 1 / ((n : ℝ) + 1) ≤ M ω} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro h
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
      exact ⟨n, by linarith⟩
    · rintro ⟨n, hn⟩
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
      linarith
  have hmono : Monotone fun n : ℕ ↦ {ω | b + 1 / ((n : ℝ) + 1) ≤ M ω} := by
    intro m n hmn ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := Nat.one_div_le_one_div hmn
    linarith
  have hlim := tendsto_measure_iUnion_atTop (μ := P) hmono
  rw [← hunion] at hlim
  have hterm (n : ℕ) : P {ω | b + 1 / ((n : ℝ) + 1) ≤ M ω} = f (b + 1 / ((n : ℝ) + 1)) := by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
    exact bridge_crossing_scaled hW hcont hT hσ (by linarith) (by linarith)
  have hf : Continuous f := ENNReal.continuous_ofReal.comp (by fun_prop)
  have hseq : Tendsto (fun n : ℕ ↦ b + 1 / ((n : ℝ) + 1)) atTop (𝓝 b) := by
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_nhds_unique hlim ?_
  have : (fun n : ℕ ↦ P {ω | b + 1 / ((n : ℝ) + 1) ≤ M ω}) =
      fun n : ℕ ↦ f (b + 1 / ((n : ℝ) + 1)) := funext hterm
  simpa only [Function.comp_def, this] using (hf.tendsto b).comp hseq

-- For continuous paths, the bridge from `x` to `y` has continuous paths on `[0, T]`.
omit [MeasurableSpace Ω] in
private theorem continuous_bridgeX (hcont : ∀ ω, Continuous fun t ↦ W t ω) (T : ℝ≥0)
    (σ x y : ℝ) (ω : Ω) : Continuous fun t : Set.Icc (0 : ℝ≥0) T ↦
      x + ((t : ℝ≥0) : ℝ) / T * (y - x) + σ * W t ω - ((t : ℝ≥0) : ℝ) / T * (σ * W T ω) := by
  have h1 : Continuous fun s : Set.Icc (0 : ℝ≥0) T ↦ W s ω :=
    (hcont ω).comp continuous_subtype_val
  have h2 : Continuous fun s : Set.Icc (0 : ℝ≥0) T ↦ ((s : ℝ≥0) : ℝ) :=
    NNReal.continuous_coe.comp continuous_subtype_val
  fun_prop

/-- **Barrier crossing probability of a Brownian bridge.** Let $W$ be a standard real Brownian
motion whose paths are all continuous. For $T > 0$, $\sigma > 0$ and $x, y \in \mathbb{R}$, let
$$X_t = x + \tfrac{t}{T}(y - x) + \sigma W_t - \tfrac{t}{T}\,\sigma W_T \qquad (0 \le t \le T),$$
the Brownian bridge from $x$ to $y$ on $[0, T]$ with variance rate $\sigma^2$ built from $W$
(unit variance rate for $\sigma = 1$), and let $\max_{0 \le t \le T} X_t$ and
$\min_{0 \le t \le T} X_t$ be its maximum and minimum. Then:

1. for $\sigma = 1$ and $x, y < b$,
   $P(\max_t X_t \ge b) = P(\max_t X_t > b) = \exp(-2(b - x)(b - y)/T)$,
   $P(\max_t X_t < b) = 1 - \exp(-2(b - x)(b - y)/T)$, and $0 < P(\max_t X_t \ge b) < 1$;
2. for $\sigma > 0$ and $x, y < b$,
   $P(\max_t X_t \ge b) = \exp(-2(b - x)(b - y)/(\sigma^2 T))$;
3. for $\sigma = 1$, if $x \ge b$ or $y \ge b$ then $P(\max_t X_t \ge b) = 1$, and
   $\exp(-2(b - x)(b - y)/T) = 1$ when $x = b$ or $y = b$;
4. for $\sigma = 1$ and fixed $x, y < b$, $P(\max_{0 \le t \le T} X_t \ge b)$ tends to $1$ as
   $T \to \infty$ and to $0$ as $T \downarrow 0$;
5. for $\sigma = 1$ and $a < x$, $a < y$, $P(\min_t X_t \le a) = \exp(-2(x - a)(y - a)/T)$.

Source: M. Giles, *Module 4: Monte Carlo path simulation*, lecture slides, University of
Oxford, read in the PDF on the author's web page: slide 34 ("Barrier crossing") states the
probability of reaching an upper barrier between two observations, and slide 33 that of a lower
barrier, with the volatility as the variance rate. P. V. Shevchenko, "Addressing the bias in
Monte Carlo pricing of multi-asset options with multiple barriers through discrete sampling",
*Journal of Computational Finance* 6(3) (2003), 1–20, read as arXiv:0904.1157v1, §2.3,
equation (10) states the survival probabilities for an upper and a lower barrier, for
log-prices, with the function of equation (11). The bridge is K. Siegrist's construction, there
on $[0, 1]$: *Random: Probability, Mathematical Statistics, Stochastic Processes*
(randomservices.org), chapter "Brownian Motion", section "The Brownian Bridge". Derived here:
the proof, from the reflection principle
`MathlibExt.Probability.BrownianStrongMarkovWanted.IsBrownianReal.reflection_principle` and the
independence of the bridge part $W_t - \frac{t}{T} W_T$ from $W_T$; and the clauses the sources
do not state: the strict crossing $\max_t X_t > b$, the bounds
$0 < P(\max_t X_t \ge b) < 1$, the boundary cases $x \ge b$ or $y \ge b$ with the value of
the formula at $x = b$ or $y = b$, and the limits as $T \to \infty$ and $T \downarrow 0$. -/
theorem IsBrownianReal.bridge_barrier_crossing (hW : IsBrownianReal W P)
    (hcont : ∀ ω, Continuous fun t ↦ W t ω) :
    let X : ℝ≥0 → ℝ → ℝ → ℝ → ℝ≥0 → Ω → ℝ := fun T σ x y t ω ↦
      x + (t : ℝ) / T * (y - x) + σ * W t ω - (t : ℝ) / T * (σ * W T ω)
    let maxX : ℝ≥0 → ℝ → ℝ → ℝ → Ω → ℝ := fun T σ x y ω ↦
      ⨆ t : Set.Icc (0 : ℝ≥0) T, X T σ x y t ω
    let minX : ℝ≥0 → ℝ → ℝ → ℝ → Ω → ℝ := fun T σ x y ω ↦
      ⨅ t : Set.Icc (0 : ℝ≥0) T, X T σ x y t ω
    (∀ T : ℝ≥0, 0 < T → ∀ x y b : ℝ, x < b → y < b →
      P.real {ω | b ≤ maxX T 1 x y ω} = Real.exp (-(2 * (b - x) * (b - y)) / T) ∧
      P.real {ω | b < maxX T 1 x y ω} = Real.exp (-(2 * (b - x) * (b - y)) / T) ∧
      P.real {ω | maxX T 1 x y ω < b} = 1 - Real.exp (-(2 * (b - x) * (b - y)) / T) ∧
      0 < P.real {ω | b ≤ maxX T 1 x y ω} ∧ P.real {ω | b ≤ maxX T 1 x y ω} < 1) ∧
    (∀ T : ℝ≥0, 0 < T → ∀ σ : ℝ, 0 < σ → ∀ x y b : ℝ, x < b → y < b →
      P.real {ω | b ≤ maxX T σ x y ω} =
        Real.exp (-(2 * (b - x) * (b - y)) / (σ ^ 2 * T))) ∧
    (∀ T : ℝ≥0, 0 < T → ∀ x y b : ℝ, b ≤ x ∨ b ≤ y →
      P.real {ω | b ≤ maxX T 1 x y ω} = 1) ∧
    (∀ (T : ℝ≥0) (x y b : ℝ), x = b ∨ y = b →
      Real.exp (-(2 * (b - x) * (b - y)) / T) = 1) ∧
    (∀ x y b : ℝ, x < b → y < b →
      Tendsto (fun T ↦ P.real {ω | b ≤ maxX T 1 x y ω}) atTop (𝓝 1) ∧
      Tendsto (fun T ↦ P.real {ω | b ≤ maxX T 1 x y ω}) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ T : ℝ≥0, 0 < T → ∀ x y a : ℝ, a < x → a < y →
      P.real {ω | minX T 1 x y ω ≤ a} = Real.exp (-(2 * (x - a) * (y - a)) / T)) := by
  intro X maxX minX
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hbase (T : ℝ≥0) (hT : 0 < T) (σ : ℝ) (hσ : 0 < σ) (x y b : ℝ) (hx : x < b)
      (hy : y < b) : P {ω | b ≤ maxX T σ x y ω} =
        ENNReal.ofReal (Real.exp (-(2 * (b - x) * (b - y)) / (σ ^ 2 * T))) :=
    bridge_crossing_scaled hW hcont hT hσ hx hy
  have hunit (T : ℝ≥0) (hT : 0 < T) (x y b : ℝ) (hx : x < b) (hy : y < b) :
      P.real {ω | b ≤ maxX T 1 x y ω} = Real.exp (-(2 * (b - x) * (b - y)) / T) := by
    rw [measureReal_def, hbase T hT 1 one_pos x y b hx hy, one_pow, one_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hnm (T : ℝ≥0) (hT : 0 < T) (σ : ℝ) (hσ : 0 < σ) (x y b : ℝ) :
      NullMeasurableSet {ω | b ≤ maxX T σ x y ω} P :=
    nullMeasurableSet_le aemeasurable_const (aemeasurable_iSup_bridge hW hcont hT hσ x y)
  have hexp_lt (T : ℝ≥0) (hT : 0 < T) (x y b : ℝ) (hx : x < b) (hy : y < b) :
      Real.exp (-(2 * (b - x) * (b - y)) / T) < 1 := by
    rw [Real.exp_lt_one_iff]
    have hc : 0 < 2 * (b - x) * (b - y) := by
      have := sub_pos.mpr hx
      have := sub_pos.mpr hy
      positivity
    have hT' : (0 : ℝ) < T := by exact_mod_cast hT
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hc) hT'
  have hbdd (T : ℝ≥0) (σ x y : ℝ) (ω : Ω) :
      BddAbove (range fun t : Set.Icc (0 : ℝ≥0) T ↦ X T σ x y t ω) :=
    (isCompact_range (continuous_bridgeX hcont T σ x y ω)).bddAbove
  refine ⟨fun T hT x y b hx hy ↦ ?_, fun T hT σ hσ x y b hx hy ↦ ?_,
    fun T hT x y b hxy ↦ ?_, fun T x y b hxy ↦ ?_, fun x y b hx hy ↦ ?_,
    fun T hT x y a hx hy ↦ ?_⟩
  · have he : 0 ≤ Real.exp (-(2 * (b - x) * (b - y)) / T) := (Real.exp_pos _).le
    refine ⟨hunit T hT x y b hx hy, ?_, ?_, ?_, ?_⟩
    · rw [measureReal_def, bridge_crossing_strict hW hcont hT one_pos hx hy, one_pow, one_mul,
        ENNReal.toReal_ofReal he]
    · have hcompl : {ω | maxX T 1 x y ω < b} = {ω | b ≤ maxX T 1 x y ω}ᶜ := by
        ext ω
        simp only [mem_ofPred_eq, mem_compl_iff, not_le]
      rw [hcompl, measureReal_def, prob_compl_eq_one_sub₀ (hnm T hT 1 one_pos x y b),
        hbase T hT 1 one_pos x y b hx hy, one_pow, one_mul,
        ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.mpr (hexp_lt T hT x y b hx hy).le)
          ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.toReal_ofReal he]
    · rw [hunit T hT x y b hx hy]
      exact Real.exp_pos _
    · rw [hunit T hT x y b hx hy]
      exact hexp_lt T hT x y b hx hy
  · rw [measureReal_def, hbase T hT σ hσ x y b hx hy, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  · have hT0 : ((T : ℝ≥0) : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
    rcases hxy with hbx | hby
    · have hae : ∀ᵐ ω ∂P, b ≤ maxX T 1 x y ω := by
        filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω
        refine le_trans ?_ (le_ciSup (hbdd T 1 x y ω) ⟨0, le_rfl, zero_le⟩)
        simp only [X, NNReal.coe_zero, zero_div, zero_mul, add_zero, one_mul, hω, sub_zero]
        exact hbx
      have h1 : P {ω | b ≤ maxX T 1 x y ω} = 1 := by
        rw [← prob_compl_eq_zero_iff₀ (hnm T hT 1 one_pos x y b)]
        exact ae_iff.mp hae
      rw [measureReal_def, h1, ENNReal.toReal_one]
    · have hall (ω : Ω) : b ≤ maxX T 1 x y ω := by
        refine le_trans ?_ (le_ciSup (hbdd T 1 x y ω) ⟨T, zero_le, le_rfl⟩)
        simp only [X, div_self hT0, one_mul]
        linarith
      have huniv : {ω | b ≤ maxX T 1 x y ω} = univ := eq_univ_of_forall hall
      rw [huniv, probReal_univ]
  · rcases hxy with rfl | rfl <;> simp
  · have hc : 0 < 2 * (b - x) * (b - y) := by
      have := sub_pos.mpr hx
      have := sub_pos.mpr hy
      positivity
    constructor
    · have hlim : Tendsto (fun T : ℝ≥0 ↦ Real.exp (-(2 * (b - x) * (b - y)) / T)) atTop
          (𝓝 1) := by
        have h0 : Tendsto (fun T : ℝ≥0 ↦ -(2 * (b - x) * (b - y)) / (T : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.mpr tendsto_id)
        have h1 := (Real.continuous_exp.tendsto 0).comp h0
        rw [Real.exp_zero] at h1
        exact h1
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with T hT
      exact (hunit T hT x y b hx hy).symm
    · have hlim : Tendsto (fun T : ℝ≥0 ↦ Real.exp (-(2 * (b - x) * (b - y)) / T)) (𝓝[>] 0)
          (𝓝 0) := by
        have hcoe : Tendsto (fun T : ℝ≥0 ↦ (T : ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · have := (NNReal.continuous_coe.tendsto 0).mono_left
              (nhdsWithin_le_nhds (s := Ioi (0 : ℝ≥0)))
            simpa using this
          · filter_upwards [self_mem_nhdsWithin] with T hT
            exact NNReal.coe_pos.mpr hT
        have hinv : Tendsto (fun T : ℝ≥0 ↦ 2 * (b - x) * (b - y) * (T : ℝ)⁻¹) (𝓝[>] 0)
            atTop := (tendsto_inv_nhdsGT_zero.comp hcoe).const_mul_atTop hc
        have := Real.tendsto_exp_neg_atTop_nhds_zero.comp hinv
        refine this.congr fun T ↦ ?_
        simp only [Function.comp_apply]
        congr 1
        ring
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
      exact (hunit T hT x y b hx hy).symm
  · have hT0 : ((T : ℝ≥0) : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
    have hneg (ω : Ω) : ⨆ t : Set.Icc (0 : ℝ≥0) T, ((-x) + ((t : ℝ≥0) : ℝ) / T * ((-y) - (-x)) +
        1 * (-W t ω) - ((t : ℝ≥0) : ℝ) / T * (1 * (-W T ω))) = -minX T 1 x y ω := by
      simp only [minX, X]
      conv_rhs => rw [neg_eq_neg_one_mul, Real.mul_iInf_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)]
      congr 1
      ext t
      ring
    have hset : {ω | minX T 1 x y ω ≤ a} = {ω | -a ≤ ⨆ t : Set.Icc (0 : ℝ≥0) T, ((-x) +
        ((t : ℝ≥0) : ℝ) / T * ((-y) - (-x)) + 1 * (-W t ω) -
          ((t : ℝ≥0) : ℝ) / T * (1 * (-W T ω)))} := by
      ext ω
      simp only [mem_ofPred_eq, hneg]
      constructor <;> intro h <;> linarith
    have hWn : IsBrownianReal (fun t ω ↦ -W t ω) P := hW.neg
    have hcn : ∀ ω, Continuous fun t ↦ -W t ω := fun ω ↦ (hcont ω).neg
    rw [hset, measureReal_def,
      bridge_crossing_scaled hWn hcn hT one_pos (by linarith : -x < -a) (by linarith : -y < -a),
      ENNReal.toReal_ofReal (Real.exp_pos _).le]
    congr 1
    field_simp
    ring

end ProbabilityTheory
