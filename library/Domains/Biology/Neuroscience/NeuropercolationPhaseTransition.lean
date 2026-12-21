/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.NeuropercolationMeanField
public import MathlibExt.Probability.MarkovChainConstruction
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Order.Interval.Set.ProjIcc

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import MathlibExt.Probability.Distributions.BinomialMoments
import MathlibExt.Probability.Distributions.PoissonBinomial

/-!
# Phase transition of the finite neuropercolation count process

`WantedExt.Biology.NeuropercolationPhaseTransitionWanted.exists_criticalProbability`
classifies the critical initial density for thresholds up to five. Above and below that
density, the respective probability of absorption at full activity or inactivity tends to
one as the torus grows.
-/

@[expose] public section

namespace WantedExt.Biology.NeuropercolationPhaseTransitionWanted

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology unitInterval

/-- Lattice distance from the origin on the torus with `N²` distinct vertices. -/
def torusDistance (N : ℕ) (v : Fin N × Fin N) : ℕ :=
  min v.1.val (N - v.1.val) + min v.2.val (N - v.2.val)

/-- Long-edge probability at a displacement `v` of the torus: `c / (N d)` clamped to `[0, 1]`
when the torus distance `d` of `v` exceeds `1`, and `0` otherwise. -/
noncomputable def longEdgeProbability (c : ℝ≥0) (N : ℕ) (v : Fin N × Fin N) : I :=
  if 1 < torusDistance N v then
    projIcc 0 1 (by norm_num) ((c : ℝ) / ((N : ℝ) * torusDistance N v))
  else 0

/-- Number of active neighbours in the finite mean-field model: four independent local
activity trials of probability `x`, and independent long-edge activity trials of probability
`p_d x`. The center is excluded here and is conditioned on in `activationProbability`. -/
noncomputable def activeNeighbourLaw (c : ℝ≥0) (N : ℕ) (x : I) : Measure ℕ :=
  (Measure.pi (fun i : Fin 4 ⊕ (Fin N × Fin N) =>
    bernoulliMeasure (1 : ℕ) 0
      (Sum.elim (fun _ => x) (fun v => longEdgeProbability c N v * x) i))).map
    (fun a => ∑ i, a i)

instance activeNeighbourLaw_isProbabilityMeasure (c : ℝ≥0) (N : ℕ) (x : I) :
    IsProbabilityMeasure (activeNeighbourLaw c N x) := by
  unfold activeNeighbourLaw
  infer_instance

/-- Probability that at least `k` vertices of the closed neighbourhood are active when the four
lattice neighbours are independently active with probability `x`, each long-edge neighbour at
displacement `v` is independently present and active with probability `p_v x`, and the center is
active (`f⁺`, equation (5.2) of Janson et al.) or inactive (`f⁻`, equation (5.3)). This is the
mass of `activeNeighbourLaw` on `[k − 1, ∞)` or `[k, ∞)`, with natural subtraction, so threshold
zero gives probability one in both cases. -/
noncomputable def activationProbability (c : ℝ≥0) (N k : ℕ) (active : Bool) (x : I) : I :=
  ⟨(activeNeighbourLaw c N x).real (Ici (k - if active then 1 else 0)),
    measureReal_nonneg, measureReal_le_one⟩

/-- Source equation (5.1): independent binomial updates of the active and inactive centers.
From count `m`, the next count is `Bin(m, f⁺(m/N²)) + Bin(N² − m, f⁻(m/N²))`, taken in
`Fin (N² + 1)` by `Fin.ofNat`. For `N = 0`, density is extended by zero. -/
noncomputable def countTransition (c : ℝ≥0) (N k : ℕ) :
    Kernel (Fin (N ^ 2 + 1)) (Fin (N ^ 2 + 1)) :=
  Kernel.ofFunOfCountable fun m =>
    let x : I := projIcc 0 1 (by norm_num) ((m.val : ℝ) / (N : ℝ) ^ 2)
    ((binomial m.val (activationProbability c N k true x)).prod
      (binomial (N ^ 2 - m.val) (activationProbability c N k false x))).map
      (fun a => Fin.ofNat (N ^ 2 + 1) (a.1 + a.2))

instance countTransition_isMarkovKernel (c : ℝ≥0) (N k : ℕ) :
    IsMarkovKernel (countTransition c N k) := by
  constructor
  intro m
  change IsProbabilityMeasure (Measure.map _ (Measure.prod _ _))
  infer_instance

/-- Canonical count-process path law, with independent Bernoulli initialization of `N²`
vertices at probability `p₀`, hence binomial initial count. -/
noncomputable def meanFieldPathLaw (c : ℝ≥0) (N k : ℕ) (p₀ : I) :
    Measure (ℕ → Fin (N ^ 2 + 1)) :=
  MathlibExt.Probability.MarkovChainConstruction.markovChainMeasure (countTransition c N k)
    ((binomial (N ^ 2) p₀).map (Fin.ofNat (N ^ 2 + 1)))

/-- Count paths equal to `a` from some time on; the time may depend on the sample path and the
population size. -/
def eventuallyAt (N a : ℕ) : Set (ℕ → Fin (N ^ 2 + 1)) :=
  {ω | ∃ t : ℕ, ∀ s : ℕ, t ≤ s → (ω s).val = a}

open Domains.Biology.Neuroscience.NeuropercolationMeanField
open Finset (range sum_congr mul_sum sum_range_succ)

-- Fixed points of the Poisson update

private noncomputable def poissonDeficit (r : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ range 6, ((5 : ℕ).choose i * x ^ i * (1 - x) ^ (5 - i)) *
    ∑ j ∈ range (k - i), (r * x) ^ j / j.factorial

private noncomputable def limitingStep (r : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  1 - Real.exp (-(r * x)) * poissonDeficit r k x

private theorem limitingStep_eq (r : ℝ≥0) (k : ℕ) (x : I) :
    limitingStep r k x = step r k x := by
  rw [step_eq_finite, limitingStep, poissonDeficit, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [mul_left_comm, mul_sum]
  simp only [mul_div_assoc]

private noncomputable def slopePolynomial (k : ℕ) : ℝ → ℝ :=
  match k with
  | 2 => fun z => 20 + 10 * z + z ^ 2
  | 3 => fun z => 30 + 30 * z + 15 * z ^ 2 / 2 + z ^ 3 / 2
  | 4 => fun z => 20 + 40 * z + 20 * z ^ 2 + 10 * z ^ 3 / 3 + z ^ 4 / 6
  | _ => fun z => 5 + 25 * z + 25 * z ^ 2 + 25 * z ^ 3 / 3 + 25 * z ^ 4 / 24 + z ^ 5 / 24

private noncomputable def limitingSlope (r : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  x ^ (k - 1) * (1 - x) ^ (5 - k) * Real.exp (-(r * x)) *
    slopePolynomial k (r * (1 - x))

private theorem differentiable_limitingStep (r : ℝ) (k : ℕ) :
    Differentiable ℝ (limitingStep r k) := by
  unfold limitingStep poissonDeficit
  fun_prop

private theorem hasDerivAt_limitingStep (r : ℝ) {k : ℕ} (hk₂ : 2 ≤ k) (hk₅ : k ≤ 5)
    (x : ℝ) : HasDerivAt (limitingStep r k) (limitingSlope r k x) x := by
  have h := (differentiable_limitingStep r k x).hasDerivAt
  suffices deriv (limitingStep r k) x = limitingSlope r k x by rwa [← this]
  unfold limitingStep poissonDeficit
  interval_cases k <;>
    norm_num [limitingSlope, slopePolynomial, sum_range_succ, Nat.choose] <;>
    simp (disch := fun_prop) [deriv_div_const] <;>
    ring

private theorem slopePolynomial_pos {k : ℕ} (hk₂ : 2 ≤ k) (hk₅ : k ≤ 5)
    {z : ℝ} (hz : 0 ≤ z) : 0 < slopePolynomial k z := by
  interval_cases k <;> simp only [slopePolynomial] <;> positivity

private theorem continuous_limitingSlope (r : ℝ) {k : ℕ} (hk₂ : 2 ≤ k) (hk₅ : k ≤ 5) :
    Continuous (limitingSlope r k) := by
  unfold limitingSlope
  interval_cases k <;> simp only [slopePolynomial] <;> fun_prop

private theorem limitingSlope_zero (r : ℝ) {k : ℕ} (hk₂ : 2 ≤ k) :
    limitingSlope r k 0 = 0 := by
  simp [limitingSlope, zero_pow (by omega : k - 1 ≠ 0)]

private theorem limitingSlope_one (r : ℝ) {k : ℕ} (hk₂ : 2 ≤ k) (hk₅ : k ≤ 5) :
    limitingSlope r k 1 = if k = 5 then 5 * Real.exp (-r) else 0 := by
  interval_cases k <;> norm_num [limitingSlope, slopePolynomial, mul_comm]

private theorem limitingSlope_pos {r : ℝ} (hr : 0 ≤ r) {k : ℕ}
    (hk₂ : 2 ≤ k) (hk₅ : k ≤ 5) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < limitingSlope r k x := by
  have hx₀ := hx.1
  have hx₁ : 0 < 1 - x := sub_pos.mpr hx.2
  have hP := slopePolynomial_pos hk₂ hk₅ (mul_nonneg hr hx₁.le)
  unfold limitingSlope
  positivity

private noncomputable def slopePolynomial' (k : ℕ) : ℝ → ℝ :=
  match k with
  | 2 => fun z => 10 + 2 * z
  | 3 => fun z => 30 + 15 * z + 3 * z ^ 2 / 2
  | 4 => fun z => 40 + 40 * z + 10 * z ^ 2 + 2 * z ^ 3 / 3
  | _ => fun z => 25 + 50 * z + 25 * z ^ 2 + 25 * z ^ 3 / 6 + 5 * z ^ 4 / 24

private noncomputable def slopePolynomial'' (k : ℕ) : ℝ → ℝ :=
  match k with
  | 2 => fun _ => 2
  | 3 => fun z => 15 + 3 * z
  | 4 => fun z => 40 + 20 * z + 2 * z ^ 2
  | _ => fun z => 50 + 50 * z + 25 * z ^ 2 / 2 + 5 * z ^ 3 / 6

private theorem hasDerivAt_slopePolynomial {k : ℕ} (hk₂ : 2 ≤ k) (hk₅ : k ≤ 5) (z : ℝ) :
    HasDerivAt (slopePolynomial k) (slopePolynomial' k z) z := by
  have hd : DifferentiableAt ℝ (slopePolynomial k) z := by
    interval_cases k <;> simp only [slopePolynomial] <;> fun_prop
  convert hd.hasDerivAt using 1
  interval_cases k <;> simp only [slopePolynomial, slopePolynomial'] <;>
    simp (disch := fun_prop) [deriv_div_const] <;> ring

private theorem hasDerivAt_slopePolynomial' {k : ℕ} (hk₂ : 2 ≤ k) (hk₅ : k ≤ 5) (z : ℝ) :
    HasDerivAt (slopePolynomial' k) (slopePolynomial'' k z) z := by
  have hd : DifferentiableAt ℝ (slopePolynomial' k) z := by
    interval_cases k <;> simp only [slopePolynomial'] <;> fun_prop
  convert hd.hasDerivAt using 1
  interval_cases k <;> simp only [slopePolynomial', slopePolynomial''] <;>
    simp (disch := fun_prop) [deriv_div_const] <;> ring

private theorem slopePolynomial_gap {k : ℕ} (hk₂ : 2 ≤ k) (hk₅ : k ≤ 5) {z : ℝ}
    (hz : 0 ≤ z) : 0 ≤ slopePolynomial' k z ^ 2 - slopePolynomial k z * slopePolynomial'' k z := by
  interval_cases k
  · calc
      0 ≤ 60 + 20 * z + 2 * z ^ 2 := by positivity
      _ = _ := by
        simp only [slopePolynomial, slopePolynomial', slopePolynomial'']
        ring
  · calc
      0 ≤ 450 + 360 * z + 225 * z ^ 2 / 2 + 15 * z ^ 3 + 3 * z ^ 4 / 4 := by positivity
      _ = _ := by
        simp only [slopePolynomial, slopePolynomial', slopePolynomial'']
        ring
  · calc
      0 ≤ 800 + 1200 * z + 760 * z ^ 2 + 240 * z ^ 3 + 40 * z ^ 4 +
          10 * z ^ 5 / 3 + z ^ 6 / 9 := by positivity
      _ = _ := by
        simp only [slopePolynomial, slopePolynomial', slopePolynomial'']
        ring
  · calc
      0 ≤ 375 + 1000 * z + 2375 * z ^ 2 / 2 + 725 * z ^ 3 + 250 * z ^ 4 + 50 * z ^ 5 +
          275 * z ^ 6 / 48 + 25 * z ^ 7 / 72 + 5 * z ^ 8 / 576 := by positivity
      _ = _ := by
        simp only [slopePolynomial, slopePolynomial', slopePolynomial'']
        ring

private theorem hasDerivAt_logSlope {r : ℝ} (hr : 0 ≤ r) {k : ℕ}
    (hk₂ : 2 ≤ k) (hk₅ : k ≤ 5) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y => Real.log (limitingSlope r k y))
      ((k - 1 : ℕ) / x - (5 - k : ℕ) / (1 - x) - r -
        r * (slopePolynomial' k (r * (1 - x)) / slopePolynomial k (r * (1 - x)))) x := by
  have hz := ((hasDerivAt_id x).const_sub 1).const_mul r
  have hp := slopePolynomial_pos hk₂ hk₅ (mul_nonneg hr (sub_nonneg.mpr hx.2.le))
  have hP := (hasDerivAt_slopePolynomial hk₂ hk₅ (r * (1 - x))).comp x hz
  have hlog := hP.log (by simpa only [Function.comp_apply, id_eq] using hp.ne')
  have hd := (((Real.hasDerivAt_log hx.1.ne').const_mul ((k - 1 : ℕ) : ℝ)).add
    ((((hasDerivAt_id x).const_sub 1).log
      (sub_pos.mpr hx.2).ne').const_mul ((5 - k : ℕ) : ℝ))).sub
    ((hasDerivAt_id x).const_mul r)
  have heq : (fun y => ((k - 1 : ℕ) : ℝ) * Real.log y +
      ((5 - k : ℕ) : ℝ) * Real.log (1 - y) - r * y +
      Real.log (slopePolynomial k (r * (1 - y)))) =ᶠ[𝓝 x]
      (fun y => Real.log (limitingSlope r k y)) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    have hy₁ : 0 < 1 - y := sub_pos.mpr hy.2
    have hpy := slopePolynomial_pos hk₂ hk₅ (mul_nonneg hr hy₁.le)
    have h₁ := pow_ne_zero (k - 1) hy.1.ne'
    have h₂ := pow_ne_zero (5 - k) hy₁.ne'
    have h₃ := (Real.exp_pos (-(r * y))).ne'
    rw [limitingSlope, Real.log_mul (mul_ne_zero (mul_ne_zero h₁ h₂) h₃) hpy.ne',
      Real.log_mul (mul_ne_zero h₁ h₂) h₃, Real.log_mul h₁ h₂, Real.log_pow, Real.log_pow,
      Real.log_exp]
    ring
  convert (hd.add hlog).congr_of_eventuallyEq heq.symm using 1
  simp only [id_eq, Function.comp_apply]
  ring

private theorem deriv2_logSlope_neg {r : ℝ} (hr : 0 ≤ r) {k : ℕ}
    (hk₂ : 2 ≤ k) (hk₅ : k ≤ 5) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (deriv^[2] (fun y => Real.log (limitingSlope r k y))) x < 0 := by
  let z : ℝ → ℝ := fun y => r * (1 - y)
  have hz : HasDerivAt z (-r) x := by
    simpa [z] using ((hasDerivAt_id x).const_sub 1).const_mul r
  have hp := slopePolynomial_pos hk₂ hk₅ (mul_nonneg hr (sub_nonneg.mpr hx.2.le))
  have hq := ((hasDerivAt_slopePolynomial' hk₂ hk₅ (z x)).comp x hz).div
    ((hasDerivAt_slopePolynomial hk₂ hk₅ (z x)).comp x hz) hp.ne'
  have h₁ := (hasDerivAt_const x (((k - 1 : ℕ) : ℝ))).div (hasDerivAt_id x) hx.1.ne'
  have h₂ := (hasDerivAt_const x (((5 - k : ℕ) : ℝ))).div ((hasDerivAt_id x).const_sub 1)
    (sub_pos.mpr hx.2).ne'
  have heq : deriv (fun y => Real.log (limitingSlope r k y)) =ᶠ[𝓝 x]
      (fun y => (k - 1 : ℕ) / y - (5 - k : ℕ) / (1 - y) - r -
        r * (slopePolynomial' k (z y) / slopePolynomial k (z y))) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact (hasDerivAt_logSlope hr hk₂ hk₅ hy).deriv
  have hneg : -((k - 1 : ℕ) : ℝ) / x ^ 2 < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (by exact_mod_cast (by omega : 0 < k - 1)))
      (pow_pos hx.1 2)
  have hnonpos : -((5 - k : ℕ) : ℝ) / (1 - x) ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (sq_nonneg _)
  have hgap := slopePolynomial_gap hk₂ hk₅ (mul_nonneg hr (sub_nonneg.mpr hx.2.le))
  have hlast : -(r ^ 2) *
      ((slopePolynomial' k (z x) ^ 2 - slopePolynomial k (z x) * slopePolynomial'' k (z x)) /
        slopePolynomial k (z x) ^ 2) ≤ 0 := by
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg r))
      (div_nonneg hgap (sq_nonneg _))
  change deriv (deriv (fun y => Real.log (limitingSlope r k y))) x < 0
  rw [heq.deriv_eq]
  have hd := (((h₁.sub h₂).sub_const r).sub (hq.const_mul r)).deriv
  have hv : deriv (fun y => (k - 1 : ℕ) / y - (5 - k : ℕ) / (1 - y) - r -
      r * (slopePolynomial' k (z y) / slopePolynomial k (z y))) x =
      -((k - 1 : ℕ) : ℝ) / x ^ 2 - ((5 - k : ℕ) : ℝ) / (1 - x) ^ 2 -
      r ^ 2 * ((slopePolynomial' k (z x) ^ 2 - slopePolynomial k (z x) *
        slopePolynomial'' k (z x)) / slopePolynomial k (z x) ^ 2) := by
    calc
      _ = _ := hd
      _ = _ := by
        simp only [id_eq, Function.comp_apply]
        ring
  rw [hv]
  calc
    _ = -((k - 1 : ℕ) : ℝ) / x ^ 2 + (-((5 - k : ℕ) : ℝ) / (1 - x) ^ 2 +
        (-(r ^ 2) * ((slopePolynomial' k (z x) ^ 2 - slopePolynomial k (z x) *
          slopePolynomial'' k (z x)) / slopePolynomial k (z x) ^ 2))) := by ring
    _ < 0 := by
      simpa only [add_zero] using add_lt_add_of_lt_of_le hneg (add_nonpos hnonpos hlast)

private theorem limitingSlope_logConcave (r : ℝ≥0) {k : ℕ} (hk₂ : 2 ≤ k) (hk₅ : k ≤ 5)
    {S : Set ℝ} (hS : Convex ℝ S) (hsub : S ⊆ Ioc 0 1)
    (hpos : ∀ x ∈ S, 0 < limitingSlope r k x) :
    StrictConcaveOn ℝ S (fun x => Real.log (limitingSlope r k x)) := by
  refine strictConcaveOn_of_deriv2_neg hS ?_ ?_
  · exact (Real.continuousOn_log.comp (continuous_limitingSlope r hk₂ hk₅).continuousOn
      fun x hx => (hpos x hx).ne')
  · intro x hx
    apply deriv2_logSlope_neg r.coe_nonneg hk₂ hk₅
    simpa only [interior_Ioc] using interior_mono hsub hx

private theorem limitingStep_mvt (r : ℝ) {k : ℕ} (hk₂ : 2 ≤ k) (hk₅ : k ≤ 5)
    {a b : ℝ} (hab : a < b) :
    ∃ z ∈ Ioo a b, limitingSlope r k z = (limitingStep r k b - limitingStep r k a) / (b - a) := by
  have hd := differentiable_limitingStep r k
  obtain ⟨z, hz, hd'⟩ := exists_deriv_eq_slope (limitingStep r k) hab
    hd.continuous.continuousOn hd.differentiableOn
  exact ⟨z, hz, (hasDerivAt_limitingStep r hk₂ hk₅ z).deriv.symm.trans hd'⟩

private theorem limitingStep_fixed_ends (r : ℝ≥0) {k : ℕ} (hk₂ : 2 ≤ k) (hk₅ : k ≤ 5) :
    limitingStep r k 0 = 0 ∧ limitingStep r k 1 = 1 := by
  constructor
  · exact (limitingStep_eq r k (0 : I)).trans (step_at_zero _ (by omega))
  · exact (limitingStep_eq r k (1 : I)).trans (step_at_one _ hk₅)

private theorem limitingStep_near_zero (r : ℝ≥0) {k : ℕ} (hk₂ : 2 ≤ k) (hk₅ : k ≤ 5) :
    ∃ δ > (0 : ℝ), ∀ x ∈ Ioo 0 δ, limitingStep r k x < x := by
  have hnear : ∀ᶠ x in 𝓝 (0 : ℝ), limitingSlope r k x < 1 :=
    (continuous_limitingSlope r hk₂ hk₅).continuousAt.eventually_lt continuousAt_const
      (by simp [limitingSlope_zero r hk₂])
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨δ, hδ, fun x hx => ?_⟩
  obtain ⟨z, hz, hs⟩ := limitingStep_mvt (r : ℝ) hk₂ hk₅ hx.1
  have h := hb (y := z) (by simpa [Real.dist_eq, abs_of_pos hz.1] using hz.2.trans hx.2)
  rw [hs, (limitingStep_fixed_ends r hk₂ hk₅).1, sub_zero, sub_zero,
    div_lt_iff₀ hx.1, one_mul] at h
  exact h

private theorem limitingStep_near_one (r : ℝ≥0) {k : ℕ} (hk₂ : 2 ≤ k) (hk₅ : k ≤ 5)
    (h₁ : limitingSlope r k 1 < 1) :
    ∃ δ > (0 : ℝ), ∀ x ∈ Ioo (1 - δ) 1, x < limitingStep r k x := by
  have hnear : ∀ᶠ x in 𝓝 (1 : ℝ), limitingSlope r k x < 1 :=
    (continuous_limitingSlope r hk₂ hk₅).continuousAt.eventually_lt continuousAt_const h₁
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨δ, hδ, fun x hx => ?_⟩
  obtain ⟨z, hz, hs⟩ := limitingStep_mvt (r : ℝ) hk₂ hk₅ hx.2
  have h := hb (y := z) (by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hz.2)]
    linarith [hx.1, hz.1])
  rw [hs, (limitingStep_fixed_ends r hk₂ hk₅).2, div_lt_iff₀ (sub_pos.mpr hx.2), one_mul] at h
  linarith

private theorem limitingStep_eq_between {r : ℝ} {k : ℕ} {a b : ℝ} (hab : a < b)
    (ha : limitingStep r k a < a) (hb : b < limitingStep r k b) :
    ∃ x ∈ Ioo a b, limitingStep r k x = x := by
  have hf : Continuous (fun x => limitingStep r k x - x) :=
    (differentiable_limitingStep r k).continuous.sub continuous_id
  have hzero : (0 : ℝ) ∈ Icc (limitingStep r k a - a) (limitingStep r k b - b) :=
    ⟨sub_nonpos.mpr ha.le, sub_nonneg.mpr hb.le⟩
  obtain ⟨x, hx, heq⟩ := intermediate_value_Icc hab.le hf.continuousOn hzero
  exact ⟨x, ⟨hx.1.lt_of_ne (by rintro rfl; linarith), hx.2.lt_of_ne (by rintro rfl; linarith)⟩,
    sub_eq_zero.mp heq⟩

private theorem limitingStep_fixed_unique (r : ℝ≥0) {k : ℕ} (hk₂ : 2 ≤ k) (hk₅ : k ≤ 5)
    {x y : ℝ} (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) (hxy : x < y)
    (hfx : limitingStep r k x = x) (hfy : limitingStep r k y = y) : False := by
  have h := limitingStep_fixed_ends r hk₂ hk₅
  obtain ⟨a, ha, ha'⟩ := limitingStep_mvt (r : ℝ) hk₂ hk₅ hx.1
  obtain ⟨b, hb, hb'⟩ := limitingStep_mvt (r : ℝ) hk₂ hk₅ hxy
  obtain ⟨d, hd, hd'⟩ := limitingStep_mvt (r : ℝ) hk₂ hk₅ hy.2
  rw [h.1, hfx, div_self (sub_ne_zero.mpr hx.1.ne')] at ha'
  rw [hfx, hfy, div_self (sub_ne_zero.mpr hxy.ne')] at hb'
  rw [h.2, hfy, div_self (sub_ne_zero.mpr hy.2.ne')] at hd'
  have had := ha.2.trans (hxy.trans hd.1)
  have hc := limitingSlope_logConcave r hk₂ hk₅ (convex_Ioo (0 : ℝ) 1) Ioo_subset_Ioc_self
    (fun _ hz => limitingSlope_pos r.coe_nonneg hk₂ hk₅ hz)
  have hh := hc.lt_on_openSegment ⟨ha.1, ha.2.trans hx.2⟩ ⟨hy.1.trans hd.1, hd.2⟩
    had.ne (z := b) (by rw [openSegment_eq_Ioo had]; exact ⟨ha.2.trans hb.1, hb.2.trans hd.1⟩)
  simp [ha', hb', hd'] at hh

private theorem limitingStep_no_fixed (r : ℝ≥0) (hr : 1 ≤ limitingSlope r 5 1)
    {x : ℝ} (hx : x ∈ Ioo 0 1) (hfx : limitingStep r 5 x = x) : False := by
  have h := limitingStep_fixed_ends r (k := 5) (by decide) (by decide)
  obtain ⟨a, ha, ha'⟩ := limitingStep_mvt (r : ℝ) (k := 5) (by decide) (by decide) hx.1
  obtain ⟨b, hb, hb'⟩ := limitingStep_mvt (r : ℝ) (k := 5) (by decide) (by decide) hx.2
  rw [h.1, hfx, div_self (sub_ne_zero.mpr hx.1.ne')] at ha'
  rw [h.2, hfx, div_self (sub_ne_zero.mpr hx.2.ne')] at hb'
  have hc := limitingSlope_logConcave r (k := 5) (by decide) (by decide)
    (convex_Ioc (0 : ℝ) 1) (fun _ h => h) fun y hy => by
      rcases hy.2.lt_or_eq with hlt | rfl
      · exact limitingSlope_pos r.coe_nonneg (by decide) (by decide) ⟨hy.1, hlt⟩
      · exact zero_lt_one.trans_le hr
  have ha₁ := ha.2.trans hx.2
  have hh := hc.lt_on_openSegment ⟨ha.1, ha₁.le⟩ ⟨zero_lt_one, le_rfl⟩ ha₁.ne
    (z := b) (by rw [openSegment_eq_Ioo ha₁]; exact ⟨ha.2.trans hb.1, hb.2⟩)
  rw [ha', hb', Real.log_one, min_eq_left (Real.log_nonneg hr)] at hh
  exact (lt_irrefl _ hh)

private theorem limitingStep_threshold (r : ℝ≥0) {k : ℕ} (hk₂ : 2 ≤ k) (hk₅ : k ≤ 5)
    (h₁ : limitingSlope r k 1 < 1) :
    ∃ p ∈ Ioo (0 : ℝ) 1, limitingStep r k p = p ∧
      (∀ x ∈ Ioo 0 p, limitingStep r k x < x) ∧
      (∀ x ∈ Ioo p 1, x < limitingStep r k x) := by
  obtain ⟨δ₀, hδ₀, h₀⟩ := limitingStep_near_zero r hk₂ hk₅
  obtain ⟨δ₁, hδ₁, hu⟩ := limitingStep_near_one r hk₂ hk₅ h₁
  let a := min (1 / 4 : ℝ) (δ₀ / 2)
  let b := 1 - min (1 / 4 : ℝ) (δ₁ / 2)
  have ha₀ : 0 < a := by dsimp [a]; positivity
  have hb₁ : b < 1 := sub_lt_self _ (lt_min (by norm_num) (half_pos hδ₁))
  have ha : limitingStep r k a < a := h₀ a ⟨ha₀, (min_le_right _ _).trans_lt (by linarith)⟩
  have hb : b < limitingStep r k b := hu b ⟨by
    dsimp [b]
    linarith [min_le_right (1 / 4 : ℝ) (δ₁ / 2)], hb₁⟩
  have hab : a < b := by
    dsimp [a, b]
    linarith [min_le_left (1 / 4 : ℝ) (δ₀ / 2), min_le_left (1 / 4 : ℝ) (δ₁ / 2)]
  obtain ⟨p, hp, hfp⟩ := limitingStep_eq_between hab ha hb
  have hp' : p ∈ Ioo (0 : ℝ) 1 := ⟨ha₀.trans hp.1, hp.2.trans hb₁⟩
  refine ⟨p, hp', hfp, ?_, ?_⟩
  · intro x hx
    by_contra! hx'
    have hx₁ : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hp'.2⟩
    rcases hx'.lt_or_eq with hlt | heq
    · let t := min (x / 2) (δ₀ / 2)
      have ht₀ : 0 < t := lt_min (half_pos hx.1) (half_pos hδ₀)
      have htx : t < x := (min_le_left _ _).trans_lt (by linarith [hx.1])
      have ht := h₀ t ⟨ht₀, (min_le_right _ _).trans_lt (by linarith)⟩
      obtain ⟨z, hz, hze⟩ := limitingStep_eq_between htx ht hlt
      exact limitingStep_fixed_unique r hk₂ hk₅
        ⟨ht₀.trans hz.1, hz.2.trans hx₁.2⟩ hp' (hz.2.trans hx.2) hze hfp
    · exact limitingStep_fixed_unique r hk₂ hk₅ hx₁ hp' hx.2 heq.symm hfp
  · intro x hx
    by_contra! hx'
    have hx₀ : x ∈ Ioo (0 : ℝ) 1 := ⟨hp'.1.trans hx.1, hx.2⟩
    rcases hx'.lt_or_eq with hlt | heq
    · let t := 1 - min ((1 - x) / 2) (δ₁ / 2)
      have ht₁ : t < 1 := sub_lt_self _ (lt_min (half_pos (sub_pos.mpr hx.2)) (half_pos hδ₁))
      have hxt : x < t := by
        dsimp [t]
        linarith [min_le_left ((1 - x) / 2) (δ₁ / 2), hx.2]
      have ht := hu t ⟨by
        dsimp [t]
        linarith [min_le_right ((1 - x) / 2) (δ₁ / 2)], ht₁⟩
      obtain ⟨z, hz, hze⟩ := limitingStep_eq_between hxt hlt ht
      exact limitingStep_fixed_unique r hk₂ hk₅ hp'
        ⟨hx₀.1.trans hz.1, hz.2.trans ht₁⟩ (hx.1.trans hz.1) hfp hze
    · exact limitingStep_fixed_unique r hk₂ hk₅ hp' hx₀ hx.1 hfp heq

private theorem limitingStep_subcritical (r : ℝ≥0) (hr : 1 ≤ limitingSlope r 5 1)
    {x : ℝ} (hx : x ∈ Ioo 0 1) : limitingStep r 5 x < x := by
  by_contra! h
  rcases h.lt_or_eq with hlt | heq
  · obtain ⟨δ, hδ, h₀⟩ := limitingStep_near_zero r (k := 5) (by decide) (by decide)
    let a := min (x / 2) (δ / 2)
    have ha₀ : 0 < a := lt_min (half_pos hx.1) (half_pos hδ)
    have hax : a < x := (min_le_left _ _).trans_lt (by linarith [hx.1])
    have ha := h₀ a ⟨ha₀, (min_le_right _ _).trans_lt (by linarith)⟩
    obtain ⟨z, hz, he⟩ := limitingStep_eq_between hax ha hlt
    exact limitingStep_no_fixed r hr ⟨ha₀.trans hz.1, hz.2.trans hx.2⟩ he
  · exact limitingStep_no_fixed r hr hx heq.symm

-- Mean long-edge degree on the torus

private noncomputable def reciprocalLongDistance (d : ℕ) : ℝ :=
  if 1 < d then (d : ℝ)⁻¹ else 0

private theorem reciprocalLongDistance_nonneg (d : ℕ) : 0 ≤ reciprocalLongDistance d := by
  unfold reciprocalLongDistance
  split <;> positivity

private theorem sum_torus_coordinate {N : ℕ} (hN : 0 < N) (f : ℕ → ℝ) :
    ∑ i : Fin N, f (min i.val (N - i.val)) =
      f 0 + (∑ i ∈ range (N / 2), f (i + 1)) +
        ∑ i ∈ range ((N - 1) / 2), f (i + 1) := by
  let m := N / 2
  let l := (N - 1) / 2
  have hsplit : m + 1 + l = N := by dsimp [m, l]; omega
  rw [Fin.sum_univ_eq_sum_range (fun i => f (min i (N - i))) N]
  nth_rw 1 [← hsplit]
  rw [Finset.sum_range_add]
  have hfirst : (∑ i ∈ range (m + 1), f (min i (N - i))) =
      f 0 + ∑ i ∈ range m, f (i + 1) := by
    rw [add_comm (f 0), ← Finset.sum_range_succ' f m]
    apply sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [min_eq_left (by dsimp [m] at hi'; omega)]
  rw [hfirst]
  congr 1
  rw [← Finset.sum_range_reflect (fun i => f (min (m + 1 + i) (N - (m + 1 + i)))) l]
  apply sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  congr 1
  dsimp [l, m] at hi' ⊢
  omega

private theorem sum_torus_coordinate_bounds {N : ℕ} (hN : 0 < N) {f : ℕ → ℝ}
    (hf : ∀ i, 0 ≤ f i) :
    2 * (∑ i ∈ range ((N - 1) / 2), f (i + 1)) ≤
      ∑ i : Fin N, f (min i.val (N - i.val)) ∧
    ∑ i : Fin N, f (min i.val (N - i.val)) ≤ f 0 +
      2 * ∑ i ∈ range (N / 2), f (i + 1) := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun i => f (i + 1)) (Finset.range_mono (by omega : (N - 1) / 2 ≤ N / 2))
      (fun i _ _ => hf (i + 1))
  rw [sum_torus_coordinate hN]
  constructor <;> linarith [hf 0]

private noncomputable def harmonicReal (n : ℕ) : ℝ := harmonic n

private theorem harmonicReal_succ (n : ℕ) :
    harmonicReal (n + 1) = harmonicReal n + ((n : ℝ) + 1)⁻¹ := by
  simp [harmonicReal, harmonic_succ]

private theorem harmonicReal_range (n : ℕ) :
    harmonicReal n = ∑ i ∈ range n, ((i : ℝ) + 1)⁻¹ := by
  induction n with
  | zero => simp [harmonicReal]
  | succ n ih => rw [harmonicReal_succ, ih, sum_range_succ]

private noncomputable def reciprocalSquare (m : ℕ) : ℝ :=
  ∑ i ∈ range m, ∑ j ∈ range m, ((i : ℝ) + j + 2)⁻¹

private theorem reciprocalSquare_formula (m : ℕ) :
    reciprocalSquare m = (2 * (m : ℝ) + 1) *
      (harmonicReal (2 * m) - harmonicReal m) - harmonicReal m := by
  induction m with
  | zero => simp [reciprocalSquare, harmonicReal]
  | succ m ih =>
    have hrow : (∑ j ∈ range m, ((m : ℝ) + j + 2)⁻¹) =
        harmonicReal (2 * m + 1) - harmonicReal (m + 1) := by
      rw [harmonicReal_range (2 * m + 1), harmonicReal_range (m + 1),
        (by omega : 2 * m + 1 = (m + 1) + m), Finset.sum_range_add, add_sub_cancel_left]
      apply sum_congr rfl
      intro j _
      push_cast
      ring
    have hS : reciprocalSquare (m + 1) = reciprocalSquare m +
        2 * (∑ j ∈ range m, ((m : ℝ) + j + 2)⁻¹) + (2 * (m : ℝ) + 2)⁻¹ := by
      unfold reciprocalSquare
      rw [sum_range_succ]
      simp_rw [sum_range_succ (n := m)]
      rw [Finset.sum_add_distrib]
      have he : (∑ j ∈ range m, ((j : ℝ) + m + 2)⁻¹) =
          ∑ j ∈ range m, ((m : ℝ) + j + 2)⁻¹ := by
        simp only [add_comm (↑m : ℝ)]
      rw [he]
      ring
    rw [hS, ih, hrow, (by omega : 2 * (m + 1) = 2 * m + 1 + 1),
      harmonicReal_succ (2 * m + 1), harmonicReal_succ (2 * m), harmonicReal_succ m]
    push_cast
    field_simp
    ring

private theorem reciprocalTorus_bounds {N : ℕ} (hN : 0 < N) :
    4 * reciprocalSquare ((N - 1) / 2) ≤
      ∑ v : Fin N × Fin N, reciprocalLongDistance (torusDistance N v) ∧
    ∑ v : Fin N × Fin N, reciprocalLongDistance (torusDistance N v) ≤
      4 * reciprocalSquare (N / 2) + 4 * harmonicReal (N / 2) := by
  let w := reciprocalLongDistance
  let m := N / 2
  let l := (N - 1) / 2
  let row := fun i => ∑ j : Fin N, w (i + min j.val (N - j.val))
  have hrow i := sum_torus_coordinate_bounds hN
    (f := fun j => w (i + j)) fun j => reciprocalLongDistance_nonneg (i + j)
  have houter := sum_torus_coordinate_bounds hN
    (f := row) fun i => Finset.sum_nonneg fun j _ => reciprocalLongDistance_nonneg _
  have haxis : (∑ i ∈ range m, w (i + 1)) ≤ harmonicReal m := by
    rw [harmonicReal_range]
    apply Finset.sum_le_sum
    intro i _
    change reciprocalLongDistance (i + 1) ≤ _
    unfold reciprocalLongDistance
    split
    · simp only [Nat.cast_add, Nat.cast_one, le_refl]
    · positivity
  have hpair (i j : ℕ) : w (i + 1 + (j + 1)) = ((i : ℝ) + j + 2)⁻¹ := by
    simp only [w, reciprocalLongDistance, ite_eq_left (by omega : 1 < i + 1 + (j + 1))]
    push_cast
    ring
  rw [Fintype.sum_prod_type]
  change 4 * reciprocalSquare l ≤ ∑ i : Fin N, row (min i.val (N - i.val)) ∧
    ∑ i : Fin N, row (min i.val (N - i.val)) ≤
      4 * reciprocalSquare m + 4 * harmonicReal m
  constructor
  · refine le_trans ?_ houter.1
    have h := Finset.sum_le_sum (s := range l) fun i _ => (hrow (i + 1)).1
    simp only [hpair, ← mul_sum] at h
    change 2 * reciprocalSquare l ≤ ∑ i ∈ range l, row (i + 1) at h
    linarith
  · refine le_trans houter.2 ?_
    have hzero : row 0 ≤ 2 * harmonicReal m := by
      have hz := (hrow 0).2
      calc
        row 0 ≤ 2 * (∑ i ∈ range m, w (i + 1)) := by
          have hw : w (0 + 0) = 0 := by norm_num [w, reciprocalLongDistance]
          simpa only [row, zero_add, hw] using hz
        _ ≤ _ := by linarith
    have hh := Finset.sum_le_sum (s := range m) fun i _ => (hrow (i + 1)).2
    simp only [Nat.add_zero, hpair, Finset.sum_add_distrib, ← mul_sum] at hh
    change (∑ i ∈ range m, row (i + 1)) ≤
      (∑ i ∈ range m, w (i + 1)) + 2 * reciprocalSquare m at hh
    linarith

private theorem tendsto_harmonicReal_div :
    Tendsto (fun n : ℕ => harmonicReal n / (n : ℝ)) atTop (𝓝 0) := by
  have he : Tendsto (fun n : ℕ => harmonicReal n - Real.log (n : ℝ)) atTop
      (𝓝 Real.eulerMascheroniConstant) := Real.tendsto_harmonic_sub_log
  have hinv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    have hn : ∀ᶠ x : ℝ in atTop, id x = 0 → Real.log x = 0 :=
      Eventually.of_forall (fun x h => (congrArg Real.log h).trans Real.log_zero)
    exact (Asymptotics.isLittleO_iff_tendsto' hn).mp Real.isLittleO_log_id_atTop
  have h := (he.mul hinv).add (hlog.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  simp only [mul_zero, zero_add] at h
  refine h.congr fun n => ?_
  change (harmonicReal n - Real.log (n : ℝ)) * (n : ℝ)⁻¹ + Real.log (n : ℝ) / n = _
  simp only [div_eq_mul_inv]
  ring

private theorem tendsto_harmonicReal_dyadic :
    Tendsto (fun n : ℕ => harmonicReal (2 * n) - harmonicReal n) atTop (𝓝 (Real.log 2)) := by
  have he : Tendsto (fun n : ℕ => harmonicReal n - Real.log (n : ℝ)) atTop
      (𝓝 Real.eulerMascheroniConstant) := Real.tendsto_harmonic_sub_log
  have h₂ : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2 * n; omega) tendsto_id
  have h := ((he.comp h₂).sub he).add_const (Real.log 2)
  simp only [sub_self, zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  change (harmonicReal (2 * n) - Real.log (↑(2 * n) : ℝ)) -
    (harmonicReal n - Real.log (n : ℝ)) + Real.log 2 = _
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (by exact_mod_cast hn.ne')]
  ring

private theorem tendsto_reciprocalSquare_div (m : ℕ → ℕ)
    (hm : ∀ᶠ n in atTop, 2 * m n ≤ n ∧ n ≤ 2 * m n + 2) :
    Tendsto (fun n : ℕ => reciprocalSquare (m n) / (n : ℝ)) atTop (𝓝 (Real.log 2)) := by
  have hmTop : Tendsto m atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [hm, eventually_ge_atTop (2 * a + 2)] with n hn hna
    omega
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hr : Tendsto (fun n => (2 * (m n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
    apply (by simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.sub hinv :
      Tendsto (fun n : ℕ => 1 - (n : ℝ)⁻¹) atTop (𝓝 1)).squeeze'
      (by simpa using hinv.const_add (1 : ℝ))
    · filter_upwards [hm, eventually_gt_atTop (0 : ℕ)] with n hn hpos
      have hp : 0 < (n : ℝ) := by exact_mod_cast hpos
      have hle : (n : ℝ) ≤ 2 * (m n : ℝ) + 2 := by exact_mod_cast hn.2
      nth_rw 1 [← div_self hp.ne']
      rw [← one_div, ← sub_div, div_le_div_iff_of_pos_right hp]
      linarith
    · filter_upwards [hm, eventually_gt_atTop (0 : ℕ)] with n hn hpos
      have hp : 0 < (n : ℝ) := by exact_mod_cast hpos
      have hle : 2 * (m n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
      nth_rw 2 [← div_self hp.ne']
      rw [← one_div, ← add_div, div_le_div_iff_of_pos_right hp]
      linarith
  have hmRatio : Tendsto (fun n => (m n : ℝ) / (n : ℝ)) atTop (𝓝 (1 / 2)) := by
    have h := (hr.sub hinv).div_const 2
    simp only [sub_zero] at h
    refine h.congr fun n => ?_
    simp only [div_eq_mul_inv]
    ring
  have hh : Tendsto (fun n => harmonicReal (m n) / (n : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_harmonicReal_div.comp hmTop).mul hmRatio
    simp only [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [hmTop.eventually_gt_atTop (0 : ℕ)] with n hn
    have hp : (m n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [Function.comp_apply]
    field_simp
  have h := (hr.mul (tendsto_harmonicReal_dyadic.comp hmTop)).sub hh
  simp only [one_mul, sub_zero] at h
  refine h.congr fun n => ?_
  rw [reciprocalSquare_formula]
  simp only [Function.comp_apply]
  ring

private theorem tendsto_reciprocalTorus :
    Tendsto (fun N => (∑ v : Fin N × Fin N, reciprocalLongDistance (torusDistance N v)) /
      (N : ℝ)) atTop (𝓝 (4 * Real.log 2)) := by
  have hlow := tendsto_reciprocalSquare_div (fun n => (n - 1) / 2) (by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    omega)
  have hhigh := tendsto_reciprocalSquare_div (fun n => n / 2)
    (Eventually.of_forall fun n => by omega)
  have hh : Tendsto (fun n : ℕ => harmonicReal (n / 2) / (n : ℝ)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => n / 2) atTop atTop := by
      refine tendsto_atTop.2 fun a => ?_
      filter_upwards [eventually_ge_atTop (2 * a)] with n hn
      omega
    have h := tendsto_harmonicReal_div.comp ht
    apply squeeze_zero' (Eventually.of_forall fun n => div_nonneg (by
      rw [harmonicReal_range]
      positivity) (Nat.cast_nonneg _)) _ h
    filter_upwards [ht.eventually_gt_atTop (0 : ℕ)] with n hpos
    have hn : (n / 2 : ℕ) ≤ n := by omega
    exact div_le_div_of_nonneg_left (by rw [harmonicReal_range]; positivity)
      (by exact_mod_cast hpos) (by exact_mod_cast hn)
  apply (hlow.const_mul 4).squeeze' (by simpa using (hhigh.const_mul 4).add (hh.const_mul 4))
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (reciprocalTorus_bounds hn).1 (Nat.cast_nonneg _)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (reciprocalTorus_bounds hn).2 (Nat.cast_nonneg _)

private noncomputable def totalLongProbability (c : ℝ≥0) (N : ℕ) : ℝ :=
  ∑ v : Fin N × Fin N, (longEdgeProbability c N v : ℝ)

private theorem longEdgeProbability_le (c : ℝ≥0) {N : ℕ} (hN : 0 < N)
    (v : Fin N × Fin N) : (longEdgeProbability c N v : ℝ) ≤ (c : ℝ) / N := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  unfold longEdgeProbability
  split
  · rename_i hd
    have hd' : (1 : ℝ) ≤ (torusDistance N v : ℝ) := by exact_mod_cast hd.le
    have hnond : 0 ≤ (c : ℝ) / ((N : ℝ) * torusDistance N v) := by positivity
    have hle : (c : ℝ) / ((N : ℝ) * torusDistance N v) ≤ (c : ℝ) / N :=
      div_le_div_of_nonneg_left c.coe_nonneg hN' (by nlinarith)
    change max 0 (min 1 ((c : ℝ) / ((N : ℝ) * torusDistance N v))) ≤ _
    exact max_le (by positivity) ((min_le_right _ _).trans hle)
  · exact div_nonneg c.coe_nonneg hN'.le

private theorem tendsto_totalLongProbability (c : ℝ≥0) :
    Tendsto (totalLongProbability c) atTop (𝓝 (4 * (c : ℝ) * Real.log 2)) := by
  have h := tendsto_reciprocalTorus.const_mul (c : ℝ)
  have hlim : (c : ℝ) * (4 * Real.log 2) = 4 * (c : ℝ) * Real.log 2 := by ring
  rw [hlim] at h
  refine h.congr' ?_
  obtain ⟨M, hM⟩ := exists_nat_gt (c : ℝ)
  filter_upwards [eventually_ge_atTop M, eventually_gt_atTop (0 : ℕ)] with N hMN hN
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hcn : (c : ℝ) ≤ N := hM.le.trans (by exact_mod_cast hMN)
  dsimp [totalLongProbability]
  rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
  apply sum_congr rfl
  intro v _
  unfold reciprocalLongDistance longEdgeProbability
  split
  · rename_i hd
    have hd' : (1 : ℝ) ≤ (torusDistance N v : ℝ) := by exact_mod_cast hd.le
    have hlow : 0 ≤ (c : ℝ) / ((N : ℝ) * torusDistance N v) := by positivity
    have hhigh : (c : ℝ) / ((N : ℝ) * torusDistance N v) ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).2
      nlinarith
    have hproj : (projIcc (0 : ℝ) 1 (by norm_num)
        ((c : ℝ) / ((N : ℝ) * torusDistance N v)) : ℝ) =
        (c : ℝ) / ((N : ℝ) * torusDistance N v) :=
      congrArg Subtype.val (projIcc_of_mem _ ⟨hlow, hhigh⟩)
    rw [hproj]
    simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]
  · simp

-- Poisson approximation of the finite update

private theorem productTail {n : ℕ} {α : Type*} [Fintype α] (e : Fin n ≃ α) (p : α → I)
    (k : ℕ) :
    ((Measure.pi (fun i => bernoulliMeasure (1 : ℕ) 0 (p i))).map
      (fun a => ∑ i, a i)).real (Ici k) =
      poissonBinomialTail (fun i => (p (e i) : ℝ)) k := by
  classical
  let μ := Measure.pi fun i => bernoulliMeasure (1 : ℕ) 0 (p i)
  let X : Fin n → (α → ℕ) → ℕ := fun i a => a (e i)
  have hm (i : Fin n) : Measurable (X i) := measurable_pi_apply _
  have hLaw (i : Fin n) : IsBernoulliRV (X i) μ (p (e i)) :=
    ⟨(p (e i)).2, (hm i).aemeasurable, (measurePreserving_eval _ (e i)).map_eq⟩
  have hind : iIndepFun X μ := by
    have h := iIndepFun_pi (X := fun _ : α => (id : ℕ → ℕ))
      (μ := fun j => bernoulliMeasure (1 : ℕ) 0 (p j)) (fun _ => aemeasurable_id)
    exact h.precomp e.injective
  have h := measure_le_sum_eq_poissonBinomialTail hLaw hind hm k
  rw [measureReal_def, Measure.map_apply (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
    MeasurableSet.of_discrete]
  have he : (fun a : α → ℕ => ∑ i, a i) ⁻¹' Ici k = {a | k ≤ ∑ i, X i a} := by
    ext a
    change k ≤ (∑ i, a i) ↔ k ≤ ∑ i, a (e i)
    rw [e.sum_comp a]
  rw [he]
  exact h

private noncomputable def longParameters (c : ℝ≥0) (N : ℕ) (x : I)
    (i : Fin (Fintype.card (Fin N × Fin N))) : ℝ :=
  (longEdgeProbability c N ((Fintype.equivFin (Fin N × Fin N)).symm i) : ℝ) * (x : ℝ)

private def addLocalTrials {n : ℕ} (p : Fin n → ℝ) (x : ℝ) :
    (l : ℕ) → Fin (n + l) → ℝ
  | 0 => p
  | l + 1 => Fin.cons x (addLocalTrials p x l)

private theorem addLocalTrials_apply {n : ℕ} (p : Fin n → ℝ) (x : ℝ)
    (l : ℕ) (i : Fin (n + l)) :
    addLocalTrials p x l i =
      if h : i.val < l then x else p ⟨i.val - l, by omega⟩ := by
  induction l with
  | zero => simp [addLocalTrials]
  | succ l ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [addLocalTrials]
    · rw [addLocalTrials, Fin.cons_succ, ih]
      have h : j.succ.val < l + 1 ↔ j.val < l := by simp
      by_cases hj : j.val < l
      · rw [dite_eq_left (h.mpr hj), dite_eq_left hj]
      · rw [dite_eq_right (fun hk => hj (h.mp hk)), dite_eq_right hj]
        congr 1
        ext
        simp

private theorem activationProbability_eq_tail (c : ℝ≥0) (N k : ℕ) (act : Bool) (x : I) :
    (activationProbability c N k act x : ℝ) =
      poissonBinomialTail (addLocalTrials (longParameters c N x) x 4)
        (k - if act then 1 else 0) := by
  classical
  let n := Fintype.card (Fin N × Fin N)
  let e : Fin (n + 4) ≃ Fin 4 ⊕ (Fin N × Fin N) :=
    (finCongr (Nat.add_comm n 4)).trans (finSumFinEquiv.symm.trans
      (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin _).symm))
  have hp : (fun i => ((Sum.elim (fun _ => x) (fun v => longEdgeProbability c N v * x)
      (e i) : I) : ℝ)) = addLocalTrials (longParameters c N x) x 4 := by
    funext i
    let e' : Fin (4 + n) ≃ Fin (n + 4) := finCongr (Nat.add_comm 4 n)
    have haux (j : Fin (4 + n)) :
        ((Sum.elim (fun _ => x) (fun v => longEdgeProbability c N v * x)
          ((Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin _).symm)
            (finSumFinEquiv.symm j)) : I) : ℝ) =
          addLocalTrials (longParameters c N x) x 4 (e' j) := by
      refine Fin.addCases ?_ ?_ j
      · intro a
        have ha : (e' (Fin.castAdd n a)).val < 4 := a.isLt
        rw [finSumFinEquiv_symm_apply_castAdd, addLocalTrials_apply, dite_eq_left ha]
        rfl
      · intro b
        have hb : ¬ (e' (Fin.natAdd 4 b)).val < 4 := by
          change ¬ 4 + b.val < 4
          omega
        rw [finSumFinEquiv_symm_apply_natAdd, addLocalTrials_apply, dite_eq_right hb]
        have heq : (⟨(e' (Fin.natAdd 4 b)).val - 4, by
            have := b.isLt
            change 4 + b.val - 4 < n
            omega⟩ : Fin n) = b := by
          ext
          change 4 + b.val - 4 = _
          omega
        change (longEdgeProbability c N ((Fintype.equivFin _).symm b) : ℝ) * (x : ℝ) =
          longParameters c N x _
        rw [heq]
        rfl
    exact haux ((finCongr (Nat.add_comm n 4)) i)
  change ((Measure.pi (fun i => bernoulliMeasure (1 : ℕ) 0
      (Sum.elim (fun _ => x) (fun v => longEdgeProbability c N v * x) i))).map
        (fun a => ∑ i, a i)).real _ = _
  rw [productTail e, hp]

private noncomputable def finiteStep (c : ℝ≥0) (N k : ℕ) (x : I) : ℝ :=
  (x : ℝ) * (activationProbability c N k true x : ℝ) +
    (1 - (x : ℝ)) * (activationProbability c N k false x : ℝ)

private theorem finiteStep_eq_tail (c : ℝ≥0) (N k : ℕ) (x : I) :
    finiteStep c N k x = poissonBinomialTail (addLocalTrials (longParameters c N x) x 5) k := by
  rw [finiteStep, activationProbability_eq_tail, activationProbability_eq_tail]
  cases k with
  | zero =>
    simp only [Nat.zero_sub, Bool.false_eq_true, ite_false, ite_true, addLocalTrials]
    simp only [poissonBinomialTail, ← Nat.range_succ_eq_Icc_zero, sum_poissonBinomialPMF]
    ring
  | succ k =>
    let q := addLocalTrials (longParameters c N x) x 4
    change (x : ℝ) * poissonBinomialTail q (k + 1 - 1) +
      (1 - (x : ℝ)) * poissonBinomialTail q (k + 1 - 0) =
      poissonBinomialTail (Fin.cons (x : ℝ) q) (k + 1)
    rw [Nat.add_sub_cancel, Nat.sub_zero, poissonBinomialTail_cons_succ,
      poissonBinomialTail_eq_add q k]
    ring

private noncomputable def lowerTail {n : ℕ} (q : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range k, poissonBinomialPMF q j

private theorem lowerTail_add_upper {n : ℕ} (q : Fin n → ℝ) (k : ℕ) :
    lowerTail q k + poissonBinomialTail q k = 1 := by
  induction k with
  | zero => simp [lowerTail, poissonBinomialTail, ← Nat.range_succ_eq_Icc_zero,
      sum_poissonBinomialPMF]
  | succ k ih =>
    rw [lowerTail, sum_range_succ, add_assoc,
      ← poissonBinomialTail_eq_add q k]
    exact ih

private theorem lowerTail_cons {n : ℕ} (q : Fin n → ℝ) (x : ℝ) (k : ℕ) :
    lowerTail (Fin.cons x q) k = (1 - x) * lowerTail q k + x * lowerTail q (k - 1) := by
  cases k with
  | zero => simp [lowerTail]
  | succ k =>
    have h₁ := lowerTail_add_upper (Fin.cons x q) (k + 1)
    have h₂ := lowerTail_add_upper q (k + 1)
    have h₃ := lowerTail_add_upper q k
    rw [poissonBinomialTail_cons_succ] at h₁
    rw [poissonBinomialTail_eq_add q k] at h₃
    simp only [Nat.add_sub_cancel]
    linear_combination h₁ - (1 - x) * h₂ - x * h₃

private theorem lowerTail_zero {n : ℕ} (q : Fin n → ℝ) : lowerTail q 0 = 0 :=
  Finset.sum_empty

private theorem lowerTail_five {n : ℕ} (q : Fin n → ℝ) (x : ℝ) {k : ℕ} (hk : k ≤ 5) :
    lowerTail (addLocalTrials q x 5) k =
      ∑ i ∈ range 6, (5 : ℕ).choose i * x ^ i * (1 - x) ^ (5 - i) * lowerTail q (k - i) := by
  interval_cases k <;>
    simp only [addLocalTrials, lowerTail_cons, lowerTail_zero, sum_range_succ,
      Finset.range_zero, Finset.sum_empty] <;>
    norm_num [Nat.choose, lowerTail_zero] <;>
    ring

private theorem longParameters_mem (c : ℝ≥0) (N : ℕ) (x : I)
    (i : Fin (Fintype.card (Fin N × Fin N))) : longParameters c N x i ∈ Icc 0 1 := by
  let v := (Fintype.equivFin (Fin N × Fin N)).symm i
  change (longEdgeProbability c N v : ℝ) * (x : ℝ) ∈ Icc 0 1
  exact ⟨mul_nonneg (longEdgeProbability c N v).2.1 x.2.1,
    (mul_le_of_le_one_left x.2.1 (longEdgeProbability c N v).2.2).trans x.2.2⟩

private theorem sum_longParameters (c : ℝ≥0) (N : ℕ) (x : I) :
    ∑ i, longParameters c N x i = totalLongProbability c N * (x : ℝ) := by
  rw [totalLongProbability, Finset.sum_mul]
  exact (Fintype.equivFin (Fin N × Fin N)).symm.sum_comp
    (fun v => (longEdgeProbability c N v : ℝ) * (x : ℝ))

private theorem sq_longParameters_bound (c : ℝ≥0) {N : ℕ} (hn : 0 < N) (x : I) :
    ∑ i, longParameters c N x i ^ 2 ≤ (c : ℝ) / N * totalLongProbability c N := by
  calc
    _ ≤ ∑ i, (c : ℝ) / N * longParameters c N x i := by
      apply Finset.sum_le_sum
      intro i _
      have hp : longParameters c N x i ≤ (c : ℝ) / N := by
        unfold longParameters
        refine (mul_le_of_le_one_right (longEdgeProbability c N _).2.1 x.2.2).trans ?_
        exact longEdgeProbability_le c hn _
      rw [sq]
      exact mul_le_mul_of_nonneg_right hp (longParameters_mem c N x i).1
    _ = (c : ℝ) / N * (totalLongProbability c N * (x : ℝ)) := by
      rw [← mul_sum, sum_longParameters]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (Finset.sum_nonneg (fun v _ => (longEdgeProbability c N v).2.1))
        x.2.2) (by positivity)

private theorem tendsto_longPMF {β : Type*} {l : Filter β} {N : β → ℕ} {x : β → I}
    (hN : Tendsto N l atTop) {a : I} (hx : Tendsto x l (𝓝 a)) (c r : ℝ≥0)
    (hr : (r : ℝ) = 4 * (c : ℝ) * Real.log 2) (j : ℕ) :
    Tendsto (fun b => poissonBinomialPMF (longParameters c (N b) (x b)) j) l
      (𝓝 (Real.exp (-(r * (a : ℝ))) * (r * (a : ℝ)) ^ j / j.factorial)) := by
  have ht : Tendsto (fun n => totalLongProbability c n) atTop (𝓝 (r : ℝ)) := by
    rw [hr]
    exact tendsto_totalLongProbability c
  have hμ : Tendsto (fun b => ∑ i, longParameters c (N b) (x b) i) l
      (𝓝 ((r : ℝ) * (a : ℝ))) := by
    simpa only [sum_longParameters, Function.comp_apply] using (ht.comp hN).mul
      (continuous_subtype_val.continuousAt.tendsto.comp hx)
  let P : β → ℝ := fun b =>
    let μ := ∑ i, longParameters c (N b) (x b) i
    Real.exp (-μ) * μ ^ j / j.factorial
  have hP : Tendsto P l (𝓝 (Real.exp (-(r * (a : ℝ))) * (r * (a : ℝ)) ^ j / j.factorial)) :=
    ((Real.continuous_exp.continuousAt.tendsto.comp hμ.neg).mul (hμ.pow j)).div_const _
  have hinv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hB : Tendsto (fun n => 2 * ((c : ℝ) / n * totalLongProbability c n)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, zero_mul, Function.comp_apply] using
      ((hinv.const_mul (c : ℝ)).mul ht).const_mul 2
  have herror (n : ℕ) (p : I) (hn : 0 < n) :
      |poissonBinomialPMF (longParameters c n p) j -
        (Real.exp (-∑ i, longParameters c n p i) * (∑ i, longParameters c n p i) ^ j /
          j.factorial)| ≤ 2 * ((c : ℝ) / n * totalLongProbability c n) := by
    let A := fun t : ℕ => |poissonBinomialPMF (longParameters c n p) t -
      (Real.exp (-∑ i, longParameters c n p i) * (∑ i, longParameters c n p i) ^ t /
        t.factorial)|
    refine (Finset.single_le_sum (f := A) (fun i _ => abs_nonneg _) (Finset.mem_range.mpr
      (Nat.lt_succ_self j))).trans ?_
    exact (sum_range_abs_poissonBinomialPMF_sub_poisson_le (longParameters_mem c n p)
      (j + 1)).trans (mul_le_mul_of_nonneg_left (sq_longParameters_bound c hn p) (by norm_num))
  have hminus := hP.sub (hB.comp hN)
  have hplus := hP.add (hB.comp hN)
  rw [sub_zero] at hminus
  rw [add_zero] at hplus
  apply hminus.squeeze' hplus
  · filter_upwards [hN.eventually_gt_atTop (0 : ℕ)] with b hb
    have h := (abs_le.mp (herror (N b) (x b) hb)).1
    dsimp [P]
    linarith
  · filter_upwards [hN.eventually_gt_atTop (0 : ℕ)] with b hb
    have h := (abs_le.mp (herror (N b) (x b) hb)).2
    dsimp [P]
    linarith

private theorem tendsto_finiteStep {β : Type*} {l : Filter β} {N : β → ℕ} {x : β → I}
    (hN : Tendsto N l atTop) {a : I} (hx : Tendsto x l (𝓝 a)) (c r : ℝ≥0)
    (hr : (r : ℝ) = 4 * (c : ℝ) * Real.log 2) {k : ℕ} (hk : k ≤ 5) :
    Tendsto (fun b => finiteStep c (N b) k (x b)) l (𝓝 (step r k a)) := by
  have h (b : β) : finiteStep c (N b) k (x b) =
      1 - ∑ i ∈ range 6, (5 : ℕ).choose i * (x b : ℝ) ^ i * (1 - (x b : ℝ)) ^ (5 - i) *
        lowerTail (longParameters c (N b) (x b)) (k - i) := by
    rw [finiteStep_eq_tail, ← lowerTail_five _ _ hk]
    linarith [lowerTail_add_upper (addLocalTrials (longParameters c (N b) (x b)) (x b) 5) k]
  simp only [h, step_eq_finite]
  have hx' : Tendsto (fun b => (x b : ℝ)) l (𝓝 (a : ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hx
  apply Tendsto.const_sub
  refine tendsto_finsetSum _ fun i _ => ?_
  apply Tendsto.mul
  · exact ((hx'.pow i).const_mul _).mul ((hx'.const_sub 1).pow (5 - i))
  · exact tendsto_finsetSum _ fun j _ => tendsto_longPMF hN hx c r hr j

-- Finite update bounds near the absorbing states

private theorem addLocalTrials_mem {n : ℕ} {q : Fin n → ℝ} (hq : ∀ i, q i ∈ Icc 0 1)
    {x : ℝ} (hx : x ∈ Icc 0 1) (l : ℕ) (i : Fin (n + l)) :
    addLocalTrials q x l i ∈ Icc 0 1 := by
  rw [addLocalTrials_apply]
  split
  · exact hx
  · exact hq _

private theorem sum_addLocalTrials {n : ℕ} (q : Fin n → ℝ) (x : ℝ) (l : ℕ) :
    ∑ i, addLocalTrials q x l i = ∑ i, q i + (l : ℝ) * x := by
  induction l with
  | zero => simp [addLocalTrials]
  | succ l ih =>
    have he : (∑ i : Fin (n + l + 1), Fin.cons x (addLocalTrials q x l) i) =
        x + ∑ i : Fin (n + l), addLocalTrials q x l i := by
      simpa only [Fin.cons_zero, Fin.cons_succ] using Fin.sum_univ_succ
        (fun i : Fin (n + l + 1) => Fin.cons x (addLocalTrials q x l) i)
    calc
      _ = x + ∑ i : Fin (n + l), addLocalTrials q x l i := he
      _ = _ := by
        rw [ih, Nat.cast_succ]
        ring

private theorem poissonBinomialTail_antitone {n : ℕ} {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Icc 0 1) : Antitone (poissonBinomialTail p) := by
  intro a b hab
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left hab)
    (fun j _ _ => poissonBinomialPMF_nonneg hp j)

private theorem poissonBinomialTail_small {n : ℕ} {q : Fin n → ℝ}
    (hq : ∀ i, q i ∈ Icc 0 1) :
    poissonBinomialTail q 1 ≤ ∑ i, q i ∧ poissonBinomialTail q 2 ≤ (∑ i, q i) ^ 2 := by
  induction n with
  | zero => simp [poissonBinomialTail]
  | succ n ih =>
    let q' : Fin n → ℝ := fun i => q i.succ
    have hp' : ∀ i, q' i ∈ Icc 0 1 := fun i => hq i.succ
    have he : Fin.cons (q 0) q' = q := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    rw [← he, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have h₀ := lowerTail_add_upper q' 0
    rw [lowerTail_zero, zero_add, poissonBinomialTail_eq_add] at h₀
    have h₁ := poissonBinomialPMF_nonneg hp' 1
    have h₂ : poissonBinomialPMF q' 1 ≤ poissonBinomialTail q' 1 := by
      rw [poissonBinomialTail_eq_add]
      apply le_add_of_nonneg_right
      exact Finset.sum_nonneg fun j _ => poissonBinomialPMF_nonneg hp' j
    have h₃ : 0 ≤ ∑ i, q' i := Finset.sum_nonneg fun i _ => (hp' i).1
    have hq₀ := (hq 0).1
    obtain ⟨h₄, h₅⟩ := ih hp'
    constructor
    · rw [poissonBinomialTail_cons_succ _ _ 0]
      have hq₀' : poissonBinomialPMF q' 0 ≤ 1 := by
        have ht : 0 ≤ poissonBinomialTail q' 1 :=
          Finset.sum_nonneg fun j _ => poissonBinomialPMF_nonneg hp' j
        linarith
      nlinarith [mul_le_mul_of_nonneg_left hq₀' hq₀]
    · rw [poissonBinomialTail_cons_succ _ _ 1]
      nlinarith [mul_le_mul_of_nonneg_left (h₂.trans h₄) hq₀, mul_nonneg hq₀ h₃,
        sq_nonneg (q 0)]

private theorem lowerTail_mem {n : ℕ} {q : Fin n → ℝ}
    (hq : ∀ i, q i ∈ Icc 0 1) (k : ℕ) :
    lowerTail q k ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact Finset.sum_nonneg fun j _ => poissonBinomialPMF_nonneg hq j
  · have h : 0 ≤ poissonBinomialTail q k :=
      Finset.sum_nonneg fun j _ => poissonBinomialPMF_nonneg hq j
    linarith [lowerTail_add_upper q k]

private theorem poissonBinomialPMF_zero_bound {n : ℕ} {q : Fin n → ℝ}
    (hq : ∀ i, q i ∈ Icc 0 1) :
    poissonBinomialPMF q 0 ≤ Real.exp (-∑ i, q i) := by
  induction n with
  | zero => simp [poissonBinomialPMF]
  | succ n ih =>
    let q' : Fin n → ℝ := fun i => q i.succ
    have hp' : ∀ i, q' i ∈ Icc 0 1 := fun i => hq i.succ
    have he : Fin.cons (q 0) q' = q := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    rw [← he, poissonBinomialPMF_cons_zero, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, neg_add, Real.exp_add]
    exact mul_le_mul (by linarith [Real.add_one_le_exp (-(q 0))]) (ih hp')
      (poissonBinomialPMF_nonneg hp' 0) (Real.exp_nonneg _)

private theorem finiteStep_near_zero_bound (c : ℝ≥0) (N : ℕ) {k : ℕ}
    (hk : 2 ≤ k) (x : I) :
    finiteStep c N k x ≤ (totalLongProbability c N + 5) ^ 2 * (x : ℝ) ^ 2 := by
  let p := addLocalTrials (longParameters c N x) x 5
  have hp : ∀ i, p i ∈ Icc 0 1 := addLocalTrials_mem (longParameters_mem c N x) x.2 5
  calc
    _ = poissonBinomialTail p k := finiteStep_eq_tail c N k x
    _ ≤ poissonBinomialTail p 2 := poissonBinomialTail_antitone hp hk
    _ ≤ (∑ i, p i) ^ 2 := (poissonBinomialTail_small hp).2
    _ = _ := by
      dsimp only [p]
      rw [sum_addLocalTrials, sum_longParameters]
      push_cast
      ring

private theorem finiteStep_near_one_bound (c : ℝ≥0) (N : ℕ) {k : ℕ}
    (hk : k ≤ 5) (x : I) :
    1 - finiteStep c N k x ≤ 26 * (1 - (x : ℝ)) ^ 2 +
      if k = 5 then 5 * (1 - (x : ℝ)) * Real.exp (-(totalLongProbability c N * (x : ℝ)))
      else 0 := by
  let q := longParameters c N x
  let b : ℕ → ℝ := fun i => (5 : ℕ).choose i * (x : ℝ) ^ i * (1 - (x : ℝ)) ^ (5 - i)
  have hx₀ := x.2.1
  have hx₁ := x.2.2
  have he₀ : 0 ≤ 1 - (x : ℝ) := sub_nonneg.mpr hx₁
  have he₁ : 1 - (x : ℝ) ≤ 1 := sub_le_self _ hx₀
  have hb (i : ℕ) (hi : i ∈ range 4) :
      b i * lowerTail q (k - i) ≤ (5 : ℕ).choose i * (1 - (x : ℝ)) ^ 2 := by
    have hpow : (1 - (x : ℝ)) ^ (5 - i) ≤ (1 - (x : ℝ)) ^ 2 :=
      pow_le_pow_of_le_one he₀ he₁ (by have := Finset.mem_range.mp hi; omega)
    have hpowx : (x : ℝ) ^ i ≤ 1 := pow_le_one₀ hx₀ hx₁
    have htail := lowerTail_mem (longParameters_mem c N x) (k - i)
    have hmul : (x : ℝ) ^ i * lowerTail q (k - i) ≤ 1 :=
      (mul_le_of_le_one_left htail.1 hpowx).trans htail.2
    calc
      _ = (5 : ℕ).choose i * ((x : ℝ) ^ i * lowerTail q (k - i)) *
          (1 - (x : ℝ)) ^ (5 - i) := by dsimp [b]; ring
      _ ≤ (5 : ℕ).choose i * 1 * (1 - (x : ℝ)) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _)) hpow
          (pow_nonneg he₀ _) (by positivity)
      _ = _ := by rw [mul_one]
  have hs : (∑ i ∈ range 4, b i * lowerTail q (k - i)) ≤ 26 * (1 - (x : ℝ)) ^ 2 := by
    refine (Finset.sum_le_sum hb).trans_eq ?_
    rw [← Finset.sum_mul]
    congr 1
    norm_num [sum_range_succ, Nat.choose]
  have hdef : 1 - finiteStep c N k x = ∑ i ∈ range 6, b i * lowerTail q (k - i) := by
    rw [finiteStep_eq_tail]
    have ht := lowerTail_add_upper (addLocalTrials q x 5) k
    rw [lowerTail_five q x hk] at ht
    linarith
  rw [hdef, sum_range_succ _ 5, sum_range_succ _ 4,
    (by omega : k - 5 = 0), lowerTail_zero, mul_zero, add_zero]
  by_cases h₅ : k = 5
  · subst k
    simp only [ite_true]
    have h₀ := poissonBinomialPMF_zero_bound (longParameters_mem c N x)
    rw [sum_longParameters] at h₀
    have hL : lowerTail q (5 - 4) = poissonBinomialPMF q 0 := by
      simp [lowerTail]
    rw [hL]
    have hB : b 4 ≤ 5 * (1 - (x : ℝ)) := by
      norm_num [b, Nat.choose]
      simpa only [mul_one, mul_assoc] using
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_one₀ hx₀ hx₁ (n := 4)) (by norm_num : (0 : ℝ) ≤ 5))
          he₀
    exact add_le_add hs (mul_le_mul hB h₀
      (poissonBinomialPMF_nonneg (longParameters_mem c N x) 0) (by positivity))
  · rw [(by omega : k - 4 = 0), lowerTail_zero, mul_zero, ite_eq_right h₅]
    simpa only [add_zero] using hs

-- Finite-time concentration of the count process

open MathlibExt.Probability.MarkovChainConstruction (markovChainMeasure markovLiftKernel)

private theorem integrable_finite_state {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {μ : Measure S} [IsFiniteMeasure μ] (f : S → ℝ) :
    Integrable f μ := by
  obtain ⟨M, hM⟩ := Finite.bddAbove_range (fun s => ‖f s‖)
  exact Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable M
    (Eventually.of_forall fun s => hM (mem_range_self s))

private theorem integral_path_step {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ] (μ : Measure S)
    [IsProbabilityMeasure μ] (f : S → S → ℝ) (t : ℕ) :
    (∫ ω, f (ω t) (ω (t + 1)) ∂markovChainMeasure κ μ) =
      ∫ ω, ∫ y, f (ω t) y ∂κ (ω t) ∂markovChainMeasure κ μ := by
  let P := markovChainMeasure κ μ
  let last := fun a : (↑(Finset.Iic t) → S) => a ⟨t, Finset.mem_Iic.mpr le_rfl⟩
  let F := fun p : (↑(Finset.Iic t) → S) × S => f (last p.1) p.2
  let history : (ℕ → S) → (↑(Finset.Iic t) → S) := Preorder.frestrictLe t
  have hm : Measurable (fun ω : ℕ → S => (history ω, ω (t + 1))) :=
    Preorder.measurable_frestrictLe t |>.prodMk (measurable_pi_apply _)
  have hj : (P.map history).compProd (markovLiftKernel κ t) =
      P.map (fun ω => (history ω, ω (t + 1))) :=
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
  have hF : Integrable F ((P.map history).compProd (markovLiftKernel κ t)) :=
    integrable_finite_state F
  calc
    _ = ∫ p, F p ∂P.map (fun ω => (history ω, ω (t + 1))) :=
      (integral_map hm.aemeasurable (measurable_of_countable F).aestronglyMeasurable).symm
    _ = ∫ a, ∫ y, F (a, y) ∂markovLiftKernel κ t a ∂P.map history := by
      rw [← hj]
      exact Measure.integral_compProd hF
    _ = _ := by
      rw [integral_map (Preorder.measurable_frestrictLe t).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable]
      rfl

private noncomputable def stateDensity (n : ℕ) (i : Fin (n + 1)) : I :=
  projIcc 0 1 (by norm_num) ((i.val : ℝ) / n)

private theorem stateDensity_val (n : ℕ) (i : Fin (n + 1)) :
    (stateDensity n i : ℝ) = (i.val : ℝ) / n := by
  have h : (i.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  let a : ℝ := (i.val : ℝ) / n
  have ha : a ∈ Icc 0 1 := ⟨by positivity, div_le_one_of_le₀ h (Nat.cast_nonneg _)⟩
  exact congrArg Subtype.val (projIcc_of_mem _ ha)

private theorem stateDensity_ofNat {n j : ℕ} (hj : j ≤ n) :
    (stateDensity n (Fin.ofNat (n + 1) j) : ℝ) = (j : ℝ) / n := by
  rw [stateDensity_val, Fin.val_ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hj)]

private theorem countTransition_eq_map (c : ℝ≥0) (N k : ℕ) (i : Fin (N ^ 2 + 1)) :
    countTransition c N k i =
      ((binomial i.val (activationProbability c N k true (stateDensity (N ^ 2) i))).prod
        (binomial (N ^ 2 - i.val) (activationProbability c N k false (stateDensity (N ^ 2) i)))).map
          (fun a => Fin.ofNat (N ^ 2 + 1) (a.1 + a.2)) := by
  unfold countTransition
  change ((binomial i.val _).prod (binomial (N ^ 2 - i.val) _)).map _ = _
  simp only [stateDensity, Nat.cast_pow]

private theorem binomial_mean (a : ℕ) (p : I) : (∫ j : ℕ, (j : ℝ) ∂binomial a p) = a * (p : ℝ) := by
  have h : HasLaw (fun j : ℕ => (j : ℝ))
      (Measure.map (fun j : ℕ => (j : ℝ)) (binomial a p)) (binomial a p) :=
    ⟨(measurable_of_countable _).aemeasurable, rfl⟩
  rw [integral_of_hasLaw_binomial h, mul_comm]

private theorem binomial_centered_sq (a : ℕ) (p : I) :
    (∫ j : ℕ, ((j : ℝ) - a * (p : ℝ)) ^ 2 ∂binomial a p) = a * (p : ℝ) * (1 - (p : ℝ)) := by
  have hl : HasLaw (fun j : ℕ => (j : ℝ))
      (Measure.map (fun j : ℕ => (j : ℝ)) (binomial a p)) (binomial a p) :=
    ⟨(measurable_of_countable _).aemeasurable, rfl⟩
  have he : (fun j : ℕ => ((j : ℝ) - a * (p : ℝ)) ^ 2) =
      fun j : ℕ => (j : ℝ) ^ 2 - (2 * (a * (p : ℝ))) * (j : ℝ) + (a * (p : ℝ)) ^ 2 := by
    funext j
    ring
  rw [he, integral_add (integrable_binomial _) (integrable_const _),
    integral_sub (integrable_binomial _) (integrable_binomial _),
    integral_const_mul, binomial_mean, integral_const]
  change (∫ j : ℕ, (j : ℝ) ^ 2 ∂binomial a p) - _ + _ = _
  have hs := integral_sq_of_hasLaw_binomial hl
  change (∫ j : ℕ, (j : ℝ) ^ 2 ∂binomial a p) = _ at hs
  simp only [hs, probReal_univ, smul_eq_mul, one_mul]
  ring

private theorem binomialPair_density (n a : ℕ) (ha : a ≤ n) (pa pb : I)
    (f : ℝ → ℝ) :
    (∫ j, f (stateDensity n j) ∂
      (((binomial a pa).prod (binomial (n - a) pb)).map
        (fun z => Fin.ofNat (n + 1) (z.1 + z.2)))) =
      ∫ z : ℕ × ℕ, f (((z.1 : ℝ) + (z.2 : ℝ)) / n) ∂(binomial a pa).prod (binomial (n - a) pb) := by
  have h₁ : ∀ᵐ z : ℕ × ℕ ∂(binomial a pa).prod (binomial (n - a) pb), z.1 ≤ a :=
    (measurePreserving_fst (μ := binomial a pa) (ν := binomial (n - a) pb))
      |>.quasiMeasurePreserving.ae (ae_le_of_hasLaw_binomial HasLaw.id)
  have h₂ : ∀ᵐ z : ℕ × ℕ ∂(binomial a pa).prod (binomial (n - a) pb), z.2 ≤ n - a :=
    (measurePreserving_snd (μ := binomial a pa) (ν := binomial (n - a) pb))
      |>.quasiMeasurePreserving.ae (ae_le_of_hasLaw_binomial HasLaw.id)
  rw [integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [h₁, h₂] with z hz₁ hz₂
  rw [stateDensity_ofNat (by omega : z.1 + z.2 ≤ n), Nat.cast_add]

private theorem countTransition_mean (c : ℝ≥0) (N k : ℕ) (hN : 0 < N)
    (i : Fin (N ^ 2 + 1)) :
    (∫ j, (stateDensity (N ^ 2) j : ℝ) ∂countTransition c N k i) =
      finiteStep c N k (stateDensity (N ^ 2) i) := by
  let n := N ^ 2
  have ha : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  rw [countTransition_eq_map]
  have he := binomialPair_density n i.val ha (activationProbability c N k true (stateDensity n i))
    (activationProbability c N k false (stateDensity n i)) id
  change (∫ j, (stateDensity n j : ℝ) ∂_) = _ at he
  rw [he]
  simp only [id_eq, div_eq_mul_inv, integral_mul_const]
  rw [integral_add ((integrable_binomial _).comp_fst _) ((integrable_binomial _).comp_snd _),
    integral_fun_fst, integral_fun_snd]
  simp only [probReal_univ, one_smul, binomial_mean]
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast (pow_pos hN 2).ne'
  change _ = finiteStep c N k (stateDensity n i)
  unfold finiteStep
  rw [stateDensity_val, Nat.cast_sub ha]
  field_simp

private theorem countTransition_centered (c : ℝ≥0) (N k : ℕ) (hN : 0 < N)
    (i : Fin (N ^ 2 + 1)) :
    (∫ j, ((stateDensity (N ^ 2) j : ℝ) - finiteStep c N k (stateDensity (N ^ 2) i)) ^ 2
      ∂countTransition c N k i) ≤ 2 / (N : ℝ) ^ 2 := by
  let n := N ^ 2
  let x := stateDensity n i
  let pa := activationProbability c N k true x
  let pb := activationProbability c N k false x
  let ma : ℝ := i.val * (pa : ℝ)
  let mb : ℝ := (n - i.val : ℕ) * (pb : ℝ)
  let ν := (binomial i.val pa).prod (binomial (n - i.val) pb)
  have hn : 0 < (n : ℝ) := by exact_mod_cast (pow_pos hN 2)
  have ha : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  have hm : finiteStep c N k x = (ma + mb) / n := by
    unfold finiteStep ma mb pa pb
    rw [stateDensity_val, Nat.cast_sub ha]
    field_simp
  rw [countTransition_eq_map, binomialPair_density _ _ ha _ _ (fun y => (y - finiteStep c N k x)^2)]
  rw [hm]
  change (∫ z : ℕ × ℕ, (((z.1 : ℝ) + (z.2 : ℝ)) / n - (ma + mb) / n) ^ 2 ∂ν) ≤ _
  let A := fun z : ℕ × ℕ => ((z.1 : ℝ) - ma) ^ 2
  let B := fun z : ℕ × ℕ => ((z.2 : ℝ) - mb) ^ 2
  have hA : Integrable A ν :=
    (integrable_binomial (n := i.val) (p := pa) (fun j : ℕ => ((j : ℝ) - ma) ^ 2)).comp_fst _
  have hB : Integrable B ν :=
    (integrable_binomial (n := n - i.val) (p := pb) (fun j : ℕ => ((j : ℝ) - mb) ^ 2)).comp_snd _
  have hu : Integrable (fun z => (2 * (A z + B z)) / (n : ℝ) ^ 2) ν :=
    ((hA.add hB).const_mul 2).div_const _
  have hpt (z : ℕ × ℕ) : (((z.1 : ℝ) + (z.2 : ℝ)) / n - (ma + mb) / n) ^ 2 ≤
      (2 * (A z + B z)) / (n : ℝ) ^ 2 := by
    rw [← sub_div, div_pow, div_le_div_iff_of_pos_right (pow_pos hn 2)]
    dsimp [A, B]
    nlinarith [sq_nonneg ((z.1 : ℝ) - ma - ((z.2 : ℝ) - mb))]
  have hi : Integrable (fun z : ℕ × ℕ =>
      (((z.1 : ℝ) + (z.2 : ℝ)) / n - (ma + mb) / n) ^ 2) ν :=
    hu.mono' (measurable_of_countable _).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hpt z)
  refine (integral_mono hi hu hpt).trans ?_
  rw [integral_div, integral_const_mul, integral_add hA hB]
  dsimp only [A, B, ν, ma, mb]
  rw [integral_fun_fst (fun j : ℕ => ((j : ℝ) - (i.val : ℝ) * (pa : ℝ)) ^ 2),
    integral_fun_snd (fun j : ℕ => ((j : ℝ) - ((n - i.val : ℕ) : ℝ) * (pb : ℝ)) ^ 2)]
  simp only [probReal_univ, one_smul, binomial_centered_sq]
  have hpa : (pa : ℝ) * (1 - (pa : ℝ)) ≤ 1 := by nlinarith [pa.2.2, sq_nonneg (pa : ℝ)]
  have hpb : (pb : ℝ) * (1 - (pb : ℝ)) ≤ 1 := by nlinarith [pb.2.2, sq_nonneg (pb : ℝ)]
  have hs := add_le_add (mul_le_mul_of_nonneg_left hpa (Nat.cast_nonneg i.val))
    (mul_le_mul_of_nonneg_left hpb (Nat.cast_nonneg (n - i.val)))
  have hsum :
      (i.val : ℝ) * (pa : ℝ) * (1 - (pa : ℝ)) +
        ((n - i.val : ℕ) : ℝ) * (pb : ℝ) * (1 - (pb : ℝ)) ≤ n := by
    rw [Nat.cast_sub ha] at hs ⊢
    linarith only [hs]
  have hn' : (n : ℝ) = (N : ℝ) ^ 2 := by norm_num [n]
  rw [← hn', div_le_div_iff₀ (pow_pos hn 2) hn]
  nlinarith only [mul_le_mul_of_nonneg_left hsum hn.le]

private theorem finiteStep_mem (c : ℝ≥0) (N k : ℕ) (x : I) :
    finiteStep c N k x ∈ Icc (0 : ℝ) 1 := by
  have h₀ := x.2.1
  have h₁ := sub_nonneg.mpr x.2.2
  constructor
  · exact add_nonneg (mul_nonneg h₀ (activationProbability c N k true x).2.1)
      (mul_nonneg h₁ (activationProbability c N k false x).2.1)
  · calc
      _ ≤ (x : ℝ) * 1 + (1 - (x : ℝ)) * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (activationProbability c N k true x).2.2 h₀)
          (mul_le_mul_of_nonneg_left (activationProbability c N k false x).2.2 h₁)
      _ = 1 := by ring

private noncomputable def iterateDensity (r : ℝ≥0) (k : ℕ) (p : I) : ℕ → I
  | 0 => p
  | t + 1 => ⟨step r k (iterateDensity r k p t), step_mem r k (iterateDensity r k p t)⟩

private instance meanFieldPathLaw_isProbabilityMeasure (c : ℝ≥0) (N k : ℕ) (p : I) :
    IsProbabilityMeasure (meanFieldPathLaw c N k p) := by
  unfold meanFieldPathLaw
  infer_instance

private theorem init_density_square (c : ℝ≥0) (N k : ℕ) (p : I) (hN : 0 < N) :
    (∫ ω, ((stateDensity (N ^ 2) (ω 0) : ℝ) - (p : ℝ)) ^ 2 ∂meanFieldPathLaw c N k p) ≤
      1 / (N : ℝ) ^ 2 := by
  let n := N ^ 2
  have hn : 0 < (n : ℝ) := by exact_mod_cast (pow_pos hN 2)
  let f := fun i : Fin (n + 1) => ((stateDensity n i : ℝ) - (p : ℝ)) ^ 2
  change (∫ ω, f (ω 0) ∂meanFieldPathLaw c N k p) ≤ _
  rw [← integral_map (measurable_pi_apply 0).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable, meanFieldPathLaw,
    MathlibExt.Probability.MarkovChainConstruction.markovChainMeasure_initial_distribution,
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable f).aestronglyMeasurable]
  have hh : (∫ j : ℕ, f (Fin.ofNat (n + 1) j) ∂binomial n p) =
      (∫ j : ℕ, ((j : ℝ) - (n : ℝ) * (p : ℝ)) ^ 2 / (n : ℝ) ^ 2 ∂binomial n p) := by
    apply integral_congr_ae
    filter_upwards [ae_le_of_hasLaw_binomial (n := n) (p := p) HasLaw.id] with j hj
    change ((stateDensity n (Fin.ofNat (n + 1) j) : ℝ) - (p : ℝ)) ^ 2 = _
    have hj' : j ≤ n := hj
    have hsub : (j : ℝ) / n - (p : ℝ) = ((j : ℝ) - (n : ℝ) * (p : ℝ)) / n := by
      field_simp
    rw [stateDensity_ofNat hj', hsub, div_pow]
  rw [hh, integral_div, binomial_centered_sq]
  have hn' : (n : ℝ) = (N : ℝ) ^ 2 := by norm_num [n]
  rw [← hn', div_le_div_iff₀ (pow_pos hn 2) hn]
  have hp : (p : ℝ) * (1 - (p : ℝ)) ≤ 1 := by nlinarith [p.2.2, sq_nonneg (p : ℝ)]
  nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) (sub_nonneg.mpr hp)]

private theorem finiteStep_pointwise_error (c r : ℝ≥0)
    (hr : (r : ℝ) = 4 * (c : ℝ) * Real.log 2) {k : ℕ} (hk : k ≤ 5)
    (a : I) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ᶠ N in atTop, ∀ x : I,
      (finiteStep c N k x - step r k a) ^ 2 ≤ ε + ((x : ℝ) - (a : ℝ)) ^ 2 / δ ^ 2 := by
  have h := tendsto_finiteStep (Filter.tendsto_fst (f := atTop) (g := 𝓝 a))
    (Filter.tendsto_snd (f := (atTop : Filter ℕ)) (g := 𝓝 a)) c r hr hk
  have he : ∀ᶠ z : ℕ × I in atTop ×ˢ 𝓝 a,
      (finiteStep c z.1 k z.2 - step r k a) ^ 2 < ε :=
    ((h.sub_const (step r k a)).pow 2).eventually_lt_const
      (by simpa using hε)
  obtain ⟨pa, ha, pb, hb, hp⟩ := Filter.eventually_prod_iff.mp he
  obtain ⟨δ, hδ, hδnear⟩ := Metric.eventually_nhds_iff.mp hb
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [ha] with N hN
  intro x
  by_cases hx : dist x a < δ
  · exact (hp hN (hδnear hx)).le.trans (le_add_of_nonneg_right (by positivity))
  · have hdist : δ ≤ |(x : ℝ) - (a : ℝ)| := by
      simpa only [Subtype.dist_eq, Real.dist_eq, not_lt] using hx
    have hsq : δ ^ 2 ≤ ((x : ℝ) - (a : ℝ)) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ hδ.le hdist 2
    have hbound := finiteStep_mem c N k x
    have ha' := step_mem r k a
    have hgap : |finiteStep c N k x - step r k a| ≤ 1 := abs_le.mpr
      ⟨by linarith [hbound.1, ha'.2], by linarith [hbound.2, ha'.1]⟩
    have hsq' : (finiteStep c N k x - step r k a) ^ 2 ≤ 1 := by
      simpa only [one_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hgap 2
    exact hsq'.trans ((one_le_div (pow_pos hδ 2)).mpr hsq |>.trans
      (le_add_of_nonneg_left hε.le))

private theorem tendsto_density_square (c r : ℝ≥0)
    (hr : (r : ℝ) = 4 * (c : ℝ) * Real.log 2) {k : ℕ} (hk : k ≤ 5) (p : I) (t : ℕ) :
    Tendsto (fun N => ∫ ω,
      ((stateDensity (N ^ 2) (ω t) : ℝ) - (iterateDensity r k p t : ℝ)) ^ 2
      ∂meanFieldPathLaw c N k p) atTop (𝓝 0) := by
  have hnTop : Tendsto (fun N : ℕ => ((N : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa [inv_pow] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).pow 2
  induction t with
  | zero =>
    apply squeeze_zero' (Eventually.of_forall fun N => integral_nonneg fun _ => sq_nonneg _)
      _ hnTop
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    simpa [iterateDensity, one_div] using init_density_square c N k p hN
  | succ t ih =>
    refine tendsto_order.2 ⟨fun v hv => Eventually.of_forall fun N =>
      hv.trans_le (integral_nonneg fun _ => sq_nonneg _), fun ε hε => ?_⟩
    let a := iterateDensity r k p t
    let b := step r k a
    obtain ⟨δ, hδ, hloc⟩ := finiteStep_pointwise_error c r hr hk a
      (div_pos hε (by norm_num : (0 : ℝ) < 4))
    have he := (hnTop.const_mul 4).add (ih.const_mul (2 / δ ^ 2))
    have he' := he.eventually_lt_const (by simpa using half_pos hε : 4 * 0 + 2 / δ ^ 2 * 0 < ε / 2)
    filter_upwards [hloc, he', eventually_gt_atTop (0 : ℕ)] with N hloc he' hN
    let κ := countTransition c N k
    let P := meanFieldPathLaw c N k p
    let y := fun j : Fin (N ^ 2 + 1) => (stateDensity (N ^ 2) j : ℝ)
    let m := fun j : Fin (N ^ 2 + 1) => finiteStep c N k (stateDensity (N ^ 2) j)
    have h_j (i : Fin (N ^ 2 + 1)) :
        (∫ j, (y j - b) ^ 2 ∂κ i) ≤ 4 * ((N : ℝ) ^ 2)⁻¹ +
          2 * (ε / 4 + (y i - (a : ℝ)) ^ 2 / δ ^ 2) := by
      calc
        _ ≤ ∫ j, 2 * (y j - m i) ^ 2 + 2 * (m i - b) ^ 2 ∂κ i := by
          refine integral_mono (integrable_finite_state _) (integrable_finite_state _) fun j => ?_
          nlinarith [sq_nonneg (y j - m i - (m i - b))]
        _ ≤ _ := by
          rw [integral_add (integrable_finite_state _) (integrable_const _),
            integral_const_mul, integral_const]
          simp only [probReal_univ, smul_eq_mul, one_mul]
          have hctr := countTransition_centered c N k hN i
          have hf := hloc (stateDensity (N ^ 2) i)
          change (∫ j, (y j - m i) ^ 2 ∂κ i) ≤ 2 / (N : ℝ) ^ 2 at hctr
          change (m i - b) ^ 2 ≤ ε / 4 + (y i - (a : ℝ)) ^ 2 / δ ^ 2 at hf
          simp only [div_eq_mul_inv] at hctr hf ⊢
          linarith
    have hm (f : Fin (N ^ 2 + 1) → ℝ) : Integrable (fun ω => f (ω t)) P := by
      have hf : Measurable (fun ω : ℕ → Fin (N ^ 2 + 1) => ω t) := measurable_pi_apply t
      exact (integrable_finite_state (μ := P.map _) f).comp_measurable hf
    have hp := integral_path_step κ ((binomial (N ^ 2) p).map (Fin.ofNat (N ^ 2 + 1)))
      (fun _ j => (y j - b) ^ 2) t
    change (∫ ω, (y (ω (t + 1)) - b) ^ 2 ∂P) = _ at hp
    change (∫ ω, (y (ω (t + 1)) - b) ^ 2 ∂P) < ε
    rw [hp]
    change (∫ ω, ∫ j, (y j - b) ^ 2 ∂κ (ω t) ∂P) < ε
    let G := fun i : Fin (N ^ 2 + 1) =>
      4 * ((N : ℝ) ^ 2)⁻¹ + 2 * (ε / 4 + (y i - (a : ℝ)) ^ 2 / δ ^ 2)
    refine lt_of_le_of_lt (integral_mono (hm (fun i => ∫ j, (y j - b) ^ 2 ∂κ i))
      (hm G) fun ω => h_j (ω t)) ?_
    let H : (ℕ → Fin (N ^ 2 + 1)) → ℝ := fun ω => (y (ω t) - (a : ℝ)) ^ 2
    have hH : Integrable H P := hm (fun i => (y i - (a : ℝ)) ^ 2)
    have hR : Integrable (fun ω => ε / 4 + H ω / δ ^ 2) P :=
      (integrable_const _).add (hH.div_const _)
    change (∫ ω, 4 * ((N : ℝ) ^ 2)⁻¹ + 2 * (ε / 4 + H ω / δ ^ 2) ∂P) < ε
    rw [integral_add (integrable_const _) (hR.const_mul 2), integral_const, integral_const_mul,
      integral_add (integrable_const _) (hH.div_const _), integral_const, integral_div]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    change 4 * ((N : ℝ) ^ 2)⁻¹ + (2 / δ ^ 2) * (∫ ω, H ω ∂P) < ε / 2 at he'
    calc
      _ = (4 * ((N : ℝ) ^ 2)⁻¹ + (2 / δ ^ 2) * (∫ ω, H ω ∂P)) + ε / 2 := by ring
      _ < ε / 2 + ε / 2 := add_lt_add_left he' _
      _ = ε := by ring

-- Absorption from an attracting neighborhood

private theorem absorption_bound {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ] (μ : Measure S)
    [IsProbabilityMeasure μ] (d : S → ℝ) (hd : ∀ x, 0 ≤ d x)
    {δ q ζ : ℝ} (hδ : 0 < δ) (hq : q < 1) (hζ : 0 < ζ)
    (hgap : ∀ x, d x = 0 ∨ ζ ≤ d x)
    (hdrift : ∀ x, d x ≤ δ → (∫ y, d y ∂κ x) ≤ q * d x) (t₀ : ℕ) :
    1 - (markovChainMeasure κ μ).real {ω | ∃ t : ℕ, ∀ s ≥ t, d (ω s) = 0} ≤
      (∫ ω, d (ω t₀) ∂markovChainMeasure κ μ) / δ := by
  classical
  let P := markovChainMeasure κ μ
  let A : Set (ℕ → S) := {ω | ∃ t : ℕ, ∀ s ≥ t, d (ω s) = 0}
  let h := fun x => min (d x) δ
  let w := fun x => if 0 < d x ∧ d x ≤ δ then (1 : ℝ) else 0
  let E := fun t => ∫ ω, h (ω t) ∂P
  let W := fun t => ∫ ω, w (ω t) ∂P
  let b := (1 - q) * ζ
  have hb : 0 < b := mul_pos (sub_pos.mpr hq) hζ
  have hInt (f : S → ℝ) (t : ℕ) : Integrable (fun ω => f (ω t)) P := by
    have he : Measurable (fun ω : ℕ → S => ω t) := measurable_pi_apply t
    exact (integrable_finite_state (μ := P.map _) f).comp_measurable he
  have hInt₂ (f : S × S → ℝ) (t : ℕ) : Integrable (fun ω => f (ω t, ω (t + 1))) P :=
    (integrable_finite_state f).comp_measurable
      ((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1)))
  have hdrop (x : S) : (∫ y, h y ∂κ x) + b * w x ≤ h x := by
    by_cases hx : d x ≤ δ
    · have hd' :=
        (integral_mono (integrable_finite_state h) (integrable_finite_state d)
          (fun y => min_le_left (d y) δ)).trans (hdrift x hx)
      change (∫ y, h y ∂κ x) + b * w x ≤ min (d x) δ
      rw [min_eq_left hx]
      rcases hgap x with hz | hzx
      · simpa [w, hz] using hd'
      · have hx₀ := hζ.trans_le hzx
        simp only [w, and_self_iff, hx₀, hx, ite_true, mul_one]
        dsimp [b]
        nlinarith [mul_nonneg (sub_nonneg.mpr hq.le) (sub_nonneg.mpr hzx)]
    · have hbound := integral_mono (integrable_finite_state (μ := κ x) h) (integrable_const δ)
        (fun y => min_le_right (d y) δ)
      rw [integral_const] at hbound
      simpa [h, w, hx, min_eq_right (le_of_not_ge hx)] using hbound
  have hdrops (t : ℕ) : E (t + 1) + b * W t ≤ E t := by
    have H := integral_path_step κ μ (fun _ y => h y) t
    change (∫ ω, h (ω (t + 1)) ∂P) = _ at H
    change (∫ ω, h (ω (t + 1)) ∂P) + b * (∫ ω, w (ω t) ∂P) ≤ ∫ ω, h (ω t) ∂P
    rw [H, ← integral_const_mul]
    let g := fun x => ∫ y, h y ∂κ x
    change (∫ ω, g (ω t) ∂P) + (∫ ω, b * w (ω t) ∂P) ≤ ∫ ω, h (ω t) ∂P
    have hg := hInt g t
    have hw := (hInt w t).const_mul b
    rw [← integral_add hg hw]
    exact integral_mono (hg.add hw) (hInt h t) (fun ω => hdrop (ω t))
  have hW₀ t : 0 ≤ W t := integral_nonneg fun ω => by dsimp [w]; split <;> norm_num
  have hEa : Antitone E := antitone_nat_of_succ_le fun t =>
    le_trans (le_add_of_nonneg_right (mul_nonneg hb.le (hW₀ t))) (hdrops t)
  have hE₀ t : 0 ≤ E t := integral_nonneg fun ω => le_min (hd _) hδ.le
  have hbelow : BddBelow (Set.range E) := ⟨0, by rintro _ ⟨t, rfl⟩; exact hE₀ t⟩
  have hlim := tendsto_atTop_ciInf hEa hbelow
  have hlim' : Tendsto (fun t => E (t + 1)) atTop (𝓝 (⨅ t, E t)) := by
    exact hlim.comp (tendsto_atTop_mono (fun t => Nat.le_succ t) tendsto_id)
  have hW : Tendsto W atTop (𝓝 0) := by
    apply squeeze_zero hW₀ (fun t => ?_) (by simpa using (hlim.sub hlim').div_const b)
    apply (le_div_iff₀ hb).2
    linarith [hdrops t]
  have hzero (t : ℕ) : ∀ᵐ ω ∂P, d (ω t) = 0 → d (ω (t + 1)) = 0 := by
    let g : S → S → ℝ := fun x y => if d x = 0 then d y else 0
    have hzero' (x : S) : (∫ y, g x y ∂κ x) = 0 := by
      by_cases hx : d x = 0
      · simp only [g, hx, ite_true]
        have h := hdrift x (hx ▸ hδ.le)
        rw [hx, mul_zero] at h
        exact le_antisymm h (integral_nonneg hd)
      · simp [g, hx]
    have hi : (∫ ω, g (ω t) (ω (t + 1)) ∂P) = 0 := by
      rw [integral_path_step κ μ g t]
      simp [hzero']
    have hae := (integral_eq_zero_iff_of_nonneg (μ := P)
      (f := fun ω => g (ω t) (ω (t + 1))) (fun ω => by
        dsimp [g]
        split
        · exact hd _
        · exact le_rfl)
      (hInt₂ (fun z => g z.1 z.2) t)).mp hi
    filter_upwards [hae] with ω hω hz
    simpa only [g, hz, ite_true, Pi.zero_apply] using hω
  have hall : ∀ᵐ ω ∂P, ∀ t : ℕ, d (ω t) = 0 → d (ω (t + 1)) = 0 :=
    ae_all_iff.mpr hzero
  have hA : MeasurableSet A := by
    have hm (s : ℕ) : MeasurableSet {ω : ℕ → S | d (ω s) = 0} :=
      ((measurable_of_countable d).comp (measurable_pi_apply s)) (measurableSet_singleton 0)
    have he : A = ⋃ t : ℕ, ⋂ s : {s : ℕ // t ≤ s}, {ω : ℕ → S | d (ω s) = 0} := by
      ext ω
      simp [A]
    rw [he]
    exact MeasurableSet.iUnion fun t => MeasurableSet.iInter fun s => hm s
  have hfail (t : ℕ) : P.real Aᶜ ≤ E t / δ + W t := by
    rw [← integral_indicator_one hA.compl, ← integral_div, ← integral_add
      ((hInt h t).div_const δ) (hInt w t)]
    refine integral_mono_ae ((integrable_const _).indicator hA.compl)
      (((hInt h t).div_const δ).add (hInt w t)) ?_
    filter_upwards [hall] with ω hω
    by_cases ha : ω ∈ A
    · rw [indicator_of_notMem (fun h : ω ∈ Aᶜ => h ha)]
      exact add_nonneg (div_nonneg (le_min (hd _) hδ.le) hδ.le)
        (by dsimp [w]; split <;> norm_num)
    · rw [indicator_of_mem (mem_compl ha)]
      have hnot : d (ω t) ≠ 0 := fun hz =>
        ha ⟨t, fun j hj => Nat.le_induction hz (fun i _ hi => hω i hi) j hj⟩
      have hpos := lt_of_le_of_ne (hd (ω t)) (Ne.symm hnot)
      by_cases hnear : d (ω t) ≤ δ
      · simp only [w, hpos, hnear, and_self_iff, ite_true]
        exact le_add_of_nonneg_left (div_nonneg (le_min (hd _) hδ.le) hδ.le)
      · simp [h, w, hnear, min_eq_right (le_of_not_ge hnear), hδ.ne']
  have hfail' := ge_of_tendsto ((hlim.div_const δ).add hW)
    (Eventually.of_forall hfail)
  rw [add_zero] at hfail'
  rw [← probReal_compl_eq_one_sub hA]
  refine hfail'.trans (div_le_div_of_nonneg_right
    ((ciInf_le hbelow t₀).trans ?_) hδ.le)
  exact integral_mono (hInt h t₀) (hInt d t₀) (fun ω => min_le_left _ _)

-- Passage from the deterministic dynamics to absorption

private def endpointDefect (upper : Bool) (x : ℝ) : ℝ :=
  if upper then 1 - x else x

private theorem endpointDefect_nonneg (upper : Bool) (x : I) :
    0 ≤ endpointDefect upper x := by
  cases upper
  · exact x.2.1
  · exact sub_nonneg.mpr x.2.2

private theorem continuous_endpointDefect (upper : Bool) : Continuous (endpointDefect upper) := by
  cases upper
  · exact continuous_id
  · exact continuous_const.sub continuous_id

private theorem endpointDefect_involutive (upper : Bool) (x : ℝ) :
    endpointDefect upper (endpointDefect upper x) = x := by
  cases upper <;> simp [endpointDefect]

private theorem threshold_five_slope_lt (r : ℝ≥0) (hr : Real.log 5 < (r : ℝ)) :
    5 * Real.exp (-(r : ℝ)) < 1 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 5)]
  exact Real.exp_lt_exp.mpr hr

private theorem finiteStep_contract (c r : ℝ≥0)
    (hr : (r : ℝ) = 4 * (c : ℝ) * Real.log 2) {k : ℕ} (hk : k ≤ 5) (upper : Bool)
    (hside : if upper then k ≤ 4 ∨ Real.log 5 < (r : ℝ) else 2 ≤ k) :
    ∃ δ > (0 : ℝ), ∃ q < (1 : ℝ), ∀ᶠ N in atTop, ∀ x : I,
      endpointDefect upper x ≤ δ →
      endpointDefect upper (finiteStep c N k x) ≤ q * endpointDefect upper x := by
  have ht : Tendsto (totalLongProbability c) atTop (𝓝 (r : ℝ)) :=
    hr.symm ▸ tendsto_totalLongProbability c
  cases upper
  · let B := ((r : ℝ) + 6) ^ 2
    have hB : 0 < B := pow_pos (by positivity) _
    refine ⟨1 / (2 * B), by positivity, 1 / 2, by norm_num, ?_⟩
    filter_upwards [ht.eventually_lt_const (lt_add_one (r : ℝ))] with N hN
    intro x hx
    have hx₀ := x.2.1
    change (x : ℝ) ≤ 1 / (2 * B) at hx
    have hL : 0 ≤ totalLongProbability c N :=
      Finset.sum_nonneg fun v _ => (longEdgeProbability c N v).2.1
    have hq : (totalLongProbability c N + 5) ^ 2 ≤ B := by
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hqx : B * (x : ℝ) ≤ 1 / 2 := by
      have := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hB)).mp hx
      nlinarith
    calc
      _ ≤ (totalLongProbability c N + 5) ^ 2 * (x : ℝ) ^ 2 :=
        finiteStep_near_zero_bound c N hside x
      _ ≤ B * (x : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hq (sq_nonneg _)
      _ = (B * (x : ℝ)) * (x : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hqx hx₀
  · change k ≤ 4 ∨ Real.log 5 < (r : ℝ) at hside
    rcases hside with hk₄ | hrate
    · refine ⟨1 / 52, by norm_num, 1 / 2, by norm_num, Eventually.of_forall fun N x hx => ?_⟩
      have h := finiteStep_near_one_bound c N hk x
      rw [ite_eq_right (by omega : k ≠ 5), add_zero] at h
      have hx₀ := sub_nonneg.mpr x.2.2
      change 1 - (x : ℝ) ≤ 1 / 52 at hx
      change 1 - finiteStep c N k x ≤ (1 / 2) * (1 - (x : ℝ))
      exact h.trans (by nlinarith [mul_nonneg hx₀ (sub_nonneg.mpr hx)])
    · let a := (5 * Real.exp (-(r : ℝ)) + 1) / 2
      have ha : a < 1 := by
        dsimp [a]
        linarith [threshold_five_slope_lt r hrate]
      have hf : Continuous fun z : ℝ × ℝ => 5 * Real.exp (-(z.1 * z.2)) := by fun_prop
      have hh := hf.continuousAt (x := ((r : ℝ), (1 : ℝ)))
      have hlt : 5 * Real.exp (-((r : ℝ) * 1)) < a := by
        simp only [mul_one]
        dsimp [a]
        linarith [threshold_five_slope_lt r hrate]
      have he : ∀ᶠ z : ℝ × ℝ in 𝓝 (r : ℝ) ×ˢ 𝓝 (1 : ℝ),
          5 * Real.exp (-(z.1 * z.2)) < a := by
        rw [← nhds_prod_eq]
        exact hh.eventually_lt continuousAt_const hlt
      obtain ⟨pa, hpa, pb, hpb, hp⟩ := Filter.eventually_prod_iff.mp he
      obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.mp hpb
      let δ := min (η / 2) ((1 - a) / 52)
      refine ⟨δ, lt_min (half_pos hη) (by positivity), (a + 1) / 2, by linarith, ?_⟩
      filter_upwards [ht.eventually hpa] with N hN
      intro x hx
      have hx₀ := sub_nonneg.mpr x.2.2
      change 1 - (x : ℝ) ≤ δ at hx
      have hc : 5 * Real.exp (-(totalLongProbability c N * (x : ℝ))) < a := hp hN (hη' (by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr x.2.2)]
        linarith [hx.trans (min_le_left (η / 2) ((1 - a) / 52))]))
      have hc₀ : a ≥ 0 := (by positivity : 0 ≤ 5 * Real.exp
        (-(totalLongProbability c N * (x : ℝ)))) |>.trans hc.le
      have htail : (if k = 5 then 5 * (1 - (x : ℝ)) *
          Real.exp (-(totalLongProbability c N * (x : ℝ))) else 0) ≤ a * (1 - (x : ℝ)) := by
        split
        · nlinarith [mul_le_mul_of_nonneg_right hc.le hx₀]
        · exact mul_nonneg hc₀ hx₀
      have hB := hx.trans (min_le_right (η / 2) ((1 - a) / 52))
      change 1 - finiteStep c N k x ≤ (a + 1) / 2 * (1 - (x : ℝ))
      nlinarith [finiteStep_near_one_bound c N hk x, htail,
        mul_nonneg hx₀ (sub_nonneg.mpr hB)]

private theorem defect_approaches_zero (r : ℝ≥0) (k : ℕ) (p : I) (upper : Bool)
    {B : ℝ} (hp : endpointDefect upper p < B)
    (hfixed : ∀ x : I, endpointDefect upper x = 0 → endpointDefect upper (step r k x) = 0)
    (hdefect : ∀ x : I, 0 < endpointDefect upper x → endpointDefect upper x < B →
      endpointDefect upper (step r k x) < endpointDefect upper x) :
    Tendsto (fun t => endpointDefect upper (iterateDensity r k p t)) atTop (𝓝 0) := by
  let y := fun t => endpointDefect upper (iterateDensity r k p t)
  have hb (t : ℕ) : y t < B ∧ y (t + 1) ≤ y t := by
    induction t with
    | zero =>
      refine ⟨hp, ?_⟩
      rcases (endpointDefect_nonneg upper p).eq_or_lt with he | he
      · change endpointDefect upper (step r k p) ≤ endpointDefect upper p
        rw [hfixed p he.symm, ← he]
      · exact (hdefect p he hp).le
    | succ t ih =>
      have h := ih.2.trans_lt ih.1
      refine ⟨h, ?_⟩
      let x := iterateDensity r k p (t + 1)
      rcases (endpointDefect_nonneg upper x).eq_or_lt with he | he
      · change endpointDefect upper (step r k x) ≤ endpointDefect upper x
        rw [hfixed x he.symm, ← he]
      · exact (hdefect x he h).le
  have hy := antitone_nat_of_succ_le fun t => (hb t).2
  have hy₀ : ∀ t, 0 ≤ y t := fun t => endpointDefect_nonneg upper _
  let a := ⨅ t, y t
  have hyb : BddBelow (Set.range y) := ⟨0, by rintro _ ⟨t, rfl⟩; exact hy₀ t⟩
  have h := tendsto_atTop_ciInf hy hyb
  have ha₀ : 0 ≤ a := ge_of_tendsto h (Eventually.of_forall hy₀)
  have haB : a < B := (ciInf_le hyb 0).trans_lt (hb 0).1
  have haI : endpointDefect upper a ∈ Icc (0 : ℝ) 1 := by
    have ha₁ : a ≤ 1 :=
      (ciInf_le hyb 0).trans (by
        cases upper <;> simp [y, endpointDefect, iterateDensity, p.2.1, p.2.2])
    cases upper
    · exact ⟨ha₀, ha₁⟩
    · exact ⟨sub_nonneg.mpr ha₁, sub_le_self _ ha₀⟩
  let F := fun u => endpointDefect upper (limitingStep r k (endpointDefect upper u))
  have hF : Continuous F :=
    (continuous_endpointDefect upper).comp ((differentiable_limitingStep r k).continuous.comp
      (continuous_endpointDefect upper))
  have h₁ : Tendsto (fun t => y (t + 1)) atTop (𝓝 a) :=
    h.comp (tendsto_atTop_mono (fun t => Nat.le_succ t) tendsto_id)
  have h₂ : Tendsto (fun t => F (y t)) atTop (𝓝 (F a)) :=
    hF.continuousAt.tendsto.comp h
  have heq (t : ℕ) : F (y t) = y (t + 1) := by
    simp only [F, y, endpointDefect_involutive, limitingStep_eq, iterateDensity]
  simp only [heq] at h₂
  have hFa := tendsto_nhds_unique h₂ h₁
  have ha : a = 0 := by
    by_contra ha
    let x : I := ⟨endpointDefect upper a, haI⟩
    have hdx : endpointDefect upper x = a := endpointDefect_involutive upper a
    have ht := hdefect x (hdx ▸ lt_of_le_of_ne ha₀ (Ne.symm ha)) (hdx ▸ haB)
    have hFx : F a = endpointDefect upper (step r k x) := by
      exact congrArg (endpointDefect upper) (limitingStep_eq r k x)
    rw [hdx, ← hFx, hFa] at ht
    exact lt_irrefl a ht
  change Tendsto y atTop (𝓝 a) at h
  exact ha ▸ h

private theorem eventuallyAt_tendsto (c r : ℝ≥0) (k : ℕ)
    (hr : (r : ℝ) = 4 * (c : ℝ) * Real.log 2) (hk : k ≤ 5) (p : I) (upper : Bool)
    (hside : if upper then k ≤ 4 ∨ Real.log 5 < (r : ℝ) else 2 ≤ k)
    (hlim : Tendsto (fun t => endpointDefect upper (iterateDensity r k p t)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (meanFieldPathLaw c N k p).real
      (eventuallyAt N (if upper then N ^ 2 else 0))) atTop (𝓝 1) := by
  obtain ⟨δ, hδ, q, hq, hcontract⟩ := finiteStep_contract c r hr hk upper hside
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha =>
    Eventually.of_forall fun N => measureReal_le_one.trans_lt ha⟩
  let η := δ * (1 - a) / 4
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨t, ht⟩ := (hlim.eventually_lt_const hη).exists
  have hfin := tendsto_density_square c r hr hk p t
  have hsmall := hfin.eventually_lt_const (mul_pos hη hη)
  filter_upwards [hsmall, hcontract, eventually_gt_atTop (0 : ℕ)] with N hsmall hcontract hN
  let n := N ^ 2
  let κ := countTransition c N k
  let μ := (binomial n p).map (Fin.ofNat (n + 1))
  let P := meanFieldPathLaw c N k p
  let d := fun i : Fin (n + 1) => endpointDefect upper (stateDensity n i)
  let ζ := (n : ℝ)⁻¹
  have hn : 0 < (n : ℝ) := by exact_mod_cast (pow_pos hN 2)
  have hInt (f : Fin (n + 1) → ℝ) : Integrable (fun ω => f (ω t)) P := by
    have he : Measurable (fun ω : ℕ → Fin (n + 1) => ω t) := measurable_pi_apply t
    exact (integrable_finite_state (μ := P.map _) f).comp_measurable he
  have hd (i : Fin (n + 1)) :
      d i = (if upper then (n : ℝ) - (i.val : ℝ) else (i.val : ℝ)) / n := by
    cases upper
    · exact stateDensity_val n i
    · simp only [d, endpointDefect, ite_true, stateDensity_val]
      field_simp
  have hzero (i : Fin (n + 1)) : d i = 0 ↔ i.val = (if upper then n else 0) := by
    rw [hd, div_eq_zero_iff, or_iff_left hn.ne']
    cases upper <;> simp [sub_eq_zero, eq_comm]
  have hgap (i : Fin (n + 1)) : d i = 0 ∨ ζ ≤ d i := by
    by_cases hi : d i = 0
    · exact Or.inl hi
    · right
      rw [hzero] at hi
      change (n : ℝ)⁻¹ ≤ d i
      rw [hd, ← one_div, div_le_div_iff_of_pos_right hn]
      have him := Nat.le_of_lt_succ i.isLt
      cases upper
      · simp only [Bool.false_eq_true, ite_false] at hi ⊢
        exact_mod_cast (by omega : 1 ≤ i.val)
      · simp only [ite_true] at hi ⊢
        have hh : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : i.val + 1 ≤ n)
        linarith
  have hdmean (i : Fin (n + 1)) :
      (∫ j, d j ∂κ i) = endpointDefect upper (finiteStep c N k (stateDensity n i)) := by
    cases upper
    · exact countTransition_mean c N k hN i
    · simp only [d, endpointDefect, ite_true]
      rw [integral_sub (integrable_const _) (integrable_finite_state _), integral_const,
        countTransition_mean c N k hN i]
      simp only [probReal_univ, smul_eq_mul, one_mul]
      rfl
  have hbound := absorption_bound κ μ d (fun i => endpointDefect_nonneg upper _) hδ hq
    (inv_pos.mpr hn) hgap (fun i hi => (hdmean i).trans_le (hcontract (stateDensity n i) hi)) t
  have hA : {ω : ℕ → Fin (n + 1) | ∃ t : ℕ, ∀ s ≥ t, d (ω s) = 0} =
      eventuallyAt N (if upper then n else 0) := by
    ext ω
    change (∃ t : ℕ, ∀ s ≥ t, d (ω s) = 0) ↔
      (∃ t : ℕ, ∀ s ≥ t, (ω s).val = if upper then n else 0)
    simp only [hzero]
  rw [hA] at hbound
  let x := iterateDensity r k p t
  let B := fun i : Fin (n + 1) => ((stateDensity n i : ℝ) - (x : ℝ)) ^ 2
  have hD (i : Fin (n + 1)) : d i ≤ endpointDefect upper x + η + B i / η := by
    have heq : endpointDefect upper x + η + B i / η =
        ((endpointDefect upper x + η) * η + B i) / η := by
      field_simp
    rw [heq]
    apply (le_div_iff₀ hη).2
    cases upper <;> simp only [d, endpointDefect, Bool.false_eq_true, ite_true, ite_false, B]
    · nlinarith [sq_nonneg ((stateDensity n i : ℝ) - (x : ℝ) - η / 2), sq_nonneg η]
    · nlinarith [sq_nonneg ((x : ℝ) - (stateDensity n i : ℝ) - η / 2), sq_nonneg η]
  have hexp : (∫ ω, d (ω t) ∂P) < 3 * η := by
    let D := fun i => endpointDefect upper x + η + B i / η
    refine lt_of_le_of_lt (integral_mono (hInt d) (hInt D) fun ω => hD (ω t)) ?_
    dsimp only [D]
    rw [integral_add (integrable_const _) ((hInt B).div_const η), integral_const, integral_div]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    change (∫ ω, B (ω t) ∂P) < η * η at hsmall
    have hh := (div_lt_iff₀ hη).2 hsmall
    change endpointDefect upper x < η at ht
    linarith
  change 1 - P.real (eventuallyAt N (if upper then n else 0)) ≤
    (∫ ω, d (ω t) ∂P) / δ at hbound
  have hb := (le_div_iff₀ hδ).mp hbound
  change a < P.real (eventuallyAt N (if upper then n else 0))
  by_contra! hbad
  have ht' := mul_le_mul_of_nonneg_right (sub_le_sub_left hbad 1) hδ.le
  dsimp [η] at hexp
  nlinarith [mul_pos hδ (sub_pos.mpr ha)]

private theorem activation_above (c r : ℝ≥0) (k : ℕ)
    (hr : (r : ℝ) = 4 * (c : ℝ) * Real.log 2) (hk : k ≤ 5)
    (hupper : k ≤ 4 ∨ Real.log 5 < (r : ℝ)) {pc : I}
    (h : ∀ x ∈ Ioo (pc : ℝ) 1, x < step r k x) (p : I) (hp : (pc : ℝ) < p) :
    Tendsto (fun N => (meanFieldPathLaw c N k p).real (eventuallyAt N (N ^ 2))) atTop (𝓝 1) := by
  apply eventuallyAt_tendsto c r k hr hk p true hupper
  refine defect_approaches_zero r k p true (B := 1 - (pc : ℝ)) (sub_lt_sub_left hp 1) ?_ ?_
  · intro x hx
    change 1 - (x : ℝ) = 0 at hx
    change 1 - step r k (x : ℝ) = 0
    rw [(sub_eq_zero.mp hx).symm, step_at_one _ hk, sub_self]
  · intro x hx₀ hx
    change 1 - (x : ℝ) < 1 - (pc : ℝ) at hx
    change 0 < 1 - (x : ℝ) at hx₀
    exact sub_lt_sub_left (h x ⟨by linarith, by linarith⟩) 1

private theorem inactivity_below (c r : ℝ≥0) (k : ℕ)
    (hr : (r : ℝ) = 4 * (c : ℝ) * Real.log 2) (hk : k ≤ 5) (hk₂ : 2 ≤ k) {pc : I}
    (h : ∀ x ∈ Ioo 0 (pc : ℝ), step r k x < x) (p : I) (hp : (p : ℝ) < pc) :
    Tendsto (fun N => (meanFieldPathLaw c N k p).real (eventuallyAt N 0)) atTop (𝓝 1) := by
  apply eventuallyAt_tendsto c r k hr hk p false hk₂
  refine defect_approaches_zero r k p false (B := (pc : ℝ)) hp ?_ ?_
  · intro x hx
    change (x : ℝ) = 0 at hx
    change step r k (x : ℝ) = 0
    rw [hx, step_at_zero r (by omega)]
  · exact fun x hx₀ hx => h x ⟨hx₀, hx⟩

private theorem step_gt_of_le_one (r : ℝ≥0) {k : ℕ} (hk : k ≤ 1)
    {x : ℝ} (hx : x ∈ Ioo 0 1) : x < step r k x := by
  interval_cases k
  · rw [step_zero]
    exact hx.2
  · let y : I := ⟨x, hx.1.le, hx.2.le⟩
    have h₀ : 0 < 1 - x := sub_pos.mpr hx.2
    have h₁ : 1 - x < 1 := by linarith [hx.1]
    have he : Real.exp (-((r : ℝ) * x)) ≤ 1 := Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg r.coe_nonneg hx.1.le))
    have hpow : (1 - x) ^ 5 < 1 - x := by
      have hp : (1 - x) ^ 4 < 1 := pow_lt_one₀ h₀.le h₁ (by decide)
      calc
        _ = (1 - x) ^ 4 * (1 - x) := by ring
        _ < 1 * (1 - x) := mul_lt_mul_of_pos_right hp h₀
        _ = _ := one_mul _
    have h := (mul_le_of_le_one_right (pow_nonneg h₀.le 5) he).trans_lt hpow
    change x < step r 1 y
    rw [step_one]
    change x < 1 - (1 - x) ^ 5 * Real.exp (-((r : ℝ) * x))
    linarith

/-- **Mean-field phase transition for neuropercolation with long-range axons.** Fix the
long-edge constant `c ≥ 0`, intensity `λ = 4 c log 2`, and threshold `k ≤ 5`. For every fixed
initial probability strictly above the critical value, eventual full activation has probability
tending to one as `N → ∞`; strictly below it, eventual complete inactivity does. No conclusion
is asserted at the critical initial probability. The critical value is zero for `k ≤ 1`, the
unique interior fixed point of the existing Poisson mean-field map for `k = 2,3,4` and for
`k = 5` with `λ > log 5`, and one for `k = 5` with `λ ≤ log 5`.

The finite process uses the finite torus long-edge law, not its Poisson approximation.
Clipping the long-edge probabilities affects only finitely many sizes for fixed `c` (no
clipping once `N ≥ c`) and hence no limit. The degenerate case `c = λ = 0` has no long edges.
These conclusions concern the resampled mean-field count process, not the activation process on
a fixed random graph.

Sources: S. Janson, R. Kozma, M. Ruszinkó and Y. Sokolov, "A modified bootstrap percolation on a
random graph coupled with a lattice", Discrete Applied Mathematics 258 (2019), 152–165,
equations (1.2), (5.1)–(5.3), (5.11), Proposition 2 and Theorem 2,
https://arxiv.org/abs/1507.07997; R. Kozma, B. J. Baars and N. Geld, "Evolutionary advantages of
stimulus-driven EEG phase transitions in the upper cortical layers", Frontiers in Systems
Neuroscience 15 (2021), 784404, §3.1, Proposition 6,
https://doi.org/10.3389/fnsys.2021.784404. -/
public theorem exists_criticalProbability (c r : ℝ≥0) (k : ℕ)
    (hr : (r : ℝ) = 4 * (c : ℝ) * Real.log 2) (hk : k ≤ 5) :
    ∃ pc : I,
      (∀ p₀ : I, (pc : ℝ) < p₀ →
        Tendsto (fun N : ℕ => (meanFieldPathLaw c N k p₀).real (eventuallyAt N (N ^ 2)))
          atTop (𝓝 1)) ∧
      (∀ p₀ : I, (p₀ : ℝ) < pc →
        Tendsto (fun N : ℕ => (meanFieldPathLaw c N k p₀).real (eventuallyAt N 0))
          atTop (𝓝 1)) ∧
      (k ≤ 1 → (pc : ℝ) = 0) ∧
      ((k = 2 ∨ k = 3 ∨ k = 4 ∨ (k = 5 ∧ Real.log 5 < (r : ℝ))) →
        (pc : ℝ) ∈ Ioo 0 1 ∧
        Domains.Biology.Neuroscience.NeuropercolationMeanField.step r k pc = pc ∧
        ∀ x : ℝ, x ∈ Ioo 0 1 →
          Domains.Biology.Neuroscience.NeuropercolationMeanField.step r k x = x → x = pc) ∧
      (k = 5 → (r : ℝ) ≤ Real.log 5 → (pc : ℝ) = 1)
    := by
  by_cases hk₁ : k ≤ 1
  · refine ⟨0, activation_above c r k hr hk (Or.inl (by omega))
      (fun _ hx => step_gt_of_le_one r hk₁ hx), ?_, fun _ => rfl, ?_, ?_⟩
    · exact fun p hp => (not_lt_of_ge p.2.1 hp).elim
    · rintro (h | h | h | ⟨h, _⟩) <;> omega
    · omega
  have hk₂ : 2 ≤ k := by omega
  by_cases hlow : k = 5 ∧ (r : ℝ) ≤ Real.log 5
  · obtain ⟨rfl, hrate⟩ := hlow
    have hslope : 1 ≤ limitingSlope r 5 1 := by
      rw [limitingSlope_one r (by decide) (by decide), ite_eq_left (rfl : (5 : ℕ) = 5),
        Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos _),
        ← Real.exp_log (by norm_num : (0 : ℝ) < 5)]
      exact Real.exp_le_exp.mpr hrate
    refine ⟨1, ?_, inactivity_below c r 5 hr hk hk₂ ?_, by omega, ?_, fun _ _ => rfl⟩
    · exact fun p hp => (not_lt_of_ge p.2.2 hp).elim
    · intro x hx
      let y : I := ⟨x, hx.1.le, hx.2.le⟩
      have h := limitingStep_subcritical r hslope hx
      rw [limitingStep_eq r 5 y] at h
      exact h
    · rintro (h | h | h | ⟨_, h⟩)
      · omega
      · omega
      · omega
      · exact (not_lt_of_ge hrate h).elim
  have hupper : k ≤ 4 ∨ Real.log 5 < (r : ℝ) := by
    by_cases h : k = 5
    · exact Or.inr (lt_of_not_ge fun hr' => hlow ⟨h, hr'⟩)
    · exact Or.inl (by omega)
  have hslope : limitingSlope r k 1 < 1 := by
    rw [limitingSlope_one r hk₂ hk]
    by_cases h : k = 5
    · rw [ite_eq_left h]
      exact threshold_five_slope_lt r (hupper.resolve_left (by omega))
    · simp [h]
  obtain ⟨p, hp, hfp, hdown, hup⟩ := limitingStep_threshold r hk₂ hk hslope
  let pc : I := ⟨p, hp.1.le, hp.2.le⟩
  refine ⟨pc, activation_above c r k hr hk hupper ?_, inactivity_below c r k hr hk hk₂ ?_,
    by omega, ?_, fun h hh => (hlow ⟨h, hh⟩).elim⟩
  · intro x hx
    let y : I := ⟨x, (hp.1.trans hx.1).le, hx.2.le⟩
    have h := hup x hx
    rw [limitingStep_eq r k y] at h
    exact h
  · intro x hx
    let y : I := ⟨x, hx.1.le, (hx.2.trans hp.2).le⟩
    have h := hdown x hx
    rw [limitingStep_eq r k y] at h
    exact h
  · intro _
    refine ⟨hp, (limitingStep_eq r k pc).symm.trans hfp, fun x hx hfx => ?_⟩
    let y : I := ⟨x, hx.1.le, hx.2.le⟩
    have he : limitingStep r k x = x := (limitingStep_eq r k y).trans hfx
    rcases lt_trichotomy x p with h | h | h
    · exact (limitingStep_fixed_unique r hk₂ hk hx hp h he hfp).elim
    · exact h
    · exact (limitingStep_fixed_unique r hk₂ hk hp hx h hfp he).elim

end WantedExt.Biology.NeuropercolationPhaseTransitionWanted
