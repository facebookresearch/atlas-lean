/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Process.Stopping
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import MathlibExt.Probability.WaldEquation

/-!
# Wald's second equation

If `X₁, X₂, …` are identically distributed real random variables with
`E[X₁] = 0` and `E[X₁²] < ∞`, and `T` is a stopping time (for a filtration
with respect to which each `Xₖ` is independent of the filtration at time
`k`, and `Xₖ` is measurable with respect to the filtration at time `k + 1`)
with `E[T] < ∞`, then
`E[S_T²] = E[X₁²] · E[T]`, where `S_T = ∑_{i < T} Xᵢ`.

## Source

This formalizes the target "Theorem (Wald's second equation)"
(Lecture 23, Stopping times section) of
`v1/Atlas/TheoryOfProbability/targets.yaml`: "Let `Xᵢ` be i.i.d. with
`EXᵢ = 0` and `EXᵢ² = σ² < ∞`. If `N` is a stopping time with `EN < ∞`
then `ES_N² = σ² EN`."

Its v1 formalization is `v1/Atlas/TheoryOfProbability/code/WaldSecondEquation.lean`
(`wald_second_equation`). That formalization is not complete: the final
step is left unproved, and the cross-term lemma it relies on assumes, as
extra hypotheses, the absolute summability of the cross terms
(`hsumm`) and a measurability condition (`haesm`) that are never
discharged. The cross-term absolute-summability and measurability hypotheses are
extra assumptions that v1 never discharges from the stated hypotheses.
The proof here is therefore new: it avoids the cross-term series
entirely.

The hypotheses are slightly weaker than the book's: v1 also assumed
`iIndepFun X μ`, but that hypothesis is not needed. The proof uses only
identical distribution (to move expectations between coordinates),
independence of each `Xₖ` from the filtration at time `k` (to factor
`E[Dₖ²]` and `E[Dⱼ Dₖ]`), and the adaptation hypothesis (to place the
earlier increments in `ℱₖ`).

## Main results

* `MeasureTheory.wald_second_equation`: `E[(∑_{i < T} Xᵢ)²] = E[X₀²] · E[T]`.

## Proof outline

Write `Dₖ = Xₖ · 1_{T > k}` for the increments of the stopped walk, so
that `S_{T ∧ n} = ∑_{k < n} Dₖ`. Independence of `Xₖ` from `ℱₖ` gives
`E[Dₖ²] = E[X₀²] · P(T > k)`, and measurability of the earlier increments
with respect to `ℱₖ` gives `E[Dⱼ Dₖ] = 0` for `j ≠ k` (the later factor
has mean zero and is independent of the `ℱₖ`-measurable part). Hence, for
every `n`,
`E[S_{T ∧ n}²] = E[X₀²] · E[T ∧ n]`, and similarly
`E[(S_{T ∧ N} - S_{T ∧ n})²] = E[X₀²] · (E[T ∧ N] - E[T ∧ n])`.
Fatou's lemma applied to `(S_{T ∧ N} - S_{T ∧ n})²` as `N → ∞` gives
`E[(S_T - S_{T ∧ n})²] ≤ E[X₀²] · (E[T] - E[T ∧ n]) → 0`, so the tail is
small in `L²`. The cross term `E[S_{T ∧ n} (S_T - S_{T ∧ n})]` vanishes:
it equals the finite orthogonality term `E[S_{T ∧ n} (S_{T ∧ N} - S_{T ∧ n})] = 0`
plus a tail term controlled by Cauchy–Schwarz. Finally
`E[S_T²] = E[S_{T ∧ n}²] + E[(S_T - S_{T ∧ n})²]`, and letting `n → ∞`
gives the result.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset ENNReal Topology

namespace MeasureTheory

/-- Expanding a square under the integral: if `f` and `g` are square-integrable, then
`∫ (f + g)² = ∫ f² + 2 ∫ f * g + ∫ g²`. -/
private theorem waldSecond_integral_add_sq {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ ω, (f ω + g ω) ^ 2 ∂μ =
      ∫ ω, f ω ^ 2 ∂μ + 2 * ∫ ω, f ω * g ω ∂μ + ∫ ω, g ω ^ 2 ∂μ := by
  -- The `L²` inner product of two representatives is the integral of their product.
  have hinner : ∀ {u v : Ω → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ),
      inner ℝ (hu.toLp u) (hv.toLp v) = ∫ ω, u ω * v ω ∂μ := by
    intro u v hu hv
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with ω hu' hv'
    rw [Real.inner_apply, hu', hv']
  have h := real_inner_add_add_self (hf.toLp f) (hg.toLp g)
  rw [← MemLp.toLp_add hf hg, hinner, hinner, hinner, hinner] at h
  simpa only [pow_two, Pi.add_apply] using h

/-- Cauchy–Schwarz for squares of integrals: if `f` and `g` are square-integrable,
then `(∫ f * g)² ≤ (∫ f²) * (∫ g²)`. Proved by the quadratic discriminant
argument, so no `eLpNorm` conversions are needed. -/
private theorem waldSecond_cauchy_schwarz_sq {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ ω, f ω * g ω ∂μ) ^ 2 ≤ (∫ ω, f ω ^ 2 ∂μ) * (∫ ω, g ω ^ 2 ∂μ) := by
  set A := ∫ ω, f ω ^ 2 ∂μ with hA
  set B := ∫ ω, f ω * g ω ∂μ with hB
  set C := ∫ ω, g ω ^ 2 ∂μ with hC
  have hCnn : 0 ≤ C := integral_nonneg (fun ω => sq_nonneg _)
  have hexp : ∀ t : ℝ, 0 ≤ A + 2 * t * B + t ^ 2 * C := by
    intro t
    have hnonneg : 0 ≤ ∫ ω, (f ω + t * g ω) ^ 2 ∂μ :=
      integral_nonneg (fun ω => sq_nonneg _)
    rw [waldSecond_integral_add_sq hf (hg.const_mul t)] at hnonneg
    have hB_t : ∫ ω, f ω * (t * g ω) ∂μ = t * B := by
      rw [hB, ← integral_const_mul]
      congr 1; funext ω; ring
    have hC_t : ∫ ω, (t * g ω) ^ 2 ∂μ = t ^ 2 * C := by
      rw [hC, ← integral_const_mul]
      congr 1; funext ω; ring
    rw [hB_t, hC_t, ← hA] at hnonneg
    linarith
  by_cases hC0 : C = 0
  · have hB0 : B = 0 := by
      by_contra hBne
      have ht := hexp (-(A + 1) / (2 * B))
      rw [hC0] at ht
      have hval : A + 2 * (-(A + 1) / (2 * B)) * B + (-(A + 1) / (2 * B)) ^ 2 * (0 : ℝ)
          = -1 := by
        field_simp
        ring
      rw [hval] at ht
      exact absurd ht (by norm_num)
    rw [hB0, hC0]
    simp
  · have hCpos : 0 < C := lt_of_le_of_ne hCnn (Ne.symm hC0)
    have ht := hexp (-B / C)
    have hval : A + 2 * (-B / C) * B + (-B / C) ^ 2 * C = A - B ^ 2 / C := by
      field_simp
      ring
    rw [hval] at ht
    have hle : B ^ 2 / C ≤ A := by linarith
    exact (div_le_iff₀ hCpos).mp hle

/-- The increment of the stopped walk: `Dₖ = Xₖ` while `k < T`, and `0` afterwards. -/
private noncomputable def waldStep {Ω : Type*} {X : ℕ → Ω → ℝ} {T : Ω → ℕ}
    (k : ℕ) (ω : Ω) : ℝ :=
  if k < T ω then X k ω else 0

/-- The partial sum `∑_{i < n} Xᵢ`. -/
private noncomputable def waldPartialSum {Ω : Type*} {X : ℕ → Ω → ℝ}
    (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, X i ω

/-- The stopped partial sum `S_{T ∧ n}`. -/
private noncomputable def waldStoppedSum {Ω : Type*} {X : ℕ → Ω → ℝ} {T : Ω → ℕ}
    (n : ℕ) (ω : Ω) : ℝ :=
  waldPartialSum (X := X) (min n (T ω)) ω

/-- The fully stopped sum `S_T`. -/
private noncomputable def waldStoppedLimit {Ω : Type*} {X : ℕ → Ω → ℝ} {T : Ω → ℕ}
    (ω : Ω) : ℝ :=
  waldPartialSum (X := X) (T ω) ω

/-- The stopped sum is the sum of the stopped increments:
`S_{T ∧ n} = ∑_{k < n} Dₖ`, pointwise. -/
private theorem waldSecond_stoppedSum_eq_sum_step {Ω : Type*}
    {X : ℕ → Ω → ℝ} {T : Ω → ℕ} (n : ℕ) (ω : Ω) :
    waldStoppedSum (X := X) (T := T) n ω =
      ∑ k ∈ Finset.range n, waldStep (X := X) (T := T) k ω := by
  induction n with
  | zero => simp [waldStoppedSum, waldPartialSum]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    by_cases h : n < T ω
    · have hmin1 : min (n + 1) (T ω) = n + 1 := by omega
      have hmin2 : min n (T ω) = n := by omega
      simp only [waldStoppedSum, hmin1, hmin2, waldPartialSum, Finset.sum_range_succ,
        waldStep, ite_eq_left h]
    · have hle : T ω ≤ n := Nat.le_of_not_gt h
      have hmin1 : min (n + 1) (T ω) = T ω := by omega
      have hmin2 : min n (T ω) = T ω := by omega
      simp only [waldStoppedSum, hmin1, hmin2, waldPartialSum, waldStep, ite_eq_right h,
        add_zero]

/-- Layer-cake for `min n T`, pointwise:
`min n T = ∑_{k < n} 1_{T > k}` (as real numbers). -/
private theorem waldSecond_min_eq_sum_indicator {Ω : Type*} {T : Ω → ℕ}
    (n : ℕ) (ω : Ω) :
    ((min n (T ω) : ℕ) : ℝ) =
      ∑ k ∈ Finset.range n, (if k < T ω then (1 : ℝ) else 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    by_cases h : n < T ω
    · have hmin1 : min (n + 1) (T ω) = n + 1 := by omega
      have hmin2 : min n (T ω) = n := by omega
      rw [hmin1, hmin2]
      simp only [ite_eq_left h]
      push_cast
      ring
    · have hle : T ω ≤ n := Nat.le_of_not_gt h
      have hmin1 : min (n + 1) (T ω) = T ω := by omega
      have hmin2 : min n (T ω) = T ω := by omega
      rw [hmin1, hmin2]
      simp only [ite_eq_right h, add_zero]

/-- **Wald's second equation.** Let $(\Omega, \mathbb{P})$ be a probability space with a filtration
$(\mathcal{F}_k)_{k \ge 0}$, and let $X_0, X_1, \dots$ be identically distributed real random
variables with $\mathbb{E}|X_0| < \infty$, $\mathbb{E}[X_0] = 0$ and $\mathbb{E}[X_0^2] < \infty$.
Let $T$ be an $\mathbb{N}$-valued stopping time for $(\mathcal{F}_k)$ with $\mathbb{E}[T] < \infty$.
Suppose each $X_k$ is independent of $\mathcal{F}_k$ and is $\mathcal{F}_{k+1}$-measurable. Then
$\mathbb{E}\big[\big(\sum_{i < T} X_i\big)^2\big] = \mathbb{E}[X_0^2] \cdot \mathbb{E}[T]$. -/
public theorem wald_second_equation
    {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ}
    (hX_iid : ∀ i j, IdentDistrib (X i) (X j) μ μ)
    (hX_int : Integrable (X 0) μ)
    (hmean : ∫ ω, X 0 ω ∂μ = 0)
    (hX_sq_int : Integrable (fun ω => (X 0 ω) ^ 2) μ)
    {ℱ : Filtration ℕ m} {T : Ω → ℕ}
    (hT : IsStoppingTime ℱ (fun ω => (T ω : WithTop ℕ)))
    (hXf : ∀ k, Indep (MeasurableSpace.comap (X k) inferInstance) (ℱ k) μ)
    (hadapt : ∀ k, @Measurable Ω ℝ (ℱ (k + 1)) inferInstance (X k))
    (hT_int : Integrable (fun ω => (T ω : ℝ)) μ) :
    ∫ ω, (∑ i ∈ Finset.range (T ω), X i ω) ^ 2 ∂μ =
      (∫ ω, (X 0 ω) ^ 2 ∂μ) * (∫ ω, (T ω : ℝ) ∂μ) := by
  -- Basic measurability and integrability facts.
  have hT_meas : Measurable T := measurable_of_isStoppingTime hT
  have hmeas_gt : ∀ k, MeasurableSet {ω : Ω | k < T ω} :=
    fun k => hT_meas measurableSet_Ioi
  have hmeas_gt_filt : ∀ k, MeasurableSet[ℱ k] {ω : Ω | k < T ω} := by
    intro k
    convert hT.measurableSet_gt (k : ℕ) using 2
    ext ω
    simp
  have hmeas_X : ∀ k, Measurable (X k) :=
    fun k => (hadapt k).mono (ℱ.le (k + 1)) le_rfl
  have haesm_X : ∀ k, AEStronglyMeasurable (X k) μ :=
    fun k => (hmeas_X k).aestronglyMeasurable
  have hint_X : ∀ k, Integrable (X k) μ :=
    fun k => (hX_iid k 0).integrable_iff.mpr hX_int
  have hmean_X : ∀ k, ∫ ω, X k ω ∂μ = 0 := by
    intro k
    rw [(hX_iid k 0).integral_eq]
    exact hmean
  have hint_sq_X : ∀ k, Integrable (fun ω => (X k ω) ^ 2) μ := by
    intro k
    have hcomp : IdentDistrib (fun ω => (X k ω) ^ 2) (fun ω => (X 0 ω) ^ 2) μ μ :=
      (hX_iid k 0).comp (measurable_id.pow_const 2)
    exact hcomp.integrable_iff.mpr hX_sq_int
  have hmean_sq_X : ∀ k, ∫ ω, (X k ω) ^ 2 ∂μ = ∫ ω, (X 0 ω) ^ 2 ∂μ := by
    intro k
    have hcomp : IdentDistrib (fun ω => (X k ω) ^ 2) (fun ω => (X 0 ω) ^ 2) μ μ :=
      (hX_iid k 0).comp (measurable_id.pow_const 2)
    exact hcomp.integral_eq
  -- The stopped increments and their basic properties.
  have hstep_eq_indicator : ∀ k, waldStep (X := X) (T := T) k =
      Set.indicator {ω : Ω | k < T ω} (X k) := by
    intro k
    funext ω
    by_cases h : k < T ω <;> simp [waldStep, Set.indicator, h]
  have hmeas_step : ∀ k, Measurable (waldStep (X := X) (T := T) k) := by
    intro k
    rw [hstep_eq_indicator k]
    exact (hmeas_X k).indicator (hmeas_gt k)
  have haesm_step : ∀ k, AEStronglyMeasurable (waldStep (X := X) (T := T) k) μ := by
    intro k
    rw [hstep_eq_indicator k]
    exact (haesm_X k).indicator (hmeas_gt k)
  have hmeas_step_filt : ∀ {j k : ℕ}, j + 1 ≤ k →
      @Measurable Ω ℝ (ℱ k) inferInstance (waldStep (X := X) (T := T) j) := by
    intro j k hjk
    rw [hstep_eq_indicator j]
    apply Measurable.indicator _ (ℱ.mono (by omega : j ≤ k) _ (hmeas_gt_filt j))
    exact (hadapt j).mono (ℱ.mono hjk) le_rfl
  -- Stopped sums as sums of increments: `S_{T ∧ n} = ∑_{k < n} Dₖ` and
  -- `S_{T ∧ N} - S_{T ∧ n} = ∑_{n ≤ k < N} Dₖ`.
  have hstopped_eq_sum : ∀ n, waldStoppedSum (X := X) (T := T) n =
      ∑ k ∈ Finset.range n, waldStep (X := X) (T := T) k := by
    intro n
    funext ω
    rw [waldSecond_stoppedSum_eq_sum_step]
    simp [Finset.sum_apply]
  have hdiff_pt : ∀ {n N : ℕ}, n ≤ N → ∀ ω, waldStoppedSum (X := X) (T := T) N ω -
      waldStoppedSum (X := X) (T := T) n ω =
      (∑ k ∈ Finset.Ico n N, waldStep (X := X) (T := T) k) ω := by
    intro n N hnn ω
    rw [waldSecond_stoppedSum_eq_sum_step, waldSecond_stoppedSum_eq_sum_step,
      ← Finset.sum_Ico_eq_sub _ hnn]
    simp only [Finset.sum_apply]
  have hmeas_stoppedSum : ∀ n, Measurable (waldStoppedSum (X := X) (T := T) n) := by
    intro n
    rw [hstopped_eq_sum n]
    fun_prop
  have hmeas_stoppedLimit : Measurable (waldStoppedLimit (X := X) (T := T)) := by
    apply measurable_of_tendsto_metrizable (fun n => hmeas_stoppedSum n)
    rw [tendsto_pi_nhds]
    intro ω
    apply Filter.Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop (T ω)] with N hN
    have hmin : min N (T ω) = T ω := by omega
    simp only [waldStoppedLimit, waldStoppedSum, hmin]
  -- `E[Dₖ²] = E[X₀²] · P(T > k)`.
  have hint_sq_step : ∀ k, Integrable (fun ω => (waldStep (X := X) (T := T) k ω) ^ 2) μ := by
    intro k
    have hsq : (fun ω => (waldStep (X := X) (T := T) k ω) ^ 2) =
        Set.indicator {ω : Ω | k < T ω} (fun ω => (X k ω) ^ 2) := by
      funext ω
      by_cases h : k < T ω <;> simp [waldStep, Set.indicator, h]
    rw [hsq]
    exact (hint_sq_X k).indicator (hmeas_gt k)
  have hmemLp_step : ∀ k, MemLp (waldStep (X := X) (T := T) k) 2 μ :=
    fun k => (memLp_two_iff_integrable_sq (haesm_step k)).mpr (hint_sq_step k)
  have hint_sq_D : ∀ k, ∫ ω, (waldStep (X := X) (T := T) k ω) ^ 2 ∂μ =
      (∫ ω, (X 0 ω) ^ 2 ∂μ) * (μ {ω : Ω | k < T ω}).toReal := by
    intro k
    have hsq : (fun ω => (waldStep (X := X) (T := T) k ω) ^ 2) =
        fun ω => (Set.indicator {ω : Ω | k < T ω} (fun _ => (1 : ℝ)) ω) *
          (X k ω) ^ 2 := by
      funext ω
      by_cases h : k < T ω <;> simp [waldStep, Set.indicator, h]
    rw [hsq]
    have hindep_sq : Indep (MeasurableSpace.comap (fun ω => (X k ω) ^ 2) inferInstance)
        (ℱ k) μ := by
      apply indep_of_indep_of_le_left (hXf k)
      intro s hs
      obtain ⟨t, ht, hts⟩ := hs
      exact ⟨(fun x : ℝ => x ^ 2) ⁻¹' t, (measurable_id.pow_const 2) ht, hts⟩
    have hindep : IndepFun (Set.indicator {ω : Ω | k < T ω} (fun _ => (1 : ℝ)))
        (fun ω => (X k ω) ^ 2) μ :=
      (indepFun_indicator_of_indep hindep_sq (hmeas_gt_filt k)).symm
    have haesm_ind : AEStronglyMeasurable
        (Set.indicator {ω : Ω | k < T ω} (fun _ => (1 : ℝ))) μ :=
      aestronglyMeasurable_const.indicator (hmeas_gt k)
    have haesm_sq : AEStronglyMeasurable (fun ω => (X k ω) ^ 2) μ :=
      (hint_sq_X k).aestronglyMeasurable
    rw [hindep.integral_fun_mul_eq_mul_integral haesm_ind haesm_sq,
      integral_indicator_const (1 : ℝ) (hmeas_gt k), smul_eq_mul, mul_one,
      hmean_sq_X k]
    simp only [Measure.real]
    rw [mul_comm]
  -- `E[Dⱼ Dₖ] = 0` for `j < k`.
  have hcross : ∀ {j k : ℕ}, j < k →
      ∫ ω, waldStep (X := X) (T := T) j ω * waldStep (X := X) (T := T) k ω ∂μ = 0 := by
    intro j k hjk
    have hprod : (fun ω => waldStep (X := X) (T := T) j ω *
        waldStep (X := X) (T := T) k ω) =
        fun ω => (waldStep (X := X) (T := T) j ω *
          Set.indicator {ω : Ω | k < T ω} (fun _ => (1 : ℝ)) ω) * X k ω := by
      funext ω
      by_cases h : k < T ω <;> simp [waldStep, Set.indicator, h]
    rw [hprod]
    have hmeas_g : @Measurable Ω ℝ (ℱ k) inferInstance
        (fun ω => waldStep (X := X) (T := T) j ω *
          Set.indicator {ω : Ω | k < T ω} (fun _ => (1 : ℝ)) ω) := by
      apply Measurable.mul (hmeas_step_filt (by omega : j + 1 ≤ k))
      exact (measurable_const.indicator (hmeas_gt_filt k))
    have hindep : IndepFun (fun ω => waldStep (X := X) (T := T) j ω *
          Set.indicator {ω : Ω | k < T ω} (fun _ => (1 : ℝ)) ω) (X k) μ := by
      rw [IndepFun_iff_Indep]
      have hcomap : MeasurableSpace.comap (fun ω => waldStep (X := X) (T := T) j ω *
          Set.indicator {ω : Ω | k < T ω} (fun _ => (1 : ℝ)) ω) inferInstance ≤ ℱ k :=
        measurable_iff_comap_le.mp hmeas_g
      exact (indep_of_indep_of_le_right (hXf k) hcomap).symm
    have haesm_g : AEStronglyMeasurable (fun ω => waldStep (X := X) (T := T) j ω *
        Set.indicator {ω : Ω | k < T ω} (fun _ => (1 : ℝ)) ω) μ :=
      (hmeas_g.mono (ℱ.le k) le_rfl).aestronglyMeasurable
    rw [hindep.integral_fun_mul_eq_mul_integral haesm_g (haesm_X k),
      hmean_X k, mul_zero]
  have hcross_ne : ∀ {j k : ℕ}, j ≠ k →
      ∫ ω, waldStep (X := X) (T := T) j ω * waldStep (X := X) (T := T) k ω ∂μ = 0 := by
    intro j k hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · exact hcross h
    · have h' := hcross (show k < j from h)
      have hEq : (fun ω => waldStep (X := X) (T := T) j ω *
          waldStep (X := X) (T := T) k ω) =
          fun ω => waldStep (X := X) (T := T) k ω *
            waldStep (X := X) (T := T) j ω := by
        funext ω
        rw [mul_comm]
      rwa [hEq]
  -- Orthogonality for finite sums of increments.
  have hsum : ∀ s : Finset ℕ,
      MemLp (∑ k ∈ s, waldStep (X := X) (T := T) k) 2 μ ∧
      ∫ ω, ((∑ k ∈ s, waldStep (X := X) (T := T) k) ω) ^ 2 ∂μ =
        ∑ k ∈ s, ∫ ω, (waldStep (X := X) (T := T) k ω) ^ 2 ∂μ := by
    intro s
    induction s using Finset.induction with
    | empty =>
      refine ⟨by simp, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨hMemLpS, hIntS⟩ := ih
      have hMemLpA : MemLp (waldStep (X := X) (T := T) a) 2 μ := hmemLp_step a
      have hMemLpSum : MemLp (∑ k ∈ insert a s, waldStep (X := X) (T := T) k) 2 μ := by
        rw [Finset.sum_insert ha]
        exact hMemLpA.add hMemLpS
      refine ⟨hMemLpSum, ?_⟩
      have hprod : ∫ ω, waldStep (X := X) (T := T) a ω *
          (∑ k ∈ s, waldStep (X := X) (T := T) k) ω ∂μ = 0 := by
        have hsum_eq : (fun ω => waldStep (X := X) (T := T) a ω *
            (∑ k ∈ s, waldStep (X := X) (T := T) k) ω) =
            fun ω => ∑ k ∈ s, (waldStep (X := X) (T := T) a ω *
              waldStep (X := X) (T := T) k ω) := by
          funext ω
          rw [Finset.sum_apply, Finset.mul_sum]
        rw [hsum_eq]
        refine (integral_finsetSum s (fun k _ =>
          (show Integrable (fun ω => waldStep (X := X) (T := T) a ω *
            waldStep (X := X) (T := T) k ω) μ from
            hMemLpA.integrable_mul (hmemLp_step k)))).trans ?_
        apply Finset.sum_eq_zero
        intro k hk
        exact hcross_ne (fun h => ha (h ▸ hk))
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      simp only [Pi.add_apply]
      rw [waldSecond_integral_add_sq hMemLpA hMemLpS, hprod, hIntS]
      ring
  -- `S_{T ∧ m}` is square-integrable.
  have hmem_stopped : ∀ m, MemLp (waldStoppedSum (X := X) (T := T) m) 2 μ := by
    intro m
    rw [hstopped_eq_sum m]
    exact (hsum (Finset.range m)).1
  -- Layer-cake for `E[min n T]`.
  have hmin_integral : ∀ n, ∫ ω, ((min n (T ω) : ℕ) : ℝ) ∂μ =
      ∑ k ∈ Finset.range n, (μ {ω : Ω | k < T ω}).toReal := by
    intro n
    have hfun : (fun ω => ((min n (T ω) : ℕ) : ℝ)) =
        fun ω => ∑ k ∈ Finset.range n, (if k < T ω then (1 : ℝ) else 0) := by
      funext ω
      exact waldSecond_min_eq_sum_indicator (T := T) n ω
    rw [hfun, integral_finsetSum (Finset.range n) (fun k _ => by
      have hEq : (fun ω => if k < T ω then (1 : ℝ) else 0) =
          Set.indicator {ω : Ω | k < T ω} (fun _ => (1 : ℝ)) := by
        funext ω
        by_cases h : k < T ω <;> simp [Set.indicator, h]
      rw [hEq]
      exact (integrable_const 1).indicator (hmeas_gt k))]
    apply Finset.sum_congr rfl
    intro k _
    have hEq : (fun ω => if k < T ω then (1 : ℝ) else 0) =
        Set.indicator {ω : Ω | k < T ω} (fun _ => (1 : ℝ)) := by
      funext ω
      by_cases h : k < T ω <;> simp [Set.indicator, h]
    rw [hEq, integral_indicator_const (1 : ℝ) (hmeas_gt k), smul_eq_mul, mul_one]
    simp [Measure.real]
  -- The bounded-stopping-time identity `E[S_{T ∧ n}²] = E[X₀²] · E[T ∧ n]`.
  have hsq_stopped : ∀ n, ∫ ω, (waldStoppedSum (X := X) (T := T) n ω) ^ 2 ∂μ =
      (∫ ω, (X 0 ω) ^ 2 ∂μ) * ∫ ω, ((min n (T ω) : ℕ) : ℝ) ∂μ := by
    intro n
    rw [hstopped_eq_sum n, (hsum (Finset.range n)).2]
    rw [hmin_integral n, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact hint_sq_D k
  -- The interval identity `E[(S_{T ∧ N} - S_{T ∧ n})²]`.
  have hsq_interval : ∀ {n N : ℕ}, n ≤ N →
      ∫ ω, (waldStoppedSum (X := X) (T := T) N ω -
        waldStoppedSum (X := X) (T := T) n ω) ^ 2 ∂μ =
      (∫ ω, (X 0 ω) ^ 2 ∂μ) *
        (∫ ω, ((min N (T ω) : ℕ) : ℝ) ∂μ - ∫ ω, ((min n (T ω) : ℕ) : ℝ) ∂μ) := by
    intro n N hnn
    have hfun2 : (fun ω => (waldStoppedSum (X := X) (T := T) N ω -
        waldStoppedSum (X := X) (T := T) n ω) ^ 2) =
        fun ω => ((∑ k ∈ Finset.Ico n N, waldStep (X := X) (T := T) k) ω) ^ 2 := by
      funext ω
      rw [hdiff_pt hnn ω]
    rw [hfun2, (hsum (Finset.Ico n N)).2]
    have hIco : ∑ k ∈ Finset.Ico n N, (μ {ω : Ω | k < T ω}).toReal =
        ∫ ω, ((min N (T ω) : ℕ) : ℝ) ∂μ - ∫ ω, ((min n (T ω) : ℕ) : ℝ) ∂μ := by
      rw [hmin_integral N, hmin_integral n]
      rw [← Finset.sum_Ico_eq_sub _ hnn]
    rw [← hIco, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact hint_sq_D k
  -- `E[min N T] → E[T]` by dominated convergence.
  have htendsto_min : Tendsto (fun N => ∫ ω, ((min N (T ω) : ℕ) : ℝ) ∂μ) atTop
      (𝓝 (∫ ω, (T ω : ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun ω => (T ω : ℝ))
    · intro N
      have hmeas : Measurable (fun ω => ((min N (T ω) : ℕ) : ℝ)) := by
        have h1 : Measurable (fun ω => min N (T ω)) :=
          measurable_const.min hT_meas
        exact Nat.cast_continuous.measurable.comp h1
      exact hmeas.aestronglyMeasurable
    · exact hT_int
    · intro N
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact Nat.cast_le.mpr (min_le_right _ _)
    · filter_upwards with ω
      apply Filter.Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [eventually_ge_atTop (T ω)] with N hN
      have hmin : min N (T ω) = T ω := by omega
      simp [hmin]
  -- Fatou: the `L²` tail `E[(S_T - S_{T ∧ n})²]` is small.
  have htail_bound : ∀ n, Integrable
        (fun ω => (waldStoppedLimit (X := X) (T := T) ω -
          waldStoppedSum (X := X) (T := T) n ω) ^ 2) μ ∧
      ∫ ω, (waldStoppedLimit (X := X) (T := T) ω -
          waldStoppedSum (X := X) (T := T) n ω) ^ 2 ∂μ ≤
        (∫ ω, (X 0 ω) ^ 2 ∂μ) *
          (∫ ω, (T ω : ℝ) ∂μ - ∫ ω, ((min n (T ω) : ℕ) : ℝ) ∂μ) := by
    intro n
    set F : ℕ → Ω → ℝ := fun N ω => (waldStoppedSum (X := X) (T := T) N ω -
      waldStoppedSum (X := X) (T := T) n ω) ^ 2 with hF
    set Glim : Ω → ℝ := fun ω => (waldStoppedLimit (X := X) (T := T) ω -
      waldStoppedSum (X := X) (T := T) n ω) ^ 2 with hG
    have hmeas_F : ∀ N, Measurable (F N) :=
      fun N => ((hmeas_stoppedSum N).sub (hmeas_stoppedSum n)).pow_const 2
    have hmeas_G : Measurable Glim :=
      (hmeas_stoppedLimit.sub (hmeas_stoppedSum n)).pow_const 2
    have htn : ∀ ω, Tendsto (fun N => F N ω) atTop (𝓝 (Glim ω)) := by
      intro ω
      apply Filter.Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [eventually_ge_atTop (T ω)] with N hN
      have hmin : min N (T ω) = T ω := by omega
      simp [hF, hG, waldStoppedSum, waldStoppedLimit, waldPartialSum, hmin]
    have hint_F : ∀ N, Integrable (F N) μ := by
      intro N
      have hEq : F N = fun ω => (waldStoppedSum (X := X) (T := T) N ω -
          waldStoppedSum (X := X) (T := T) n ω) ^ 2 := rfl
      rw [hEq]
      have hMem : MemLp (fun ω => waldStoppedSum (X := X) (T := T) N ω -
          waldStoppedSum (X := X) (T := T) n ω) 2 μ :=
        (hmem_stopped N).sub (hmem_stopped n)
      exact (memLp_two_iff_integrable_sq hMem.aestronglyMeasurable).mp hMem
    have hFatou := lintegral_liminf_le'
      (μ := μ) (f := fun N ω => ENNReal.ofReal (F N ω)) (u := atTop)
      (fun N => (ENNReal.measurable_ofReal.comp (hmeas_F N)).aemeasurable)
    have hliminf_L : ∫⁻ ω, Filter.liminf (fun N => ENNReal.ofReal (F N ω)) atTop ∂μ =
        ∫⁻ ω, ENNReal.ofReal (Glim ω) ∂μ := by
      congr 1
      funext ω
      exact (ENNReal.continuous_ofReal.tendsto _ |>.comp (htn ω)).liminf_eq
    have hliminf_R : Filter.liminf (fun N => ∫⁻ ω, ENNReal.ofReal (F N ω) ∂μ) atTop =
        ENNReal.ofReal ((∫ ω, (X 0 ω) ^ 2 ∂μ) *
          (∫ ω, (T ω : ℝ) ∂μ - ∫ ω, ((min n (T ω) : ℕ) : ℝ) ∂μ)) := by
      have hEv : (fun N => ∫⁻ ω, ENNReal.ofReal (F N ω) ∂μ) =ᶠ[atTop]
          (fun N => ENNReal.ofReal ((∫ ω, (X 0 ω) ^ 2 ∂μ) *
            (∫ ω, ((min N (T ω) : ℕ) : ℝ) ∂μ - ∫ ω, ((min n (T ω) : ℕ) : ℝ) ∂μ))) := by
        filter_upwards [eventually_ge_atTop n] with N hN
        rw [(ofReal_integral_eq_lintegral_ofReal (hint_F N) (ae_of_all _ (fun ω => sq_nonneg _))).symm]
        congr 1
        exact hsq_interval hN
      have hTend : Tendsto (fun N => ENNReal.ofReal ((∫ ω, (X 0 ω) ^ 2 ∂μ) *
          (∫ ω, ((min N (T ω) : ℕ) : ℝ) ∂μ - ∫ ω, ((min n (T ω) : ℕ) : ℝ) ∂μ))) atTop
          (𝓝 (ENNReal.ofReal ((∫ ω, (X 0 ω) ^ 2 ∂μ) *
            (∫ ω, (T ω : ℝ) ∂μ - ∫ ω, ((min n (T ω) : ℕ) : ℝ) ∂μ)))) :=
        (ENNReal.continuous_ofReal.tendsto _).comp
          ((htendsto_min.sub tendsto_const_nhds).const_mul (∫ ω, (X 0 ω) ^ 2 ∂μ))
      exact (Filter.Tendsto.congr' hEv.symm hTend).liminf_eq
    rw [hliminf_L, hliminf_R] at hFatou
    have hfinite : ∫⁻ ω, ENNReal.ofReal (Glim ω) ∂μ ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.ofReal_ne_top) hFatou
    have hint_G : Integrable Glim μ := by
      refine ⟨hmeas_G.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_enorm]
      have hEq : (fun ω => ‖Glim ω‖ₑ) = fun ω => ENNReal.ofReal (Glim ω) := by
        funext ω
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
      rw [hEq]
      exact lt_top_iff_ne_top.mpr hfinite
    refine ⟨hint_G, ?_⟩
    have hEq : ∫ ω, Glim ω ∂μ =
        (∫⁻ ω, ENNReal.ofReal (Glim ω) ∂μ).toReal := by
      rw [(ofReal_integral_eq_lintegral_ofReal hint_G (ae_of_all _ (fun ω => sq_nonneg _))).symm,
        ENNReal.toReal_ofReal (integral_nonneg (fun ω => sq_nonneg _))]
    rw [hEq]
    have hmin_int : Integrable (fun ω => ((min n (T ω) : ℕ) : ℝ)) μ := by
      have hmeas : Measurable (fun ω => ((min n (T ω) : ℕ) : ℝ)) := by
        have h1 : Measurable (fun ω => min n (T ω)) :=
          measurable_const.min hT_meas
        exact Nat.cast_continuous.measurable.comp h1
      apply Integrable.mono' hT_int hmeas.aestronglyMeasurable
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact Nat.cast_le.mpr (min_le_right _ _)
    have hdiff_nn : 0 ≤ ∫ ω, (T ω : ℝ) ∂μ - ∫ ω, ((min n (T ω) : ℕ) : ℝ) ∂μ := by
      have hle : ∫ ω, ((min n (T ω) : ℕ) : ℝ) ∂μ ≤ ∫ ω, (T ω : ℝ) ∂μ :=
        integral_mono_ae hmin_int hT_int (ae_of_all _ (fun ω =>
          Nat.cast_le.mpr (min_le_right n (T ω))))
      linarith
    have hbound := (ENNReal.toReal_le_toReal hfinite ENNReal.ofReal_ne_top).mpr hFatou
    rw [ENNReal.toReal_ofReal (mul_nonneg (integral_nonneg (fun ω => sq_nonneg _)) hdiff_nn)]
      at hbound
    exact hbound
  -- The tail tends to zero in `L²`.
  have htendsto_tail : Tendsto (fun n => ∫ ω,
      (waldStoppedLimit (X := X) (T := T) ω -
        waldStoppedSum (X := X) (T := T) n ω) ^ 2 ∂μ) atTop (𝓝 0) := by
    have hupper : Tendsto (fun n => (∫ ω, (X 0 ω) ^ 2 ∂μ) *
        (∫ ω, (T ω : ℝ) ∂μ - ∫ ω, ((min n (T ω) : ℕ) : ℝ) ∂μ)) atTop (𝓝 0) := by
      have hsub : Tendsto (fun n => ∫ ω, (T ω : ℝ) ∂μ -
          ∫ ω, ((min n (T ω) : ℕ) : ℝ) ∂μ) atTop
          (𝓝 (∫ ω, (T ω : ℝ) ∂μ - ∫ ω, (T ω : ℝ) ∂μ)) :=
        tendsto_const_nhds.sub htendsto_min
      have h0 : Tendsto (fun n => (∫ ω, (X 0 ω) ^ 2 ∂μ) *
          (∫ ω, (T ω : ℝ) ∂μ - ∫ ω, ((min n (T ω) : ℕ) : ℝ) ∂μ)) atTop
          (𝓝 ((∫ ω, (X 0 ω) ^ 2 ∂μ) * (∫ ω, (T ω : ℝ) ∂μ - ∫ ω, (T ω : ℝ) ∂μ))) :=
        hsub.const_mul _
      simpa using h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper ?_ ?_
    · intro n
      show (0 : ℝ) ≤ ∫ ω, (waldStoppedLimit (X := X) (T := T) ω -
          waldStoppedSum (X := X) (T := T) n ω) ^ 2 ∂μ
      exact integral_nonneg (fun ω => sq_nonneg _)
    · intro n
      show ∫ ω, (waldStoppedLimit (X := X) (T := T) ω -
          waldStoppedSum (X := X) (T := T) n ω) ^ 2 ∂μ ≤ _
      exact (htail_bound n).2
  -- `S_T` is square-integrable.
  have hmemLp_limit : MemLp (waldStoppedLimit (X := X) (T := T)) 2 μ := by
    have hEq : (fun ω => (waldStoppedLimit (X := X) (T := T) ω -
        waldStoppedSum (X := X) (T := T) 0 ω) ^ 2) =
        fun ω => (waldStoppedLimit (X := X) (T := T) ω) ^ 2 := by
      funext ω
      simp [waldStoppedSum, waldPartialSum]
    have hint : Integrable (fun ω => (waldStoppedLimit (X := X) (T := T) ω) ^ 2) μ := by
      rw [← hEq]
      exact (htail_bound 0).1
    exact (memLp_two_iff_integrable_sq hmeas_stoppedLimit.aestronglyMeasurable).mpr hint
  -- The cross term `E[S_{T ∧ n} (S_T - S_{T ∧ n})]` vanishes.
  have hcross_zero : ∀ n, ∫ ω, waldStoppedSum (X := X) (T := T) n ω *
      (waldStoppedLimit (X := X) (T := T) ω -
        waldStoppedSum (X := X) (T := T) n ω) ∂μ = 0 := by
    intro n
    -- Finite orthogonality: `E[S_{T ∧ n} (S_{T ∧ N} - S_{T ∧ n})] = 0` for `N ≥ n`.
    have hfinite_cross : ∀ {N : ℕ}, n ≤ N →
        ∫ ω, waldStoppedSum (X := X) (T := T) n ω *
          (waldStoppedSum (X := X) (T := T) N ω -
            waldStoppedSum (X := X) (T := T) n ω) ∂μ = 0 := by
      intro N hnn
      have hprod : (fun ω => waldStoppedSum (X := X) (T := T) n ω *
          (waldStoppedSum (X := X) (T := T) N ω -
            waldStoppedSum (X := X) (T := T) n ω)) =
          fun ω => ∑ j ∈ Finset.range n, ∑ k ∈ Finset.Ico n N,
            (waldStep (X := X) (T := T) j ω * waldStep (X := X) (T := T) k ω) := by
        funext ω
        rw [hdiff_pt hnn ω, waldSecond_stoppedSum_eq_sum_step]
        simp only [Finset.sum_apply]
        rw [Finset.sum_mul_sum]
      rw [hprod]
      have h1 : ∫ ω, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.Ico n N,
          (waldStep (X := X) (T := T) j ω * waldStep (X := X) (T := T) k ω) ∂μ = 0 := by
        refine (integral_finsetSum (Finset.range n) (fun j _ =>
          integrable_finsetSum (Finset.Ico n N) (fun k _ =>
            (show Integrable (fun ω => waldStep (X := X) (T := T) j ω *
              waldStep (X := X) (T := T) k ω) μ from
              (hmemLp_step j).integrable_mul (hmemLp_step k))))).trans ?_
        apply Finset.sum_eq_zero
        intro j hj
        refine (integral_finsetSum (Finset.Ico n N) (fun k _ =>
          (show Integrable (fun ω => waldStep (X := X) (T := T) j ω *
            waldStep (X := X) (T := T) k ω) μ from
            (hmemLp_step j).integrable_mul (hmemLp_step k)))).trans ?_
        apply Finset.sum_eq_zero
        intro k hk
        have hjk : j < k := by
          have hj' : j < n := Finset.mem_range.mp hj
          have hk' : n ≤ k := (Finset.mem_Ico.mp hk).1
          omega
        exact hcross hjk
      exact h1
    -- The tail cross term is controlled by Cauchy–Schwarz.
    have htail_cross_tendsto : Tendsto (fun N => ∫ ω,
        waldStoppedSum (X := X) (T := T) n ω *
          (waldStoppedLimit (X := X) (T := T) ω -
            waldStoppedSum (X := X) (T := T) N ω) ∂μ) atTop (𝓝 0) := by
      have hbound : ∀ N, |∫ ω, waldStoppedSum (X := X) (T := T) n ω *
          (waldStoppedLimit (X := X) (T := T) ω -
            waldStoppedSum (X := X) (T := T) N ω) ∂μ| ≤
          Real.sqrt ((∫ ω, (waldStoppedSum (X := X) (T := T) n ω) ^ 2 ∂μ) *
            (∫ ω, (waldStoppedLimit (X := X) (T := T) ω -
              waldStoppedSum (X := X) (T := T) N ω) ^ 2 ∂μ)) := by
        intro N
        have hmem_diff : MemLp (fun ω => waldStoppedLimit (X := X) (T := T) ω -
            waldStoppedSum (X := X) (T := T) N ω) 2 μ := hmemLp_limit.sub (hmem_stopped N)
        have hCS := waldSecond_cauchy_schwarz_sq (μ := μ) (hmem_stopped n) hmem_diff
        have hsq : Real.sqrt ((∫ ω, waldStoppedSum (X := X) (T := T) n ω *
            (waldStoppedLimit (X := X) (T := T) ω -
              waldStoppedSum (X := X) (T := T) N ω) ∂μ) ^ 2) ≤
              Real.sqrt ((∫ ω, (waldStoppedSum (X := X) (T := T) n ω) ^ 2 ∂μ) *
                (∫ ω, (waldStoppedLimit (X := X) (T := T) ω -
                  waldStoppedSum (X := X) (T := T) N ω) ^ 2 ∂μ)) :=
          Real.sqrt_le_sqrt hCS
        rwa [Real.sqrt_sq_eq_abs] at hsq
      have hsqrt_tendsto : Tendsto (fun N => Real.sqrt
          ((∫ ω, (waldStoppedSum (X := X) (T := T) n ω) ^ 2 ∂μ) *
            (∫ ω, (waldStoppedLimit (X := X) (T := T) ω -
              waldStoppedSum (X := X) (T := T) N ω) ^ 2 ∂μ))) atTop (𝓝 0) := by
        have hmul : Tendsto (fun N => (∫ ω, (waldStoppedSum (X := X) (T := T) n ω) ^ 2 ∂μ) *
            (∫ ω, (waldStoppedLimit (X := X) (T := T) ω -
              waldStoppedSum (X := X) (T := T) N ω) ^ 2 ∂μ)) atTop (𝓝 0) := by
          have h0 : (0 : ℝ) = (∫ ω, (waldStoppedSum (X := X) (T := T) n ω) ^ 2 ∂μ) * 0 := by
            simp
          rw [h0]
          exact tendsto_const_nhds.mul htendsto_tail
        have h := (Real.continuous_sqrt.tendsto 0).comp hmul
        rw [Real.sqrt_zero] at h
        exact h
      have hneg : Tendsto (fun N => -Real.sqrt
          ((∫ ω, (waldStoppedSum (X := X) (T := T) n ω) ^ 2 ∂μ) *
            (∫ ω, (waldStoppedLimit (X := X) (T := T) ω -
              waldStoppedSum (X := X) (T := T) N ω) ^ 2 ∂μ))) atTop (𝓝 0) := by
        simpa using hsqrt_tendsto.neg
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hneg hsqrt_tendsto
        (fun N => neg_le_of_abs_le (hbound N)) (fun N => le_of_abs_le (hbound N))
    -- The total cross term is the sum of the finite and tail terms.
    have hEq : (fun _ : ℕ => ∫ ω, waldStoppedSum (X := X) (T := T) n ω *
        (waldStoppedLimit (X := X) (T := T) ω -
          waldStoppedSum (X := X) (T := T) n ω) ∂μ) =ᶠ[atTop]
        (fun N => ∫ ω, waldStoppedSum (X := X) (T := T) n ω *
          (waldStoppedLimit (X := X) (T := T) ω -
            waldStoppedSum (X := X) (T := T) N ω) ∂μ) := by
      filter_upwards [eventually_ge_atTop n] with N hN
      have hint1 : Integrable (fun ω => waldStoppedSum (X := X) (T := T) n ω *
          (waldStoppedSum (X := X) (T := T) N ω -
            waldStoppedSum (X := X) (T := T) n ω)) μ :=
        (hmem_stopped n).integrable_mul ((hmem_stopped N).sub (hmem_stopped n))
      have hint2 : Integrable (fun ω => waldStoppedSum (X := X) (T := T) n ω *
          (waldStoppedLimit (X := X) (T := T) ω -
            waldStoppedSum (X := X) (T := T) N ω)) μ :=
        (hmem_stopped n).integrable_mul (hmemLp_limit.sub (hmem_stopped N))
      have hsplit : (fun ω => waldStoppedSum (X := X) (T := T) n ω *
          (waldStoppedLimit (X := X) (T := T) ω -
            waldStoppedSum (X := X) (T := T) n ω)) =
          fun ω => waldStoppedSum (X := X) (T := T) n ω *
            (waldStoppedSum (X := X) (T := T) N ω -
              waldStoppedSum (X := X) (T := T) n ω) +
            waldStoppedSum (X := X) (T := T) n ω *
              (waldStoppedLimit (X := X) (T := T) ω -
                waldStoppedSum (X := X) (T := T) N ω) := by
        funext ω; ring
      rw [hsplit]
      exact (integral_add hint1 hint2).trans (by rw [hfinite_cross hN]; simp)
    have hconst : Tendsto (fun _ : ℕ => ∫ ω, waldStoppedSum (X := X) (T := T) n ω *
        (waldStoppedLimit (X := X) (T := T) ω -
          waldStoppedSum (X := X) (T := T) n ω) ∂μ) atTop (𝓝 0) :=
      Filter.Tendsto.congr' hEq.symm htail_cross_tendsto
    exact tendsto_const_nhds_iff.mp hconst
  -- Assemble: `E[S_T²] = E[S_{T ∧ n}²] + E[(S_T - S_{T ∧ n})²]` for every `n`,
  -- then let `n → ∞`.
  have hdecomp : ∀ n, ∫ ω, (waldStoppedLimit (X := X) (T := T) ω) ^ 2 ∂μ =
      ∫ ω, (waldStoppedSum (X := X) (T := T) n ω) ^ 2 ∂μ +
        ∫ ω, (waldStoppedLimit (X := X) (T := T) ω -
          waldStoppedSum (X := X) (T := T) n ω) ^ 2 ∂μ := by
    intro n
    have hmem_diff : MemLp (fun ω => waldStoppedLimit (X := X) (T := T) ω -
        waldStoppedSum (X := X) (T := T) n ω) 2 μ := hmemLp_limit.sub (hmem_stopped n)
    have hsplit : (fun ω => (waldStoppedLimit (X := X) (T := T) ω) ^ 2) =
        fun ω => (waldStoppedSum (X := X) (T := T) n ω +
          (waldStoppedLimit (X := X) (T := T) ω -
            waldStoppedSum (X := X) (T := T) n ω)) ^ 2 := by
      funext ω; ring
    rw [hsplit, waldSecond_integral_add_sq (hmem_stopped n) hmem_diff, hcross_zero n]
    ring
  have htotal : Tendsto (fun n : ℕ => ∫ ω, (waldStoppedLimit (X := X) (T := T) ω) ^ 2 ∂μ)
      atTop (𝓝 ((∫ ω, (X 0 ω) ^ 2 ∂μ) * (∫ ω, (T ω : ℝ) ∂μ))) := by
    have hsum_tendsto : Tendsto (fun n => ∫ ω,
        (waldStoppedSum (X := X) (T := T) n ω) ^ 2 ∂μ +
          ∫ ω, (waldStoppedLimit (X := X) (T := T) ω -
            waldStoppedSum (X := X) (T := T) n ω) ^ 2 ∂μ) atTop
        (𝓝 ((∫ ω, (X 0 ω) ^ 2 ∂μ) * (∫ ω, (T ω : ℝ) ∂μ) + 0)) := by
      apply Tendsto.add _ htendsto_tail
      have hEq : (fun n => ∫ ω, (waldStoppedSum (X := X) (T := T) n ω) ^ 2 ∂μ) =
          fun n => (∫ ω, (X 0 ω) ^ 2 ∂μ) * ∫ ω, ((min n (T ω) : ℕ) : ℝ) ∂μ :=
        funext hsq_stopped
      rw [hEq]
      have hmul : Tendsto (fun n => (∫ ω, (X 0 ω) ^ 2 ∂μ) *
          ∫ ω, ((min n (T ω) : ℕ) : ℝ) ∂μ) atTop
          (𝓝 ((∫ ω, (X 0 ω) ^ 2 ∂μ) * (∫ ω, (T ω : ℝ) ∂μ))) :=
        tendsto_const_nhds.mul htendsto_min
      exact hmul
    have hEq : (fun _ : ℕ => ∫ ω, (waldStoppedLimit (X := X) (T := T) ω) ^ 2 ∂μ) =
        fun n => ∫ ω, (waldStoppedSum (X := X) (T := T) n ω) ^ 2 ∂μ +
          ∫ ω, (waldStoppedLimit (X := X) (T := T) ω -
            waldStoppedSum (X := X) (T := T) n ω) ^ 2 ∂μ := funext (fun n => hdecomp n)
    rw [hEq]
    simpa using hsum_tendsto
  have hfinal : ∫ ω, (waldStoppedLimit (X := X) (T := T) ω) ^ 2 ∂μ =
      (∫ ω, (X 0 ω) ^ 2 ∂μ) * (∫ ω, (T ω : ℝ) ∂μ) :=
    tendsto_const_nhds_iff.mp htotal
  have hGoal : (fun ω => (∑ i ∈ Finset.range (T ω), X i ω) ^ 2) =
      fun ω => (waldStoppedLimit (X := X) (T := T) ω) ^ 2 := by
    funext ω
    rfl
  rw [hGoal]
  exact hfinal

end MeasureTheory
