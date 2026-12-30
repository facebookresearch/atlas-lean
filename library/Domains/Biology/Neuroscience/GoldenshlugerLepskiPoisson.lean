/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Process.PoissonProcess
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Algebra.Order.Floor.Ring
import MathlibExt.Probability.Process.PoissonPointProcess
import MathlibExt.Probability.Distributions.PoissonKernel
import MathlibExt.Probability.Statistics.Assouad
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import MathlibExt.MeasureTheory.Integral.YoungConvolution
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Probability.Independence.Process.Basic
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Goldenshluger–Lepski estimation of a Poisson intensity

Kernel estimators of the intensity of `n` independent Poisson processes on `[0, Tmax]`, with the
bandwidth selected from the data by the Goldenshluger–Lepski rule. The module defines the
observations, the estimator, the random penalty and the selection rule, and proves the oracle
inequality and the adaptive Sobolev rate of the selected estimator.

## Main definitions

All names are in the namespace `WantedExt.Biology.GoldenshlugerLepskiPoissonWanted`.

* `PoissonObservations`: independent inhomogeneous Poisson observations as lists of spike times.
* `kernelEstimate`, `penalty`, `discrepancy`: the estimator, `pen(h)` and `A(h)`.
* `IsGLSelector`: a measurable rule that almost surely minimizes `A(h) + pen(h)` over the family.
* `UniformRiskBound`: such a rule exists, and the risk bound holds for every such rule.

## Main results

* `WantedExt.Biology.GoldenshlugerLepskiPoissonWanted.gl_oracle_inequality_and_adaptive_rate`: the
  oracle inequality for every nonempty subfamily of the reciprocal grid, and the rate
  `n^(-2r/(2r+1))` over the full grid, for a kernel of order at least `r ≥ 1` and an intensity
  whose weak `r`-th derivative is in `L²`.

## Proof outline

* The superposed points form a Poisson point process with intensity `n λ`, because independent
  increments determine the law of a random finite measure on the half-line.
* Given their number, the points are independent, and a recursion bounds the sixth moment of the
  centred squared norm of a sum of independent centred translates of `K_h` in `L²` (subtracting
  the mean `q` from each translate before taking the squared norm, then centring the squared norm).
  This controls the mean of the part of the squared deviation above the squared penalty, summed
  over the grid.
* On each path, the minimizing property bounds the loss of the selected estimator by the bias, the
  penalty and the largest deviation in excess of the penalty.
* The bias of a kernel of order `r` is at most a constant times `h ^ r`, by testing against smooth
  compactly supported functions and a Taylor bound for the resulting function of the translation.

Source: proof derived here for the oracle inequality and adaptive rate stated in
`WantedExt.Biology.GoldenshlugerLepskiPoissonWanted` (P. Reynaud-Bouret, V. Rivoirard,
F. Grammont and C. Tuleau-Malot, "Goodness-of-fit tests and nonparametric adaptive estimation for
spike train analysis", Journal of Mathematical Neuroscience 4 (2014), 3,
Section 3.2.1, equations (11)–(13) and Theorem 2 (not read; unverified)).
-/

@[expose] public section

namespace WantedExt.Biology.GoldenshlugerLepskiPoissonWanted

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Convolution

/-- The real value of the finite `Lᵖ` norm used in the oracle and penalty. -/
noncomputable def lpNorm (f : ℝ → ℝ) (p : ℝ≥0∞) : ℝ :=
  (eLpNorm f p volume).toReal

/-- The rescaled kernel `K_h(x) = K(x / h) / h`. -/
noncomputable def scaledKernel (K : ℝ → ℝ) (h : ℝ) (x : ℝ) : ℝ := K (x / h) / h

/-- Cumulative intensity `Λ(t) = max(0, ∫_{[0, t]} λ(x) dx)` for `t ≥ 0`, used as a deterministic
change of time of a unit-rate process. -/
noncomputable def cumulativeIntensity (intensity : ℝ → ℝ) (t : ℝ≥0) : ℝ≥0 :=
  Real.toNNReal (∫ x in Set.Icc 0 (t : ℝ), intensity x)

/-- Independent Poisson observations on `[0, Tmax]`, represented by finite lists of spike times.
The clocks use the existing homogeneous `IsPoissonProcess`; cumulative intensity supplies
inhomogeneous time. Superposition is the sum of the observations, as in `IsPoissonProcess.add`.
Only the first `count i ω` entries of each list are observed. -/
def PoissonObservations {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (n : ℕ) (intensity : ℝ → ℝ) (Tmax : ℝ)
    (clock : Fin n → ℝ≥0 → Ω → ℕ) (count : Fin n → Ω → ℕ)
    (spike : Fin n → ℕ → Ω → ℝ) : Prop :=
  (∀ i, IsPoissonProcess (clock i) 1 P) ∧
    iIndepFun (fun i ω t ↦ clock i t ω) P ∧
    ∀ i, Measurable (count i) ∧ (∀ j, Measurable (spike i j)) ∧
      ∀ᵐ ω ∂P,
        (∀ j < count i ω, spike i j ω ∈ Set.Icc 0 Tmax) ∧
        ∀ t : ℝ≥0,
          ((Finset.range (count i ω)).filter fun j ↦ spike i j ω ≤ (t : ℝ)).card =
            clock i (cumulativeIntensity intensity t) ω

/-- Total number of points in the superposed observation on `[0, Tmax]`. -/
def totalCount {Ω : Type*} {n : ℕ} (count : Fin n → Ω → ℕ) (ω : Ω) : ℕ :=
  ∑ i, count i ω

/-- Kernel estimate from the superposition of the `n` observations: `(1 / n) Σ_T K_h(x - T)`,
summed over all observed points `T` of the `n` processes, with `K_h(y) = K(y / h) / h`
(the value is `0` when `n = 0`). -/
noncomputable def kernelEstimate {Ω : Type*} {n : ℕ} (K : ℝ → ℝ)
    (count : Fin n → Ω → ℕ) (spike : Fin n → ℕ → Ω → ℝ)
    (h : ℝ) (ω : Ω) (x : ℝ) : ℝ :=
  (∑ i, ∑ j ∈ Finset.range (count i ω), scaledKernel K h (x - spike i j ω)) / n

/-- The random Goldenshluger–Lepski penalty `pen(h) = (1 + η)(1 + ‖K‖₁)‖K‖₂ √N / (n √h)`, where `N`
is the total number of observed points of the `n` processes (the value is `0` when `n = 0` or
`h ≤ 0`). -/
noncomputable def penalty {Ω : Type*} {n : ℕ} (K : ℝ → ℝ) (η : ℝ)
    (count : Fin n → Ω → ℕ) (h : ℝ) (ω : Ω) : ℝ :=
  (1 + η) * (1 + lpNorm K 1) * lpNorm K 2 * Real.sqrt (totalCount count ω) /
    ((n : ℝ) * Real.sqrt h)

/-- For a finite family `H` of bandwidths, `A(h)` is the supremum over `h' ∈ H` of
`max(0, ‖K_h ⋆ λ̂_{h'} - λ̂_{h'}‖₂ - pen(h'))`, where `λ̂_{h'}` is the kernel estimate with
bandwidth `h'` and `pen` is the penalty: the positive part of the discrepancy between double
and single smoothing, minus the penalty (the value is `0` when `H` is empty). -/
noncomputable def discrepancy {Ω : Type*} {n : ℕ} (K : ℝ → ℝ) (η : ℝ)
    (H : Finset ℝ) (count : Fin n → Ω → ℕ) (spike : Fin n → ℕ → Ω → ℝ)
    (h : ℝ) (ω : Ω) : ℝ :=
  sSup {a | ∃ h' ∈ H,
    a = max 0 (lpNorm
      ((scaledKernel K h ⋆ kernelEstimate K count spike h' ω) -
        kernelEstimate K count spike h' ω) 2 - penalty K η count h' ω)}

/-- Any measurable tie-breaking rule that minimizes discrepancy plus penalty. -/
def IsGLSelector {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (K : ℝ → ℝ) (η : ℝ) (H : Finset ℝ) (count : Fin n → Ω → ℕ)
    (spike : Fin n → ℕ → Ω → ℝ) (hhat : Ω → ℝ) : Prop :=
  Measurable hhat ∧ ∀ᵐ ω ∂P, hhat ω ∈ H ∧ ∀ h ∈ H,
    discrepancy K η H count spike (hhat ω) ω + penalty K η count (hhat ω) ω ≤
      discrepancy K η H count spike h ω + penalty K η count h ω

/-- Squared `L²` risk, with its possible infinite value retained. -/
noncomputable def glRisk {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (K intensity : ℝ → ℝ) (count : Fin n → Ω → ℕ) (spike : Fin n → ℕ → Ω → ℝ)
    (hhat : Ω → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, eLpNorm (kernelEstimate K count spike (hhat ω) ω - intensity) 2 volume ^ 2 ∂P

/-- Bias squared plus the variance term for a fixed bandwidth. -/
noncomputable def oracleValue (K intensity : ℝ → ℝ) (n : ℕ) (h : ℝ) : ℝ :=
  lpNorm ((scaledKernel K h ⋆ intensity) - intensity) 2 ^ 2 +
    lpNorm intensity 1 * lpNorm K 2 ^ 2 / ((n : ℝ) * h)

/-- The full grid of reciprocal integers bounded by `δ n`. -/
noncomputable def reciprocalGrid (δ : ℝ) (n : ℕ) : Finset ℝ :=
  (Finset.Icc 1 (Nat.floor (δ * n))).image fun D : ℕ ↦ (D : ℝ)⁻¹

/-- Kernel order at least `r`: vanishing moments below `r` and a finite absolute `r`-th moment.
Normalization and `L¹ ∩ L²` membership are imposed in the theorem. -/
def KernelOrderAtLeast (K : ℝ → ℝ) (r : ℕ) : Prop :=
  Integrable (fun x ↦ |x| ^ r * |K x|) volume ∧
    ∀ j : ℕ, 0 < j → j < r → (∫ x, x ^ j * K x) = 0

/-- The distributional `r`-th derivative is represented by an `L²` function. Test functions are
smooth and compactly supported; this includes the classical Sobolev smoothness assumption. -/
def HasL2Derivative (intensity : ℝ → ℝ) (r : ℕ) : Prop :=
  ∃ g : ℝ → ℝ, MemLp g 2 volume ∧
    ∀ φ : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
      (∫ x, intensity x * iteratedDeriv r φ x) = (-1 : ℝ) ^ r * ∫ x, g x * φ x

/-- Existence of a measurable minimizing rule and a risk bound for every such rule, uniformly
over probability spaces and observations. -/
def UniformRiskBound (K intensity : ℝ → ℝ) (Tmax η : ℝ) (n : ℕ) (H : Finset ℝ)
    (bound : ℝ) : Prop :=
  ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (clock : Fin n → ℝ≥0 → Ω → ℕ) (count : Fin n → Ω → ℕ)
    (spike : Fin n → ℕ → Ω → ℝ),
    PoissonObservations P n intensity Tmax clock count spike →
    (∃ hhat : Ω → ℝ, IsGLSelector P K η H count spike hhat) ∧
      ∀ hhat : Ω → ℝ, IsGLSelector P K η H count spike hhat →
        glRisk P K intensity count spike hhat ≤ ENNReal.ofReal bound

/-! ### A sixth-moment recursion for centred sums in a Hilbert space -/

private lemma cube_increment_le {R z d : ℝ} (hR : 0 ≤ R) (hd : d ^ 2 ≤ 48 * (R + z ^ 2)) :
    (R + (z + d) ^ 2) ^ 3 ≤ (R + z ^ 2) ^ 3 + 6 * (R + z ^ 2) ^ 2 * z * d +
      10403 * (R + z ^ 2) ^ 2 * d ^ 2 := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = R + z ^ 2 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = 2 * z * d + d ^ 2 := ⟨_, rfl⟩
  have h4 : R + (z + d) ^ 2 = Q + w := by rw [hQ, hw]; ring
  rw [h4, ← hQ]
  rw [← hQ] at hd
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have hzQ : z ^ 2 ≤ Q := by rw [hQ]; linarith
  have h1 : w ^ 2 ≤ 104 * Q * d ^ 2 := by
    have h : w ^ 2 = (2 * z + d) ^ 2 * d ^ 2 := by rw [hw]; ring
    have h' : (2 * z + d) ^ 2 ≤ 104 * Q := by nlinarith [sq_nonneg (2 * z - d)]
    rw [h]
    exact mul_le_mul_of_nonneg_right h' (sq_nonneg d)
  have h2 : w ≤ 97 * Q := by rw [hw]; nlinarith [sq_nonneg (z - d)]
  have h3 : w * w ^ 2 ≤ 97 * Q * w ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg w)
  have h5 : 100 * Q * w ^ 2 ≤ 100 * Q * (104 * Q * d ^ 2) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h6 : (Q + w) ^ 3 = Q ^ 3 + 3 * Q ^ 2 * w + 3 * Q * w ^ 2 + w * w ^ 2 := by ring
  have h7 : 3 * Q ^ 2 * w = 6 * Q ^ 2 * z * d + 3 * Q ^ 2 * d ^ 2 := by rw [hw]; ring
  have h8 : 100 * Q * (104 * Q * d ^ 2) = 10400 * Q ^ 2 * d ^ 2 := by ring
  rw [h6, h7]
  linarith

section SixthMoment

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} {ζ : E → H} {τ κ : ℝ} {q : H}

local notation "⟪" x ", " y "⟫" => inner ℝ x y

omit [InnerProductSpace ℝ H] in
private lemma integrable_of_norm_sq [IsFiniteMeasure ν] (hζ : StronglyMeasurable ζ)
    (hτ : ∀ t, ‖ζ t‖ ^ 2 = τ) : Integrable ζ ν :=
  Integrable.of_bound hζ.aestronglyMeasurable (√τ) <| ae_of_all _ fun t ↦
    Real.le_sqrt_of_sq_le (hτ t).le

private lemma integrable_inner_sq [IsFiniteMeasure ν] (hζ : StronglyMeasurable ζ)
    (hτ : ∀ t, ‖ζ t‖ ^ 2 = τ) (v : H) : Integrable (fun t ↦ ⟪v, ζ t⟫ ^ 2) ν := by
  refine Integrable.of_bound
    ((stronglyMeasurable_const.inner hζ).pow 2).aestronglyMeasurable (‖v‖ ^ 2 * τ) <|
    ae_of_all _ fun t ↦ ?_
  rw [Real.norm_of_nonneg (sq_nonneg _), ← hτ t, ← mul_pow, ← sq_abs]
  gcongr
  exact abs_real_inner_le_norm v (ζ t)

private lemma norm_sq_mean_le [IsProbabilityMeasure ν] (hζ : StronglyMeasurable ζ)
    (hτ : ∀ t, ‖ζ t‖ ^ 2 = τ) (hq : ∀ v, ∫ t, ⟪v, ζ t⟫ ∂ν = ⟪v, q⟫) : ‖q‖ ^ 2 ≤ τ := by
  have hb : ∀ t, ⟪q, ζ t⟫ ≤ (‖q‖ ^ 2 + τ) / 2 := fun t ↦ by
    have h := real_inner_le_norm q (ζ t)
    nlinarith [sq_nonneg (‖q‖ - ‖ζ t‖), hτ t]
  have h := integral_mono ((integrable_of_norm_sq (ν := ν) hζ hτ).const_inner q)
    (integrable_const ((‖q‖ ^ 2 + τ) / 2)) hb
  rw [hq, real_inner_self_eq_norm_sq, integral_const, probReal_univ, one_smul] at h
  linarith

private lemma sixth_moment_step [IsProbabilityMeasure ν] (hζ : StronglyMeasurable ζ)
    (hτ : ∀ t, ‖ζ t‖ ^ 2 = τ) (hq : ∀ v, ∫ t, ⟪v, ζ t⟫ ∂ν = ⟪v, q⟫) (hκ0 : 0 ≤ κ)
    (hκ : ∀ v, ∫ t, ⟪v, ζ t⟫ ^ 2 ∂ν ≤ κ * ‖v‖ ^ 2) {R A : ℝ} (hA : 124836 ≤ A) {m M : ℕ}
    (hm : m < M)
    (hR : κ ^ 2 * M ^ 2 + κ * τ * M ^ 2 + M * τ ^ 2 ≤ R) (w : H) :
    ∫⁻ t, ENNReal.ofReal
        ((R + (‖w + (ζ t - q)‖ ^ 2 - (m + 1) * (τ - ‖q‖ ^ 2)) ^ 2) ^ 3) ∂ν ≤
      ENNReal.ofReal
        ((1 + A / M) * (R + (‖w‖ ^ 2 - m * (τ - ‖q‖ ^ 2)) ^ 2) ^ 3) := by
  have hqτ := norm_sq_mean_le hζ hτ hq
  have hτ0 : 0 ≤ τ := (sq_nonneg _).trans hqτ
  have hM : (m : ℝ) + 1 ≤ M := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hM0 : (0 : ℝ) < M := by linarith
  obtain ⟨z, hz⟩ : ∃ z, z = ‖w‖ ^ 2 - m * (τ - ‖q‖ ^ 2) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = w - q := ⟨_, rfl⟩
  have hexp : ∀ t, ‖w + (ζ t - q)‖ ^ 2 - (m + 1) * (τ - ‖q‖ ^ 2) =
      z + 2 * (⟪u, ζ t⟫ - ⟪u, q⟫) := fun t ↦ by
    rw [norm_add_sq_real, norm_sub_sq_real, hτ t, hz, hu]
    simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq]
    rw [real_inner_comm q (ζ t)]
    ring
  have hu2 : ‖u‖ ^ 2 ≤ 2 * |z| + 2 * M * τ := by
    have h1 : ‖u‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 + 2 * ‖q‖ ^ 2 := by
      have := norm_sub_le w q
      rw [← hu] at this
      nlinarith [sq_nonneg (‖w‖ - ‖q‖), norm_nonneg u, norm_nonneg w, norm_nonneg q]
    have h2 : ‖w‖ ^ 2 ≤ |z| + m * τ := by
      have := le_abs_self z
      nlinarith [mul_nonneg hm0 (sq_nonneg ‖q‖)]
    nlinarith [mul_le_mul_of_nonneg_right hM hτ0]
  have hR0 : M * τ ^ 2 ≤ R := by
    have : 0 ≤ κ ^ 2 * M ^ 2 + κ * τ * M ^ 2 := by positivity
    linarith
  have hR1 : κ ^ 2 * M ^ 2 + κ * τ * M ^ 2 ≤ R := by
    have : 0 ≤ M * τ ^ 2 := by positivity
    linarith
  have hRnn : 0 ≤ R := le_trans (by positivity) hR0
  have hd : ∀ t, (2 * (⟪u, ζ t⟫ - ⟪u, q⟫)) ^ 2 ≤ 48 * (R + z ^ 2) := fun t ↦ by
    have h1 : ‖ζ t - q‖ ^ 2 ≤ 4 * τ := by
      have := norm_sub_le (ζ t) q
      nlinarith [sq_nonneg (‖ζ t‖ - ‖q‖), norm_nonneg (ζ t - q), norm_nonneg (ζ t),
        norm_nonneg q, hτ t]
    have h2 : (⟪u, ζ t⟫ - ⟪u, q⟫) ^ 2 ≤ ‖u‖ ^ 2 * ‖ζ t - q‖ ^ 2 := by
      rw [← inner_sub_right, ← mul_pow, ← sq_abs]
      gcongr
      exact abs_real_inner_le_norm u _
    have h3 : ‖u‖ ^ 2 * ‖ζ t - q‖ ^ 2 ≤ (2 * |z| + 2 * M * τ) * (4 * τ) :=
      mul_le_mul hu2 h1 (sq_nonneg _) (by positivity)
    have h4 : τ ^ 2 ≤ M * τ ^ 2 := by nlinarith [sq_nonneg τ]
    nlinarith [sq_nonneg (|z| - τ), sq_abs z]
  have hi1 : Integrable (fun t ↦ ⟪u, ζ t⟫) ν := (integrable_of_norm_sq hζ hτ).const_inner u
  have hi2 := integrable_inner_sq (ν := ν) hζ hτ u
  have hi3 : Integrable (fun t ↦ (2 * (⟪u, ζ t⟫ - ⟪u, q⟫)) ^ 2) ν := by
    refine ((hi2.const_mul 4).sub ((hi1.const_mul (8 * ⟪u, q⟫)).sub
      (integrable_const (4 * ⟪u, q⟫ ^ 2)))).congr (ae_of_all _ fun t ↦ ?_)
    simp only [Pi.sub_apply]
    ring
  have hE1 : ∫ t, 2 * (⟪u, ζ t⟫ - ⟪u, q⟫) ∂ν = 0 := by
    rw [integral_const_mul, integral_sub hi1 (integrable_const _), hq, integral_const,
      probReal_univ, one_smul, sub_self, mul_zero]
  have hE2 : ∫ t, (2 * (⟪u, ζ t⟫ - ⟪u, q⟫)) ^ 2 ∂ν ≤ 4 * (κ * ‖u‖ ^ 2) := by
    have h1 : ∀ t, (2 * (⟪u, ζ t⟫ - ⟪u, q⟫)) ^ 2 =
        4 * ⟪u, ζ t⟫ ^ 2 - (8 * ⟪u, q⟫ * ⟪u, ζ t⟫ - 4 * ⟪u, q⟫ ^ 2) := fun t ↦ by ring
    have hi4 : Integrable (fun t ↦ 8 * ⟪u, q⟫ * ⟪u, ζ t⟫ - 4 * ⟪u, q⟫ ^ 2) ν :=
      (hi1.const_mul _).sub (integrable_const _)
    simp_rw [h1]
    rw [integral_sub (hi2.const_mul 4) hi4,
      integral_sub (hi1.const_mul _) (integrable_const _), integral_const_mul,
      integral_const_mul, hq, integral_const, probReal_univ, one_smul]
    nlinarith [hκ u, sq_nonneg ⟪u, q⟫]
  have hE3 : ∫ t, (2 * (⟪u, ζ t⟫ - ⟪u, q⟫)) ^ 2 ∂ν ≤ 12 * (R + z ^ 2) / M := by
    rw [le_div_iff₀ hM0]
    have h1 : 4 * (κ * ‖u‖ ^ 2) * M ≤ 4 * (κ * (2 * |z| + 2 * M * τ)) * M := by gcongr
    have h2 : 4 * (κ * (2 * |z| + 2 * M * τ)) * M ≤ 12 * (R + z ^ 2) := by
      nlinarith [sq_nonneg (|z| - κ * M), sq_abs z, sq_nonneg (κ * M)]
    exact ((mul_le_mul_of_nonneg_right hE2 hM0.le).trans h1).trans h2
  have hQ0 : 0 ≤ R + z ^ 2 := by positivity
  have hg1 : Integrable (fun t ↦ 6 * (R + z ^ 2) ^ 2 * z * (2 * (⟪u, ζ t⟫ - ⟪u, q⟫))) ν :=
    ((hi1.sub (integrable_const _)).const_mul 2).const_mul _
  have hg2 : Integrable (fun t ↦ (R + z ^ 2) ^ 3 +
      6 * (R + z ^ 2) ^ 2 * z * (2 * (⟪u, ζ t⟫ - ⟪u, q⟫))) ν := (integrable_const _).add hg1
  have hg3 : Integrable (fun t ↦ 10403 * (R + z ^ 2) ^ 2 *
      (2 * (⟪u, ζ t⟫ - ⟪u, q⟫)) ^ 2) ν := hi3.const_mul _
  have hg4 : Integrable (fun t ↦ (R + z ^ 2) ^ 3 +
      6 * (R + z ^ 2) ^ 2 * z * (2 * (⟪u, ζ t⟫ - ⟪u, q⟫)) +
      10403 * (R + z ^ 2) ^ 2 * (2 * (⟪u, ζ t⟫ - ⟪u, q⟫)) ^ 2) ν := hg2.add hg3
  have hle := fun t ↦ cube_increment_le hRnn (hd t)
  simp_rw [hexp]
  rw [← hz]
  refine (lintegral_mono fun t ↦ ENNReal.ofReal_le_ofReal (hle t)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hg4
    (ae_of_all _ fun t ↦ le_trans (by positivity) (hle t))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_add hg2 hg3, integral_add (integrable_const _) hg1,
    integral_const, probReal_univ, one_smul, integral_const_mul, hE1,
    integral_const_mul, mul_zero, add_zero]
  calc (R + z ^ 2) ^ 3 + 10403 * (R + z ^ 2) ^ 2 * ∫ t, (2 * (⟪u, ζ t⟫ - ⟪u, q⟫)) ^ 2 ∂ν
      ≤ (R + z ^ 2) ^ 3 + 10403 * (R + z ^ 2) ^ 2 * (12 * (R + z ^ 2) / M) := by gcongr
    _ = (1 + 124836 / M) * (R + z ^ 2) ^ 3 := by ring
    _ ≤ (1 + A / M) * (R + z ^ 2) ^ 3 := by gcongr

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
private lemma lintegral_pi_succ [IsProbabilityMeasure ν] {m : ℕ} {G : E × (Fin m → E) → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ x : Fin (m + 1) → E, G (x 0, fun i ↦ x (Fin.succAbove 0 i)) ∂(Measure.pi fun _ ↦ ν) =
      ∫⁻ y : Fin m → E, ∫⁻ t, G (t, y) ∂ν ∂(Measure.pi fun _ ↦ ν) := by
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ν) 0
  rw [← lintegral_prod_symm' _ hG, ← he.lintegral_comp hG]
  rfl

omit [InnerProductSpace ℝ H] in
private lemma measurable_sixth_potential (hζ : StronglyMeasurable ζ) (m : ℕ) (R s : ℝ) (q : H) :
    Measurable fun p : E × (Fin m → E) ↦ ENNReal.ofReal
      ((R + (‖(∑ i, (ζ (p.2 i) - q)) + (ζ p.1 - q)‖ ^ 2 - s) ^ 2) ^ 3) := by
  have h1 : ∀ i, StronglyMeasurable fun p : E × (Fin m → E) ↦ ζ (p.2 i) - q := fun i ↦
    (hζ.comp_measurable ((measurable_pi_apply i).comp measurable_snd)).sub
      stronglyMeasurable_const
  have h2 : StronglyMeasurable fun p : E × (Fin m → E) ↦ ζ p.1 - q :=
    (hζ.comp_measurable measurable_fst).sub stronglyMeasurable_const
  have h3 : StronglyMeasurable fun p : E × (Fin m → E) ↦ ∑ i, (ζ (p.2 i) - q) :=
    Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ h1 i
  have h4 : Measurable fun p : E × (Fin m → E) ↦
      ‖(∑ i, (ζ (p.2 i) - q)) + (ζ p.1 - q)‖ := (h3.add h2).norm.measurable
  have h5 : Measurable fun a : ℝ ↦ ENNReal.ofReal ((R + (a ^ 2 - s) ^ 2) ^ 3) := by fun_prop
  exact h5.comp h4

private lemma lintegral_sixth_moment_le [IsProbabilityMeasure ν] (hζ : StronglyMeasurable ζ)
    (hτ : ∀ t, ‖ζ t‖ ^ 2 = τ) (hq : ∀ v, ∫ t, ⟪v, ζ t⟫ ∂ν = ⟪v, q⟫) (hκ0 : 0 ≤ κ)
    (hκ : ∀ v, ∫ t, ⟪v, ζ t⟫ ^ 2 ∂ν ≤ κ * ‖v‖ ^ 2) {R A : ℝ} (hA : 124836 ≤ A) {M : ℕ}
    (hR : κ ^ 2 * M ^ 2 + κ * τ * M ^ 2 + M * τ ^ 2 ≤ R) (m : ℕ) (hm : m ≤ M) :
    ∫⁻ x : Fin m → E, ENNReal.ofReal
        ((R + (‖∑ i, (ζ (x i) - q)‖ ^ 2 - m * (τ - ‖q‖ ^ 2)) ^ 2) ^ 3)
        ∂(Measure.pi fun _ ↦ ν) ≤
      ENNReal.ofReal ((1 + A / M) ^ m * R ^ 3) := by
  have hA0 : 0 ≤ A := le_trans (by norm_num) hA
  induction m with
  | zero => simp
  | succ m ih =>
    have hG := measurable_sixth_potential hζ m R ((m + 1) * (τ - ‖q‖ ^ 2)) q
    have h1 := lintegral_pi_succ (ν := ν) hG
    have h2 : ∀ x : Fin (m + 1) → E, ∑ i, (ζ (x i) - q) =
        (∑ i, (ζ (x (Fin.succAbove 0 i)) - q)) + (ζ (x 0) - q) := fun x ↦ by
      rw [Fin.sum_univ_succAbove _ 0, add_comm]
    have h3 : ∀ y : Fin m → E, ∫⁻ t, ENNReal.ofReal
        ((R + (‖(∑ i, (ζ (y i) - q)) + (ζ t - q)‖ ^ 2 - (m + 1) * (τ - ‖q‖ ^ 2)) ^ 2) ^ 3) ∂ν ≤
        ENNReal.ofReal (1 + A / M) * ENNReal.ofReal
          ((R + (‖∑ i, (ζ (y i) - q)‖ ^ 2 - m * (τ - ‖q‖ ^ 2)) ^ 2) ^ 3) := fun y ↦ by
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact sixth_moment_step hζ hτ hq hκ0 hκ hA (Nat.lt_of_succ_le hm) hR _
    simp_rw [h2, Nat.cast_succ]
    refine (h1.trans_le (lintegral_mono h3)).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (ih (Nat.le_of_succ_le hm)) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact (congrArg ENNReal.ofReal (by ring)).le

/-- The expected excess of the squared norm of a centred sum of `m` independent points above
`(1 + c) m τ`. -/
private lemma lintegral_excess_le [IsProbabilityMeasure ν] (hζ : StronglyMeasurable ζ)
    (hτ : ∀ t, ‖ζ t‖ ^ 2 = τ) (hτ0 : 0 < τ) (hq : ∀ v, ∫ t, ⟪v, ζ t⟫ ∂ν = ⟪v, q⟫)
    (hκ0 : 0 ≤ κ) (hκ : ∀ v, ∫ t, ⟪v, ζ t⟫ ^ 2 ∂ν ≤ κ * ‖v‖ ^ 2) {c A : ℝ} (hc : 0 < c)
    (hA : 124836 ≤ A) (m : ℕ) :
    ∫⁻ x : Fin m → E, ENNReal.ofReal (‖∑ i, (ζ (x i) - q)‖ ^ 2 - (1 + c) * m * τ)
        ∂(Measure.pi fun _ ↦ ν) ≤
      ENNReal.ofReal (9 * Real.exp A / c ^ 5 *
        ((κ ^ 6 / τ ^ 5 + κ ^ 3 / τ ^ 2) * m + 6 * τ / ((m + 1) * (m + 2)))) := by
  have hA0 : 0 ≤ A := le_trans (by norm_num) hA
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hqτ := norm_sq_mean_le hζ hτ hq
  obtain ⟨R, hR⟩ : ∃ R, R = κ ^ 2 * m ^ 2 + κ * τ * m ^ 2 + m * τ ^ 2 := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have hcm : 0 < c * m * τ := by positivity
  have hpt : ∀ x : Fin m → E, ENNReal.ofReal (‖∑ i, (ζ (x i) - q)‖ ^ 2 - (1 + c) * m * τ) ≤
      ENNReal.ofReal (((c * m * τ) ^ 5)⁻¹) * ENNReal.ofReal
        ((R + (‖∑ i, (ζ (x i) - q)‖ ^ 2 - m * (τ - ‖q‖ ^ 2)) ^ 2) ^ 3) := fun x ↦ by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = ‖∑ i, (ζ (x i) - q)‖ ^ 2 - m * (τ - ‖q‖ ^ 2) := ⟨_, rfl⟩
    rw [← hZ]
    have h1 : ‖∑ i, (ζ (x i) - q)‖ ^ 2 - (1 + c) * m * τ ≤ Z - c * m * τ := by
      nlinarith [mul_nonneg hm0.le (sq_nonneg ‖q‖)]
    refine h1.trans ?_
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have h2 : (Z ^ 2) ^ 3 ≤ (R + Z ^ 2) ^ 3 := by gcongr; linarith
    refine le_trans ?_ h2
    rcases le_total Z (c * m * τ) with h | h
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)).trans (by positivity)
    · calc (Z - c * m * τ) * (c * m * τ) ^ 5 ≤ Z * Z ^ 5 := by
            have hZ0 : 0 ≤ Z := hcm.le.trans h
            gcongr
            linarith
        _ = (Z ^ 2) ^ 3 := by ring
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right
    (lintegral_sixth_moment_le hζ hτ hq hκ0 hκ hA hR.ge m le_rfl) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hexp : (1 + A / (m : ℝ)) ^ m ≤ Real.exp A := by
    calc (1 + A / (m : ℝ)) ^ m ≤ Real.exp (A / m) ^ m := by
          gcongr
          linarith [Real.add_one_le_exp (A / (m : ℝ))]
      _ = Real.exp A := by
          rw [← Real.exp_nat_mul]
          congr 1
          field_simp
  have hcube : R ^ 3 ≤ 9 * (κ ^ 6 * m ^ 6 + κ ^ 3 * τ ^ 3 * m ^ 6 + m ^ 3 * τ ^ 6) := by
    have key : ∀ a b d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ d →
        (a + b + d) ^ 3 ≤ 9 * (a ^ 3 + b ^ 3 + d ^ 3) := fun a b d ha hb hd ↦ by
      nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b)),
        mul_nonneg (add_nonneg hb hd) (sq_nonneg (b - d)),
        mul_nonneg (add_nonneg ha hd) (sq_nonneg (a - d)),
        mul_nonneg ha (sq_nonneg (b - d)), mul_nonneg hb (sq_nonneg (a - d)),
        mul_nonneg hd (sq_nonneg (a - b))]
    rw [hR]
    refine (key _ _ _ (by positivity) (by positivity) (by positivity)).trans (le_of_eq ?_)
    ring
  have hfrac : 1 / (m : ℝ) ^ 2 ≤ 6 / ((m + 1) * (m + 2)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc ((c * m * τ) ^ 5)⁻¹ * ((1 + A / (m : ℝ)) ^ m * R ^ 3)
      ≤ ((c * m * τ) ^ 5)⁻¹ * (Real.exp A *
          (9 * (κ ^ 6 * m ^ 6 + κ ^ 3 * τ ^ 3 * m ^ 6 + m ^ 3 * τ ^ 6))) := by gcongr
    _ = 9 * Real.exp A / c ^ 5 *
          ((κ ^ 6 / τ ^ 5 + κ ^ 3 / τ ^ 2) * m + τ * (1 / (m : ℝ) ^ 2)) := by
        field_simp
    _ ≤ 9 * Real.exp A / c ^ 5 *
          ((κ ^ 6 / τ ^ 5 + κ ^ 3 / τ ^ 2) * m + τ * (6 / ((m + 1) * (m + 2)))) := by gcongr
    _ = _ := by ring

end SixthMoment

open MathlibExt.Probability.PoissonPointProcess (countingMeasure poissonPointProcess)

/-! ### Averaging over the Poisson number of points -/

section PoissonAverage

open scoped Nat

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {E : Type*} [MeasurableSpace E] {ν : Measure E} {ζ : E → H} {τ κ : ℝ} {q : H}

private lemma pi_eq_smul_pi [IsFiniteMeasure ν] (hν : ν Set.univ ≠ 0) (m : ℕ) :
    Measure.pi (fun _ : Fin m ↦ ν) =
      ν Set.univ ^ m • Measure.pi (fun _ : Fin m ↦ (ν Set.univ)⁻¹ • ν) := by
  refine Measure.pi_eq fun s _ ↦ ?_
  rw [smul_apply, Measure.pi_pi]
  simp only [smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel hν (measure_ne_top _ _), one_pow, one_mul]

private lemma tsum_poisson_weight_le {θ a b L : ℝ} (hθ : 0 < θ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hL : 0 ≤ L) :
    ∑' m : ℕ, ENNReal.ofReal
        (Real.exp (-θ) * θ ^ m / m ! * (L * (a * m + b / ((m + 1) * (m + 2))))) ≤
      ENNReal.ofReal (L * (a * θ + b / θ ^ 2)) := by
  obtain ⟨r, rfl⟩ : ∃ r : ℝ≥0, (r : ℝ) = θ := ⟨⟨θ, hθ.le⟩, rfl⟩
  have h0 := hasSum_one_poissonMeasure r
  have h1 : HasSum (fun m : ℕ ↦ Real.exp (-r) * r ^ m / m ! * (m : ℝ)) r := by
    have := hasSum_integral_poissonMeasure (integrable_natCast_poissonMeasure r)
    rw [integral_natCast_poissonMeasure] at this
    exact this
  have h2 := (hasSum_nat_add_iff' 2).2 h0
  have h3 := ((h1.mul_left (L * a)).add (h2.mul_left (L * b / (r : ℝ) ^ 2)))
  have hterm : ∀ m : ℕ, L * a * (Real.exp (-r) * r ^ m / m ! * (m : ℝ)) +
      L * b / (r : ℝ) ^ 2 * (Real.exp (-r) * r ^ (m + 2) / (m + 2)!) =
      Real.exp (-r) * r ^ m / m ! * (L * (a * m + b / ((m + 1) * (m + 2)))) := fun m ↦ by
    have hf : ((m + 2)! : ℝ) = (m + 2) * ((m + 1) * m !) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have hm : (m ! : ℝ) ≠ 0 := by positivity
    have hr : (r : ℝ) ≠ 0 := hθ.ne'
    rw [hf]
    field_simp
    ring
  simp_rw [hterm] at h3
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) h3.summable, h3.tsum_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : 0 ≤ ∑ i ∈ Finset.range 2, Real.exp (-r) * (r : ℝ) ^ i / i ! :=
    Finset.sum_nonneg fun i _ ↦ by positivity
  have h5 : L * b / (r : ℝ) ^ 2 * (1 - ∑ i ∈ Finset.range 2, Real.exp (-r) * (r : ℝ) ^ i / i !) ≤
      L * b / (r : ℝ) ^ 2 * 1 := by
    gcongr
    linarith
  calc _ ≤ L * a * r + L * b / (r : ℝ) ^ 2 * 1 := by gcongr
    _ = _ := by ring

/-- The expected excess of the squared norm of the centred sum over a Poisson point process. -/
private lemma lintegral_poisson_excess_le [IsFiniteMeasure ν] {θ : ℝ}
    (hθ : ν Set.univ = ENNReal.ofReal θ) (hθ0 : 0 < θ) (hζ : StronglyMeasurable ζ)
    (hτ : ∀ t, ‖ζ t‖ ^ 2 = τ) (hτ0 : 0 < τ)
    (hq : ∀ v, ∫ t, inner ℝ v (ζ t) ∂ν = θ * inner ℝ v q) (hκ0 : 0 ≤ κ)
    (hκ : ∀ v, ∫ t, inner ℝ v (ζ t) ^ 2 ∂ν ≤ θ * (κ * ‖v‖ ^ 2)) {c A : ℝ} (hc : 0 < c)
    (hA : 124836 ≤ A) {Φ : Measure E → ℝ≥0∞} (hΦ : Measurable Φ)
    (hΦle : ∀ (m : ℕ) (x : Fin m → E), Φ (countingMeasure x) ≤
      ENNReal.ofReal (‖∑ i, (ζ (x i) - q)‖ ^ 2 - (1 + c) * m * τ)) :
    ∫⁻ η, Φ η ∂(poissonPointProcess ν) ≤
      ENNReal.ofReal (9 * Real.exp A / c ^ 5 *
        ((κ ^ 6 / τ ^ 5 + κ ^ 3 / τ ^ 2) * θ + 6 * τ / θ ^ 2)) := by
  have hν0 : ν Set.univ ≠ 0 := by simpa [hθ] using hθ0
  have hνr : ν.real Set.univ = θ := by rw [measureReal_def, hθ, ENNReal.toReal_ofReal hθ0.le]
  have hp : IsProbabilityMeasure ((ν Set.univ)⁻¹ • ν) :=
    ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hν0 (measure_ne_top _ _)]⟩
  have hint : ∀ f : E → ℝ, ∫ t, f t ∂((ν Set.univ)⁻¹ • ν) = θ⁻¹ * ∫ t, f t ∂ν := fun f ↦ by
    rw [integral_smul_measure, ENNReal.toReal_inv, hθ, ENNReal.toReal_ofReal hθ0.le, smul_eq_mul]
  have hq' : ∀ v, ∫ t, inner ℝ v (ζ t) ∂((ν Set.univ)⁻¹ • ν) = inner ℝ v q := fun v ↦ by
    rw [hint, hq, inv_mul_cancel_left₀ hθ0.ne']
  have hκ' : ∀ v, ∫ t, inner ℝ v (ζ t) ^ 2 ∂((ν Set.univ)⁻¹ • ν) ≤ κ * ‖v‖ ^ 2 := fun v ↦ by
    rw [hint, inv_mul_le_iff₀ hθ0]
    exact hκ v
  have hterm : ∀ m : ℕ, ENNReal.ofReal (Real.exp (-ν.real Set.univ) / m !) *
      ∫⁻ x : Fin m → E, Φ (countingMeasure x) ∂(Measure.pi fun _ ↦ ν) ≤
      ENNReal.ofReal (Real.exp (-θ) * θ ^ m / m ! * (9 * Real.exp A / c ^ 5 *
        ((κ ^ 6 / τ ^ 5 + κ ^ 3 / τ ^ 2) * m + 6 * τ / ((m + 1) * (m + 2))))) := fun m ↦ by
    have h1 := (lintegral_mono (hΦle m)).trans
      (lintegral_excess_le hζ hτ hτ0 hq' hκ0 hκ' hc hA m)
    rw [pi_eq_smul_pi hν0, lintegral_smul_measure, smul_eq_mul, hνr]
    refine (mul_le_mul_right (mul_le_mul_right h1 _) _).trans ?_
    rw [hθ, ← ENNReal.ofReal_pow hθ0.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact (congrArg ENNReal.ofReal (by ring)).le
  rw [poissonPointProcess, lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hΦ
    (MathlibExt.Probability.PoissonPointProcess.measurable_countingMeasure _)]
  refine (tsum_le_tsum hterm).trans ?_
  exact tsum_poisson_weight_le hθ0 (by positivity) (by positivity) (by positivity)

end PoissonAverage

/-! ### The law of the superposed observations -/

/-- The random counting measure of all observed points. -/
private noncomputable def pointMeasure {Ω : Type*} {n : ℕ} (count : Fin n → Ω → ℕ)
    (spike : Fin n → ℕ → Ω → ℝ) (ω : Ω) : Measure ℝ :=
  ∑ i, ∑ j ∈ Finset.range (count i ω), Measure.dirac (spike i j ω)

private lemma pointMeasure_apply {Ω : Type*} {n : ℕ} (count : Fin n → Ω → ℕ)
    (spike : Fin n → ℕ → Ω → ℝ) (ω : Ω) (s : Set ℝ) :
    pointMeasure count spike ω s =
      ∑ i, ∑ j ∈ Finset.range (count i ω), Measure.dirac (spike i j ω) s := by
  simp [pointMeasure]

private lemma measurable_sum_range {Ω : Type*} [MeasurableSpace Ω] {c : Ω → ℕ}
    {g : ℕ → Ω → ℝ≥0∞} (hc : Measurable c) (hg : ∀ j, Measurable (g j)) :
    Measurable fun ω ↦ ∑ j ∈ Finset.range (c ω), g j ω := by
  have h : Measurable fun p : ℕ × Ω ↦ ∑ j ∈ Finset.range p.1, g j p.2 :=
    measurable_from_prod_countable_right fun m ↦
      Finset.measurable_fun_sum (Finset.range m) fun j _ ↦ hg j
  exact h.comp (hc.prodMk measurable_id)

private lemma measurable_pointMeasure {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {count : Fin n → Ω → ℕ} {spike : Fin n → ℕ → Ω → ℝ} (hc : ∀ i, Measurable (count i))
    (hs : ∀ i j, Measurable (spike i j)) : Measurable (pointMeasure count spike) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs' ↦ ?_
  have h0 : ∀ i j, Measurable fun ω ↦ Measure.dirac (spike i j ω) s := fun i j ↦ by
    simp_rw [Measure.dirac_apply' _ hs']
    exact (measurable_one.indicator hs').comp (hs i j)
  have h1 : ∀ i, Measurable fun ω ↦
      ∑ j ∈ Finset.range (count i ω), Measure.dirac (spike i j ω) s :=
    fun i ↦ measurable_sum_range (hc i) (h0 i)
  have h2 := Finset.measurable_fun_sum Finset.univ fun i _ ↦ h1 i
  simpa only [pointMeasure_apply] using h2

private lemma pointMeasure_univ {Ω : Type*} {n : ℕ} (count : Fin n → Ω → ℕ)
    (spike : Fin n → ℕ → Ω → ℝ) (ω : Ω) :
    pointMeasure count spike ω Set.univ = (totalCount count ω : ℝ≥0∞) := by
  simp [pointMeasure_apply, totalCount]

/-- The superposition of independent unit-rate clocks is a clock whose rate is their number. -/
private lemma isPoissonProcess_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {clock : Fin n → ℝ≥0 → Ω → ℕ}
    (h : ∀ i, IsPoissonProcess (clock i) 1 P) (hind : iIndepFun (fun i ω t ↦ clock i t ω) P)
    {s : Finset (Fin n)} (hs : s.Nonempty) :
    IsPoissonProcess (∑ i ∈ s, clock i) (s.card : ℝ≥0) P := by
  classical
  have hm : ∀ i t, AEMeasurable (clock i t) P := fun i t ↦ by
    refine ((h i).hasLaw_sub (s := 0) (t := t) zero_le).aemeasurable.congr ?_
    filter_upwards [(h i).ae_zero] with ω hω
    simp [hω]
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using h a
  | cons a s ha hs ih =>
    rw [Finset.sum_cons, Finset.card_cons, Nat.cast_add_one, add_comm (s.card : ℝ≥0)]
    refine (h a).add ih ?_
    have hsum : ∀ t, AEMeasurable ((∑ i ∈ s, clock i) t) P := fun t ↦ by
      rw [Finset.sum_apply]
      exact Finset.aemeasurable_sum _ fun i _ ↦ hm i t
    refine IndepFun.process_indepFun_process₀ (fun t ↦ hm a t) hsum fun I J ↦ ?_
    have h1 : iIndepFun (fun i ω (t : ↥(I ∪ J)) ↦ clock i t ω) P :=
      hind.comp (fun _ f (t : ↥(I ∪ J)) ↦ f t)
        fun _ ↦ Measurable.of_eval fun t ↦ measurable_pi_apply _
    have h2 := h1.indepFun_finsetSum_of_notMem₀
      (fun i ↦ AEMeasurable.of_eval fun t ↦ hm i t) ha
    have h3 := h2.symm.comp
      (φ := fun f (t : I) ↦ f ⟨t, Finset.mem_union_left J t.2⟩)
      (ψ := fun f (t : J) ↦ f ⟨t, Finset.mem_union_right I t.2⟩)
      (Measurable.of_eval fun t ↦ measurable_pi_apply _)
      (Measurable.of_eval fun t ↦ measurable_pi_apply _)
    have h4 : (fun ω (t : J) ↦ (∑ i ∈ s, clock i) t ω) =
        (fun f (t : J) ↦ f ⟨t, Finset.mem_union_right I t.2⟩) ∘
          ∑ i ∈ s, fun ω (t : ↥(I ∪ J)) ↦ clock i t ω := by
      ext ω t
      simp [Finset.sum_apply]
    rw [h4]
    exact h3

private lemma measurable_of_measurable_Iic {α : Type*} [MeasurableSpace α] {μ : α → Measure ℝ}
    [∀ a, IsFiniteMeasure (μ a)] (h0 : ∀ a, μ a (Set.Iic 0) = 0)
    (h : ∀ t : ℝ≥0, Measurable fun a ↦ μ a (Set.Iic (t : ℝ))) : Measurable μ := by
  refine Measurable.measure_of_isPiSystem (S := Set.range Set.Iic)
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic ℝ)) isPiSystem_Iic ?_ ?_
  · rintro _ ⟨t, rfl⟩
    rcases le_total 0 t with ht | ht
    · exact h ⟨t, ht⟩
    · have : ∀ a, μ a (Set.Iic t) = 0 := fun a ↦
        measure_mono_null (Set.Iic_subset_Iic.2 ht) (h0 a)
      simp [this]
  · have hU : (⋃ k : ℕ, Set.Iic (((k : ℝ≥0) : ℝ))) = Set.univ := by
      refine Set.eq_univ_of_forall fun x ↦ ?_
      obtain ⟨k, hk⟩ := exists_nat_ge x
      exact Set.mem_iUnion.2 ⟨k, by simpa using hk⟩
    have hmono : Monotone fun k : ℕ ↦ Set.Iic (((k : ℝ≥0) : ℝ)) := fun i j hij ↦
      Set.Iic_subset_Iic.2 (by exact_mod_cast hij)
    have : ∀ a, μ a Set.univ = ⨆ k : ℕ, μ a (Set.Iic (((k : ℝ≥0) : ℝ))) := fun a ↦ by
      rw [← hU, hmono.measure_iUnion]
    simp_rw [this]
    exact Measurable.iSup fun k ↦ h k

private lemma measure_Iic_eq_sum_Ioc {r : ℕ} {b : Fin (r + 1) → ℝ≥0} (hb : StrictMono b)
    (hb0 : b 0 = 0) {η : Measure ℝ} (hη : η (Set.Iic 0) = 0) (m : Fin (r + 1)) :
    η (Set.Iic (b m : ℝ)) = ∑ l : Fin r,
      if l.succ ≤ m then η (Set.Ioc (b l.castSucc : ℝ) (b l.succ)) else 0 := by
  induction m using Fin.induction with
  | zero => simp [hb0, hη, Fin.succ_ne_zero]
  | succ m ih =>
    have hle : (b m.castSucc : ℝ) ≤ b m.succ := by
      exact_mod_cast (hb Fin.castSucc_lt_succ).le
    rw [← Set.Iic_union_Ioc_eq_Iic hle, measure_union (Set.Iic_disjoint_Ioc le_rfl)
      measurableSet_Ioc, ih, ← Fintype.sum_ite_eq' m
        (fun l ↦ η (Set.Ioc (b l.castSucc : ℝ) (b l.succ))), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rcases lt_trichotomy l m with h | h | h
    · have h1 : l.succ ≤ m.castSucc := by simp only [Fin.le_def, Fin.lt_def] at *; simp; omega
      have h2 : l.succ ≤ m.succ := by simp only [Fin.le_def, Fin.lt_def] at *; simp; omega
      simp [h1, h2, h.ne]
    · subst h
      have h1 : ¬ l.succ ≤ l.castSucc := by simp [Fin.le_def]
      simp [h1]
    · have h1 : ¬ l.succ ≤ m.castSucc := by simp only [Fin.le_def, Fin.lt_def] at *; simp; omega
      have h2 : ¬ l.succ ≤ m.succ := by simp only [Fin.le_def, Fin.lt_def] at *; simp; omega
      simp [h1, h2, h.ne']

/-- A probability law on finite measures charging only positive reals is determined by the
joint laws of the masses of consecutive intervals. -/
private lemma measure_ext_of_Ioc {Q Q' : Measure (Measure ℝ)} [IsProbabilityMeasure Q]
    [IsProbabilityMeasure Q'] (hQ : ∀ᵐ η ∂Q, η Set.univ < ∞ ∧ η (Set.Iic 0) = 0)
    (hQ' : ∀ᵐ η ∂Q', η Set.univ < ∞ ∧ η (Set.Iic 0) = 0)
    (h : ∀ (r : ℕ) (b : Fin (r + 1) → ℝ≥0), StrictMono b → b 0 = 0 →
      Q.map (fun η (l : Fin r) ↦ η (Set.Ioc (b l.castSucc : ℝ) (b l.succ))) =
        Q'.map (fun η (l : Fin r) ↦ η (Set.Ioc (b l.castSucc : ℝ) (b l.succ)))) :
    Q = Q' := by
  classical
  let c : Measure ℝ → ℝ≥0 → ℝ≥0∞ := fun η t ↦ η (Set.Iic (t : ℝ))
  have hc : Measurable c := Measurable.of_eval fun t ↦ Measure.measurable_coe measurableSet_Iic
  have hcyl : ∀ I : Finset ℝ≥0, (Q.map c).map I.restrict = (Q'.map c).map I.restrict := by
    intro I
    obtain ⟨r, hr⟩ : ∃ r, (insert 0 I).card = r + 1 :=
      ⟨(insert 0 I).card - 1, (Nat.succ_pred_eq_of_pos
        (Finset.card_pos.2 (Finset.insert_nonempty 0 I))).symm⟩
    let b : Fin (r + 1) → ℝ≥0 := (insert 0 I).orderEmbOfFin hr
    have hb : StrictMono b := ((insert 0 I).orderEmbOfFin hr).strictMono
    have hrange : ∀ t ∈ insert 0 I, ∃ m, b m = t := fun t ht ↦ by
      have : t ∈ Set.range b := by
        rw [Finset.range_orderEmbOfFin]
        exact ht
      exact this
    have hb0 : b 0 = 0 := by
      obtain ⟨m, hm⟩ := hrange 0 (Finset.mem_insert_self 0 I)
      exact le_antisymm (hm ▸ hb.monotone (Fin.zero_le m)) zero_le
    choose! m hm using hrange
    let G : (Fin r → ℝ≥0∞) → I → ℝ≥0∞ := fun v t ↦ ∑ l : Fin r, if l.succ ≤ m t then v l else 0
    have hG : Measurable G := by
      refine Measurable.of_eval fun t ↦ Finset.measurable_sum _ fun l _ ↦ ?_
      split_ifs
      · exact measurable_pi_apply l
      · exact measurable_const
    let V : Measure ℝ → Fin r → ℝ≥0∞ := fun η l ↦ η (Set.Ioc (b l.castSucc : ℝ) (b l.succ))
    have hV : Measurable V := Measurable.of_eval fun l ↦
      Measure.measurable_coe measurableSet_Ioc
    have hGV : ∀ η : Measure ℝ, η (Set.Iic 0) = 0 → (I.restrict ∘ c) η = (G ∘ V) η := by
      intro η hη
      ext t
      have := measure_Iic_eq_sum_Ioc hb hb0 hη (m t)
      rw [hm t (Finset.mem_insert_of_mem t.2)] at this
      exact this
    have hmap : ∀ S : Measure (Measure ℝ), (∀ᵐ η ∂S, η Set.univ < ∞ ∧ η (Set.Iic 0) = 0) →
        (S.map c).map I.restrict = (S.map V).map G := fun S hS ↦ by
      rw [Measure.map_map (Finset.measurable_restrict I) hc, Measure.map_map hG hV]
      exact Measure.map_congr (hS.mono fun η hη ↦ hGV η hη.2)
    rw [hmap Q hQ, hmap Q' hQ', h r b hb hb0]
  have hlaw : Q.map c = Q'.map c :=
    IsProjectiveLimit.unique (P := fun I : Finset ℝ≥0 ↦ (Q'.map c).map I.restrict) hcyl
      fun I ↦ rfl
  let T := {η : Measure ℝ // η Set.univ < ∞ ∧ η (Set.Iic 0) = 0}
  have hval : @Measurable T (Measure ℝ) (MeasurableSpace.comap (fun η : T ↦ c η.1) inferInstance)
      inferInstance Subtype.val := by
    have : ∀ η : T, IsFiniteMeasure η.1 := fun η ↦ ⟨η.2.1⟩
    refine @measurable_of_measurable_Iic T
      (MeasurableSpace.comap (fun η : T ↦ c η.1) inferInstance) _ this (fun η ↦ η.2.2) fun t ↦ ?_
    exact (measurable_pi_apply t).comp (comap_measurable fun η : T ↦ c η.1)
  ext A hA
  obtain ⟨B, hB, hAB⟩ := hval hA
  have hset : ∀ S : Measure (Measure ℝ), (∀ᵐ η ∂S, η Set.univ < ∞ ∧ η (Set.Iic 0) = 0) →
      S A = S.map c B := fun S hS ↦ by
    rw [Measure.map_apply hc hB]
    refine measure_congr (hS.mono fun η hη ↦ ?_)
    have := Set.ext_iff.1 hAB ⟨η, hη⟩
    exact this.symm
  rw [hset Q hQ, hset Q' hQ', hlaw]

private lemma setIntegral_Icc_eq_add {f : ℝ → ℝ} (hf : Integrable f) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ x in Set.Icc 0 (t : ℝ), f x =
      (∫ x in Set.Icc 0 (s : ℝ), f x) + ∫ x in Set.Ioc (s : ℝ) t, f x := by
  have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
  have hd : Disjoint (Set.Icc 0 (s : ℝ)) (Set.Ioc (s : ℝ) t) :=
    Set.disjoint_left.2 fun x hx hx' ↦ not_lt.2 hx.2 hx'.1
  rw [← Set.Icc_union_Ioc_eq_Icc s.coe_nonneg hst', setIntegral_union hd measurableSet_Ioc
    hf.integrableOn hf.integrableOn]

/-- The superposed observations form a Poisson point process with intensity `n λ`. -/
private lemma map_pointMeasure_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {f : ℝ → ℝ} {Tmax : ℝ}
    {clock : Fin n → ℝ≥0 → Ω → ℕ} {count : Fin n → Ω → ℕ} {spike : Fin n → ℕ → Ω → ℝ}
    (hf : Integrable f) (hf0 : ∀ᵐ x, 0 ≤ f x) (hfs : ∀ᵐ x, x ∉ Set.Icc 0 Tmax → f x = 0)
    (hobs : PoissonObservations P n f Tmax clock count spike) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ = (n : ℝ≥0∞) • volume.withDensity fun x ↦ ENNReal.ofReal (f x)) :
    P.map (pointMeasure count spike) = poissonPointProcess μ := by
  obtain ⟨hclock, hind, hpts⟩ := hobs
  have hC : IsPoissonProcess (∑ i, clock i) (n : ℝ≥0) P := by
    have := isPoissonProcess_sum hclock hind (s := Finset.univ)
      (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩)
    simpa using this
  have hN : Measurable (pointMeasure count spike) :=
    measurable_pointMeasure (fun i ↦ (hpts i).1) fun i ↦ (hpts i).2.1
  have hΛ0 : cumulativeIntensity f 0 = 0 := by simp [cumulativeIntensity]
  have hsub : ∀ {s t : ℝ≥0}, s ≤ t → cumulativeIntensity f t - cumulativeIntensity f s =
      Real.toNNReal (∫ x in Set.Ioc (s : ℝ) t, f x) := fun {s t} hst ↦ by
    rw [cumulativeIntensity, cumulativeIntensity, NNReal.sub_def,
      Real.coe_toNNReal _ (setIntegral_nonneg_of_ae_restrict (ae_restrict_of_ae hf0)),
      Real.coe_toNNReal _ (setIntegral_nonneg_of_ae_restrict (ae_restrict_of_ae hf0)),
      setIntegral_Icc_eq_add hf hst, add_sub_cancel_left]
  have hΛ : Monotone (cumulativeIntensity f) := fun s t hst ↦ by
    refine Real.toNNReal_le_toNNReal ?_
    rw [setIntegral_Icc_eq_add hf hst]
    linarith [setIntegral_nonneg_of_ae_restrict (s := Set.Ioc (s : ℝ) t) (ae_restrict_of_ae hf0)]
  have hIic : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, pointMeasure count spike ω (Set.Iic (t : ℝ)) =
      (((∑ i, clock i) (cumulativeIntensity f t) ω : ℕ) : ℝ≥0∞) := by
    filter_upwards [ae_all_iff.2 fun i ↦ (hpts i).2.2] with ω hω t
    rw [pointMeasure_apply, Finset.sum_apply, Finset.sum_apply, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← (hω i).2 t, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Measure.dirac_apply' _ measurableSet_Iic]
    simp [Set.indicator_apply]
  have hμIoc : ∀ {s t : ℝ≥0}, s ≤ t → (μ (Set.Ioc (s : ℝ) t)).toNNReal =
      (n : ℝ≥0) * (cumulativeIntensity f t - cumulativeIntensity f s) := fun {s t} hst ↦ by
    rw [hsub hst, hμ, smul_apply, withDensity_apply _ measurableSet_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hf.integrableOn (ae_restrict_of_ae hf0),
      smul_eq_mul, ENNReal.toNNReal_mul, ENNReal.toNNReal_natCast]
    rfl
  have hμ0 : μ (Set.Iic 0) = 0 := by
    have h1 : ∀ᵐ x ∂(volume.restrict (Set.Iic (0 : ℝ))), ENNReal.ofReal (f x) = 0 := by
      have h2 : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
      filter_upwards [ae_restrict_of_ae hfs, ae_restrict_of_ae h2,
        ae_restrict_mem measurableSet_Iic] with x hx hx0 hx'
      rw [hx fun h ↦ hx0 (le_antisymm hx' h.1), ENNReal.ofReal_zero]
    rw [hμ, smul_apply, withDensity_apply _ measurableSet_Iic, lintegral_congr_ae h1]
    simp
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) hN.aemeasurable).2 inferInstance
  refine measure_ext_of_Ioc ?_ ?_ fun r b hb hb0 ↦ ?_
  · have hset : MeasurableSet {η : Measure ℝ | η Set.univ < ∞ ∧ η (Set.Iic 0) = 0} :=
      (measurableSet_lt (Measure.measurable_coe .univ) measurable_const).inter
        (Measure.measurable_coe measurableSet_Iic (measurableSet_singleton 0))
    rw [ae_map_iff hN.aemeasurable hset]
    filter_upwards [hIic, hC.ae_zero] with ω h1 h2
    refine ⟨by simp [pointMeasure_univ], ?_⟩
    have h3 := h1 0
    rw [hΛ0, h2] at h3
    simpa using h3
  · have h1 := MathlibExt.Probability.PoissonPointProcess.lintegral_lintegral μ
      (f := fun _ ↦ 1) measurable_const
    have h2 := MathlibExt.Probability.PoissonPointProcess.lintegral_lintegral μ
      (f := (Set.Iic (0 : ℝ)).indicator 1) (measurable_one.indicator measurableSet_Iic)
    simp only [lintegral_one] at h1
    simp only [lintegral_indicator_one measurableSet_Iic, hμ0] at h2
    rw [lintegral_eq_zero_iff (Measure.measurable_coe measurableSet_Iic)] at h2
    filter_upwards [ae_lt_top (Measure.measurable_coe .univ) (h1 ▸ measure_ne_top μ _), h2]
      with η h3 h4
    exact ⟨h3, h4⟩
  · have hle : ∀ l : Fin r, b l.castSucc ≤ b l.succ := fun l ↦ (hb Fin.castSucc_lt_succ).le
    have hdisj : Pairwise (Function.onFun Disjoint
        fun l : Fin r ↦ Set.Ioc (b l.castSucc : ℝ) (b l.succ)) := by
      refine (pairwise_disjoint_on _).2 fun i j hij ↦ ?_
      have h1 : (b i.succ : ℝ) ≤ b j.castSucc := by
        have : i.succ ≤ j.castSucc := by simp only [Fin.le_def, Fin.lt_def] at *; simp; omega
        exact_mod_cast hb.monotone this
      exact Set.disjoint_left.2 fun x hx hx' ↦ absurd (hx.2.trans h1) (not_le.2 hx'.1)
    rw [MathlibExt.Probability.PoissonPointProcess.map_apply_pi μ _ (fun l ↦ measurableSet_Ioc)
      hdisj, Measure.map_map (Measurable.of_eval fun l ↦
        Measure.measurable_coe measurableSet_Ioc) hN]
    have hincr := hC.hasIndepIncrements r (fun l ↦ cumulativeIntensity f (b l))
      (hΛ.comp hb.monotone)
    have hlaw : ∀ l : Fin r, HasLaw (fun ω ↦
        (∑ i, clock i) (cumulativeIntensity f (b l.succ)) ω -
          (∑ i, clock i) (cumulativeIntensity f (b l.castSucc)) ω)
        (poissonMeasure (μ (Set.Ioc (b l.castSucc : ℝ) (b l.succ))).toNNReal) P := fun l ↦ by
      rw [hμIoc (hle l)]
      exact hC.hasLaw_sub (hΛ (hle l))
    have hcast : Measurable (Nat.cast : ℕ → ℝ≥0∞) := measurable_from_nat
    have hpi := (hincr.comp (fun _ ↦ (Nat.cast : ℕ → ℝ≥0∞)) fun _ ↦ hcast).map_fun_eq_pi_map
      fun l ↦ hcast.comp_aemeasurable (hlaw l).aemeasurable
    have hae : (fun ω (l : Fin r) ↦ pointMeasure count spike ω
        (Set.Ioc (b l.castSucc : ℝ) (b l.succ))) =ᵐ[P] fun ω l ↦
        ((Nat.cast : ℕ → ℝ≥0∞) ∘ fun ω ↦ (∑ i, clock i) (cumulativeIntensity f (b l.succ)) ω -
          (∑ i, clock i) (cumulativeIntensity f (b l.castSucc)) ω) ω := by
      filter_upwards [hIic] with ω hω
      funext l
      have hle' : (b l.castSucc : ℝ) ≤ b l.succ := by exact_mod_cast hle l
      have h1 : Set.Ioc (b l.castSucc : ℝ) (b l.succ) =
          Set.Iic (b l.succ : ℝ) \ Set.Iic (b l.castSucc : ℝ) := by
        ext x
        simp
      rw [h1, measure_sdiff (Set.Iic_subset_Iic.2 hle') measurableSet_Iic.nullMeasurableSet
        (by rw [hω]; exact ENNReal.natCast_ne_top _), hω, hω]
      simp [ENNReal.natCast_sub]
    refine (Measure.map_congr hae).trans (hpi.trans ?_)
    congr 1
    funext l
    rw [← AEMeasurable.map_map_of_aemeasurable hcast.aemeasurable (hlaw l).aemeasurable,
      (hlaw l).map_eq]

/-! ### Translations and convolutions in `L²` -/

/-- Translation by `t` as a linear isometry of `L²(ℝ)`. -/
private noncomputable def shift (t : ℝ) :
    Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x : ℝ ↦ x - t) (measurePreserving_sub_right volume t)

private lemma shift_coe (t : ℝ) (v : Lp ℝ 2 (volume : Measure ℝ)) :
    shift t v =ᵐ[volume] fun x ↦ v (x - t) :=
  Lp.coeFn_compMeasurePreserving v (measurePreserving_sub_right volume t)

private lemma ae_comp_sub {f g : ℝ → ℝ} (h : f =ᵐ[volume] g) (t : ℝ) :
    (fun x ↦ f (x - t)) =ᵐ[volume] fun x ↦ g (x - t) :=
  (measurePreserving_sub_right volume t).quasiMeasurePreserving.ae_eq_comp h

private lemma shift_toLp {f : ℝ → ℝ} (hf : MemLp f 2 volume) (t : ℝ) :
    shift t (hf.toLp f) =ᵐ[volume] fun x ↦ f (x - t) :=
  (shift_coe t _).trans (ae_comp_sub hf.coeFn_toLp t)

private lemma continuous_shift (v : Lp ℝ 2 (volume : Measure ℝ)) :
    Continuous fun t ↦ shift t v := by
  have hg : Continuous fun t : ℝ ↦ (⟨fun x : ℝ ↦ x - t, by fun_prop⟩ : C(ℝ, ℝ)) :=
    ContinuousMap.continuous_of_continuous_uncurry _ (by
      change Continuous fun p : ℝ × ℝ ↦ p.2 - p.1
      fun_prop)
  exact (continuous_const (y := v)).compMeasurePreservingLp hg
    (fun t ↦ measurePreserving_sub_right volume t) (by simp)

private lemma shift_shift (s t : ℝ) (v : Lp ℝ 2 (volume : Measure ℝ)) :
    shift s (shift t v) = shift (s + t) v := by
  refine Lp.ext ?_
  filter_upwards [shift_coe s (shift t v), ae_comp_sub (shift_coe t v) s, shift_coe (s + t) v]
    with x h1 h2 h3
  rw [h1, h2, h3, sub_sub]

/-- Convolution with an integrable kernel, as an average of translations. -/
private noncomputable def smear (k : ℝ → ℝ) (v : Lp ℝ 2 (volume : Measure ℝ)) :
    Lp ℝ 2 (volume : Measure ℝ) :=
  ∫ y, k y • shift y v

private lemma integrable_smul_shift {k : ℝ → ℝ} (hk : Integrable k)
    (v : Lp ℝ 2 (volume : Measure ℝ)) : Integrable fun y ↦ k y • shift y v := by
  refine (hk.norm.mul_const ‖v‖).mono'
    (hk.aestronglyMeasurable.smul (continuous_shift v).aestronglyMeasurable)
    (ae_of_all _ fun y ↦ ?_)
  rw [norm_smul, LinearIsometry.norm_map]

private lemma norm_smear_le {k : ℝ → ℝ} (v : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖smear k v‖ ≤ (∫ y, |k y|) * ‖v‖ := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  simp_rw [norm_smul, LinearIsometry.norm_map, Real.norm_eq_abs]
  exact integral_mul_const _ _

private lemma smear_sub {k : ℝ → ℝ} (hk : Integrable k) (u v : Lp ℝ 2 (volume : Measure ℝ)) :
    smear k (u - v) = smear k u - smear k v := by
  rw [smear, smear, smear, ← integral_sub (integrable_smul_shift hk u) (integrable_smul_shift hk v)]
  simp_rw [map_sub, smul_sub]

private lemma smear_smul (k : ℝ → ℝ) (a : ℝ) (v : Lp ℝ 2 (volume : Measure ℝ)) :
    smear k (a • v) = a • smear k v := by
  rw [smear, smear, ← integral_smul]
  simp_rw [map_smul, smul_comm a]

private lemma smear_sum {k : ℝ → ℝ} (hk : Integrable k) {ι : Type*} (s : Finset ι)
    (f : ι → Lp ℝ 2 (volume : Measure ℝ)) :
    smear k (∑ i ∈ s, f i) = ∑ i ∈ s, smear k (f i) := by
  simp_rw [smear, map_sum, Finset.smul_sum]
  exact integral_finsetSum _ fun i _ ↦ integrable_smul_shift hk (f i)

private lemma smear_shift (k : ℝ → ℝ) (t : ℝ) (v : Lp ℝ 2 (volume : Measure ℝ)) :
    smear k (shift t v) = shift t (smear k v) := by
  rw [smear, smear, ← LinearIsometry.integral_comp_comm]
  simp_rw [map_smul, shift_shift, add_comm]

private lemma smear_smear {k l : ℝ → ℝ} (hk : Integrable k) (hl : Integrable l)
    (v : Lp ℝ 2 (volume : Measure ℝ)) : smear k (smear l v) = smear l (smear k v) := by
  have h : ∀ k l : ℝ → ℝ, smear k (smear l v) =
      ∫ y, ∫ z, (k y * l z) • shift (y + z) v := fun k l ↦ by
    rw [smear]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only
    rw [smear, ← LinearIsometry.integral_comp_comm, ← integral_smul]
    simp_rw [map_smul, shift_shift, smul_smul]
  rw [h k l, h l k, integral_integral_swap]
  · refine integral_congr_ae (ae_of_all _ fun z ↦ integral_congr_ae (ae_of_all _ fun y ↦ ?_))
    simp only [mul_comm (k y), add_comm y]
  · have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ shift (p.1 + p.2) v)
        ((volume : Measure ℝ).prod volume) :=
      ((continuous_shift v).comp (continuous_fst.add continuous_snd)).aestronglyMeasurable
    refine ((hk.mul_prod hl).norm.mul_const ‖v‖).mono'
      ((hk.mul_prod hl).aestronglyMeasurable.smul hm) (ae_of_all _ fun p ↦ ?_)
    simp only [Function.uncurry]
    rw [norm_smul, LinearIsometry.norm_map]

private lemma memLp_conv {k f : ℝ → ℝ} (hk : Integrable k) (hf : MemLp f 2 volume) :
    MemLp (k ⋆ f) 2 volume := by
  have h := YoungConvolution.eLpNorm_convolution_le hk.aestronglyMeasurable
    hf.aestronglyMeasurable (p := 1) (q := 2) (r := 2) le_rfl (by norm_num) (by norm_num)
    (by norm_num)
  rw [ENNReal.ofReal_one, ENNReal.ofReal_ofNat] at h
  exact h.trans_lt (ENNReal.mul_lt_top (memLp_one_iff_integrable.2 hk).eLpNorm_lt_top
    hf.eLpNorm_lt_top)

private lemma inner_eq_integral (u v : Lp ℝ 2 (volume : Measure ℝ)) :
    inner ℝ u v = ∫ x, u x * v x := by
  rw [L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp [mul_comm]

private lemma integrable_conv_test {k f : ℝ → ℝ} (hk : Integrable k) (hf : MemLp f 2 volume)
    (w : Lp ℝ 2 (volume : Measure ℝ)) :
    Integrable (fun p : ℝ × ℝ ↦ w p.1 * (k p.2 * f (p.1 - p.2)))
      ((volume : Measure ℝ).prod volume) := by
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ w p.1 * (k p.2 * f (p.1 - p.2)))
      ((volume : Measure ℝ).prod volume) :=
    (Lp.aestronglyMeasurable w).comp_fst.mul
      (hk.aestronglyMeasurable.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ)
        hf.aestronglyMeasurable)
  have hfy : ∀ y, MemLp (fun x ↦ f (x - y)) 2 volume := fun y ↦
    hf.comp_measurePreserving (measurePreserving_sub_right volume y)
  have hwf : ∀ y, Integrable fun x ↦ w x * f (x - y) := fun y ↦
    (Lp.memLp w).integrable_mul (hfy y)
  refine (integrable_prod_iff' hm).2 ⟨ae_of_all _ fun y ↦ ?_, ?_⟩
  · refine ((hwf y).const_mul (k y)).congr (ae_of_all _ fun x ↦ ?_)
    simp only
    ring
  · refine (hk.norm.mul_const (‖w‖ * ‖hf.toLp f‖)).mono' hm.norm.prod_swap.integral_prod_right'
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun x ↦ norm_nonneg _)]
    have h1 : ∀ x, ‖w x * (k y * f (x - y))‖ = ‖k y‖ * (|w x| * |f (x - y)|) := fun x ↦ by
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs (f _)]
      ring
    simp_rw [h1]
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hw' : MemLp (fun x ↦ |w x|) 2 volume := (Lp.memLp w).abs
    have hf' : MemLp (fun x ↦ |f x|) 2 volume := hf.abs
    have h2 := real_inner_le_norm (hw'.toLp _) (shift y (hf'.toLp _))
    rw [LinearIsometry.norm_map, inner_eq_integral, Lp.norm_toLp, Lp.norm_toLp] at h2
    have h3 : ∫ x, (hw'.toLp _ : ℝ → ℝ) x * (shift y (hf'.toLp _) : ℝ → ℝ) x =
        ∫ x, |w x| * |f (x - y)| := by
      refine integral_congr_ae ?_
      filter_upwards [hw'.coeFn_toLp, shift_toLp hf' y] with x h4 h5
      rw [h4, h5]
    rw [h3] at h2
    refine h2.trans (le_of_eq ?_)
    have h4 : eLpNorm (fun x ↦ |w x|) 2 volume = eLpNorm w 2 volume := by
      simpa only [Real.norm_eq_abs] using eLpNorm_norm (w : ℝ → ℝ) (p := 2) (μ := volume)
        (Lp.aestronglyMeasurable w)
    have h5 : eLpNorm (fun x ↦ |f x|) 2 volume = eLpNorm f 2 volume := by
      simpa only [Real.norm_eq_abs] using eLpNorm_norm f (p := 2) (μ := volume)
        hf.aestronglyMeasurable
    rw [h4, h5, Lp.norm_def, Lp.norm_toLp]

private lemma toLp_conv {k f : ℝ → ℝ} (hk : Integrable k) (hf : MemLp f 2 volume) :
    (memLp_conv hk hf).toLp (k ⋆ f) = smear k (hf.toLp f) := by
  refine ext_inner_left ℝ fun w ↦ ?_
  rw [smear, ← integral_inner (integrable_smul_shift hk _), inner_eq_integral]
  have h1 : ∫ x, w x * ((memLp_conv hk hf).toLp (k ⋆ f) : ℝ → ℝ) x =
      ∫ x, ∫ y, w x * (k y * f (x - y)) := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_conv hk hf).coeFn_toLp] with x hx
    rw [hx, integral_const_mul]
    rfl
  rw [h1, integral_integral_swap (integrable_conv_test hk hf w)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only
  rw [inner_smul_right, inner_eq_integral, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [shift_toLp hf y] with x hx
  rw [hx]
  ring

private lemma smear_comm {k l : ℝ → ℝ} (hk : Integrable k) (hl : Integrable l)
    (hk2 : MemLp k 2 volume) (hl2 : MemLp l 2 volume) :
    smear k (hl2.toLp l) = smear l (hk2.toLp k) := by
  rw [← toLp_conv hk hl2, ← toLp_conv hl hk2]
  congr 1
  ext x
  rw [convolution_lsmul_swap]
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_comm]

/-! ### Rescaled kernels and `L²` norms -/

private lemma sq_norm_toLp {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, sq]

private lemma lpNorm_two_eq {f : ℝ → ℝ} (hf : MemLp f 2 volume) : lpNorm f 2 = ‖hf.toLp f‖ := by
  rw [Lp.norm_toLp]
  rfl

private lemma lpNorm_one_eq {f : ℝ → ℝ} (hf : Integrable f) : lpNorm f 1 = ∫ x, |f x| :=
  MeasureTheory.lpNorm_one_eq_integral_norm hf.aestronglyMeasurable

private lemma integrable_scaledKernel {K : ℝ → ℝ} {h : ℝ} (hK : Integrable K) (hh : 0 < h) :
    Integrable (scaledKernel K h) :=
  (hK.comp_div hh.ne').div_const h

private lemma integral_abs_scaledKernel (K : ℝ → ℝ) {h : ℝ} (hh : 0 < h) :
    ∫ x, |scaledKernel K h x| = ∫ x, |K x| := by
  have h1 : ∀ x, |scaledKernel K h x| = |K (x / h)| / h := fun x ↦ by
    rw [scaledKernel, abs_div, abs_of_pos hh]
  simp_rw [h1]
  rw [integral_div, Measure.integral_comp_div (fun x ↦ |K x|) h, abs_of_pos hh, smul_eq_mul,
    mul_div_cancel_left₀ _ hh.ne']

private lemma memLp_scaledKernel {K : ℝ → ℝ} {h : ℝ} (hKm : Measurable K)
    (hK : MemLp K 2 volume) (hh : 0 < h) : MemLp (scaledKernel K h) 2 volume := by
  have hm : Measurable (scaledKernel K h) := (hKm.comp (measurable_id.div_const h)).div_const h
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_
  refine ((hK.integrable_sq.comp_div hh.ne').div_const (h ^ 2)).congr (ae_of_all _ fun x ↦ ?_)
  simp only [scaledKernel, div_pow]

private lemma integral_sq_scaledKernel (K : ℝ → ℝ) {h : ℝ} (hh : 0 < h) :
    ∫ x, scaledKernel K h x ^ 2 = (∫ x, K x ^ 2) / h := by
  simp_rw [scaledKernel, div_pow]
  rw [integral_div, Measure.integral_comp_div (fun x ↦ K x ^ 2) h, abs_of_pos hh, smul_eq_mul]
  field_simp

private lemma lpNorm_conv_sub {k f : ℝ → ℝ} (hk : Integrable k) (hf : MemLp f 2 volume) :
    lpNorm ((k ⋆ f) - f) 2 = ‖smear k (hf.toLp f) - hf.toLp f‖ := by
  rw [← toLp_conv hk hf, ← MemLp.toLp_sub, Lp.norm_toLp]
  rfl

private lemma inner_shift_eq {k : ℝ → ℝ} (hk : MemLp k 2 volume)
    (v : Lp ℝ 2 (volume : Measure ℝ)) (t : ℝ) :
    inner ℝ v (shift t (hk.toLp k)) = ((fun y ↦ k (-y)) ⋆ (v : ℝ → ℝ)) t := by
  have h1 := integral_sub_left_eq_self (fun y ↦ k (-y) * v (t - y)) volume t
  rw [inner_eq_integral, convolution_def]
  refine Eq.trans ?_ h1
  refine integral_congr_ae ?_
  filter_upwards [shift_toLp hk t] with x hx
  rw [hx, neg_sub, sub_sub_cancel, mul_comm]

private lemma inner_shift_sq {k : ℝ → ℝ} (hk : Integrable k) (hk2 : MemLp k 2 volume)
    (v : Lp ℝ 2 (volume : Measure ℝ)) :
    Integrable (fun t ↦ inner ℝ v (shift t (hk2.toLp k)) ^ 2) ∧
      ∫ t, inner ℝ v (shift t (hk2.toLp k)) ^ 2 ≤ ((∫ y, |k y|) * ‖v‖) ^ 2 := by
  have hk' : Integrable fun y ↦ k (-y) := hk.comp_neg
  have hm := memLp_conv hk' (Lp.memLp v)
  have h1 := sq_norm_toLp hm
  simp_rw [inner_shift_eq]
  refine ⟨hm.integrable_sq, ?_⟩
  rw [← h1, toLp_conv hk' (Lp.memLp v), Lp.toLp_coeFn]
  have h2 := norm_smear_le (k := fun y ↦ k (-y)) v
  rw [integral_neg_eq_self (fun y ↦ |k y|) volume] at h2
  gcongr

/-! ### Kernel estimates as sums of translations -/

section Estimates

variable {Ω : Type*} {n : ℕ} {count : Fin n → Ω → ℕ} {spike : Fin n → ℕ → Ω → ℝ}

/-- The sum of the translates of `v` to the observed points. -/
private noncomputable def spikeSum (count : Fin n → Ω → ℕ) (spike : Fin n → ℕ → Ω → ℝ) (ω : Ω)
    (v : Lp ℝ 2 (volume : Measure ℝ)) : Lp ℝ 2 (volume : Measure ℝ) :=
  ∑ i, ∑ j ∈ Finset.range (count i ω), shift (spike i j ω) v

private lemma toLp_kernelEstimate {K : ℝ → ℝ} {h : ℝ} (hv : MemLp (scaledKernel K h) 2 volume)
    (ω : Ω) : ∃ hm : MemLp (kernelEstimate K count spike h ω) 2 volume,
      hm.toLp _ = (n : ℝ)⁻¹ • spikeSum count spike ω (hv.toLp _) := by
  have h1 : (((n : ℝ)⁻¹ • spikeSum count spike ω (hv.toLp _) : Lp ℝ 2 (volume : Measure ℝ)) :
      ℝ → ℝ) =ᵐ[volume] kernelEstimate K count spike h ω := by
    have h2 := fun i j ↦ shift_toLp hv (spike i j ω)
    have h3 := Lp.coeFn_fun_finsetSum Finset.univ fun i ↦
      ∑ j ∈ Finset.range (count i ω), shift (spike i j ω) (hv.toLp _)
    have h4 := fun i ↦ Lp.coeFn_fun_finsetSum (Finset.range (count i ω)) fun j ↦
      shift (spike i j ω) (hv.toLp _)
    filter_upwards [Lp.coeFn_smul (n : ℝ)⁻¹ (spikeSum count spike ω (hv.toLp _)), h3,
      ae_all_iff.2 h4, ae_all_iff.2 fun i ↦ ae_all_iff.2 (h2 i)] with x h0 h5 h6 h7
    rw [h0, Pi.smul_apply, spikeSum, h5]
    simp only [h6, h7, smul_eq_mul, kernelEstimate]
    rw [div_eq_inv_mul]
  refine ⟨MemLp.ae_eq h1 (Lp.memLp _), Lp.ext ?_⟩
  exact (MemLp.coeFn_toLp _).trans h1.symm

private lemma smear_spikeSum {k : ℝ → ℝ} (hk : Integrable k) (ω : Ω)
    (v : Lp ℝ 2 (volume : Measure ℝ)) :
    smear k (spikeSum count spike ω v) = spikeSum count spike ω (smear k v) := by
  simp_rw [spikeSum, smear_sum hk, smear_shift]

private lemma spikeSum_sub (ω : Ω) (u v : Lp ℝ 2 (volume : Measure ℝ)) :
    spikeSum count spike ω (u - v) = spikeSum count spike ω u - spikeSum count spike ω v := by
  simp only [spikeSum, map_sub, Finset.sum_sub_distrib]

private lemma measurable_norm_sum_range [MeasurableSpace Ω] {E : Type*} [NormedAddCommGroup E]
    {F : Fin n → ℕ → Ω → E} (hc : ∀ i, Measurable (count i))
    (hF : ∀ i j, StronglyMeasurable (F i j)) :
    Measurable fun ω ↦ ‖∑ i, ∑ j ∈ Finset.range (count i ω), F i j ω‖ := by
  have h1 : ∀ m : Fin n → ℕ, Measurable fun ω ↦ ‖∑ i, ∑ j ∈ Finset.range (m i), F i j ω‖ :=
    fun m ↦ (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      Finset.stronglyMeasurable_fun_sum (Finset.range (m i)) fun j _ ↦ hF i j).norm.measurable
  have h2 : Measurable fun p : (Fin n → ℕ) × Ω ↦
      ‖∑ i, ∑ j ∈ Finset.range (p.1 i), F i j p.2‖ :=
    measurable_from_prod_countable_right h1
  have h3 : Measurable fun ω ↦ ((fun i ↦ count i ω), ω) :=
    (Measurable.of_eval hc).prodMk measurable_id
  exact h2.comp h3

private lemma measurable_norm_spikeSum [MeasurableSpace Ω] (hc : ∀ i, Measurable (count i))
    (hs : ∀ i j, Measurable (spike i j)) (v : Lp ℝ 2 (volume : Measure ℝ)) :
    Measurable fun ω ↦ ‖spikeSum count spike ω v‖ := by
  have h1 : StronglyMeasurable fun t ↦ shift t v := (continuous_shift v).stronglyMeasurable
  simp only [spikeSum]
  exact measurable_norm_sum_range hc fun i j ↦ h1.comp_measurable (hs i j)

end Estimates

/-! ### The pathwise oracle inequality -/

private lemma oracle_pathwise {H : Finset ℝ} {κ : ℝ → ℝ → ℝ} {k s : ℝ}
    (hκ : ∀ h ∈ H, Integrable (κ h)) (hk : ∀ h ∈ H, ∫ y, |κ h y| = k) (hs : 0 ≤ s)
    {e : ℝ → Lp ℝ 2 (volume : Measure ℝ)} {f : Lp ℝ 2 (volume : Measure ℝ)} {p A : ℝ → ℝ}
    (hcomm : ∀ h ∈ H, ∀ h' ∈ H, smear (κ h) (e h') = smear (κ h') (e h))
    (hdev : ∀ h ∈ H, ‖e h - smear (κ h) f‖ ≤ p h + s)
    (hA : ∀ h ∈ H, ∀ h' ∈ H, ‖smear (κ h) (e h') - e h'‖ ≤ A h + (1 + k) * p h')
    (hA' : ∀ h ∈ H, ∀ a, 0 ≤ a →
      (∀ h' ∈ H, ‖smear (κ h) (e h') - e h'‖ ≤ a + (1 + k) * p h') → A h ≤ a)
    (hp : ∀ h ∈ H, 0 ≤ p h) {g h : ℝ} (hg : g ∈ H) (hh : h ∈ H)
    (hsel : A g + (1 + k) * p g ≤ A h + (1 + k) * p h) :
    ‖e g - f‖ ≤ (1 + 2 * k) * ‖smear (κ h) f - f‖ + 3 * ((1 + k) * p h) + (3 + 2 * k) * s := by
  have hk0 : 0 ≤ k := by
    rw [← hk h hh]
    exact integral_nonneg fun _ ↦ abs_nonneg _
  have hB := norm_nonneg (smear (κ h) f - f)
  have h1 : A h ≤ (1 + k) * s + k * ‖smear (κ h) f - f‖ := by
    refine hA' h hh _ (by positivity) fun h' hh' ↦ ?_
    have h2 : smear (κ h) (e h') - e h' =
        smear (κ h) (e h' - smear (κ h') f) - (e h' - smear (κ h') f) +
          smear (κ h') (smear (κ h) f - f) := by
      rw [smear_sub (hκ h hh), smear_sub (hκ h' hh'), smear_smear (hκ h hh) (hκ h' hh')]
      abel
    have h3 := norm_smear_le (k := κ h) (e h' - smear (κ h') f)
    have h4 := norm_smear_le (k := κ h') (smear (κ h) f - f)
    rw [hk h hh] at h3
    rw [hk h' hh'] at h4
    have h5 := mul_le_mul_of_nonneg_left (hdev h' hh') (show 0 ≤ 1 + k by positivity)
    have h6 := norm_add_le (smear (κ h) (e h' - smear (κ h') f) - (e h' - smear (κ h') f))
      (smear (κ h') (smear (κ h) f - f))
    have h7 := norm_sub_le (smear (κ h) (e h' - smear (κ h') f)) (e h' - smear (κ h') f)
    rw [h2]
    linarith
  have h7 : e g - f = (smear (κ g) (e h) - e h) - (smear (κ h) (e g) - e g) +
      ((e h - smear (κ h) f) + (smear (κ h) f - f)) := by
    rw [hcomm h hh g hg]
    abel
  have h8 := hA h hh g hg
  have h9 := hA g hg h hh
  have h10 := hdev h hh
  have h11 := norm_add_le ((smear (κ g) (e h) - e h) - (smear (κ h) (e g) - e g))
    ((e h - smear (κ h) f) + (smear (κ h) f - f))
  have h12 := norm_sub_le (smear (κ g) (e h) - e h) (smear (κ h) (e g) - e g)
  have h13 := norm_add_le (e h - smear (κ h) f) (smear (κ h) f - f)
  have h14 := mul_nonneg hk0 (hp h hh)
  rw [h7]
  linarith

/-! ### The excess of the centred sum as a measurable functional of the points -/

open Classical in
/-- The identity kernel on finite measures, and zero on infinite ones. -/
private noncomputable def finitePart : Kernel (Measure ℝ) ℝ where
  toFun η := if η Set.univ < ∞ then η else 0
  measurable' := Measurable.ite (measurableSet_lt (Measure.measurable_coe .univ)
    measurable_const) measurable_id measurable_const

private lemma finitePart_apply {η : Measure ℝ} (hη : η Set.univ < ∞) : finitePart η = η := by
  change (if η Set.univ < ∞ then η else 0) = η
  simp [hη]

private lemma isSFiniteKernel_finitePart : IsSFiniteKernel finitePart := by
  classical
  let κ : ℕ → Kernel (Measure ℝ) ℝ := fun k ↦
    { toFun := fun η ↦ if (k : ℝ≥0∞) ≤ η Set.univ ∧ η Set.univ < k + 1 then η else 0
      measurable' := Measurable.ite
        ((measurableSet_le measurable_const (Measure.measurable_coe .univ)).inter
          (measurableSet_lt (Measure.measurable_coe .univ) measurable_const))
        measurable_id measurable_const }
  have hκ : ∀ k η, κ k η =
      if (k : ℝ≥0∞) ≤ η Set.univ ∧ η Set.univ < k + 1 then η else 0 := fun _ _ ↦ rfl
  refine ⟨⟨κ, fun k ↦ ⟨⟨k + 1, by finiteness, fun η ↦ ?_⟩⟩, ?_⟩⟩
  · rw [hκ]
    split_ifs with h
    · exact h.2.le
    · simp
  · ext η s hs
    rw [Kernel.sum_apply' _ _ hs]
    simp_rw [hκ]
    by_cases hη : η Set.univ < ∞
    · rw [finitePart_apply hη]
      obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, (r : ℝ≥0∞) = η Set.univ :=
        ⟨_, ENNReal.coe_toNNReal hη.ne⟩
      have h1 : ∀ k : ℕ, ((k : ℝ≥0∞) ≤ η Set.univ ∧ η Set.univ < k + 1) ↔ ⌊r⌋₊ = k := fun k ↦ by
        rw [← hr, Nat.floor_eq_iff zero_le]
        norm_cast
      simp_rw [h1]
      rw [tsum_eq_single ⌊r⌋₊ fun k hk ↦ by simp [hk.symm]]
      simp
    · have h1 : finitePart η = 0 := by
        change (if η Set.univ < ∞ then η else 0) = 0
        simp [hη]
      have h2 : η Set.univ = ∞ := not_lt_top_iff.1 hη
      have h3 : ∀ k : ℕ, ¬ ((k : ℝ≥0∞) ≤ η Set.univ ∧ η Set.univ < k + 1) := fun k hk ↦ by
        rw [h2] at hk
        exact not_top_lt hk.2
      simp [h1, h3]

/-- The part of the squared norm of the centred sum of translates of `v` over the points of a
finite counting measure that exceeds `a` times the number of points. -/
private noncomputable def excess (v q : Lp ℝ 2 (volume : Measure ℝ)) (a : ℝ) (η : Measure ℝ) :
    ℝ≥0∞ :=
  ENNReal.ofReal (‖∫ t, (shift t v - q) ∂(finitePart η)‖ ^ 2 - a * (η Set.univ).toReal)

private lemma measurable_excess (v q : Lp ℝ 2 (volume : Measure ℝ)) (a : ℝ) :
    Measurable (excess v q a) := by
  have := isSFiniteKernel_finitePart
  have h1 : StronglyMeasurable fun t ↦ shift t v - q :=
    ((continuous_shift v).sub continuous_const).stronglyMeasurable
  have h2 := (h1.integral_kernel (κ := finitePart)).norm.measurable
  exact ((h2.pow_const 2).sub
    ((Measure.measurable_coe .univ).ennreal_toReal.const_mul a)).ennreal_ofReal

private lemma excess_sum_dirac {ι : Type*} (s : Finset ι) (T : ι → ℝ)
    (v q : Lp ℝ 2 (volume : Measure ℝ)) (a : ℝ) :
    excess v q a (∑ i ∈ s, Measure.dirac (T i)) =
      ENNReal.ofReal (‖∑ i ∈ s, (shift (T i) v - q)‖ ^ 2 - a * s.card) := by
  have h1 : (∑ i ∈ s, Measure.dirac (T i)) Set.univ = (s.card : ℝ≥0∞) := by simp
  have h2 : (∑ i ∈ s, Measure.dirac (T i)) Set.univ < ∞ := by
    rw [h1]
    exact ENNReal.natCast_lt_top _
  rw [excess, finitePart_apply h2, h1, ENNReal.toReal_natCast,
    integral_finsetSum_measure fun i _ ↦ integrable_dirac (by finiteness)]
  simp_rw [integral_dirac]

private lemma excess_countingMeasure {m : ℕ} (x : Fin m → ℝ)
    (v q : Lp ℝ 2 (volume : Measure ℝ)) (a : ℝ) :
    excess v q a (countingMeasure x) =
      ENNReal.ofReal (‖∑ i, (shift (x i) v - q)‖ ^ 2 - a * m) := by
  rw [countingMeasure, excess_sum_dirac, Finset.card_univ, Fintype.card_fin]

private lemma excess_pointMeasure {Ω : Type*} {n : ℕ} (count : Fin n → Ω → ℕ)
    (spike : Fin n → ℕ → Ω → ℝ) (ω : Ω) (v q : Lp ℝ 2 (volume : Measure ℝ)) (a : ℝ) :
    excess v q a (pointMeasure count spike ω) = ENNReal.ofReal
      (‖spikeSum count spike ω v - (totalCount count ω : ℝ) • q‖ ^ 2 - a * totalCount count ω) := by
  have h1 : pointMeasure count spike ω =
      ∑ x ∈ Finset.univ.sigma fun i ↦ Finset.range (count i ω),
        Measure.dirac (spike x.1 x.2 ω) := by
    rw [pointMeasure, Finset.sum_sigma']
  have h2 : (Finset.univ.sigma fun i ↦ Finset.range (count i ω)).card = totalCount count ω := by
    simp [Finset.card_sigma, totalCount]
  rw [h1, excess_sum_dirac, h2, Finset.sum_sub_distrib, Finset.sum_const, h2, spikeSum,
    Finset.sum_sigma', Nat.cast_smul_eq_nsmul]

/-! ### The intensity of the superposed points and the moments of their number -/

/-- The intensity measure `n f(x) dx` of the superposed observations. -/
private noncomputable def pointIntensity (n : ℕ) (f : ℝ → ℝ) : Measure ℝ :=
  (n : ℝ≥0∞) • volume.withDensity fun x ↦ ENNReal.ofReal (f x)

private lemma integral_pointIntensity {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → ℝ} (n : ℕ) (hf : Integrable f) (hf0 : ∀ᵐ x, 0 ≤ f x) (g : ℝ → G) :
    ∫ t, g t ∂(pointIntensity n f) = (n : ℝ) • ∫ t, f t • g t := by
  rw [pointIntensity, integral_smul_measure, integral_withDensity_eq_integral_toReal_smul₀
    hf.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    ENNReal.toReal_natCast]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hf0] with x hx
  rw [ENNReal.toReal_ofReal hx]

private lemma pointIntensity_univ {f : ℝ → ℝ} (n : ℕ) (hf : Integrable f)
    (hf0 : ∀ᵐ x, 0 ≤ f x) : pointIntensity n f Set.univ = ENNReal.ofReal (n * lpNorm f 1) := by
  have h1 : lpNorm f 1 = ∫ x, f x := by
    rw [lpNorm_one_eq hf]
    refine integral_congr_ae ?_
    filter_upwards [hf0] with x hx
    rw [abs_of_nonneg hx]
  rw [pointIntensity, smul_apply, withDensity_apply _ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf hf0, smul_eq_mul, h1,
    ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} {count : Fin n → Ω → ℕ}
  {spike : Fin n → ℕ → Ω → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ] {θ : ℝ}

private lemma lintegral_totalCount (hN : Measurable (pointMeasure count spike))
    (hlaw : P.map (pointMeasure count spike) = poissonPointProcess μ) :
    ∫⁻ ω, (totalCount count ω : ℝ≥0∞) ∂P = μ Set.univ := by
  have h1 := MathlibExt.Probability.PoissonPointProcess.lintegral_lintegral μ
    (f := fun _ ↦ 1) measurable_const
  simp only [lintegral_one] at h1
  rw [← h1, ← hlaw, lintegral_map (Measure.measurable_coe .univ) hN]
  simp_rw [pointMeasure_univ]

private lemma lintegral_totalCount_sub_sq (hN : Measurable (pointMeasure count spike))
    (hlaw : P.map (pointMeasure count spike) = poissonPointProcess μ)
    (hθ : μ Set.univ = ENNReal.ofReal θ) (hθ0 : 0 ≤ θ) :
    ∫⁻ ω, ENNReal.ofReal (((totalCount count ω : ℝ) - θ) ^ 2) ∂P = ENNReal.ofReal θ := by
  have hg : Measurable fun y : ℝ≥0∞ ↦ ENNReal.ofReal ((y.toReal - θ) ^ 2) := by fun_prop
  have hr : ((μ Set.univ).toNNReal : ℝ) = θ := by
    change (μ Set.univ).toReal = θ
    rw [hθ, ENNReal.toReal_ofReal hθ0]
  have hcast : Measurable (Nat.cast : ℕ → ℝ≥0∞) := measurable_from_nat
  have h1 : ∫⁻ ω, ENNReal.ofReal (((totalCount count ω : ℝ) - θ) ^ 2) ∂P =
      ∫⁻ y, ENNReal.ofReal ((y.toReal - θ) ^ 2)
        ∂((poissonPointProcess μ).map fun η ↦ η Set.univ) := by
    have h0 : ∫⁻ ν, ENNReal.ofReal (((ν Set.univ).toReal - θ) ^ 2)
        ∂(P.map (pointMeasure count spike)) = ∫⁻ ω, ENNReal.ofReal
          (((pointMeasure count spike ω Set.univ).toReal - θ) ^ 2) ∂P :=
      lintegral_map (hg.comp (Measure.measurable_coe .univ)) hN
    rw [lintegral_map hg (Measure.measurable_coe .univ), ← hlaw, h0]
    simp_rw [pointMeasure_univ, ENNReal.toReal_natCast]
  have h2 : MemLp (fun m : ℕ ↦ (m : ℝ)) 2 (poissonMeasure (μ Set.univ).toNNReal) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2 (integrable_natCast_sq_poissonMeasure _)
  have h3 := variance_natCast_poissonMeasure (μ Set.univ).toNNReal
  rw [variance_eq_integral (by fun_prop), integral_natCast_poissonMeasure, hr] at h3
  rw [h1, MathlibExt.Probability.PoissonPointProcess.map_apply_eq_poissonMeasure μ .univ,
    lintegral_map hg hcast]
  simp_rw [ENNReal.toReal_natCast]
  have h4 : Integrable (fun m : ℕ ↦ ((m : ℝ) - θ) ^ 2) (poissonMeasure (μ Set.univ).toNNReal) :=
    (h2.sub (memLp_const θ)).integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal h4 (ae_of_all _ fun _ ↦ sq_nonneg _), h3]

end Moments

/-! ### The bias of a kernel of high order -/

private lemma taylor_chain_bound {M : ℝ} : ∀ (r : ℕ) (p : ℕ → ℝ → ℝ),
    (∀ j t, HasDerivAt (p j) (p (j + 1) t) t) → (∀ t, |p r t| ≤ M) →
    ∀ t, |p 0 t - ∑ j ∈ Finset.range r, p j 0 * t ^ j / (j.factorial : ℝ)| ≤ M * |t| ^ r
  | 0, p, _, hb, t => by simpa using hb t
  | r + 1, p, hp, hb, t => by
    have hM : 0 ≤ M := (abs_nonneg _).trans (hb 0)
    have ih := taylor_chain_bound r (fun j ↦ p (j + 1)) (fun j ↦ hp (j + 1)) hb
    have hR : ∀ s, HasDerivAt
        (fun t ↦ p 0 t - ∑ j ∈ Finset.range (r + 1), p j 0 * t ^ j / (j.factorial : ℝ))
        (p (0 + 1) s - ∑ j ∈ Finset.range r, p (j + 1) 0 * s ^ j / (j.factorial : ℝ)) s :=
        fun s ↦ by
      refine (hp 0 s).sub ?_
      have h2 : ∀ j ∈ Finset.range (r + 1), HasDerivAt (fun t ↦ p j 0 * t ^ j / (j.factorial : ℝ))
          (p j 0 * (j * s ^ (j - 1)) / (j.factorial : ℝ)) s := fun j _ ↦
        ((hasDerivAt_pow j s).const_mul _).div_const _
      convert HasDerivAt.fun_sum h2 using 1
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, zero_div, add_zero, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.factorial_succ]
      push_cast
      have h3 : (j.factorial : ℝ) ≠ 0 := by positivity
      field_simp
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.uIcc 0 t)
      (C := M * |t| ^ r) (fun s _ ↦ (hR s).hasDerivWithinAt) (fun s hs ↦ ?_)
      (convex_uIcc 0 t) Set.left_mem_uIcc Set.right_mem_uIcc
    · have h0 : p 0 0 - ∑ j ∈ Finset.range (r + 1), p j 0 * 0 ^ j / (j.factorial : ℝ) = 0 := by
        rw [Finset.sum_range_succ']
        simp
      rw [h0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, ← pow_succ] at h
      exact h
    · refine (ih s).trans ?_
      have h4 : |s| ≤ |t| := by simpa using Set.abs_sub_left_of_mem_uIcc hs
      gcongr

private lemma contDiff_iteratedDeriv {φ : ℝ → ℝ} (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (j : ℕ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (iteratedDeriv j φ) := by
  rw [iteratedDeriv_eq_iterate]
  exact hφ.iterate_deriv j

private lemma hasCompactSupport_iteratedDeriv {φ : ℝ → ℝ} (hφ : HasCompactSupport φ) (j : ℕ) :
    HasCompactSupport (iteratedDeriv j φ) := by
  induction j with
  | zero => simpa using hφ
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

private lemma hasDerivAt_correlation {f φ : ℝ → ℝ} (hf : Integrable f)
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hφc : HasCompactSupport φ) (j : ℕ) (t : ℝ) :
    HasDerivAt (fun t ↦ ∫ x, f x * iteratedDeriv j φ (x + t))
      (∫ x, f x * iteratedDeriv (j + 1) φ (x + t)) t := by
  have h1 : ∀ (ψ : ℝ → ℝ) (t : ℝ), ((fun x ↦ f (-x)) ⋆ ψ) t = ∫ x, f x * ψ (x + t) := fun ψ t ↦ by
    have h2 := integral_neg_eq_self (fun x ↦ f x * ψ (x + t)) volume
    rw [← h2, convolution_def]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [neg_add_eq_sub]
  have h3 := (hasCompactSupport_iteratedDeriv hφc j).hasDerivAt_convolution_right
    (ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume) (hf.comp_neg.locallyIntegrable)
    ((contDiff_iteratedDeriv hφ j).of_le (by exact_mod_cast le_top)) t
  rw [← iteratedDeriv_succ, h1] at h3
  refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  exact (h1 _ s).symm

private lemma shift_neg_toLp {φ : ℝ → ℝ} (hφ : MemLp φ 2 volume) (t : ℝ) {g : ℝ → ℝ}
    (hg : MemLp g 2 volume) :
    ∫ x, g x * φ (x + t) = inner ℝ (hg.toLp g) (shift (-t) (hφ.toLp φ)) := by
  rw [inner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp, shift_toLp hφ (-t)] with x h1 h2
  rw [h1, h2, sub_neg_eq_add]

/-- Testing the bias of a kernel of order `r` against a smooth compactly supported function. -/
private lemma abs_inner_bias_le {K f g φ : ℝ → ℝ} {r : ℕ} {h : ℝ} (hr : 0 < r) (hh : 0 < h)
    (hK : Integrable K) (hK1 : ∫ x, K x = 1) (hord : KernelOrderAtLeast K r)
    (hf : Integrable f) (hf2 : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hfg : ∀ φ : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
      (∫ x, f x * iteratedDeriv r φ x) = (-1 : ℝ) ^ r * ∫ x, g x * φ x)
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hφc : HasCompactSupport φ) (hφ2 : MemLp φ 2 volume) :
    |inner ℝ (smear (scaledKernel K h) (hf2.toLp f) - hf2.toLp f) (hφ2.toLp φ)| ≤
      ‖hg.toLp g‖ * (∫ u, |u| ^ r * |K u|) * h ^ r * ‖hφ2.toLp φ‖ := by
  obtain ⟨hKr, hmom⟩ := hord
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℝ → ℝ, p = fun j t ↦ ∫ x, f x * iteratedDeriv j φ (x + t) :=
    ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = ‖hg.toLp g‖ * ‖hφ2.toLp φ‖ := ⟨_, rfl⟩
  have hpd : ∀ j t, HasDerivAt (p j) (p (j + 1) t) t := fun j t ↦ by
    rw [hp]
    exact hasDerivAt_correlation hf hφ hφc j t
  have hpr : ∀ t, |p r t| ≤ M := fun t ↦ by
    have h1 := hfg (fun x ↦ φ (x + t)) (hφ.comp (contDiff_id.add contDiff_const))
      (hφc.comp_homeomorph (Homeomorph.addRight t))
    rw [iteratedDeriv_comp_add_const] at h1
    have h2 : p r t = ∫ x, f x * iteratedDeriv r φ (x + t) := by rw [hp]
    rw [h2, h1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, shift_neg_toLp hφ2 t hg, hM]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [LinearIsometry.norm_map]
  obtain ⟨R, hR⟩ : ∃ R : ℝ → ℝ,
      R = fun t ↦ p 0 t - ∑ j ∈ Finset.range r, p j 0 * t ^ j / (j.factorial : ℝ) := ⟨_, rfl⟩
  have hRb : ∀ t, |R t| ≤ M * |t| ^ r := fun t ↦ by
    rw [hR]
    exact taylor_chain_bound r p hpd hpr t
  have hp0c : Continuous (p 0) := continuous_iff_continuousAt.2 fun t ↦ (hpd 0 t).continuousAt
  have hRc : Continuous R := by
    rw [hR]
    fun_prop
  have hKR : Integrable fun u ↦ K u * R (h * u) := by
    refine (hKr.const_mul (M * h ^ r)).mono'
      (hK.aestronglyMeasurable.mul (hRc.comp (by fun_prop)).aestronglyMeasurable)
      (ae_of_all _ fun u ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := hRb (h * u)
    rw [abs_mul, abs_of_pos hh, mul_pow] at h1
    calc |K u| * |R (h * u)| ≤ |K u| * (M * (h ^ r * |u| ^ r)) := by gcongr
      _ = _ := by ring
  have hKj : ∀ j ∈ Finset.range r, Integrable fun u ↦ u ^ j * K u := fun j hj ↦ by
    refine (hK.norm.add hKr).mono'
      ((by fun_prop : Continuous fun u : ℝ ↦ u ^ j).aestronglyMeasurable.mul
        hK.aestronglyMeasurable) (ae_of_all _ fun u ↦ ?_)
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : |u| ^ j ≤ 1 + |u| ^ r := by
      rcases le_total |u| 1 with h2 | h2
      · have h3 := pow_le_one₀ (n := j) (abs_nonneg u) h2
        have h4 : 0 ≤ |u| ^ r := by positivity
        linarith
      · have h3 := pow_le_pow_right₀ h2 (Finset.mem_range.1 hj).le
        linarith
    calc |u| ^ j * |K u| ≤ (1 + |u| ^ r) * |K u| := by gcongr
      _ = _ := by simp only [Pi.add_apply, Real.norm_eq_abs]; ring
  have hpoly : ∫ u, ∑ j ∈ Finset.range r,
      p j 0 * h ^ j / (j.factorial : ℝ) * (u ^ j * K u) = p 0 0 := by
    rw [integral_finsetSum _ fun j hj ↦ (hKj j hj).const_mul _]
    simp_rw [integral_const_mul]
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 hr) fun j hj hj0 ↦ by
      rw [hmom j (Nat.pos_of_ne_zero hj0) (Finset.mem_range.1 hj), mul_zero]]
    simp [hK1]
  have hinner : inner ℝ (smear (scaledKernel K h) (hf2.toLp f)) (hφ2.toLp φ) =
      ∫ u, K u * p 0 (h * u) := by
    have h1 : ∀ y, inner ℝ (shift y (hf2.toLp f)) (hφ2.toLp φ) = p 0 y := fun y ↦ by
      have h2 : hφ2.toLp φ = shift y (shift (-y) (hφ2.toLp φ)) := by
        rw [shift_shift, add_neg_cancel]
        refine Lp.ext ?_
        filter_upwards [shift_coe 0 (hφ2.toLp φ)] with x hx
        rw [hx, sub_zero]
      rw [h2, LinearIsometry.inner_map_map, ← shift_neg_toLp hφ2 y hf2, hp]
      simp only [iteratedDeriv_zero]
    rw [real_inner_comm, smear, ← integral_inner (integrable_smul_shift
      (integrable_scaledKernel hK hh) _)]
    have h3 := Measure.integral_comp_div (fun u ↦ K u * p 0 (h * u)) h
    rw [abs_of_pos hh, smul_eq_mul] at h3
    rw [← mul_right_inj' hh.ne', ← h3, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only
    rw [inner_smul_right, real_inner_comm, h1, scaledKernel, mul_div_cancel₀ _ hh.ne']
    field_simp
  have hmain : inner ℝ (smear (scaledKernel K h) (hf2.toLp f) - hf2.toLp f) (hφ2.toLp φ) =
      ∫ u, K u * R (h * u) := by
    have h0 : inner ℝ (hf2.toLp f) (hφ2.toLp φ) = p 0 0 := by
      rw [inner_eq_integral, hp]
      refine integral_congr_ae ?_
      filter_upwards [hf2.coeFn_toLp, hφ2.coeFn_toLp] with x h1 h2
      simp [h1, h2]
    have h1 : ∀ u, K u * p 0 (h * u) = K u * R (h * u) +
        ∑ j ∈ Finset.range r, p j 0 * h ^ j / (j.factorial : ℝ) * (u ^ j * K u) := fun u ↦ by
      rw [hR]
      simp only
      rw [mul_sub, Finset.mul_sum, sub_add, ← Finset.sum_sub_distrib,
        Finset.sum_eq_zero fun j _ ↦ by rw [mul_pow]; ring, sub_zero]
    rw [inner_sub_left, hinner, h0]
    simp_rw [h1]
    rw [integral_add hKR (integrable_finsetSum _ fun j hj ↦ (hKj j hj).const_mul _), hpoly,
      add_sub_cancel_right]
  rw [hmain, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hKr.const_mul (M * h ^ r)) (ae_of_all _ fun u ↦ ?_)).trans
    (le_of_eq ?_)
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := hRb (h * u)
    rw [abs_mul, abs_of_pos hh, mul_pow] at h1
    calc |K u| * |R (h * u)| ≤ |K u| * (M * (h ^ r * |u| ^ r)) := by gcongr
      _ = _ := by ring
  · rw [integral_const_mul, hM]
    ring

/-- The bias of a kernel of order `r` at bandwidth `h` is of order `h ^ r`. -/
private lemma norm_bias_le {K f g : ℝ → ℝ} {r : ℕ} {h : ℝ} (hr : 0 < r) (hh : 0 < h)
    (hK : Integrable K) (hK1 : ∫ x, K x = 1) (hord : KernelOrderAtLeast K r)
    (hf : Integrable f) (hf2 : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hfg : ∀ φ : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
      (∫ x, f x * iteratedDeriv r φ x) = (-1 : ℝ) ^ r * ∫ x, g x * φ x) :
    ‖smear (scaledKernel K h) (hf2.toLp f) - hf2.toLp f‖ ≤
      ‖hg.toLp g‖ * (∫ u, |u| ^ r * |K u|) * h ^ r := by
  obtain ⟨w, hw⟩ : ∃ w, w = smear (scaledKernel K h) (hf2.toLp f) - hf2.toLp f := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ‖hg.toLp g‖ * (∫ u, |u| ^ r * |K u|) * h ^ r := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    have : 0 ≤ ∫ u, |u| ^ r * |K u| := integral_nonneg fun u ↦ by positivity
    rw [hB]
    positivity
  have hclosed : IsClosed {v : Lp ℝ 2 (volume : Measure ℝ) | |inner ℝ w v| ≤ B * ‖v‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hall : ∀ v, |inner ℝ w v| ≤ B * ‖v‖ := fun v ↦ by
    have hd := Lp.dense_hasCompactSupport_contDiff (E := ℝ) (F := ℝ) (μ := volume)
      (p := 2) (by norm_num)
    refine hclosed.closure_subset_iff.2 ?_ (hd v)
    rintro u ⟨φ, hu, hφc, hφ⟩
    have hφ2 : MemLp φ 2 volume := MemLp.ae_eq hu (Lp.memLp u)
    have h1 : u = hφ2.toLp φ := Lp.ext (hu.trans hφ2.coeFn_toLp.symm)
    rw [Set.mem_ofPred_eq, h1, hw, hB]
    exact abs_inner_bias_le hr hh hK hK1 hord hf hf2 hg hfg hφ hφc hφ2
  rw [← hw, ← hB]
  have h1 := hall w
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), sq] at h1
  rcases (norm_nonneg w).eq_or_lt with h2 | h2
  · rw [← h2]
    exact hB0
  · exact le_of_mul_le_mul_right h1 h2

/-! ### Balancing the oracle value over the grid -/

private lemma exists_grid_balance {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 0 < n)
    (hgrid : (reciprocalGrid δ n).Nonempty) (r : ℕ) :
    ∃ h ∈ reciprocalGrid δ n,
      (h ^ r) ^ 2 ≤ (1 + (2 / δ) ^ (2 * r)) *
        Real.rpow n (-(2 * (r : ℝ)) / (2 * (r : ℝ) + 1)) ∧
      1 / ((n : ℝ) * h) ≤ 2 * Real.rpow n (-(2 * (r : ℝ)) / (2 * (r : ℝ) + 1)) ∧
      1 / (n : ℝ) ≤ Real.rpow n (-(2 * (r : ℝ)) / (2 * (r : ℝ) + 1)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (n : ℝ) ^ (1 / (2 * (r : ℝ) + 1)) := ⟨_, rfl⟩
  have hx1 : 1 ≤ x := by
    rw [hx]
    exact Real.one_le_rpow hn1 (by positivity)
  have hx0 : 0 < x := by linarith
  have hxn : x ^ (2 * r) * x = n := by
    rw [← pow_succ, hx, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    push_cast
    rw [one_div_mul_cancel (by positivity), Real.rpow_one]
  have hρ : Real.rpow n (-(2 * (r : ℝ)) / (2 * (r : ℝ) + 1)) = 1 / x ^ (2 * r) := by
    rw [eq_div_iff (by positivity), hx, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le,
      Real.rpow_eq_pow, ← Real.rpow_add hn0]
    push_cast
    rw [show -(2 * (r : ℝ)) / (2 * r + 1) + 1 / (2 * r + 1) * (2 * r) = 0 by field_simp; ring,
      Real.rpow_zero]
  obtain ⟨M, hM⟩ : ∃ M, M = ⌊δ * n⌋₊ := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by
    obtain ⟨_, h1⟩ := hgrid
    obtain ⟨D, hD, -⟩ := Finset.mem_image.1 h1
    rw [← hM, Finset.mem_Icc] at hD
    exact hD.1.trans hD.2
  have hc1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_ceil_iff.2 hx0
  have hD1 : 1 ≤ min ⌈x⌉₊ M := le_min hc1 hM1
  have hDpos : (0 : ℝ) < (min ⌈x⌉₊ M : ℕ) := by exact_mod_cast hD1
  have hxr1 : 1 ≤ x ^ (2 * r) := one_le_pow₀ hx1
  rw [hρ]
  refine ⟨((min ⌈x⌉₊ M : ℕ) : ℝ)⁻¹, ?_, ?_, ?_, ?_⟩
  · rw [reciprocalGrid, ← hM]
    exact Finset.mem_image.2 ⟨_, Finset.mem_Icc.2 ⟨hD1, min_le_right _ _⟩, rfl⟩
  · rw [← pow_mul, mul_comm r 2, inv_pow, ← one_div]
    rcases le_total ⌈x⌉₊ M with h1 | h1
    · rw [min_eq_left h1]
      have h2 : 1 / (⌈x⌉₊ : ℝ) ^ (2 * r) ≤ 1 / x ^ (2 * r) := by
        gcongr
        exact Nat.le_ceil x
      refine h2.trans (le_mul_of_one_le_left (by positivity) ?_)
      have : 0 ≤ (2 / δ) ^ (2 * r) := by positivity
      linarith
    · rw [min_eq_right h1]
      have h2 : δ * n / 2 ≤ M := by
        have h3 := Nat.lt_floor_add_one (δ * n)
        rw [← hM] at h3
        have h4 : (1 : ℝ) ≤ M := by exact_mod_cast hM1
        linarith
      have h5 : x ≤ n := by
        rw [← hxn]
        exact le_mul_of_one_le_left hx0.le hxr1
      have h6 : δ * x / 2 ≤ M := le_trans (by gcongr) h2
      calc 1 / (M : ℝ) ^ (2 * r) ≤ 1 / (δ * x / 2) ^ (2 * r) := by gcongr
        _ = (2 / δ) ^ (2 * r) * (1 / x ^ (2 * r)) := by
            rw [div_pow, div_pow, mul_pow]
            field_simp
        _ ≤ _ := by
            gcongr
            linarith
  · have h1 : ((min ⌈x⌉₊ M : ℕ) : ℝ) ≤ 2 * x := by
      have h2 : ((min ⌈x⌉₊ M : ℕ) : ℝ) ≤ ⌈x⌉₊ := by exact_mod_cast min_le_left _ _
      have h3 := Nat.ceil_lt_add_one hx0.le
      linarith
    rw [← div_eq_mul_inv, one_div_div, ← hxn, div_le_iff₀ (by positivity)]
    calc ((min ⌈x⌉₊ M : ℕ) : ℝ) ≤ 2 * x := h1
      _ = _ := by field_simp
  · rw [← hxn]
    gcongr
    exact le_mul_of_one_le_right (by positivity) hx1

/-! ### Measurable selection of the bandwidth -/

open Classical in
/-- The rescaled kernel as an element of `L²`. -/
private noncomputable def kernelVec (K : ℝ → ℝ) (h : ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
  if hv : MemLp (scaledKernel K h) 2 volume then hv.toLp _ else 0

private lemma kernelVec_eq {K : ℝ → ℝ} {h : ℝ} (hv : MemLp (scaledKernel K h) 2 volume) :
    kernelVec K h = hv.toLp _ := by
  rw [kernelVec, dite_eq_left hv]

/-- The kernel estimate as an element of `L²`. -/
private noncomputable def estimateVec {Ω : Type*} {n : ℕ} (K : ℝ → ℝ) (count : Fin n → Ω → ℕ)
    (spike : Fin n → ℕ → Ω → ℝ) (ω : Ω) (h : ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
  (n : ℝ)⁻¹ • spikeSum count spike ω (kernelVec K h)

section Selection

variable {Ω : Type*} {n : ℕ} {count : Fin n → Ω → ℕ} {spike : Fin n → ℕ → Ω → ℝ}
  {K : ℝ → ℝ} {η : ℝ} {H : Finset ℝ}

private lemma lpNorm_double_smoothing (hKm : Measurable K) (hK : Integrable K)
    (hK2 : MemLp K 2 volume) {h h' : ℝ} (hh : 0 < h) (hh' : 0 < h') (ω : Ω) :
    lpNorm ((scaledKernel K h ⋆ kernelEstimate K count spike h' ω) -
        kernelEstimate K count spike h' ω) 2 =
      ‖smear (scaledKernel K h) (estimateVec K count spike ω h') -
        estimateVec K count spike ω h'‖ := by
  have hv := memLp_scaledKernel hKm hK2 hh'
  obtain ⟨hm, he⟩ := toLp_kernelEstimate (count := count) (spike := spike) hv ω
  rw [lpNorm_conv_sub (integrable_scaledKernel hK hh) hm, he, estimateVec, kernelVec_eq hv]

private lemma le_discrepancy (hKm : Measurable K) (hK : Integrable K) (hK2 : MemLp K 2 volume)
    (hH : ∀ h ∈ H, 0 < h) {h h' : ℝ} (hh : h ∈ H) (hh' : h' ∈ H) (ω : Ω) :
    ‖smear (scaledKernel K h) (estimateVec K count spike ω h') - estimateVec K count spike ω h'‖ ≤
      discrepancy K η H count spike h ω + penalty K η count h' ω := by
  rw [← lpNorm_double_smoothing hKm hK hK2 (hH h hh) (hH h' hh') ω, ← sub_le_iff_le_add]
  refine (le_max_right 0 _).trans (le_csSup ?_ ⟨h', hh', rfl⟩)
  have h1 : {a | ∃ h' ∈ H, a = max 0 (lpNorm
      ((scaledKernel K h ⋆ kernelEstimate K count spike h' ω) -
        kernelEstimate K count spike h' ω) 2 - penalty K η count h' ω)} =
      (fun h' ↦ max 0 (lpNorm ((scaledKernel K h ⋆ kernelEstimate K count spike h' ω) -
        kernelEstimate K count spike h' ω) 2 - penalty K η count h' ω)) '' (H : Set ℝ) := by
    ext a
    simp [eq_comm]
  rw [h1]
  exact (H.finite_toSet.image _).bddAbove

private lemma discrepancy_le (hKm : Measurable K) (hK : Integrable K) (hK2 : MemLp K 2 volume)
    (hH : ∀ h ∈ H, 0 < h) {h : ℝ} (hh : h ∈ H) (ω : Ω) {a : ℝ} (ha : 0 ≤ a)
    (hle : ∀ h' ∈ H, ‖smear (scaledKernel K h) (estimateVec K count spike ω h') -
      estimateVec K count spike ω h'‖ ≤ a + penalty K η count h' ω) :
    discrepancy K η H count spike h ω ≤ a := by
  refine csSup_le ⟨_, h, hh, rfl⟩ ?_
  rintro _ ⟨h', hh', rfl⟩
  rw [lpNorm_double_smoothing hKm hK hK2 (hH h hh) (hH h' hh') ω]
  exact max_le ha (sub_le_iff_le_add.2 (hle h' hh'))

private lemma measurable_totalCount [MeasurableSpace Ω] (hc : ∀ i, Measurable (count i)) :
    Measurable (totalCount count) :=
  Finset.measurable_fun_sum _ fun i _ ↦ hc i

private lemma measurable_penalty [MeasurableSpace Ω] (hc : ∀ i, Measurable (count i)) (h : ℝ) :
    Measurable (penalty K η count h) := by
  have h1 : Measurable fun ω ↦ (totalCount count ω : ℝ) :=
    measurable_from_nat.comp (measurable_totalCount hc)
  exact (h1.sqrt.const_mul _).div_const _

private lemma measurable_discrepancy [MeasurableSpace Ω] (hc : ∀ i, Measurable (count i))
    (hs : ∀ i j, Measurable (spike i j)) (hKm : Measurable K) (hK : Integrable K)
    (hK2 : MemLp K 2 volume) (hH : ∀ h ∈ H, 0 < h) {h : ℝ} (hh : h ∈ H) :
    Measurable (discrepancy K η H count spike h) := by
  have hne : H.Nonempty := ⟨h, hh⟩
  have h1 : discrepancy K η H count spike h = H.sup' hne fun h' ω ↦
      max 0 (lpNorm ((scaledKernel K h ⋆ kernelEstimate K count spike h' ω) -
        kernelEstimate K count spike h' ω) 2 - penalty K η count h' ω) := by
    ext ω
    rw [Finset.sup'_apply, Finset.sup'_eq_csSup_image, discrepancy]
    congr 1
    ext a
    simp [eq_comm]
  rw [h1]
  refine Finset.measurable_sup' _ fun h' hh' ↦ measurable_const.max
    (Measurable.sub ?_ (measurable_penalty hc h'))
  have h2 : ∀ ω, lpNorm ((scaledKernel K h ⋆ kernelEstimate K count spike h' ω) -
      kernelEstimate K count spike h' ω) 2 = ‖(n : ℝ)⁻¹‖ *
        ‖spikeSum count spike ω (smear (scaledKernel K h) (kernelVec K h') - kernelVec K h')‖ :=
    fun ω ↦ by
      rw [lpNorm_double_smoothing hKm hK hK2 (hH h hh) (hH h' hh') ω, estimateVec, smear_smul,
        smear_spikeSum (integrable_scaledKernel hK (hH h hh)), ← smul_sub, ← spikeSum_sub,
        norm_smul]
  simp_rw [h2]
  exact (measurable_norm_spikeSum hc hs _).const_mul _

private lemma criterion_nonneg {h : ℝ} (hh : h ∈ H) (hKm : Measurable K)
    (hK : Integrable K) (hK2 : MemLp K 2 volume) (hH : ∀ h ∈ H, 0 < h) (ω : Ω) :
    0 ≤ discrepancy K η H count spike h ω + penalty K η count h ω :=
  (norm_nonneg _).trans (le_discrepancy hKm hK hK2 hH hh hh ω)

private lemma exists_isGLSelector [MeasurableSpace Ω] (P : Measure Ω)
    (hc : ∀ i, Measurable (count i)) (hs : ∀ i j, Measurable (spike i j)) (hKm : Measurable K)
    (hK : Integrable K) (hK2 : MemLp K 2 volume) (hH : ∀ h ∈ H, 0 < h) (hHne : H.Nonempty) :
    ∃ hhat : Ω → ℝ, IsGLSelector P K η H count spike hhat := by
  have := hHne.to_subtype
  obtain ⟨g, hg, hmin⟩ := MathlibExt.Probability.Statistics.Assouad.exists_measurable_argmin
    (fun (h : H) ω ↦ ENNReal.ofReal
      (discrepancy K η H count spike h ω + penalty K η count h ω))
    fun h ↦ ((measurable_discrepancy hc hs hKm hK hK2 hH h.2).add
      (measurable_penalty hc h)).ennreal_ofReal
  refine ⟨fun ω ↦ g ω, measurable_subtype_coe.comp (measurable_to_countable' hg),
    ae_of_all _ fun ω ↦ ⟨(g ω).2, ?_⟩⟩
  intro h hh
  exact (ENNReal.ofReal_le_ofReal_iff (criterion_nonneg hh hKm hK hK2 hH ω)).1 (hmin ω ⟨h, hh⟩)

end Selection

/-! ### The oracle inequality -/

private lemma exists_memLp_two {f : ℝ → ℝ} (hf : Integrable f) (hfi : MemLp f ∞ volume) :
    ∃ hf2 : MemLp f 2 volume, ‖hf2.toLp f‖ ^ 2 ≤ lpNorm f ∞ * lpNorm f 1 := by
  have h1 : ∀ᵐ x, |f x| ≤ lpNorm f ∞ := MeasureTheory.ae_le_lpNorm_exponent_top hfi
  have h2 : ∀ᵐ x, f x ^ 2 ≤ lpNorm f ∞ * |f x| := by
    filter_upwards [h1] with x hx
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have h3 : Integrable fun x ↦ lpNorm f ∞ * |f x| := hf.abs.const_mul _
  have h4 : Integrable fun x ↦ f x ^ 2 := h3.mono' (hf.aestronglyMeasurable.pow 2) (by
    filter_upwards [h2] with x hx
    rwa [Real.norm_of_nonneg (sq_nonneg _)])
  refine ⟨(memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 h4, ?_⟩
  rw [sq_norm_toLp, lpNorm_one_eq hf, ← integral_const_mul]
  exact integral_mono_ae h4 h3 h2

private lemma lintegral_excess_pointMeasure_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {count : Fin n → Ω → ℕ} {spike : Fin n → ℕ → Ω → ℝ} {f k : ℝ → ℝ}
    [IsFiniteMeasure (pointIntensity n f)] (hN : Measurable (pointMeasure count spike))
    (hlaw : P.map (pointMeasure count spike) = poissonPointProcess (pointIntensity n f))
    (hn : 0 < n) (hf : Integrable f) (hf2 : MemLp f 2 volume) (hfi : MemLp f ∞ volume)
    (hf0 : ∀ᵐ x, 0 ≤ f x) (hl : 0 < lpNorm f 1) (hk : Integrable k) (hk2 : MemLp k 2 volume)
    {τ κ c : ℝ} (hτ : ‖hk2.toLp k‖ ^ 2 = τ) (hτ0 : 0 < τ)
    (hκ : κ = (∫ y, |k y|) ^ 2 * lpNorm f ∞ / lpNorm f 1) (hc : 0 < c) :
    ∫⁻ ω, excess (hk2.toLp k) ((lpNorm f 1)⁻¹ • smear k (hf2.toLp f)) ((1 + c) * τ)
        (pointMeasure count spike ω) ∂P ≤
      ENNReal.ofReal (9 * Real.exp 124836 / c ^ 5 * ((κ ^ 6 / τ ^ 5 + κ ^ 3 / τ ^ 2) *
        (n * lpNorm f 1) + 6 * τ / (n * lpNorm f 1) ^ 2)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm0 : 0 ≤ lpNorm f ∞ := ENNReal.toReal_nonneg
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  rw [← lintegral_map (measurable_excess _ _ _) hN, hlaw]
  refine lintegral_poisson_excess_le (ζ := fun t ↦ shift t (hk2.toLp k))
    (q := (lpNorm f 1)⁻¹ • smear k (hf2.toLp f)) (pointIntensity_univ n hf hf0)
    (by positivity) (continuous_shift _).stronglyMeasurable
    (fun t ↦ by rw [LinearIsometry.norm_map, hτ]) hτ0 (fun v ↦ ?_) hκ0 (fun v ↦ ?_) hc le_rfl
    (measurable_excess _ _ _) fun m x ↦ ?_
  · rw [integral_pointIntensity n hf hf0, inner_smul_right, ← smear_comm hf hk hf2 hk2, smear,
      ← integral_inner (integrable_smul_shift hf _)]
    simp_rw [inner_smul_right, smul_eq_mul]
    field_simp
  · obtain ⟨hi, hle⟩ := inner_shift_sq hk hk2 v
    have h1 : ∀ᵐ x, |f x| ≤ lpNorm f ∞ := MeasureTheory.ae_le_lpNorm_exponent_top hfi
    have h2 : ∫ t, f t • inner ℝ v (shift t (hk2.toLp k)) ^ 2 ≤
        lpNorm f ∞ * ((∫ y, |k y|) * ‖v‖) ^ 2 := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hle hm0)
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg ?_ (hi.const_mul _) ?_
      · filter_upwards [hf0] with t ht
        exact mul_nonneg ht (sq_nonneg _)
      · filter_upwards [h1] with t ht
        exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans ht) (sq_nonneg _)
    rw [integral_pointIntensity n hf hf0, smul_eq_mul]
    refine (mul_le_mul_of_nonneg_left h2 hn0.le).trans (le_of_eq ?_)
    rw [hκ]
    field_simp
  · rw [excess_countingMeasure]
    exact (congrArg ENNReal.ofReal (by ring)).le

private lemma sum_inv_sq_le (M : ℕ) : ∑ D ∈ Finset.Icc 1 M, ((D : ℝ)⁻¹) ^ 2 ≤ 2 := by
  have h : ∑ D ∈ Finset.Icc 1 M, ((D : ℝ)⁻¹) ^ 2 ≤ 2 - 2 / (M + 1) := by
    induction M with
    | zero => norm_num
    | succ M ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have h1 : (((M + 1 : ℕ) : ℝ)⁻¹) ^ 2 ≤ 2 / (M + 1) - 2 / ((M + 1 : ℕ) + 1) := by
        push_cast
        rw [inv_pow, div_sub_div _ _ (by positivity) (by positivity), inv_eq_one_div,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
        nlinarith [mul_nonneg hM hM, mul_nonneg hM (mul_nonneg hM hM)]
      linarith
  have h2 : (0 : ℝ) ≤ 2 / (M + 1) := by positivity
  linarith

private lemma grid_pos_le_one {δ : ℝ} {n : ℕ} {h : ℝ} (hh : h ∈ reciprocalGrid δ n) :
    0 < h ∧ h ≤ 1 := by
  obtain ⟨D, hD, rfl⟩ := Finset.mem_image.1 hh
  have h1 : (1 : ℝ) ≤ D := by exact_mod_cast (Finset.mem_Icc.1 hD).1
  exact ⟨by positivity, inv_le_one_of_one_le₀ h1⟩

private lemma sum_grid_le {δ a b : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a) (hb : 0 ≤ b) {n : ℕ}
    {H : Finset ℝ} (hH : H ⊆ reciprocalGrid δ n) :
    ∑ h ∈ H, (a * h ^ 2 + b / h) ≤ 2 * a + b * (δ * n) ^ 2 := by
  obtain ⟨M, hM⟩ : ∃ M, M = ⌊δ * n⌋₊ := ⟨_, rfl⟩
  have hMle : (M : ℝ) ≤ δ * n := by
    rw [hM]
    exact Nat.floor_le (by positivity)
  have h1 : ∑ h ∈ H, (a * h ^ 2 + b / h) ≤ ∑ h ∈ reciprocalGrid δ n, (a * h ^ 2 + b / h) :=
    Finset.sum_le_sum_of_subset_of_nonneg hH fun h hh _ ↦ by
      have := (grid_pos_le_one hh).1
      positivity
  refine h1.trans ?_
  rw [reciprocalGrid, ← hM, Finset.sum_image fun x _ y _ hxy ↦ by simpa using hxy,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  have h2 : ∑ D ∈ Finset.Icc 1 M, b / ((D : ℝ)⁻¹) ≤ b * (δ * n) ^ 2 := by
    have h3 : ∀ D ∈ Finset.Icc 1 M, b / ((D : ℝ)⁻¹) ≤ b * M := fun D hD ↦ by
      rw [div_inv_eq_mul]
      have : (D : ℝ) ≤ M := by exact_mod_cast (Finset.mem_Icc.1 hD).2
      gcongr
    refine (Finset.sum_le_sum h3).trans ?_
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    calc (M : ℝ) * (b * M) = b * (M : ℝ) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have h4 := mul_le_mul_of_nonneg_left (sum_inv_sq_le M) ha
  linarith

private lemma deviation_le {S q B : Lp ℝ 2 (volume : Measure ℝ)} {N n l b X κ : ℝ} (hn : 0 < n)
    (hB : B = l • q) (hb : 0 ≤ b) (hX : 0 ≤ X) (hS : ‖S - N • q‖ ^ 2 - b ^ 2 ≤ X)
    (hq : ‖q‖ ^ 2 ≤ κ) :
    ‖n⁻¹ • S - B‖ ≤ n⁻¹ * b + n⁻¹ * (√X + |N - n * l| * √κ) := by
  have h1 : n⁻¹ • S - B = n⁻¹ • ((S - N • q) + (N - n * l) • q) := by
    have h2 : (n⁻¹ * (n * l)) = l := by field_simp
    rw [hB, sub_smul, sub_add_sub_cancel, smul_sub, smul_smul, h2]
  have h3 : ‖S - N • q‖ ≤ b + √X := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    have h4 := Real.sq_sqrt hX
    have h5 := mul_nonneg hb (Real.sqrt_nonneg X)
    nlinarith
  have h6 : ‖q‖ ≤ √κ := Real.le_sqrt_of_sq_le hq
  rw [h1, norm_smul, Real.norm_of_nonneg (by positivity), ← mul_add]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by positivity)
  rw [norm_smul, Real.norm_eq_abs]
  have h7 := mul_le_mul_of_nonneg_left h6 (abs_nonneg (N - n * l))
  linarith

/-- The multiplicative constant of the oracle inequality. -/
private noncomputable def oracleConst (k η : ℝ) : ℝ :=
  3 * (1 + 2 * k) ^ 2 + 27 * (1 + k) ^ 2 * (1 + η) ^ 2

/-- The bound for `n⁻¹` times the expected total excess over the grid. -/
private noncomputable def excessConst (δ η k k₂ l m : ℝ) : ℝ :=
  9 * Real.exp 124836 / ((1 + η) ^ 2 - 1) ^ 5 *
    (2 * ((k ^ 2 * m / l) ^ 6 / k₂ ^ 10 + (k ^ 2 * m / l) ^ 3 / k₂ ^ 4) * l +
      6 * k₂ ^ 2 * δ ^ 2 / l ^ 2)

/-- The additive constant of the oracle inequality. -/
private noncomputable def remainderConst (δ η k k₂ l m : ℝ) : ℝ :=
  6 * (3 + 2 * k) ^ 2 * (excessConst δ η k k₂ l m + k ^ 2 * m) + 1

private lemma excessConst_nonneg {δ η k k₂ l m : ℝ} (hη : 0 < η) (hl : 0 ≤ l) (hm : 0 ≤ m) :
    0 ≤ excessConst δ η k k₂ l m := by
  have h1 : 0 < (1 + η) ^ 2 - 1 := by nlinarith
  rw [excessConst]
  positivity

private lemma remainderConst_pos {δ η k k₂ l m : ℝ} (hη : 0 < η) (hl : 0 ≤ l) (hm : 0 ≤ m) :
    0 < remainderConst δ η k k₂ l m := by
  have := excessConst_nonneg (δ := δ) (k := k) (k₂ := k₂) hη hl hm
  rw [remainderConst]
  positivity

private lemma oracleConst_pos {k η : ℝ} (hk : 0 ≤ k) : 0 < oracleConst k η := by
  rw [oracleConst]
  positivity

private lemma oracleValue_nonneg (K f : ℝ → ℝ) (n : ℕ) {h : ℝ} (hh : 0 < h) :
    0 ≤ oracleValue K f n h := by
  have h1 : 0 ≤ lpNorm f 1 := ENNReal.toReal_nonneg
  rw [oracleValue]
  positivity

private lemma lpNorm_two_pos {K : ℝ → ℝ} (hK2 : MemLp K 2 volume) (hK1 : ∫ x, K x = 1) :
    0 < lpNorm K 2 := by
  refine lt_of_le_of_ne ENNReal.toReal_nonneg fun h0 ↦ ?_
  have h1 : hK2.toLp K = 0 := by
    rw [← norm_eq_zero, ← lpNorm_two_eq, ← h0]
  have h2 : K =ᵐ[volume] 0 :=
    (MemLp.toLp_eq_toLp_iff hK2 MemLp.zero).1 (by rw [h1, MemLp.toLp_zero])
  rw [integral_congr_ae h2] at hK1
  simp at hK1

private lemma eLpNorm_sub_sq {u f : ℝ → ℝ} (hu : MemLp u 2 volume) (hf : MemLp f 2 volume) :
    eLpNorm (u - f) 2 volume ^ 2 = ENNReal.ofReal (‖hu.toLp u - hf.toLp f‖ ^ 2) := by
  rw [← MemLp.toLp_sub, Lp.norm_toLp, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (hu.sub hf).eLpNorm_ne_top]

private lemma glRisk_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {count : Fin n → Ω → ℕ} {spike : Fin n → ℕ → Ω → ℝ} {f : ℝ → ℝ} (K : ℝ → ℝ) (hhat : Ω → ℝ)
    [IsFiniteMeasure (pointIntensity n f)] (hc : ∀ i, Measurable (count i))
    (hN : Measurable (pointMeasure count spike))
    (hlaw : P.map (pointMeasure count spike) = poissonPointProcess (pointIntensity n f))
    (hf : Integrable f) (hf0 : ∀ᵐ x, 0 ≤ f x) (hl : lpNorm f 1 = 0) :
    glRisk P K f count spike hhat = 0 := by
  have hf00 : f =ᵐ[volume] 0 := by
    rw [lpNorm_one_eq hf, integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hf.abs] at hl
    filter_upwards [hl] with x hx
    exact abs_eq_zero.1 hx
  have hNm : Measurable fun ω ↦ (totalCount count ω : ℝ≥0∞) :=
    measurable_from_nat.comp (measurable_totalCount hc)
  have h1 := lintegral_totalCount hN hlaw
  rw [pointIntensity_univ n hf hf0, hl, mul_zero, ENNReal.ofReal_zero,
    lintegral_eq_zero_iff hNm] at h1
  rw [glRisk, ← lintegral_zero (μ := P)]
  refine lintegral_congr_ae ?_
  filter_upwards [h1] with ω hω
  have h2 : totalCount count ω = 0 := by simpa using hω
  have h3 : ∀ i, count i ω = 0 := fun i ↦ Finset.sum_eq_zero_iff.1 h2 i (Finset.mem_univ i)
  have h4 : kernelEstimate K count spike (hhat ω) ω - f =ᵐ[volume] 0 := by
    filter_upwards [hf00] with x hx
    simp [kernelEstimate, h3, hx]
  rw [eLpNorm_congr_ae h4, eLpNorm_zero]
  simp

private lemma sq_sum_three_le {a b c : ℝ} :
    (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

/-- The loss of the selected estimate on a single path. -/
private lemma pathwise_sq_le {Ω : Type*} {n : ℕ} {count : Fin n → Ω → ℕ}
    {spike : Fin n → ℕ → Ω → ℝ} {K f : ℝ → ℝ} {η l κ X : ℝ} {H : Finset ℝ} (hη : 0 < η)
    (hKm : Measurable K) (hK : Integrable K) (hK2 : MemLp K 2 volume) (hf2 : MemLp f 2 volume)
    (hn : 0 < n) (hH : ∀ h ∈ H, 0 < h) (hl : 0 < l) (hX : 0 ≤ X) (ω : Ω)
    (hq : ∀ h ∈ H, ‖l⁻¹ • smear (scaledKernel K h) (hf2.toLp f)‖ ^ 2 ≤ κ)
    (hdev : ∀ h ∈ H, ‖spikeSum count spike ω (kernelVec K h) -
      (totalCount count ω : ℝ) • (l⁻¹ • smear (scaledKernel K h) (hf2.toLp f))‖ ^ 2 -
        (1 + η) ^ 2 * (lpNorm K 2 ^ 2 / h) * totalCount count ω ≤ X)
    {g h : ℝ} (hg : g ∈ H) (hh : h ∈ H)
    (hsel : discrepancy K η H count spike g ω + penalty K η count g ω ≤
      discrepancy K η H count spike h ω + penalty K η count h ω) :
    ‖estimateVec K count spike ω g - hf2.toLp f‖ ^ 2 ≤
      3 * (1 + 2 * lpNorm K 1) ^ 2 *
          ‖smear (scaledKernel K h) (hf2.toLp f) - hf2.toLp f‖ ^ 2 +
        27 * (1 + lpNorm K 1) ^ 2 * (1 + η) ^ 2 * lpNorm K 2 ^ 2 / ((n : ℝ) ^ 2 * h) *
          totalCount count ω +
        6 * (3 + 2 * lpNorm K 1) ^ 2 / (n : ℝ) ^ 2 *
          (X + κ * ((totalCount count ω : ℝ) - n * l) ^ 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hκ : 0 ≤ κ := (sq_nonneg _).trans (hq h hh)
  have hk0 : 0 ≤ lpNorm K 1 := ENNReal.toReal_nonneg
  have hk₂ : 0 ≤ lpNorm K 2 := ENNReal.toReal_nonneg
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = totalCount count ω := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  obtain ⟨b, hb⟩ : ∃ b : ℝ → ℝ, b = fun h ↦ (1 + η) * lpNorm K 2 * √N / √h := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (n : ℝ)⁻¹ * (√X + |N - n * l| * √κ) := ⟨_, rfl⟩
  have hb0 : ∀ h, 0 ≤ b h := fun h ↦ by rw [hb]; positivity
  have hb2 : ∀ h ∈ H, b h ^ 2 = (1 + η) ^ 2 * (lpNorm K 2 ^ 2 / h) * N := fun h hh ↦ by
    rw [hb]
    simp only
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hN0, Real.sq_sqrt (hH h hh).le]
    ring
  have hpen : ∀ h, penalty K η count h ω = (1 + lpNorm K 1) * ((n : ℝ)⁻¹ * b h) := fun h ↦ by
    rw [penalty, hb, hN]
    simp only
    rw [div_eq_mul_inv, mul_inv]
    ring
  have hkey := oracle_pathwise (H := H) (κ := scaledKernel K) (k := lpNorm K 1) (s := s)
    (e := estimateVec K count spike ω) (f := hf2.toLp f) (p := fun h ↦ (n : ℝ)⁻¹ * b h)
    (A := fun h ↦ discrepancy K η H count spike h ω) (g := g) (h := h)
    (fun h hh ↦ integrable_scaledKernel hK (hH h hh))
    (fun h hh ↦ by rw [integral_abs_scaledKernel K (hH h hh), lpNorm_one_eq hK])
    (by rw [hs]; positivity)
    (fun h hh h' hh' ↦ by
      have h1 := memLp_scaledKernel hKm hK2 (hH h hh)
      have h2 := memLp_scaledKernel hKm hK2 (hH h' hh')
      have h3 := integrable_scaledKernel hK (hH h hh)
      have h4 := integrable_scaledKernel hK (hH h' hh')
      rw [estimateVec, estimateVec, smear_smul, smear_smul, smear_spikeSum h3, smear_spikeSum h4,
        kernelVec_eq h1, kernelVec_eq h2, smear_comm h3 h4 h1 h2])
    (fun h hh ↦ by
      rw [hs]
      refine deviation_le hn0 (q := l⁻¹ • smear (scaledKernel K h) (hf2.toLp f)) ?_ (hb0 h) hX ?_
        (hq h hh)
      · rw [smul_smul, mul_inv_cancel₀ hl.ne', one_smul]
      · rw [hb2 h hh, hN]
        exact hdev h hh)
    (fun h hh h' hh' ↦ by
      rw [← hpen]
      exact le_discrepancy hKm hK hK2 hH hh hh' ω)
    (fun h hh a ha hle ↦ discrepancy_le hKm hK hK2 hH hh ω ha fun h' hh' ↦ by
      rw [hpen]
      exact hle h' hh')
    (fun h _ ↦ mul_nonneg (by positivity) (hb0 h)) hg hh (by simpa only [hpen] using hsel)
  have hs2 : s ^ 2 ≤ 2 / (n : ℝ) ^ 2 * (X + κ * (N - n * l) ^ 2) := by
    have h1 := Real.sq_sqrt hX
    have h2 := Real.sq_sqrt hκ
    have h3 : (√X + |N - n * l| * √κ) ^ 2 ≤ 2 * (X + κ * (N - n * l) ^ 2) := by
      have h4 : (|N - n * l| * √κ) ^ 2 = κ * (N - n * l) ^ 2 := by
        rw [mul_pow, sq_abs, h2, mul_comm]
      nlinarith [sq_nonneg (√X - |N - n * l| * √κ)]
    rw [hs, mul_pow, inv_pow]
    calc ((n : ℝ) ^ 2)⁻¹ * (√X + |N - n * l| * √κ) ^ 2 ≤
          ((n : ℝ) ^ 2)⁻¹ * (2 * (X + κ * (N - n * l) ^ 2)) := by gcongr
      _ = _ := by ring
  rw [← hN]
  refine ((pow_le_pow_left₀ (norm_nonneg _) hkey 2).trans sq_sum_three_le).trans ?_
  have h1 : 3 * ((3 + 2 * lpNorm K 1) * s) ^ 2 ≤ 6 * (3 + 2 * lpNorm K 1) ^ 2 / (n : ℝ) ^ 2 *
      (X + κ * (N - n * l) ^ 2) := by
    calc 3 * ((3 + 2 * lpNorm K 1) * s) ^ 2 = 3 * (3 + 2 * lpNorm K 1) ^ 2 * s ^ 2 := by ring
      _ ≤ 3 * (3 + 2 * lpNorm K 1) ^ 2 * (2 / (n : ℝ) ^ 2 * (X + κ * (N - n * l) ^ 2)) := by gcongr
      _ = _ := by ring
  have h2 : 3 * (3 * ((1 + lpNorm K 1) * ((n : ℝ)⁻¹ * b h))) ^ 2 =
      27 * (1 + lpNorm K 1) ^ 2 * (1 + η) ^ 2 * lpNorm K 2 ^ 2 / ((n : ℝ) ^ 2 * h) * N := by
    have h3 := hb2 h hh
    have h4 := (hH h hh).ne'
    calc 3 * (3 * ((1 + lpNorm K 1) * ((n : ℝ)⁻¹ * b h))) ^ 2 =
          27 * (1 + lpNorm K 1) ^ 2 * ((n : ℝ)⁻¹) ^ 2 * b h ^ 2 := by ring
      _ = _ := by
        rw [h3]
        field_simp
  have h5 : 3 * ((1 + 2 * lpNorm K 1) *
      ‖smear (scaledKernel K h) (hf2.toLp f) - hf2.toLp f‖) ^ 2 = 3 * (1 + 2 * lpNorm K 1) ^ 2 *
      ‖smear (scaledKernel K h) (hf2.toLp f) - hf2.toLp f‖ ^ 2 := by ring
  rw [h2, h5]
  linarith

/-- The expected total excess over a family of bandwidths in the reciprocal grid. -/
private lemma lintegral_sum_excess_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {count : Fin n → Ω → ℕ} {spike : Fin n → ℕ → Ω → ℝ} {K f : ℝ → ℝ} {η δ : ℝ}
    {H : Finset ℝ} [IsFiniteMeasure (pointIntensity n f)]
    (hN : Measurable (pointMeasure count spike))
    (hlaw : P.map (pointMeasure count spike) = poissonPointProcess (pointIntensity n f))
    (hη : 0 < η) (hδ : 0 < δ) (hKm : Measurable K) (hK : Integrable K) (hK2 : MemLp K 2 volume)
    (hk₂ : 0 < lpNorm K 2) (hn : 0 < n) (hf : Integrable f) (hf2 : MemLp f 2 volume)
    (hfi : MemLp f ∞ volume) (hf0 : ∀ᵐ x, 0 ≤ f x) (hl : 0 < lpNorm f 1)
    (hgrid : H ⊆ reciprocalGrid δ n) :
    ∫⁻ ω, ∑ h ∈ H, excess (kernelVec K h)
        ((lpNorm f 1)⁻¹ • smear (scaledKernel K h) (hf2.toLp f))
        ((1 + η) ^ 2 * (lpNorm K 2 ^ 2 / h)) (pointMeasure count spike ω) ∂P ≤
      ENNReal.ofReal (n * excessConst δ η (lpNorm K 1) (lpNorm K 2) (lpNorm f 1) (lpNorm f ∞)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hm0 : 0 ≤ lpNorm f ∞ := ENNReal.toReal_nonneg
  have hc : 0 < (1 + η) ^ 2 - 1 := by nlinarith
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = lpNorm K 1 ^ 2 * lpNorm f ∞ / lpNorm f 1 := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = 9 * Real.exp 124836 / ((1 + η) ^ 2 - 1) ^ 5 := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  obtain ⟨l, hle⟩ : ∃ l, l = lpNorm f 1 := ⟨_, rfl⟩
  obtain ⟨k₂, hk₂e⟩ : ∃ k₂, k₂ = lpNorm K 2 := ⟨_, rfl⟩
  have hterm : ∀ h ∈ H, ∫⁻ ω, excess (kernelVec K h)
      ((lpNorm f 1)⁻¹ • smear (scaledKernel K h) (hf2.toLp f))
      ((1 + η) ^ 2 * (lpNorm K 2 ^ 2 / h)) (pointMeasure count spike ω) ∂P ≤
      ENNReal.ofReal (L * (κ ^ 6 / k₂ ^ 10 + κ ^ 3 / k₂ ^ 4) * (n * l) * h ^ 2 +
        L * 6 * k₂ ^ 2 / (n * l) ^ 2 / h) := fun h hh ↦ by
    obtain ⟨hh0, hh1⟩ := grid_pos_le_one (hgrid hh)
    have hv := memLp_scaledKernel hKm hK2 hh0
    have hτ : ‖hv.toLp _‖ ^ 2 = lpNorm K 2 ^ 2 / h := by
      rw [sq_norm_toLp, integral_sq_scaledKernel K hh0, lpNorm_two_eq hK2, sq_norm_toLp]
    have h1 := lintegral_excess_pointMeasure_le hN hlaw hn hf hf2 hfi hf0 hl
      (integrable_scaledKernel hK hh0) hv hτ (by positivity) (κ := κ)
      (by rw [integral_abs_scaledKernel K hh0, ← lpNorm_one_eq hK, hκ]) hc
    rw [add_sub_cancel] at h1
    rw [kernelVec_eq hv]
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← hL, ← hk₂e, ← hle]
    rw [← hk₂e] at hk₂
    rw [← hle] at hl
    have h2 : κ ^ 6 / (k₂ ^ 2 / h) ^ 5 ≤ κ ^ 6 / k₂ ^ 10 * h ^ 2 := by
      have h3 : κ ^ 6 / (k₂ ^ 2 / h) ^ 5 = κ ^ 6 / k₂ ^ 10 * h ^ 5 := by field_simp
      rw [h3]
      have h4 : h ^ 5 ≤ h ^ 2 := pow_le_pow_of_le_one hh0.le hh1 (by norm_num)
      gcongr
    have h5 : κ ^ 3 / (k₂ ^ 2 / h) ^ 2 = κ ^ 3 / k₂ ^ 4 * h ^ 2 := by field_simp
    have h6 : (κ ^ 6 / (k₂ ^ 2 / h) ^ 5 + κ ^ 3 / (k₂ ^ 2 / h) ^ 2) * (n * l) ≤
        (κ ^ 6 / k₂ ^ 10 * h ^ 2 + κ ^ 3 / k₂ ^ 4 * h ^ 2) * (n * l) := by
      rw [h5]
      gcongr
    calc L * ((κ ^ 6 / (k₂ ^ 2 / h) ^ 5 + κ ^ 3 / (k₂ ^ 2 / h) ^ 2) * (n * l) +
          6 * (k₂ ^ 2 / h) / (n * l) ^ 2)
        ≤ L * ((κ ^ 6 / k₂ ^ 10 * h ^ 2 + κ ^ 3 / k₂ ^ 4 * h ^ 2) * (n * l) +
          6 * (k₂ ^ 2 / h) / (n * l) ^ 2) := by gcongr
      _ = _ := by ring
  have hmeas : ∀ h ∈ H, Measurable fun ω ↦ excess (kernelVec K h)
      ((lpNorm f 1)⁻¹ • smear (scaledKernel K h) (hf2.toLp f))
      ((1 + η) ^ 2 * (lpNorm K 2 ^ 2 / h)) (pointMeasure count spike ω) :=
    fun h _ ↦ (measurable_excess _ _ _).comp hN
  rw [lintegral_finsetSum H hmeas]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← hle] at hl
  rw [← hk₂e] at hk₂
  rw [← ENNReal.ofReal_sum_of_nonneg fun h hh ↦ by
    have := (grid_pos_le_one (hgrid hh)).1
    positivity]
  refine ENNReal.ofReal_le_ofReal ((sum_grid_le hδ (by positivity) (by positivity) hgrid).trans ?_)
  rw [excessConst, ← hκ, ← hL, ← hle, ← hk₂e]
  have h1 : L * 6 * k₂ ^ 2 / (n * l) ^ 2 * (δ * n) ^ 2 = L * (6 * k₂ ^ 2 * δ ^ 2 / l ^ 2) := by
    field_simp
  have h2 : 0 ≤ L * (6 * k₂ ^ 2 * δ ^ 2 / l ^ 2) := by positivity
  have h3 := mul_le_mul_of_nonneg_right hn1 h2
  rw [h1]
  linarith

/-- The oracle inequality at a single bandwidth of the family. -/
private lemma glRisk_le {K f : ℝ → ℝ} {η δ Tmax : ℝ} {n : ℕ} {H : Finset ℝ} (hη : 0 < η)
    (hKm : Measurable K) (hK : Integrable K) (hK2 : MemLp K 2 volume) (hKmass : ∫ x, K x = 1)
    (hδ : 0 < δ) (hf : Integrable f) (hfi : MemLp f ∞ volume) (hf0 : ∀ᵐ x, 0 ≤ f x)
    (hfs : ∀ᵐ x, x ∉ Set.Icc 0 Tmax → f x = 0) (hn : 0 < n) (hgrid : H ⊆ reciprocalGrid δ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {clock : Fin n → ℝ≥0 → Ω → ℕ} {count : Fin n → Ω → ℕ} {spike : Fin n → ℕ → Ω → ℝ}
    (hobs : PoissonObservations P n f Tmax clock count spike) {hhat : Ω → ℝ}
    (hsel : IsGLSelector P K η H count spike hhat) {h : ℝ} (hh : h ∈ H) :
    glRisk P K f count spike hhat ≤
      ENNReal.ofReal (oracleConst (lpNorm K 1) η * oracleValue K f n h +
        remainderConst δ η (lpNorm K 1) (lpNorm K 2) (lpNorm f 1) (lpNorm f ∞) / n) := by
  have hc := fun i ↦ (hobs.2.2 i).1
  have hs := fun i ↦ (hobs.2.2 i).2.1
  have hN := measurable_pointMeasure hc hs
  have hH : ∀ h ∈ H, 0 < h := fun h hh ↦ (grid_pos_le_one (hgrid hh)).1
  have hfin : IsFiniteMeasure (pointIntensity n f) := ⟨by
    rw [pointIntensity_univ n hf hf0]
    exact ENNReal.ofReal_lt_top⟩
  have hlaw : P.map (pointMeasure count spike) = poissonPointProcess (pointIntensity n f) :=
    map_pointMeasure_eq hn hf hf0 hfs hobs rfl
  have hk₂ := lpNorm_two_pos hK2 hKmass
  have hm0 : 0 ≤ lpNorm f ∞ := ENNReal.toReal_nonneg
  have hl0 : 0 ≤ lpNorm f 1 := ENNReal.toReal_nonneg
  rcases hl0.eq_or_lt with hl | hl
  · rw [glRisk_eq_zero K hhat hc hN hlaw hf hf0 hl.symm]
    exact zero_le
  obtain ⟨hf2, hf2n⟩ := exists_memLp_two hf hfi
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hh0 := hH h hh
  obtain ⟨X, hX⟩ : ∃ X : Ω → ℝ≥0∞, X = fun ω ↦ ∑ h ∈ H, excess (kernelVec K h)
    ((lpNorm f 1)⁻¹ • smear (scaledKernel K h) (hf2.toLp f))
    ((1 + η) ^ 2 * (lpNorm K 2 ^ 2 / h)) (pointMeasure count spike ω) := ⟨_, rfl⟩
  have hXm : Measurable X := by
    rw [hX]
    exact Finset.measurable_fun_sum _ fun h _ ↦ (measurable_excess _ _ _).comp hN
  have hEX : ∫⁻ ω, X ω ∂P ≤ ENNReal.ofReal
      (n * excessConst δ η (lpNorm K 1) (lpNorm K 2) (lpNorm f 1) (lpNorm f ∞)) := by
    rw [hX]
    exact lintegral_sum_excess_le hN hlaw hη hδ hKm hK hK2 hk₂ hn hf hf2 hfi hf0 hl hgrid
  have hθ0 : 0 ≤ n * lpNorm f 1 := by positivity
  have hEN := lintegral_totalCount hN hlaw
  rw [pointIntensity_univ n hf hf0] at hEN
  have hEV := lintegral_totalCount_sub_sq hN hlaw (pointIntensity_univ n hf hf0) hθ0
  have hG := excessConst_nonneg (δ := δ) (k := lpNorm K 1) (k₂ := lpNorm K 2) hη hl0 hm0
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = lpNorm K 1 ^ 2 * lpNorm f ∞ / lpNorm f 1 := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have hq : ∀ h ∈ H, ‖(lpNorm f 1)⁻¹ • smear (scaledKernel K h) (hf2.toLp f)‖ ^ 2 ≤ κ :=
    fun h hh ↦ by
      have h1 := norm_smear_le (k := scaledKernel K h) (hf2.toLp f)
      rw [integral_abs_scaledKernel K (hH h hh), ← lpNorm_one_eq hK] at h1
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, hκ]
      calc ((lpNorm f 1)⁻¹) ^ 2 * ‖smear (scaledKernel K h) (hf2.toLp f)‖ ^ 2 ≤
            ((lpNorm f 1)⁻¹) ^ 2 * (lpNorm K 1 ^ 2 * (lpNorm f ∞ * lpNorm f 1)) := by
            rw [mul_pow] at h2
            gcongr
            exact h2.trans (by gcongr)
        _ = _ := by field_simp
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, a₀ = 3 * (1 + 2 * lpNorm K 1) ^ 2 *
    ‖smear (scaledKernel K h) (hf2.toLp f) - hf2.toLp f‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨b₀, hb₀⟩ : ∃ b₀, b₀ = 27 * (1 + lpNorm K 1) ^ 2 * (1 + η) ^ 2 * lpNorm K 2 ^ 2 /
    ((n : ℝ) ^ 2 * h) := ⟨_, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = 6 * (3 + 2 * lpNorm K 1) ^ 2 / (n : ℝ) ^ 2 := ⟨_, rfl⟩
  have ha₀0 : 0 ≤ a₀ := by rw [ha₀]; positivity
  have hb₀0 : 0 ≤ b₀ := by rw [hb₀]; positivity
  have hc₀0 : 0 ≤ c₀ := by rw [hc₀]; positivity
  have hNm : Measurable fun ω ↦ (totalCount count ω : ℝ≥0∞) :=
    measurable_from_nat.comp (measurable_totalCount hc)
  have hpt : ∀ᵐ ω ∂P, eLpNorm (kernelEstimate K count spike (hhat ω) ω - f) 2 volume ^ 2 ≤
      ENNReal.ofReal a₀ + (ENNReal.ofReal b₀ * totalCount count ω +
        ENNReal.ofReal c₀ * (X ω + ENNReal.ofReal κ *
          ENNReal.ofReal (((totalCount count ω : ℝ) - n * lpNorm f 1) ^ 2))) := by
    filter_upwards [hsel.2] with ω hω
    have hv := memLp_scaledKernel hKm hK2 (hH _ hω.1)
    obtain ⟨hm, he⟩ := toLp_kernelEstimate (count := count) (spike := spike) hv ω
    have hXfin : X ω ≠ ∞ := by
      rw [hX]
      exact ENNReal.sum_ne_top.2 fun h _ ↦ ENNReal.ofReal_ne_top
    have h1 := pathwise_sq_le hη hKm hK hK2 hf2 hn hH hl ENNReal.toReal_nonneg ω hq
      (fun h hh ↦ by
        rw [← ENNReal.ofReal_le_iff_le_toReal hXfin, ← excess_pointMeasure, hX]
        exact Finset.single_le_sum (f := fun h ↦ excess (kernelVec K h)
          ((lpNorm f 1)⁻¹ • smear (scaledKernel K h) (hf2.toLp f))
          ((1 + η) ^ 2 * (lpNorm K 2 ^ 2 / h)) (pointMeasure count spike ω))
          (fun _ _ ↦ zero_le) hh) hω.1 hh (hω.2 h hh)
    rw [eLpNorm_sub_sq hm hf2, he, ← kernelVec_eq hv, ← estimateVec]
    rw [← ha₀, ← hb₀, ← hc₀] at h1
    refine (ENNReal.ofReal_le_ofReal h1).trans (le_of_eq ?_)
    have hX0 : 0 ≤ (X ω).toReal := ENNReal.toReal_nonneg
    rw [add_assoc, ENNReal.ofReal_add ha₀0 (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hb₀0,
      ENNReal.ofReal_natCast, ENNReal.ofReal_mul hc₀0, ENNReal.ofReal_add hX0 (by positivity),
      ENNReal.ofReal_toReal hXfin, ENNReal.ofReal_mul hκ0]
  rw [glRisk]
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_add_left (hNm.const_mul _), lintegral_const_mul _ hNm, hEN,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hXm,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hEV]
  calc _ ≤ ENNReal.ofReal a₀ + (ENNReal.ofReal b₀ * ENNReal.ofReal (n * lpNorm f 1) +
        ENNReal.ofReal c₀ * (ENNReal.ofReal
          (n * excessConst δ η (lpNorm K 1) (lpNorm K 2) (lpNorm f 1) (lpNorm f ∞)) +
          ENNReal.ofReal κ * ENNReal.ofReal (n * lpNorm f 1))) := by gcongr
    _ = ENNReal.ofReal (a₀ + (b₀ * (n * lpNorm f 1) + c₀ *
          (n * excessConst δ η (lpNorm K 1) (lpNorm K 2) (lpNorm f 1) (lpNorm f ∞) +
          κ * (n * lpNorm f 1)))) := by
        rw [← ENNReal.ofReal_mul hκ0, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul hc₀0, ← ENNReal.ofReal_mul hb₀0,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add ha₀0 (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : b₀ * (n * lpNorm f 1) = 27 * (1 + lpNorm K 1) ^ 2 * (1 + η) ^ 2 *
            (lpNorm f 1 * lpNorm K 2 ^ 2 / ((n : ℝ) * h)) := by
          rw [hb₀]
          field_simp
        have h2 : c₀ * (n * excessConst δ η (lpNorm K 1) (lpNorm K 2) (lpNorm f 1) (lpNorm f ∞) +
            κ * (n * lpNorm f 1)) =
            (remainderConst δ η (lpNorm K 1) (lpNorm K 2) (lpNorm f 1) (lpNorm f ∞) - 1) / n := by
          rw [hc₀, hκ, remainderConst]
          field_simp
          ring
        have h3 : oracleValue K f n h = ‖smear (scaledKernel K h) (hf2.toLp f) - hf2.toLp f‖ ^ 2 +
            lpNorm f 1 * lpNorm K 2 ^ 2 / ((n : ℝ) * h) := by
          rw [oracleValue, lpNorm_conv_sub (integrable_scaledKernel hK hh0) hf2]
        have h4 : 0 ≤ lpNorm f 1 * lpNorm K 2 ^ 2 / ((n : ℝ) * h) := by positivity
        have h5 : 0 ≤ 1 / (n : ℝ) := by positivity
        obtain ⟨V, hV⟩ : ∃ V, V = lpNorm f 1 * lpNorm K 2 ^ 2 / ((n : ℝ) * h) := ⟨_, rfl⟩
        obtain ⟨B, hB⟩ : ∃ B, B = ‖smear (scaledKernel K h) (hf2.toLp f) - hf2.toLp f‖ ^ 2 :=
          ⟨_, rfl⟩
        have hB0 : 0 ≤ B := by rw [hB]; positivity
        rw [← hV] at h4
        rw [h1, h2, h3, ha₀, ← hV, ← hB, oracleConst, sub_div]
        have h6 : 0 ≤ 3 * (1 + 2 * lpNorm K 1) ^ 2 * V := by positivity
        have h7 : 0 ≤ 27 * (1 + lpNorm K 1) ^ 2 * (1 + η) ^ 2 * B := by positivity
        linarith

private lemma uniformRiskBound_of_le {K f : ℝ → ℝ} {η δ Tmax b : ℝ} {n : ℕ} {H : Finset ℝ}
    (hη : 0 < η) (hKm : Measurable K) (hK : Integrable K) (hK2 : MemLp K 2 volume)
    (hKmass : ∫ x, K x = 1) (hδ : 0 < δ) (hf : Integrable f) (hfi : MemLp f ∞ volume)
    (hf0 : ∀ᵐ x, 0 ≤ f x) (hfs : ∀ᵐ x, x ∉ Set.Icc 0 Tmax → f x = 0) (hn : 0 < n)
    (hgrid : H ⊆ reciprocalGrid δ n) {h : ℝ} (hh : h ∈ H)
    (hb : oracleConst (lpNorm K 1) η * oracleValue K f n h +
      remainderConst δ η (lpNorm K 1) (lpNorm K 2) (lpNorm f 1) (lpNorm f ∞) / n ≤ b) :
    UniformRiskBound K f Tmax η n H b := by
  intro Ω _ P _ clock count spike hobs
  refine ⟨exists_isGLSelector P (fun i ↦ (hobs.2.2 i).1) (fun i ↦ (hobs.2.2 i).2.1) hKm hK hK2
    (fun h hh ↦ (grid_pos_le_one (hgrid hh)).1) ⟨h, hh⟩, fun hhat hsel ↦ ?_⟩
  exact (glRisk_le hη hKm hK hK2 hKmass hδ hf hfi hf0 hfs hn hgrid hobs hsel hh).trans
    (ENNReal.ofReal_le_ofReal hb)

set_option linter.unusedVariables false in
/-- Goldenshluger–Lepski oracle inequality for estimation of a nonnegative Poisson intensity
from `n` independent observations, and its adaptive Sobolev-rate refinement.
The intensity is zero almost everywhere outside the finite observation window `[0, Tmax]`.
Kernels are measurable, normalized and in `L¹ ∩ L²`; intensities are in `L¹ ∩ L∞`.
Bandwidth families are finite, nonempty subsets of the reciprocal grid for `δ > 0`. Selectors use
the specified penalty with `η > 0`; a measurable minimizing tie-breaking rule exists, and the
bound holds for every such rule.

There are positive constants `C₁(‖K‖₁, η)` and
`C₂(δ, η, ‖K‖₁, ‖K‖₂, ‖intensity‖₁, ‖intensity‖∞)`, uniform in sample size,
kernel and intensity shapes,
window, bandwidth family and observation law, such that the risk is at most `C₁` times the
best bias-plus-variance value plus `C₂ / n`. For the full grid, a kernel of order at least
`r ≥ 1` with finite absolute `r`-th moment and an `L²` weak `r`-th derivative of the intensity
give a bound `C n^(-2r/(2r+1))`. The same selector is used for every `r`; its definition has
no smoothness parameter. Sample sizes for which the full grid is empty are excluded.
The nonnegative risk integral makes finiteness part of the conclusion.

Source: P. Reynaud-Bouret, V. Rivoirard, F. Grammont and C. Tuleau-Malot,
"Goodness-of-fit tests and nonparametric adaptive estimation for spike train analysis",
Journal of Mathematical Neuroscience 4 (2014), 3, Section 3.2.1, equations (11)–(13)
and Theorem 2, https://doi.org/10.1186/2190-8567-4-3. -/
public theorem gl_oracle_inequality_and_adaptive_rate :
  ∃ C₁ : ℝ → ℝ → ℝ, ∃ C₂ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ,
    ∀ (K : ℝ → ℝ) (η : ℝ) (hη : 0 < η) (hKmeas : Measurable K)
      (hK1 : MemLp K 1 volume) (hK2 : MemLp K 2 volume) (hKmass : (∫ x, K x) = 1)
      (δ : ℝ) (intensity : ℝ → ℝ) (Tmax : ℝ) (hδ : 0 < δ) (hTmax : 0 < Tmax)
      (hintensity1 : MemLp intensity 1 volume) (hintensityInf : MemLp intensity ∞ volume)
      (hintensitynonneg : ∀ᵐ x ∂volume, 0 ≤ intensity x)
      (hintensitysupport : ∀ᵐ x ∂volume, x ∉ Set.Icc 0 Tmax → intensity x = 0),
      let c₁ := C₁ (lpNorm K 1) η
      let c₂ := C₂ δ η (lpNorm K 1) (lpNorm K 2) (lpNorm intensity 1) (lpNorm intensity ∞)
      0 < c₁ ∧ 0 < c₂ ∧
        (∀ (n : ℕ) (hn : 0 < n) (H : Finset ℝ) (hH : H.Nonempty)
          (hgrid : H ⊆ reciprocalGrid δ n),
          UniformRiskBound K intensity Tmax η n H
            (c₁ * sInf {a | ∃ h ∈ H, a = oracleValue K intensity n h} + c₂ / n)) ∧
        ∀ (r : ℕ) (hr : 0 < r) (horder : KernelOrderAtLeast K r)
          (hsmooth : HasL2Derivative intensity r),
          ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 0 < n)
            (hgrid : (reciprocalGrid δ n).Nonempty),
            UniformRiskBound K intensity Tmax η n (reciprocalGrid δ n)
              (C * Real.rpow n (-(2 * (r : ℝ)) / (2 * (r : ℝ) + 1))) := by
  refine ⟨oracleConst, remainderConst, ?_⟩
  intro K η hη hKmeas hK1 hK2 hKmass δ intensity Tmax hδ hTmax hf1 hfi hf0 hfs c₁ c₂
  have hK : Integrable K := memLp_one_iff_integrable.1 hK1
  have hf : Integrable intensity := memLp_one_iff_integrable.1 hf1
  have hl0 : 0 ≤ lpNorm intensity 1 := ENNReal.toReal_nonneg
  have hc₁ : 0 < c₁ := oracleConst_pos ENNReal.toReal_nonneg
  have hc₂ : 0 < c₂ :=
    remainderConst_pos hη ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  refine ⟨hc₁, hc₂, fun n hn H hH hgrid ↦ ?_, fun r hr horder hsmooth ↦ ?_⟩
  · obtain ⟨h, hh, hmin⟩ := H.exists_min_image (oracleValue K intensity n) hH
    refine uniformRiskBound_of_le hη hKmeas hK hK2 hKmass hδ hf hfi hf0 hfs hn hgrid hh ?_
    have h1 : oracleValue K intensity n h ≤
        sInf {a | ∃ h ∈ H, a = oracleValue K intensity n h} := by
      refine le_csInf ⟨_, h, hh, rfl⟩ ?_
      rintro _ ⟨h', hh', rfl⟩
      exact hmin h' hh'
    have h2 := mul_le_mul_of_nonneg_left h1 hc₁.le
    exact add_le_add_left h2 _
  · obtain ⟨g, hg, hfg⟩ := hsmooth
    obtain ⟨hf2, -⟩ := exists_memLp_two hf hfi
    obtain ⟨G, hG⟩ : ∃ G, G = ‖hg.toLp g‖ * ∫ u, |u| ^ r * |K u| := ⟨_, rfl⟩
    refine ⟨c₁ * (G ^ 2 * (1 + (2 / δ) ^ (2 * r)) + 2 * (lpNorm intensity 1 * lpNorm K 2 ^ 2)) +
      c₂, by positivity, fun n hn hgrid ↦ ?_⟩
    obtain ⟨h, hh, h1, h2, h3⟩ := exists_grid_balance hδ hn hgrid r
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = Real.rpow n (-(2 * (r : ℝ)) / (2 * (r : ℝ) + 1)) := ⟨_, rfl⟩
    rw [← hρ] at h1 h2 h3 ⊢
    have hh0 := (grid_pos_le_one hh).1
    refine uniformRiskBound_of_le hη hKmeas hK hK2 hKmass hδ hf hfi hf0 hfs hn
      (Finset.Subset.refl _) hh ?_
    have h4 := norm_bias_le hr hh0 hK hKmass horder hf hf2 hg hfg
    rw [← hG] at h4
    have h5 : oracleValue K intensity n h ≤
        (G ^ 2 * (1 + (2 / δ) ^ (2 * r)) + 2 * (lpNorm intensity 1 * lpNorm K 2 ^ 2)) * ρ := by
      rw [oracleValue, lpNorm_conv_sub (integrable_scaledKernel hK hh0) hf2]
      have h6 := pow_le_pow_left₀ (norm_nonneg _) h4 2
      have h7 := mul_le_mul_of_nonneg_left h1 (sq_nonneg G)
      have h8 := mul_le_mul_of_nonneg_left h2
        (show 0 ≤ lpNorm intensity 1 * lpNorm K 2 ^ 2 by positivity)
      rw [mul_one_div] at h8
      rw [mul_pow] at h6
      linarith
    have h9 := mul_le_mul_of_nonneg_left h5 hc₁.le
    have h10 := mul_le_mul_of_nonneg_left h3 hc₂.le
    rw [mul_one_div] at h10
    change c₁ * oracleValue K intensity n h + c₂ / n ≤ _
    linarith

end WantedExt.Biology.GoldenshlugerLepskiPoissonWanted
