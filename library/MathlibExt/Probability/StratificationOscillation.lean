/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ProportionalStratification
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
import MathlibExt.Probability.Distributions.Uniform

/-!
# Stratified Monte Carlo for integrands of small oscillation

For a finite stratification of a probability law (`Stratification`), the stratified estimator
with proportional allocation has variance equal to the within-stratum variance divided by the
number of draws (`variance_proportional`). This file bounds the within-stratum variance by the
regularity of the integrand.

## Main statements

* `withinVariance_le_of_oscillation`: if `f` varies by at most `δ j` on stratum `j`, the
  within-stratum variance is at most `∑ j, ω_j δ_j² / 4`, where `ω_j` is the stratum's
  probability.
* `variance_estimator_le_of_lipschitz`: for a law on `ℝ`, an `L`-Lipschitz integrand has, on every
  stratum, at most `L²` times the conditional variance of the identity. For the uniform law on
  `[0, 1)` and strata that are intervals of a common length `ℓ`, the within-stratum variance of
  the identity is `ℓ² / 12`, so the estimator's variance is at most `L² ℓ² / (12 n)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace MathlibExt.Probability

namespace Stratification

variable {α J : Type*} [MeasurableSpace α] [Fintype J]

section General

variable {μ : Measure α} [IsProbabilityMeasure μ] (S : Stratification μ J)

-- Popoviciu's inequality on one stratum: there `f` takes values in an interval of length `δ`
-- that starts at its infimum over the stratum, so its conditional variance is at most `δ² / 4`.
private theorem variance_cond_le_of_oscillation {f : α → ℝ} (hf : MemLp f 2 μ) {δ : ℝ} (j : J)
    (hδ : ∀ x ∈ S.cell j, ∀ y ∈ S.cell j, |f x - f y| ≤ δ) :
    Var[f; μ[|S.cell j]] ≤ δ ^ 2 / 4 := by
  have := cond_isProbabilityMeasure (μ := μ) (S.mass_ne_zero j)
  obtain ⟨x₀, hx₀⟩ := nonempty_of_measure_ne_zero (S.mass_ne_zero j)
  have hne : (f '' S.cell j).Nonempty := ⟨f x₀, x₀, hx₀, rfl⟩
  have hbdd : BddBelow (f '' S.cell j) := ⟨f x₀ - δ, by
    rintro _ ⟨y, hy, rfl⟩
    have := (abs_le.1 (hδ x₀ hx₀ y hy)).2
    linarith⟩
  set m := sInf (f '' S.cell j)
  have hmem : ∀ x ∈ S.cell j, f x ∈ Icc m (m + δ) := fun x hx => by
    refine ⟨csInf_le hbdd ⟨x, hx, rfl⟩, ?_⟩
    have : f x - δ ≤ m := le_csInf hne (by
      rintro _ ⟨y, hy, rfl⟩
      have := (abs_le.1 (hδ x hx y hy)).2
      linarith)
    linarith
  calc Var[f; μ[|S.cell j]] ≤ ((m + δ - m) / 2) ^ 2 :=
        variance_le_sq_of_bounded ((ae_cond_mem (S.measurableSet_cell j)).mono hmem)
          (S.memLp_cond hf j).aemeasurable
    _ = δ ^ 2 / 4 := by ring

/-- **Stratified sampling for integrands of small oscillation.** Let $\mu$ be a probability
law on a measurable space, and let $C_1, \dots, C_J$ be finitely many measurable, pairwise
disjoint sets of positive probability $\omega_j = \mu(C_j)$ whose union has probability $1$.
Let $f$ be a real function that is square-integrable under $\mu$, and let $\sigma_j^2$ be the
variance of $f$ under $\mu$ conditioned on $C_j$. Let $\delta_1, \dots, \delta_J$ be real numbers
with $\lvert f(x) - f(y) \rvert \le \delta_j$ whenever $x$ and $y$ both lie in $C_j$. For an integer
$n > 0$ such that every $n\omega_j$ is an integer, the stratified estimator with proportional
allocation draws $n\omega_j$ points from the conditional law on $C_j$, independently within and
across the sets, and returns $\sum_j \omega_j$ times the mean of $f$ over the points drawn in
$C_j$. Then:

1. $\sum_j \omega_j \sigma_j^2 \le \frac14 \sum_j \omega_j \delta_j^2$;
2. for every such $n$, the variance of that estimator is at most
   $\frac{1}{4n} \sum_j \omega_j \delta_j^2$.

Source: derived here. -/
theorem withinVariance_le_of_oscillation {f : α → ℝ} (hf : MemLp f 2 μ) {δ : J → ℝ}
    (hδ : ∀ j, ∀ x ∈ S.cell j, ∀ y ∈ S.cell j, |f x - f y| ≤ δ j) :
    S.withinVariance f ≤ ∑ j, S.weight j * δ j ^ 2 / 4 ∧
      ∀ {n : ℕ} {k : J → ℕ}, 0 < n → (∀ j, (k j : ℝ) = n * S.weight j) →
        Var[S.estimator f k; S.sampleLaw k] ≤ (∑ j, S.weight j * δ j ^ 2 / 4) / n := by
  have h1 : S.withinVariance f ≤ ∑ j, S.weight j * δ j ^ 2 / 4 := by
    refine Finset.sum_le_sum fun j _ => ?_
    calc S.weight j * Var[f; μ[|S.cell j]] ≤ S.weight j * (δ j ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left (S.variance_cond_le_of_oscillation hf j (hδ j))
            measureReal_nonneg
      _ = S.weight j * δ j ^ 2 / 4 := by ring
  refine ⟨h1, fun hn hk => ?_⟩
  rw [S.variance_proportional hf hn hk]
  exact div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)

end General

section Real

-- A Lipschitz function of a square-integrable real variable is square-integrable.
private theorem memLp_of_lipschitz {ν : Measure ℝ} [IsFiniteMeasure ν] (hid : MemLp id 2 ν)
    {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) : MemLp f 2 ν := by
  have h : MemLp ((fun x => f x - f 0) ∘ id) 2 ν :=
    (hf.sub (LipschitzWith.const (f 0))).comp_memLp (by simp) hid
  convert h.add (memLp_const (f 0)) using 1
  funext x
  simp

-- A Lipschitz map contracts the variance: compare `f` with its value at the mean `c`, so that
-- `Var f ≤ E[(f - f c)²] ≤ L² E[(x - c)²] = L² Var x`.
private theorem variance_le_of_lipschitz {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hid : MemLp id 2 ν) {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) :
    Var[f; ν] ≤ (L : ℝ) ^ 2 * Var[id; ν] := by
  set c := ν[id]
  have hfm : AEStronglyMeasurable f ν := hf.continuous.aestronglyMeasurable
  rw [← variance_sub_const hfm (f c), variance_eq_integral measurable_id.aemeasurable]
  refine (variance_le_expectation_sq
    (hf.continuous.sub continuous_const).aestronglyMeasurable).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
    (((hid.sub (memLp_const c)).integrable_sq).const_mul _) (ae_of_all _ fun x => ?_)
  have h := hf.dist_le_mul x c
  rw [Real.dist_eq, Real.dist_eq] at h
  simp only [Pi.pow_apply, id]
  calc (f x - f c) ^ 2 = |f x - f c| ^ 2 := (sq_abs _).symm
    _ ≤ (L * |x - c|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = (L : ℝ) ^ 2 * (x - c) ^ 2 := by rw [mul_pow, sq_abs]

-- The uniform law on an interval of length `ℓ` inside `[0, 1)` has variance `ℓ² / 12`: conditioned
-- on `[a, a + ℓ)`, the uniform law on `[0, 1)` is the uniform law on `[a, a + ℓ]`, whose variance
-- is `IsUniform.variance_of_Icc`.
private theorem variance_id_cond_Ico {a ℓ : ℝ} (ha : 0 ≤ a) (hb : a + ℓ ≤ 1)
    (hpos : volume.restrict (Ico (0 : ℝ) 1) (Ico a (a + ℓ)) ≠ 0) :
    Var[id; (volume.restrict (Ico (0 : ℝ) 1))[|Ico a (a + ℓ)]] = ℓ ^ 2 / 12 := by
  have hsub : Ico a (a + ℓ) ⊆ Ico 0 1 := Ico_subset_Ico ha hb
  have hℓ : 0 < ℓ := by
    rw [Measure.restrict_apply measurableSet_Ico, inter_eq_left.mpr hsub, Real.volume_Ico,
      add_sub_cancel_left, ne_eq, ENNReal.ofReal_eq_zero, not_le] at hpos
    exact hpos
  have heq : (volume.restrict (Ico (0 : ℝ) 1))[|Ico a (a + ℓ)] = volume[|Icc a (a + ℓ)] := by
    rw [ProbabilityTheory.cond, ProbabilityTheory.cond,
      Measure.restrict_restrict measurableSet_Ico, inter_eq_left.mpr hsub,
      Measure.restrict_apply measurableSet_Ico, inter_eq_left.mpr hsub,
      Measure.restrict_congr_set Ico_ae_eq_Icc, measure_congr Ico_ae_eq_Icc]
  rw [heq, pdf.IsUniform.variance_of_Icc (by linarith)
    (HasLaw.id : HasLaw id volume[|Icc a (a + ℓ)] _)]
  ring

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : Stratification μ J)

/-- **Stratified sampling for Lipschitz integrands.** Let $\mu$ be a probability law on the real
line with $\int x^2 \, d\mu(x) < \infty$, and let $C_1, \dots, C_J$ be finitely many measurable,
pairwise disjoint sets of positive probability $\omega_j = \mu(C_j)$ whose union has
probability $1$. For a real function $g$, let $\sigma_j^2(g)$ be the variance of $g$ under $\mu$
conditioned on $C_j$, and let $\iota$ be the identity of the real line. Let $L \ge 0$ and let $f$
be $L$-Lipschitz: $\lvert f(x) - f(y) \rvert \le L \lvert x - y \rvert$ for all real $x$ and
$y$. For an integer $n > 0$ such that every $n\omega_j$ is an integer, let $V_n$ be the variance
of the stratified estimator with proportional allocation, which draws $n\omega_j$ points from the
conditional law on $C_j$, independently within and across the sets, and returns
$\sum_j \omega_j$ times the mean of $f$ over the points drawn in $C_j$. Then:

1. $\sigma_j^2(f) \le L^2 \sigma_j^2(\iota)$ for every $j$;
2. $V_n \le \frac{L^2}{n} \sum_j \omega_j \sigma_j^2(\iota)$ for every such $n$;
3. if $\mu$ is the uniform law on $[0, 1)$ and, for some real $\ell$, every $C_j$ is an interval
   $[a_j, a_j + \ell)$ with $0 \le a_j$ and $a_j + \ell \le 1$, then
   $\sum_j \omega_j \sigma_j^2(\iota) = \ell^2 / 12$, and $V_n \le L^2 \ell^2 / (12 n)$ for every
   such $n$.

Source: derived here. -/
theorem variance_estimator_le_of_lipschitz (hid : MemLp id 2 μ) {f : ℝ → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) :
    (∀ j, Var[f; μ[|S.cell j]] ≤ (L : ℝ) ^ 2 * Var[id; μ[|S.cell j]]) ∧
    (∀ {n : ℕ} {k : J → ℕ}, 0 < n → (∀ j, (k j : ℝ) = n * S.weight j) →
      Var[S.estimator f k; S.sampleLaw k] ≤ (L : ℝ) ^ 2 * S.withinVariance id / n) ∧
    (μ = volume.restrict (Ico 0 1) → ∀ (a : J → ℝ) (ℓ : ℝ),
      (∀ j, S.cell j = Ico (a j) (a j + ℓ) ∧ 0 ≤ a j ∧ a j + ℓ ≤ 1) →
      S.withinVariance id = ℓ ^ 2 / 12 ∧
        ∀ {n : ℕ} {k : J → ℕ}, 0 < n → (∀ j, (k j : ℝ) = n * S.weight j) →
          Var[S.estimator f k; S.sampleLaw k] ≤ (L : ℝ) ^ 2 * ℓ ^ 2 / (12 * n)) := by
  have hvar : ∀ j, Var[f; μ[|S.cell j]] ≤ (L : ℝ) ^ 2 * Var[id; μ[|S.cell j]] := fun j => by
    have := cond_isProbabilityMeasure (μ := μ) (S.mass_ne_zero j)
    exact variance_le_of_lipschitz (S.memLp_cond hid j) hf
  have hW : S.withinVariance f ≤ (L : ℝ) ^ 2 * S.withinVariance id := by
    rw [withinVariance, withinVariance, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    calc S.weight j * Var[f; μ[|S.cell j]]
        ≤ S.weight j * ((L : ℝ) ^ 2 * Var[id; μ[|S.cell j]]) :=
          mul_le_mul_of_nonneg_left (hvar j) measureReal_nonneg
      _ = (L : ℝ) ^ 2 * (S.weight j * Var[id; μ[|S.cell j]]) := by ring
  have hest : ∀ {n : ℕ} {k : J → ℕ}, 0 < n → (∀ j, (k j : ℝ) = n * S.weight j) →
      Var[S.estimator f k; S.sampleLaw k] ≤ (L : ℝ) ^ 2 * S.withinVariance id / n :=
    fun hn hk => by
      rw [S.variance_proportional (memLp_of_lipschitz hid hf) hn hk]
      exact div_le_div_of_nonneg_right hW (Nat.cast_nonneg _)
  refine ⟨hvar, hest, fun hμ a ℓ hS => ?_⟩
  have hcell : ∀ j, Var[id; μ[|S.cell j]] = ℓ ^ 2 / 12 := fun j => by
    obtain ⟨hc, ha, hb⟩ := hS j
    have hm := S.mass_ne_zero j
    rw [hc, hμ] at hm
    rw [hc, hμ]
    exact variance_id_cond_Ico ha hb hm
  have hid12 : S.withinVariance id = ℓ ^ 2 / 12 := by
    rw [withinVariance]
    simp_rw [hcell, ← Finset.sum_mul, S.sum_weights, one_mul]
  refine ⟨hid12, fun hn hk => (hest hn hk).trans_eq ?_⟩
  rw [hid12]
  ring

end Real

end Stratification

end MathlibExt.Probability
