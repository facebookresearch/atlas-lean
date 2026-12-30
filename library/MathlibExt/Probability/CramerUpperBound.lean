/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Fixed-direction Chernoff bounds for empirical means

For measurable i.i.d. random vectors `X₀, X₁, …` in `ℝᵈ` on a probability space,
fix a direction `ξ ∈ ℝᵈ` such that `exp ⟪ξ, X₀⟫` is integrable. The laws `μₙ`
of the empirical means `Aₙ = (1/n) ∑_{i<n} Xᵢ` satisfy, for every measurable set
`F` and every real `a` that lower-bounds `⟪ξ, ·⟫ - Λ(ξ)` on `F`
(where `Λ(ξ) = log E[exp ⟪ξ, X₀⟫]`),

`μₙ(F) ≤ exp(-n * a)`.

This is a fixed-direction Chernoff bound for the empirical mean. Its proof applies
Markov's inequality to `exp ⟪ξ, Sₙ⟫` and uses independence to factor the exponential
moment of the sum. For fixed `ξ`, the asymptotic rate is
`inf_{x ∈ F} (⟪ξ, x⟫ - Λ(ξ))`. Optimizing these bounds gives
`sup_ξ inf_{x ∈ F} (⟪ξ, x⟫ - Λ(ξ))`. Obtaining the Cramér upper bound with
`inf_{x ∈ F} Λ*(x)`, where `Λ*(x) = sup_ξ (⟪ξ, x⟫ - Λ(ξ))`, requires further
arguments and hypotheses. For `Λ(ξ) = ξ²/2` and `F = {-1, 1}`, these two optimized
rates are respectively `0` and `1/2`.

Here optimization is over directions in the exponential-integrability domain.

The exponential-integrability assumption is required for these bounds. The
real-valued `logMGFVec` below uses the totalized Bochner integral and `Real.log`;
outside exponential integrability it has value `0`, rather than an infinite MGF.

Source: `v1/Atlas/TheoryOfProbability/code/CramerTheorem.lean`, `cramer_theorem`
(Lecture 13). In v1 the full Cramér theorem (both bounds, with the limiting
large deviation principle and convexity of the rate function) is left unproved.
Here we prove the fixed-direction Chernoff estimate used in that argument. The
Legendre-rate large-deviation upper bound and the lower bound by change of
measure or tilting remain unproved here. The definitions `empiricalMeanMeasureVec`
and `logMGFVec` are ported verbatim from v1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped InnerProductSpace ENNReal

namespace MathlibExt.Probability.CramerUpperBound

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Law of the empirical mean** `Aₙ = (1/n) ∑_{i<n} Xᵢ` for an `ℝᵈ`-valued sample.

Pushforward of `μ` under the map `ω ↦ (1/n) ∑_{i<n} Xᵢ(ω)`. Ported verbatim
from v1. -/
noncomputable def empiricalMeanMeasureVec {d : ℕ} (X : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (μ : Measure Ω) (n : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  μ.map (fun ω => (n : ℝ)⁻¹ • (∑ i ∈ Finset.range n, X i ω))

/-- **Real-valued log-MGF expression** `Λ(t) = log E[exp ⟪t, X⟫]`.

For a random vector `X : Ω → ℝᵈ`, this returns the logarithm of the moment
generating function evaluated at the dual variable `t ∈ ℝᵈ`, using the Euclidean
inner product. Under a probability measure it represents the cumulant generating
function at directions where the exponential is integrable. For a nonintegrable
exponential, the Bochner integral is `0` and `Real.log 0 = 0`, so this definition
returns `0`. The bounds below explicitly require exponential integrability.
Ported from v1. -/
noncomputable def logMGFVec {d : ℕ} (X : Ω → EuclideanSpace ℝ (Fin d))
    (μ : Measure Ω) (t : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.log (∫ ω, Real.exp ⟪t, X ω⟫_ℝ ∂μ)

/-- **Chernoff bound for the empirical mean of real-valued i.i.d. variables**,
in event form: if on the event `E` the empirical mean
`(1/n) ∑_{i<n} Xᵢ` satisfies the threshold inequality
`a ≤ t * (empirical mean) - log (mgf of X₁ at t)`, then
`μ(E) ≤ exp(-n * a)`.

Assume a probability measure, measurable independent identically distributed
coordinates, and integrability of `exp (t * X₀)`.

This is the one-dimensional core of the Cramér upper bound. The proof splits
on the sign of `t`: for `t > 0` it applies Mathlib's upper-tail Chernoff bound
to the sum `Sₙ`, and for `t < 0` the lower-tail Chernoff bound; in both cases
the exponential moment of the sum factors as `(mgf of X₁ at t)^n` by
independence and identical distribution. -/
theorem measure_empiricalMean_le_of_threshold {X : ℕ → Ω → ℝ}
    [IsProbabilityMeasure μ]
    (hXmeas : ∀ i, Measurable (X i)) (hXindep : iIndepFun X μ)
    (hXident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    {t a : ℝ} (hInt : Integrable (fun ω => Real.exp (t * X 0 ω)) μ)
    {n : ℕ} (hn : 0 < n) {E : Set Ω}
    (hEthr : ∀ ω ∈ E, a ≤ t * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω)
      - Real.log (mgf (X 0) μ t)) :
    (μ E).toReal ≤ Real.exp (-(n : ℝ) * a) := by
  set M : ℝ := mgf (X 0) μ t with hM
  set L : ℝ := Real.log M with hL
  have hMpos : 0 < M := mgf_pos hInt
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  -- The case `t = 0`: on a nonempty event the threshold forces `a ≤ 0`.
  rcases eq_or_ne t 0 with ht | ht
  · subst ht
    rcases E.eq_empty_or_nonempty with rfl | ⟨ω, hω⟩
    · rw [MeasureTheory.measure_empty, ENNReal.toReal_zero]
      exact Real.exp_nonneg _
    · have ha0 : a ≤ 0 := by simpa [hL, hM] using hEthr ω hω
      exact measureReal_le_one.trans (Real.one_le_exp
        (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hnR.le) ha0))
  -- The same factorization gives both the value of the mgf and integrability.
  let S := ∑ i ∈ Finset.range n, X i
  have hmgfS : mgf S μ t = M ^ n := by
    simpa only [Finset.card_range] using
      mgf_sum_of_identDistrib (s := Finset.range n) (j := 0) hXmeas hXindep
        (fun i _ j _ => (hXident i).trans (hXident j).symm) (Finset.mem_range.mpr hn) t
  have hIntSum : Integrable (fun ω => Real.exp (t * S ω)) μ := by
    rw [← mgf_pos_iff, hmgfS]
    exact pow_pos hMpos _
  -- Scale the threshold before dividing by `t`, so both tails use the same inequality.
  have hscaled : ∀ ω ∈ E, (n : ℝ) * (a + L) ≤ t * S ω := by
    intro ω hω
    rw [← le_inv_mul_iff₀ hnR, mul_left_comm]
    simpa only [S, Finset.sum_apply] using le_sub_iff_add_le.mp (hEthr ω hω)
  let ε := (n : ℝ) * (a + L) / t
  have hε_mul : t * ε = (n : ℝ) * (a + L) := mul_div_cancel₀ _ ht
  calc
    (μ E).toReal ≤ Real.exp (-t * ε) * mgf S μ t := by
      rcases lt_or_gt_of_ne ht with htneg | htpos
      · have hsub : E ⊆ {ω | S ω ≤ ε} :=
          fun ω hω => (le_div_iff_of_neg' htneg).mpr (hscaled ω hω)
        exact (measureReal_mono hsub).trans (measure_le_le_exp_mul_mgf ε htneg.le hIntSum)
      · have hsub : E ⊆ {ω | ε ≤ S ω} :=
          fun ω hω => (div_le_iff₀' htpos).mpr (hscaled ω hω)
        exact (measureReal_mono hsub).trans (measure_ge_le_exp_mul_mgf ε htpos.le hIntSum)
    _ = Real.exp (-(n : ℝ) * a) := by
      have hMexp : M = Real.exp L := (Real.exp_log hMpos).symm
      rw [hmgfS, neg_mul, hε_mul, hMexp, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring

/-- **Fixed-direction Chernoff bound.** For i.i.d. random vectors in `ℝᵈ`,
the law `μₙ` of the empirical mean satisfies `μₙ(F) ≤ exp(-n * a)` whenever
`a` lower-bounds `⟪ξ, ·⟫ - Λ(ξ)` on measurable `F`. Assume a probability measure,
measurable coordinates and integrability of `exp ⟪ξ, X₀⟫` at this direction. -/
theorem cramer_upper_bound {d : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    [IsProbabilityMeasure μ]
    (hXmeas : ∀ i, Measurable (X i)) (hXindep : iIndepFun X μ)
    (hXident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : MeasurableSet F)
    {ξ : EuclideanSpace ℝ (Fin d)} {a : ℝ}
    (hInt : Integrable (fun ω => Real.exp ⟪ξ, X 0 ω⟫_ℝ) μ)
    (ha : ∀ x ∈ F, a ≤ ⟪ξ, x⟫_ℝ - logMGFVec (X 0) μ ξ) (n : ℕ) :
    ((empiricalMeanMeasureVec X μ n) F).toReal ≤ Real.exp (-(n : ℝ) * a) := by
  -- The event whose measure is `μₙ(F)`, including when `n = 0`.
  set A : Ω → EuclideanSpace ℝ (Fin d) :=
    fun ω => (n : ℝ)⁻¹ • (∑ i ∈ Finset.range n, X i ω) with hA
  rw [empiricalMeanMeasureVec, Measure.map_apply (by fun_prop : Measurable A) hF]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [hn, Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero]
    exact measureReal_le_one
  -- Reduce to the one-dimensional bound applied to `Yᵢ = ⟪ξ, Xᵢ⟫`.
  set Y : ℕ → Ω → ℝ := fun i ω => ⟪ξ, X i ω⟫_ℝ with hY
  have hinnerMeas : Measurable (fun x : EuclideanSpace ℝ (Fin d) => ⟪ξ, x⟫_ℝ) := by
    simpa [innerSL_apply_apply] using (innerSL ℝ ξ).continuous.measurable
  have hYmeas : ∀ i, Measurable (Y i) := fun i => hinnerMeas.comp (hXmeas i)
  have hYindep : iIndepFun Y μ :=
    hXindep.comp (fun _ => fun x => ⟪ξ, x⟫_ℝ) (fun _ => hinnerMeas)
  have hYident : ∀ i, IdentDistrib (Y i) (Y 0) μ μ := fun i =>
    (hXident i).comp hinnerMeas
  have hIntY : Integrable (fun ω => Real.exp (1 * Y 0 ω)) μ := by
    simpa [hY] using hInt
  have hlogY : Real.log (mgf (Y 0) μ 1) = logMGFVec (X 0) μ ξ := by
    simp [mgf, hY, logMGFVec]
  apply measure_empiricalMean_le_of_threshold (t := 1) hYmeas hYindep hYident hIntY hn
  intro ω hω
  have hωF : A ω ∈ F := hω
  have hξA : ⟪ξ, A ω⟫_ℝ = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Y i ω := by
    rw [hA]
    simp [inner_smul_right, inner_sum, hY]
  have h1 : a ≤ ⟪ξ, A ω⟫_ℝ - logMGFVec (X 0) μ ξ := ha _ hωF
  rw [hξA, ← hlogY] at h1
  simpa using h1

/-- **Fixed-direction Chernoff bound, rate form.** For a fixed `ξ` and
`s = inf_{x ∈ F} (⟪ξ, x⟫ - Λ(ξ))`, the `n`-th root of `μₙ(F)` has limsup at most
`exp(-s)`. Assume measurable i.i.d. coordinates under a probability measure,
measurable `F`, exponential integrability at `ξ`, and a bounded-below rate image
on `F`, with its real-valued `sInf` used for `s`.
Optimizing over admissible `ξ` gives the supremum of these fixed-direction rates;
the Legendre-rate Cramér upper bound requires further arguments. -/
theorem cramer_upper_bound_rate {d : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    [IsProbabilityMeasure μ]
    (hXmeas : ∀ i, Measurable (X i)) (hXindep : iIndepFun X μ)
    (hXident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : MeasurableSet F)
    {ξ : EuclideanSpace ℝ (Fin d)}
    (hInt : Integrable (fun ω => Real.exp ⟪ξ, X 0 ω⟫_ℝ) μ)
    (hBdd : BddBelow ((fun x => ⟪ξ, x⟫_ℝ - logMGFVec (X 0) μ ξ) '' F)) :
    limsup (fun n : ℕ => ((empiricalMeanMeasureVec X μ n) F).toReal ^ (1 / (n : ℝ)))
        atTop ≤
      Real.exp (-sInf ((fun x => ⟪ξ, x⟫_ℝ - logMGFVec (X 0) μ ξ) '' F)) := by
  set s : ℝ := sInf ((fun x => ⟪ξ, x⟫_ℝ - logMGFVec (X 0) μ ξ) '' F) with hs
  have hs_le : ∀ x ∈ F, s ≤ ⟪ξ, x⟫_ℝ - logMGFVec (X 0) μ ξ := fun x hx =>
    csInf_le hBdd ⟨x, hx, rfl⟩
  have hEv : ∀ᶠ n in atTop,
      ((empiricalMeanMeasureVec X μ n) F).toReal ^ (1 / (n : ℝ)) ≤ Real.exp (-s) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 0 < n := hn
    have hbound := cramer_upper_bound hXmeas hXindep hXident hF hInt hs_le n
    have hbase : (0 : ℝ) ≤ ((empiricalMeanMeasureVec X μ n) F).toReal :=
      ENNReal.toReal_nonneg
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn'
    calc ((empiricalMeanMeasureVec X μ n) F).toReal ^ (1 / (n : ℝ))
        ≤ (Real.exp (-(n : ℝ) * s)) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow hbase hbound (by positivity)
      _ = Real.exp (-s) := by
          rw [← Real.exp_mul]
          congr 1
          field_simp
  refine limsup_le_of_le ?_ hEv
  exact isCoboundedUnder_le_of_le _ fun _ => Real.rpow_nonneg ENNReal.toReal_nonneg _

end MathlibExt.Probability.CramerUpperBound
