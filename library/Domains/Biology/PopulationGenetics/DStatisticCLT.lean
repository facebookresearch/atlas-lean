/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.FStatistics
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Martingale.Basic
import MathlibExt.Probability.LindebergFeller
import MathlibExt.Probability.Statistics.Slutsky

/-!
# Central limit theorem for the D-statistic over independent sites

Four populations follow the no-gene-flow tree `(((H₁,H₂),H₃),H₄)`. At each of `M`
independent diallelic sites the `BABA - ABBA` numerator `Xᵢ = (x₁ᵢ-x₂ᵢ)(x₃ᵢ-x₄ᵢ)`
has mean zero, because the paths `H₁–H₂` and `H₃–H₄` share no edge; the
D-statistic `D_M = ∑ Xᵢ / ∑ Yᵢ` takes values in `[-1,1]` almost surely, since
frequencies in `[0,1]` give `|Xᵢ| ≤ Yᵢ` (with the `0` convention of `dStatistic`
when `∑ Yᵢ = 0`). Under the variance and mean-denominator conditions `CLTConditions`,
`γM/√v_M · D_M` converges in distribution to the standard normal, by the
Lindeberg–Feller theorem for the numerator and Slutsky's theorem for the ratio;
the conditions hold automatically for i.i.d. sites with positive numerator variance.

## Main definitions and results

* `treeWeight`, `edgeDepth`, `lineageFrequency`: the tree topology and lineage frequencies.
* `siteX`, `siteY`: the per-site numerator and denominator.
* `dStatistic`, `varianceSum`: the D-statistic and the numerator variance sums.
* `CLTConditions`, `StandardNormalLimit`: conditions (9)–(11) and the normal limit.
* `dStatistic_central_limit`: the central limit theorem and its i.i.d. specialization.

Source: S. Soraggi, C. Wiuf and A. Albrechtsen, "Powerful Inference with the
D-Statistic on Low-Coverage Whole-Genome Data", G3: Genes, Genomes, Genetics (2018),
Appendix 1, Theorem 1, equation (8), conditions (9)–(11), and Theorem 5,
https://doi.org/10.1534/g3.117.300192.
-/

@[expose] public section

namespace WantedExt.Biology.DStatisticCLTWanted

open MeasureTheory ProbabilityTheory Filter
open MathlibExt.Biology.PopulationGenetics.FStatistics
open scoped Topology

/-- Root-to-leaf edge indicators for `(((H₁,H₂),H₃),H₄)`, with populations indexed
by `0,1,2,3`. Edges are root–H₁₂₃, root–H₄, H₁₂₃–H₁₂, H₁₂₃–H₃,
H₁₂–H₁ and H₁₂–H₂, in that order. -/
def treeWeight (p : Fin 4) (e : Fin 6) : ℝ :=
  ![![1, 0, 1, 0, 1, 0], ![1, 0, 1, 0, 0, 1],
    ![1, 0, 0, 1, 0, 0], ![0, 1, 0, 0, 0, 0]] p e

/-- The depth of the child endpoint of each of the six tree edges. -/
def edgeDepth (e : Fin 6) : ℕ := ![1, 1, 2, 2, 3, 3] e

/-- Frequency along a lineage after the edges through depth `t` have evolved.
Under `hweights`, depth `0` is the root and every depth at least `3` is `M.freq p`.
Lineages that reach a leaf earlier remain constant. -/
def lineageFrequency {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (M : DriftModel μ (Fin 6) (Fin 4)) (p : Fin 4) (t : ℕ) : Ω → ℝ :=
  fun ω => M.root ω + ∑ e, if edgeDepth e ≤ t then M.weight p e * M.incr e ω else 0

/-- The unpolarized `BABA - ABBA` numerator at one site: for frequencies `q`,
`(q 0 - q 1) * (q 2 - q 3)`. -/
def siteX (q : Fin 4 → ℝ) : ℝ := (q 0 - q 1) * (q 2 - q 3)

/-- The D-statistic denominator at one site: for frequencies `q`,
`(q 0 + q 1 - 2 * q 0 * q 1) * (q 2 + q 3 - 2 * q 2 * q 3)`. -/
def siteY (q : Fin 4 → ℝ) : ℝ :=
  (q 0 + q 1 - 2 * q 0 * q 1) * (q 2 + q 3 - 2 * q 2 * q 3)

/-- The ratio `(∑ i ∈ Finset.range M, X i ω) / ∑ i ∈ Finset.range M, Y i ω` of the numerator and
denominator sums over the first `M` sites. Real division gives `0` when the denominator vanishes;
this is a junk value outside the finite-sample statistical domain, without a positivity
assumption. -/
noncomputable def dStatistic {Ω : Type*} (X Y : ℕ → Ω → ℝ) (M : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range M, X i ω) / ∑ i ∈ Finset.range M, Y i ω

/-- Sum of numerator variances over the first `M` sites. -/
noncomputable def varianceSum {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → Ω → ℝ) (M : ℕ) : ℝ :=
  ∑ i ∈ Finset.range M, variance (X i) μ

/-- Conditions (9)–(11): divergent numerator variance, positive limiting mean
denominator, and vanishing `(∑ Var Yᵢ) / M²` over the first `M` sites, which is the variance of the
mean denominator when the `Yᵢ` are independent and square integrable. -/
def CLTConditions {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y : ℕ → Ω → ℝ) (γ : ℝ) : Prop :=
  Tendsto (varianceSum μ X) atTop atTop ∧
    0 < γ ∧
    Tendsto (fun M => (∑ i ∈ Finset.range M, ∫ ω, Y i ω ∂μ) / (M : ℝ))
      atTop (𝓝 γ) ∧
    Tendsto (fun M => (∑ i ∈ Finset.range M, variance (Y i) μ) / (M : ℝ) ^ 2)
      atTop (𝓝 0)

/-- Convergence of `γ M / √v_M · D_M` in distribution to the standard normal. -/
def StandardNormalLimit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X Y : ℕ → Ω → ℝ) (γ : ℝ) : Prop :=
  TendstoInDistribution
    (fun (M : ℕ) ω => (γ * (M : ℝ) / Real.sqrt (varianceSum μ X M)) * dStatistic X Y M ω)
    atTop (fun z : ℝ => z) (fun _ => μ) (gaussianReal 0 1)

/-- The per-site numerator process for a sequence of drift models. -/
private def numX {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (models : ℕ → DriftModel μ (Fin 6) (Fin 4)) : ℕ → Ω → ℝ :=
  fun i ω => siteX (fun p => (models i).freq p ω)

/-- The per-site denominator process for a sequence of drift models. -/
private def denY {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (models : ℕ → DriftModel μ (Fin 6) (Fin 4)) : ℕ → Ω → ℝ :=
  fun i ω => siteY (fun p => (models i).freq p ω)

private theorem siteX_meas : Measurable siteX := by
  unfold siteX
  exact ((measurable_pi_apply 0).sub (measurable_pi_apply 1)).mul
    ((measurable_pi_apply 2).sub (measurable_pi_apply 3))

private theorem siteY_meas : Measurable siteY := by
  unfold siteY
  fun_prop

private theorem measNumX {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (models : ℕ → DriftModel μ (Fin 6) (Fin 4))
    (hmeas : ∀ i p, Measurable ((models i).freq p)) (i : ℕ) :
    Measurable (numX models i) :=
  siteX_meas.comp (measurable_pi_iff.mpr (hmeas i))

private theorem measDenY {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (models : ℕ → DriftModel μ (Fin 6) (Fin 4))
    (hmeas : ∀ i p, Measurable ((models i).freq p)) (i : ℕ) :
    Measurable (denY models i) :=
  siteY_meas.comp (measurable_pi_iff.mpr (hmeas i))

/-- For frequencies in `[0,1]`, `|siteX q| ≤ 1`. -/
private theorem abs_siteX_le_one {q : Fin 4 → ℝ}
    (h : ∀ p, q p ∈ Set.Icc (0 : ℝ) 1) : |siteX q| ≤ 1 := by
  have h0 := (Set.mem_Icc.mp (h 0)).1
  have h0' := (Set.mem_Icc.mp (h 0)).2
  have h1 := (Set.mem_Icc.mp (h 1)).1
  have h1' := (Set.mem_Icc.mp (h 1)).2
  have h2 := (Set.mem_Icc.mp (h 2)).1
  have h2' := (Set.mem_Icc.mp (h 2)).2
  have h3 := (Set.mem_Icc.mp (h 3)).1
  have h3' := (Set.mem_Icc.mp (h 3)).2
  have u1 : |q 0 - q 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have u2 : |q 2 - q 3| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hmul : |q 0 - q 1| * |q 2 - q 3| ≤ 1 := by
    nlinarith [abs_nonneg (q 0 - q 1), abs_nonneg (q 2 - q 3), u1, u2,
      mul_nonneg (abs_nonneg (q 0 - q 1)) (sub_nonneg.mpr u2)]
  unfold siteX
  rw [abs_mul]
  exact hmul

/-- For frequencies in `[0,1]`, `0 ≤ siteY q`. -/
private theorem siteY_nonneg {q : Fin 4 → ℝ}
    (h : ∀ p, q p ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ siteY q := by
  have h0 := (Set.mem_Icc.mp (h 0)).1
  have h0' := (Set.mem_Icc.mp (h 0)).2
  have h1 := (Set.mem_Icc.mp (h 1)).1
  have h1' := (Set.mem_Icc.mp (h 1)).2
  have h2 := (Set.mem_Icc.mp (h 2)).1
  have h2' := (Set.mem_Icc.mp (h 2)).2
  have h3 := (Set.mem_Icc.mp (h 3)).1
  have h3' := (Set.mem_Icc.mp (h 3)).2
  have f1 : 0 ≤ q 0 + q 1 - 2 * q 0 * q 1 := by
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1'), mul_nonneg h1 (sub_nonneg.mpr h0')]
  have f2 : 0 ≤ q 2 + q 3 - 2 * q 2 * q 3 := by
    nlinarith [mul_nonneg h2 (sub_nonneg.mpr h3'), mul_nonneg h3 (sub_nonneg.mpr h2')]
  unfold siteY
  exact mul_nonneg f1 f2

/-- For frequencies in `[0,1]`, `siteY q ≤ 1`. -/
private theorem siteY_le_one {q : Fin 4 → ℝ}
    (h : ∀ p, q p ∈ Set.Icc (0 : ℝ) 1) : siteY q ≤ 1 := by
  have h0 := (Set.mem_Icc.mp (h 0)).1
  have h0' := (Set.mem_Icc.mp (h 0)).2
  have h1 := (Set.mem_Icc.mp (h 1)).1
  have h1' := (Set.mem_Icc.mp (h 1)).2
  have h2 := (Set.mem_Icc.mp (h 2)).1
  have h2' := (Set.mem_Icc.mp (h 2)).2
  have h3 := (Set.mem_Icc.mp (h 3)).1
  have h3' := (Set.mem_Icc.mp (h 3)).2
  have g1 : q 0 + q 1 - 2 * q 0 * q 1 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h0') (sub_nonneg.mpr h1'), mul_nonneg h0 h1]
  have g2 : q 2 + q 3 - 2 * q 2 * q 3 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h2') (sub_nonneg.mpr h3'), mul_nonneg h2 h3]
  have f1 : 0 ≤ q 0 + q 1 - 2 * q 0 * q 1 := by
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1'), mul_nonneg h1 (sub_nonneg.mpr h0')]
  have f2 : 0 ≤ q 2 + q 3 - 2 * q 2 * q 3 := by
    nlinarith [mul_nonneg h2 (sub_nonneg.mpr h3'), mul_nonneg h3 (sub_nonneg.mpr h2')]
  have hmul : (q 0 + q 1 - 2 * q 0 * q 1) * (q 2 + q 3 - 2 * q 2 * q 3) ≤ 1 := by
    nlinarith [f1, f2, g1, g2, mul_nonneg f1 (sub_nonneg.mpr g2)]
  unfold siteY
  exact hmul

/-- For frequencies in `[0,1]`, `|siteX q| ≤ siteY q`. -/
private theorem abs_siteX_le_siteY {q : Fin 4 → ℝ}
    (h : ∀ p, q p ∈ Set.Icc (0 : ℝ) 1) : |siteX q| ≤ siteY q := by
  have h0 := (Set.mem_Icc.mp (h 0)).1
  have h0' := (Set.mem_Icc.mp (h 0)).2
  have h1 := (Set.mem_Icc.mp (h 1)).1
  have h1' := (Set.mem_Icc.mp (h 1)).2
  have h2 := (Set.mem_Icc.mp (h 2)).1
  have h2' := (Set.mem_Icc.mp (h 2)).2
  have h3 := (Set.mem_Icc.mp (h 3)).1
  have h3' := (Set.mem_Icc.mp (h 3)).2
  have e1 : |q 0 - q 1| ≤ q 0 + q 1 - 2 * q 0 * q 1 := by
    rw [abs_le]
    constructor
    · nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1')]
    · nlinarith [mul_nonneg h1 (sub_nonneg.mpr h0')]
  have e2 : |q 2 - q 3| ≤ q 2 + q 3 - 2 * q 2 * q 3 := by
    rw [abs_le]
    constructor
    · nlinarith [mul_nonneg h2 (sub_nonneg.mpr h3')]
    · nlinarith [mul_nonneg h3 (sub_nonneg.mpr h2')]
  have f1 : 0 ≤ q 0 + q 1 - 2 * q 0 * q 1 := by
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1'), mul_nonneg h1 (sub_nonneg.mpr h0')]
  unfold siteX siteY
  rw [abs_mul]
  exact mul_le_mul e1 e2 (abs_nonneg _) f1

/-- The per-site bounds hold almost surely. -/
private theorem ae_bounds {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (models : ℕ → DriftModel μ (Fin 6) (Fin 4))
    (hfreq : ∀ i p, ∀ᵐ ω ∂μ, (models i).freq p ω ∈ Set.Icc (0 : ℝ) 1) (i : ℕ) :
    ∀ᵐ ω ∂μ, |numX models i ω| ≤ 1 ∧ 0 ≤ denY models i ω ∧
      denY models i ω ≤ 1 ∧ |numX models i ω| ≤ denY models i ω := by
  have h := ((hfreq i 0).and (hfreq i 1)).and ((hfreq i 2).and (hfreq i 3))
  filter_upwards [h] with ω hω
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := hω
  have hq : ∀ p : Fin 4, (fun p => (models i).freq p ω) p ∈ Set.Icc (0 : ℝ) 1 := by
    intro p
    fin_cases p <;> simp_all
  exact ⟨abs_siteX_le_one hq, siteY_nonneg hq, siteY_le_one hq, abs_siteX_le_siteY hq⟩

/-- The numerator is bounded by `1` in norm almost surely. -/
private theorem ae_normNumX {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (models : ℕ → DriftModel μ (Fin 6) (Fin 4))
    (hfreq : ∀ i p, ∀ᵐ ω ∂μ, (models i).freq p ω ∈ Set.Icc (0 : ℝ) 1) (i : ℕ) :
    ∀ᵐ ω ∂μ, ‖numX models i ω‖ ≤ 1 :=
  (ae_bounds models hfreq i).mono fun ω hω => by
    rw [Real.norm_eq_abs]
    exact hω.1

/-- The denominator is bounded by `1` in norm almost surely. -/
private theorem ae_normDenY {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (models : ℕ → DriftModel μ (Fin 6) (Fin 4))
    (hfreq : ∀ i p, ∀ᵐ ω ∂μ, (models i).freq p ω ∈ Set.Icc (0 : ℝ) 1) (i : ℕ) :
    ∀ᵐ ω ∂μ, ‖denY models i ω‖ ≤ 1 :=
  (ae_bounds models hfreq i).mono fun ω hω => by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hω.2.1], hω.2.2.1⟩

/-- The numerator is square integrable. -/
private theorem memLpNumX {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (models : ℕ → DriftModel μ (Fin 6) (Fin 4))
    (hmeas : ∀ i p, Measurable ((models i).freq p))
    (hfreq : ∀ i p, ∀ᵐ ω ∂μ, (models i).freq p ω ∈ Set.Icc (0 : ℝ) 1) (i : ℕ) :
    MemLp (numX models i) 2 μ :=
  MemLp.of_bound (measNumX models hmeas i).aestronglyMeasurable 1
    (ae_normNumX models hfreq i)

/-- The denominator is square integrable. -/
private theorem memLpDenY {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (models : ℕ → DriftModel μ (Fin 6) (Fin 4))
    (hmeas : ∀ i p, Measurable ((models i).freq p))
    (hfreq : ∀ i p, ∀ᵐ ω ∂μ, (models i).freq p ω ∈ Set.Icc (0 : ℝ) 1) (i : ℕ) :
    MemLp (denY models i) 2 μ :=
  MemLp.of_bound (measDenY models hmeas i).aestronglyMeasurable 1
    (ae_normDenY models hfreq i)

/-- The numerator is integrable. -/
private theorem intNumX {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (models : ℕ → DriftModel μ (Fin 6) (Fin 4))
    (hmeas : ∀ i p, Measurable ((models i).freq p))
    (hfreq : ∀ i p, ∀ᵐ ω ∂μ, (models i).freq p ω ∈ Set.Icc (0 : ℝ) 1) (i : ℕ) :
    Integrable (numX models i) μ :=
  Integrable.of_bound (measNumX models hmeas i).aestronglyMeasurable 1
    (ae_normNumX models hfreq i)

/-- The denominator is integrable. -/
private theorem intDenY {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (models : ℕ → DriftModel μ (Fin 6) (Fin 4))
    (hmeas : ∀ i p, Measurable ((models i).freq p))
    (hfreq : ∀ i p, ∀ᵐ ω ∂μ, (models i).freq p ω ∈ Set.Icc (0 : ℝ) 1) (i : ℕ) :
    Integrable (denY models i) μ :=
  Integrable.of_bound (measDenY models hmeas i).aestronglyMeasurable 1
    (ae_normDenY models hfreq i)

/-- The absolute numerator is integrable. -/
private theorem intAbsNumX {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (models : ℕ → DriftModel μ (Fin 6) (Fin 4))
    (hmeas : ∀ i p, Measurable ((models i).freq p))
    (hfreq : ∀ i p, ∀ᵐ ω ∂μ, (models i).freq p ω ∈ Set.Icc (0 : ℝ) 1) (i : ℕ) :
    Integrable (fun ω => |numX models i ω|) μ := by
  refine Integrable.of_bound ?_ 1 ?_
  · exact continuous_abs.comp_aestronglyMeasurable
      (measNumX models hmeas i).aestronglyMeasurable
  · filter_upwards [ae_normNumX models hfreq i] with ω hω
    simp only [Real.norm_eq_abs, abs_abs] at hω ⊢
    exact hω

/-- The variance sums are nonnegative. -/
private theorem varianceSum_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (M : ℕ) : 0 ≤ varianceSum μ X M := by
  unfold varianceSum
  exact Finset.sum_nonneg fun i _ => variance_nonneg _ _

/-- Each numerator has mean zero: the `H₁–H₂` and `H₃–H₄` paths share no edge. -/
private theorem meanNumX_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (models : ℕ → DriftModel μ (Fin 6) (Fin 4))
    (hweights : ∀ i, (models i).weight = treeWeight) (i : ℕ) :
    ∫ ω, numX models i ω ∂μ = 0 := by
  have hdis : ∀ e, ((models i).weight 0 e - (models i).weight 1 e) *
      ((models i).weight 2 e - (models i).weight 3 e) = 0 := by
    rw [hweights i]
    intro e
    fin_cases e <;> norm_num [treeWeight]
  have h0 := (models i).f4_eq_zero_of_disjoint (A := 0) (B := 1) (C := 2) (D := 3) hdis
  change ∫ ω, siteX (fun p => (models i).freq p ω) ∂μ = 0
  have heq : (fun ω => siteX (fun p => (models i).freq p ω)) =
      fun ω => ((models i).freq 0 ω - (models i).freq 1 ω) *
        ((models i).freq 2 ω - (models i).freq 3 ω) := rfl
  rw [heq]
  change f4 μ (models i).freq 0 1 2 3 = 0
  exact h0

/-- With mean zero, the numerator variance is the second moment. -/
private theorem varianceNumX_eq_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (models : ℕ → DriftModel μ (Fin 6) (Fin 4))
    (hmeas : ∀ i p, Measurable ((models i).freq p))
    (hfreq : ∀ i p, ∀ᵐ ω ∂μ, (models i).freq p ω ∈ Set.Icc (0 : ℝ) 1)
    (hweights : ∀ i, (models i).weight = treeWeight) (i : ℕ) :
    variance (numX models i) μ = ∫ ω, (numX models i ω) ^ 2 ∂μ := by
  have h := variance_eq_sub (memLpNumX models hmeas hfreq i)
  rw [meanNumX_zero μ models hweights i] at h
  simpa [Pi.pow_apply] using h

/-- The numerators are independent across sites. -/
private theorem indepNumX {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (models : ℕ → DriftModel μ (Fin 6) (Fin 4))
    (hind : iIndepFun (fun i ω p => (models i).freq p ω) μ) :
    iIndepFun (numX models) μ :=
  hind.comp (fun _ => siteX) fun _ => siteX_meas

/-- The denominators are independent across sites. -/
private theorem indepDenY {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (models : ℕ → DriftModel μ (Fin 6) (Fin 4))
    (hind : iIndepFun (fun i ω p => (models i).freq p ω) μ) :
    iIndepFun (denY models) μ :=
  hind.comp (fun _ => siteY) fun _ => siteY_meas

/-- The triangular array normalizing each numerator by `√v_M`. -/
private noncomputable def arrayZ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (M i : ℕ) : Ω → ℝ :=
  fun ω => X i ω / Real.sqrt (varianceSum μ X M)

private theorem measArrayZ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (models : ℕ → DriftModel μ (Fin 6) (Fin 4))
    (hmeas : ∀ i p, Measurable ((models i).freq p)) (M i : ℕ) :
    Measurable (arrayZ μ (numX models) M i) :=
  (measNumX models hmeas i).div_const _

private theorem meanArrayZ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (models : ℕ → DriftModel μ (Fin 6) (Fin 4))
    (hweights : ∀ i, (models i).weight = treeWeight) (M i : ℕ) :
    ∫ ω, arrayZ μ (numX models) M i ω ∂μ = 0 := by
  change ∫ ω, numX models i ω / Real.sqrt (varianceSum μ (numX models) M) ∂μ = 0
  rw [integral_div, meanNumX_zero μ models hweights i, zero_div]

/-- The normalized numerators are bounded by `1/√v_M` almost surely. -/
private theorem ae_absArrayZ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (models : ℕ → DriftModel μ (Fin 6) (Fin 4))
    (hfreq : ∀ i p, ∀ᵐ ω ∂μ, (models i).freq p ω ∈ Set.Icc (0 : ℝ) 1) (M i : ℕ) :
    ∀ᵐ ω ∂μ, |arrayZ μ (numX models) M i ω| ≤
      1 / Real.sqrt (varianceSum μ (numX models) M) := by
  filter_upwards [ae_normNumX models hfreq i] with ω hω
  rw [Real.norm_eq_abs] at hω
  by_cases hs : Real.sqrt (varianceSum μ (numX models) M) = 0
  · change |numX models i ω / Real.sqrt (varianceSum μ (numX models) M)| ≤ _
    rw [hs]
    simp
  · have hpos : 0 < Real.sqrt (varianceSum μ (numX models) M) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs)
    change |numX models i ω / Real.sqrt (varianceSum μ (numX models) M)| ≤ _
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (div_le_div_iff_of_pos_right hpos).mpr hω

private theorem memLpArrayZ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (models : ℕ → DriftModel μ (Fin 6) (Fin 4))
    (hmeas : ∀ i p, Measurable ((models i).freq p))
    (hfreq : ∀ i p, ∀ᵐ ω ∂μ, (models i).freq p ω ∈ Set.Icc (0 : ℝ) 1) (M i : ℕ) :
    MemLp (arrayZ μ (numX models) M i) 2 μ :=
  MemLp.of_bound (measArrayZ models hmeas M i).aestronglyMeasurable _ (by
    filter_upwards [ae_absArrayZ models hfreq M i] with ω hω
    rwa [Real.norm_eq_abs])

private theorem intArrayZ_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (models : ℕ → DriftModel μ (Fin 6) (Fin 4))
    (hmeas : ∀ i p, Measurable ((models i).freq p))
    (hfreq : ∀ i p, ∀ᵐ ω ∂μ, (models i).freq p ω ∈ Set.Icc (0 : ℝ) 1) (M i : ℕ) :
    Integrable (fun ω => (arrayZ μ (numX models) M i ω) ^ 2) μ :=
  (memLpArrayZ models hmeas hfreq M i).integrable_sq

/-- Each row of the array is independent. -/
private theorem indepArrayZ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (models : ℕ → DriftModel μ (Fin 6) (Fin 4))
    (hind : iIndepFun (fun i ω p => (models i).freq p ω) μ) (M : ℕ) :
    iIndepFun ((Finset.range M).restrict (arrayZ μ (numX models) M)) μ := by
  have h1 : iIndepFun (arrayZ μ (numX models) M) μ :=
    (indepNumX models hind).comp
      (fun _ ω => ω / Real.sqrt (varianceSum μ (numX models) M))
      (fun _ => measurable_id.div_const _)
  change iIndepFun (fun k : Finset.range M => arrayZ μ (numX models) M (k : ℕ)) μ
  exact h1.precomp Subtype.val_injective

/-- The second moment of one normalized numerator. -/
private theorem intArrayZ_sq_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (models : ℕ → DriftModel μ (Fin 6) (Fin 4))
    (hmeas : ∀ i p, Measurable ((models i).freq p))
    (hfreq : ∀ i p, ∀ᵐ ω ∂μ, (models i).freq p ω ∈ Set.Icc (0 : ℝ) 1)
    (hweights : ∀ i, (models i).weight = treeWeight) (M i : ℕ) :
    ∫ ω, (arrayZ μ (numX models) M i ω) ^ 2 ∂μ =
      variance (numX models i) μ / varianceSum μ (numX models) M := by
  change ∫ ω, (numX models i ω / Real.sqrt (varianceSum μ (numX models) M)) ^ 2 ∂μ = _
  simp only [div_pow]
  rw [integral_div, Real.sq_sqrt (varianceSum_nonneg μ (numX models) M),
    varianceNumX_eq_sq models hmeas hfreq hweights i]

/-- The row second moments tend to `1`. -/
private theorem tendsto_sumArrayZ_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (models : ℕ → DriftModel μ (Fin 6) (Fin 4))
    (hmeas : ∀ i p, Measurable ((models i).freq p))
    (hfreq : ∀ i p, ∀ᵐ ω ∂μ, (models i).freq p ω ∈ Set.Icc (0 : ℝ) 1)
    (hweights : ∀ i, (models i).weight = treeWeight)
    (hvarlim : Tendsto (varianceSum μ (numX models)) atTop atTop) :
    Tendsto (fun M => ∑ i ∈ Finset.range M, ∫ ω, (arrayZ μ (numX models) M i ω) ^ 2 ∂μ)
      atTop (𝓝 ((1 : ℝ) ^ 2)) := by
  have hsum : ∀ M, ∑ i ∈ Finset.range M, ∫ ω, (arrayZ μ (numX models) M i ω) ^ 2 ∂μ =
      varianceSum μ (numX models) M / varianceSum μ (numX models) M := by
    intro M
    simp only [intArrayZ_sq_eq models hmeas hfreq hweights, ← Finset.sum_div]
    rfl
  have hpos : ∀ᶠ M in atTop, 0 < varianceSum μ (numX models) M :=
    hvarlim.eventually (eventually_gt_atTop 0)
  have heq : (fun _ : ℕ => (1 : ℝ) ^ 2) =ᶠ[atTop]
      fun M => ∑ i ∈ Finset.range M, ∫ ω, (arrayZ μ (numX models) M i ω) ^ 2 ∂μ := by
    filter_upwards [hpos] with M hM
    simp only [hsum M, div_self (ne_of_gt hM), one_pow]
  exact Tendsto.congr' heq tendsto_const_nhds

/-- The array satisfies the Lindeberg condition: the truncation is eventually vacuous. -/
private theorem lindebergArrayZ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (models : ℕ → DriftModel μ (Fin 6) (Fin 4))
    (hfreq : ∀ i p, ∀ᵐ ω ∂μ, (models i).freq p ω ∈ Set.Icc (0 : ℝ) 1)
    (hvarlim : Tendsto (varianceSum μ (numX models)) atTop atTop) :
    LindebergConditionTriangular (arrayZ μ (numX models)) μ := by
  intro ε hε
  have hev_gt : ∀ᶠ M in atTop, (1 / ε) ^ 2 < varianceSum μ (numX models) M :=
    hvarlim.eventually (eventually_gt_atTop _)
  have hev0 : (fun M => ∑ i ∈ Finset.range M, ∫ ω, (arrayZ μ (numX models) M i ω) ^ 2 *
      Set.indicator {ω' | ε < |arrayZ μ (numX models) M i ω'|} 1 ω ∂μ) =ᶠ[atTop]
      fun _ => 0 := by
    filter_upwards [hev_gt] with M hM
    refine Finset.sum_eq_zero fun i hi => ?_
    have hv : 0 < varianceSum μ (numX models) M := lt_of_le_of_lt (sq_nonneg _) hM
    have hsqrt_pos : 0 < Real.sqrt (varianceSum μ (numX models) M) :=
      Real.sqrt_pos.mpr hv
    have hlt : 1 / Real.sqrt (varianceSum μ (numX models) M) < ε := by
      have h1 : 1 / ε < Real.sqrt (varianceSum μ (numX models) M) :=
        Real.lt_sqrt_of_sq_lt hM
      have h2 : 1 < ε * Real.sqrt (varianceSum μ (numX models) M) :=
        (div_lt_iff₀' hε).mp h1
      exact (div_lt_iff₀ hsqrt_pos).mpr h2
    have hae : ∀ᵐ ω ∂μ, (arrayZ μ (numX models) M i ω) ^ 2 *
        Set.indicator {ω' | ε < |arrayZ μ (numX models) M i ω'|} 1 ω = 0 := by
      filter_upwards [ae_absArrayZ models hfreq M i] with ω hω
      have hmem : ω ∉ {ω' | ε < |arrayZ μ (numX models) M i ω'|} := by
        simp only [Set.mem_ofPred_eq, not_lt]
        exact le_trans hω (le_of_lt hlt)
      simp [Set.indicator_of_notMem hmem]
    exact integral_eq_zero_of_ae hae
  exact Tendsto.congr' hev0.symm tendsto_const_nhds

/-- The normalized numerator sums converge in distribution to the standard normal. -/
private theorem num_tendstoInDistrib {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (models : ℕ → DriftModel μ (Fin 6) (Fin 4))
    (hmeas : ∀ i p, Measurable ((models i).freq p))
    (hfreq : ∀ i p, ∀ᵐ ω ∂μ, (models i).freq p ω ∈ Set.Icc (0 : ℝ) 1)
    (hweights : ∀ i, (models i).weight = treeWeight)
    (hind : iIndepFun (fun i ω p => (models i).freq p ω) μ)
    (hvarlim : Tendsto (varianceSum μ (numX models)) atTop atTop) :
    TendstoInDistribution (fun M ω => ∑ i ∈ Finset.range M, arrayZ μ (numX models) M i ω)
      atTop (fun z : ℝ => z) (fun _ => μ) (gaussianReal 0 1) := by
  have hSmeas : ∀ M, AEMeasurable
      (fun ω => ∑ i ∈ Finset.range M, arrayZ μ (numX models) M i ω) μ :=
    fun M => (Finset.measurable_sum _ fun i _ => measArrayZ models hmeas M i).aemeasurable
  have hzmeas : AEMeasurable (fun z : ℝ => z) (gaussianReal 0 1) :=
    measurable_id.aemeasurable
  have hCLT := lindeberg_feller_clt_triangular (arrayZ μ (numX models))
    (indepArrayZ models hind) (fun M i _ => measArrayZ models hmeas M i)
    (fun M i _ => meanArrayZ models hweights M i)
    (fun M i _ => intArrayZ_sq models hmeas hfreq M i)
    1 one_pos (tendsto_sumArrayZ_sq models hmeas hfreq hweights hvarlim)
    (lindebergArrayZ models hfreq hvarlim)
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hSmeas hzmeas]
  intro f
  have hmap : ∀ M, (∫ ω, f ((fun M ω =>
      ∑ i ∈ Finset.range M, arrayZ μ (numX models) M i ω) M ω) ∂μ) =
      ∫ x, f x ∂(Measure.map (fun ω => ∑ i ∈ Finset.range M, arrayZ μ (numX models) M i ω) μ) :=
    fun M => (integral_map (hSmeas M) f.continuous.aestronglyMeasurable).symm
  have hgauss : gaussianReal 0 1 = gaussianReal 0 ⟨(1 : ℝ) ^ 2, sq_nonneg (1 : ℝ)⟩ := by
    have h1 : (1 : NNReal) = ⟨(1 : ℝ) ^ 2, sq_nonneg (1 : ℝ)⟩ := Subtype.ext (one_pow 2).symm
    rw [h1]
  have h := hCLT f
  simp only [← hmap] at h
  rw [← hgauss] at h
  exact h

/-- The normalized denominator process `(∑ Yᵢ)/(γM)`. -/
private noncomputable def denomT {Ω : Type*} (Y : ℕ → Ω → ℝ)
    (γ : ℝ) (M : ℕ) : Ω → ℝ :=
  fun ω => (∑ i ∈ Finset.range M, Y i ω) / (γ * M)

private theorem measDenomT {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (models : ℕ → DriftModel μ (Fin 6) (Fin 4))
    (hmeas : ∀ i p, Measurable ((models i).freq p)) (γ : ℝ) (M : ℕ) :
    Measurable (denomT (denY models) γ M) :=
  (Finset.measurable_sum _ fun i _ => measDenY models hmeas i).div_const _

/-- The per-site denominator bounds hold jointly over each range. -/
private theorem ae_rangeDenY {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (models : ℕ → DriftModel μ (Fin 6) (Fin 4))
    (hfreq : ∀ i p, ∀ᵐ ω ∂μ, (models i).freq p ω ∈ Set.Icc (0 : ℝ) 1) (M : ℕ) :
    ∀ᵐ ω ∂μ, ∀ i ∈ Finset.range M, 0 ≤ denY models i ω ∧ denY models i ω ≤ 1 := by
  simp only [← Finset.mem_coe]
  rw [(Finset.range M).finite_toSet.eventually_all]
  intro i _
  exact (ae_bounds models hfreq i).mono fun ω hω => ⟨hω.2.1, hω.2.2.1⟩

/-- The normalized denominator is bounded by `1/γ` almost surely. -/
private theorem ae_absDenomT {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (models : ℕ → DriftModel μ (Fin 6) (Fin 4))
    (hfreq : ∀ i p, ∀ᵐ ω ∂μ, (models i).freq p ω ∈ Set.Icc (0 : ℝ) 1)
    {γ : ℝ} (hγ : 0 < γ) (M : ℕ) :
    ∀ᵐ ω ∂μ, ‖denomT (denY models) γ M ω‖ ≤ 1 / γ := by
  filter_upwards [ae_rangeDenY models hfreq M] with ω hω
  have hS0 : 0 ≤ ∑ i ∈ Finset.range M, denY models i ω :=
    Finset.sum_nonneg fun i hi => (hω i hi).1
  have hSM : ∑ i ∈ Finset.range M, denY models i ω ≤ (M : ℝ) := by
    calc ∑ i ∈ Finset.range M, denY models i ω
        ≤ ∑ i ∈ Finset.range M, 1 := Finset.sum_le_sum fun i hi => (hω i hi).2
      _ = (M : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hT0 : 0 ≤ denomT (denY models) γ M ω := by
    change 0 ≤ (∑ i ∈ Finset.range M, denY models i ω) / (γ * M)
    by_cases hM : M = 0
    · subst hM
      simp
    · exact div_nonneg hS0 (le_of_lt (mul_pos hγ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM))))
  rw [Real.norm_eq_abs, abs_of_nonneg hT0]
  change (∑ i ∈ Finset.range M, denY models i ω) / (γ * M) ≤ 1 / γ
  by_cases hM : M = 0
  · subst hM
    simp only [Finset.sum_range_zero, Nat.cast_zero, mul_zero, zero_div]
    exact div_nonneg zero_le_one hγ.le
  · have hMpos : 0 < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
    have hγM : 0 < γ * M := mul_pos hγ hMpos
    rw [div_le_div_iff₀ hγM hγ]
    have hle : (∑ i ∈ Finset.range M, denY models i ω) * γ ≤ (M : ℝ) * γ :=
      mul_le_mul_of_nonneg_right hSM hγ.le
    linarith

private theorem memLpDenomT {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (models : ℕ → DriftModel μ (Fin 6) (Fin 4))
    (hmeas : ∀ i p, Measurable ((models i).freq p))
    (hfreq : ∀ i p, ∀ᵐ ω ∂μ, (models i).freq p ω ∈ Set.Icc (0 : ℝ) 1)
    {γ : ℝ} (hγ : 0 < γ) (M : ℕ) :
    MemLp (denomT (denY models) γ M) 2 μ :=
  MemLp.of_bound (measDenomT models hmeas γ M).aestronglyMeasurable (1 / γ)
    (ae_absDenomT models hfreq hγ M)

/-- The mean of the normalized denominator. -/
private theorem meanDenomT {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (models : ℕ → DriftModel μ (Fin 6) (Fin 4))
    (hmeas : ∀ i p, Measurable ((models i).freq p))
    (hfreq : ∀ i p, ∀ᵐ ω ∂μ, (models i).freq p ω ∈ Set.Icc (0 : ℝ) 1)
    (γ : ℝ) (M : ℕ) :
    ∫ ω, denomT (denY models) γ M ω ∂μ =
      (∑ i ∈ Finset.range M, ∫ ω, denY models i ω ∂μ) / (γ * M) := by
  change ∫ ω, (∑ i ∈ Finset.range M, denY models i ω) / (γ * M) ∂μ = _
  rw [integral_div, integral_finsetSum _ (fun i _ => intDenY models hmeas hfreq i)]

/-- The variance of the normalized denominator. -/
private theorem varDenomT {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (models : ℕ → DriftModel μ (Fin 6) (Fin 4))
    (hmeas : ∀ i p, Measurable ((models i).freq p))
    (hfreq : ∀ i p, ∀ᵐ ω ∂μ, (models i).freq p ω ∈ Set.Icc (0 : ℝ) 1)
    (hind : iIndepFun (fun i ω p => (models i).freq p ω) μ) (γ : ℝ) (M : ℕ) :
    variance (denomT (denY models) γ M) μ =
      (∑ i ∈ Finset.range M, variance (denY models i) μ) / (γ * M) ^ 2 := by
  have hTeq : denomT (denY models) γ M =
      fun ω => (γ * M)⁻¹ * (∑ i ∈ Finset.range M, denY models i ω) := by
    funext ω
    change (∑ i ∈ Finset.range M, denY models i ω) / (γ * M) = _
    rw [div_eq_mul_inv, mul_comm]
  have hFS : (fun ω => ∑ i ∈ Finset.range M, denY models i ω) =
      ∑ i ∈ Finset.range M, denY models i := by
    funext ω
    simp [Finset.sum_apply]
  have hvar : variance (fun ω => ∑ i ∈ Finset.range M, denY models i ω) μ =
      ∑ i ∈ Finset.range M, variance (denY models i) μ := by
    rw [hFS]
    have hpair : Set.Pairwise ↑(Finset.range M)
        (fun i j => (denY models i) ⟂ᵢ[μ] (denY models j)) :=
      fun i _ j _ hij => (indepDenY models hind).indepFun hij
    have hmem : ∀ i ∈ Finset.range M, MemLp (denY models i) 2 μ :=
      fun i _ => memLpDenY models hmeas hfreq i
    exact IndepFun.variance_sum hmem hpair
  rw [hTeq, variance_const_mul, hvar, inv_pow, div_eq_inv_mul, mul_comm]

/-- The mean of the normalized denominator tends to `1`. -/
private theorem tendsto_meanDenomT {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (models : ℕ → DriftModel μ (Fin 6) (Fin 4))
    (hmeas : ∀ i p, Measurable ((models i).freq p))
    (hfreq : ∀ i p, ∀ᵐ ω ∂μ, (models i).freq p ω ∈ Set.Icc (0 : ℝ) 1)
    {γ : ℝ} (hγ : 0 < γ)
    (hmeanlim : Tendsto (fun M => (∑ i ∈ Finset.range M, ∫ ω, denY models i ω ∂μ) / (M : ℝ))
      atTop (𝓝 γ)) :
    Tendsto (fun M => ∫ ω, denomT (denY models) γ M ω ∂μ) atTop (𝓝 1) := by
  have heq : (fun M => ((∑ i ∈ Finset.range M, ∫ ω, denY models i ω ∂μ) / (M : ℝ)) / γ) =ᶠ[atTop]
      fun M => ∫ ω, denomT (denY models) γ M ω ∂μ := by
    filter_upwards with M
    rw [meanDenomT models hmeas hfreq γ M, div_div, mul_comm (M : ℝ) γ]
  have hlim := hmeanlim.div_const γ
  rw [div_self hγ.ne'] at hlim
  exact Tendsto.congr' heq hlim

/-- The variance of the normalized denominator tends to `0`. -/
private theorem tendsto_varDenomT {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (models : ℕ → DriftModel μ (Fin 6) (Fin 4))
    (hmeas : ∀ i p, Measurable ((models i).freq p))
    (hfreq : ∀ i p, ∀ᵐ ω ∂μ, (models i).freq p ω ∈ Set.Icc (0 : ℝ) 1)
    (hind : iIndepFun (fun i ω p => (models i).freq p ω) μ) (γ : ℝ)
    (hvarlim0 : Tendsto
      (fun M => (∑ i ∈ Finset.range M, variance (denY models i) μ) / (M : ℝ) ^ 2)
      atTop (𝓝 0)) :
    Tendsto (fun M => variance (denomT (denY models) γ M) μ) atTop (𝓝 0) := by
  have heq : (fun M => ((∑ i ∈ Finset.range M, variance (denY models i) μ) / (M : ℝ) ^ 2) /
      γ ^ 2) =ᶠ[atTop] fun M => variance (denomT (denY models) γ M) μ := by
    filter_upwards with M
    rw [varDenomT models hmeas hfreq hind γ M, div_div, mul_pow,
      mul_comm ((M : ℝ) ^ 2) (γ ^ 2)]
  have hlim := hvarlim0.div_const (γ ^ 2)
  rw [zero_div] at hlim
  exact Tendsto.congr' heq hlim

/-- The normalized denominator tends to `1` in probability, by Chebyshev's inequality. -/
private theorem tendstoInMeasure_denomT {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (models : ℕ → DriftModel μ (Fin 6) (Fin 4))
    (hmeas : ∀ i p, Measurable ((models i).freq p))
    (hfreq : ∀ i p, ∀ᵐ ω ∂μ, (models i).freq p ω ∈ Set.Icc (0 : ℝ) 1)
    (hind : iIndepFun (fun i ω p => (models i).freq p ω) μ)
    {γ : ℝ} (hγ : 0 < γ)
    (hmeanlim : Tendsto (fun M => (∑ i ∈ Finset.range M, ∫ ω, denY models i ω ∂μ) / (M : ℝ))
      atTop (𝓝 γ))
    (hvarlim0 : Tendsto
      (fun M => (∑ i ∈ Finset.range M, variance (denY models i) μ) / (M : ℝ) ^ 2)
      atTop (𝓝 0)) :
    TendstoInMeasure μ (denomT (denY models) γ) atTop (fun _ => 1) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hET := tendsto_meanDenomT models hmeas hfreq hγ hmeanlim
  have hVT := tendsto_varDenomT models hmeas hfreq hind γ hvarlim0
  have hCheb : ∀ M, μ {ω | ε / 2 ≤
      |denomT (denY models) γ M ω - ∫ ω', denomT (denY models) γ M ω' ∂μ|} ≤
      ENNReal.ofReal (variance (denomT (denY models) γ M) μ / (ε / 2) ^ 2) :=
    fun M => meas_ge_le_variance_div_sq (memLpDenomT models hmeas hfreq hγ M) (half_pos hε)
  have hV0 : Tendsto (fun M => variance (denomT (denY models) γ M) μ / (ε / 2) ^ 2)
      atTop (𝓝 0) := by
    have h := hVT.div_const ((ε / 2) ^ 2)
    simpa using h
  have hOfReal : Tendsto
      (fun M => ENNReal.ofReal (variance (denomT (denY models) γ M) μ / (ε / 2) ^ 2))
      atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal hV0
    simpa using h
  have hEv : ∀ᶠ M in atTop, μ {ω | ε ≤ ‖denomT (denY models) γ M ω - 1‖} ≤
      ENNReal.ofReal (variance (denomT (denY models) γ M) μ / (ε / 2) ^ 2) := by
    have hE : ∀ᶠ M in atTop, |∫ ω, denomT (denY models) γ M ω ∂μ - 1| < ε / 2 := by
      have hmem := hET.eventually (Ioo_mem_nhds (show (1 : ℝ) - ε / 2 < 1 by linarith)
        (show (1 : ℝ) < 1 + ε / 2 by linarith))
      filter_upwards [hmem] with M hM
      have hM' := Set.mem_Ioo.mp hM
      rw [abs_sub_lt_iff]
      constructor <;> linarith
    filter_upwards [hE] with M hM
    calc μ {ω | ε ≤ ‖denomT (denY models) γ M ω - 1‖}
        ≤ μ {ω | ε / 2 ≤
          |denomT (denY models) γ M ω - ∫ ω', denomT (denY models) γ M ω' ∂μ|} := by
          apply measure_mono
          intro ω hω
          simp only [Set.mem_ofPred_eq] at hω ⊢
          rw [Real.norm_eq_abs] at hω
          have htri : |denomT (denY models) γ M ω - 1| -
              |∫ ω', denomT (denY models) γ M ω' ∂μ - 1| ≤
              |denomT (denY models) γ M ω - ∫ ω', denomT (denY models) γ M ω' ∂μ| := by
            have h := abs_sub_abs_le_abs_sub (denomT (denY models) γ M ω - 1)
              (∫ ω', denomT (denY models) γ M ω' ∂μ - 1)
            have heq : (denomT (denY models) γ M ω - 1) -
                (∫ ω', denomT (denY models) γ M ω' ∂μ - 1) =
                denomT (denY models) γ M ω - ∫ ω', denomT (denY models) γ M ω' ∂μ := by
              ring
            rw [heq] at h
            exact h
          linarith [hω, hM, htri]
      _ ≤ ENNReal.ofReal _ := hCheb M
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hOfReal
    (Eventually.of_forall fun M => zero_le) hEv

/-- Under the conditions, the scaled D-statistic converges to the standard normal. -/
private theorem slutsky_asm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (models : ℕ → DriftModel μ (Fin 6) (Fin 4))
    (hmeas : ∀ i p, Measurable ((models i).freq p))
    (hfreq : ∀ i p, ∀ᵐ ω ∂μ, (models i).freq p ω ∈ Set.Icc (0 : ℝ) 1)
    (hweights : ∀ i, (models i).weight = treeWeight)
    (hind : iIndepFun (fun i ω p => (models i).freq p ω) μ)
    {γ : ℝ} (hcond : CLTConditions μ (numX models) (denY models) γ) :
    StandardNormalLimit μ (numX models) (denY models) γ := by
  obtain ⟨hvarlim, hγpos, hmeanlim, hvarlim0⟩ := hcond
  have hS := num_tendstoInDistrib models hmeas hfreq hweights hind hvarlim
  have hT := tendstoInMeasure_denomT models hmeas hfreq hind hγpos hmeanlim hvarlim0
  have hSlut := TendstoInDistribution.div_of_tendstoInMeasure_const (c := 1) one_ne_zero hS hT
    (fun M => (measDenomT models hmeas γ M).aemeasurable)
  change TendstoInDistribution
    (fun (M : ℕ) ω => (γ * (M : ℝ) / Real.sqrt (varianceSum μ (numX models) M)) *
      dStatistic (numX models) (denY models) M ω)
    atTop (fun z : ℝ => z) (fun _ => μ) (gaussianReal 0 1)
  refine TendstoInDistribution.congr ?_ ?_ hSlut
  · intro M
    have hS_eq : ∀ ω, (∑ i ∈ Finset.range M, arrayZ μ (numX models) M i ω) =
        (∑ i ∈ Finset.range M, numX models i ω) /
          Real.sqrt (varianceSum μ (numX models) M) := by
      intro ω
      change (∑ i ∈ Finset.range M, numX models i ω /
        Real.sqrt (varianceSum μ (numX models) M)) = _
      rw [← Finset.sum_div]
    apply ae_of_all
    intro ω
    change (∑ i ∈ Finset.range M, arrayZ μ (numX models) M i ω) /
        denomT (denY models) γ M ω =
        (γ * M / Real.sqrt (varianceSum μ (numX models) M)) *
          dStatistic (numX models) (denY models) M ω
    rw [hS_eq ω]
    change ((∑ i ∈ Finset.range M, numX models i ω) /
        Real.sqrt (varianceSum μ (numX models) M)) /
        ((∑ i ∈ Finset.range M, denY models i ω) / (γ * M)) = _
    unfold dStatistic
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ring
  · apply ae_of_all
    intro ω
    exact div_one _

/-- The D-statistic takes values in `[-1,1]` almost surely. -/
private theorem ae_dStatistic_mem {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (models : ℕ → DriftModel μ (Fin 6) (Fin 4))
    (hfreq : ∀ i p, ∀ᵐ ω ∂μ, (models i).freq p ω ∈ Set.Icc (0 : ℝ) 1) (M : ℕ) :
    ∀ᵐ ω ∂μ, dStatistic (numX models) (denY models) M ω ∈ Set.Icc (-1 : ℝ) 1 := by
  have hae : ∀ᵐ ω ∂μ, ∀ i ∈ Finset.range M,
      |numX models i ω| ≤ denY models i ω ∧ 0 ≤ denY models i ω := by
    simp only [← Finset.mem_coe]
    rw [(Finset.range M).finite_toSet.eventually_all]
    intro i _
    exact (ae_bounds models hfreq i).mono fun ω hω => ⟨hω.2.2.2, hω.2.1⟩
  filter_upwards [hae] with ω hω
  have habs : |∑ i ∈ Finset.range M, numX models i ω| ≤
      ∑ i ∈ Finset.range M, denY models i ω := calc
    |∑ i ∈ Finset.range M, numX models i ω| ≤ ∑ i ∈ Finset.range M, |numX models i ω| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range M, denY models i ω :=
      Finset.sum_le_sum fun i hi => (hω i hi).1
  have hnonneg : 0 ≤ ∑ i ∈ Finset.range M, denY models i ω :=
    Finset.sum_nonneg fun i hi => (hω i hi).2
  change (∑ i ∈ Finset.range M, numX models i ω) /
      (∑ i ∈ Finset.range M, denY models i ω) ∈ Set.Icc (-1 : ℝ) 1
  rw [Set.mem_Icc]
  by_cases h0 : ∑ i ∈ Finset.range M, denY models i ω = 0
  · rw [h0] at habs
    have h1 : ∑ i ∈ Finset.range M, numX models i ω ≤ 0 :=
      le_trans (le_abs_self _) habs
    have h2 : 0 ≤ ∑ i ∈ Finset.range M, numX models i ω := by
      have h := neg_le_of_abs_le habs
      simpa using h
    have hX0 : ∑ i ∈ Finset.range M, numX models i ω = 0 := le_antisymm h1 h2
    rw [hX0, h0, zero_div]
    norm_num
  · have hpos : 0 < ∑ i ∈ Finset.range M, denY models i ω :=
      lt_of_le_of_ne hnonneg (Ne.symm h0)
    constructor
    · rw [le_div_iff₀ hpos]
      have h := neg_le_of_abs_le habs
      linarith
    · rw [div_le_iff₀ hpos]
      have h := le_trans (le_abs_self _) habs
      linarith

/-- Under i.i.d. sites with positive numerator variance, the conditions hold. -/
private theorem iid_conds {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (models : ℕ → DriftModel μ (Fin 6) (Fin 4))
    (hmeas : ∀ i p, Measurable ((models i).freq p))
    (hfreq : ∀ i p, ∀ᵐ ω ∂μ, (models i).freq p ω ∈ Set.Icc (0 : ℝ) 1)
    (hweights : ∀ i, (models i).weight = treeWeight)
    (hind : iIndepFun (fun i ω p => (models i).freq p ω) μ)
    (hid : ∀ i, IdentDistrib (fun ω => (numX models i ω, denY models i ω))
      (fun ω => (numX models 0 ω, denY models 0 ω)) μ μ)
    (hVar : 0 < variance (numX models 0) μ) :
    CLTConditions μ (numX models) (denY models) (∫ ω, denY models 0 ω ∂μ) ∧
      StandardNormalLimit μ (numX models) (denY models) (∫ ω, denY models 0 ω ∂μ) := by
  have hXint : ∀ i, ∫ ω, numX models i ω ∂μ = ∫ ω, numX models 0 ω ∂μ := fun i =>
    ((hid i).comp measurable_fst).integral_eq
  have hXvar : ∀ i, variance (numX models i) μ = variance (numX models 0) μ := fun i =>
    ((hid i).comp measurable_fst).variance_eq
  have hYint : ∀ i, ∫ ω, denY models i ω ∂μ = ∫ ω, denY models 0 ω ∂μ := fun i =>
    ((hid i).comp measurable_snd).integral_eq
  have hYvar : ∀ i, variance (denY models i) μ = variance (denY models 0) μ := fun i =>
    ((hid i).comp measurable_snd).variance_eq
  have hsumX : ∀ M, varianceSum μ (numX models) M =
      (M : ℝ) * variance (numX models 0) μ := by
    intro M
    unfold varianceSum
    simp only [hXvar, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h1 : Tendsto (varianceSum μ (numX models)) atTop atTop := by
    have h := tendsto_natCast_atTop_atTop (R := ℝ)
    have h2 := h.atTop_mul_const hVar
    exact Tendsto.congr' (Eventually.of_forall fun M => (hsumX M).symm) h2
  have hγ : 0 < ∫ ω, denY models 0 ω ∂μ := by
    have hvar_eq := varianceNumX_eq_sq models hmeas hfreq hweights 0
    have hle1 : ∫ ω, (numX models 0 ω) ^ 2 ∂μ ≤ ∫ ω, |numX models 0 ω| ∂μ := by
      refine integral_mono_ae (memLpNumX models hmeas hfreq 0).integrable_sq
        (intAbsNumX models hmeas hfreq 0) ?_
      filter_upwards [ae_normNumX models hfreq 0] with ω hω
      rw [Real.norm_eq_abs] at hω
      have hsq : |numX models 0 ω| ^ 2 = (numX models 0 ω) ^ 2 := sq_abs _
      nlinarith [hsq, hω, abs_nonneg (numX models 0 ω),
        mul_nonneg (sub_nonneg.mpr hω) (abs_nonneg (numX models 0 ω))]
    have hle2 : ∫ ω, |numX models 0 ω| ∂μ ≤ ∫ ω, denY models 0 ω ∂μ := by
      refine integral_mono_ae (intAbsNumX models hmeas hfreq 0) (intDenY models hmeas hfreq 0) ?_
      exact (ae_bounds models hfreq 0).mono fun ω hω => hω.2.2.2
    linarith [hVar, hvar_eq, hle1, hle2]
  have h2 : Tendsto (fun M => (∑ i ∈ Finset.range M, ∫ ω, denY models i ω ∂μ) / (M : ℝ))
      atTop (𝓝 (∫ ω, denY models 0 ω ∂μ)) := by
    have heq : (fun _ : ℕ => ∫ ω, denY models 0 ω ∂μ) =ᶠ[atTop]
        fun M => (∑ i ∈ Finset.range M, ∫ ω, denY models i ω ∂μ) / (M : ℝ) := by
      filter_upwards [eventually_ne_atTop 0] with M hM
      have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM
      simp only [hYint, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [mul_div_cancel_left₀ _ hM']
    exact Tendsto.congr' heq tendsto_const_nhds
  have h3 : Tendsto (fun M => (∑ i ∈ Finset.range M, variance (denY models i) μ) / (M : ℝ) ^ 2)
      atTop (𝓝 0) := by
    have heq : (fun M : ℕ => variance (denY models 0) μ / (M : ℝ)) =ᶠ[atTop]
        fun M => (∑ i ∈ Finset.range M, variance (denY models i) μ) / (M : ℝ) ^ 2 := by
      filter_upwards [eventually_ne_atTop 0] with M hM
      have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM
      simp only [hYvar, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [pow_two]
      field_simp
    exact Tendsto.congr' heq (tendsto_const_div_atTop_nhds_zero_nat _)
  exact ⟨⟨h1, hγ, h2, h3⟩,
    slutsky_asm models hmeas hfreq hweights hind ⟨h1, hγ, h2, h3⟩⟩

/-- **Central limit theorem for the D-statistic over independent sites.**
Four populations follow the no-gene-flow tree `(((H₁,H₂),H₃),H₄)`.
The fixed path indicators `hweights` encode this topology; `hmartingale` requires
the frequency on each lineage to be a martingale for its site's filtration.
`DriftModel` supplies square-integrable root and edge increments and orthogonal
mixed second moments on distinct edges, as in the independent-branch drift model.
Frequencies (or unbiased estimates satisfying these same hypotheses) lie in `[0,1]`
almost surely. Explicit measurability and a probability measure ensure genuine
expectations and finite second moments, rather than totalized nonintegrable integrals.

For `X_i = (x₁ᵢ-x₂ᵢ)(x₃ᵢ-x₄ᵢ)` and
`Y_i = (x₁ᵢ+x₂ᵢ-2x₁ᵢx₂ᵢ)(x₃ᵢ+x₄ᵢ-2x₃ᵢx₄ᵢ)`, every `X_i` has mean zero,
`|X_i| ≤ 1`, `Y_i ≥ 0`, and `D_M ∈ [-1,1]` almost surely.
Under `CLTConditions`, `γ M / √v_M · D_M` converges in distribution to `N(0,1)`.
If the pairs `(X_i,Y_i)` are identically distributed and `Var(X₀) > 0`, site
independence gives the i.i.d. specialization: all three conditions hold with
`γ = E[Y₀] > 0`, and the same normal limit follows. No independence between
`X_i` and `Y_i` within one site is assumed. Zero denominators use the convention
in `dStatistic`; positivity of the limiting denominator suffices for Slutsky.

The tree numerator prerequisite is
`DriftModel.integral_sampleExpect_abba_eq_baba`; the asymptotic prerequisites are
`ProbabilityTheory.lindeberg_feller_clt_triangular` and
`MeasureTheory.TendstoInDistribution.div_of_tendstoInMeasure_const`.

Source: S. Soraggi, C. Wiuf and A. Albrechtsen, "Powerful Inference with the
D-Statistic on Low-Coverage Whole-Genome Data", G3: Genes, Genomes, Genetics (2018),
Appendix 1, Theorem 1, equation (8), conditions (9)–(11), and Theorem 5,
https://doi.org/10.1534/g3.117.300192. -/
public theorem dStatistic_central_limit
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (models : ℕ → DriftModel μ (Fin 6) (Fin 4)) (ℱ : ℕ → Filtration ℕ mΩ)
    (hweights : ∀ i, (models i).weight = treeWeight)
    (hmartingale : ∀ i p, Martingale (lineageFrequency (models i) p) (ℱ i) μ)
    (hmeas : ∀ i p, Measurable ((models i).freq p))
    (hfreq : ∀ i p, ∀ᵐ ω ∂μ, (models i).freq p ω ∈ Set.Icc (0 : ℝ) 1)
    (hind : iIndepFun (fun i ω p => (models i).freq p ω) μ) :
    let X : ℕ → Ω → ℝ := fun i ω => siteX (fun p => (models i).freq p ω)
    let Y : ℕ → Ω → ℝ := fun i ω => siteY (fun p => (models i).freq p ω)
    (∀ i, ∫ ω, X i ω ∂μ = 0) ∧
    (∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ 1 ∧ 0 ≤ Y i ω) ∧
    (∀ M, ∀ᵐ ω ∂μ, dStatistic X Y M ω ∈ Set.Icc (-1 : ℝ) 1) ∧
    (∀ γ : ℝ, CLTConditions μ X Y γ → StandardNormalLimit μ X Y γ) ∧
    ((∀ i, IdentDistrib (fun ω => (X i ω, Y i ω))
        (fun ω => (X 0 ω, Y 0 ω)) μ μ) →
      0 < variance (X 0) μ →
      CLTConditions μ X Y (∫ ω, Y 0 ω ∂μ) ∧
        StandardNormalLimit μ X Y (∫ ω, Y 0 ω ∂μ))
    := by
  have _hmart := hmartingale
  have h1 : ∀ i, ∫ ω, numX models i ω ∂μ = 0 :=
    fun i => meanNumX_zero μ models hweights i
  have h2 : ∀ i, ∀ᵐ ω ∂μ, |numX models i ω| ≤ 1 ∧ 0 ≤ denY models i ω :=
    fun i => (ae_bounds models hfreq i).mono fun ω hω => ⟨hω.1, hω.2.1⟩
  have h3 : ∀ M, ∀ᵐ ω ∂μ, dStatistic (numX models) (denY models) M ω ∈ Set.Icc (-1 : ℝ) 1 :=
    fun M => ae_dStatistic_mem models hfreq M
  have h4 : ∀ γ : ℝ, CLTConditions μ (numX models) (denY models) γ →
      StandardNormalLimit μ (numX models) (denY models) γ :=
    fun γ hγ => slutsky_asm models hmeas hfreq hweights hind hγ
  have h5 : (∀ i, IdentDistrib (fun ω => (numX models i ω, denY models i ω))
      (fun ω => (numX models 0 ω, denY models 0 ω)) μ μ) →
      0 < variance (numX models 0) μ →
      CLTConditions μ (numX models) (denY models) (∫ ω, denY models 0 ω ∂μ) ∧
        StandardNormalLimit μ (numX models) (denY models) (∫ ω, denY models 0 ω ∂μ) :=
    fun hid hVar => iid_conds models hmeas hfreq hweights hind hid hVar
  exact ⟨h1, h2, h3, h4, h5⟩

end WantedExt.Biology.DStatisticCLTWanted
