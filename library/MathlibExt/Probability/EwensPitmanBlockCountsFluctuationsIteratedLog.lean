/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.Instances.EReal.Lemmas
public import MathlibExt.Probability.EwensPitman
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import MathlibExt.Probability.Martingale.ConditionalVarianceCLT
import MathlibExt.Probability.MartingaleLpConvergence

/-!
# Gaussian fluctuations and iterated-logarithm law for Ewens–Pitman block counts

This file proves Theorems 2.1, 2.3, 2.4, 3.1, 3.3 and 3.4 of the reference below for the
Ewens–Pitman urn with `0 < α < 1` and `θ > -α`: the almost sure limits, the Gaussian
fluctuations and the laws of the iterated logarithm of the number `K_n` of blocks and of the
number `K_{r,n}` of blocks of size `r ≥ 1`, together with the moments of the `α`-diversity. The
urn, the law of its path, the `α`-diversity, the constants `p_α(r)` and the centering are in
`MathlibExt.Probability.EwensPitman`.

## Main results

* `WantedExt.Probability.EwensPitmanWanted.blockCounts_fluctuations_iteratedLog`: for
  `0 < α < 1` and `-α < θ`, the almost sure limits, the moments of the `α`-diversity, the central
  limit theorems and the laws of the iterated logarithm.

## Proof

* For real `s > -(1 + θ / α)` and `n ≥ 1`, the ratios `Γ(K_n + θ / α + s) / Γ(K_n + θ / α)`,
  divided by `Γ(n + θ + α s) / Γ(n + θ)` (extended to `n = 0` by their `n = 1` value), form a
  positive martingale. The case `s = 1` gives the limit of
  `K_n / n^α`, a negative `s` shows that the limit is positive, and `s = p ∈ ℕ`, where the
  martingale is bounded in `L²`, gives the moments.
* The centred counts are written with martingales whose increments are bounded by deterministic
  constants: the tails of `(K_n + θ / α) Γ(n + θ) / Γ(n + θ + α)` (for `n ≥ 1`, extended to
  `n = 0` by its `n = 1` value), and the partial sums of the martingale differences `eR` of
  `b_{r,n} K_{r,n} - A_{r,n}`. The ratio of the conditional variances to the absolute increments
  of a power of `n` converges to a positive random constant.
* The upper halves of the iterated-logarithm laws use exponential supermartingales, a maximal
  inequality on a geometric grid and the Borel–Cantelli lemma. The lower halves use a tilted
  lower bound for the conditional probability of a large block sum and a conditional
  Borel–Cantelli lemma.
* The central limit theorems follow from the martingale central limit theorem
  `MathlibExt.Probability.Martingale.tendstoInDistribution_martingale_condVar`, applied to block
  sums normalized by a quantity known at the start of the block, and Slutsky's theorem.
* The almost sure limit of `K_{r,n} / n^α` is proved by induction on `r`, from the upper half of
  the iterated-logarithm law.

Source: B. Bercu and S. Favaro, *A martingale approach to Gaussian fluctuations and laws of
iterated logarithm for Ewens–Pitman model*, Stochastic Process. Appl. 178 (2024), 104493
(numbered as in arXiv:2404.07694v2).
-/

@[expose] public section

namespace WantedExt.Probability.EwensPitmanWanted

open ProbabilityTheory.EwensPitman
open MeasureTheory ProbabilityTheory Filter Topology

section Engine

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {F : Filtration ℕ m0}
  {e u : ℕ → Ω → ℝ} {r : ℕ → ℝ}

/-- `Y` is bounded and measurable at time `k`. -/
private def Pred (F : Filtration ℕ m0) (k : ℕ) (Y : Ω → ℝ) : Prop :=
  StronglyMeasurable[F k] Y ∧ ∃ C, ∀ ω, |Y ω| ≤ C

private lemma Pred.mono {k l : ℕ} {Y : Ω → ℝ} (h : Pred F k Y) (hkl : k ≤ l) : Pred F l Y :=
  ⟨h.1.mono (F.mono hkl), h.2⟩

private lemma Pred.mul {k : ℕ} {Y Z : Ω → ℝ} (hY : Pred F k Y) (hZ : Pred F k Z) :
    Pred F k (fun ω ↦ Y ω * Z ω) := by
  obtain ⟨C, hC⟩ := hY.2
  obtain ⟨D, hD⟩ := hZ.2
  refine ⟨hY.1.mul hZ.1, C * D, fun ω ↦ ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hC ω) (hD ω) (abs_nonneg _) ((abs_nonneg _).trans (hC ω))

private lemma Pred.sub {k : ℕ} {Y Z : Ω → ℝ} (hY : Pred F k Y) (hZ : Pred F k Z) :
    Pred F k (fun ω ↦ Y ω - Z ω) := by
  obtain ⟨C, hC⟩ := hY.2
  obtain ⟨D, hD⟩ := hZ.2
  exact ⟨hY.1.sub hZ.1, C + D, fun ω ↦ (abs_sub _ _).trans (add_le_add (hC ω) (hD ω))⟩

private lemma Pred.const (k : ℕ) (c : ℝ) : Pred F k (fun _ ↦ c) :=
  ⟨stronglyMeasurable_const, |c|, fun _ ↦ le_rfl⟩

private lemma Pred.exp {k : ℕ} {Y : Ω → ℝ} (hY : Pred F k Y) :
    Pred F k (fun ω ↦ Real.exp (Y ω)) := by
  obtain ⟨C, hC⟩ := hY.2
  refine ⟨Real.continuous_exp.comp_stronglyMeasurable hY.1, Real.exp C, fun ω ↦ ?_⟩
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.2 ((le_abs_self _).trans (hC ω))

private lemma Pred.sum {k : ℕ} {s : Finset ℕ} {Y : ℕ → Ω → ℝ} (hY : ∀ i ∈ s, Pred F k (Y i)) :
    Pred F k (fun ω ↦ ∑ i ∈ s, Y i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Pred.const (F := F) k 0
  | insert a s ha ih =>
    have h1 := hY a (Finset.mem_insert_self _ _)
    have h2 := ih fun i hi ↦ hY i (Finset.mem_insert_of_mem hi)
    have h3 := h1.sub ((Pred.const k (-1)).mul h2)
    refine ⟨?_, ?_⟩
    · convert h3.1 using 2 with ω
      simp only [Finset.sum_insert ha]
      ring
    · obtain ⟨C, hC⟩ := h3.2
      refine ⟨C, fun ω ↦ ?_⟩
      convert hC ω using 2
      simp only [Finset.sum_insert ha]
      ring

private lemma Pred.indicator {k : ℕ} {Y : Ω → ℝ} {A : Set Ω} (hY : Pred F k Y)
    (hA : MeasurableSet[F k] A) : Pred F k (A.indicator Y) := by
  obtain ⟨C, hC⟩ := hY.2
  refine ⟨hY.1.indicator hA, C, fun ω ↦ ?_⟩
  by_cases h : ω ∈ A
  · simpa [h] using hC ω
  · simpa [h] using (abs_nonneg _).trans (hC ω)

private lemma Pred.integrable [IsProbabilityMeasure μ] {k : ℕ} {Y : Ω → ℝ} (hY : Pred F k Y) :
    Integrable Y μ := by
  obtain ⟨C, hC⟩ := hY.2
  exact Integrable.of_bound (hY.1.mono (F.le k)).aestronglyMeasurable C (ae_of_all _ hC)

/-- Bounded martingale differences `e k`, with conditional variances `u k` given the past and
deterministic bounds `r k`. -/
private structure Diffs (μ : Measure Ω) (F : Filtration ℕ m0) (e u : ℕ → Ω → ℝ) (r : ℕ → ℝ) :
    Prop where
  me : ∀ k, StronglyMeasurable[F (k + 1)] (e k)
  mu : ∀ k, StronglyMeasurable[F k] (u k)
  bd : ∀ k ω, |e k ω| ≤ r k
  u0 : ∀ k ω, 0 ≤ u k ω
  ub : ∀ k ω, u k ω ≤ r k ^ 2
  mean : ∀ k, μ[e k | F k] =ᵐ[μ] 0
  var : ∀ k, μ[fun ω ↦ e k ω ^ 2 | F k] =ᵐ[μ] u k

namespace Diffs

private lemma pe (D : Diffs μ F e u r) (k : ℕ) : Pred F (k + 1) (e k) := ⟨D.me k, r k, D.bd k⟩

private lemma pu (D : Diffs μ F e u r) (k : ℕ) : Pred F k (u k) :=
  ⟨D.mu k, r k ^ 2, fun ω ↦ by rw [abs_of_nonneg (D.u0 k ω)]; exact D.ub k ω⟩

private lemma neg (D : Diffs μ F e u r) : Diffs μ F (fun k ω ↦ -e k ω) u r where
  me k := (D.me k).neg
  mu := D.mu
  bd k ω := by simpa using D.bd k ω
  u0 := D.u0
  ub := D.ub
  mean k := by
    have h := condExp_neg (μ := μ) (m := F k) (e k)
    filter_upwards [h, D.mean k] with ω h1 h2
    have h3 : (-(μ[e k | F k])) ω = 0 := by simp [h2]
    exact h1.trans h3
  var k := by simpa using D.var k

private lemma cut [IsProbabilityMeasure μ] (D : Diffs μ F e u r) {A : ℕ → Set Ω}
    (hA : ∀ k, MeasurableSet[F k] (A k)) :
    Diffs μ F (fun k ↦ (A k).indicator (e k)) (fun k ↦ (A k).indicator (u k)) r where
  me k := (D.me k).indicator (F.mono (Nat.le_succ k) _ (hA k))
  mu k := (D.mu k).indicator (hA k)
  bd k ω := by
    by_cases h : ω ∈ A k
    · simpa [h] using D.bd k ω
    · simpa [h] using (abs_nonneg _).trans (D.bd k ω)
  u0 k ω := Set.indicator_nonneg (fun ω _ ↦ D.u0 k ω) ω
  ub k ω := by
    by_cases h : ω ∈ A k
    · simpa [h] using D.ub k ω
    · simpa [h] using sq_nonneg (r k)
  mean k := by
    have h := condExp_indicator (μ := μ) (m := F k) (D.pe k).integrable (hA k)
    filter_upwards [h, D.mean k] with ω h1 h2
    rw [h1]
    by_cases h : ω ∈ A k <;> simp [h, h2]
  var k := by
    have hi : Integrable (fun ω ↦ e k ω ^ 2) μ := by
      simpa [sq] using ((D.pe k).mul (D.pe k)).integrable
    have h := condExp_indicator (μ := μ) (m := F k) hi (hA k)
    have he : (fun ω ↦ (A k).indicator (e k) ω ^ 2) = (A k).indicator (fun ω ↦ e k ω ^ 2) := by
      funext ω
      by_cases h : ω ∈ A k <;> simp [h]
    rw [he]
    filter_upwards [h, D.var k] with ω h1 h2
    rw [h1]
    by_cases h : ω ∈ A k <;> simp [h, h2]

/-- Stop the differences at the deterministic time `n`. -/
private lemma restrict [IsProbabilityMeasure μ] (D : Diffs μ F e u r) (n : ℕ) :
    Diffs μ F (fun k ω ↦ if k < n then e k ω else 0) (fun k ω ↦ if k < n then u k ω else 0)
      (fun k ↦ if k < n then r k else 0) where
  me k := by
    by_cases h : k < n
    · simpa [h] using D.me k
    · simpa [h] using stronglyMeasurable_const
  mu k := by
    by_cases h : k < n
    · simpa [h] using D.mu k
    · simpa [h] using stronglyMeasurable_const
  bd k ω := by
    by_cases h : k < n
    · simpa [h] using D.bd k ω
    · simp [h]
  u0 k ω := by
    by_cases h : k < n
    · simpa [h] using D.u0 k ω
    · simp [h]
  ub k ω := by
    by_cases h : k < n
    · simpa [h] using D.ub k ω
    · simp [h]
  mean k := by
    by_cases h : k < n
    · simpa [h] using D.mean k
    · have h0 := condExp_zero (μ := μ) (m := F k) (E := ℝ)
      simp only [h, ite_false]
      exact h0.eventuallyEq
  var k := by
    by_cases h : k < n
    · simpa [h] using D.var k
    · simp only [h, ite_false]
      simp

private lemma integral_mul [IsProbabilityMeasure μ] (D : Diffs μ F e u r) {k : ℕ} {Y : Ω → ℝ}
    (hY : Pred F k Y) : ∫ ω, Y ω * e k ω ∂μ = 0 := by
  have hi : Integrable (fun ω ↦ Y ω * e k ω) μ :=
    ((hY.mono (Nat.le_succ k)).mul (D.pe k)).integrable
  have h := condExp_mul_of_stronglyMeasurable_left (μ := μ) hY.1 hi (D.pe k).integrable
  rw [← integral_condExp (F.le k)]
  have h0 : μ[fun ω ↦ Y ω * e k ω | F k] =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
    filter_upwards [h, D.mean k] with ω h1 h2
    refine h1.trans ?_
    simp [h2]
  rw [integral_congr_ae h0, integral_zero]

private lemma integral_mul_sq [IsProbabilityMeasure μ] (D : Diffs μ F e u r) {k : ℕ}
    {Y : Ω → ℝ} (hY : Pred F k Y) :
    ∫ ω, Y ω * e k ω ^ 2 ∂μ = ∫ ω, Y ω * u k ω ∂μ := by
  have h2 : Pred F (k + 1) (fun ω ↦ e k ω ^ 2) := by simpa [sq] using (D.pe k).mul (D.pe k)
  have hi : Integrable (fun ω ↦ Y ω * e k ω ^ 2) μ :=
    ((hY.mono (Nat.le_succ k)).mul h2).integrable
  have h := condExp_mul_of_stronglyMeasurable_left (μ := μ) hY.1 hi h2.integrable
  rw [← integral_condExp (F.le k)]
  refine integral_congr_ae ?_
  filter_upwards [h, D.var k] with ω h1 h2
  refine h1.trans ?_
  simp [h2]

end Diffs

private lemma exp_quad {y η : ℝ} (hy : |y| ≤ η) (hη : η ≤ 1) :
    1 + y + (1 - η) * y ^ 2 / 2 ≤ Real.exp y ∧ Real.exp y ≤ 1 + y + (1 + η) * y ^ 2 / 2 := by
  have h := Real.exp_bound (hy.trans hη) (n := 3) (by norm_num)
  have h1 : ∑ m ∈ Finset.range 3, y ^ m / (m.factorial : ℝ) = 1 + y + y ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [h1] at h
  have h2 : |y| ^ 3 * ((Nat.succ 3 : ℝ) / ((Nat.factorial 3 : ℕ) * (3 : ℕ) : ℝ)) ≤
      η * y ^ 2 / 2 := by
    have h3 : |y| ^ 3 ≤ η * y ^ 2 := by
      calc |y| ^ 3 = |y| * |y| ^ 2 := by ring
        _ = |y| * y ^ 2 := by rw [sq_abs]
        _ ≤ η * y ^ 2 := by gcongr
    have h4 : 0 ≤ |y| ^ 3 := by positivity
    norm_num [Nat.factorial]
    linarith
  have h5 := abs_le.1 (h.trans h2)
  constructor <;> nlinarith [h5.1, h5.2]

private lemma exp_small {y η : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ η ^ 2 / 2) (hη0 : 0 ≤ η)
    (hη : η ≤ 1 / 2) : Real.exp ((1 - 2 * η) * y) ≤ 1 + (1 - η) * y := by
  have h0 : 0 ≤ (1 - 2 * η) * y := mul_nonneg (by linarith) hy0
  have hyη : y ≤ η := by nlinarith
  have h1 : (1 - 2 * η) * y ≤ 1 := by nlinarith
  have h := Real.abs_exp_sub_one_sub_id_le (x := (1 - 2 * η) * y)
    (by rw [abs_of_nonneg h0]; exact h1)
  have h2 := (abs_le.1 h).2
  have h3 : ((1 - 2 * η) * y) ^ 2 ≤ η * y := by
    have h4 : (1 - 2 * η) * y ≤ η := by nlinarith
    have h5 : (1 - 2 * η) * y ≤ y := by nlinarith
    calc ((1 - 2 * η) * y) ^ 2 = ((1 - 2 * η) * y) * ((1 - 2 * η) * y) := by ring
      _ ≤ η * y := mul_le_mul h4 h5 h0 hη0
  linarith

namespace Diffs

private lemma step_up [IsProbabilityMeasure μ] (D : Diffs μ F e u r) {k : ℕ} {Y φ : Ω → ℝ}
    {l η : ℝ} (hY : Pred F k Y) (hY0 : ∀ ω, 0 ≤ Y ω) (hφ : Pred F k φ) (hl : |l| * r k ≤ η)
    (hη : η ≤ 1) (hu : ∀ ω, (1 + η) * l ^ 2 * u k ω / 2 ≤ φ ω) :
    ∫ ω, Y ω * Real.exp (l * e k ω - φ ω) ∂μ ≤ ∫ ω, Y ω ∂μ := by
  have hZ : Pred F k (fun ω ↦ Y ω * Real.exp (0 - φ ω)) :=
    hY.mul ((Pred.const k 0).sub hφ).exp
  have hZ' := hZ.mono (Nat.le_succ k)
  have he2 : Pred F (k + 1) (fun ω ↦ e k ω ^ 2) := by simpa [sq] using (D.pe k).mul (D.pe k)
  have i1 := (hZ'.mul (D.pe k)).integrable (μ := μ)
  have i2 := (hZ'.mul he2).integrable (μ := μ)
  have i3 := (hZ.mul (D.pu k)).integrable (μ := μ)
  have i4 : Integrable (fun ω ↦ Y ω * Real.exp (0 - φ ω) +
      l * (Y ω * Real.exp (0 - φ ω) * e k ω)) μ := hZ.integrable.add (i1.const_mul l)
  calc ∫ ω, Y ω * Real.exp (l * e k ω - φ ω) ∂μ
      ≤ ∫ ω, (Y ω * Real.exp (0 - φ ω) + l * (Y ω * Real.exp (0 - φ ω) * e k ω) +
          (1 + η) * l ^ 2 / 2 * (Y ω * Real.exp (0 - φ ω) * e k ω ^ 2)) ∂μ := by
        refine integral_mono ((hY.mono (Nat.le_succ k)).mul
          (((Pred.const _ l).mul (D.pe k)).sub (hφ.mono (Nat.le_succ k))).exp).integrable
          ((hZ.integrable.add (i1.const_mul l)).add (i2.const_mul _)) fun ω ↦ ?_
        have hb : |l * e k ω| ≤ η := by
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_left (D.bd k ω) (abs_nonneg _)).trans hl
        have h1 := (exp_quad hb hη).2
        have h2 : Real.exp (l * e k ω - φ ω) =
            Real.exp (0 - φ ω) * Real.exp (l * e k ω) := by
          rw [← Real.exp_add]; ring_nf
        have h3 : 0 ≤ Y ω * Real.exp (0 - φ ω) := mul_nonneg (hY0 ω) (Real.exp_pos _).le
        calc Y ω * Real.exp (l * e k ω - φ ω)
            = Y ω * Real.exp (0 - φ ω) * Real.exp (l * e k ω) := by rw [h2]; ring
          _ ≤ Y ω * Real.exp (0 - φ ω) *
              (1 + l * e k ω + (1 + η) * (l * e k ω) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left h1 h3
          _ = _ := by ring
    _ = ∫ ω, (Y ω * Real.exp (0 - φ ω) +
          (1 + η) * l ^ 2 / 2 * (Y ω * Real.exp (0 - φ ω) * u k ω)) ∂μ := by
        rw [integral_add i4 (i2.const_mul _),
          integral_add hZ.integrable (i1.const_mul l), integral_const_mul, integral_const_mul,
          D.integral_mul hZ, D.integral_mul_sq hZ,
          integral_add hZ.integrable (i3.const_mul _), integral_const_mul]
        ring
    _ ≤ ∫ ω, Y ω ∂μ := by
        refine integral_mono (hZ.integrable.add (i3.const_mul _)) hY.integrable fun ω ↦ ?_
        have h1 : 1 + (1 + η) * l ^ 2 * u k ω / 2 ≤ Real.exp (φ ω) :=
          (by linarith [Real.add_one_le_exp ((1 + η) * l ^ 2 * u k ω / 2)] :
            1 + (1 + η) * l ^ 2 * u k ω / 2 ≤ _).trans (Real.exp_le_exp.2 (hu ω))
        have h2 : Real.exp (0 - φ ω) * Real.exp (φ ω) = 1 := by
          rw [← Real.exp_add]; simp
        have h3 : 0 ≤ Y ω * Real.exp (0 - φ ω) := mul_nonneg (hY0 ω) (Real.exp_pos _).le
        calc Y ω * Real.exp (0 - φ ω) +
              (1 + η) * l ^ 2 / 2 * (Y ω * Real.exp (0 - φ ω) * u k ω)
            = Y ω * Real.exp (0 - φ ω) * (1 + (1 + η) * l ^ 2 * u k ω / 2) := by ring
          _ ≤ Y ω * Real.exp (0 - φ ω) * Real.exp (φ ω) := mul_le_mul_of_nonneg_left h1 h3
          _ = Y ω := by rw [mul_assoc, h2, mul_one]

private lemma step_low [IsProbabilityMeasure μ] (D : Diffs μ F e u r) {k : ℕ} {Y φ : Ω → ℝ}
    {l η : ℝ} (hY : Pred F k Y) (hY0 : ∀ ω, 0 ≤ Y ω) (hφ : Pred F k φ) (hl : |l| * r k ≤ η)
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2) (hu : ∀ ω, φ ω ≤ (1 - 2 * η) * l ^ 2 * u k ω / 2) :
    ∫ ω, Y ω ∂μ ≤ ∫ ω, Y ω * Real.exp (l * e k ω - φ ω) ∂μ := by
  have hZ : Pred F k (fun ω ↦ Y ω * Real.exp (0 - φ ω)) :=
    hY.mul ((Pred.const k 0).sub hφ).exp
  have hZ' := hZ.mono (Nat.le_succ k)
  have he2 : Pred F (k + 1) (fun ω ↦ e k ω ^ 2) := by simpa [sq] using (D.pe k).mul (D.pe k)
  have i1 := (hZ'.mul (D.pe k)).integrable (μ := μ)
  have i2 := (hZ'.mul he2).integrable (μ := μ)
  have i3 := (hZ.mul (D.pu k)).integrable (μ := μ)
  have i4 : Integrable (fun ω ↦ Y ω * Real.exp (0 - φ ω) +
      l * (Y ω * Real.exp (0 - φ ω) * e k ω)) μ := hZ.integrable.add (i1.const_mul l)
  calc ∫ ω, Y ω ∂μ ≤ ∫ ω, (Y ω * Real.exp (0 - φ ω) +
          (1 - η) * l ^ 2 / 2 * (Y ω * Real.exp (0 - φ ω) * u k ω)) ∂μ := by
        refine integral_mono hY.integrable (hZ.integrable.add (i3.const_mul _)) fun ω ↦ ?_
        have hr0 : 0 ≤ r k := (abs_nonneg _).trans (D.bd k ω)
        have h4 : l ^ 2 * u k ω / 2 ≤ η ^ 2 / 2 := by
          have h5 : l ^ 2 * u k ω ≤ (|l| * r k) ^ 2 := by
            rw [mul_pow, sq_abs]
            exact mul_le_mul_of_nonneg_left (D.ub k ω) (sq_nonneg _)
          have h6 : (|l| * r k) ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ (by positivity) hl 2
          linarith
        have h7 := exp_small (div_nonneg (mul_nonneg (sq_nonneg l) (D.u0 k ω)) zero_le_two)
          h4 hη0 hη
        have h1 : Real.exp (φ ω) ≤ 1 + (1 - η) * l ^ 2 * u k ω / 2 := by
          refine (Real.exp_le_exp.2 (hu ω)).trans ?_
          convert h7 using 1 <;> ring_nf
        have h2 : Real.exp (0 - φ ω) * Real.exp (φ ω) = 1 := by
          rw [← Real.exp_add]; simp
        have h3 : 0 ≤ Y ω * Real.exp (0 - φ ω) := mul_nonneg (hY0 ω) (Real.exp_pos _).le
        calc Y ω = Y ω * Real.exp (0 - φ ω) * Real.exp (φ ω) := by rw [mul_assoc, h2, mul_one]
          _ ≤ Y ω * Real.exp (0 - φ ω) * (1 + (1 - η) * l ^ 2 * u k ω / 2) :=
            mul_le_mul_of_nonneg_left h1 h3
          _ = _ := by ring
    _ = ∫ ω, (Y ω * Real.exp (0 - φ ω) + l * (Y ω * Real.exp (0 - φ ω) * e k ω) +
          (1 - η) * l ^ 2 / 2 * (Y ω * Real.exp (0 - φ ω) * e k ω ^ 2)) ∂μ := by
        rw [integral_add i4 (i2.const_mul _),
          integral_add hZ.integrable (i1.const_mul l), integral_const_mul, integral_const_mul,
          D.integral_mul hZ, D.integral_mul_sq hZ,
          integral_add hZ.integrable (i3.const_mul _), integral_const_mul]
        ring
    _ ≤ ∫ ω, Y ω * Real.exp (l * e k ω - φ ω) ∂μ := by
        refine integral_mono ((hZ.integrable.add (i1.const_mul l)).add (i2.const_mul _))
          ((hY.mono (Nat.le_succ k)).mul
          (((Pred.const _ l).mul (D.pe k)).sub (hφ.mono (Nat.le_succ k))).exp).integrable
          fun ω ↦ ?_
        have hb : |l * e k ω| ≤ η := by
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_left (D.bd k ω) (abs_nonneg _)).trans hl
        have h1 := (exp_quad hb (by linarith)).1
        have h2 : Real.exp (l * e k ω - φ ω) =
            Real.exp (0 - φ ω) * Real.exp (l * e k ω) := by
          rw [← Real.exp_add]; ring_nf
        have h3 : 0 ≤ Y ω * Real.exp (0 - φ ω) := mul_nonneg (hY0 ω) (Real.exp_pos _).le
        calc _ = Y ω * Real.exp (0 - φ ω) *
              (1 + l * e k ω + (1 - η) * (l * e k ω) ^ 2 / 2) := by ring
          _ ≤ Y ω * Real.exp (0 - φ ω) * Real.exp (l * e k ω) :=
            mul_le_mul_of_nonneg_left h1 h3
          _ = Y ω * Real.exp (l * e k ω - φ ω) := by rw [h2]; ring

private lemma pred_sum (D : Diffs μ F e u r) {φ : ℕ → Ω → ℝ} (hφ : ∀ k, Pred F k (φ k))
    (l : ℝ) (m n : ℕ) :
    Pred F n (fun ω ↦ ∑ k ∈ Finset.Ico m n, (l * e k ω - φ k ω)) :=
  Pred.sum fun k hk ↦ by
    have hkn := (Finset.mem_Ico.1 hk).2
    exact (((Pred.const _ l).mul (D.pe k)).mono hkn).sub ((hφ k).mono hkn.le)

private lemma chain_up [IsProbabilityMeasure μ] (D : Diffs μ F e u r) {m : ℕ} {Y : Ω → ℝ}
    {φ : ℕ → Ω → ℝ} {l η : ℝ} (hY : Pred F m Y) (hY0 : ∀ ω, 0 ≤ Y ω)
    (hφ : ∀ k, Pred F k (φ k)) (hη : η ≤ 1) {n : ℕ} (hmn : m ≤ n)
    (hl : ∀ k ∈ Finset.Ico m n, |l| * r k ≤ η)
    (hu : ∀ k ∈ Finset.Ico m n, ∀ ω, (1 + η) * l ^ 2 * u k ω / 2 ≤ φ k ω) :
    ∫ ω, Y ω * Real.exp (∑ k ∈ Finset.Ico m n, (l * e k ω - φ k ω)) ∂μ ≤ ∫ ω, Y ω ∂μ := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    have hs := Finset.mem_Ico.2 ⟨hmn, Nat.lt_succ_self n⟩
    have ih' := ih (fun k hk ↦ hl k (Finset.Ico_subset_Ico_right (Nat.le_succ n) hk))
      (fun k hk ↦ hu k (Finset.Ico_subset_Ico_right (Nat.le_succ n) hk))
    refine le_trans ?_ ih'
    have h := D.step_up (k := n) (l := l) (η := η) ((hY.mono hmn).mul (D.pred_sum hφ l m n).exp)
      (fun ω ↦ mul_nonneg (hY0 ω) (Real.exp_pos _).le) (hφ n) (hl n hs) hη (hu n hs)
    convert h using 3 with ω
    rw [Finset.sum_Ico_succ_top hmn, Real.exp_add]
    ring

private lemma chain_low [IsProbabilityMeasure μ] (D : Diffs μ F e u r) {m : ℕ} {Y : Ω → ℝ}
    {φ : ℕ → Ω → ℝ} {l η : ℝ} (hY : Pred F m Y) (hY0 : ∀ ω, 0 ≤ Y ω)
    (hφ : ∀ k, Pred F k (φ k)) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2) {n : ℕ} (hmn : m ≤ n)
    (hl : ∀ k ∈ Finset.Ico m n, |l| * r k ≤ η)
    (hu : ∀ k ∈ Finset.Ico m n, ∀ ω, φ k ω ≤ (1 - 2 * η) * l ^ 2 * u k ω / 2) :
    ∫ ω, Y ω ∂μ ≤ ∫ ω, Y ω * Real.exp (∑ k ∈ Finset.Ico m n, (l * e k ω - φ k ω)) ∂μ := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    have hs := Finset.mem_Ico.2 ⟨hmn, Nat.lt_succ_self n⟩
    have ih' := ih (fun k hk ↦ hl k (Finset.Ico_subset_Ico_right (Nat.le_succ n) hk))
      (fun k hk ↦ hu k (Finset.Ico_subset_Ico_right (Nat.le_succ n) hk))
    refine ih'.trans ?_
    have h := D.step_low (k := n) (l := l) (η := η) ((hY.mono hmn).mul (D.pred_sum hφ l m n).exp)
      (fun ω ↦ mul_nonneg (hY0 ω) (Real.exp_pos _).le) (hφ n) (hl n hs) hη0 hη (hu n hs)
    convert h using 3 with ω
    rw [Finset.sum_Ico_succ_top hmn, Real.exp_add]
    ring

private lemma ville [IsProbabilityMeasure μ] (D : Diffs μ F e u r) {m n : ℕ} (hmn : m ≤ n)
    {φ : ℕ → Ω → ℝ} {l η : ℝ} (hφ : ∀ k, Pred F k (φ k)) (hη : η ≤ 1)
    (hl : ∀ k ∈ Finset.Ico m n, |l| * r k ≤ η)
    (hu : ∀ k ∈ Finset.Ico m n, ∀ ω, (1 + η) * l ^ 2 * u k ω / 2 ≤ φ k ω) (x : ℝ) :
    μ.real {ω | ∃ j ∈ Finset.Icc m n, x ≤ ∑ k ∈ Finset.Ico m j, (l * e k ω - φ k ω)} ≤
      Real.exp (-x) := by
  classical
  set S : ℕ → Ω → ℝ := fun j ω ↦ ∑ k ∈ Finset.Ico m j, (l * e k ω - φ k ω) with hS
  set A : ℕ → Set Ω := fun k ↦ ⋂ i ∈ Finset.Icc m k, {ω | S i ω < x} with hA
  have hAm : ∀ k, MeasurableSet[F k] (A k) := by
    intro k
    refine Finset.measurableSet_biInter _ fun i hi ↦ ?_
    have h1 := ((D.pred_sum hφ l m i).mono (Finset.mem_Icc.1 hi).2).1
    exact @measurableSet_lt _ _ _ _ _ (F k) _ _ _ _ _ h1.measurable measurable_const
  have hAiff : ∀ k ω, ω ∈ A k ↔ ∀ i, m ≤ i → i ≤ k → S i ω < x := by
    intro k ω
    simp only [hA, Set.mem_iInter, Finset.mem_Icc, Set.mem_ofPred_eq, and_imp]
  have D' := D.cut hAm
  have hφ' : ∀ k, Pred F k ((A k).indicator (φ k)) := fun k ↦ (hφ k).indicator (hAm k)
  have h1 := D'.chain_up (Y := fun _ ↦ 1) (Pred.const m 1) (fun _ ↦ zero_le_one) hφ' hη hmn hl
    (fun k hk ω ↦ by
      by_cases h : ω ∈ A k
      · simpa [h] using hu k hk ω
      · simp [h])
  set S' : ℕ → Ω → ℝ := fun j ω ↦
    ∑ k ∈ Finset.Ico m j, (l * (A k).indicator (e k) ω - (A k).indicator (φ k) ω) with hS'
  have h2 : ∀ j, m ≤ j → ∀ ω, (ω ∈ A j ∧ S' j ω = S j ω) ∨
      (x ≤ S' j ω ∧ ∀ i, j ≤ i → ω ∉ A i) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro ω
      by_cases h : ω ∈ A m
      · exact Or.inl ⟨h, by simp [hS, hS']⟩
      · refine Or.inr ⟨?_, fun i hi hi' ↦ h ?_⟩
        · by_contra h3
          refine h ((hAiff m ω).2 fun i hi1 hi2 ↦ ?_)
          obtain rfl := le_antisymm hi1 hi2
          simpa [hS, hS'] using h3
        · rw [hAiff] at hi' ⊢
          exact fun i' h1 h2 ↦ hi' i' h1 (h2.trans hi)
    | succ j hj ih =>
      intro ω
      have hs' : S' (j + 1) ω = S' j ω +
          (l * (A j).indicator (e j) ω - (A j).indicator (φ j) ω) := by
        simp only [hS']
        rw [Finset.sum_Ico_succ_top hj]
      have hs : S (j + 1) ω = S j ω + (l * e j ω - φ j ω) := by
        simp only [hS]
        rw [Finset.sum_Ico_succ_top hj]
      rcases ih ω with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · have h5 : S' (j + 1) ω = S (j + 1) ω := by
          rw [hs', hs, h4]
          simp [h3]
        by_cases h : ω ∈ A (j + 1)
        · exact Or.inl ⟨h, h5⟩
        · refine Or.inr ⟨?_, fun i hi hi' ↦ h ?_⟩
          · rw [h5]
            by_contra h6
            refine h ((hAiff _ ω).2 fun i hi1 hi2 ↦ ?_)
            rcases Nat.lt_or_ge i (j + 1) with h7 | h7
            · exact (hAiff _ ω).1 h3 i hi1 (Nat.lt_succ_iff.1 h7)
            · obtain rfl := le_antisymm hi2 h7
              exact not_le.1 h6
          · rw [hAiff] at hi' ⊢
            exact fun i' h1 h2 ↦ hi' i' h1 (h2.trans hi)
      · refine Or.inr ⟨?_, fun i hi ↦ h4 i ((Nat.le_succ j).trans hi)⟩
        rw [hs']
        simpa [h4 j le_rfl] using h3
  have hP := D'.pred_sum hφ' l m n
  have h3 : Real.exp x * μ.real {ω | Real.exp x ≤ Real.exp (S' n ω)} ≤
      ∫ ω, Real.exp (S' n ω) ∂μ :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ (Real.exp_pos _).le)
      hP.exp.integrable _
  have h1' : ∫ ω, (1 : ℝ) * Real.exp (S' n ω) ∂μ ≤ ∫ _, (1 : ℝ) ∂μ := h1
  have h4 : ∫ ω, Real.exp (S' n ω) ∂μ ≤ 1 := by
    simpa only [one_mul, integral_const, probReal_univ, one_smul] using h1'
  have h5 : μ.real {ω | ∃ j ∈ Finset.Icc m n, x ≤ S j ω} ≤
      μ.real {ω | Real.exp x ≤ Real.exp (S' n ω)} := by
    refine measureReal_mono ?_
    rintro ω ⟨j, hj, hx⟩
    have hj' := Finset.mem_Icc.1 hj
    refine Real.exp_le_exp.2 ?_
    rcases h2 n hmn ω with ⟨h6, -⟩ | ⟨h6, -⟩
    · exact absurd hx (not_le.2 ((hAiff n ω).1 h6 j hj'.1 hj'.2))
    · exact h6
  refine h5.trans ?_
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos x), mul_comm]
  exact h3.trans h4

/-- A maximal inequality for one block of differences with deterministically bounded
conditional variances. -/
private lemma max_ineq [IsProbabilityMeasure μ] (D : Diffs μ F e u r) {m : ℕ} {η L V : ℝ}
    {U : ℕ → ℝ} (hη0 : 0 < η) (hη : η ≤ 1) (hL : 0 < L) (hV0 : 0 < V)
    (hU : ∀ k, m ≤ k → ∀ ω, u k ω ≤ U k)
    (hV : ∀ n, ∑ k ∈ Finset.Ico m n, U k ≤ V)
    (hr : ∀ k, m ≤ k → r k ^ 2 * (2 * L) ≤ η ^ 2 * V) :
    μ.real {ω | ∃ j, m ≤ j ∧ (1 + η) * √(2 * L * V) < ∑ k ∈ Finset.Ico m j, e k ω} ≤
      Real.exp (-((1 + η) * L)) := by
  set l : ℝ := √(2 * L / V) with hl
  have hl0 : 0 < l := Real.sqrt_pos.2 (by positivity)
  have hl2 : l ^ 2 = 2 * L / V := Real.sq_sqrt (by positivity)
  have hlV : l * √(2 * L * V) = 2 * L := by
    rw [hl, ← Real.sqrt_mul (by positivity)]
    have : 2 * L / V * (2 * L * V) = (2 * L) ^ 2 := by field_simp
    rw [this, Real.sqrt_sq (by positivity)]
  have hlr : ∀ k, m ≤ k → |l| * r k ≤ η := by
    intro k hk
    rw [abs_of_pos hl0]
    refine le_of_sq_le_sq ?_ hη0.le
    rw [mul_pow, hl2, div_mul_eq_mul_div, div_le_iff₀ hV0]
    linarith [hr k hk]
  have hφ : ∀ k, Pred F k (fun _ : Ω ↦ (1 + η) * l ^ 2 * U k / 2) := fun k ↦ Pred.const k _
  set E : ℕ → Set Ω := fun n ↦ {ω | ∃ j ∈ Finset.Icc m (m + n), (1 + η) * L ≤
    ∑ k ∈ Finset.Ico m j, (l * e k ω - (1 + η) * l ^ 2 * U k / 2)} with hE
  have h1 : ∀ n, μ.real (E n) ≤ Real.exp (-((1 + η) * L)) := fun n ↦
    D.ville (Nat.le_add_right m n) hφ hη
      (fun k hk ↦ hlr k (Finset.mem_Ico.1 hk).1)
      (fun k hk ω ↦ by
        have := hU k (Finset.mem_Ico.1 hk).1 ω
        gcongr) _
  have hmono : Monotone E := by
    intro a b hab ω
    rintro ⟨j, hj, h⟩
    exact ⟨j, Finset.Icc_subset_Icc_right (by omega) hj, h⟩
  have h2 : μ.real (⋃ n, E n) ≤ Real.exp (-((1 + η) * L)) := by
    have h3 := tendsto_measure_iUnion_atTop (μ := μ) hmono
    have h4 : Tendsto (fun n ↦ μ.real (E n)) atTop (𝓝 (μ.real (⋃ n, E n))) :=
      (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h3
    exact le_of_tendsto' h4 h1
  refine (measureReal_mono ?_).trans h2
  rintro ω ⟨j, hj, h⟩
  refine Set.mem_iUnion.2 ⟨j - m, j, Finset.mem_Icc.2 ⟨hj, by omega⟩, ?_⟩
  have h5 : ∑ k ∈ Finset.Ico m j, (l * e k ω - (1 + η) * l ^ 2 * U k / 2) =
      l * ∑ k ∈ Finset.Ico m j, e k ω - (1 + η) * l ^ 2 / 2 * ∑ k ∈ Finset.Ico m j, U k := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h5]
  have h6 : (1 + η) * l ^ 2 / 2 * ∑ k ∈ Finset.Ico m j, U k ≤ (1 + η) * L := by
    calc (1 + η) * l ^ 2 / 2 * ∑ k ∈ Finset.Ico m j, U k ≤ (1 + η) * l ^ 2 / 2 * V := by
          gcongr
          exact hV j
      _ = (1 + η) * L := by rw [hl2]; field_simp
  have h7 : (1 + η) * (2 * L) ≤ l * ∑ k ∈ Finset.Ico m j, e k ω := by
    calc (1 + η) * (2 * L) = l * ((1 + η) * √(2 * L * V)) := by
          linear_combination -(1 + η) * hlV
      _ ≤ _ := by gcongr
  linarith

end Diffs

private lemma tilt_num {ε η y W V l : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hη0 : 0 ≤ η)
    (hη : η ≤ ε ^ 2 / 30) (hW : 0 ≤ W) (hWV : W ≤ V) (hy : l * W + ε * l * V < y ∨
      y < l * W - ε * l * V) (hl : 0 < l) :
    l * y - (1 - 3 * η) * l ^ 2 * W / 2 ≤
      max ((1 + ε) * l * y - (1 + 3 * η) * ((1 + ε) * l) ^ 2 * W / 2)
        ((1 - ε) * l * y - (1 + 3 * η) * ((1 - ε) * l) ^ 2 * W / 2) - l ^ 2 * V * (ε ^ 2 / 4) := by
  have hV : 0 ≤ V := hW.trans hWV
  have h1 : 0 ≤ l ^ 2 * W := by positivity
  have h2 : l ^ 2 * W ≤ l ^ 2 * V := by gcongr
  have h3 : η * (l ^ 2 * W) ≤ ε ^ 2 / 30 * (l ^ 2 * V) := by gcongr
  have h4 : ε ^ 2 * (l ^ 2 * W) ≤ ε ^ 2 * (l ^ 2 * V) := by gcongr
  have hηW : 0 ≤ η * (l ^ 2 * W) := by positivity
  have h5 : ε * (η * (l ^ 2 * W)) ≤ η * (l ^ 2 * W) := by nlinarith
  have h6 : ε ^ 2 * (η * (l ^ 2 * W)) ≤ η * (l ^ 2 * W) := by
    have : ε ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have h7 : 0 ≤ ε * (η * (l ^ 2 * W)) := by positivity
  have h8 : 0 ≤ ε ^ 2 * (l ^ 2 * V) := by positivity
  rcases hy with hy | hy
  · refine le_trans ?_ (sub_le_sub_right (le_max_left _ _) _)
    have h9 : ε * l * (l * W + ε * l * V) ≤ ε * l * y := by gcongr
    nlinarith
  · refine le_trans ?_ (sub_le_sub_right (le_max_right _ _) _)
    have h9 : ε * l * y ≤ ε * l * (l * W - ε * l * V) := by gcongr
    nlinarith

namespace Diffs

/-- A lower bound for the probability that one block of differences is large, given the past:
either some step exits `A k`, or the block sum is large, with probability at least
`exp (-(1/2 + 2 ε) l² V) / 2`. -/
private lemma low_prob [IsProbabilityMeasure μ] (D : Diffs μ F e u r) {m n : ℕ} (hmn : m ≤ n)
    {ε η l : ℝ} {A : ℕ → Set Ω} {H : ℕ → ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hη0 : 0 ≤ η)
    (hη : η ≤ ε ^ 2 / 30) (hl : 0 < l) (hA : ∀ k, MeasurableSet[F k] (A k)) (hH : ∀ k, 0 ≤ H k)
    (hlo : ∀ k, ∀ ω ∈ A k, (1 - η) * H k ≤ u k ω) (hhi : ∀ k, ∀ ω ∈ A k, u k ω ≤ (1 + η) * H k)
    (hr : ∀ k ∈ Finset.Ico m n, 2 * l * r k ≤ η)
    (hlV : 8 / ε ^ 2 ≤ l ^ 2 * ∑ k ∈ Finset.Ico m n, H k) {S : Set Ω}
    (hS : MeasurableSet[F m] S) :
    1 / 2 * Real.exp (-(l ^ 2 * (∑ k ∈ Finset.Ico m n, H k) * (1 / 2 + 2 * ε))) * μ.real S ≤
      μ.real (S ∩ {ω | (∃ k ∈ Finset.Ico m n, ω ∉ A k) ∨
        (1 - ε) * l * (∑ k ∈ Finset.Ico m n, H k) ≤ ∑ k ∈ Finset.Ico m n, e k ω}) := by
  classical
  set V : ℝ := ∑ k ∈ Finset.Ico m n, H k with hV
  set G : Set Ω := {ω | (∃ k ∈ Finset.Ico m n, ω ∉ A k) ∨
    (1 - ε) * l * V ≤ ∑ k ∈ Finset.Ico m n, e k ω} with hG
  have hη2 : η ≤ 1 / 30 := by nlinarith
  have D' := D.cut hA
  set e' : ℕ → Ω → ℝ := fun k ↦ (A k).indicator (e k) with he'
  set u' : ℕ → Ω → ℝ := fun k ↦ (A k).indicator (u k) with hu'
  set w : ℕ → Ω → ℝ := fun k ↦ (A k).indicator (fun _ ↦ H k) with hw
  have hwp : ∀ k, Pred F k (w k) := fun k ↦ (Pred.const k (H k)).indicator (hA k)
  set B : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.Ico m n, e' k ω with hB
  set W : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.Ico m n, w k ω with hW
  have hr0 : ∀ ω : Ω, ∀ k, 0 ≤ r k := fun ω k ↦ (abs_nonneg _).trans (D.bd k ω)
  have hW0 : ∀ ω, 0 ≤ W ω := fun ω ↦
    Finset.sum_nonneg fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ hH k) ω
  have hWV : ∀ ω, W ω ≤ V := fun ω ↦
    Finset.sum_le_sum fun k _ ↦ Set.indicator_le_self' (fun _ _ ↦ hH k) ω
  have hVnn : 0 ≤ V := Finset.sum_nonneg fun k _ ↦ hH k
  have hY : Pred F m (S.indicator fun _ ↦ (1 : ℝ)) := (Pred.const m 1).indicator hS
  have hY0 : ∀ ω, 0 ≤ S.indicator (fun _ ↦ (1 : ℝ)) ω := fun ω ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  -- `Pred` of the exponentials
  have hBp : Pred F n B := Pred.sum fun k hk ↦ (D'.pe k).mono (Finset.mem_Ico.1 hk).2
  have hWp : Pred F n W := Pred.sum fun k hk ↦ (hwp k).mono (Finset.mem_Ico.1 hk).2.le
  have hup : ∀ s : ℝ, |s| ≤ 2 → 0 ≤ s →
      ∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) ω *
        Real.exp (s * l * B ω - (1 + 3 * η) * (s * l) ^ 2 * W ω / 2) ∂μ ≤ μ.real S := by
    intro s hs hs0
    have h := D'.chain_up (Y := S.indicator fun _ ↦ (1 : ℝ))
      (φ := fun k ω ↦ (1 + 3 * η) * (s * l) ^ 2 / 2 * w k ω) (l := s * l) (η := η) hY hY0
      (fun k ↦ (Pred.const k _).mul (hwp k)) (by linarith) hmn
      (fun k hk ↦ by
        rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω⟩⟩
        · exact absurd (measure_univ (μ := μ)) (by simp [Set.univ_eq_empty_iff.2 hΩ])
        have h1 := hr k hk
        have h2 := hr0 ω k
        rw [abs_mul, abs_of_pos hl]
        have : |s| * l * r k ≤ 2 * l * r k := by gcongr
        linarith)
      (fun k hk ω ↦ by
        by_cases h : ω ∈ A k
        · have h1 := hhi k ω h
          have h2 : (1 + η) * u k ω ≤ (1 + 3 * η) * H k := by
            have h3 : (1 + η) * u k ω ≤ (1 + η) * ((1 + η) * H k) := by gcongr
            have h4 : (1 + η) * (1 + η) ≤ 1 + 3 * η := by nlinarith
            nlinarith [mul_le_mul_of_nonneg_right h4 (hH k)]
          have h5 : 0 ≤ (s * l) ^ 2 := sq_nonneg _
          simp only [hu', hw, Set.indicator_of_mem h]
          nlinarith [mul_le_mul_of_nonneg_left h2 h5]
        · simp [hu', hw, h])
    have h2 : ∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = μ.real S := by
      rw [integral_indicator (F.le m _ hS)]
      simp
    rw [h2] at h
    convert h using 5 with ω
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hlow : μ.real S ≤ ∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) ω *
        Real.exp (l * B ω - (1 - 3 * η) * l ^ 2 * W ω / 2) ∂μ := by
    have h := D'.chain_low (Y := S.indicator fun _ ↦ (1 : ℝ))
      (φ := fun k ω ↦ (1 - 3 * η) * l ^ 2 / 2 * w k ω) (l := l) (η := η) hY hY0
      (fun k ↦ (Pred.const k _).mul (hwp k)) hη0 (by linarith) hmn
      (fun k hk ↦ by
        rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω⟩⟩
        · exact absurd (measure_univ (μ := μ)) (by simp [Set.univ_eq_empty_iff.2 hΩ])
        have h1 := hr k hk
        have h2 := mul_nonneg hl.le (hr0 ω k)
        rw [abs_of_pos hl]
        linarith)
      (fun k hk ω ↦ by
        by_cases h : ω ∈ A k
        · have h1 := hlo k ω h
          have h2 : (1 - 3 * η) * H k ≤ (1 - 2 * η) * u k ω := by
            have h3 : (1 - 2 * η) * ((1 - η) * H k) ≤ (1 - 2 * η) * u k ω := by
              refine mul_le_mul_of_nonneg_left h1 (by linarith)
            have h4 : 1 - 3 * η ≤ (1 - 2 * η) * (1 - η) := by nlinarith
            nlinarith [mul_le_mul_of_nonneg_right h4 (hH k)]
          have h5 : 0 ≤ l ^ 2 := sq_nonneg _
          simp only [hu', hw, Set.indicator_of_mem h]
          nlinarith [mul_le_mul_of_nonneg_left h2 h5]
        · simp [hu', hw, h])
    have h2 : ∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = μ.real S := by
      rw [integral_indicator (F.le m _ hS)]
      simp
    rw [h2] at h
    convert h using 5 with ω
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hG' : ∀ ω, ω ∉ G → l * W ω + ε * l * V < B ω ∨ B ω < l * W ω - ε * l * V := by
    intro ω hω
    simp only [hG, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_not, not_le] at hω
    have h1 : B ω = ∑ k ∈ Finset.Ico m n, e k ω :=
      Finset.sum_congr rfl fun k hk ↦ Set.indicator_of_mem (hω.1 k hk) _
    have h2 : W ω = V :=
      Finset.sum_congr rfl fun k hk ↦ Set.indicator_of_mem (hω.1 k hk) _
    right
    rw [h1, h2]
    linarith [hω.2]
  have hEp : ∀ s c : ℝ, Pred F n (fun ω ↦ Real.exp (s * l * B ω - c * (s * l) ^ 2 * W ω / 2)) := by
    intro s c
    have := (((Pred.const n (s * l)).mul hBp).sub
      ((Pred.const n (c * (s * l) ^ 2 / 2)).mul hWp)).exp
    convert this using 4 with ω
    ring
  have hYn := hY.mono hmn
  have hGm : MeasurableSet G := by
    have h1 : MeasurableSet {ω | ∃ k ∈ Finset.Ico m n, ω ∉ A k} := by
      have : {ω | ∃ k ∈ Finset.Ico m n, ω ∉ A k} = ⋃ k ∈ Finset.Ico m n, (A k)ᶜ := by
        ext ω; simp
      rw [this]
      exact Finset.measurableSet_biUnion _ fun k _ ↦ ((F.le k) _ (hA k)).compl
    have h2 : Pred F n (fun ω ↦ ∑ k ∈ Finset.Ico m n, e k ω) :=
      Pred.sum fun k hk ↦ (D.pe k).mono (Finset.mem_Ico.1 hk).2
    exact h1.union (measurableSet_le measurable_const (h2.1.mono (F.le n)).measurable)
  -- pointwise comparison
  have hpt : ∀ ω, S.indicator (fun _ ↦ (1 : ℝ)) ω *
      Real.exp (l * B ω - (1 - 3 * η) * l ^ 2 * W ω / 2) ≤
      (S ∩ G).indicator (fun _ ↦ Real.exp (l ^ 2 * V * (1 / 2 + 2 * ε))) ω +
      (Real.exp (-(l ^ 2 * V * (ε ^ 2 / 4))) * (S.indicator (fun _ ↦ (1 : ℝ)) ω *
        Real.exp ((1 + ε) * l * B ω - (1 + 3 * η) * ((1 + ε) * l) ^ 2 * W ω / 2)) +
      Real.exp (-(l ^ 2 * V * (ε ^ 2 / 4))) * (S.indicator (fun _ ↦ (1 : ℝ)) ω *
        Real.exp ((1 - ε) * l * B ω - (1 + 3 * η) * ((1 - ε) * l) ^ 2 * W ω / 2))) := by
    intro ω
    by_cases hωS : ω ∈ S
    swap
    · simp [hωS]
    simp only [Set.indicator_of_mem hωS, one_mul]
    by_cases hgood : l * W ω + ε * l * V < B ω ∨ B ω < l * W ω - ε * l * V
    · have h1 := tilt_num hε hε1 hη0 hη (hW0 ω) (hWV ω) hgood hl
      have h2 : 0 ≤ (S ∩ G).indicator (fun _ ↦ Real.exp (l ^ 2 * V * (1 / 2 + 2 * ε))) ω :=
        Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) ω
      refine le_trans (Real.exp_le_exp.2 h1) (le_trans ?_ (le_add_of_nonneg_left h2))
      rw [sub_eq_neg_add, Real.exp_add, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      rcases max_choice ((1 + ε) * l * B ω - (1 + 3 * η) * ((1 + ε) * l) ^ 2 * W ω / 2)
        ((1 - ε) * l * B ω - (1 + 3 * η) * ((1 - ε) * l) ^ 2 * W ω / 2) with h3 | h3
      · rw [h3]; exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [h3]; exact le_add_of_nonneg_left (Real.exp_pos _).le
    · have hωG : ω ∈ G := by
        by_contra h
        exact hgood (hG' ω h)
      rw [Set.indicator_of_mem (show ω ∈ S ∩ G from ⟨hωS, hωG⟩)]
      push Not at hgood
      refine le_trans (Real.exp_le_exp.2 ?_) (le_add_of_nonneg_right (by positivity))
      have h1 : l * B ω ≤ l * (l * W ω + ε * l * V) := by
        exact mul_le_mul_of_nonneg_left hgood.1 hl.le
      have h2 : 0 ≤ l ^ 2 * W ω := mul_nonneg (sq_nonneg _) (hW0 ω)
      have h3 : l ^ 2 * W ω ≤ l ^ 2 * V := mul_le_mul_of_nonneg_left (hWV ω) (sq_nonneg _)
      have h4 : η * (l ^ 2 * W ω) ≤ ε / 30 * (l ^ 2 * V) := by
        refine mul_le_mul (hη.trans ?_) h3 h2 (by positivity)
        have : ε ^ 2 ≤ ε := by nlinarith
        linarith
      have h5 : 0 ≤ ε * (l ^ 2 * V) := by positivity
      nlinarith
  have hint : ∀ s c : ℝ, Integrable (fun ω ↦ S.indicator (fun _ ↦ (1 : ℝ)) ω *
      Real.exp (s * l * B ω - c * (s * l) ^ 2 * W ω / 2)) μ := fun s c ↦
    (hYn.mul (hEp s c)).integrable
  have hint1 : Integrable (fun ω ↦ S.indicator (fun _ ↦ (1 : ℝ)) ω *
      Real.exp (l * B ω - (1 - 3 * η) * l ^ 2 * W ω / 2)) μ := by
    simpa using hint 1 (1 - 3 * η)
  have hSG : MeasurableSet (S ∩ G) := (F.le m _ hS).inter hGm
  have hint2 : Integrable
      ((S ∩ G).indicator (fun _ ↦ Real.exp (l ^ 2 * V * (1 / 2 + 2 * ε)))) μ :=
    (integrable_const _).indicator hSG
  have hint3 : Integrable (fun ω ↦
      Real.exp (-(l ^ 2 * V * (ε ^ 2 / 4))) * (S.indicator (fun _ ↦ (1 : ℝ)) ω *
        Real.exp ((1 + ε) * l * B ω - (1 + 3 * η) * ((1 + ε) * l) ^ 2 * W ω / 2)) +
      Real.exp (-(l ^ 2 * V * (ε ^ 2 / 4))) * (S.indicator (fun _ ↦ (1 : ℝ)) ω *
        Real.exp ((1 - ε) * l * B ω - (1 + 3 * η) * ((1 - ε) * l) ^ 2 * W ω / 2))) μ :=
    ((hint _ _).const_mul _).add ((hint _ _).const_mul _)
  have h1 := integral_mono hint1 (hint2.add hint3) hpt
  have h2 := hlow.trans h1
  simp only [Pi.add_apply] at h2
  rw [integral_add hint2 hint3, integral_add ((hint _ _).const_mul _) ((hint _ _).const_mul _),
    integral_const_mul, integral_const_mul, integral_indicator hSG] at h2
  have h3 := hup (1 + ε) (by rw [abs_of_pos (by linarith)]; linarith) (by linarith)
  have h4 := hup (1 - ε) (by rw [abs_of_nonneg (by linarith)]; linarith) (by linarith)
  have h5 : Real.exp (-(l ^ 2 * V * (ε ^ 2 / 4))) ≤ 1 / 4 := by
    have h6 : 2 ≤ l ^ 2 * V * (ε ^ 2 / 4) := by
      have h7 : 8 / ε ^ 2 * (ε ^ 2 / 4) = 2 := by field_simp; norm_num
      calc (2 : ℝ) = 8 / ε ^ 2 * (ε ^ 2 / 4) := h7.symm
        _ ≤ _ := by gcongr
    have h8 : 4 ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (1 : ℝ)
      have h9 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    calc Real.exp (-(l ^ 2 * V * (ε ^ 2 / 4))) ≤ Real.exp (-2) :=
          Real.exp_le_exp.2 (by linarith)
      _ = 1 / Real.exp 2 := by rw [Real.exp_neg, one_div]
      _ ≤ 1 / 4 := by gcongr
  have h0 : 0 ≤ μ.real S := measureReal_nonneg
  have hep := Real.exp_pos (-(l ^ 2 * V * (ε ^ 2 / 4)))
  have h6 : μ.real S / 2 ≤ Real.exp (l ^ 2 * V * (1 / 2 + 2 * ε)) * μ.real (S ∩ G) := by
    have h7 : ∫ ω in S ∩ G, Real.exp (l ^ 2 * V * (1 / 2 + 2 * ε)) ∂μ =
        Real.exp (l ^ 2 * V * (1 / 2 + 2 * ε)) * μ.real (S ∩ G) := by
      simp [mul_comm]
    rw [h7] at h2
    have h8 := mul_le_mul h5 h3 (integral_nonneg fun ω ↦
      mul_nonneg (hY0 ω) (Real.exp_pos _).le) (by norm_num)
    have h9 := mul_le_mul h5 h4 (integral_nonneg fun ω ↦
      mul_nonneg (hY0 ω) (Real.exp_pos _).le) (by norm_num)
    linarith
  calc 1 / 2 * Real.exp (-(l ^ 2 * V * (1 / 2 + 2 * ε))) * μ.real S
      = Real.exp (-(l ^ 2 * V * (1 / 2 + 2 * ε))) * (μ.real S / 2) := by ring
    _ ≤ Real.exp (-(l ^ 2 * V * (1 / 2 + 2 * ε))) *
        (Real.exp (l ^ 2 * V * (1 / 2 + 2 * ε)) * μ.real (S ∩ G)) := by gcongr
    _ = μ.real (S ∩ G) := by rw [← mul_assoc, ← Real.exp_add]; simp

end Diffs

private lemma bc_one [IsProbabilityMeasure μ] {E : ℕ → Set Ω} {p : ℕ → ℝ}
    (hE : ∀ᶠ j in atTop, μ.real (E j) ≤ p j) (hp : Summable p) :
    ∀ᵐ ω ∂μ, ∀ᶠ j in atTop, ω ∉ E j := by
  obtain ⟨J, hJ⟩ := eventually_atTop.1 hE
  have hp' : Summable fun j ↦ p (j + J) := (summable_nat_add_iff J).2 hp
  have h1 : Summable fun j ↦ μ.real (E (j + J)) :=
    Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun j ↦ hJ _ (Nat.le_add_left J j)) hp'
  have h2 : ∑' j, μ (E (j + J)) ≠ ⊤ := by
    have h3 : ∀ j, μ (E (j + J)) = ENNReal.ofReal (μ.real (E (j + J))) := fun j ↦
      (ofReal_measureReal (measure_ne_top _ _)).symm
    simp_rw [h3]
    exact h1.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem h2] with ω hω
  obtain ⟨K, hK⟩ := eventually_atTop.1 hω
  refine eventually_atTop.2 ⟨K + J, fun j hj ↦ ?_⟩
  have := hK (j - J) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at this

/-- Conditional Borel–Cantelli lemma along a sequence of deterministic times. -/
private lemma bc_two [IsProbabilityMeasure μ] {N : ℕ → ℕ} (hN : Monotone N) {G : ℕ → Set Ω}
    (hG : ∀ j, MeasurableSet[F (N (j + 1))] (G j)) {p : ℕ → ℝ} (hp0 : ∀ j, 0 ≤ p j)
    (hp : ∀ᶠ j in atTop, ∀ S, MeasurableSet[F (N j)] S → p j * μ.real S ≤ μ.real (S ∩ G j))
    (hsum : ¬ Summable p) : ∀ᵐ ω ∂μ, ∃ᶠ j in atTop, ω ∈ G j := by
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.1 hp
  have key : ∀ J, J₀ ≤ J → ∀ᵐ ω ∂μ, ∃ j, J ≤ j ∧ ω ∈ G j := by
    intro J hJ
    set C : ℕ → Set Ω := fun M ↦ ⋂ j ∈ Finset.Ico J M, (G j)ᶜ with hC
    have hCm : ∀ M, J ≤ M → MeasurableSet[F (N M)] (C M) := by
      intro M _
      refine Finset.measurableSet_biInter _ fun j hj ↦ ?_
      exact (F.mono (hN (Finset.mem_Ico.1 hj).2) _ (hG j)).compl
    have h1 : ∀ M, J ≤ M → μ.real (C M) ≤ Real.exp (-∑ j ∈ Finset.Ico J M, p j) := by
      intro M hM
      induction M, hM using Nat.le_induction with
      | base => simp
      | succ M hM ih =>
        have h2 := hJ₀ M (hJ.trans hM) (C M) (hCm M hM)
        have h3 : C (M + 1) = C M \ G M := by
          ext ω
          simp only [hC, Finset.mem_Ico, Set.mem_iInter, Set.mem_sdiff, Set.mem_compl_iff, and_imp]
          constructor
          · intro h
            exact ⟨fun j h1 h2 ↦ h j h1 (by omega), h M hM (Nat.lt_succ_self M)⟩
          · rintro ⟨h4, h5⟩ j h6 h7
            rcases Nat.lt_succ_iff_lt_or_eq.1 h7 with h8 | rfl
            · exact h4 j h6 h8
            · exact h5
        have h4 : μ.real (C M ∩ G M) + μ.real (C M \ G M) = μ.real (C M) :=
          measureReal_inter_add_sdiff (F.le _ _ (hG M))
        rw [h3, Finset.sum_Ico_succ_top hM, neg_add, Real.exp_add]
        have h5 : μ.real (C M \ G M) ≤ (1 - p M) * μ.real (C M) := by linarith
        have h6 : 1 - p M ≤ Real.exp (-p M) := by linarith [Real.add_one_le_exp (-p M)]
        calc μ.real (C M \ G M) ≤ (1 - p M) * μ.real (C M) := h5
          _ ≤ Real.exp (-p M) * μ.real (C M) := by gcongr
          _ ≤ Real.exp (-p M) * Real.exp (-∑ j ∈ Finset.Ico J M, p j) := by gcongr
          _ = _ := mul_comm _ _
    have h2 : Tendsto (fun M ↦ ∑ j ∈ Finset.Ico J M, p j) atTop atTop := by
      have h3 := (not_summable_iff_tendsto_nat_atTop_of_nonneg hp0).1 hsum
      have h4 : Tendsto (fun M ↦ ∑ j ∈ Finset.range M, p j - ∑ j ∈ Finset.range J, p j) atTop
          atTop := tendsto_atTop_add_const_right _ _ h3
      refine h4.congr' ?_
      filter_upwards [eventually_ge_atTop J] with M hM
      rw [Finset.sum_Ico_eq_sub _ hM]
    have h3 : Tendsto (fun M ↦ Real.exp (-∑ j ∈ Finset.Ico J M, p j)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h2)
    have h4 : μ.real (⋂ j ∈ Set.Ici J, (G j)ᶜ) ≤ 0 := by
      refine ge_of_tendsto h3 ?_
      filter_upwards [eventually_ge_atTop J] with M hM
      refine (measureReal_mono ?_).trans (h1 M hM)
      intro ω hω
      simp only [Set.mem_iInter, Set.mem_Ici] at hω
      simp only [hC, Finset.mem_Ico, Set.mem_iInter, and_imp]
      exact fun j hj _ ↦ hω j hj
    have h5 : μ (⋂ j ∈ Set.Ici J, (G j)ᶜ) = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (le_antisymm h4 measureReal_nonneg)
    rw [ae_iff]
    convert h5 using 2
    ext ω
    simp
  have h := ae_all_iff.2 fun i : ℕ ↦ key (J₀ + i) (Nat.le_add_right _ _)
  filter_upwards [h] with ω hω
  rw [frequently_atTop]
  intro i
  obtain ⟨j, hj, hj'⟩ := hω i
  exact ⟨j, by omega, hj'⟩

end Engine

/-- Absolute increments of `n ↦ n ^ β`, the reference conditional variances. -/
private noncomputable def inc (β : ℝ) (k : ℕ) : ℝ := |((k : ℝ) + 1) ^ β - (k : ℝ) ^ β|

/-- The square of the iterated-logarithm normalization, up to the factor `2`. -/
private noncomputable def lil (β : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ β * Real.log (Real.log n)

/-- A geometric grid. -/
private noncomputable def grid (q : ℝ) (j : ℕ) : ℕ := ⌊q ^ j⌋₊

section Grid

variable {q : ℝ}

private lemma grid_mono (hq : 1 < q) : Monotone (grid q) := fun _ _ h ↦
  Nat.floor_mono (pow_le_pow_right₀ hq.le h)

private lemma grid_pos (hq : 1 < q) (j : ℕ) : 0 < grid q j :=
  Nat.floor_pos.2 (one_le_pow₀ hq.le)

private lemma grid_div (hq : 1 < q) :
    Tendsto (fun j ↦ (grid q j : ℝ) / q ^ j) atTop (𝓝 1) :=
  (tendsto_nat_floor_div_atTop (R := ℝ)).comp (tendsto_pow_atTop_atTop_of_one_lt hq)

private lemma grid_atTop (hq : 1 < q) : Tendsto (grid q) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt hq)

private lemma grid_cover (hq : 1 < q) {p : ℕ → Prop} (h : ∀ᶠ j in atTop, p j) :
    ∀ᶠ n : ℕ in atTop, ∃ j, p j ∧ grid q j ≤ n ∧ n ≤ grid q (j + 1) := by
  obtain ⟨J, hJ⟩ := eventually_atTop.1 h
  have h1 : ∀ᶠ n : ℕ in atTop, q ^ J ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [h1, eventually_ge_atTop 1] with n hn hn1
  obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near (x := (n : ℝ)) (y := q) (by exact_mod_cast hn1) hq
  refine ⟨j, hJ j ?_, ?_, ?_⟩
  · have h2 : q ^ J < q ^ (j + 1) := hn.trans_lt hj2
    have := (pow_lt_pow_iff_right₀ hq).1 h2
    omega
  · exact Nat.floor_le_of_le hj1
  · exact Nat.le_floor hj2.le

private lemma grid_rpow (hq : 1 < q) (β : ℝ) :
    Tendsto (fun j ↦ (grid q (j + 1) : ℝ) ^ β / (grid q j : ℝ) ^ β) atTop (𝓝 (q ^ β)) := by
  have hq0 : 0 < q := by linarith
  have h1 := ((grid_div hq).comp (tendsto_add_atTop_nat 1)).div (grid_div hq) one_ne_zero
  have h2 := h1.mul_const q
  rw [div_one, one_mul] at h2
  have h3 : Tendsto (fun j ↦ (grid q (j + 1) : ℝ) / grid q j) atTop (𝓝 q) := by
    refine h2.congr fun j ↦ ?_
    have h4 : (0 : ℝ) < grid q j := by exact_mod_cast grid_pos hq j
    have h5 : 0 < q ^ j := by positivity
    simp only [Function.comp_apply, Pi.div_apply]
    rw [pow_succ]
    field_simp
  refine (h3.rpow_const (p := β) (Or.inl hq0.ne')).congr fun j ↦ ?_
  exact Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _) β

private lemma grid_log (hq : 1 < q) :
    Tendsto (fun j : ℕ ↦ Real.log (Real.log (grid q j)) / Real.log j) atTop (𝓝 1) := by
  have hq0 : 0 < q := by linarith
  have hlq : 0 < Real.log q := Real.log_pos hq
  have h1 : Tendsto (fun j : ℕ ↦ Real.log (grid q j) / j) atTop (𝓝 (Real.log q)) := by
    have h2 : Tendsto (fun j : ℕ ↦ Real.log ((grid q j : ℝ) / q ^ j) / j) atTop (𝓝 0) := by
      have h3 := (Real.continuousAt_log one_ne_zero).tendsto.comp (grid_div hq)
      rw [Real.log_one] at h3
      exact h3.div_atTop tendsto_natCast_atTop_atTop
    have h4 := h2.add_const (Real.log q)
    rw [zero_add] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
    have h5 : (0 : ℝ) < grid q j := by exact_mod_cast grid_pos hq j
    rw [Real.log_div h5.ne' (by positivity), Real.log_pow]
    field_simp
    ring
  have h2 := (Real.continuousAt_log hlq.ne').tendsto.comp h1
  have h3 := (h2.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).add_const 1
  rw [zero_add] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 2, h1.eventually_const_lt hlq] with j hj h4
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hj1 : 0 < Real.log j := Real.log_pos (by exact_mod_cast (by omega : 1 < j))
  have h5 : 0 < Real.log (grid q j) := by
    rcases (div_pos_iff.1 h4) with h | h
    · exact h.1
    · exact absurd h.2 (not_lt.2 hj0.le)
  simp only [Function.comp_apply]
  rw [Real.log_div h5.ne' hj0.ne']
  field_simp
  ring

private lemma loglog_pos : ∀ᶠ n : ℕ in atTop, 0 < Real.log (Real.log n) := by
  have h : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  exact h.eventually_gt_atTop 0

private lemma lil_pos (β : ℝ) : ∀ᶠ n : ℕ in atTop, 0 < lil β n := by
  filter_upwards [loglog_pos, eventually_ge_atTop 1] with n hn hn1
  exact mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast hn1) β) hn

/-- The logarithm of the index is eventually below twice the logarithm of the grid point. -/
private lemma grid_log_le (hq : 1 < q) :
    ∀ᶠ j : ℕ in atTop, Real.log j ≤ 2 * Real.log (grid q j) := by
  have h1 := (grid_log hq).eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num)
  filter_upwards [h1, eventually_ge_atTop 2, (grid_atTop hq).eventually_ge_atTop 2] with j h2 hj h3
  have hj1 : 0 < Real.log j := Real.log_pos (by exact_mod_cast (by omega : 1 < j))
  rw [lt_div_iff₀ hj1] at h2
  have h4 : 0 < Real.log (grid q j) := Real.log_pos (by exact_mod_cast (by omega : 1 < grid q j))
  have h5 := Real.log_le_sub_one_of_pos h4
  linarith

private lemma le_of_ratio {X Y : ℕ → ℝ} {l A : ℝ} (h : Tendsto (fun j ↦ X j / Y j) atTop (𝓝 l))
    (hl : l < A) (hY : ∀ᶠ j in atTop, 0 < Y j) : ∀ᶠ j in atTop, X j ≤ A * Y j := by
  filter_upwards [h.eventually_lt_const hl, hY] with j h1 h2
  exact ((div_lt_iff₀ h2).1 h1).le

/-- Comparison of `N ^ β log j` along the grid with the normalization at grid points. -/
private lemma grid_lil (hq : 1 < q) (β : ℝ) :
    Tendsto (fun j : ℕ ↦ (grid q j : ℝ) ^ β * Real.log j / lil β (grid q j)) atTop (𝓝 1) := by
  have h := (grid_log hq).inv₀ one_ne_zero
  rw [inv_one] at h
  refine h.congr' ?_
  filter_upwards [(grid_atTop hq).eventually loglog_pos] with j hj
  have h1 : (0 : ℝ) < grid q j := by exact_mod_cast grid_pos hq j
  have h2 := (Real.rpow_pos_of_pos h1 β).ne'
  rw [lil, inv_div]
  field_simp

private lemma grid_lil' (hq : 1 < q) (β : ℝ) :
    Tendsto (fun j : ℕ ↦ (grid q (j + 1) : ℝ) ^ β * Real.log j / lil β (grid q j)) atTop
      (𝓝 (q ^ β)) := by
  have h := (grid_lil hq β).mul (grid_rpow hq β)
  rw [one_mul] at h
  refine h.congr fun j ↦ ?_
  have h1 : (0 : ℝ) < grid q j := by exact_mod_cast grid_pos hq j
  have h2 := (Real.rpow_pos_of_pos h1 β).ne'
  field_simp

private lemma log_succ_ratio :
    Tendsto (fun j : ℕ ↦ Real.log j / Real.log ((j + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun j : ℕ ↦ Real.log (((j + 1 : ℕ) : ℝ) / j)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) / j) atTop (𝓝 1) := by
      have h3 := (tendsto_natCast_div_add_atTop (1 : ℝ)).inv₀ one_ne_zero
      rw [inv_one] at h3
      refine h3.congr fun j ↦ ?_
      rw [inv_div]
      push_cast
      rfl
    have h3 := (Real.continuousAt_log one_ne_zero).tendsto.comp h2
    rwa [Real.log_one] at h3
  have h2 : Tendsto (fun j : ℕ ↦ Real.log ((j + 1 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have h3 := (h1.div_atTop h2).const_sub 1
  rw [sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1, h2.eventually_gt_atTop 0] with j hj h4
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  rw [Real.log_div (by positivity) hj0.ne']
  field_simp
  ring

/-- The same comparison at the right end point of a block. -/
private lemma grid_lil_succ (hq : 1 < q) (β : ℝ) :
    Tendsto (fun j : ℕ ↦ (grid q (j + 1) : ℝ) ^ β * Real.log j / lil β (grid q (j + 1))) atTop
      (𝓝 1) := by
  have h := ((grid_lil hq β).comp (tendsto_add_atTop_nat 1)).mul log_succ_ratio
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with j hj
  have h1 : 0 < Real.log ((j + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < j + 1))
  simp only [Function.comp_apply]
  field_simp

private lemma lil_mono {β : ℝ} (hβ : 0 ≤ β) {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n) :
    lil β m ≤ lil β n := by
  have h1 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have h3 : 1 ≤ Real.log m := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have h4 : Real.log m ≤ Real.log n := Real.log_le_log (by linarith) h2
  refine mul_le_mul (Real.rpow_le_rpow (by linarith) h2 hβ)
    (Real.log_le_log (by linarith) h4) (Real.log_nonneg h3) (Real.rpow_nonneg (by linarith) β)

private lemma loglog_mono {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n) :
    Real.log (Real.log m) ≤ Real.log (Real.log n) := by
  simpa [lil] using lil_mono (β := 0) le_rfl hm hmn

end Grid

/-- `Γ(n + s) ∼ Γ(n) n ^ s`. -/
private lemma gamma_asymp (s : ℝ) :
    Tendsto (fun n : ℕ ↦ Real.Gamma (n + s) / (Real.Gamma n * (n : ℝ) ^ s)) atTop (𝓝 1) := by
  have key : ∀ m : ℕ, ∀ s : ℝ, -(m : ℝ) < s →
      Tendsto (fun n : ℕ ↦ Real.Gamma (n + s) / (Real.Gamma n * (n : ℝ) ^ s)) atTop (𝓝 1) := by
    intro m
    have hdiv : ∀ s : ℝ, Tendsto (fun n : ℕ ↦ (n : ℝ) / (n + s)) atTop (𝓝 1) :=
      fun s ↦ tendsto_natCast_div_add_atTop s
    induction m with
    | zero =>
      intro s hs
      have hs : 0 < s := by simpa using hs
      have h1 := Real.GammaSeq_tendsto_Gamma s
      have hΓ := (Real.Gamma_pos_of_pos hs).ne'
      have h2 := (tendsto_const_nhds (x := Real.Gamma s)).div h1 hΓ
      rw [div_self hΓ] at h2
      have h3 := h2.mul (hdiv s)
      rw [mul_one] at h3
      refine h3.congr' ?_
      have hprod : ∀ n : ℕ, Real.Gamma (n + 1 + s) =
          (∏ j ∈ Finset.range (n + 1), (s + j)) * Real.Gamma s := by
        intro n
        induction n with
        | zero =>
          have := Real.Gamma_add_one hs.ne'
          simpa [add_comm] using this
        | succ n ih =>
          rw [Finset.prod_range_succ, mul_right_comm, ← ih]
          have h4 : (((n + 1 : ℕ) : ℝ) + 1 + s) = (n + 1 + s) + 1 := by push_cast; ring
          rw [h4, Real.Gamma_add_one (by positivity)]
          push_cast
          ring
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have h4 := hprod n
      have h5 : Real.Gamma ((n : ℝ) + 1 + s) = (n + s) * Real.Gamma (n + s) := by
        rw [show (n : ℝ) + 1 + s = (n + s) + 1 by ring, Real.Gamma_add_one (by positivity)]
      have h6 : ((n.factorial : ℕ) : ℝ) = n * Real.Gamma n := by
        rw [← Real.Gamma_add_one hn0.ne', Real.Gamma_nat_eq_factorial]
      have hP : (∏ j ∈ Finset.range (n + 1), (s + j)) ≠ 0 :=
        (Finset.prod_pos fun j _ ↦ by positivity).ne'
      have hns : (0 : ℝ) < (n : ℝ) ^ s := Real.rpow_pos_of_pos hn0 s
      have hΓn := (Real.Gamma_pos_of_pos hn0).ne'
      have hns' : (n : ℝ) + s ≠ 0 := by positivity
      simp only [Pi.div_apply, Real.GammaSeq, h6]
      rw [h5] at h4
      have h7 : Real.Gamma (n + s) =
          (∏ j ∈ Finset.range (n + 1), (s + j)) * Real.Gamma s / (n + s) := by
        rw [← h4]; field_simp
      rw [h7]
      field_simp
    | succ m ih =>
      intro s hs
      have h1 := ih (s + 1) (by push_cast at hs; linarith)
      have h2 := h1.mul (hdiv s)
      rw [mul_one] at h2
      refine h2.congr' ?_
      have h3 : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) + s :=
        (tendsto_atTop_add_const_right _ s tendsto_natCast_atTop_atTop).eventually_gt_atTop 0
      filter_upwards [eventually_ge_atTop 1, h3] with n hn h3
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hns : (0 : ℝ) < (n : ℝ) ^ s := Real.rpow_pos_of_pos hn0 s
      have hΓn := (Real.Gamma_pos_of_pos hn0).ne'
      rw [← add_assoc, Real.Gamma_add_one h3.ne', Real.rpow_add_one hn0.ne']
      field_simp
  obtain ⟨m, hm⟩ := exists_nat_gt (-s)
  exact key m s (by linarith)

private lemma gamma_ratio (s t : ℝ) :
    Tendsto (fun n : ℕ ↦ Real.Gamma (n + s) / Real.Gamma (n + t) / (n : ℝ) ^ (s - t)) atTop
      (𝓝 1) := by
  have h := (gamma_asymp s).div (gamma_asymp t) one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hΓn := (Real.Gamma_pos_of_pos hn0).ne'
  have h1 := (Real.rpow_pos_of_pos hn0 s).ne'
  have h2 := (Real.rpow_pos_of_pos hn0 t).ne'
  simp only [Pi.div_apply]
  rw [Real.rpow_sub hn0]
  by_cases h3 : Real.Gamma (n + t) = 0
  · simp [h3]
  · field_simp

private lemma gamma_add_le {x a : ℝ} (hx : 0 < x) (ha : 0 < a) (ha1 : a < 1) :
    Real.Gamma (x + a) ≤ Real.Gamma x * x ^ a := by
  have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hx (add_pos hx one_pos)
    (sub_pos.2 ha1) ha (by ring)
  have h1 : (1 - a) * x + a * (x + 1) = x + a := by ring
  have hΓ := Real.Gamma_pos_of_pos hx
  rw [h1, Real.Gamma_add_one hx.ne', Real.mul_rpow hx.le hΓ.le] at h
  calc Real.Gamma (x + a) ≤ _ := h
    _ = (Real.Gamma x ^ (1 - a) * Real.Gamma x ^ a) * x ^ a := by ring
    _ = Real.Gamma x * x ^ a := by rw [← Real.rpow_add hΓ]; simp

private lemma le_gamma_add {x a : ℝ} (hx : 0 < x) (ha : 0 < a) (ha1 : a < 1) :
    Real.Gamma x * (x * (x + a) ^ (a - 1)) ≤ Real.Gamma (x + a) := by
  have hxa : 0 < x + a := add_pos hx ha
  have h := gamma_add_le hxa (sub_pos.2 ha1) (by linarith)
  rw [show x + a + (1 - a) = x + 1 by ring, Real.Gamma_add_one hx.ne'] at h
  have h1 : (x + a) ^ (1 - a) * (x + a) ^ (a - 1) = 1 := by
    rw [← Real.rpow_add hxa]; simp
  have h2 : 0 ≤ (x + a) ^ (a - 1) := Real.rpow_nonneg hxa.le _
  calc Real.Gamma x * (x * (x + a) ^ (a - 1)) = (x * Real.Gamma x) * (x + a) ^ (a - 1) := by ring
    _ ≤ (Real.Gamma (x + a) * (x + a) ^ (1 - a)) * (x + a) ^ (a - 1) := by gcongr
    _ = Real.Gamma (x + a) := by rw [mul_assoc, h1, mul_one]

/-- `Γ(n + θ + α) / Γ(n + θ)` stays at bounded distance from `n ^ α`. -/
private lemma gamma_close {θ α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ C, ∀ᶠ n : ℕ in atTop,
      |Real.Gamma (n + θ + α) / Real.Gamma (n + θ) - (n : ℝ) ^ α| ≤ C := by
  refine ⟨1 + |θ| ^ α, ?_⟩
  have h3 : ∀ᶠ n : ℕ in atTop, 1 < (n : ℝ) + θ :=
    (tendsto_atTop_add_const_right _ θ tendsto_natCast_atTop_atTop).eventually_gt_atTop 1
  filter_upwards [eventually_ge_atTop 1, h3] with n hn h3
  set x : ℝ := n + θ with hx
  have hx0 : 0 < x := by linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hΓ := Real.Gamma_pos_of_pos hx0
  have h1 : Real.Gamma (x + α) / Real.Gamma x ≤ x ^ α := by
    rw [div_le_iff₀ hΓ, mul_comm]; exact gamma_add_le hx0 hα₀ hα₁
  have h2 : x ^ α - 1 ≤ Real.Gamma (x + α) / Real.Gamma x := by
    have h4 : x * (x + α) ^ (α - 1) ≤ Real.Gamma (x + α) / Real.Gamma x := by
      rw [le_div_iff₀ hΓ, mul_comm]; exact le_gamma_add hx0 hα₀ hα₁
    refine le_trans ?_ h4
    have hxa : 0 < x + α := by linarith
    have h5 : (x + α) ^ α = (x + α) * (x + α) ^ (α - 1) := by
      rw [← Real.rpow_one_add' hxa.le (by linarith)]; ring_nf
    have h6 : x ^ α ≤ (x + α) ^ α := Real.rpow_le_rpow hx0.le (by linarith) hα₀.le
    have h7 : (x + α) ^ (α - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have h8 : 0 ≤ (x + α) ^ (α - 1) := Real.rpow_nonneg hxa.le _
    nlinarith
  have h4 : x ^ α ≤ (n : ℝ) ^ α + |θ| ^ α := by
    calc x ^ α ≤ (n + |θ|) ^ α :=
          Real.rpow_le_rpow hx0.le (by rw [hx]; gcongr; exact le_abs_self θ) hα₀.le
      _ ≤ _ := Real.rpow_add_le_add_rpow hn0 (abs_nonneg _) hα₀.le hα₁.le
  have h5 : (n : ℝ) ^ α ≤ x ^ α + |θ| ^ α := by
    calc (n : ℝ) ^ α ≤ (x + |θ|) ^ α :=
          Real.rpow_le_rpow hn0 (by rw [hx]; linarith [neg_abs_le θ]) hα₀.le
      _ ≤ _ := Real.rpow_add_le_add_rpow hx0.le (abs_nonneg _) hα₀.le hα₁.le
  rw [abs_le]
  constructor <;> linarith

private lemma incr_asymp (β : ℝ) :
    Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1) ^ β - (k : ℝ) ^ β) / (k : ℝ) ^ (β - 1)) atTop (𝓝 β) := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ β) β 1 := by
    simpa using Real.hasDerivAt_rpow_const (x := 1) (p := β) (Or.inl one_ne_zero)
  have h2 := hasDerivAt_iff_tendsto_slope_zero.1 h1
  have h3 : Tendsto (fun k : ℕ ↦ ((k : ℝ))⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_nhds_zero_nat, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with k hk
    have : (0 : ℝ) < k := by exact_mod_cast hk
    exact (inv_pos.2 this).ne'
  refine (h2.comp h3).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h4 := (Real.rpow_pos_of_pos hk0 β).ne'
  have h5 : (1 + (k : ℝ)⁻¹) ^ β = ((k : ℝ) + 1) ^ β / (k : ℝ) ^ β := by
    rw [← Real.div_rpow (by positivity) hk0.le]
    congr 1
    field_simp
  simp only [Function.comp_apply, inv_inv, smul_eq_mul, Real.one_rpow]
  rw [h5, Real.rpow_sub_one hk0.ne']
  field_simp

private lemma sum_asymp {β L : ℝ} {f : ℕ → ℝ} (hβ : 0 < β)
    (h : Tendsto (fun k : ℕ ↦ f k / (k : ℝ) ^ (β - 1)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, f k) / (n : ℝ) ^ β) atTop (𝓝 (L / β)) := by
  set g : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ β - (k : ℝ) ^ β with hg
  have hg0 : 0 ≤ g := fun k ↦ sub_nonneg.2
    (Real.rpow_le_rpow (Nat.cast_nonneg k) (by linarith) hβ.le)
  have hgs : ∀ n : ℕ, ∑ k ∈ Finset.range n, g k = (n : ℝ) ^ β := by
    intro n
    have := Finset.sum_range_sub (fun k : ℕ ↦ (k : ℝ) ^ β) n
    simpa [hg, Real.zero_rpow hβ.ne'] using this
  have h1 : Tendsto (fun k ↦ f k / g k) atTop (𝓝 (L / β)) := by
    refine (h.div (incr_asymp β) hβ.ne').congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have h4 := (Real.rpow_pos_of_pos hk0 (β - 1)).ne'
    simp only [Pi.div_apply, hg]
    exact div_div_div_cancel_right₀ h4 _ _
  have hgpos : ∀ᶠ k in atTop, 0 < g k := by
    filter_upwards with k
    exact sub_pos.2 (Real.rpow_lt_rpow (Nat.cast_nonneg k) (by linarith) hβ)
  have h2 : (fun k ↦ f k - L / β * g k) =o[atTop] g := by
    refine (Asymptotics.isLittleO_iff_tendsto' ?_).2 ?_
    · filter_upwards [hgpos] with k hk h0
      exact absurd h0 hk.ne'
    · have h3 := h1.sub_const (L / β)
      rw [sub_self] at h3
      refine h3.congr' ?_
      filter_upwards [hgpos] with k hk
      field_simp
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ β) atTop atTop :=
    (tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop
  have h3 := h2.sum_range hg0 (by simpa only [hgs] using hn)
  simp only [hgs] at h3
  have h4 := h3.tendsto_div_nhds_zero.add_const (L / β)
  rw [zero_add] at h4
  refine h4.congr' ?_
  filter_upwards [hn.eventually_gt_atTop 0] with n hn0
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hgs]
  field_simp
  ring

private lemma incr_ratio {β L : ℝ} {f : ℕ → ℝ} (hβ : β ≠ 0)
    (h : Tendsto (fun k : ℕ ↦ f k / (k : ℝ) ^ (β - 1)) atTop (𝓝 L)) :
    Tendsto (fun k : ℕ ↦ f k / |((k : ℝ) + 1) ^ β - (k : ℝ) ^ β|) atTop (𝓝 (L / |β|)) := by
  refine (h.div (incr_asymp β).abs (abs_ne_zero.2 hβ)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h4 := Real.rpow_pos_of_pos hk0 (β - 1)
  simp only [Pi.div_apply]
  rw [abs_div, abs_of_pos h4]
  exact div_div_div_cancel_right₀ h4.ne' _ _

private lemma sum_incr_neg {β : ℝ} (hβ : β < 0) {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m) :
    ∑ k ∈ Finset.Ico n m, |((k : ℝ) + 1) ^ β - (k : ℝ) ^ β| = (n : ℝ) ^ β - (m : ℝ) ^ β := by
  have h1 : ∀ k ∈ Finset.Ico n m, |((k : ℝ) + 1) ^ β - (k : ℝ) ^ β| =
      -(((k + 1 : ℕ) : ℝ) ^ β - (k : ℝ) ^ β) := by
    intro k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hn.trans_le (Finset.mem_Ico.1 hk).1
    push_cast
    exact abs_of_nonpos (sub_nonpos.2 (Real.rpow_le_rpow_of_nonpos hk0 (by linarith) hβ.le))
  rw [Finset.sum_congr rfl h1, Finset.sum_neg_distrib,
    Finset.sum_Ico_eq_sub _ hnm, Finset.sum_range_sub (fun k : ℕ ↦ (k : ℝ) ^ β),
    Finset.sum_range_sub (fun k : ℕ ↦ (k : ℝ) ^ β)]
  ring

private lemma sum_incr_pos {β : ℝ} (hβ : 0 < β) {n m : ℕ} (hnm : n ≤ m) :
    ∑ k ∈ Finset.Ico n m, |((k : ℝ) + 1) ^ β - (k : ℝ) ^ β| = (m : ℝ) ^ β - (n : ℝ) ^ β := by
  have h1 : ∀ k ∈ Finset.Ico n m, |((k : ℝ) + 1) ^ β - (k : ℝ) ^ β| =
      ((k + 1 : ℕ) : ℝ) ^ β - (k : ℝ) ^ β := by
    intro k hk
    push_cast
    exact abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow (Nat.cast_nonneg k) (by linarith) hβ.le))
  rw [Finset.sum_congr rfl h1,
    Finset.sum_Ico_eq_sub _ hnm, Finset.sum_range_sub (fun k : ℕ ↦ (k : ℝ) ^ β),
    Finset.sum_range_sub (fun k : ℕ ↦ (k : ℝ) ^ β)]
  ring

private lemma tail_sum_asymp {β c : ℝ} {u : ℕ → ℝ} {N : ℕ → ℕ} (hβ : β < 0) (hN : ∀ n, n ≤ N n)
    (hN' : Tendsto (fun n : ℕ ↦ (N n : ℝ) ^ β / (n : ℝ) ^ β) atTop (𝓝 0))
    (h : Tendsto (fun k : ℕ ↦ u k / |((k : ℝ) + 1) ^ β - (k : ℝ) ^ β|) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Ico n (N n), u k) / (n : ℝ) ^ β) atTop (𝓝 c) := by
  have h1 : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Ico n (N n), u k) / (n : ℝ) ^ β -
      c * (1 - (N n : ℝ) ^ β / (n : ℝ) ^ β)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 h (ε / 2) (half_pos hε)
    refine ⟨max K 1, fun n hn ↦ ?_⟩
    have hn1 : 0 < n := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hn)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hnβ := Real.rpow_pos_of_pos hn0 β
    have hNβ : 0 ≤ (N n : ℝ) ^ β := Real.rpow_nonneg (Nat.cast_nonneg _) β
    have h2 : |∑ k ∈ Finset.Ico n (N n), (u k - c * |((k : ℝ) + 1) ^ β - (k : ℝ) ^ β|)| ≤
        ε / 2 * ((n : ℝ) ^ β - (N n : ℝ) ^ β) := by
      rw [← sum_incr_neg hβ hn1 (hN n), Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
      have hk1 := (Finset.mem_Ico.1 hk).1
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hn1.trans_le hk1
      have h3 := hK k ((le_max_left _ _).trans (hn.trans hk1))
      have h4 : 0 < |((k : ℝ) + 1) ^ β - (k : ℝ) ^ β| := by
        refine abs_pos.2 (sub_ne_zero.2 (Real.rpow_lt_rpow_of_neg hk0 (by linarith) hβ).ne)
      rw [Real.dist_eq] at h3
      have h5 : u k - c * |((k : ℝ) + 1) ^ β - (k : ℝ) ^ β| =
          (u k / |((k : ℝ) + 1) ^ β - (k : ℝ) ^ β| - c) * |((k : ℝ) + 1) ^ β - (k : ℝ) ^ β| := by
        field_simp
      rw [h5, abs_mul, abs_abs]
      gcongr
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_incr_neg hβ hn1 (hN n)] at h2
    rw [Real.dist_eq, sub_zero]
    have h6 : (∑ k ∈ Finset.Ico n (N n), u k) / (n : ℝ) ^ β -
        c * (1 - (N n : ℝ) ^ β / (n : ℝ) ^ β) =
        (∑ k ∈ Finset.Ico n (N n), u k - c * ((n : ℝ) ^ β - (N n : ℝ) ^ β)) / (n : ℝ) ^ β := by
      field_simp
    rw [h6, abs_div, abs_of_pos hnβ, div_lt_iff₀ hnβ]
    refine h2.trans_lt ?_
    have : ε / 2 * ((n : ℝ) ^ β - (N n : ℝ) ^ β) ≤ ε / 2 * (n : ℝ) ^ β := by
      gcongr; linarith
    nlinarith
  have h2 : Tendsto (fun n : ℕ ↦ c * (1 - (N n : ℝ) ^ β / (n : ℝ) ^ β)) atTop (𝓝 c) := by
    simpa using (hN'.const_sub 1).const_mul c
  simpa using h1.add h2

private lemma log_mul_rpow_tendsto {ρ β : ℝ} (h : ρ < β) (C : ℝ) :
    Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ ρ * Real.log n / (n : ℝ) ^ β) atTop (𝓝 0) := by
  have h1 := (isLittleO_log_rpow_atTop (sub_pos.2 h)).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop
  have h2 := h1.const_mul C
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h3 := (Real.rpow_pos_of_pos hn0 ρ).ne'
  have h4 := (Real.rpow_pos_of_pos hn0 β).ne'
  simp only [Function.comp_apply]
  rw [Real.rpow_sub hn0]
  field_simp

private lemma small_fwd {ρ β C : ℝ} {r : ℕ → ℝ} (hρ : 0 ≤ ρ) (h : ρ < β)
    (hr : ∀ k : ℕ, 1 ≤ k → r k ^ 2 ≤ C * (k : ℝ) ^ ρ) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ k < n, r k ^ 2 * Real.log n ≤ δ * (n : ℝ) ^ β := by
  intro δ hδ
  have h1 := (log_mul_rpow_tendsto h (max C (r 0 ^ 2))).eventually_le_const hδ
  filter_upwards [h1, eventually_ge_atTop 1] with n hn hn1 k hk
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0' : (0 : ℝ) < n := by linarith
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hn0' β)] at hn
  refine le_trans ?_ hn
  refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg hn0)
  have hM : 0 ≤ max C (r 0 ^ 2) := (sq_nonneg _).trans (le_max_right _ _)
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · calc r 0 ^ 2 ≤ max C (r 0 ^ 2) := le_max_right _ _
      _ ≤ max C (r 0 ^ 2) * (n : ℝ) ^ ρ := le_mul_of_one_le_right hM (Real.one_le_rpow hn0 hρ)
  · have h2 : (0 : ℝ) ≤ (k : ℝ) ^ ρ := Real.rpow_nonneg (Nat.cast_nonneg k) ρ
    calc r k ^ 2 ≤ C * (k : ℝ) ^ ρ := hr k hk0
      _ ≤ max C (r 0 ^ 2) * (k : ℝ) ^ ρ := by gcongr; exact le_max_left _ _
      _ ≤ max C (r 0 ^ 2) * (n : ℝ) ^ ρ := by gcongr

private lemma small_tail {ρ β C : ℝ} {r : ℕ → ℝ} (hρ : ρ ≤ 0) (h : ρ < β) (hC : 0 ≤ C)
    (hr : ∀ k : ℕ, 1 ≤ k → r k ^ 2 ≤ C * (k : ℝ) ^ ρ) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ k, n ≤ k → r k ^ 2 * Real.log n ≤
      δ * (n : ℝ) ^ β := by
  intro δ hδ
  have h1 := (log_mul_rpow_tendsto h C).eventually_le_const hδ
  filter_upwards [h1, eventually_ge_atTop 1] with n hn hn1 k hk
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0' : (0 : ℝ) < n := by linarith
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hn0' β)] at hn
  refine le_trans ?_ hn
  refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg hn0)
  refine (hr k (hn1.trans hk)).trans (mul_le_mul_of_nonneg_left ?_ hC)
  exact Real.rpow_le_rpow_of_nonpos hn0' (by exact_mod_cast hk) hρ

section Upper

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {F : Filtration ℕ m0}
  {e u : ℕ → Ω → ℝ} {r : ℕ → ℝ} {β : ℝ}

private lemma inc_nonneg (β : ℝ) (k : ℕ) : 0 ≤ inc β k := abs_nonneg _

private lemma summable_exp_log {η : ℝ} (hη : 0 < η) :
    Summable fun j : ℕ ↦ Real.exp (-((1 + η) * Real.log j)) := by
  have h1 : Summable fun j : ℕ ↦ 1 / (j : ℝ) ^ (1 + η) :=
    Real.summable_one_div_nat_rpow.2 (by linarith)
  refine (summable_nat_add_iff 1).1 (((summable_nat_add_iff 1).2 h1).congr fun j ↦ ?_)
  have hj : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  rw [Real.rpow_def_of_pos hj, one_div, ← Real.exp_neg]
  congr 1
  ring

namespace Diffs

/-- The cut at conditional variances below `c₀ inc β`. -/
private lemma cut_le [IsProbabilityMeasure μ] (D : Diffs μ F e u r) (β c₀ : ℝ) :
    Diffs μ F (fun k ↦ {ω | u k ω ≤ c₀ * inc β k}.indicator (e k))
      (fun k ↦ {ω | u k ω ≤ c₀ * inc β k}.indicator (u k)) r :=
  D.cut fun k ↦ @measurableSet_le _ _ _ _ _ (F k) _ _ _ _ _ (D.mu k).measurable measurable_const

private lemma cut_le_bound {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (k : ℕ) (ω : Ω) :
    {ω | u k ω ≤ c₀ * inc β k}.indicator (u k) ω ≤ c₀ * inc β k := by
  by_cases h : u k ω ≤ c₀ * inc β k
  · rw [Set.indicator_of_mem (show ω ∈ {ω | u k ω ≤ c₀ * inc β k} from h)]
    exact h
  · rw [Set.indicator_of_notMem (show ω ∉ {ω | u k ω ≤ c₀ * inc β k} from h)]
    exact mul_nonneg hc₀ (inc_nonneg β k)

/-- The maximal inequality along a sequence of blocks `[m j, n j)`, with `log j` as exponent. -/
private lemma block_max [IsProbabilityMeasure μ] (D : Diffs μ F e u r) {m n : ℕ → ℕ} {V : ℕ → ℝ}
    {U : ℕ → ℝ} {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1) (hU : ∀ k ω, u k ω ≤ U k) (hU0 : ∀ k, 0 ≤ U k)
    (hV0 : ∀ᶠ j in atTop, 0 < V j)
    (hV : ∀ᶠ j in atTop, ∀ i, i ≤ n j → ∑ k ∈ Finset.Ico (m j) i, U k ≤ V j)
    (hr : ∀ᶠ j : ℕ in atTop, ∀ k, m j ≤ k → k < n j → r k ^ 2 * Real.log j ≤ η ^ 2 / 2 * V j) :
    ∀ᵐ ω ∂μ, ∀ᶠ j : ℕ in atTop, ∀ i, m j ≤ i → i ≤ n j →
      ∑ k ∈ Finset.Ico (m j) i, e k ω ≤ (1 + η) * √(2 * Real.log j * V j) := by
  have h1 := bc_one (μ := μ) (E := fun j ↦ {ω | ∃ i, m j ≤ i ∧ (1 + η) * √(2 * Real.log j * V j) <
    ∑ k ∈ Finset.Ico (m j) i, (if k < n j then e k ω else 0)})
    (p := fun j ↦ Real.exp (-((1 + η) * Real.log j))) ?_ (summable_exp_log hη0)
  · filter_upwards [h1] with ω hω
    filter_upwards [hω] with j hj i hi hin
    simp only [not_exists, not_and, not_lt] at hj
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k hk ↦ ?_)) (hj i hi)
    rw [ite_eq_left ((Finset.mem_Ico.1 hk).2.trans_le hin)]
  · filter_upwards [hV0, hV, hr, eventually_ge_atTop 2] with j h2 h3 h4 hj
    have hj1 : 0 < Real.log j := Real.log_pos (by exact_mod_cast (by omega : 1 < j))
    refine (D.restrict (n j)).max_ineq (m := m j) (U := fun k ↦ if k < n j then U k else 0)
      hη0 hη hj1 h2 (fun k _ ω ↦ ?_) (fun i ↦ ?_) (fun k hk ↦ ?_)
    · by_cases h : k < n j
      · simpa [h] using hU k ω
      · simp [h]
    · rcases le_total i (n j) with h5 | h5
      · refine le_trans (le_of_eq (Finset.sum_congr rfl fun k hk ↦ ?_)) (h3 i h5)
        rw [ite_eq_left ((Finset.mem_Ico.1 hk).2.trans_le h5)]
      · rw [← Finset.sum_filter]
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ ↦ hU0 k)
          (h3 (n j) le_rfl)
        intro k hk
        rw [Finset.mem_filter, Finset.mem_Ico] at hk
        exact Finset.mem_Ico.2 ⟨hk.1.1, hk.2⟩
    · by_cases h : k < n j
      · simp only [h, ite_true]
        linarith [h4 k hk h]
      · simp only [h, ite_false]
        have : 0 ≤ η ^ 2 * V j := by positivity
        simpa using this

/-- Upper half of the law of the iterated logarithm for sums of growing variance. -/
private lemma upper_fwd [IsProbabilityMeasure μ] (D : Diffs μ F e u r) (hβ : 0 < β)
    (hr : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ k < n, r k ^ 2 * Real.log n ≤ δ * (n : ℝ) ^ β)
    {c₀ a : ℝ} (hc₀ : 0 < c₀) (ha : c₀ < a) :
    ∀ᵐ ω ∂μ, (∀ᶠ k in atTop, u k ω ≤ c₀ * inc β k) →
      ∀ᶠ n in atTop, ∑ k ∈ Finset.range n, e k ω ≤ √(2 * (a * lil β n)) := by
  obtain ⟨a', ha1, ha2⟩ := exists_between ha
  obtain ⟨η, hη0, hη1, hη⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ (1 + η) ^ 3 * c₀ < a' := by
    refine ⟨min 1 ((a' / c₀ - 1) / 8), ?_, min_le_left _ _, ?_⟩
    · have : 1 < a' / c₀ := (one_lt_div hc₀).2 ha1
      exact lt_min one_pos (by linarith)
    · set η := min 1 ((a' / c₀ - 1) / 8)
      have h1 : η ≤ 1 := min_le_left _ _
      have h2 : η ≤ (a' / c₀ - 1) / 8 := min_le_right _ _
      have h0 : 0 < η := by
        have : 1 < a' / c₀ := (one_lt_div hc₀).2 ha1
        exact lt_min one_pos (by linarith)
      have h3 : (1 + η) ^ 3 ≤ 1 + 7 * η := by nlinarith [mul_pos h0 h0]
      have h4 : 1 + 7 * η < a' / c₀ := by linarith
      exact (lt_div_iff₀ hc₀).1 (h3.trans_lt h4)
  set q : ℝ := (1 + η) ^ (1 / β) with hq
  have hq1 : 1 < q := Real.one_lt_rpow (by linarith) (by positivity)
  have hqβ : q ^ β = 1 + η := by
    rw [hq, ← Real.rpow_mul (by linarith)]
    simp [hβ.ne']
  set A : ℕ → Set Ω := fun k ↦ {ω | u k ω ≤ c₀ * inc β k} with hA
  have hN : ∀ j, (0 : ℝ) < (grid q j : ℝ) ^ β := fun j ↦
    Real.rpow_pos_of_pos (by exact_mod_cast grid_pos hq1 j) β
  have h1 := (D.cut_le β c₀).block_max (m := fun _ ↦ 0) (n := fun j ↦ grid q (j + 1))
    (V := fun j ↦ c₀ * (grid q (j + 1) : ℝ) ^ β) (U := fun k ↦ c₀ * inc β k) hη0 hη1
    (fun k ω ↦ cut_le_bound hc₀.le k ω) (fun k ↦ mul_nonneg hc₀.le (inc_nonneg β k))
    (Eventually.of_forall fun j ↦ mul_pos hc₀ (hN _))
    (Eventually.of_forall fun j i hi ↦ by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hc₀.le
      have h2 := sum_incr_pos hβ (Nat.zero_le i)
      rw [Nat.cast_zero, Real.zero_rpow hβ.ne', sub_zero] at h2
      refine (le_of_eq h2).trans (Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ hβ.le)
      exact_mod_cast hi)
    (by
      have h2 := (grid_atTop hq1).comp (tendsto_add_atTop_nat 1) |>.eventually
        (hr (η ^ 2 * c₀ / 4) (by positivity))
      filter_upwards [h2, (tendsto_add_atTop_nat 1).eventually (grid_log_le hq1),
        eventually_ge_atTop 1] with j h3 h4 hj k _ hk
      have h5 := h3 k hk
      have h6 : Real.log j ≤ 2 * Real.log (grid q (j + 1)) := by
        refine le_trans (Real.log_le_log (by exact_mod_cast hj) ?_) h4
        push_cast; linarith
      calc r k ^ 2 * Real.log j ≤ r k ^ 2 * (2 * Real.log (grid q (j + 1))) := by gcongr
        _ = 2 * (r k ^ 2 * Real.log (grid q (j + 1))) := by ring
        _ ≤ 2 * (η ^ 2 * c₀ / 4 * (grid q (j + 1) : ℝ) ^ β) :=
          mul_le_mul_of_nonneg_left h5 zero_le_two
        _ = _ := by ring)
  filter_upwards [h1] with ω hω hev
  -- the cut changes the sums by a bounded amount
  obtain ⟨K, hK⟩ := eventually_atTop.1 hev
  set d : ℝ := ∑ k ∈ Finset.range K, (e k ω - (A k).indicator (e k) ω) with hd
  have hdiff : ∀ n, K ≤ n → ∑ k ∈ Finset.range n, e k ω =
      ∑ k ∈ Finset.range n, (A k).indicator (e k) ω + d := by
    intro n hn
    have h2 : ∑ k ∈ Finset.range n, (e k ω - (A k).indicator (e k) ω) = d := by
      refine (Finset.sum_subset (Finset.range_subset_range.2 hn) fun k _ hk ↦ ?_).symm
      rw [Finset.mem_range, not_lt] at hk
      rw [Set.indicator_of_mem (show ω ∈ A k from hK k hk), sub_self]
    rw [Finset.sum_sub_distrib] at h2
    linarith
  have hcmp := le_of_ratio (grid_lil' hq1 β) (show q ^ β < a' / ((1 + η) ^ 2 * c₀) by
      rw [hqβ, lt_div_iff₀ (by positivity)]
      calc (1 + η) * ((1 + η) ^ 2 * c₀) = (1 + η) ^ 3 * c₀ := by ring
        _ < a' := hη)
    ((grid_atTop hq1).eventually (lil_pos β))
  have h2 := grid_cover hq1 (hω.and (hcmp.and ((grid_atTop hq1).eventually_ge_atTop 3)))
  have hlim : Tendsto (fun n : ℕ ↦ √(lil β n)) atTop atTop := by
    refine Real.tendsto_sqrt_atTop.comp ?_
    exact ((tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop).atTop_mul_atTop₀
      (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have hgap : 0 < √(2 * a) - √(2 * a') :=
    sub_pos.2 (Real.sqrt_lt_sqrt (by linarith) (by linarith))
  have h3 := (hlim.const_mul_atTop hgap).eventually_ge_atTop d
  filter_upwards [h2, h3, eventually_ge_atTop K, lil_pos β] with n hn hn2 hn3 hn4
  obtain ⟨j, ⟨h4, h5, h6⟩, h7, h8⟩ := hn
  have h9 := h4 n (Nat.zero_le n) h8
  rw [← Finset.range_eq_Ico] at h9
  have h10 : (1 + η) * √(2 * Real.log j * (c₀ * (grid q (j + 1) : ℝ) ^ β)) ≤
      √(2 * a') * √(lil β n) := by
    rw [← Real.sqrt_mul (by linarith)]
    refine Real.le_sqrt_of_sq_le ?_
    have h11 : lil β (grid q j) ≤ lil β n := lil_mono hβ.le h6 h7
    rcases le_total (2 * Real.log j * (c₀ * (grid q (j + 1) : ℝ) ^ β)) 0 with h12 | h12
    · rw [Real.sqrt_eq_zero_of_nonpos h12]
      have : 0 ≤ 2 * a' * lil β n := mul_nonneg (by linarith) hn4.le
      simpa using this
    · rw [mul_pow, Real.sq_sqrt h12]
      calc (1 + η) ^ 2 * (2 * Real.log j * (c₀ * (grid q (j + 1) : ℝ) ^ β))
          = 2 * ((1 + η) ^ 2 * c₀) * ((grid q (j + 1) : ℝ) ^ β * Real.log j) := by ring
        _ ≤ 2 * ((1 + η) ^ 2 * c₀) * (a' / ((1 + η) ^ 2 * c₀) * lil β (grid q j)) := by gcongr
        _ = 2 * a' * lil β (grid q j) := by field_simp
        _ ≤ 2 * a' * lil β n := by
          have : 0 ≤ 2 * a' := by linarith
          gcongr
  rw [hdiff n hn3]
  have h11 : √(2 * (a * lil β n)) = √(2 * a) * √(lil β n) := by
    rw [← mul_assoc, Real.sqrt_mul (by linarith)]
  rw [h11]
  have h12 := h9.trans h10
  nlinarith

/-- Upper half of the law of the iterated logarithm for tails of a convergent sum. -/
private lemma upper_tail [IsProbabilityMeasure μ] (D : Diffs μ F e u r) (hβ : β < 0)
    (hr : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ k, n ≤ k →
      r k ^ 2 * Real.log n ≤ δ * (n : ℝ) ^ β)
    {c₀ a : ℝ} (hc₀ : 0 < c₀) (ha : c₀ < a) :
    ∀ᵐ ω ∂μ, (∀ᶠ k in atTop, u k ω ≤ c₀ * inc β k) → ∀ R : ℕ → ℝ,
      (∀ n, Tendsto (fun N ↦ ∑ k ∈ Finset.Ico n N, e k ω) atTop (𝓝 (R n))) →
      ∀ᶠ n in atTop, R n ≤ √(2 * (a * lil β n)) := by
  obtain ⟨a', ha1, ha2⟩ := exists_between ha
  have ha'0 : 0 < a' := hc₀.trans ha1
  have hgap : 0 < √a - √a' := sub_pos.2 (Real.sqrt_lt_sqrt ha'0.le ha2)
  set δ : ℝ := (√a - √a') ^ 2 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨η, hη0, hη1, hη, hη'⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ (1 + η) ^ 3 * c₀ < a' ∧
      (1 + η) ^ 2 * c₀ * η < δ := by
    have h7 : 1 < a' / c₀ := (one_lt_div hc₀).2 ha1
    have h0 : 0 < min (min 1 ((a' / c₀ - 1) / 8)) (δ / (8 * c₀)) :=
      lt_min (lt_min one_pos (by linarith)) (by positivity)
    refine ⟨min (min 1 ((a' / c₀ - 1) / 8)) (δ / (8 * c₀)), h0,
      (min_le_left _ _).trans (min_le_left _ _), ?_, ?_⟩
    all_goals
      set η := min (min 1 ((a' / c₀ - 1) / 8)) (δ / (8 * c₀))
      have h1 : η ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
      have h2 : η ≤ (a' / c₀ - 1) / 8 := (min_le_left _ _).trans (min_le_right _ _)
      have h3 : η ≤ δ / (8 * c₀) := min_le_right _ _
    · have h3 : (1 + η) ^ 3 ≤ 1 + 7 * η := by nlinarith [mul_pos h0 h0]
      have h4 : 1 + 7 * η < a' / c₀ := by linarith
      exact (lt_div_iff₀ hc₀).1 (h3.trans_lt h4)
    · have h4 : (1 + η) ^ 2 ≤ 4 := by nlinarith
      have h5 : c₀ * η ≤ δ / 8 := by
        calc c₀ * η ≤ c₀ * (δ / (8 * c₀)) := by gcongr
          _ = δ / 8 := by field_simp
      have h6 : 0 < c₀ * η := mul_pos hc₀ h0
      calc (1 + η) ^ 2 * c₀ * η = (1 + η) ^ 2 * (c₀ * η) := by ring
        _ ≤ 4 * (δ / 8) := by gcongr
        _ < δ := by linarith
  set q : ℝ := (1 + η) ^ (-(1 / β)) with hq
  have hβ' : 0 < -(1 / β) := by
    rw [← div_neg]
    exact div_pos one_pos (neg_pos.2 hβ)
  have hq1 : 1 < q := Real.one_lt_rpow (by linarith) hβ'
  have hq0 : 0 < q := by linarith
  have hqβ : q ^ β = (1 + η)⁻¹ := by
    rw [hq, ← Real.rpow_mul (by linarith), show -(1 / β) * β = -1 by
      rw [neg_mul, one_div, inv_mul_cancel₀ hβ.ne],
      Real.rpow_neg_one]
  have hqβ1 : q ^ β < 1 := by rw [hqβ]; exact inv_lt_one_of_one_lt₀ (by linarith)
  set A : ℕ → Set Ω := fun k ↦ {ω | u k ω ≤ c₀ * inc β k} with hA
  have hN : ∀ j, (0 : ℝ) < (grid q j : ℝ) ^ β := fun j ↦
    Real.rpow_pos_of_pos (by exact_mod_cast grid_pos hq1 j) β
  have D' := D.cut_le β c₀
  have hrat := grid_rpow hq1 β
  have hrat' : ∀ᶠ j in atTop, (1 - q ^ β) / 2 * (grid q j : ℝ) ^ β ≤
      (grid q j : ℝ) ^ β - (grid q (j + 1) : ℝ) ^ β := by
    filter_upwards [hrat.eventually_lt_const (show q ^ β < (1 + q ^ β) / 2 by linarith)] with j hj
    rw [div_lt_iff₀ (hN j)] at hj
    linarith
  have hrj : ∀ δ : ℝ, 0 < δ → ∀ᶠ j : ℕ in atTop, ∀ k, grid q j ≤ k →
      r k ^ 2 * Real.log j ≤ δ * (grid q j : ℝ) ^ β := by
    intro δ hδ
    filter_upwards [(grid_atTop hq1).eventually (hr (δ / 2) (by positivity)),
      grid_log_le hq1] with j h3 h4 k hk
    calc r k ^ 2 * Real.log j ≤ r k ^ 2 * (2 * Real.log (grid q j)) := by gcongr
      _ = 2 * (r k ^ 2 * Real.log (grid q j)) := by ring
      _ ≤ 2 * (δ / 2 * (grid q j : ℝ) ^ β) := mul_le_mul_of_nonneg_left (h3 k hk) zero_le_two
      _ = _ := by ring
  have hsum : ∀ j i, grid q j ≤ i → ∑ k ∈ Finset.Ico (grid q j) i, c₀ * inc β k =
      c₀ * ((grid q j : ℝ) ^ β - (i : ℝ) ^ β) := by
    intro j i hi
    rw [← Finset.mul_sum]
    congr 1
    exact sum_incr_neg hβ (grid_pos hq1 j) hi
  have hsum' : ∀ j i, ∑ k ∈ Finset.Ico (grid q j) i, c₀ * inc β k ≤ c₀ * (grid q j : ℝ) ^ β := by
    intro j i
    rcases le_total (grid q j) i with hi | hi
    · rw [hsum j i hi]
      refine mul_le_mul_of_nonneg_left ?_ hc₀.le
      linarith [Real.rpow_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ i) β]
    · rw [Finset.Ico_eq_empty_of_le hi, Finset.sum_empty]
      exact (mul_pos hc₀ (hN j)).le
  -- the block starting at `grid q j`, for all horizons at once
  have h1 := bc_one (μ := μ) (E := fun j ↦ {ω | ∃ i, grid q j ≤ i ∧
    (1 + η) * √(2 * Real.log j * (c₀ * (grid q j : ℝ) ^ β)) <
      ∑ k ∈ Finset.Ico (grid q j) i, (A k).indicator (e k) ω})
    (p := fun j ↦ Real.exp (-((1 + η) * Real.log j))) (by
      filter_upwards [hrj (η ^ 2 / 2 * c₀) (by positivity), eventually_ge_atTop 2] with j h4 hj
      have hj1 : 0 < Real.log j := Real.log_pos (by exact_mod_cast (by omega : 1 < j))
      refine D'.max_ineq (m := grid q j) (U := fun k ↦ c₀ * inc β k)
        hη0 hη1 hj1 (mul_pos hc₀ (hN j)) (fun k _ ω ↦ cut_le_bound hc₀.le k ω)
        (hsum' j) (fun k hk ↦ ?_)
      linarith [h4 k hk]) (summable_exp_log hη0)
  have h2 := D'.neg.block_max (m := grid q) (n := fun j ↦ grid q (j + 1))
    (V := fun j ↦ c₀ * ((grid q j : ℝ) ^ β - (grid q (j + 1) : ℝ) ^ β))
    (U := fun k ↦ c₀ * inc β k) hη0 hη1
    (fun k ω ↦ cut_le_bound hc₀.le k ω) (fun k ↦ mul_nonneg hc₀.le (inc_nonneg β k))
    (by
      filter_upwards [hrat'] with j hj
      refine mul_pos hc₀ (lt_of_lt_of_le (mul_pos (by linarith) (hN j)) hj))
    (by
      filter_upwards [hrat'] with j hj i hi
      have h4 : 0 ≤ (grid q j : ℝ) ^ β - (grid q (j + 1) : ℝ) ^ β :=
        (mul_pos (by linarith) (hN j)).le.trans hj
      rcases le_total (grid q j) i with hi' | hi'
      · rw [hsum j i hi']
        refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) hc₀.le
        exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (grid_pos hq1 j).trans_le hi')
          (by exact_mod_cast hi) hβ.le
      · rw [Finset.Ico_eq_empty_of_le hi', Finset.sum_empty]
        exact mul_nonneg hc₀.le h4)
    (by
      filter_upwards [hrj (η ^ 2 / 2 * c₀ * ((1 - q ^ β) / 2)) (by
        have : 0 < 1 - q ^ β := by linarith
        positivity), hrat'] with j h4 h5 k hk _
      refine (h4 k hk).trans ?_
      calc η ^ 2 / 2 * c₀ * ((1 - q ^ β) / 2) * (grid q j : ℝ) ^ β
          = η ^ 2 / 2 * c₀ * ((1 - q ^ β) / 2 * (grid q j : ℝ) ^ β) := by ring
        _ ≤ η ^ 2 / 2 * c₀ * ((grid q j : ℝ) ^ β - (grid q (j + 1) : ℝ) ^ β) := by gcongr
        _ = _ := by ring)
  filter_upwards [h1, h2] with ω hω1 hω2 hev R hR
  obtain ⟨K, hK⟩ := eventually_atTop.1 hev
  have hcut : ∀ m i, K ≤ m → ∑ k ∈ Finset.Ico m i, (A k).indicator (e k) ω =
      ∑ k ∈ Finset.Ico m i, e k ω := fun m i hm ↦
    Finset.sum_congr rfl fun k hk ↦
      Set.indicator_of_mem (show ω ∈ A k from hK k (hm.trans (Finset.mem_Ico.1 hk).1)) _
  -- comparisons with the normalization at `n ≤ grid q (j + 1)`
  have hcmp1 : ∀ᶠ j : ℕ in atTop, (1 + η) ^ 2 * c₀ * ((grid q j : ℝ) ^ β * Real.log j) ≤
      a' * ((grid q (j + 1) : ℝ) ^ β * Real.log (Real.log (grid q j))) := by
    have h3 := (grid_lil hq1 β).div hrat (by positivity)
    have h4 := le_of_ratio (X := fun j : ℕ ↦ (grid q j : ℝ) ^ β * Real.log j)
      (Y := fun j ↦ (grid q (j + 1) : ℝ) ^ β * Real.log (Real.log (grid q j)))
      (l := 1 / q ^ β) (A := a' / ((1 + η) ^ 2 * c₀)) (h3.congr' (by
        filter_upwards [(grid_atTop hq1).eventually loglog_pos] with j hj
        have h5 := (hN j).ne'
        have h6 := (hN (j + 1)).ne'
        simp only [Pi.div_apply, lil]
        field_simp)) (by
        rw [hqβ, one_div, inv_inv, lt_div_iff₀ (by positivity)]
        calc (1 + η) * ((1 + η) ^ 2 * c₀) = (1 + η) ^ 3 * c₀ := by ring
          _ < a' := hη) (by
        filter_upwards [(grid_atTop hq1).eventually loglog_pos] with j hj
        exact mul_pos (hN _) hj)
    filter_upwards [h4] with j hj
    calc _ ≤ (1 + η) ^ 2 * c₀ * (a' / ((1 + η) ^ 2 * c₀) *
          ((grid q (j + 1) : ℝ) ^ β * Real.log (Real.log (grid q j)))) := by gcongr
      _ = _ := by field_simp
  have hcmp2 : ∀ᶠ j : ℕ in atTop,
      (1 + η) ^ 2 * c₀ * (((grid q j : ℝ) ^ β - (grid q (j + 1) : ℝ) ^ β) * Real.log j) ≤
      δ * ((grid q (j + 1) : ℝ) ^ β * Real.log (Real.log (grid q j))) := by
    have h3 := ((grid_lil hq1 β).div hrat (by positivity)).sub
      ((grid_lil' hq1 β).div hrat (by positivity))
    have h4 := le_of_ratio
      (X := fun j : ℕ ↦ ((grid q j : ℝ) ^ β - (grid q (j + 1) : ℝ) ^ β) * Real.log j)
      (Y := fun j ↦ (grid q (j + 1) : ℝ) ^ β * Real.log (Real.log (grid q j)))
      (l := 1 / q ^ β - q ^ β / q ^ β) (A := δ / ((1 + η) ^ 2 * c₀)) (h3.congr' (by
        filter_upwards [(grid_atTop hq1).eventually loglog_pos] with j hj
        have h5 := (hN j).ne'
        have h6 := (hN (j + 1)).ne'
        simp only [Pi.div_apply, lil]
        field_simp)) (by
        rw [hqβ, div_self (by positivity), one_div, inv_inv, lt_div_iff₀ (by positivity)]
        linarith) (by
        filter_upwards [(grid_atTop hq1).eventually loglog_pos] with j hj
        exact mul_pos (hN _) hj)
    filter_upwards [h4] with j hj
    calc _ ≤ (1 + η) ^ 2 * c₀ * (δ / ((1 + η) ^ 2 * c₀) *
          ((grid q (j + 1) : ℝ) ^ β * Real.log (Real.log (grid q j)))) := by gcongr
      _ = _ := by field_simp
  have h3 := grid_cover hq1 (hω1.and (hω2.and (hcmp1.and (hcmp2.and
    (((grid_atTop hq1).eventually_ge_atTop (max 3 K)).and (eventually_ge_atTop 1))))))
  filter_upwards [h3] with n hn
  obtain ⟨j, ⟨h4, h5, h6, h7, h8, h8'⟩, h9, h10⟩ := hn
  have hj3 : 3 ≤ grid q j := (le_max_left _ _).trans h8
  have hjK : K ≤ grid q j := (le_max_right _ _).trans h8
  have hlogj : 0 ≤ Real.log j := Real.log_natCast_nonneg j
  -- the value at the grid point
  have h11 : R (grid q j) ≤ (1 + η) * √(2 * Real.log j * (c₀ * (grid q j : ℝ) ^ β)) := by
    refine le_of_tendsto (hR (grid q j)) ?_
    filter_upwards [eventually_ge_atTop (grid q j)] with i hi
    simp only [not_exists, not_and, not_lt] at h4
    rw [← hcut _ i hjK]
    exact h4 i hi
  have h12 : R n = R (grid q j) - ∑ k ∈ Finset.Ico (grid q j) n, e k ω := by
    refine tendsto_nhds_unique (hR n) (((hR (grid q j)).sub_const _).congr' ?_)
    filter_upwards [eventually_ge_atTop n] with i hi
    rw [← Finset.sum_Ico_consecutive _ h9 hi]
    ring
  have h13 : -∑ k ∈ Finset.Ico (grid q j) n, e k ω ≤
      (1 + η) * √(2 * Real.log j * (c₀ * ((grid q j : ℝ) ^ β - (grid q (j + 1) : ℝ) ^ β))) := by
    have := h5 n h9 h10
    rwa [Finset.sum_neg_distrib, hcut _ _ hjK] at this
  have hlil : (grid q (j + 1) : ℝ) ^ β * Real.log (Real.log (grid q j)) ≤ lil β n := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (grid_pos hq1 j).trans_le h9
    have h14 := loglog_mono hj3 h9
    have h15 : 0 ≤ Real.log (Real.log (grid q j)) := by
      refine Real.log_nonneg ?_
      have h16 : (3 : ℝ) ≤ grid q j := by exact_mod_cast hj3
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    refine mul_le_mul (Real.rpow_le_rpow_of_nonpos hn0 (by exact_mod_cast h10) hβ.le) h14 h15
      (Real.rpow_nonneg hn0.le β)
  have hsq : ∀ x y b : ℝ, 0 ≤ x → 0 ≤ b → (1 + η) ^ 2 * x ≤ b * y → y ≤ lil β n →
      (1 + η) * √(2 * x) ≤ √b * √(2 * lil β n) := by
    intro x y b hx hb hxy hy
    rw [← Real.sqrt_mul hb]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have : b * y ≤ b * lil β n := by gcongr
    linarith
  have h16 := hsq (Real.log j * (c₀ * (grid q j : ℝ) ^ β)) _ a'
    (mul_nonneg hlogj (mul_nonneg hc₀.le (hN j).le)) ha'0.le (by linarith) hlil
  have hnn : 0 ≤ (grid q j : ℝ) ^ β - (grid q (j + 1) : ℝ) ^ β := by
    refine sub_nonneg.2 (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast grid_pos hq1 j) ?_ hβ.le)
    exact_mod_cast grid_mono hq1 (Nat.le_succ j)
  have h17 := hsq
    (Real.log j * (c₀ * ((grid q j : ℝ) ^ β - (grid q (j + 1) : ℝ) ^ β))) _ δ
    (mul_nonneg hlogj (mul_nonneg hc₀.le hnn)) hδ0.le (by linarith) hlil
  have h18 : √δ = √a - √a' := Real.sqrt_sq hgap.le
  have h19 : √(2 * (a * lil β n)) = √a * √(2 * lil β n) := by
    rw [← Real.sqrt_mul (hc₀.trans ha).le]
    congr 1
    ring
  rw [h19, h12]
  rw [h18] at h17
  rw [← mul_assoc] at h16 h17
  nlinarith

end Diffs

end Upper

section Lower

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {F : Filtration ℕ m0}
  {e u : ℕ → Ω → ℝ} {r : ℕ → ℝ} {β : ℝ}

private lemma not_summable_half_exp :
    ¬ Summable fun j : ℕ ↦ 1 / 2 * Real.exp (-Real.log j) := by
  intro h
  have h1 := (h.mul_left 2)
  refine Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1
    (((summable_nat_add_iff 1).2 h1).congr fun j ↦ ?_))
  have hj : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  rw [Real.exp_neg, Real.exp_log hj]
  ring

namespace Diffs

/-- Infinitely many blocks of the grid carry a sum of almost maximal size. -/
private lemma lower_block [IsProbabilityMeasure μ] (D : Diffs μ F e u r) {N : ℕ → ℕ}
    (hN : Monotone N) (hNt : Tendsto N atTop atTop) {ε η c₀ : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hη0 : 0 < η) (hη : η ≤ ε ^ 2 / 30)
    (hc₀ : 0 < c₀) (hV : ∀ᶠ j in atTop, 0 < ∑ k ∈ Finset.Ico (N j) (N (j + 1)), inc β k)
    (hr : ∀ δ : ℝ, 0 < δ → ∀ᶠ j : ℕ in atTop, ∀ k ∈ Finset.Ico (N j) (N (j + 1)),
      r k ^ 2 * Real.log j ≤ δ * ∑ k ∈ Finset.Ico (N j) (N (j + 1)), inc β k) :
    ∀ᵐ ω ∂μ, (∀ᶠ k in atTop, (1 - η) * (c₀ * inc β k) ≤ u k ω ∧
        u k ω ≤ (1 + η) * (c₀ * inc β k)) →
      ∃ᶠ j : ℕ in atTop, (1 - ε) * √(2 * Real.log j / (1 + 4 * ε) *
        (c₀ * ∑ k ∈ Finset.Ico (N j) (N (j + 1)), inc β k)) ≤
          ∑ k ∈ Finset.Ico (N j) (N (j + 1)), e k ω := by
  set A : ℕ → Set Ω := fun k ↦ {ω | (1 - η) * (c₀ * inc β k) ≤ u k ω ∧
    u k ω ≤ (1 + η) * (c₀ * inc β k)} with hA
  have hAm : ∀ k, MeasurableSet[F k] (A k) := fun k ↦
    (@measurableSet_le _ _ _ _ _ (F k) _ _ _ _ _ measurable_const (D.mu k).measurable).inter
      (@measurableSet_le _ _ _ _ _ (F k) _ _ _ _ _ (D.mu k).measurable measurable_const)
  set V : ℕ → ℝ := fun j ↦ ∑ k ∈ Finset.Ico (N j) (N (j + 1)), c₀ * inc β k with hVdef
  have hVeq : ∀ j, V j = c₀ * ∑ k ∈ Finset.Ico (N j) (N (j + 1)), inc β k := fun j ↦
    (Finset.mul_sum _ _ _).symm
  set l : ℕ → ℝ := fun j ↦ √(2 * Real.log j / (1 + 4 * ε) / V j) with hl
  set G : ℕ → Set Ω := fun j ↦ {ω | (∃ k ∈ Finset.Ico (N j) (N (j + 1)), ω ∉ A k) ∨
    (1 - ε) * l j * V j ≤ ∑ k ∈ Finset.Ico (N j) (N (j + 1)), e k ω} with hG
  have hGm : ∀ j, MeasurableSet[F (N (j + 1))] (G j) := by
    intro j
    have h1 : {ω | ∃ k ∈ Finset.Ico (N j) (N (j + 1)), ω ∉ A k} =
        ⋃ k ∈ Finset.Ico (N j) (N (j + 1)), (A k)ᶜ := by
      ext ω; simp
    have h2 : Pred F (N (j + 1)) (fun ω ↦ ∑ k ∈ Finset.Ico (N j) (N (j + 1)), e k ω) :=
      Pred.sum fun k hk ↦ (D.pe k).mono (Finset.mem_Ico.1 hk).2
    have h3 : MeasurableSet[F (N (j + 1))]
        {ω | (1 - ε) * l j * V j ≤ ∑ k ∈ Finset.Ico (N j) (N (j + 1)), e k ω} :=
      @measurableSet_le _ _ _ _ _ (F _) _ _ _ _ _ measurable_const h2.1.measurable
    have h4 : MeasurableSet[F (N (j + 1))]
        {ω | ∃ k ∈ Finset.Ico (N j) (N (j + 1)), ω ∉ A k} := by
      rw [h1]
      exact Finset.measurableSet_biUnion _ fun k hk ↦
        (F.mono (Finset.mem_Ico.1 hk).2.le _ (hAm k)).compl
    exact @MeasurableSet.union _ (F (N (j + 1))) _ _ h4 h3
  have hlV : ∀ᶠ j : ℕ in atTop, 0 < V j ∧ 0 < l j ∧
      l j ^ 2 * V j = 2 * Real.log j / (1 + 4 * ε) := by
    filter_upwards [hV, eventually_ge_atTop 2] with j h1 hj
    have hj1 : 0 < Real.log j := Real.log_pos (by exact_mod_cast (by omega : 1 < j))
    have h2 : 0 < V j := by rw [hVeq]; exact mul_pos hc₀ h1
    refine ⟨h2, Real.sqrt_pos.2 (by positivity), ?_⟩
    rw [hl]
    simp only
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have hbc := bc_two (μ := μ) hN hGm (p := fun j : ℕ ↦ 1 / 2 * Real.exp (-Real.log j))
    (fun j ↦ by positivity) (by
      have hlog : Tendsto (fun j : ℕ ↦ Real.log (j : ℝ)) atTop atTop :=
        Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      filter_upwards [hlV, hr (η ^ 2 * c₀ / 8) (by positivity), eventually_ge_atTop 2,
        hlog.eventually_ge_atTop (4 / ε ^ 2 * (1 + 4 * ε))] with j ⟨h1, h2, h3⟩ h4 hj h5 S hS
      have hj1 : 0 < Real.log j := Real.log_pos (by exact_mod_cast (by omega : 1 < j))
      have h6 := D.low_prob (hN (Nat.le_succ j)) (l := l j) (H := fun k ↦ c₀ * inc β k) hε hε1
        hη0.le hη h2 hAm (fun k ↦ mul_nonneg hc₀.le (abs_nonneg _)) (fun k ω h ↦ h.1)
        (fun k ω h ↦ h.2) (fun k hk ↦ by
          refine le_of_sq_le_sq ?_ hη0.le
          have h7 := h4 k hk
          have h8 : l j ^ 2 = 2 * Real.log j / (1 + 4 * ε) / V j := by
            rw [← h3]; field_simp
          rw [mul_pow, mul_pow, h8]
          have h9 : 2 ^ 2 * (2 * Real.log j / (1 + 4 * ε) / V j) * r k ^ 2 =
              8 * (r k ^ 2 * Real.log j) / ((1 + 4 * ε) * V j) := by field_simp; ring
          rw [h9, div_le_iff₀ (by positivity)]
          have h10 : 8 * (r k ^ 2 * Real.log j) ≤ η ^ 2 * V j := by rw [hVeq]; linarith
          have h11 : 0 ≤ η ^ 2 * V j * (4 * ε) := by positivity
          linarith)
        (by
          rw [h3, div_le_div_iff₀ (by positivity) (by positivity)]
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h5
          linarith) hS
      rw [h3] at h6
      convert h6 using 5
      field_simp
      ring) not_summable_half_exp
  filter_upwards [hbc] with ω hω hev
  obtain ⟨K, hK⟩ := eventually_atTop.1 hev
  refine (hω.and_eventually ((hNt.eventually_ge_atTop K).and hlV)).mono ?_
  rintro j ⟨h2, h3, h4, h5, h6⟩
  rcases h2 with ⟨k, hk, hk'⟩ | h2
  · exact absurd (hK k (h3.trans (Finset.mem_Ico.1 hk).1)) hk'
  · refine le_trans (le_of_eq ?_) h2
    rw [← hVeq, mul_assoc]
    congr 1
    have h7 : 2 * Real.log j / (1 + 4 * ε) * V j = (l j * V j) ^ 2 := by
      rw [← h6]; ring
    rw [h7, Real.sqrt_sq (by positivity)]

end Diffs

end Lower

section Clt

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {F : Filtration ℕ m0}
  {e u : ℕ → Ω → ℝ} {r : ℕ → ℝ}

namespace Diffs

private lemma condExp_mul_self [IsProbabilityMeasure μ] (D : Diffs μ F e u r) {k : ℕ}
    {Y : Ω → ℝ} (hY : Pred F k Y) : μ[fun ω ↦ Y ω * e k ω | F k] =ᵐ[μ] 0 := by
  have hi : Integrable (fun ω ↦ Y ω * e k ω) μ :=
    ((hY.mono (Nat.le_succ k)).mul (D.pe k)).integrable
  have h := condExp_mul_of_stronglyMeasurable_left (μ := μ) hY.1 hi (D.pe k).integrable
  filter_upwards [h, D.mean k] with ω h1 h2
  refine h1.trans ?_
  simp [h2]

private lemma condExp_mul_sq [IsProbabilityMeasure μ] (D : Diffs μ F e u r) {k : ℕ}
    {Y : Ω → ℝ} (hY : Pred F k Y) :
    μ[fun ω ↦ Y ω * e k ω ^ 2 | F k] =ᵐ[μ] fun ω ↦ Y ω * u k ω := by
  have h2 : Pred F (k + 1) (fun ω ↦ e k ω ^ 2) := by simpa [sq] using (D.pe k).mul (D.pe k)
  have hi : Integrable (fun ω ↦ Y ω * e k ω ^ 2) μ :=
    ((hY.mono (Nat.le_succ k)).mul h2).integrable
  have h := condExp_mul_of_stronglyMeasurable_left (μ := μ) hY.1 hi h2.integrable
  filter_upwards [h, D.var k] with ω h1 h2
  refine h1.trans ?_
  simp [h2]

/-- Central limit theorem for blocks of differences with a normalization known at the start. -/
private lemma clt [IsProbabilityMeasure μ] (D : Diffs μ F e u r) {m n : ℕ → ℕ}
    {σ : ℕ → Ω → ℝ} (hσ : ∀ j, Pred F (m j) (σ j))
    (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ k ∈ Finset.Ico (m j) (n j), ∀ ω,
      |σ j ω| * r k ≤ ε)
    (hvar : ∀ᵐ ω ∂μ, Tendsto (fun j ↦ ∑ k ∈ Finset.Ico (m j) (n j), σ j ω ^ 2 * u k ω) atTop
      (𝓝 1)) :
    TendstoInDistribution (fun j ω ↦ ∑ k ∈ Finset.Ico (m j) (n j), σ j ω * e k ω) atTop id
      (fun _ ↦ μ) (gaussianReal 0 1) := by
  classical
  set X : ℕ → ℕ → Ω → ℝ := fun j k ω ↦
    if k ∈ Finset.Ico (m j) (n j) then σ j ω * e k ω else 0 with hX
  have hXp : ∀ j k, Pred F (k + 1) (X j k) := by
    intro j k
    by_cases h : k ∈ Finset.Ico (m j) (n j)
    · have h1 : X j k = fun ω ↦ σ j ω * e k ω := by
        funext ω
        simp only [hX, ite_eq_left h]
      rw [h1]
      exact ((hσ j).mono ((Finset.mem_Ico.1 h).1.trans (Nat.le_succ k))).mul (D.pe k)
    · have h1 : X j k = fun _ ↦ 0 := by
        funext ω
        simp only [hX, ite_eq_right h]
      rw [h1]
      exact Pred.const _ 0
  have hSp : ∀ j k, Pred F k (fun ω ↦ ∑ i ∈ Finset.range k, X j i ω) := fun j k ↦
    Pred.sum fun i hi ↦ (hXp j i).mono (Finset.mem_range.1 hi)
  have hsum : ∀ (f : ℕ → ℝ) (j : ℕ),
      ∑ k ∈ Finset.range (n j), (if k ∈ Finset.Ico (m j) (n j) then f k else 0) =
        ∑ k ∈ Finset.Ico (m j) (n j), f k := by
    intro f j
    rw [← Finset.sum_filter]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    tauto
  have hmart : ∀ j, Martingale (fun k ω ↦ ∑ i ∈ Finset.range k, X j i ω) F μ := by
    intro j
    refine martingale_of_condExp_sub_eq_zero_nat (fun k ↦ (hSp j k).1)
      (fun k ↦ (hSp j k).integrable) fun k ↦ ?_
    have h1 : (fun ω ↦ ∑ i ∈ Finset.range (k + 1), X j i ω) -
        (fun ω ↦ ∑ i ∈ Finset.range k, X j i ω) = X j k := by
      funext ω
      simp [Finset.sum_range_succ]
    change μ[(fun ω ↦ ∑ i ∈ Finset.range (k + 1), X j i ω) -
        (fun ω ↦ ∑ i ∈ Finset.range k, X j i ω) | F k] =ᵐ[μ] 0
    rw [h1]
    by_cases h : k ∈ Finset.Ico (m j) (n j)
    · have h1 : X j k = fun ω ↦ σ j ω * e k ω := by
        funext ω
        simp only [hX, ite_eq_left h]
      rw [h1]
      exact D.condExp_mul_self ((hσ j).mono (Finset.mem_Ico.1 h).1)
    · have h1 : X j k = 0 := by
        funext ω
        simp only [hX, ite_eq_right h, Pi.zero_apply]
      rw [h1, condExp_zero]
  have hL2 : ∀ j k, MemLp (X j k) 2 μ := by
    intro j k
    obtain ⟨C, hC⟩ := (hXp j k).2
    exact MemLp.of_bound ((hXp j k).1.mono (F.le _)).aestronglyMeasurable C (ae_of_all _ hC)
  have hup : ∀ j, Pred F (n j) (fun ω ↦ ∑ k ∈ Finset.Ico (m j) (n j), σ j ω ^ 2 * u k ω) := by
    intro j
    refine Pred.sum fun k hk ↦ ?_
    have h1 := (hσ j).mono ((Finset.mem_Ico.1 hk).1.trans (Finset.mem_Ico.1 hk).2.le)
    have h2 := (h1.mul h1).mul ((D.pu k).mono (Finset.mem_Ico.1 hk).2.le)
    simpa [sq] using h2
  have hpqv : TendstoInMeasure μ (fun j ↦ predictableQuadraticVariation μ F
      (fun k ω ↦ ∑ i ∈ Finset.range k, X j i ω) (n j)) atTop
      (fun _ ↦ (((1 : NNReal) : ℝ))) := by
    have h1 : TendstoInMeasure μ (fun j ω ↦ ∑ k ∈ Finset.Ico (m j) (n j), σ j ω ^ 2 * u k ω)
        atTop (fun _ ↦ ((1 : NNReal) : ℝ)) :=
      tendstoInMeasure_of_tendsto_ae
        (fun j ↦ ((hup j).1.mono (F.le _)).aestronglyMeasurable) (by simpa using hvar)
    refine h1.congr (fun j ↦ ?_) (ae_of_all _ fun _ ↦ rfl)
    have h2 : ∀ᵐ ω ∂μ, ∀ k : ℕ, k ∈ Finset.Ico (m j) (n j) →
        (μ[fun ω ↦ σ j ω ^ 2 * e k ω ^ 2 | F k]) ω = σ j ω ^ 2 * u k ω := by
      refine ae_all_iff.2 fun k ↦ ?_
      by_cases h : k ∈ Finset.Ico (m j) (n j)
      · have h3 := (hσ j).mono (Finset.mem_Ico.1 h).1
        have h4 : Pred F k (fun ω ↦ σ j ω ^ 2) := by simpa [sq] using h3.mul h3
        filter_upwards [D.condExp_mul_sq h4] with ω h5 _
        exact h5
      · exact ae_of_all _ fun ω h' ↦ absurd h' h
    filter_upwards [h2] with ω hω
    rw [predictableQuadraticVariation, ← hsum (fun k ↦ σ j ω ^ 2 * u k ω) j]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h3 : (fun ω' ↦ (∑ i ∈ Finset.range (k + 1), X j i ω' -
        ∑ i ∈ Finset.range k, X j i ω') ^ 2) = fun ω' ↦ X j k ω' ^ 2 := by
      funext ω'
      simp [Finset.sum_range_succ]
    rw [h3]
    by_cases h : k ∈ Finset.Ico (m j) (n j)
    · rw [ite_eq_left h, ← hω k h]
      congr 2
      funext ω'
      simp only [hX, ite_eq_left h]
      ring
    · rw [ite_eq_right h]
      have h4 : (fun ω' ↦ X j k ω' ^ 2) = (0 : Ω → ℝ) := by
        funext ω'
        simp only [hX, ite_eq_right h]
        simp
      rw [h4, condExp_zero]
      rfl
  have hcondL : ∀ ε : ℝ, 0 < ε → TendstoInMeasure μ (fun j ω ↦ ∑ k ∈ Finset.range (n j),
      (μ[{ω' | ε < |X j k ω'|}.indicator (fun ω' ↦ X j k ω' ^ 2) | F k]) ω) atTop
      (fun _ ↦ 0) := by
    intro ε hε
    refine tendstoInMeasure_of_tendsto_ae (fun j ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
    · exact (Finset.stronglyMeasurable_fun_sum _ fun k _ ↦
        (stronglyMeasurable_condExp (μ := μ) (m := F k)).mono (F.le k)).aestronglyMeasurable
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hb ε hε] with j hj
      refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
      have h4 : {ω' | ε < |X j k ω'|}.indicator (fun ω' ↦ X j k ω' ^ 2) = (0 : Ω → ℝ) := by
        funext ω'
        refine Set.indicator_of_notMem ?_ _
        simp only [Set.mem_ofPred_eq, not_lt]
        by_cases h : k ∈ Finset.Ico (m j) (n j)
        · simp only [hX, ite_eq_left h, abs_mul]
          exact (mul_le_mul_of_nonneg_left (D.bd k ω') (abs_nonneg _)).trans (hj k h ω')
        · simp only [hX, ite_eq_right h, abs_zero]
          exact hε.le
      rw [h4, condExp_zero]
      rfl
  have h := MathlibExt.Probability.Martingale.tendstoInDistribution_martingale_condVar X
    (fun _ ↦ F) n hmart hL2 1 hpqv hcondL
  convert h using 3 with j ω
  exact (hsum (fun k ↦ σ j ω * e k ω) j).symm

end Diffs

private lemma slutsky [IsProbabilityMeasure μ] {X T ρ : ℕ → Ω → ℝ}
    (hT : TendstoInDistribution T atTop id (fun _ ↦ μ) (gaussianReal 0 1))
    (hX : ∀ n, AEMeasurable (X n) μ) (hρm : ∀ n, AEMeasurable (ρ n) μ)
    (hρ : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ρ n ω) atTop (𝓝 1))
    (hε : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω - T n ω * ρ n ω) atTop (𝓝 0)) :
    TendstoInDistribution X atTop id (fun _ ↦ μ) (gaussianReal 0 1) := by
  have hρ' : TendstoInMeasure μ ρ atTop (fun _ ↦ (1 : ℝ)) :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (hρm n).aestronglyMeasurable) hρ
  have h1 := hT.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ ↦ p.1 * p.2) (by fun_prop) hρ' hρm
  have h2 : (fun ω : ℝ ↦ (fun p : ℝ × ℝ ↦ p.1 * p.2) (id ω, (1 : ℝ))) = id := by
    funext ω
    simp
  rw [h2] at h1
  have hTm := hT.forall_aemeasurable
  refine tendstoInDistribution_of_tendstoInMeasure_sub X id h1 ?_ hX
  refine tendstoInMeasure_of_tendsto_ae
    (fun n ↦ ((hX n).sub ((hTm n).mul (hρm n))).aestronglyMeasurable) ?_
  filter_upwards [hε] with ω hω
  simpa using hω

namespace Diffs

/-- The central limit theorem with a random limiting variance, after self-normalization. -/
private lemma clt_full [IsProbabilityMeasure μ] (D : Diffs μ F e u r) {β : ℝ} {m n : ℕ → ℕ}
    {L : Ω → ℝ} {L' : ℕ → Ω → ℝ} (hL' : ∀ j, Pred F (m j) (L' j)) (hL : ∀ᵐ ω ∂μ, 0 < L ω)
    (hLL : ∀ᵐ ω ∂μ, Tendsto (fun j ↦ L' j ω) atTop (𝓝 (L ω)))
    (hvar : ∀ᵐ ω ∂μ, Tendsto (fun j : ℕ ↦ (∑ k ∈ Finset.Ico (m j) (n j), u k ω) / (j : ℝ) ^ β)
      atTop (𝓝 (L ω)))
    (hr : ∀ δ : ℝ, 0 < δ → ∀ᶠ j : ℕ in atTop, ∀ k ∈ Finset.Ico (m j) (n j),
      r k ^ 2 * Real.log j ≤ δ * (j : ℝ) ^ β)
    {X ρ : ℕ → Ω → ℝ} (hX : ∀ j, AEMeasurable (X j) μ) (hρm : ∀ j, AEMeasurable (ρ j) μ)
    (hρ : ∀ᵐ ω ∂μ, Tendsto (fun j ↦ ρ j ω) atTop (𝓝 (√(L ω))⁻¹))
    (hε : ∀ᵐ ω ∂μ, Tendsto (fun j : ℕ ↦ X j ω -
      ρ j ω * ((∑ k ∈ Finset.Ico (m j) (n j), e k ω) / √((j : ℝ) ^ β))) atTop (𝓝 0)) :
    TendstoInDistribution X atTop id (fun _ ↦ μ) (gaussianReal 0 1) := by
  set Λ : ℕ → Ω → ℝ := fun j ω ↦ max (L' j ω) (1 / Real.log j) with hΛ
  set σ : ℕ → Ω → ℝ := fun j ω ↦ if 2 ≤ j then (√(Λ j ω * (j : ℝ) ^ β))⁻¹ else 0 with hσ
  have hlog : ∀ j : ℕ, 2 ≤ j → 0 < Real.log j := fun j hj ↦
    Real.log_pos (by exact_mod_cast (by omega : 1 < j))
  have hpow : ∀ j : ℕ, 2 ≤ j → 0 < (j : ℝ) ^ β := fun j hj ↦
    Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < j)) β
  have hΛp : ∀ j : ℕ, 2 ≤ j → ∀ ω, 0 < Λ j ω := fun j hj ω ↦
    lt_of_lt_of_le (one_div_pos.2 (hlog j hj)) (le_max_right _ _)
  have hσsq : ∀ j : ℕ, 2 ≤ j → ∀ ω, σ j ω ^ 2 = (Λ j ω * (j : ℝ) ^ β)⁻¹ := by
    intro j hj ω
    simp only [hσ, ite_eq_left hj]
    rw [inv_pow, Real.sq_sqrt (mul_pos (hΛp j hj ω) (hpow j hj)).le]
  have hσle : ∀ j : ℕ, 2 ≤ j → ∀ ω, σ j ω ^ 2 ≤ Real.log j / (j : ℝ) ^ β := by
    intro j hj ω
    rw [hσsq j hj ω, mul_inv, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 (hpow j hj).le)
    rw [inv_le_comm₀ (hΛp j hj ω) (hlog j hj), ← one_div]
    exact le_max_right _ _
  have hσp : ∀ j, Pred F (m j) (σ j) := by
    intro j
    by_cases hj : 2 ≤ j
    · refine ⟨?_, √(Real.log j / (j : ℝ) ^ β), fun ω ↦ Real.abs_le_sqrt (hσle j hj ω)⟩
      have h1 : Measurable fun t : ℝ ↦ (√(max t (1 / Real.log j) * (j : ℝ) ^ β))⁻¹ := by
        fun_prop
      have h2 := h1.comp (hL' j).1.measurable
      have h3 : σ j = (fun t : ℝ ↦ (√(max t (1 / Real.log j) * (j : ℝ) ^ β))⁻¹) ∘ L' j := by
        funext ω
        simp [hσ, hΛ, hj]
      rw [h3]
      exact h2.stronglyMeasurable
    · have h3 : σ j = fun _ ↦ 0 := by
        funext ω
        simp [hσ, hj]
      rw [h3]
      exact Pred.const _ 0
  have hΛt : ∀ᵐ ω ∂μ, Tendsto (fun j ↦ Λ j ω) atTop (𝓝 (L ω)) := by
    filter_upwards [hL, hLL] with ω h1 h2
    have h3 : Tendsto (fun j : ℕ ↦ 1 / Real.log j) atTop (𝓝 0) := by
      refine (Real.tendsto_log_atTop.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop.congr fun j ↦ ?_
      simp
    have h4 := h2.max h3
    rwa [max_eq_left h1.le] at h4
  have hT := D.clt hσp (n := n) (fun ε hε ↦ by
      filter_upwards [hr (ε ^ 2) (by positivity), eventually_ge_atTop 2] with j h1 hj k hk ω
      have hr0 : 0 ≤ r k := (abs_nonneg _).trans (D.bd k ω)
      refine le_of_sq_le_sq ?_ hε.le
      rw [mul_pow, sq_abs]
      calc σ j ω ^ 2 * r k ^ 2 ≤ Real.log j / (j : ℝ) ^ β * r k ^ 2 := by
            gcongr
            exact hσle j hj ω
        _ = r k ^ 2 * Real.log j / (j : ℝ) ^ β := by ring
        _ ≤ ε ^ 2 := by
            rw [div_le_iff₀ (hpow j hj)]
            exact h1 k hk) (by
      filter_upwards [hL, hvar, hΛt] with ω h1 h2 h3
      have h4 := h2.div h3 h1.ne'
      rw [div_self h1.ne'] at h4
      refine h4.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with j hj
      rw [← Finset.mul_sum, hσsq j hj ω]
      have := (hpow j hj).ne'
      have := (hΛp j hj ω).ne'
      simp only [Pi.div_apply]
      field_simp)
  refine slutsky (ρ := fun j ω ↦ ρ j ω * √(Λ j ω)) hT hX (fun j ↦ ?_) ?_ ?_
  · have h1 : Measurable (L' j) := ((hL' j).1.mono (F.le _)).measurable
    exact (hρm j).mul ((h1.max measurable_const).sqrt).aemeasurable
  · filter_upwards [hL, hρ, hΛt] with ω h1 h2 h3
    have h4 := h2.mul h3.sqrt
    rwa [inv_mul_cancel₀ (Real.sqrt_pos.2 h1).ne'] at h4
  · filter_upwards [hε] with ω h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with j hj
    congr 1
    rw [← Finset.mul_sum]
    simp only [hσ, ite_eq_left hj]
    rw [Real.sqrt_mul (hΛp j hj ω).le]
    have h2 := (Real.sqrt_pos.2 (hΛp j hj ω)).ne'
    have h3 := (Real.sqrt_pos.2 (hpow j hj)).ne'
    field_simp

end Diffs

end Clt

/-- `c` is the limit superior of the real sequence `Y`. -/
private def IsLs (Y : ℕ → ℝ) (c : ℝ) : Prop :=
  (∀ a, c < a → ∀ᶠ n in atTop, Y n ≤ a) ∧ ∀ a, a < c → ∃ᶠ n in atTop, a ≤ Y n

private lemma IsLs.limsup_eq {Y : ℕ → ℝ} {c : ℝ} (h : IsLs Y c) :
    limsup (fun n ↦ (Y n : EReal)) atTop = c := by
  refine le_antisymm ?_ ?_
  · by_contra hlt
    obtain ⟨a, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 (not_le.1 hlt)
    refine absurd h2 (not_lt.2 ?_)
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [h.1 a (EReal.coe_lt_coe_iff.1 h1)] with n hn
    exact EReal.coe_le_coe_iff.2 hn
  · by_contra hlt
    obtain ⟨a, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 (not_le.1 hlt)
    refine absurd h1 (not_lt.2 ?_)
    refine le_limsup_of_frequently_le ?_ (by isBoundedDefault)
    exact (h.2 a (EReal.coe_lt_coe_iff.1 h2)).mono fun n hn ↦ EReal.coe_le_coe_iff.2 hn

private lemma IsLs.liminf_eq {Y : ℕ → ℝ} {c : ℝ} (h : IsLs (fun n ↦ -Y n) c) :
    liminf (fun n ↦ (Y n : EReal)) atTop = -(c : EReal) := by
  have h1 := h.limsup_eq
  rw [← h1, ← EReal.liminf_neg]
  congr 1
  funext n
  simp

private lemma IsLs.transfer {X Y ρ ε : ℕ → ℝ} {c l : ℝ} (h : IsLs Y c) (hl : 0 < l)
    (hρ : Tendsto ρ atTop (𝓝 l)) (hε : Tendsto ε atTop (𝓝 0))
    (hX : ∀ᶠ n in atTop, X n = ρ n * Y n + ε n) : IsLs X (l * c) := by
  constructor
  · intro a ha
    have h1 : c < a / l := by rwa [lt_div_iff₀ hl, mul_comm]
    obtain ⟨b, hb1, hb2⟩ := exists_between h1
    have h2 : Tendsto (fun n ↦ ρ n * b + ε n) atTop (𝓝 (l * b + 0)) := (hρ.mul_const b).add hε
    have h3 : l * b + 0 < a := by
      rw [add_zero, mul_comm]
      exact (lt_div_iff₀ hl).1 hb2
    filter_upwards [h2.eventually_lt_const h3, hρ.eventually_const_lt hl, h.1 b hb1, hX]
      with n h4 h5 h6 h7
    rw [h7]
    have := mul_le_mul_of_nonneg_left h6 h5.le
    linarith
  · intro a ha
    have h1 : a / l < c := by rwa [div_lt_iff₀ hl, mul_comm]
    obtain ⟨b, hb1, hb2⟩ := exists_between h1
    have h2 : Tendsto (fun n ↦ ρ n * b + ε n) atTop (𝓝 (l * b + 0)) := (hρ.mul_const b).add hε
    have h3 : a < l * b + 0 := by
      rw [add_zero, mul_comm]
      exact (div_lt_iff₀ hl).1 hb1
    refine ((h.2 b hb2).and_eventually ((h2.eventually_const_lt h3).and
      ((hρ.eventually_const_lt hl).and hX))).mono ?_
    rintro n ⟨h4, h5, h6, h7⟩
    rw [h7]
    have := mul_le_mul_of_nonneg_left h4 h6.le
    linarith

section Lil

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {F : Filtration ℕ m0}
  {e u : ℕ → Ω → ℝ} {r : ℕ → ℝ} {β : ℝ}

private lemma inc_pos (hβ : β ≠ 0) {k : ℕ} (hk : 1 ≤ k) : 0 < inc β k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  refine abs_pos.2 (sub_ne_zero.2 ?_)
  rcases lt_or_gt_of_ne hβ with h | h
  · exact (Real.rpow_lt_rpow_of_neg hk0 (by linarith) h).ne
  · exact (Real.rpow_lt_rpow hk0.le (by linarith) h).ne'

private lemma grid_lil_ratio {q : ℝ} (hq : 1 < q) (β : ℝ) :
    Tendsto (fun j ↦ lil β (grid q (j + 1)) / lil β (grid q j)) atTop (𝓝 (q ^ β)) := by
  have h := (grid_lil' hq β).div (grid_lil_succ hq β) one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2, (grid_atTop hq).eventually (lil_pos β),
    ((grid_atTop hq).comp (tendsto_add_atTop_nat 1)).eventually (lil_pos β)] with j hj h1 h2
  have h3 : 0 < Real.log j := Real.log_pos (by exact_mod_cast (by omega : 1 < j))
  have h4 : 0 < (grid q (j + 1) : ℝ) ^ β :=
    Real.rpow_pos_of_pos (by exact_mod_cast grid_pos hq _) β
  simp only [Function.comp_apply] at h2
  simp only [Pi.div_apply]
  field_simp

private lemma upper_event {L c₀ : ℝ} {ω : Ω} (hβ : β ≠ 0)
    (hu : Tendsto (fun k ↦ u k ω / inc β k) atTop (𝓝 L)) (h : L < c₀) :
    ∀ᶠ k in atTop, u k ω ≤ c₀ * inc β k :=
  le_of_ratio (X := fun k ↦ u k ω) (Y := inc β) hu h
    (by filter_upwards [eventually_ge_atTop 1] with k hk using inc_pos hβ hk)

private lemma two_event {L c₀ η : ℝ} {ω : Ω} (hβ : β ≠ 0)
    (hu : Tendsto (fun k ↦ u k ω / inc β k) atTop (𝓝 L)) (h1 : (1 - η) * c₀ < L)
    (h2 : L < (1 + η) * c₀) :
    ∀ᶠ k in atTop, (1 - η) * (c₀ * inc β k) ≤ u k ω ∧ u k ω ≤ (1 + η) * (c₀ * inc β k) := by
  filter_upwards [hu.eventually_const_lt h1, hu.eventually_lt_const h2, eventually_ge_atTop 1]
    with k h3 h4 hk
  have h5 := inc_pos hβ hk
  rw [lt_div_iff₀ h5] at h3
  rw [div_lt_iff₀ h5] at h4
  constructor <;> linarith

namespace Diffs

private lemma lower_ls [IsProbabilityMeasure μ] (D : Diffs μ F e u r) {q : ℝ} (hq : 1 < q)
    {ε η c₀ p : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hη0 : 0 < η) (hη : η ≤ ε ^ 2 / 30)
    (hc₀ : 0 < c₀) (hp : p < 1) {w x y : ℕ → ℝ} (hw : ∀ j, 0 < w j)
    (hx : ∀ᶠ j in atTop, 0 < x j)
    (hVw : Tendsto (fun j ↦ (∑ k ∈ Finset.Ico (grid q j) (grid q (j + 1)), inc β k) / w j) atTop
      (𝓝 (1 - p)))
    (hwx : Tendsto (fun j : ℕ ↦ w j * Real.log j / x j) atTop (𝓝 1))
    (hyx : Tendsto (fun j ↦ y j / x j) atTop (𝓝 p))
    (hr : ∀ δ : ℝ, 0 < δ → ∀ᶠ j : ℕ in atTop, ∀ k ∈ Finset.Ico (grid q j) (grid q (j + 1)),
      r k ^ 2 * Real.log j ≤ δ * w j) :
    ∀ᵐ ω ∂μ, (∀ᶠ k in atTop, (1 - η) * (c₀ * inc β k) ≤ u k ω ∧
        u k ω ≤ (1 + η) * (c₀ * inc β k)) → ∀ (a b : ℝ) (Z : ℕ → ℝ),
      b < (1 - ε) * √(c₀ * (1 - p) / (1 + 4 * ε)) - √(a * p) →
      (∀ᶠ j in atTop, ∑ k ∈ Finset.Ico (grid q j) (grid q (j + 1)), e k ω -
        √(2 * (a * y j)) ≤ Z j) → ∃ᶠ j in atTop, b ≤ Z j / √(2 * x j) := by
  have hVlow : ∀ᶠ j in atTop, (1 - p) / 2 * w j ≤
      ∑ k ∈ Finset.Ico (grid q j) (grid q (j + 1)), inc β k := by
    filter_upwards [hVw.eventually_const_lt (show (1 - p) / 2 < 1 - p by linarith)] with j hj
    exact ((lt_div_iff₀ (hw j)).1 hj).le
  have h1p : 0 < (1 - p) / 2 := by linarith
  have hlow := D.lower_block (β := β) (grid_mono hq) (grid_atTop hq) hε hε1 hη0 hη hc₀
    (by
      filter_upwards [hVlow] with j hj
      exact lt_of_lt_of_le (mul_pos h1p (hw j)) hj)
    (fun δ hδ ↦ by
      filter_upwards [hVlow, hr (δ * ((1 - p) / 2)) (by positivity)] with j h1 h2 k hk
      refine (h2 k hk).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 hδ.le)
  filter_upwards [hlow] with ω hω hev a b Z hb hZ
  have h1 : Tendsto (fun j : ℕ ↦ (1 - ε) * √(c₀ *
      ((∑ k ∈ Finset.Ico (grid q j) (grid q (j + 1)), inc β k) / w j *
        (w j * Real.log j / x j)) / (1 + 4 * ε)) - √(a * (y j / x j))) atTop
      (𝓝 ((1 - ε) * √(c₀ * ((1 - p) * 1) / (1 + 4 * ε)) - √(a * p))) :=
    ((((hVw.mul hwx).const_mul c₀).div_const _).sqrt.const_mul _).sub (hyx.const_mul a).sqrt
  rw [mul_one] at h1
  refine ((hω hev).and_eventually (hZ.and ((h1.eventually_const_lt hb).and hx))).mono ?_
  rintro j ⟨h2, h3, h4, h5⟩
  have hs : 0 < √(2 * x j) := Real.sqrt_pos.2 (by linarith)
  have hwj := (hw j).ne'
  have h6 : √(2 * Real.log j / (1 + 4 * ε) *
      (c₀ * ∑ k ∈ Finset.Ico (grid q j) (grid q (j + 1)), inc β k)) =
      √(c₀ * ((∑ k ∈ Finset.Ico (grid q j) (grid q (j + 1)), inc β k) / w j *
        (w j * Real.log j / x j)) / (1 + 4 * ε)) * √(2 * x j) := by
    rw [← Real.sqrt_mul' _ (by linarith)]
    congr 1
    field_simp
  have h7 : √(2 * (a * y j)) = √(a * (y j / x j)) * √(2 * x j) := by
    rw [← Real.sqrt_mul' _ (by linarith)]
    congr 1
    field_simp
  rw [h6] at h2
  rw [h7] at h3
  rw [le_div_iff₀ hs]
  have h8 := mul_le_mul_of_nonneg_right h4.le hs.le
  linarith

end Diffs

/-- Choice of the parameters in the lower bound. -/
private lemma choose_params {L b a : ℝ} (hL : 0 < L) (hb : b < √L) {p : ℕ → ℝ}
    (hp : Tendsto p atTop (𝓝 0)) (hp1 : ∀ i, p i < 1) :
    ∃ (i : ℕ) (c₀ : ℚ), (0 : ℝ) < c₀ ∧
      (1 - (1 / ((i : ℝ) + 1)) ^ 2 / 30) * c₀ < L ∧ L < (1 + (1 / ((i : ℝ) + 1)) ^ 2 / 30) * c₀ ∧
      b < (1 - 1 / ((i : ℝ) + 1)) * √(c₀ * (1 - p i) / (1 + 4 * (1 / ((i : ℝ) + 1)))) -
        √(a * p i) := by
  have hε : Tendsto (fun i : ℕ ↦ 1 / ((i : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : Tendsto (fun i : ℕ ↦ (1 - 1 / ((i : ℝ) + 1)) *
      √(L / (1 + 1 / ((i : ℝ) + 1)) * (1 - p i) / (1 + 4 * (1 / ((i : ℝ) + 1)))) - √(a * p i))
      atTop (𝓝 ((1 - 0) * √(L / (1 + 0) * (1 - 0) / (1 + 4 * 0)) - √(a * 0))) :=
    ((hε.const_sub 1).mul ((((tendsto_const_nhds.div (hε.const_add 1) (by norm_num)).mul
      (hp.const_sub 1)).div ((hε.const_mul 4).const_add 1) (by norm_num)).sqrt)).sub
      (hp.const_mul a).sqrt
  have h2 : (1 - 0) * √(L / (1 + 0) * (1 - 0) / (1 + 4 * 0)) - √(a * 0) = √L := by simp
  rw [h2] at h1
  obtain ⟨i, hi⟩ := (h1.eventually_const_lt hb).exists
  have hε0 : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
  have hε1 : 1 / ((i : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  set ε : ℝ := 1 / ((i : ℝ) + 1) with hεd
  have hη0 : 0 < ε ^ 2 / 30 := by positivity
  have hη1 : ε ^ 2 / 30 ≤ ε := by nlinarith
  have hη2 : ε ^ 2 / 30 < 1 := by nlinarith
  obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (show L / (1 + ε ^ 2 / 30) < L / (1 - ε ^ 2 / 30) by
    refine div_lt_div_of_pos_left hL (by linarith) (by linarith))
  rw [div_lt_iff₀ (by linarith)] at hc1
  rw [lt_div_iff₀ (by linarith)] at hc2
  have hc0 : (0 : ℝ) < c := by
    by_contra h
    have : (c : ℝ) * (1 + ε ^ 2 / 30) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (by linarith)
    linarith
  refine ⟨i, c, hc0, by linarith, by linarith, hi.trans_le ?_⟩
  refine sub_le_sub_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by linarith)) _
  have h3 : L / (1 + ε) ≤ c := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h4 : 0 ≤ 1 - p i := by linarith [hp1 i]
  gcongr

namespace Diffs

private lemma upper_all_fwd [IsProbabilityMeasure μ] (D : Diffs μ F e u r) (hβ : 0 < β)
    (hr : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ k < n, r k ^ 2 * Real.log n ≤ δ * (n : ℝ) ^ β) :
    ∀ᵐ ω ∂μ, ∀ c₀ a : ℚ, (0 : ℝ) < c₀ → (c₀ : ℝ) < a →
      (∀ᶠ k in atTop, u k ω ≤ c₀ * inc β k) →
      ∀ᶠ n in atTop, ∑ k ∈ Finset.range n, e k ω ≤ √(2 * (a * lil β n)) := by
  refine ae_all_iff.2 fun c₀ ↦ ae_all_iff.2 fun a ↦ ?_
  by_cases h : (0 : ℝ) < c₀ ∧ (c₀ : ℝ) < a
  · filter_upwards [D.upper_fwd hβ hr h.1 h.2] with ω hω _ _
    exact hω
  · exact ae_of_all _ fun ω h1 h2 ↦ absurd ⟨h1, h2⟩ h

private lemma upper_all_tail [IsProbabilityMeasure μ] (D : Diffs μ F e u r) (hβ : β < 0)
    (hr : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ k, n ≤ k →
      r k ^ 2 * Real.log n ≤ δ * (n : ℝ) ^ β) :
    ∀ᵐ ω ∂μ, ∀ c₀ a : ℚ, (0 : ℝ) < c₀ → (c₀ : ℝ) < a →
      (∀ᶠ k in atTop, u k ω ≤ c₀ * inc β k) → ∀ R : ℕ → ℝ,
      (∀ n, Tendsto (fun N ↦ ∑ k ∈ Finset.Ico n N, e k ω) atTop (𝓝 (R n))) →
      ∀ᶠ n in atTop, R n ≤ √(2 * (a * lil β n)) := by
  refine ae_all_iff.2 fun c₀ ↦ ae_all_iff.2 fun a ↦ ?_
  by_cases h : (0 : ℝ) < c₀ ∧ (c₀ : ℝ) < a
  · filter_upwards [D.upper_tail hβ hr h.1 h.2] with ω hω _ _
    exact hω
  · exact ae_of_all _ fun ω h1 h2 ↦ absurd ⟨h1, h2⟩ h

private lemma upper_div {S : ℕ → ℝ} {L b : ℝ} (hL : 0 < L) (hb : √L < b)
    (h : ∀ c₀ a : ℚ, (0 : ℝ) < c₀ → (c₀ : ℝ) < a → L < c₀ →
      ∀ᶠ n in atTop, S n ≤ √(2 * (a * lil β n))) :
    ∀ᶠ n in atTop, S n / √(2 * lil β n) ≤ b := by
  have hb0 : 0 < b := (Real.sqrt_nonneg _).trans_lt hb
  have h1 : L < b ^ 2 := (Real.sqrt_lt' hb0).1 hb
  obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn h1
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hc2
  filter_upwards [h c a (hL.trans hc1) ha1 hc1, lil_pos β] with n h2 h3
  have h4 : 0 < √(2 * lil β n) := Real.sqrt_pos.2 (by linarith)
  rw [div_le_iff₀ h4]
  refine h2.trans ?_
  have h5 : √(2 * (a * lil β n)) = √(a : ℝ) * √(2 * lil β n) := by
    rw [← Real.sqrt_mul' _ (by linarith)]
    congr 1
    ring
  rw [h5]
  refine mul_le_mul_of_nonneg_right ?_ h4.le
  exact (Real.sqrt_le_left hb0.le).2 ha2.le

/-- Law of the iterated logarithm for sums of growing variance. -/
private lemma lil_fwd [IsProbabilityMeasure μ] (D : Diffs μ F e u r) (hβ : 0 < β)
    (hr : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ k < n, r k ^ 2 * Real.log n ≤ δ * (n : ℝ) ^ β)
    {L : Ω → ℝ} (hL : ∀ᵐ ω ∂μ, 0 < L ω)
    (hu : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ u k ω / inc β k) atTop (𝓝 (L ω))) :
    ∀ᵐ ω ∂μ, IsLs (fun n ↦ (∑ k ∈ Finset.range n, e k ω) / √(2 * lil β n)) (√(L ω)) := by
  set p : ℕ → ℝ := fun i ↦ (((i : ℝ) + 2) ^ β)⁻¹ with hp
  have hq1 : ∀ i : ℕ, (1 : ℝ) < (i : ℝ) + 2 := fun i ↦ by
    linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hq2 : ∀ i : ℕ, 1 < ((i : ℝ) + 2) ^ β := fun i ↦ Real.one_lt_rpow (hq1 i) hβ
  have hp1 : ∀ i, p i < 1 := fun i ↦ inv_lt_one_of_one_lt₀ (hq2 i)
  have hp0 : Tendsto p atTop (𝓝 0) := by
    refine Tendsto.inv_tendsto_atTop ?_
    exact (tendsto_rpow_atTop hβ).comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hlow : ∀ᵐ ω ∂μ, ∀ (i : ℕ) (c₀ : ℚ), (0 : ℝ) < c₀ →
      (∀ᶠ k in atTop, (1 - (1 / ((i : ℝ) + 1)) ^ 2 / 30) * (c₀ * inc β k) ≤ u k ω ∧
        u k ω ≤ (1 + (1 / ((i : ℝ) + 1)) ^ 2 / 30) * (c₀ * inc β k)) →
      ∀ (a b : ℝ) (Z : ℕ → ℝ),
      b < (1 - 1 / ((i : ℝ) + 1)) * √(c₀ * (1 - p i) / (1 + 4 * (1 / ((i : ℝ) + 1)))) -
        √(a * p i) →
      (∀ᶠ j in atTop, ∑ k ∈ Finset.Ico (grid ((i : ℝ) + 2) j) (grid ((i : ℝ) + 2) (j + 1)),
        e k ω - √(2 * (a * lil β (grid ((i : ℝ) + 2) j))) ≤ Z j) →
      ∃ᶠ j in atTop, b ≤ Z j / √(2 * lil β (grid ((i : ℝ) + 2) (j + 1))) := by
    refine ae_all_iff.2 fun i ↦ ae_all_iff.2 fun c₀ ↦ ?_
    by_cases hc : (0 : ℝ) < c₀
    swap
    · exact ae_of_all _ fun ω h ↦ absurd h hc
    have hq := hq1 i
    have hN : ∀ j, (0 : ℝ) < (grid ((i : ℝ) + 2) j : ℝ) ^ β := fun j ↦
      Real.rpow_pos_of_pos (by exact_mod_cast grid_pos hq j) β
    have hN1 := (grid_atTop hq).comp (tendsto_add_atTop_nat 1)
    have hε1 : 1 / ((i : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    have h := D.lower_ls (β := β) hq (ε := 1 / ((i : ℝ) + 1))
      (η := (1 / ((i : ℝ) + 1)) ^ 2 / 30) (p := p i)
      (w := fun j ↦ (grid ((i : ℝ) + 2) (j + 1) : ℝ) ^ β)
      (x := fun j ↦ lil β (grid ((i : ℝ) + 2) (j + 1))) (y := fun j ↦ lil β (grid ((i : ℝ) + 2) j))
      (by positivity) hε1 (by positivity) le_rfl hc (hp1 i) (fun j ↦ hN _)
      (hN1.eventually (lil_pos β)) (by
        have h1 := ((grid_rpow hq β).inv₀ (by have := hq2 i; positivity)).const_sub 1
        refine h1.congr fun j ↦ ?_
        have h2 := sum_incr_pos hβ (grid_mono hq (Nat.le_succ j))
        have h3 := (hN (j + 1)).ne'
        rw [inv_div]
        simp only [inc]
        rw [h2, sub_div, div_self h3]) (grid_lil_succ hq β) (by
        refine ((grid_lil_ratio hq β).inv₀ (by have := hq2 i; positivity)).congr fun j ↦ ?_
        rw [inv_div]) (fun δ hδ ↦ by
        filter_upwards [hN1.eventually (hr (δ / 2) (by positivity)),
          (tendsto_add_atTop_nat 1).eventually (grid_log_le hq),
          eventually_ge_atTop 1] with j h3 h4 hj k hk
        have h5 := h3 k (Finset.mem_Ico.1 hk).2
        have h6 : Real.log j ≤ 2 * Real.log (grid ((i : ℝ) + 2) (j + 1)) := by
          refine le_trans (Real.log_le_log (by exact_mod_cast hj) ?_) h4
          push_cast; linarith
        simp only [Function.comp_apply] at h5
        calc r k ^ 2 * Real.log j ≤ r k ^ 2 * (2 * Real.log (grid ((i : ℝ) + 2) (j + 1))) := by
              gcongr
          _ = 2 * (r k ^ 2 * Real.log (grid ((i : ℝ) + 2) (j + 1))) := by ring
          _ ≤ 2 * (δ / 2 * (grid ((i : ℝ) + 2) (j + 1) : ℝ) ^ β) :=
            mul_le_mul_of_nonneg_left h5 zero_le_two
          _ = _ := by ring)
    filter_upwards [h] with ω hω _
    exact hω
  filter_upwards [hL, hu, D.upper_all_fwd hβ hr, D.neg.upper_all_fwd hβ hr, hlow]
    with ω h1 h2 h3 h4 h5
  refine ⟨fun b hb ↦ upper_div h1 hb fun c a hc hca hLc ↦
    h3 c a hc hca (upper_event hβ.ne' h2 hLc), fun b hb ↦ ?_⟩
  obtain ⟨c, hc1, -⟩ := exists_rat_btwn (show L ω < L ω + 1 by linarith)
  obtain ⟨a, ha1, -⟩ := exists_rat_btwn (show (c : ℝ) < c + 1 by linarith)
  have h6 := h4 c a (h1.trans hc1) ha1 (upper_event hβ.ne' h2 hc1)
  obtain ⟨i, c₀, hc0, h7, h8, h9⟩ := choose_params (a := a) h1 hb hp0 hp1
  have hq := hq1 i
  have h10 := h5 i c₀ hc0 (two_event hβ.ne' h2 h7 h8) a b
    (fun j ↦ ∑ k ∈ Finset.range (grid ((i : ℝ) + 2) (j + 1)), e k ω) h9 (by
      filter_upwards [(grid_atTop hq).eventually h6] with j hj
      rw [← Finset.sum_range_add_sum_Ico _ (grid_mono hq (Nat.le_succ j))]
      rw [Finset.sum_neg_distrib] at hj
      linarith)
  exact ((grid_atTop hq).comp (tendsto_add_atTop_nat 1)).frequently h10

/-- Law of the iterated logarithm for the tails of a convergent sum. -/
private lemma lil_tail [IsProbabilityMeasure μ] (D : Diffs μ F e u r) (hβ : β < 0)
    (hr : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ k, n ≤ k →
      r k ^ 2 * Real.log n ≤ δ * (n : ℝ) ^ β)
    {L : Ω → ℝ} {R : ℕ → Ω → ℝ} (hL : ∀ᵐ ω ∂μ, 0 < L ω)
    (hu : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ u k ω / inc β k) atTop (𝓝 (L ω)))
    (hR : ∀ᵐ ω ∂μ, ∀ n, Tendsto (fun N ↦ ∑ k ∈ Finset.Ico n N, e k ω) atTop (𝓝 (R n ω))) :
    ∀ᵐ ω ∂μ, IsLs (fun n ↦ R n ω / √(2 * lil β n)) (√(L ω)) := by
  set p : ℕ → ℝ := fun i ↦ ((i : ℝ) + 2) ^ β with hp
  have hq1 : ∀ i : ℕ, (1 : ℝ) < (i : ℝ) + 2 := fun i ↦ by
    linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hp1 : ∀ i, p i < 1 := fun i ↦ Real.rpow_lt_one_of_one_lt_of_neg (hq1 i) hβ
  have hp0 : Tendsto p atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (neg_pos.2 hβ)).comp
      (tendsto_atTop_add_const_right _ (2 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ)))
    refine h.congr fun i ↦ ?_
    simp [hp]
  have hlow : ∀ᵐ ω ∂μ, ∀ (i : ℕ) (c₀ : ℚ), (0 : ℝ) < c₀ →
      (∀ᶠ k in atTop, (1 - (1 / ((i : ℝ) + 1)) ^ 2 / 30) * (c₀ * inc β k) ≤ u k ω ∧
        u k ω ≤ (1 + (1 / ((i : ℝ) + 1)) ^ 2 / 30) * (c₀ * inc β k)) →
      ∀ (a b : ℝ) (Z : ℕ → ℝ),
      b < (1 - 1 / ((i : ℝ) + 1)) * √(c₀ * (1 - p i) / (1 + 4 * (1 / ((i : ℝ) + 1)))) -
        √(a * p i) →
      (∀ᶠ j in atTop, ∑ k ∈ Finset.Ico (grid ((i : ℝ) + 2) j) (grid ((i : ℝ) + 2) (j + 1)),
        e k ω - √(2 * (a * lil β (grid ((i : ℝ) + 2) (j + 1)))) ≤ Z j) →
      ∃ᶠ j in atTop, b ≤ Z j / √(2 * lil β (grid ((i : ℝ) + 2) j)) := by
    refine ae_all_iff.2 fun i ↦ ae_all_iff.2 fun c₀ ↦ ?_
    by_cases hc : (0 : ℝ) < c₀
    swap
    · exact ae_of_all _ fun ω h ↦ absurd h hc
    have hq := hq1 i
    have hN : ∀ j, (0 : ℝ) < (grid ((i : ℝ) + 2) j : ℝ) ^ β := fun j ↦
      Real.rpow_pos_of_pos (by exact_mod_cast grid_pos hq j) β
    have hε1 : 1 / ((i : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    have h := D.lower_ls (β := β) hq (ε := 1 / ((i : ℝ) + 1))
      (η := (1 / ((i : ℝ) + 1)) ^ 2 / 30) (p := p i)
      (w := fun j ↦ (grid ((i : ℝ) + 2) j : ℝ) ^ β)
      (x := fun j ↦ lil β (grid ((i : ℝ) + 2) j)) (y := fun j ↦ lil β (grid ((i : ℝ) + 2) (j + 1)))
      (by positivity) hε1 (by positivity) le_rfl hc (hp1 i) hN
      ((grid_atTop hq).eventually (lil_pos β)) (by
        refine ((grid_rpow hq β).const_sub 1).congr fun j ↦ ?_
        have h2 := sum_incr_neg hβ (grid_pos hq j) (grid_mono hq (Nat.le_succ j))
        have h3 := (hN j).ne'
        simp only [inc]
        rw [h2, sub_div, div_self h3]) (grid_lil hq β) (grid_lil_ratio hq β) (fun δ hδ ↦ by
        filter_upwards [(grid_atTop hq).eventually (hr (δ / 2) (by positivity)),
          grid_log_le hq] with j h3 h4 k hk
        have h5 := h3 k (Finset.mem_Ico.1 hk).1
        calc r k ^ 2 * Real.log j ≤ r k ^ 2 * (2 * Real.log (grid ((i : ℝ) + 2) j)) := by
              gcongr
          _ = 2 * (r k ^ 2 * Real.log (grid ((i : ℝ) + 2) j)) := by ring
          _ ≤ 2 * (δ / 2 * (grid ((i : ℝ) + 2) j : ℝ) ^ β) :=
            mul_le_mul_of_nonneg_left h5 zero_le_two
          _ = _ := by ring)
    filter_upwards [h] with ω hω _
    exact hω
  filter_upwards [hL, hu, hR, D.upper_all_tail hβ hr, D.neg.upper_all_tail hβ hr, hlow]
    with ω h1 h2 hRω h3 h4 h5
  refine ⟨fun b hb ↦ upper_div h1 hb fun c a hc hca hLc ↦
    h3 c a hc hca (upper_event hβ.ne h2 hLc) _ hRω, fun b hb ↦ ?_⟩
  obtain ⟨c, hc1, -⟩ := exists_rat_btwn (show L ω < L ω + 1 by linarith)
  obtain ⟨a, ha1, -⟩ := exists_rat_btwn (show (c : ℝ) < c + 1 by linarith)
  have h6 := h4 c a (h1.trans hc1) ha1 (upper_event hβ.ne h2 hc1) (fun n ↦ -R n ω) (fun n ↦ by
    simpa only [Finset.sum_neg_distrib] using (hRω n).neg)
  obtain ⟨i, c₀, hc0, h7, h8, h9⟩ := choose_params (a := a) h1 hb hp0 hp1
  have hq := hq1 i
  have h10 := h5 i c₀ hc0 (two_event hβ.ne h2 h7 h8) a b
    (fun j ↦ R (grid ((i : ℝ) + 2) j) ω) h9 (by
      filter_upwards [((grid_atTop hq).comp (tendsto_add_atTop_nat 1)).eventually h6] with j hj
      have hm := grid_mono hq (Nat.le_succ j)
      have h11 : R (grid ((i : ℝ) + 2) j) ω =
          ∑ k ∈ Finset.Ico (grid ((i : ℝ) + 2) j) (grid ((i : ℝ) + 2) (j + 1)), e k ω +
            R (grid ((i : ℝ) + 2) (j + 1)) ω := by
        refine tendsto_nhds_unique (hRω _)
          (((hRω (grid ((i : ℝ) + 2) (j + 1))).const_add _).congr' ?_)
        filter_upwards [eventually_ge_atTop (grid ((i : ℝ) + 2) (j + 1))] with N hN
        exact Finset.sum_Ico_consecutive _ hm hN
      simp only [Function.comp_apply] at hj
      rw [h11]
      linarith)
  exact (grid_atTop hq).frequently h10

end Diffs

end Lil

section Law

variable {α θ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hθ : -α < θ)

/-- The filtration of the path. -/
private abbrev Fil : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace ((n : ℕ) → n.Partition)) :=
  Filtration.piLE

private lemma meas_eval {k l : ℕ} (hkl : k ≤ l) :
    Measurable[Fil l] fun x : (n : ℕ) → n.Partition ↦ x k := by
  have h : (fun x : (n : ℕ) → n.Partition ↦ x k) =
      (fun y : (i : Finset.Iic l) → (i : ℕ).Partition ↦ y ⟨k, Finset.mem_Iic.2 hkl⟩) ∘
        Preorder.frestrictLe l := rfl
  rw [h]
  have h1 : (Fil l : MeasurableSpace ((n : ℕ) → n.Partition)) =
      MeasurableSpace.pi.comap (Preorder.frestrictLe l) := Filtration.piLE_eq_comap_frestrictLe l
  rw [h1]
  exact (measurable_pi_apply _).comp (comap_measurable _)

private lemma pred_eval {k l : ℕ} (hkl : k ≤ l) (f : k.Partition → ℝ) :
    Pred Fil l (fun x : (n : ℕ) → n.Partition ↦ f (x k)) := by
  refine ⟨((measurable_of_finite f).comp (meas_eval hkl)).stronglyMeasurable, ?_⟩
  obtain ⟨C, hC⟩ := (Set.finite_range fun π ↦ |f π|).bddAbove
  exact ⟨C, fun x ↦ hC ⟨x k, rfl⟩⟩

private lemma one_step {k : ℕ} (hk : k ≠ 0) (G : k.Partition → Multiset ℕ → ℝ) :
    (law α θ hα₀ hα₁ hθ)[fun x ↦ G (x k) (x (k + 1)).parts | Fil k]
      =ᵐ[law α θ hα₀ hα₁ hθ] fun x ↦
        (θ + α * (x k).parts.card) / (θ + k) * G (x k) (1 ::ₘ (x k).parts) +
          ∑ j ∈ (x k).parts.toFinset, (x k).parts.count j * (j - α) / (θ + k) *
            G (x k) ((j + 1) ::ₘ (x k).parts.erase j) := by
  set κ : (n : ℕ) → Kernel ((i : Finset.Iic n) → (i : ℕ).Partition) (n + 1).Partition :=
    fun k ↦ (stepKernel α θ hα₀ hα₁ hθ k).comap (fun x ↦ x ⟨k, Finset.mem_Iic.2 le_rfl⟩)
      (measurable_pi_apply _) with hκ
  have instLocalAuto1 : Nonempty (k + 1).Partition := ⟨Nat.Partition.indiscrete _⟩
  have hcd : condDistrib (fun x : (n : ℕ) → n.Partition ↦ x (k + 1)) (Preorder.frestrictLe k)
      (law α θ hα₀ hα₁ hθ) =ᵐ[(law α θ hα₀ hα₁ hθ).map (Preorder.frestrictLe k)] κ k :=
    Kernel.condDistrib_trajMeasure (X := fun n ↦ n.Partition)
      (μ₀ := (Measure.dirac default : Measure (0 : ℕ).Partition)) (κ := κ) (a := k)
  have hcd' := ae_of_ae_map (by fun_prop) hcd
  set f : ((i : Finset.Iic k) → (i : ℕ).Partition) × (k + 1).Partition → ℝ :=
    fun p ↦ G (p.1 ⟨k, Finset.mem_Iic.2 le_rfl⟩) p.2.parts with hf
  have hfm : StronglyMeasurable f := (measurable_of_finite f).stronglyMeasurable
  have hG1 : ∀ x : (n : ℕ) → n.Partition,
      f (Preorder.frestrictLe k x, x (k + 1)) = G (x k) (x (k + 1)).parts := fun _ ↦ rfl
  have hint : Integrable (fun x : (n : ℕ) → n.Partition ↦
      f (Preorder.frestrictLe k x, x (k + 1))) (law α θ hα₀ hα₁ hθ) := by
    obtain ⟨C, hC⟩ := (Set.finite_range fun p ↦ |f p|).bddAbove
    refine Integrable.of_bound (hfm.comp_measurable (by fun_prop)).aestronglyMeasurable C
      (ae_of_all _ fun x ↦ hC ⟨_, rfl⟩)
  have h1 := condExp_prod_ae_eq_integral_condDistrib (μ := law α θ hα₀ hα₁ hθ)
    (X := Preorder.frestrictLe k) (Y := fun x : (n : ℕ) → n.Partition ↦ x (k + 1))
    (by fun_prop) (measurable_pi_apply (k + 1)).aemeasurable hfm hint
  have hFil : (Fil k : MeasurableSpace ((n : ℕ) → n.Partition)) =
      MeasurableSpace.pi.comap (Preorder.frestrictLe k) := Filtration.piLE_eq_comap_frestrictLe k
  rw [hFil]
  refine h1.trans ?_
  filter_upwards [hcd'] with x hx
  rw [hx]
  have h2 : κ k (Preorder.frestrictLe k x) = stepKernel α θ hα₀ hα₁ hθ k (x k) := by
    rw [hκ]
    exact Kernel.comap_apply _ _ _
  rw [h2, integral_fintype Integrable.of_finite]
  have h3 : ∀ π' : (k + 1).Partition, (stepKernel α θ hα₀ hα₁ hθ k (x k)).real {π'} =
      step α θ (x k) π' := by
    intro π'
    rw [measureReal_def, stepKernel_apply_singleton,
      ENNReal.toReal_ofReal (step_nonneg hα₀ hα₁ hθ _ _)]
  simp only [h3, smul_eq_mul]
  exact sum_step_mul α θ hk (x k) (G (x k))

end Law

section Urn

variable {α θ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hθ : -α < θ)

private lemma card_pos' {k : ℕ} (hk : k ≠ 0) (π : k.Partition) : (1 : ℝ) ≤ π.parts.card := by
  have h : 0 < π.parts.card := by
    refine Multiset.card_pos.2 fun h ↦ hk ?_
    have h1 := π.parts_sum
    rw [h, Multiset.sum_zero] at h1
    exact h1.symm
  exact_mod_cast h

private lemma count_zero (k : ℕ) (π : k.Partition) : π.parts.count 0 = 0 :=
  Multiset.count_eq_zero_of_notMem fun h ↦ absurd (π.parts_pos h) (lt_irrefl 0)

include hα₁ hθ in
private lemma den_pos {k : ℕ} (hk : k ≠ 0) : 0 < θ + k := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
  linarith

private lemma sum_sizes (α : ℝ) {k : ℕ} (π : k.Partition) :
    ∑ j ∈ π.parts.toFinset, (π.parts.count j : ℝ) * (j - α) = k - α * π.parts.card := by
  have hcount : ∑ j ∈ π.parts.toFinset, (π.parts.count j : ℝ) = π.parts.card := by
    exact_mod_cast Multiset.toFinset_sum_count_eq π.parts
  have hsize : ∑ j ∈ π.parts.toFinset, (π.parts.count j * j : ℝ) = k := by
    have hs : (∑ j ∈ π.parts.toFinset, π.parts.count j * j) = k := by
      simpa [nsmul_eq_mul] using (Finset.sum_multiset_count π.parts).symm.trans π.parts_sum
    exact_mod_cast hs
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hcount, hsize]
  ring

/-- A property of consecutive states that holds for the two kinds of moves holds almost surely
along the path. -/
private lemma ae_step {k : ℕ} (hk : k ≠ 0) (Q : k.Partition → Multiset ℕ → Prop)
    (h1 : ∀ π : k.Partition, Q π (1 ::ₘ π.parts))
    (h2 : ∀ π : k.Partition, ∀ j ∈ π.parts, Q π ((j + 1) ::ₘ π.parts.erase j)) :
    ∀ᵐ x ∂law α θ hα₀ hα₁ hθ, Q (x k) (x (k + 1)).parts := by
  classical
  set G : k.Partition → Multiset ℕ → ℝ := fun π m ↦ if Q π m then 0 else 1 with hG
  have h := one_step hα₀ hα₁ hθ hk G
  have h3 : (law α θ hα₀ hα₁ hθ)[fun x ↦ G (x k) (x (k + 1)).parts | Fil k]
      =ᵐ[law α θ hα₀ hα₁ hθ] fun _ ↦ (0 : ℝ) := by
    filter_upwards [h] with x hx
    rw [hx, Finset.sum_eq_zero fun j hj ↦ ?_]
    · simp [hG, h1]
    · simp [hG, h2 (x k) j (Multiset.mem_toFinset.1 hj)]
  have hint : Integrable (fun x : (n : ℕ) → n.Partition ↦ G (x k) (x (k + 1)).parts)
      (law α θ hα₀ hα₁ hθ) := by
    refine Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun x ↦ ?_)
    · have h4 : Measurable fun p : k.Partition × (k + 1).Partition ↦ G p.1 p.2.parts :=
        measurable_of_finite _
      exact (h4.comp ((measurable_pi_apply k).prodMk
        (measurable_pi_apply (k + 1)))).aestronglyMeasurable
    · simp only [hG]
      split_ifs <;> simp
  have h4 : ∫ x, G (x k) (x (k + 1)).parts ∂law α θ hα₀ hα₁ hθ = 0 := by
    rw [← integral_condExp (Filtration.le Fil k), integral_congr_ae h3, integral_zero]
  have h5 := (integral_eq_zero_iff_of_nonneg (fun x ↦ by
    simp only [hG, Pi.zero_apply]
    split_ifs <;> simp) hint).1 h4
  filter_upwards [h5] with x hx
  by_contra h
  simp [hG, h] at hx

/-- One step for a function of the number of blocks. -/
private lemma step_card {k : ℕ} (hk : k ≠ 0) (f : k.Partition → ℕ → ℝ) :
    (law α θ hα₀ hα₁ hθ)[fun x ↦ f (x k) (x (k + 1)).parts.card | Fil k]
      =ᵐ[law α θ hα₀ hα₁ hθ] fun x ↦
        (θ + α * (x k).parts.card) / (θ + k) * f (x k) ((x k).parts.card + 1) +
          (k - α * (x k).parts.card) / (θ + k) * f (x k) (x k).parts.card := by
  filter_upwards [one_step hα₀ hα₁ hθ hk fun π m ↦ f π m.card] with x hx
  refine hx.trans ?_
  rw [Multiset.card_cons]
  congr 1
  rw [← sum_sizes, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have h1 := Multiset.mem_toFinset.1 hj
  rw [Multiset.card_cons, Multiset.card_erase_add_one h1]

/-- For `k ≥ 1`, the probability that the next draw creates a block of size `r`. -/
private noncomputable def birth (α θ : ℝ) (r k : ℕ) (π : k.Partition) : ℝ :=
  if r = 1 then (θ + α * π.parts.card) / (k + θ)
  else (r - 1 - α) * π.parts.count (r - 1) / (k + θ)

/-- The probability that the next draw destroys a block of size `r`. -/
private noncomputable def death (α θ : ℝ) (r k : ℕ) (π : k.Partition) : ℝ :=
  (r - α) * π.parts.count r / (k + θ)

/-- One step for a function of the number of blocks of size `r`. -/
private lemma step_count {k : ℕ} (hk : k ≠ 0) {r : ℕ} (hr : 0 < r)
    (g : k.Partition → ℝ → ℝ) :
    (law α θ hα₀ hα₁ hθ)[fun x ↦ g (x k) ((x (k + 1)).parts.count r : ℝ) | Fil k]
      =ᵐ[law α θ hα₀ hα₁ hθ] fun x ↦
        birth α θ r k (x k) * g (x k) ((x k).parts.count r + 1) +
          death α θ r k (x k) * g (x k) ((x k).parts.count r - 1) +
          (1 - birth α θ r k (x k) - death α θ r k (x k)) * g (x k) ((x k).parts.count r : ℝ) := by
  filter_upwards [one_step hα₀ hα₁ hθ hk fun π m ↦ g π (m.count r : ℝ)] with x hx
  refine hx.trans ?_
  have hd := (den_pos hα₁ hθ hk).ne'
  have hd' : (k : ℝ) + θ ≠ 0 := by rwa [add_comm]
  set π := x k with hπ
  set c : ℝ := (π.parts.count r : ℝ) with hc
  have h1 : ∀ j ∈ π.parts.toFinset,
      (π.parts.count j : ℝ) * (j - α) / (θ + k) *
        g π (((j + 1) ::ₘ π.parts.erase j).count r : ℝ) =
      (π.parts.count j : ℝ) * (j - α) / (θ + k) * g π c +
        (if j = r - 1 then (π.parts.count j : ℝ) * (j - α) / (θ + k) * (g π (c + 1) - g π c)
          else 0) +
        (if j = r then (π.parts.count j : ℝ) * (j - α) / (θ + k) * (g π (c - 1) - g π c)
          else 0) := by
    intro j hj
    have hjm := Multiset.mem_toFinset.1 hj
    have hj0 : 0 < j := π.parts_pos hjm
    by_cases h2 : j = r
    · have h3 : j ≠ r - 1 := by omega
      have h4 : (((j + 1) ::ₘ π.parts.erase j).count r : ℝ) = c - 1 := by
        rw [Multiset.count_cons_of_ne (by omega), ← h2, Multiset.count_erase_self, hc, ← h2,
          Nat.cast_sub (Multiset.count_pos.2 hjm), Nat.cast_one]
      rw [h4, ite_eq_right h3, ite_eq_left h2]
      ring
    · by_cases h3 : j = r - 1
      · have h4 : (((j + 1) ::ₘ π.parts.erase j).count r : ℝ) = c + 1 := by
          have h5 : r = j + 1 := by omega
          rw [h5, Multiset.count_cons_self, Multiset.count_erase_of_ne (by omega), hc, h5]
          push_cast
          ring
        rw [h4, ite_eq_left h3, ite_eq_right h2]
        ring
      · have h4 : (((j + 1) ::ₘ π.parts.erase j).count r : ℝ) = c := by
          rw [Multiset.count_cons_of_ne (by omega), Multiset.count_erase_of_ne (Ne.symm h2)]
        rw [h4, ite_eq_right h3, ite_eq_right h2]
        ring
  have hzero : ∀ i, i ∉ π.parts.toFinset → (π.parts.count i : ℝ) = 0 := by
    intro i hi
    have : i ∉ π.parts := fun h ↦ hi (Multiset.mem_toFinset.2 h)
    exact_mod_cast Multiset.count_eq_zero_of_notMem this
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq', ← Finset.sum_mul, ← Finset.sum_div, sum_sizes]
  have h2 : (if r - 1 ∈ π.parts.toFinset then
      (π.parts.count (r - 1) : ℝ) * (((r - 1 : ℕ) : ℝ) - α) / (θ + k) * (g π (c + 1) - g π c)
        else 0) =
      (π.parts.count (r - 1) : ℝ) * (((r - 1 : ℕ) : ℝ) - α) / (θ + k) *
        (g π (c + 1) - g π c) := by
    split_ifs with h
    · rfl
    · rw [hzero _ h]; ring
  have h3 : (if r ∈ π.parts.toFinset then
      (π.parts.count r : ℝ) * ((r : ℝ) - α) / (θ + k) * (g π (c - 1) - g π c) else 0) =
      (π.parts.count r : ℝ) * ((r : ℝ) - α) / (θ + k) * (g π (c - 1) - g π c) := by
    split_ifs with h
    · rfl
    · rw [hzero _ h]; ring
  rw [h2, h3, Nat.cast_sub hr, Nat.cast_one]
  by_cases h4 : r = 1
  · have h5 : ((1 ::ₘ π.parts).count r : ℝ) = c + 1 := by
      rw [hc, h4, Multiset.count_cons_self]
      push_cast
      ring
    have h6 : (π.parts.count (r - 1) : ℝ) = 0 := by
      rw [h4]
      exact_mod_cast count_zero k π
    rw [h5, h6]
    simp only [birth, death, ite_eq_left h4]
    rw [← hc]
    field_simp
    ring
  · have h5 : ((1 ::ₘ π.parts).count r : ℝ) = c := by
      rw [Multiset.count_cons_of_ne h4]
    rw [h5]
    simp only [birth, death, ite_eq_right h4]
    rw [← hc]
    field_simp
    ring

include hα₀ hα₁ hθ in
private lemma birth_death {k : ℕ} (hk : k ≠ 0) {r : ℕ} (hr : 0 < r) (π : k.Partition) :
    0 ≤ birth α θ r k π ∧ 0 ≤ death α θ r k π ∧ birth α θ r k π + death α θ r k π ≤ 1 := by
  have hd := den_pos hα₁ hθ hk
  have hd' : 0 < (k : ℝ) + θ := by linarith
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hK := card_pos' hk π
  have hsum := sum_sizes α π
  have hnn : ∀ j ∈ π.parts.toFinset, 0 ≤ (π.parts.count j : ℝ) * (j - α) := by
    intro j hj
    have : (1 : ℝ) ≤ j := by exact_mod_cast π.parts_pos (Multiset.mem_toFinset.1 hj)
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hd0 : 0 ≤ death α θ r k π :=
    div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) hd'.le
  have hzero : ∀ i, i ∉ π.parts.toFinset → (π.parts.count i : ℝ) = 0 := by
    intro i hi
    have : i ∉ π.parts := fun h ↦ hi (Multiset.mem_toFinset.2 h)
    exact_mod_cast Multiset.count_eq_zero_of_notMem this
  have hone : (π.parts.count r : ℝ) * (r - α) ≤ k - α * π.parts.card := by
    rw [← hsum]
    by_cases h : r ∈ π.parts.toFinset
    · exact Finset.single_le_sum (f := fun j : ℕ ↦ (π.parts.count j : ℝ) * (j - α)) hnn h
    · rw [hzero r h, zero_mul]
      exact Finset.sum_nonneg hnn
  by_cases h1 : r = 1
  · refine ⟨?_, hd0, ?_⟩
    · simp only [birth, ite_eq_left h1]
      refine div_nonneg ?_ hd'.le
      nlinarith
    · simp only [birth, death, ite_eq_left h1]
      rw [← add_div, div_le_one hd']
      linarith
  · have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast (by omega : 2 ≤ r)
    refine ⟨?_, hd0, ?_⟩
    · simp only [birth, ite_eq_right h1]
      exact div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) hd'.le
    · simp only [birth, death, ite_eq_right h1]
      rw [← add_div, div_le_one hd']
      have h2 : (π.parts.count (r - 1) : ℝ) * (r - 1 - α) + (π.parts.count r : ℝ) * (r - α) ≤
          k - α * π.parts.card := by
        have hcast : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub hr, Nat.cast_one]
        by_cases h : r ∈ π.parts.toFinset
        · by_cases h' : r - 1 ∈ π.parts.toFinset
          · rw [← hsum]
            have h3 := Finset.add_le_sum (f := fun j : ℕ ↦ (π.parts.count j : ℝ) * (j - α))
              hnn h' h (by omega)
            simpa only [hcast] using h3
          · rw [hzero _ h', zero_mul, zero_add]
            exact hone
        · rw [hzero r h, zero_mul, add_zero, ← hsum]
          by_cases h' : r - 1 ∈ π.parts.toFinset
          · have h3 := Finset.single_le_sum
              (f := fun j : ℕ ↦ (π.parts.count j : ℝ) * (j - α)) hnn h'
            simpa only [hcast] using h3
          · rw [hzero _ h', zero_mul]
            exact Finset.sum_nonneg hnn
      nlinarith

end Urn

section Moments

variable {α θ : ℝ}

/-- The ratio `Γ(y + s) / Γ(y)`. -/
private noncomputable def gr (s y : ℝ) : ℝ := Real.Gamma (y + s) / Real.Gamma y

private lemma gr_pos {s y : ℝ} (hy : 0 < y) (hys : 0 < y + s) : 0 < gr s y :=
  div_pos (Real.Gamma_pos_of_pos hys) (Real.Gamma_pos_of_pos hy)

private lemma gr_succ {s y : ℝ} (hy : 0 < y) (hys : 0 < y + s) :
    gr s (y + 1) = (y + s) / y * gr s y := by
  have h1 := (Real.Gamma_pos_of_pos hy).ne'
  rw [gr, gr, show y + 1 + s = (y + s) + 1 by ring, Real.Gamma_add_one hys.ne',
    Real.Gamma_add_one hy.ne']
  field_simp

private lemma gr_sq_le {p y : ℝ} (hp : 0 ≤ p) (hy : 0 < y) : gr p y ^ 2 ≤ gr (2 * p) y := by
  have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := y) (t := y + 2 * p)
    (a := 1 / 2) (b := 1 / 2) hy (by linarith) (by norm_num) (by norm_num) (by norm_num)
  rw [show 1 / 2 * y + 1 / 2 * (y + 2 * p) = y + p by ring, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow] at h
  have h1 := Real.Gamma_pos_of_pos hy
  have h2 : 0 < Real.Gamma (y + 2 * p) := Real.Gamma_pos_of_pos (by linarith)
  have h3 : 0 < Real.Gamma (y + p) := Real.Gamma_pos_of_pos (by linarith)
  have h4 : Real.Gamma (y + p) ^ 2 ≤ Real.Gamma y * Real.Gamma (y + 2 * p) := by
    calc Real.Gamma (y + p) ^ 2 ≤ (√(Real.Gamma y) * √(Real.Gamma (y + 2 * p))) ^ 2 :=
          pow_le_pow_left₀ h3.le h 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt h1.le, Real.sq_sqrt h2.le]
  rw [gr, gr, div_pow, div_le_div_iff₀ (by positivity) h1]
  nlinarith

private lemma gr_ratio (s t : ℝ) :
    Tendsto (fun n : ℕ ↦ gr s (n + t) / (n : ℝ) ^ s) atTop (𝓝 1) := by
  refine (gamma_ratio (t + s) t).congr fun n ↦ ?_
  rw [gr, add_sub_cancel_left, add_assoc]

/-- The martingale `Γ(K_n + θ/α + s) / Γ(K_n + θ/α)`, normalized. -/
private noncomputable def mN (α θ s : ℝ) (n : ℕ) (x : (n : ℕ) → n.Partition) : ℝ :=
  if n = 0 then gr s (1 + θ / α) / gr (α * s) (1 + θ)
  else gr s ((x n).parts.card + θ / α) / gr (α * s) (n + θ)

private lemma mN_zero (s : ℝ) (x : (n : ℕ) → n.Partition) : mN α θ s 0 x = mN α θ s 1 x := by
  simp [mN]

private lemma mN_pred (s : ℝ) (n : ℕ) : Pred Fil n (mN α θ s n) := by
  by_cases h : n = 0
  · have h1 : mN α θ s n = fun _ ↦ gr s (1 + θ / α) / gr (α * s) (1 + θ) := by
      funext x
      simp [mN, h]
    rw [h1]
    exact Pred.const _ _
  · have h1 := pred_eval le_rfl fun π : n.Partition ↦
      gr s (π.parts.card + θ / α) / gr (α * s) (n + θ)
    convert h1 using 2 with x
    simp [mN, h]

private lemma base_pos (hα₀ : 0 < α) (hθ : -α < θ) : 0 < 1 + θ / α := by
  have : -1 < θ / α := by rw [lt_div_iff₀ hα₀]; linarith
  linarith

private lemma mN_facts (hα₀ : 0 < α) (hα₁ : α < 1) (hθ : -α < θ) {s : ℝ}
    (hs : -(1 + θ / α) < s) {n : ℕ} (hn : n ≠ 0) (π : n.Partition) :
    0 < (π.parts.card : ℝ) + θ / α ∧ 0 < (π.parts.card : ℝ) + θ / α + s ∧ 0 < (n : ℝ) + θ ∧
      0 < (n : ℝ) + θ + α * s := by
  have h1 := card_pos' hn π
  have h2 := base_pos hα₀ hθ
  have h3 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  have h4 : α * -(1 + θ / α) < α * s := mul_lt_mul_of_pos_left hs hα₀
  have h5 : α * -(1 + θ / α) = -α - θ := by field_simp; ring
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma mN_pos (hα₀ : 0 < α) (hα₁ : α < 1) (hθ : -α < θ) {s : ℝ}
    (hs : -(1 + θ / α) < s) (n : ℕ) (x : (n : ℕ) → n.Partition) : 0 < mN α θ s n x := by
  have key : ∀ n : ℕ, n ≠ 0 → 0 < mN α θ s n x := by
    intro n hn
    obtain ⟨h1, h2, h3, h4⟩ := mN_facts hα₀ hα₁ hθ hs hn (x n)
    simp only [mN, ite_eq_right hn]
    exact div_pos (gr_pos h1 h2) (gr_pos h3 h4)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [mN_zero]
    exact key 1 one_ne_zero
  · exact key n hn.ne'

private lemma mN_martingale (hα₀ : 0 < α) (hα₁ : α < 1) (hθ : -α < θ) {s : ℝ}
    (hs : -(1 + θ / α) < s) : Martingale (mN α θ s) Fil (law α θ hα₀.le hα₁ hθ) := by
  refine martingale_nat (fun n ↦ (mN_pred s n).1) (fun n ↦ (mN_pred s n).integrable) fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn
    have h1 : mN α θ s (0 + 1) = fun _ ↦ gr s (1 + θ / α) / gr (α * s) (1 + θ) := by
      funext x
      rw [zero_add, ← mN_zero]
      simp [mN]
    have h2 : mN α θ s 0 = fun _ ↦ gr s (1 + θ / α) / gr (α * s) (1 + θ) := by
      funext x
      simp [mN]
    rw [h1, h2, condExp_const (Filtration.le Fil 0)]
  · have h := step_card hα₀.le hα₁ hθ hn fun _ c ↦
      gr s ((c : ℝ) + θ / α) / gr (α * s) (((n + 1 : ℕ) : ℝ) + θ)
    have h1 : mN α θ s (n + 1) = fun x ↦
        gr s (((x (n + 1)).parts.card : ℝ) + θ / α) / gr (α * s) (((n + 1 : ℕ) : ℝ) + θ) := by
      funext x
      simp [mN]
    rw [h1]
    filter_upwards [h] with x hx
    rw [hx]
    obtain ⟨h1, h2, h3, h4⟩ := mN_facts hα₀ hα₁ hθ hs hn (x n)
    simp only [mN, ite_eq_right hn]
    set y : ℝ := ((x n).parts.card : ℝ) + θ / α with hy
    set m : ℝ := (n : ℝ) + θ with hm
    have h5 : (((x n).parts.card + 1 : ℕ) : ℝ) + θ / α = y + 1 := by
      rw [hy]; push_cast; ring
    have h6 : ((n + 1 : ℕ) : ℝ) + θ = m + 1 := by rw [hm]; push_cast; ring
    have h7 : θ + α * ((x n).parts.card : ℝ) = α * y := by rw [hy]; field_simp; ring
    have h8 : (n : ℝ) - α * ((x n).parts.card : ℝ) = m - α * y := by rw [← h7, hm]; ring
    have h9 : θ + (n : ℝ) = m := by rw [hm]; ring
    rw [h5, h6, h7, h8, h9, gr_succ h1 h2, gr_succ h3 h4]
    have hA := gr_pos h1 h2
    have hB := gr_pos h3 h4
    field_simp
    ring

private lemma mN_integral (hα₀ : 0 < α) (hα₁ : α < 1) (hθ : -α < θ) {s : ℝ}
    (hs : -(1 + θ / α) < s) (n : ℕ) : ∫ x, mN α θ s n x ∂law α θ hα₀.le hα₁ hθ =
      gr s (1 + θ / α) / gr (α * s) (1 + θ) := by
  have h := (mN_martingale hα₀ hα₁ hθ hs).2 0 n (Nat.zero_le n)
  rw [← integral_condExp (Filtration.le Fil 0), integral_congr_ae h]
  simp [mN]

private lemma mN_conv (hα₀ : 0 < α) (hα₁ : α < 1) (hθ : -α < θ) {s : ℝ}
    (hs : -(1 + θ / α) < s) :
    ∀ᵐ x ∂law α θ hα₀.le hα₁ hθ, ∃ c, Tendsto (fun n ↦ mN α θ s n x) atTop (𝓝 c) := by
  refine (mN_martingale hα₀ hα₁ hθ hs).submartingale.exists_ae_tendsto_of_bdd ?_
  refine (iSup_le fun n ↦ ?_).trans_lt
    (ENNReal.ofReal_lt_top (r := gr s (1 + θ / α) / gr (α * s) (1 + θ)))
  have hi := (mN_pred (α := α) (θ := θ) s n).integrable (μ := law α θ hα₀.le hα₁ hθ)
  rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hi, ← mN_integral hα₀ hα₁ hθ hs n]
  refine le_of_eq (congrArg _ (integral_congr_ae (ae_of_all _ fun x ↦ ?_)))
  exact Real.norm_of_nonneg (mN_pos hα₀ hα₁ hθ hs n x).le

/-- Almost sure convergence of `K_n / n ^ α` to a positive limit. -/
private lemma conv_S (hα₀ : 0 < α) (hα₁ : α < 1) (hθ : -α < θ) :
    ∀ᵐ x ∂law α θ hα₀.le hα₁ hθ, 0 < diversity α x ∧
      Tendsto (fun n : ℕ ↦ ((x n).parts.card : ℝ) / (n : ℝ) ^ α) atTop
        (𝓝 (diversity α x)) := by
  have hb := base_pos hα₀ hθ
  set s : ℝ := -min ((1 + θ / α) / 2) (1 / 2) with hs
  have hm0 : 0 < min ((1 + θ / α) / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
  have hm1 : min ((1 + θ / α) / 2) (1 / 2) ≤ (1 + θ / α) / 2 := min_le_left _ _
  have hm2 : min ((1 + θ / α) / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hs0 : s < 0 := by linarith
  have hs1 : -(1 + θ / α) < s := by linarith
  have hnpow : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ^ α := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact Real.rpow_pos_of_pos (by exact_mod_cast hn) α
  have hpowt : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα₀).comp tendsto_natCast_atTop_atTop
  filter_upwards [mN_conv hα₀ hα₁ hθ (show -(1 + θ / α) < 1 by linarith),
    mN_conv hα₀ hα₁ hθ hs1] with x ⟨c, hc⟩ ⟨d, hd⟩
  have h1 : Tendsto (fun n : ℕ ↦ (((x n).parts.card : ℝ) + θ / α) / (n : ℝ) ^ α) atTop
      (𝓝 c) := by
    have h2 := hc.mul (gr_ratio (α * 1) θ)
    simp only [mul_one] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : n ≠ 0 := by omega
    obtain ⟨h3, h4, h5, h6⟩ := mN_facts hα₀ hα₁ hθ (show -(1 + θ / α) < 1 by linarith) hn0 (x n)
    have h7 : gr 1 (((x n).parts.card : ℝ) + θ / α) = ((x n).parts.card : ℝ) + θ / α := by
      rw [gr, Real.Gamma_add_one h3.ne']
      exact mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos h3).ne'
    have h8 := (gr_pos h5 h6).ne'
    simp only [mN, ite_eq_right hn0, h7, mul_one] at h8 ⊢
    field_simp
  have h2 : Tendsto (fun n : ℕ ↦ ((x n).parts.card : ℝ) / (n : ℝ) ^ α) atTop (𝓝 c) := by
    have h3 := h1.sub (tendsto_const_nhds.div_atTop hpowt (a := θ / α))
    rw [sub_zero] at h3
    refine h3.congr fun n ↦ ?_
    ring
  have hS : diversity α x = c := h2.limUnder_eq
  have hc0 : 0 ≤ c := ge_of_tendsto' h2 fun n ↦ by positivity
  rw [hS]
  refine ⟨lt_of_le_of_ne hc0 fun h0 ↦ ?_, h2⟩
  -- a vanishing limit contradicts the convergence of the martingale with negative exponent
  rw [← h0] at h1
  have hz : ∀ᶠ n : ℕ in atTop, 0 < (((x n).parts.card : ℝ) + θ / α) / (n : ℝ) ^ α := by
    filter_upwards [hnpow, eventually_ge_atTop 1] with n h3 hn
    exact div_pos (mN_facts hα₀ hα₁ hθ hs1 (by omega) (x n)).1 h3
  have h3 := (tendsto_rpow_neg_nhdsGT_zero hs0).comp
    (tendsto_nhdsWithin_iff.2 ⟨h1, hz⟩)
  have h4 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (α * s) / gr (α * s) (n + θ)) atTop (𝓝 1) := by
    have h5 := (gr_ratio (α * s) θ).inv₀ one_ne_zero
    rw [inv_one] at h5
    exact h5.congr fun n ↦ by rw [inv_div]
  have h5 := h3.atTop_mul_pos one_pos h4
  refine not_tendsto_nhds_of_tendsto_atTop (tendsto_atTop_mono' _ ?_ h5) d hd
  filter_upwards [eventually_ge_atTop 1, hnpow] with n hn h6
  have hn0 : n ≠ 0 := by omega
  obtain ⟨h7, h8, h9, h10⟩ := mN_facts hα₀ hα₁ hθ hs1 hn0 (x n)
  have h11 := gr_pos h9 h10
  simp only [mN, ite_eq_right hn0, Function.comp_apply]
  set y : ℝ := ((x n).parts.card : ℝ) + θ / α with hy
  have h12 : (y / (n : ℝ) ^ α) ^ s * ((n : ℝ) ^ (α * s) / gr (α * s) (n + θ)) =
      y ^ s / gr (α * s) (n + θ) := by
    rw [Real.div_rpow h7.le h6.le, ← Real.rpow_mul (Nat.cast_nonneg n)]
    have := (Real.rpow_pos_of_pos (by exact_mod_cast hn : (0 : ℝ) < n) (α * s)).ne'
    field_simp
  rw [h12]
  refine div_le_div_of_nonneg_right ?_ h11.le
  have h13 := gamma_add_le h8 (neg_pos.2 hs0) (by linarith : -s < 1)
  rw [add_neg_cancel_right] at h13
  have hΓ := Real.Gamma_pos_of_pos h7
  rw [gr, le_div_iff₀ hΓ]
  have h14 : y ^ s ≤ (y + s) ^ s :=
    Real.rpow_le_rpow_of_nonpos h8 (by linarith) hs0.le
  have h15 : (y + s) ^ s * (y + s) ^ (-s) = 1 := by
    rw [← Real.rpow_add h8]; simp
  calc y ^ s * Real.Gamma y ≤ (y + s) ^ s * (Real.Gamma (y + s) * (y + s) ^ (-s)) := by
        gcongr
    _ = Real.Gamma (y + s) := by rw [mul_left_comm, h15, mul_one]

private lemma card_atTop (hα₀ : 0 < α) {x : (n : ℕ) → n.Partition} {S : ℝ} (hS : 0 < S)
    (h : Tendsto (fun n : ℕ ↦ ((x n).parts.card : ℝ) / (n : ℝ) ^ α) atTop (𝓝 S)) :
    Tendsto (fun n ↦ (x n).parts.card) atTop atTop := by
  have hpowt : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα₀).comp tendsto_natCast_atTop_atTop
  have h1 := h.pos_mul_atTop hS hpowt
  refine tendsto_natCast_atTop_iff.1 (h1.congr' ?_)
  filter_upwards [hpowt.eventually_gt_atTop 0] with n hn
  field_simp

private lemma mN_limit (hα₀ : 0 < α) {p : ℕ}
    {x : (n : ℕ) → n.Partition} {S : ℝ} (hS : 0 < S)
    (h : Tendsto (fun n : ℕ ↦ ((x n).parts.card : ℝ) / (n : ℝ) ^ α) atTop (𝓝 S)) :
    Tendsto (fun n ↦ mN α θ p n x) atTop (𝓝 (S ^ p)) := by
  have h1 := (gr_ratio p (θ / α)).comp (card_atTop hα₀ hS h)
  have h2 := (gr_ratio (α * p) θ).inv₀ one_ne_zero
  have h3 := (h1.mul (h.pow p)).mul h2
  rw [one_mul, inv_one, mul_one] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1,
    (card_atTop hα₀ hS h).eventually_ge_atTop 1] with n hn hK
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hK0 : (0 : ℝ) < (x n).parts.card := by exact_mod_cast hK
  have h4 := (Real.rpow_pos_of_pos hn0 (α * p)).ne'
  have h5 := (pow_pos hK0 p).ne'
  have h6 : (n : ℝ) ^ (α * p) = ((n : ℝ) ^ α) ^ p := by
    rw [Real.rpow_mul hn0.le, Real.rpow_natCast]
  simp only [mN, ite_eq_right (by omega : n ≠ 0), Function.comp_apply]
  rw [Real.rpow_natCast, inv_div, div_pow, ← h6]
  field_simp

private lemma mN_sq_le (hα₀ : 0 < α) (hα₁ : α < 1) (hθ : -α < θ) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n x, mN α θ p n x ^ 2 ≤ C * mN α θ (2 * p) n x := by
  have hb := base_pos hα₀ hθ
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have h1 : Tendsto (fun n : ℕ ↦ gr (α * (2 * p)) (n + θ) / gr (α * p) (n + θ) ^ 2) atTop
      (𝓝 1) := by
    have h2 := (gr_ratio (α * (2 * p)) θ).div ((gr_ratio (α * p) θ).pow 2) (by norm_num)
    rw [one_pow, div_one] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h4 := (Real.rpow_pos_of_pos hn0 (α * p)).ne'
    have h5 : (n : ℝ) ^ (α * (2 * p)) = ((n : ℝ) ^ (α * p)) ^ 2 := by
      rw [sq, ← Real.rpow_add hn0]; ring_nf
    simp only [Pi.div_apply]
    rw [h5, div_pow]
    field_simp
  obtain ⟨C, hC⟩ := h1.bddAbove_range
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  have key : ∀ n : ℕ, n ≠ 0 → ∀ x, mN α θ p n x ^ 2 ≤ max C 0 * mN α θ (2 * p) n x := by
    intro n hn x
    obtain ⟨h3, h4, h5, h6⟩ := mN_facts hα₀ hα₁ hθ
      (show -(1 + θ / α) < (p : ℝ) by linarith) hn (x n)
    obtain ⟨-, h7, -, h8⟩ := mN_facts hα₀ hα₁ hθ
      (show -(1 + θ / α) < (2 * p : ℝ) by linarith) hn (x n)
    have h9 := gr_pos h5 h6
    have h10 := gr_pos h5 h8
    have h11 := gr_pos h3 h7
    have h12 : gr (α * (2 * p)) (n + θ) / gr (α * p) (n + θ) ^ 2 ≤ max C 0 :=
      (hC ⟨n, rfl⟩).trans (le_max_left _ _)
    simp only [mN, ite_eq_right hn]
    rw [div_pow]
    calc gr (p : ℝ) (((x n).parts.card : ℝ) + θ / α) ^ 2 / gr (α * p) (n + θ) ^ 2
        ≤ gr (2 * p) (((x n).parts.card : ℝ) + θ / α) / gr (α * p) (n + θ) ^ 2 := by
          gcongr
          exact gr_sq_le hp0 h3
      _ = gr (α * (2 * p)) (n + θ) / gr (α * p) (n + θ) ^ 2 *
          (gr (2 * p) (((x n).parts.card : ℝ) + θ / α) / gr (α * (2 * p)) (n + θ)) := by
          have e1 := h9.ne'
          have e2 := h10.ne'
          generalize gr (α * (2 * p)) (n + θ) = B at e2 ⊢
          generalize gr (α * p) (n + θ) = A at e1 ⊢
          field_simp
      _ ≤ _ := by gcongr
  intro n x
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [mN_zero, mN_zero]
    exact key 1 one_ne_zero x
  · exact key n hn.ne' x

private lemma moments (hα₀ : 0 < α) (hα₁ : α < 1) (hθ : -α < θ) (p : ℕ) :
    ∫ x, diversity α x ^ p ∂law α θ hα₀.le hα₁ hθ =
      Real.Gamma (θ + 1) * Real.Gamma (θ / α + p + 1) /
        (Real.Gamma (θ / α + 1) * Real.Gamma (θ + p * α + 1)) := by
  have hb := base_pos hα₀ hθ
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hs1 : -(1 + θ / α) < (p : ℝ) := by linarith
  have hs2 : -(1 + θ / α) < (2 * p : ℝ) := by linarith
  have hM := mN_martingale hα₀ hα₁ hθ hs1
  obtain ⟨C, hC0, hC⟩ := mN_sq_le hα₀ hα₁ hθ p
  set D : ℝ := C * (gr (2 * p) (1 + θ / α) / gr (α * (2 * p)) (1 + θ)) with hD
  have hbd : ∀ n, eLpNorm (mN α θ p n) 2 (law α θ hα₀.le hα₁ hθ) ≤
      ((ENNReal.ofReal D ^ (1 / 2 : ℝ)).toNNReal : ENNReal) := by
    intro n
    have hi := (mN_pred (α := α) (θ := θ) p n).integrable (μ := law α θ hα₀.le hα₁ hθ)
    have hi2 : Integrable (fun x ↦ mN α θ p n x ^ 2) (law α θ hα₀.le hα₁ hθ) := by
      simpa [sq] using ((mN_pred (α := α) (θ := θ) p n).mul
        (mN_pred (α := α) (θ := θ) p n)).integrable (μ := law α θ hα₀.le hα₁ hθ)
    rw [ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hi.aestronglyMeasurable]
    have h1 : ∫⁻ x, ‖mN α θ p n x‖ₑ ^ (2 : ENNReal).toReal ∂law α θ hα₀.le hα₁ hθ ≤
        ENNReal.ofReal D := by
      have h2 : ∀ x, ‖mN α θ p n x‖ₑ ^ (2 : ENNReal).toReal = ‖mN α θ p n x ^ 2‖ₑ := by
        intro x
        rw [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, eNorm_pow]
      simp only [h2]
      rw [← ofReal_integral_norm_eq_lintegral_eNorm hi2]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hD, ← mN_integral hα₀ hα₁ hθ hs2 n, ← integral_const_mul]
      refine integral_mono hi2.norm
        (((mN_pred (α := α) (θ := θ) (2 * p) n).integrable).const_mul C) fun x ↦ ?_
      simp only [Real.norm_of_nonneg (sq_nonneg (mN α θ p n x))]
      exact hC n x
    rw [ENNReal.toReal_ofNat] at h1 ⊢
    exact ENNReal.rpow_le_rpow h1 (by norm_num)
  have hUI := uniformIntegrable_one_of_eLpNorm_bdd (p := 2) (by norm_num) ENNReal.ofNat_ne_top
    (fun n ↦ ((mN_pred (α := α) (θ := θ) p n).integrable
      (μ := law α θ hα₀.le hα₁ hθ)).aestronglyMeasurable) hbd
  have h1 := hM.ae_eq_condExp_limitProcess hUI 0
  have h2 := hM.submartingale.ae_tendsto_limitProcess_of_uniformIntegrable hUI
  have h3 : Fil.limitProcess (mN α θ p) (law α θ hα₀.le hα₁ hθ)
      =ᵐ[law α θ hα₀.le hα₁ hθ] fun x ↦ diversity α x ^ p := by
    filter_upwards [h2, conv_S hα₀ hα₁ hθ] with x h4 ⟨h5, h6⟩
    exact tendsto_nhds_unique h4 (mN_limit hα₀ h5 h6)
  rw [← integral_congr_ae h3, ← integral_condExp (Filtration.le Fil 0), ← integral_congr_ae h1,
    mN_integral hα₀ hα₁ hθ hs1 0, gr, gr]
  rw [show 1 + θ / α + (p : ℝ) = θ / α + p + 1 by ring, show 1 + θ / α = θ / α + 1 by ring,
    show 1 + θ + α * (p : ℝ) = θ + p * α + 1 by ring, show 1 + θ = θ + 1 by ring, div_div_div_eq]
  ring

private lemma diversity_ae (hα₀ : 0 < α) (hα₁ : α < 1) (hθ : -α < θ) :
    AEMeasurable (diversity α) (law α θ hα₀.le hα₁ hθ) := by
  refine aemeasurable_of_tendsto_metrizable_ae atTop
    (f := fun (n : ℕ) (x : (n : ℕ) → n.Partition) ↦ ((x n).parts.card : ℝ) / (n : ℝ) ^ α)
    (fun n ↦ ?_) ((conv_S hα₀ hα₁ hθ).mono fun x hx ↦ hx.2)
  have h : Measurable fun π : n.Partition ↦ (π.parts.card : ℝ) / (n : ℝ) ^ α :=
    measurable_of_finite _
  exact (h.comp (measurable_pi_apply n)).aemeasurable

end Moments

private lemma pow_succ_ratio (s : ℝ) :
    Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ s / (k : ℝ) ^ s) atTop (𝓝 1) := by
  have h1 := (tendsto_natCast_div_add_atTop (1 : ℝ)).inv₀ one_ne_zero
  have h2 := h1.rpow_const (p := s) (Or.inl (by norm_num))
  rw [inv_one, Real.one_rpow] at h2
  refine h2.congr fun k ↦ ?_
  rw [inv_div, Real.div_rpow (by positivity) (Nat.cast_nonneg k)]
  push_cast
  rfl

private lemma shift_ratio {f : ℕ → ℝ} {s c : ℝ}
    (h : Tendsto (fun n : ℕ ↦ f n / (n : ℝ) ^ s) atTop (𝓝 c)) :
    Tendsto (fun k : ℕ ↦ f (k + 1) / (k : ℝ) ^ s) atTop (𝓝 c) := by
  have h1 := (h.comp (tendsto_add_atTop_nat 1)).mul (pow_succ_ratio s)
  rw [mul_one] at h1
  refine h1.congr fun k ↦ ?_
  have h2 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ s := Real.rpow_pos_of_pos (by positivity) s
  simp only [Function.comp_apply]
  rw [div_mul_div_comm, mul_comm (f (k + 1)), mul_div_mul_left _ _ h2.ne']

private lemma bdd_ratio {f : ℕ → ℝ} {s c : ℝ}
    (h : Tendsto (fun n : ℕ ↦ f n / (n : ℝ) ^ s) atTop (𝓝 c)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → f k ≤ C * (k : ℝ) ^ s := by
  obtain ⟨C, hC⟩ := h.bddAbove_range
  refine ⟨max C 0, le_max_right _ _, fun k hk ↦ ?_⟩
  have h1 : (0 : ℝ) < (k : ℝ) ^ s := Real.rpow_pos_of_pos (by exact_mod_cast hk) s
  exact (div_le_iff₀ h1).1 ((hC ⟨k, rfl⟩).trans (le_max_left _ _))

private lemma rate {A : ℕ → ℝ} {α c : ℝ} (θ : ℝ)
    (h : Tendsto (fun k : ℕ ↦ A k / (k : ℝ) ^ α) atTop (𝓝 c)) :
    Tendsto (fun k : ℕ ↦ A k / (k + θ) / (k : ℝ) ^ (α - 1)) atTop (𝓝 c) := by
  have h1 := h.mul (tendsto_natCast_div_add_atTop θ)
  rw [mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h2 := (Real.rpow_pos_of_pos hk0 α).ne'
  rw [Real.rpow_sub_one hk0.ne']
  field_simp

private lemma loglog_small {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log n) / (n : ℝ) ^ s) atTop (𝓝 0) := by
  have h1 := (isLittleO_log_rpow_atTop hs).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [loglog_pos] with n hn
    exact div_nonneg hn.le (Real.rpow_nonneg (Nat.cast_nonneg n) s)
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have h2 : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    simp only [Function.comp_apply]
    have h3 := Real.log_le_sub_one_of_pos h2
    exact div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg n) s)

private lemma IsLs.bdd {Y : ℕ → ℝ} {c : ℝ} (h1 : IsLs Y c) (h2 : IsLs (fun n ↦ -Y n) c) :
    ∀ᶠ n in atTop, |Y n| ≤ c + 1 := by
  filter_upwards [h1.1 (c + 1) (by linarith), h2.1 (c + 1) (by linarith)] with n h3 h4
  exact abs_le.2 ⟨by linarith, h3⟩

private lemma telescope (f : ℕ → ℝ) {n N : ℕ} (h : n ≤ N) :
    ∑ k ∈ Finset.Ico n N, (f (k + 1) - f k) = f N - f n := by
  rw [Finset.sum_Ico_eq_sub _ h, Finset.sum_range_sub, Finset.sum_range_sub]
  ring

section TailK

variable {α θ : ℝ}

private lemma pred_eval2 (k : ℕ) (f : k.Partition → (k + 1).Partition → ℝ) :
    Pred Fil (k + 1) (fun x : (n : ℕ) → n.Partition ↦ f (x k) (x (k + 1))) := by
  have h : Measurable fun p : k.Partition × (k + 1).Partition ↦ f p.1 p.2 :=
    measurable_of_finite _
  refine ⟨(h.comp ((meas_eval (Nat.le_succ k)).prodMk (meas_eval le_rfl))).stronglyMeasurable,
    ?_⟩
  obtain ⟨C, hC⟩ :=
    (Set.finite_range fun p : k.Partition × (k + 1).Partition ↦ |f p.1 p.2|).bddAbove
  exact ⟨C, fun x ↦ hC ⟨(x k, x (k + 1)), rfl⟩⟩

private lemma g_pos (hα₀ : 0 < α) (hα₁ : α < 1) (hθ : -α < θ) {n : ℕ} (hn : n ≠ 0) :
    0 < (n : ℝ) + θ ∧ 0 < (n : ℝ) + θ + α ∧ 0 < gr α (n + θ) := by
  have h3 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  have h1 : 0 < (n : ℝ) + θ := by linarith
  have h2 : 0 < (n : ℝ) + θ + α := by linarith
  exact ⟨h1, h2, gr_pos h1 h2⟩

/-- Martingale differences of the `n ≥ 1` gamma-ratio martingale `MK` (zero at `k = 0`, where
`MK 0 = MK 1`). -/
private noncomputable def eK (α θ : ℝ) (k : ℕ) (x : (n : ℕ) → n.Partition) : ℝ :=
  if k = 0 then 0 else
    ((if (x (k + 1)).parts.card = (x k).parts.card + 1 then 1 else 0) - birth α θ 1 k (x k)) /
      gr α ((k + 1 : ℕ) + θ)

/-- Their conditional variances. -/
private noncomputable def uK (α θ : ℝ) (k : ℕ) (x : (n : ℕ) → n.Partition) : ℝ :=
  if k = 0 then 0 else
    birth α θ 1 k (x k) * (1 - birth α θ 1 k (x k)) / gr α ((k + 1 : ℕ) + θ) ^ 2

/-- Their deterministic bounds. -/
private noncomputable def rK (α θ : ℝ) (k : ℕ) : ℝ := 1 / gr α ((k + 1 : ℕ) + θ)

private lemma birth_one {k : ℕ} (π : k.Partition) :
    birth α θ 1 k π = (θ + α * π.parts.card) / (k + θ) := ite_eq_left rfl

private lemma birth_mem (hα₀ : 0 < α) (hα₁ : α < 1) (hθ : -α < θ) {k : ℕ} (hk : k ≠ 0)
    (π : k.Partition) : 0 ≤ birth α θ 1 k π ∧ birth α θ 1 k π ≤ 1 := by
  obtain ⟨h1, h2, h3⟩ := birth_death hα₀.le hα₁ hθ hk one_pos π
  exact ⟨h1, by linarith⟩

private lemma diffsK (hα₀ : 0 < α) (hα₁ : α < 1) (hθ : -α < θ) :
    Diffs (law α θ hα₀.le hα₁ hθ) Fil (eK α θ) (uK α θ) (rK α θ) where
  me k := by
    by_cases hk : k = 0
    · have h1 : eK α θ k = fun _ ↦ 0 := by
        funext x
        simp only [eK, ite_eq_left hk]
      rw [h1]
      exact stronglyMeasurable_const
    · have h := pred_eval2 k fun π π' ↦
        ((if π'.parts.card = π.parts.card + 1 then 1 else 0) - birth α θ 1 k π) /
          gr α ((k + 1 : ℕ) + θ)
      have h1 : eK α θ k = fun x ↦ ((if (x (k + 1)).parts.card = (x k).parts.card + 1 then 1
          else 0) - birth α θ 1 k (x k)) / gr α ((k + 1 : ℕ) + θ) := by
        funext x
        simp only [eK, ite_eq_right hk]
      rw [h1]
      exact h.1
  mu k := by
    by_cases hk : k = 0
    · have h1 : uK α θ k = fun _ ↦ 0 := by
        funext x
        simp only [uK, ite_eq_left hk]
      rw [h1]
      exact stronglyMeasurable_const
    · have h := pred_eval (le_refl k) fun π ↦
        birth α θ 1 k π * (1 - birth α θ 1 k π) / gr α ((k + 1 : ℕ) + θ) ^ 2
      have h1 : uK α θ k = fun x ↦
          birth α θ 1 k (x k) * (1 - birth α θ 1 k (x k)) / gr α ((k + 1 : ℕ) + θ) ^ 2 := by
        funext x
        simp only [uK, ite_eq_right hk]
      rw [h1]
      exact h.1
  bd k x := by
    have hg := (g_pos hα₀ hα₁ hθ (Nat.succ_ne_zero k)).2.2
    by_cases hk : k = 0
    · simp only [eK, ite_eq_left hk, rK, abs_zero]
      exact (div_pos one_pos hg).le
    · obtain ⟨h1, h2⟩ := birth_mem hα₀ hα₁ hθ hk (x k)
      simp only [eK, ite_eq_right hk, rK]
      rw [abs_div, abs_of_pos hg]
      refine div_le_div_of_nonneg_right ?_ hg.le
      rw [abs_le]
      split_ifs <;> constructor <;> linarith
  u0 k x := by
    by_cases hk : k = 0
    · simp only [uK, ite_eq_left hk, le_refl]
    · obtain ⟨h1, h2⟩ := birth_mem hα₀ hα₁ hθ hk (x k)
      simp only [uK, ite_eq_right hk]
      exact div_nonneg (mul_nonneg h1 (by linarith)) (sq_nonneg _)
  ub k x := by
    by_cases hk : k = 0
    · simp only [uK, ite_eq_left hk]
      exact sq_nonneg _
    · obtain ⟨h1, h2⟩ := birth_mem hα₀ hα₁ hθ hk (x k)
      simp only [uK, ite_eq_right hk, rK]
      rw [div_pow, one_pow]
      exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
  mean k := by
    by_cases hk : k = 0
    · have h1 : eK α θ k = 0 := by
        funext x
        simp only [eK, ite_eq_left hk, Pi.zero_apply]
      rw [h1, condExp_zero]
    · have h := step_card hα₀.le hα₁ hθ hk fun π c ↦
        ((if c = π.parts.card + 1 then 1 else 0) - birth α θ 1 k π) / gr α ((k + 1 : ℕ) + θ)
      have h1 : eK α θ k = fun x ↦ ((if (x (k + 1)).parts.card = (x k).parts.card + 1 then 1
          else 0) - birth α θ 1 k (x k)) / gr α ((k + 1 : ℕ) + θ) := by
        funext x
        simp only [eK, ite_eq_right hk]
      rw [h1]
      filter_upwards [h] with x hx
      rw [hx]
      have hd := (den_pos hα₁ hθ hk).ne'
      have h2 : (θ + α * ((x k).parts.card : ℝ)) / (θ + k) = birth α θ 1 k (x k) := by
        rw [birth_one, add_comm (k : ℝ)]
      have h3 : ((k : ℝ) - α * ((x k).parts.card : ℝ)) / (θ + k) = 1 - birth α θ 1 k (x k) := by
        rw [← h2]
        field_simp
        ring
      rw [h2, h3, ite_eq_left rfl, ite_eq_right (by omega)]
      simp only [Pi.zero_apply]
      ring
  var k := by
    by_cases hk : k = 0
    · have h1 : (fun x ↦ eK α θ k x ^ 2) = 0 := by
        funext x
        simp [eK, ite_eq_left hk]
      have h2 : uK α θ k = 0 := by
        funext x
        simp only [uK, ite_eq_left hk, Pi.zero_apply]
      rw [h1, h2, condExp_zero]
    · have h := step_card hα₀.le hα₁ hθ hk fun π c ↦
        (((if c = π.parts.card + 1 then 1 else 0) - birth α θ 1 k π) /
          gr α ((k + 1 : ℕ) + θ)) ^ 2
      have h1 : (fun x ↦ eK α θ k x ^ 2) = fun x ↦
          (((if (x (k + 1)).parts.card = (x k).parts.card + 1 then 1
          else 0) - birth α θ 1 k (x k)) / gr α ((k + 1 : ℕ) + θ)) ^ 2 := by
        funext x
        simp only [eK, ite_eq_right hk]
      rw [h1]
      filter_upwards [h] with x hx
      rw [hx]
      have hd := (den_pos hα₁ hθ hk).ne'
      have h2 : (θ + α * ((x k).parts.card : ℝ)) / (θ + k) = birth α θ 1 k (x k) := by
        rw [birth_one, add_comm (k : ℝ)]
      have h3 : ((k : ℝ) - α * ((x k).parts.card : ℝ)) / (θ + k) = 1 - birth α θ 1 k (x k) := by
        rw [← h2]
        field_simp
        ring
      rw [h2, h3, ite_eq_left rfl, ite_eq_right (by omega)]
      simp only [uK, ite_eq_right hk]
      ring

private lemma rK_sq (hα₀ : 0 < α) (hα₁ : α < 1) (hθ : -α < θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → rK α θ k ^ 2 ≤ C * (k : ℝ) ^ (-(2 * α)) := by
  have h1 := ((shift_ratio (gr_ratio α θ)).inv₀ one_ne_zero).pow 2
  rw [inv_one, one_pow] at h1
  refine bdd_ratio (c := 1) (h1.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h2 := (g_pos hα₀ hα₁ hθ (Nat.succ_ne_zero k)).2.2.ne'
  have h3 := (Real.rpow_pos_of_pos hk0 α).ne'
  have h4 : (k : ℝ) ^ (-(2 * α)) = ((k : ℝ) ^ α ^ 1 * (k : ℝ) ^ α)⁻¹ := by
    rw [Real.rpow_neg hk0.le, pow_one, ← Real.rpow_add hk0]
    ring_nf
  rw [h4, rK, pow_one]
  simp only [Nat.succ_eq_add_one] at h2
  field_simp

private lemma small_K (hα₀ : 0 < α) (hα₁ : α < 1) (hθ : -α < θ) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ k, n ≤ k →
      rK α θ k ^ 2 * Real.log n ≤ δ * (n : ℝ) ^ (-α) := by
  obtain ⟨C, hC, h⟩ := rK_sq hα₀ hα₁ hθ
  exact small_tail (by linarith) (by linarith) hC h

/-- The normalized number of blocks. -/
private noncomputable def MK (α θ : ℝ) (n : ℕ) (x : (n : ℕ) → n.Partition) : ℝ :=
  if n = 0 then (1 + θ / α) / gr α ((1 : ℕ) + θ)
  else ((x n).parts.card + θ / α) / gr α (n + θ)

private lemma eK_eq (hα₀ : 0 < α) (hα₁ : α < 1) (hθ : -α < θ) :
    ∀ᵐ x ∂law α θ hα₀.le hα₁ hθ, ∀ k, eK α θ k x = MK α θ (k + 1) x - MK α θ k x := by
  refine ae_all_iff.2 fun k ↦ ?_
  by_cases hk : k = 0
  · refine ae_of_all _ fun x ↦ ?_
    subst hk
    simp [eK, MK]
  · filter_upwards [ae_step hα₀.le hα₁ hθ hk
      (fun π m ↦ m.card = π.parts.card + 1 ∨ m.card = π.parts.card)
      (fun π ↦ Or.inl (Multiset.card_cons _ _)) (fun π j hj ↦ Or.inr (by
        rw [Multiset.card_cons, Multiset.card_erase_add_one hj]))] with x hx
    obtain ⟨h1, h2, h3⟩ := g_pos hα₀ hα₁ hθ hk
    simp only [eK, MK, ite_eq_right hk, ite_eq_right (Nat.succ_ne_zero k), birth_one]
    have h4 : gr α (((k + 1 : ℕ) : ℝ) + θ) = (k + θ + α) / (k + θ) * gr α (k + θ) := by
      rw [show ((k + 1 : ℕ) : ℝ) + θ = (k + θ) + 1 by push_cast; ring, gr_succ h1 h2]
    rw [h4]
    rcases hx with hx | hx
    · rw [ite_eq_left hx, hx]
      push_cast
      field_simp
      ring
    · rw [ite_eq_right (by omega), hx]
      field_simp
      ring

/-- All almost sure statements about the number of blocks. -/
private lemma coreK (hα₀ : 0 < α) (hα₁ : α < 1) (hθ : -α < θ) :
    ∀ᵐ x ∂law α θ hα₀.le hα₁ hθ,
      Tendsto (fun k ↦ uK α θ k x / inc (-α) k) atTop (𝓝 (diversity α x)) ∧
      Tendsto (fun n ↦ MK α θ n x) atTop (𝓝 (diversity α x)) := by
  filter_upwards [conv_S hα₀ hα₁ hθ] with x ⟨hS, hK⟩
  have hpowt : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα₀).comp tendsto_natCast_atTop_atTop
  constructor
  · have h1 : Tendsto (fun k : ℕ ↦ (θ + α * ((x k).parts.card : ℝ)) / (k : ℝ) ^ α) atTop
        (𝓝 (α * diversity α x)) := by
      have h2 := (tendsto_const_nhds.div_atTop hpowt (a := θ)).add (hK.const_mul α)
      rw [zero_add] at h2
      exact h2.congr fun k ↦ by ring
    have h2 := rate θ h1
    have h3 : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (α - 1)) atTop (𝓝 0) := by
      have h4 := (tendsto_rpow_neg_atTop (show 0 < 1 - α by linarith)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      exact h4.congr fun k ↦ by simp
    have h4 : Tendsto (fun k : ℕ ↦ 1 - birth α θ 1 k (x k)) atTop (𝓝 1) := by
      have h5 := (h2.mul h3).const_sub 1
      rw [mul_zero, sub_zero] at h5
      refine h5.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
      have h6 := (Real.rpow_pos_of_pos hk0 (α - 1)).ne'
      rw [birth_one, div_mul_cancel₀ _ h6]
    have h5 := (h2.mul h4).mul (((shift_ratio (gr_ratio α θ)).inv₀ one_ne_zero).pow 2)
    rw [mul_one, inv_one, one_pow, mul_one] at h5
    have h6 : Tendsto (fun k : ℕ ↦ uK α θ k x / (k : ℝ) ^ (-α - 1)) atTop
        (𝓝 (α * diversity α x)) := by
      refine h5.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
      have h7 := (g_pos hα₀ hα₁ hθ (Nat.succ_ne_zero k)).2.2.ne'
      have h8 := (Real.rpow_pos_of_pos hk0 α).ne'
      have h9 : (k : ℝ) ^ (-α - 1) = ((k : ℝ) ^ α * k)⁻¹ := by
        rw [Real.rpow_sub_one hk0.ne', Real.rpow_neg hk0.le]
        field_simp
      simp only [Nat.succ_eq_add_one] at h7
      simp only [uK, ite_eq_right (by omega : k ≠ 0)]
      rw [h9, Real.rpow_sub_one hk0.ne', birth_one]
      field_simp
    have h7 := incr_ratio (neg_ne_zero.2 hα₀.ne') h6
    rw [abs_neg, abs_of_pos hα₀, mul_div_cancel_left₀ _ hα₀.ne'] at h7
    exact h7
  · have h1 := (hK.add (tendsto_const_nhds.div_atTop hpowt (a := θ / α))).div
      (gr_ratio α θ) one_ne_zero
    rw [add_zero, div_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have h7 := (g_pos hα₀ hα₁ hθ (by omega : k ≠ 0)).2.2.ne'
    have h8 := (Real.rpow_pos_of_pos hk0 α).ne'
    simp only [MK, ite_eq_right (by omega : k ≠ 0), Pi.div_apply]
    field_simp

private lemma lilK (hα₀ : 0 < α) (hα₁ : α < 1) (hθ : -α < θ) :
    ∀ᵐ x ∂law α θ hα₀.le hα₁ hθ,
      IsLs (fun n ↦ (diversity α x - MK α θ n x) / √(2 * lil (-α) n)) (√(diversity α x)) ∧
      IsLs (fun n ↦ -((diversity α x - MK α θ n x) / √(2 * lil (-α) n)))
        (√(diversity α x)) := by
  have D := diffsK hα₀ hα₁ hθ
  have hL : ∀ᵐ x ∂law α θ hα₀.le hα₁ hθ, 0 < diversity α x :=
    (conv_S hα₀ hα₁ hθ).mono fun x hx ↦ hx.1
  have hu := (coreK hα₀ hα₁ hθ).mono fun x hx ↦ hx.1
  have hR : ∀ᵐ x ∂law α θ hα₀.le hα₁ hθ, ∀ n,
      Tendsto (fun N ↦ ∑ k ∈ Finset.Ico n N, eK α θ k x) atTop
        (𝓝 (diversity α x - MK α θ n x)) := by
    filter_upwards [coreK hα₀ hα₁ hθ, eK_eq hα₀ hα₁ hθ] with x hx he n
    refine (hx.2.sub_const _).congr' ?_
    filter_upwards [eventually_ge_atTop n] with N hN
    rw [Finset.sum_congr rfl fun k _ ↦ he k, telescope (fun k ↦ MK α θ k x) hN]
  have h1 := D.lil_tail (neg_lt_zero.2 hα₀) (small_K hα₀ hα₁ hθ) hL hu hR
  have h2 := D.neg.lil_tail (R := fun n x ↦ -(diversity α x - MK α θ n x))
    (neg_lt_zero.2 hα₀) (small_K hα₀ hα₁ hθ) hL hu (by
      filter_upwards [hR] with x hx n
      simpa only [Finset.sum_neg_distrib] using (hx n).neg)
  filter_upwards [h1, h2] with x h3 h4
  exact ⟨h3, by simpa only [neg_div] using h4⟩

/-- Deterministic part of the normalization of `K_n - n ^ α S`. -/
private lemma normK (hα₀ : 0 < α) (hα₁ : α < 1)
    {x : (n : ℕ) → n.Partition} {S : ℝ} (hS : 0 < S)
    (hK : Tendsto (fun n : ℕ ↦ ((x n).parts.card : ℝ) / (n : ℝ) ^ α) atTop (𝓝 S)) :
    Tendsto (fun n : ℕ ↦ gr α (n + θ) * √((n : ℝ) ^ (-α)) / √((x n).parts.card : ℝ)) atTop
      (𝓝 (√S)⁻¹) ∧
    Tendsto (fun n : ℕ ↦ ((gr α (n + θ) - (n : ℝ) ^ α) * S - θ / α) /
      √((x n).parts.card : ℝ)) atTop (𝓝 0) := by
  constructor
  · have h1 := (gr_ratio α θ).mul (hK.sqrt.inv₀ (Real.sqrt_pos.2 hS).ne')
    rw [one_mul] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h2 := Real.rpow_pos_of_pos hn0 α
    have h3 : √((n : ℝ) ^ (-α)) = √((n : ℝ) ^ α) / (n : ℝ) ^ α := by
      rw [Real.rpow_neg hn0.le, Real.sqrt_inv, inv_eq_one_div,
        div_eq_div_iff (Real.sqrt_pos.2 h2).ne' h2.ne', one_mul, Real.mul_self_sqrt h2.le]
    rw [h3, Real.sqrt_div (Nat.cast_nonneg _), inv_div]
    ring
  · obtain ⟨C, hC⟩ := gamma_close (θ := θ) hα₀ hα₁
    have h1 : Tendsto (fun n ↦ √((x n).parts.card : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (card_atTop hα₀ hS hK))
    have h2 := (tendsto_const_nhds (x := C * S + |θ / α|)).div_atTop h1
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [hC] with n hn
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) (Real.sqrt_nonneg _)
    rw [abs_mul, abs_of_pos hS]
    gcongr
    exact hn

private lemma decompK (hα₀ : 0 < α) (hα₁ : α < 1) (hθ : -α < θ)
    (x : (n : ℕ) → n.Partition) (S : ℝ) {n : ℕ} (hn : n ≠ 0) :
    ((x n).parts.card : ℝ) - (n : ℝ) ^ α * S =
      -(gr α (n + θ) * (S - MK α θ n x)) + ((gr α (n + θ) - (n : ℝ) ^ α) * S - θ / α) := by
  have h := (g_pos hα₀ hα₁ hθ hn).2.2.ne'
  simp only [MK, ite_eq_right hn]
  field_simp
  ring

/-- The iterated-logarithm law for the number of blocks. -/
private lemma partK_lil (hα₀ : 0 < α) (hα₁ : α < 1) (hθ : -α < θ) :
    ∀ᵐ x ∂law α θ hα₀.le hα₁ hθ,
      limsup (fun n : ℕ ↦ (((((x n).parts.card : ℝ) - (n : ℝ) ^ α * diversity α x) /
        √(2 * ((x n).parts.card : ℝ) * Real.log (Real.log n)) : ℝ) : EReal)) atTop = 1 ∧
      liminf (fun n : ℕ ↦ (((((x n).parts.card : ℝ) - (n : ℝ) ^ α * diversity α x) /
        √(2 * ((x n).parts.card : ℝ) * Real.log (Real.log n)) : ℝ) : EReal)) atTop = -1 := by
  filter_upwards [conv_S hα₀ hα₁ hθ, lilK hα₀ hα₁ hθ] with x ⟨hS, hK⟩ ⟨h1, h2⟩
  obtain ⟨h3, h4⟩ := normK (θ := θ) hα₀ hα₁ hS hK
  set S := diversity α x with hSd
  have hsS := Real.sqrt_pos.2 hS
  have hll : Tendsto (fun n : ℕ ↦ √(2 * Real.log (Real.log (n : ℝ)))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp ((Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      tendsto_natCast_atTop_atTop)).const_mul_atTop two_pos)
  have h5 : Tendsto (fun n : ℕ ↦ ((gr α (n + θ) - (n : ℝ) ^ α) * S - θ / α) /
      √((x n).parts.card : ℝ) / √(2 * Real.log (Real.log (n : ℝ)))) atTop (𝓝 0) :=
    h4.div_atTop hll
  have key : ∀ᶠ n : ℕ in atTop, (((x n).parts.card : ℝ) - (n : ℝ) ^ α * S) /
      √(2 * ((x n).parts.card : ℝ) * Real.log (Real.log n)) =
      gr α (n + θ) * √((n : ℝ) ^ (-α)) / √((x n).parts.card : ℝ) *
        -((S - MK α θ n x) / √(2 * lil (-α) n)) +
      ((gr α (n + θ) - (n : ℝ) ^ α) * S - θ / α) / √((x n).parts.card : ℝ) /
        √(2 * Real.log (Real.log (n : ℝ))) := by
    filter_upwards [loglog_pos, eventually_ge_atTop 1,
      (card_atTop hα₀ hS hK).eventually_ge_atTop 1] with n hn hn1 hK1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hK0 : (0 : ℝ) < (x n).parts.card := by exact_mod_cast hK1
    have h6 := Real.rpow_pos_of_pos hn0 (-α)
    have h7 : √(2 * ((x n).parts.card : ℝ) * Real.log (Real.log n)) =
        √((x n).parts.card : ℝ) * √(2 * Real.log (Real.log (n : ℝ))) := by
      rw [← Real.sqrt_mul hK0.le]
      ring_nf
    have h8 : √(2 * lil (-α) n) =
        √((n : ℝ) ^ (-α)) * √(2 * Real.log (Real.log (n : ℝ))) := by
      rw [← Real.sqrt_mul h6.le, lil]
      ring_nf
    rw [decompK hα₀ hα₁ hθ x S (by omega), h7, h8]
    have h9 := (Real.sqrt_pos.2 h6).ne'
    have h10 := (Real.sqrt_pos.2 hK0).ne'
    have h11 := (Real.sqrt_pos.2 (mul_pos two_pos hn)).ne'
    field_simp
  have h6 := h2.transfer (inv_pos.2 hsS) h3 h5 key
  have h5' := h5.neg
  rw [neg_zero] at h5'
  have h7 := h1.transfer (inv_pos.2 hsS) h3 h5'
    (X := fun n ↦ -((((x n).parts.card : ℝ) - (n : ℝ) ^ α * S) /
      √(2 * ((x n).parts.card : ℝ) * Real.log (Real.log n)))) (by
      filter_upwards [key] with n hn
      rw [hn]
      ring)
  rw [inv_mul_cancel₀ hsS.ne'] at h6 h7
  exact ⟨by simpa using h6.limsup_eq, by simpa using h7.liminf_eq⟩

private lemma sq_pow_small (hα₀ : 0 < α) :
    Tendsto (fun j : ℕ ↦ √(2 * lil (-α) (j ^ 2)) / √((j : ℝ) ^ (-α))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun j : ℕ ↦ j ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  have h2 := (((loglog_small (show 0 < α / 2 by linarith)).comp h1).const_mul 2).sqrt
  rw [mul_zero, Real.sqrt_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with j hj
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have h3 := Real.rpow_pos_of_pos hj0 (-α)
  rw [← Real.sqrt_div' _ h3.le]
  congr 1
  simp only [Function.comp_apply, lil, Nat.cast_pow]
  have h4 : ((j : ℝ) ^ 2) ^ (α / 2) = (j : ℝ) ^ α := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hj0.le]
    congr 1
    push_cast
    ring
  have h5 : ((j : ℝ) ^ 2) ^ (-α) = ((j : ℝ) ^ α)⁻¹ * ((j : ℝ) ^ α)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hj0.le, ← Real.rpow_neg hj0.le,
      ← Real.rpow_add hj0]
    congr 1
    push_cast
    ring
  have h6 := (Real.rpow_pos_of_pos hj0 α).ne'
  rw [h4, h5, Real.rpow_neg hj0.le]
  field_simp

/-- The central limit theorem for the number of blocks. -/
private lemma partK_clt (hα₀ : 0 < α) (hα₁ : α < 1) (hθ : -α < θ) :
    TendstoInDistribution
      (fun (n : ℕ) (x : (m : ℕ) → m.Partition) ↦
        (((x n).parts.card : ℝ) - (n : ℝ) ^ α * diversity α x) / √((x n).parts.card : ℝ))
      atTop id (fun _ ↦ law α θ hα₀.le hα₁ hθ) (gaussianReal 0 1) := by
  have D := (diffsK hα₀ hα₁ hθ).neg
  have hKm : ∀ n : ℕ, Measurable fun x : (m : ℕ) → m.Partition ↦ ((x n).parts.card : ℝ) :=
    fun n ↦ (measurable_of_finite fun π : n.Partition ↦ (π.parts.card : ℝ)).comp
      (measurable_pi_apply n)
  refine D.clt_full (β := -α) (m := fun j ↦ j) (n := fun j ↦ j ^ 2) (L := diversity α)
    (L' := fun j x ↦ ((x j).parts.card : ℝ) / (j : ℝ) ^ α)
    (ρ := fun n x ↦ gr α (n + θ) * √((n : ℝ) ^ (-α)) / √((x n).parts.card : ℝ))
    (fun j ↦ pred_eval le_rfl fun π : j.Partition ↦ (π.parts.card : ℝ) / (j : ℝ) ^ α)
    ((conv_S hα₀ hα₁ hθ).mono fun x hx ↦ hx.1) ((conv_S hα₀ hα₁ hθ).mono fun x hx ↦ hx.2)
    ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [coreK hα₀ hα₁ hθ] with x hx
    refine tail_sum_asymp (neg_lt_zero.2 hα₀) (fun n ↦ Nat.le_self_pow two_ne_zero n) ?_ hx.1
    have h1 := (tendsto_rpow_neg_atTop hα₀).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
    have h3 := (Real.rpow_pos_of_pos hj0 (-α)).ne'
    simp only [Function.comp_apply]
    rw [eq_div_iff h3, ← Real.rpow_add hj0, Nat.cast_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul hj0.le]
    congr 1
    push_cast
    ring
  · intro δ hδ
    filter_upwards [small_K hα₀ hα₁ hθ δ hδ] with j hj k hk
    exact hj k (Finset.mem_Ico.1 hk).1
  · intro n
    exact ((hKm n).aemeasurable.sub ((diversity_ae hα₀ hα₁ hθ).const_mul _)).div
      (hKm n).sqrt.aemeasurable
  · intro n
    exact ((hKm n).sqrt.const_div _).aemeasurable
  · filter_upwards [conv_S hα₀ hα₁ hθ] with x ⟨hS, hK⟩
    exact (normK (θ := θ) hα₀ hα₁ hS hK).1
  · filter_upwards [conv_S hα₀ hα₁ hθ, lilK hα₀ hα₁ hθ, eK_eq hα₀ hα₁ hθ]
      with x ⟨hS, hK⟩ ⟨h1, h2⟩ he
    obtain ⟨h3, h4⟩ := normK (θ := θ) hα₀ hα₁ hS hK
    set S := diversity α x with hSd
    have hsq : Tendsto (fun j : ℕ ↦ j ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
    have h5 : Tendsto (fun j : ℕ ↦ (S - MK α θ (j ^ 2) x) / √((j : ℝ) ^ (-α))) atTop
        (𝓝 0) := by
      have h6 := (sq_pow_small hα₀).const_mul (√S + 1)
      rw [mul_zero] at h6
      refine squeeze_zero_norm' ?_ h6
      filter_upwards [hsq.eventually (h1.bdd h2), hsq.eventually (lil_pos (-α))] with j h7 h8
      have h9 : 0 < √(2 * lil (-α) (j ^ 2)) := Real.sqrt_pos.2 (by linarith)
      rw [abs_div, abs_of_pos h9, div_le_iff₀ h9] at h7
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), ← mul_div_assoc]
      exact div_le_div_of_nonneg_right h7 (Real.sqrt_nonneg _)
    have h6 := h4.sub (h3.mul h5)
    rw [mul_zero, sub_zero] at h6
    refine h6.congr' ?_
    filter_upwards [eventually_ge_atTop 1,
      (card_atTop hα₀ hS hK).eventually_ge_atTop 1] with n hn1 hK1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hK0 : (0 : ℝ) < (x n).parts.card := by exact_mod_cast hK1
    have h9 := (Real.sqrt_pos.2 (Real.rpow_pos_of_pos hn0 (-α))).ne'
    have h10 := (Real.sqrt_pos.2 hK0).ne'
    have h11 : ∑ k ∈ Finset.Ico n (n ^ 2), -eK α θ k x = MK α θ n x - MK α θ (n ^ 2) x := by
      rw [Finset.sum_neg_distrib, Finset.sum_congr rfl fun k _ ↦ he k,
        telescope (fun k ↦ MK α θ k x) (Nat.le_self_pow two_ne_zero n)]
      ring
    rw [h11, decompK hα₀ hα₁ hθ x S (by omega)]
    field_simp
    ring

end TailK

section CountR

variable {α θ : ℝ}

/-- The product `b_{r,n}` of the centering. -/
private noncomputable def bR (α θ : ℝ) (r n : ℕ) : ℝ :=
  ∏ k ∈ Finset.Ico r n, ((k : ℝ) + θ) / ((k : ℝ) - r + θ + α)

private lemma bR_fac (hα₁ : α < 1) (hθ : -α < θ) {r k : ℕ} (hr : 0 < r) (hk : r ≤ k) :
    0 < (k : ℝ) + θ ∧ 0 < (k : ℝ) - r + θ + α := by
  have h1 : (r : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  constructor <;> linarith

private lemma bR_pos (hα₁ : α < 1) (hθ : -α < θ) {r : ℕ} (hr : 0 < r) (n : ℕ) :
    0 < bR α θ r n :=
  Finset.prod_pos fun _ hk ↦ by
    obtain ⟨h1, h2⟩ := bR_fac hα₁ hθ hr (Finset.mem_Ico.1 hk).1
    exact div_pos h1 h2

/-- The limit constant of `b_{r,n} / n ^ (r - α)`. -/
private noncomputable def cR (α θ : ℝ) (r : ℕ) : ℝ := Real.Gamma (θ + α) / Real.Gamma (r + θ)

private lemma cR_pos (hα₁ : α < 1) (hθ : -α < θ) {r : ℕ} (hr : 0 < r) : 0 < cR α θ r :=
  div_pos (Real.Gamma_pos_of_pos (by linarith))
    (Real.Gamma_pos_of_pos (bR_fac hα₁ hθ hr le_rfl).1)

private lemma bR_asymp (hα₁ : α < 1) (hθ : -α < θ) {r : ℕ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ bR α θ r n / (n : ℝ) ^ ((r : ℝ) - α)) atTop (𝓝 (cR α θ r)) := by
  have h1 : ∀ n, r ≤ n → bR α θ r n =
      cR α θ r * (Real.Gamma (n + θ) / Real.Gamma (n + (α + θ - r))) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have h2 := (Real.Gamma_pos_of_pos (bR_fac hα₁ hθ hr le_rfl).1).ne'
      have h3 : Real.Gamma (θ + α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      rw [bR, Finset.Ico_self, Finset.prod_empty, cR,
        show (r : ℝ) + (α + θ - r) = θ + α by ring]
      field_simp
    | succ n hn ih =>
      obtain ⟨h2, h3⟩ := bR_fac hα₁ hθ hr hn
      have h4 : (n : ℝ) + (α + θ - r) = n - r + θ + α := by ring
      rw [bR, Finset.prod_Ico_succ_top hn]
      change bR α θ r n * _ = _
      rw [ih, h4, show ((n + 1 : ℕ) : ℝ) + θ = (n + θ) + 1 by push_cast; ring,
        show ((n + 1 : ℕ) : ℝ) + (α + θ - r) = (n - r + θ + α) + 1 by push_cast; ring,
        Real.Gamma_add_one h2.ne', Real.Gamma_add_one h3.ne']
      have h5 := (Real.Gamma_pos_of_pos h3).ne'
      field_simp
  have h2 := (gamma_ratio θ (α + θ - r)).const_mul (cR α θ r)
  rw [mul_one, show θ - (α + θ - r) = (r : ℝ) - α by ring] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop r] with n hn
  rw [h1 n hn, mul_div_assoc]

/-- The signed change of the number of blocks of size `r`. -/
private noncomputable def JR (r : ℕ) {k : ℕ} (π : k.Partition) (c : ℝ) : ℝ :=
  if c = (π.parts.count r : ℝ) + 1 then 1 else if c = (π.parts.count r : ℝ) - 1 then -1 else 0

private lemma JR_vals (r : ℕ) {k : ℕ} (π : k.Partition) :
    JR r π ((π.parts.count r : ℝ) + 1) = 1 ∧ JR r π ((π.parts.count r : ℝ) - 1) = -1 ∧
      JR r π (π.parts.count r : ℝ) = 0 := by
  refine ⟨ite_eq_left rfl, ?_, ?_⟩
  · rw [JR, ite_eq_right (by intro h; linarith), ite_eq_left rfl]
  · rw [JR, ite_eq_right (by intro h; linarith), ite_eq_right (by intro h; linarith)]

private lemma JR_abs (r : ℕ) {k : ℕ} (π : k.Partition) (c : ℝ) : |JR r π c| ≤ 1 := by
  rw [JR]
  split_ifs <;> simp

/-- Martingale differences of `b_{r,n} K_{r,n} - A_{r,n}` for `k ≥ 1` (zero at `k = 0`). -/
private noncomputable def eR (α θ : ℝ) (r k : ℕ) (x : (n : ℕ) → n.Partition) : ℝ :=
  if k = 0 then 0 else bR α θ r (k + 1) *
    (JR r (x k) ((x (k + 1)).parts.count r : ℝ) + death α θ r k (x k) - birth α θ r k (x k))

/-- Their conditional variances. -/
private noncomputable def uR (α θ : ℝ) (r k : ℕ) (x : (n : ℕ) → n.Partition) : ℝ :=
  if k = 0 then 0 else bR α θ r (k + 1) ^ 2 *
    (birth α θ r k (x k) + death α θ r k (x k) -
      (birth α θ r k (x k) - death α θ r k (x k)) ^ 2)

/-- Their deterministic bounds. -/
private noncomputable def rR (α θ : ℝ) (r k : ℕ) : ℝ := 2 * bR α θ r (k + 1)

private lemma diffsR (hα₀ : 0 < α) (hα₁ : α < 1) (hθ : -α < θ) {r : ℕ} (hr : 0 < r) :
    Diffs (law α θ hα₀.le hα₁ hθ) Fil (eR α θ r) (uR α θ r) (rR α θ r) where
  me k := by
    by_cases hk : k = 0
    · have h1 : eR α θ r k = fun _ ↦ 0 := by
        funext x
        simp only [eR, ite_eq_left hk]
      rw [h1]
      exact stronglyMeasurable_const
    · have h := pred_eval2 k fun π π' ↦ bR α θ r (k + 1) *
        (JR r π (π'.parts.count r : ℝ) + death α θ r k π - birth α θ r k π)
      have h1 : eR α θ r k = fun x ↦ bR α θ r (k + 1) *
          (JR r (x k) ((x (k + 1)).parts.count r : ℝ) + death α θ r k (x k) -
            birth α θ r k (x k)) := by
        funext x
        simp only [eR, ite_eq_right hk]
      rw [h1]
      exact h.1
  mu k := by
    by_cases hk : k = 0
    · have h1 : uR α θ r k = fun _ ↦ 0 := by
        funext x
        simp only [uR, ite_eq_left hk]
      rw [h1]
      exact stronglyMeasurable_const
    · have h := pred_eval (le_refl k) fun π ↦ bR α θ r (k + 1) ^ 2 *
        (birth α θ r k π + death α θ r k π - (birth α θ r k π - death α θ r k π) ^ 2)
      have h1 : uR α θ r k = fun x ↦ bR α θ r (k + 1) ^ 2 *
          (birth α θ r k (x k) + death α θ r k (x k) -
            (birth α θ r k (x k) - death α θ r k (x k)) ^ 2) := by
        funext x
        simp only [uR, ite_eq_right hk]
      rw [h1]
      exact h.1
  bd k x := by
    have hb := bR_pos hα₁ hθ hr (k + 1)
    by_cases hk : k = 0
    · simp only [eR, ite_eq_left hk, rR, abs_zero]
      linarith
    · obtain ⟨h1, h2, h3⟩ := birth_death hα₀.le hα₁ hθ hk hr (x k)
      have h4 := abs_le.1 (JR_abs r (x k) ((x (k + 1)).parts.count r : ℝ))
      simp only [eR, ite_eq_right hk, rR]
      rw [abs_mul, abs_of_pos hb, mul_comm (2 : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ hb.le
      rw [abs_le]
      constructor <;> linarith [h4.1, h4.2]
  u0 k x := by
    by_cases hk : k = 0
    · simp only [uR, ite_eq_left hk, le_refl]
    · obtain ⟨h1, h2, h3⟩ := birth_death hα₀.le hα₁ hθ hk hr (x k)
      simp only [uR, ite_eq_right hk]
      refine mul_nonneg (sq_nonneg _) ?_
      nlinarith [mul_nonneg h1 h2]
  ub k x := by
    by_cases hk : k = 0
    · simp only [uR, ite_eq_left hk]
      exact sq_nonneg _
    · obtain ⟨h1, h2, h3⟩ := birth_death hα₀.le hα₁ hθ hk hr (x k)
      simp only [uR, ite_eq_right hk, rR]
      have h4 : 0 ≤ bR α θ r (k + 1) ^ 2 := sq_nonneg _
      have h5 : birth α θ r k (x k) + death α θ r k (x k) -
          (birth α θ r k (x k) - death α θ r k (x k)) ^ 2 ≤ 1 := by
        nlinarith [sq_nonneg (birth α θ r k (x k) - death α θ r k (x k))]
      nlinarith [mul_le_mul_of_nonneg_left h5 h4]
  mean k := by
    by_cases hk : k = 0
    · have h1 : eR α θ r k = 0 := by
        funext x
        simp only [eR, ite_eq_left hk, Pi.zero_apply]
      rw [h1, condExp_zero]
    · have h := step_count hα₀.le hα₁ hθ hk hr fun π c ↦ bR α θ r (k + 1) *
        (JR r π c + death α θ r k π - birth α θ r k π)
      have h1 : eR α θ r k = fun x ↦ bR α θ r (k + 1) *
          (JR r (x k) ((x (k + 1)).parts.count r : ℝ) + death α θ r k (x k) -
            birth α θ r k (x k)) := by
        funext x
        simp only [eR, ite_eq_right hk]
      rw [h1]
      filter_upwards [h] with x hx
      rw [hx]
      obtain ⟨h2, h3, h4⟩ := JR_vals r (x k)
      rw [h2, h3, h4]
      simp only [Pi.zero_apply]
      ring
  var k := by
    by_cases hk : k = 0
    · have h1 : (fun x ↦ eR α θ r k x ^ 2) = 0 := by
        funext x
        simp [eR, ite_eq_left hk]
      have h2 : uR α θ r k = 0 := by
        funext x
        simp only [uR, ite_eq_left hk, Pi.zero_apply]
      rw [h1, h2, condExp_zero]
    · have h := step_count hα₀.le hα₁ hθ hk hr fun π c ↦ (bR α θ r (k + 1) *
        (JR r π c + death α θ r k π - birth α θ r k π)) ^ 2
      have h1 : (fun x ↦ eR α θ r k x ^ 2) = fun x ↦ (bR α θ r (k + 1) *
          (JR r (x k) ((x (k + 1)).parts.count r : ℝ) + death α θ r k (x k) -
            birth α θ r k (x k))) ^ 2 := by
        funext x
        simp only [eR, ite_eq_right hk]
      rw [h1]
      filter_upwards [h] with x hx
      rw [hx]
      obtain ⟨h2, h3, h4⟩ := JR_vals r (x k)
      rw [h2, h3, h4]
      simp only [uR, ite_eq_right hk]
      ring

/-- The numerator `A_{r,n}` of the centering. -/
private noncomputable def AR (α θ : ℝ) (r n : ℕ) (x : (n : ℕ) → n.Partition) : ℝ :=
  ∑ k ∈ Finset.Ico 1 n, bR α θ r (k + 1) * birth α θ r k (x k)

private lemma centering_eq (r n : ℕ) (x : (n : ℕ) → n.Partition) :
    centering α θ r x n = AR α θ r n x / bR α θ r n := rfl

/-- The process `b_{r,n} K_{r,n} - A_{r,n}`, a martingale from time `1` onward (its increments
for `k ≥ 1` are martingale differences). -/
private noncomputable def MR (α θ : ℝ) (r n : ℕ) (x : (n : ℕ) → n.Partition) : ℝ :=
  bR α θ r n * (x n).parts.count r - AR α θ r n x

private lemma count_moves {r : ℕ} (hr : 0 < r) {k : ℕ} (π : k.Partition) (m : Multiset ℕ)
    (hm : m = 1 ::ₘ π.parts ∨ ∃ j ∈ π.parts, m = (j + 1) ::ₘ π.parts.erase j) :
    (m.count r : ℝ) = π.parts.count r + 1 ∨ (m.count r : ℝ) = π.parts.count r - 1 ∨
      (m.count r : ℝ) = π.parts.count r := by
  rcases hm with rfl | ⟨j, hj, rfl⟩
  · by_cases h : r = 1
    · left
      rw [h, Multiset.count_cons_self]
      push_cast
      ring
    · right; right
      rw [Multiset.count_cons_of_ne h]
  · have hj0 : 0 < j := π.parts_pos hj
    by_cases h2 : r = j
    · right; left
      subst h2
      rw [Multiset.count_cons_of_ne (by omega), Multiset.count_erase_self,
        Nat.cast_sub (Multiset.count_pos.2 hj), Nat.cast_one]
    · by_cases h3 : r = j + 1
      · left
        subst h3
        rw [Multiset.count_cons_self, Multiset.count_erase_of_ne (by omega)]
        push_cast
        ring
      · right; right
        rw [Multiset.count_cons_of_ne h3, Multiset.count_erase_of_ne h2]

private lemma eR_eq (hα₀ : 0 < α) (hα₁ : α < 1) (hθ : -α < θ) {r : ℕ} (hr : 0 < r) :
    ∀ᵐ x ∂law α θ hα₀.le hα₁ hθ, ∀ k, k ≠ 0 →
      eR α θ r k x = MR α θ r (k + 1) x - MR α θ r k x := by
  refine ae_all_iff.2 fun k ↦ ?_
  by_cases hk : k = 0
  · exact ae_of_all _ fun x h ↦ absurd hk h
  filter_upwards [ae_step hα₀.le hα₁ hθ hk
    (fun π m ↦ (m.count r : ℝ) = π.parts.count r + 1 ∨ (m.count r : ℝ) = π.parts.count r - 1 ∨
      (m.count r : ℝ) = π.parts.count r)
    (fun π ↦ count_moves hr π _ (Or.inl rfl))
    (fun π j hj ↦ count_moves hr π _ (Or.inr ⟨j, hj, rfl⟩))] with x hx _
  have hJ : JR r (x k) ((x (k + 1)).parts.count r : ℝ) =
      (x (k + 1)).parts.count r - (x k).parts.count r := by
    obtain ⟨h2, h3, h4⟩ := JR_vals r (x k)
    rcases hx with h | h | h
    · rw [h, h2]; ring
    · rw [h, h3]; ring
    · rw [h, h4]; ring
  have hA : AR α θ r (k + 1) x = AR α θ r k x + bR α θ r (k + 1) * birth α θ r k (x k) := by
    rw [AR, AR, Finset.sum_Ico_succ_top (by omega : 1 ≤ k)]
  have hB : bR α θ r k * ((x k).parts.count r : ℝ) =
      bR α θ r (k + 1) * ((x k).parts.count r - death α θ r k (x k)) := by
    rcases Nat.lt_or_ge k r with h | h
    · have h1 : (x k).parts.count r = 0 := Multiset.count_eq_zero_of_notMem fun h' ↦
        absurd ((x k).le_of_mem_parts h') (not_le.2 h)
      rw [death, h1]
      simp
    · obtain ⟨h1, h2⟩ := bR_fac hα₁ hθ hr h
      have h3 : bR α θ r (k + 1) = bR α θ r k * (((k : ℝ) + θ) / ((k : ℝ) - r + θ + α)) := by
        rw [bR, Finset.prod_Ico_succ_top h, bR]
      rw [h3, death]
      field_simp
      ring
  simp only [eR, ite_eq_right hk, MR]
  rw [hJ, hA, hB]
  ring

private lemma sum_eR {r : ℕ} {x : (n : ℕ) → n.Partition}
    (h : ∀ k, k ≠ 0 → eR α θ r k x = MR α θ r (k + 1) x - MR α θ r k x) {n : ℕ} (hn : 1 ≤ n) :
    MR α θ r n x = ∑ k ∈ Finset.range n, eR α θ r k x + MR α θ r 1 x := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n),
    Finset.sum_congr rfl fun k hk ↦ h k (by have := (Finset.mem_Ico.1 hk).1; omega),
    telescope (fun k ↦ MR α θ r k x) (by omega : 0 + 1 ≤ n)]
  simp [eR]

private lemma beta_pos (hα₁ : α < 1) {r : ℕ} (hr : 0 < r) :
    0 < 2 * (r : ℝ) - α ∧ 0 < (r : ℝ) - α ∧ (0 : ℝ) < r := by
  have h2 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  refine ⟨by linarith, by linarith, by linarith⟩

private lemma small_R (hα₀ : 0 < α) (hα₁ : α < 1) (hθ : -α < θ) {r : ℕ} (hr : 0 < r) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ k < n,
      rR α θ r k ^ 2 * Real.log n ≤ δ * (n : ℝ) ^ (2 * (r : ℝ) - α) := by
  obtain ⟨h1, h2, h3⟩ := beta_pos hα₁ hr
  have h4 := ((shift_ratio (bR_asymp hα₁ hθ hr)).const_mul 2).pow 2
  have h5 : Tendsto (fun k : ℕ ↦ rR α θ r k ^ 2 / (k : ℝ) ^ (2 * ((r : ℝ) - α))) atTop
      (𝓝 ((2 * cR α θ r) ^ 2)) := by
    refine h4.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have h6 : (k : ℝ) ^ (2 * ((r : ℝ) - α)) = ((k : ℝ) ^ ((r : ℝ) - α)) ^ 2 := by
      rw [sq, ← Real.rpow_add hk0]; ring_nf
    rw [h6, rR, ← div_pow, mul_div_assoc]
  obtain ⟨C, -, hC⟩ := bdd_ratio h5
  exact small_fwd (by linarith) (by linarith) hC

private lemma pow_split {r : ℕ} {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ (2 * (r : ℝ) - α - 1) = ((k : ℝ) ^ ((r : ℝ) - α)) ^ 2 * (k : ℝ) ^ (α - 1) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [sq, ← Real.rpow_add hk0, ← Real.rpow_add hk0]
  ring_nf

/-- The rate at which blocks of size `r` appear. -/
private def BirthLim (α θ : ℝ) (r : ℕ) (x : (n : ℕ) → n.Partition) : Prop :=
  Tendsto (fun k : ℕ ↦ birth α θ r k (x k) / (k : ℝ) ^ (α - 1)) atTop
    (𝓝 (r * (blockFreq α r * diversity α x)))

/-- The growth of the number of blocks of size `r`. -/
private def CountLim (α : ℝ) (r : ℕ) (x : (n : ℕ) → n.Partition) : Prop :=
  Tendsto (fun n : ℕ ↦ ((x n).parts.count r : ℝ) / (n : ℝ) ^ α) atTop
    (𝓝 (blockFreq α r * diversity α x))

private lemma count_of_birth (hα₀ : 0 < α) (hα₁ : α < 1) (hθ : -α < θ) {r : ℕ} (hr : 0 < r)
    (h : ∀ᵐ x ∂law α θ hα₀.le hα₁ hθ, BirthLim α θ r x) :
    ∀ᵐ x ∂law α θ hα₀.le hα₁ hθ, CountLim α r x := by
  obtain ⟨hβ, hrα, hr0⟩ := beta_pos hα₁ hr
  have D := diffsR hα₀ hα₁ hθ hr
  have hc := cR_pos hα₁ hθ hr
  filter_upwards [h, conv_S hα₀ hα₁ hθ, eR_eq hα₀ hα₁ hθ hr,
    D.upper_all_fwd hβ (small_R hα₀ hα₁ hθ hr), D.neg.upper_all_fwd hβ (small_R hα₀ hα₁ hθ hr)]
    with x hb ⟨hS, hK⟩ he hu1 hu2
  set P : ℝ := blockFreq α r * diversity α x with hP
  have hbs := shift_ratio (bR_asymp hα₁ hθ hr)
  -- a crude bound for the conditional variances
  have h1 : Tendsto (fun k : ℕ ↦ (bR α θ r (k + 1) ^ 2 * (birth α θ r k (x k) +
      r * ((x k).parts.card : ℝ) / (k + θ))) / (k : ℝ) ^ (2 * (r : ℝ) - α - 1)) atTop
      (𝓝 (cR α θ r ^ 2 * (r * P + r * diversity α x))) := by
    have h2 : Tendsto (fun k : ℕ ↦ r * ((x k).parts.card : ℝ) / (k : ℝ) ^ α) atTop
        (𝓝 (r * diversity α x)) := by
      simpa only [mul_div_assoc] using hK.const_mul (r : ℝ)
    refine ((hbs.pow 2).mul (hb.add (rate θ h2))).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [pow_split hk, ← add_div, div_pow, div_mul_div_comm]
  have h2 := incr_ratio hβ.ne' h1
  obtain ⟨c₀, hc1, -⟩ := exists_rat_btwn (lt_add_one
    (max (cR α θ r ^ 2 * (r * P + r * diversity α x) / |2 * (r : ℝ) - α|) 0))
  obtain ⟨a, ha1, -⟩ := exists_rat_btwn (lt_add_one (c₀ : ℝ))
  have hc0 : (0 : ℝ) < c₀ := (le_max_right _ _).trans_lt hc1
  have h3 := le_of_ratio (Y := inc (2 * (r : ℝ) - α)) h2 ((le_max_left _ _).trans_lt hc1)
    (by filter_upwards [eventually_ge_atTop 1] with k hk using inc_pos hβ.ne' hk)
  have h4 : ∀ᶠ k in atTop, uR α θ r k x ≤ c₀ * inc (2 * (r : ℝ) - α) k := by
    filter_upwards [h3, eventually_ge_atTop 1] with k h5 hk
    refine le_trans ?_ h5
    have hk0 : k ≠ 0 := by omega
    have hd := den_pos hα₁ hθ hk0
    simp only [uR, ite_eq_right hk0]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h6 : death α θ r k (x k) ≤ r * ((x k).parts.card : ℝ) / (k + θ) := by
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      have h7 : ((x k).parts.count r : ℝ) ≤ (x k).parts.card := by
        exact_mod_cast Multiset.count_le_card _ _
      have h8 : (0 : ℝ) ≤ (x k).parts.count r := Nat.cast_nonneg _
      nlinarith
    nlinarith [sq_nonneg (birth α θ r k (x k) - death α θ r k (x k))]
  have h5 := hu1 c₀ a hc0 ha1 h4
  have h6 := hu2 c₀ a hc0 ha1 h4
  have hpowr : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (r : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop hr0).comp tendsto_natCast_atTop_atTop
  have h7 : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, eR α θ r k x) / (n : ℝ) ^ (r : ℝ))
      atTop (𝓝 0) := by
    have h8 := ((loglog_small hα₀).const_mul (2 * (a : ℝ))).sqrt
    rw [mul_zero, Real.sqrt_zero] at h8
    refine squeeze_zero_norm' ?_ h8
    filter_upwards [h5, h6, eventually_ge_atTop 1] with n h9 h10 hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h11 := Real.rpow_pos_of_pos hn0 (r : ℝ)
    rw [Finset.sum_neg_distrib] at h10
    rw [Real.norm_eq_abs, abs_div, abs_of_pos h11, div_le_iff₀ h11]
    refine (abs_le.2 ⟨by linarith, h9⟩ : |_| ≤ √(2 * (a * lil (2 * (r : ℝ) - α) n))).trans
      (le_of_eq ?_)
    have h12 : (n : ℝ) ^ (r : ℝ) = √(((n : ℝ) ^ (r : ℝ)) ^ 2) := (Real.sqrt_sq h11.le).symm
    rw [h12, ← Real.sqrt_mul' _ (sq_nonneg _)]
    congr 1
    have h13 : (n : ℝ) ^ (2 * (r : ℝ) - α) = ((n : ℝ) ^ (r : ℝ)) ^ 2 / (n : ℝ) ^ α := by
      rw [sq, ← Real.rpow_add hn0, ← Real.rpow_sub hn0]; ring_nf
    rw [lil, h13]
    ring
  have h8 : Tendsto (fun n : ℕ ↦ MR α θ r n x / (n : ℝ) ^ (r : ℝ)) atTop (𝓝 0) := by
    have h9 := h7.add (tendsto_const_nhds.div_atTop hpowr (a := MR α θ r 1 x))
    rw [add_zero] at h9
    refine h9.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [sum_eR he hn, add_div]
  have h9 : Tendsto (fun n : ℕ ↦ AR α θ r n x / (n : ℝ) ^ (r : ℝ)) atTop
      (𝓝 (cR α θ r * P)) := by
    have h10 : Tendsto (fun k : ℕ ↦ (if k = 0 then 0 else
        bR α θ r (k + 1) * birth α θ r k (x k)) / (k : ℝ) ^ ((r : ℝ) - 1)) atTop
        (𝓝 (cR α θ r * (r * P))) := by
      refine (hbs.mul hb).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
      rw [ite_eq_right (by omega), div_mul_div_comm, ← Real.rpow_add hk0]
      ring_nf
    have h11 := sum_asymp hr0 h10
    rw [show cR α θ r * (r * P) / (r : ℝ) = cR α θ r * P by field_simp] at h11
    refine h11.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    congr 1
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n), ite_eq_left rfl,
      zero_add, AR]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [ite_eq_right (by have := (Finset.mem_Ico.1 hk).1; omega)]
  have h10 := (h8.add h9).div (bR_asymp hα₁ hθ hr) hc.ne'
  rw [zero_add, mul_div_cancel_left₀ _ hc.ne'] at h10
  refine h10.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h11 : (n : ℝ) ^ (r : ℝ) = (n : ℝ) ^ ((r : ℝ) - α) * (n : ℝ) ^ α := by
    rw [← Real.rpow_add hn0]; ring_nf
  have h12 := (Real.rpow_pos_of_pos hn0 ((r : ℝ) - α)).ne'
  have h13 := (Real.rpow_pos_of_pos hn0 α).ne'
  have h14 := (bR_pos hα₁ hθ hr n).ne'
  simp only [Pi.div_apply, MR]
  rw [← add_div, sub_add_cancel, h11]
  field_simp

private lemma blockFreq_pos (hα₀ : 0 < α) (hα₁ : α < 1) (r : ℕ) : 0 < blockFreq α r :=
  div_pos (mul_pos hα₀ (ascPochhammer_pos _ _ (by linarith)))
    (by exact_mod_cast Nat.factorial_pos r)

private lemma blockFreq_succ {r : ℕ} (hr : 0 < r) :
    ((r + 1 : ℕ) : ℝ) * blockFreq α (r + 1) = (r - α) * blockFreq α r := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  simp only [blockFreq, Nat.add_sub_cancel]
  rw [ascPochhammer_succ_eval, Nat.factorial_succ (s + 1)]
  have h1 : (((s + 1).factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h2 : ((s + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_mul]
  push_cast at h1 h2 ⊢
  field_simp
  ring

private lemma birth_all (hα₀ : 0 < α) (hα₁ : α < 1) (hθ : -α < θ) {r : ℕ} (hr : 0 < r) :
    ∀ᵐ x ∂law α θ hα₀.le hα₁ hθ, BirthLim α θ r x := by
  induction r, hr using Nat.le_induction with
  | base =>
    filter_upwards [conv_S hα₀ hα₁ hθ] with x ⟨hS, hK⟩
    have hpowt : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ α) atTop atTop :=
      (tendsto_rpow_atTop hα₀).comp tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun k : ℕ ↦ (θ + α * ((x k).parts.card : ℝ)) / (k : ℝ) ^ α) atTop
        (𝓝 (α * diversity α x)) := by
      have h2 := (tendsto_const_nhds.div_atTop hpowt (a := θ)).add (hK.const_mul α)
      rw [zero_add] at h2
      exact h2.congr fun k ↦ by ring
    have h2 := rate θ h1
    have h3 : ((0 + 1 : ℕ) : ℝ) * (blockFreq α (0 + 1) * diversity α x) =
        α * diversity α x := by
      simp [blockFreq]
    rw [BirthLim, h3]
    refine h2.congr fun k ↦ ?_
    change _ = birth α θ 1 k (x k) / (k : ℝ) ^ (α - 1)
    rw [birth_one]
  | succ r hr ih =>
    filter_upwards [count_of_birth hα₀ hα₁ hθ hr ih] with x hx
    have h1 : Tendsto (fun k : ℕ ↦ ((r : ℝ) - α) * ((x k).parts.count r : ℝ) / (k : ℝ) ^ α)
        atTop (𝓝 (((r : ℝ) - α) * (blockFreq α r * diversity α x))) := by
      simpa only [mul_div_assoc] using hx.const_mul ((r : ℝ) - α)
    have h2 := rate θ h1
    rw [BirthLim, ← mul_assoc, blockFreq_succ hr, mul_assoc]
    refine h2.congr fun k ↦ ?_
    simp only [birth, ite_eq_right (by omega : ¬r + 1 = 1), Nat.add_sub_cancel]
    push_cast
    ring_nf

private lemma count_all (hα₀ : 0 < α) (hα₁ : α < 1) (hθ : -α < θ) {r : ℕ} (hr : 0 < r) :
    ∀ᵐ x ∂law α θ hα₀.le hα₁ hθ, CountLim α r x :=
  count_of_birth hα₀ hα₁ hθ hr (birth_all hα₀ hα₁ hθ hr)

/-- The conditional variances of the blocks of size `r`. -/
private lemma var_R (hα₀ : 0 < α) (hα₁ : α < 1) (hθ : -α < θ) {r : ℕ} (hr : 0 < r) :
    ∀ᵐ x ∂law α θ hα₀.le hα₁ hθ,
      Tendsto (fun k : ℕ ↦ uR α θ r k x / (k : ℝ) ^ (2 * (r : ℝ) - α - 1)) atTop
        (𝓝 (cR α θ r ^ 2 * (blockFreq α r * diversity α x) * (2 * r - α))) := by
  filter_upwards [birth_all hα₀ hα₁ hθ hr, count_all hα₀ hα₁ hθ hr] with x hb hx
  have hbs := shift_ratio (bR_asymp hα₁ hθ hr)
  have h1 : Tendsto (fun k : ℕ ↦ ((r : ℝ) - α) * ((x k).parts.count r : ℝ) / (k : ℝ) ^ α)
      atTop (𝓝 (((r : ℝ) - α) * (blockFreq α r * diversity α x))) := by
    simpa only [mul_div_assoc] using hx.const_mul ((r : ℝ) - α)
  have hd : Tendsto (fun k : ℕ ↦ death α θ r k (x k) / (k : ℝ) ^ (α - 1)) atTop
      (𝓝 (((r : ℝ) - α) * (blockFreq α r * diversity α x))) := rate θ h1
  have h3 : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (α - 1)) atTop (𝓝 0) := by
    have h4 := (tendsto_rpow_neg_atTop (show 0 < 1 - α by linarith)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    exact h4.congr fun k ↦ by simp
  have h4 := (hbs.pow 2).mul ((hb.add hd).sub (((hb.sub hd).pow 2).mul h3))
  rw [mul_zero, sub_zero, show cR α θ r ^ 2 * (r * (blockFreq α r * diversity α x) +
    ((r : ℝ) - α) * (blockFreq α r * diversity α x)) =
    cR α θ r ^ 2 * (blockFreq α r * diversity α x) * (2 * r - α) by ring] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h5 := (Real.rpow_pos_of_pos hk0 (α - 1)).ne'
  have h6 := (Real.rpow_pos_of_pos hk0 ((r : ℝ) - α)).ne'
  rw [pow_split hk]
  simp only [uR, ite_eq_right (by omega : k ≠ 0)]
  field_simp

private lemma lilR (hα₀ : 0 < α) (hα₁ : α < 1) (hθ : -α < θ) {r : ℕ} (hr : 0 < r) :
    ∀ᵐ x ∂law α θ hα₀.le hα₁ hθ,
      IsLs (fun n ↦ (∑ k ∈ Finset.range n, eR α θ r k x) / √(2 * lil (2 * (r : ℝ) - α) n))
        (√(cR α θ r ^ 2 * (blockFreq α r * diversity α x))) ∧
      IsLs (fun n ↦ -((∑ k ∈ Finset.range n, eR α θ r k x) / √(2 * lil (2 * (r : ℝ) - α) n)))
        (√(cR α θ r ^ 2 * (blockFreq α r * diversity α x))) := by
  obtain ⟨hβ, hrα, hr0⟩ := beta_pos hα₁ hr
  have D := diffsR hα₀ hα₁ hθ hr
  have hc := cR_pos hα₁ hθ hr
  have hL : ∀ᵐ x ∂law α θ hα₀.le hα₁ hθ,
      0 < cR α θ r ^ 2 * (blockFreq α r * diversity α x) :=
    (conv_S hα₀ hα₁ hθ).mono fun x hx ↦
      mul_pos (pow_pos hc 2) (mul_pos (blockFreq_pos hα₀ hα₁ r) hx.1)
  have hu : ∀ᵐ x ∂law α θ hα₀.le hα₁ hθ,
      Tendsto (fun k ↦ uR α θ r k x / inc (2 * (r : ℝ) - α) k) atTop
        (𝓝 (cR α θ r ^ 2 * (blockFreq α r * diversity α x))) := by
    filter_upwards [var_R hα₀ hα₁ hθ hr] with x hx
    have h1 := incr_ratio hβ.ne' hx
    rw [abs_of_pos hβ, mul_div_cancel_right₀ _ hβ.ne'] at h1
    exact h1
  filter_upwards [D.lil_fwd hβ (small_R hα₀ hα₁ hθ hr) hL hu,
    D.neg.lil_fwd hβ (small_R hα₀ hα₁ hθ hr) hL hu] with x h1 h2
  exact ⟨h1, by simpa only [Finset.sum_neg_distrib, neg_div] using h2⟩

private lemma decompR (hα₁ : α < 1) (hθ : -α < θ) {r : ℕ} (hr : 0 < r)
    {x : (n : ℕ) → n.Partition}
    (h : ∀ k, k ≠ 0 → eR α θ r k x = MR α θ r (k + 1) x - MR α θ r k x) {n : ℕ} (hn : 1 ≤ n) :
    ((x n).parts.count r : ℝ) - centering α θ r x n =
      (∑ k ∈ Finset.range n, eR α θ r k x + MR α θ r 1 x) / bR α θ r n := by
  have h1 := (bR_pos hα₁ hθ hr n).ne'
  rw [centering_eq, ← sum_eR h hn, MR]
  field_simp

private lemma bR_inv (hα₁ : α < 1) (hθ : -α < θ) {r : ℕ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((r : ℝ) - α) / bR α θ r n) atTop (𝓝 (cR α θ r)⁻¹) :=
  ((bR_asymp hα₁ hθ hr).inv₀ (cR_pos hα₁ hθ hr).ne').congr fun n ↦ by rw [inv_div]

private lemma sqrt_beta {r n : ℕ} (hn : 1 ≤ n) :
    √((n : ℝ) ^ (2 * (r : ℝ) - α)) = (n : ℝ) ^ ((r : ℝ) - α) * √((n : ℝ) ^ α) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := Real.rpow_pos_of_pos hn0 ((r : ℝ) - α)
  have h2 : (n : ℝ) ^ (2 * (r : ℝ) - α) = ((n : ℝ) ^ ((r : ℝ) - α)) ^ 2 * (n : ℝ) ^ α := by
    rw [sq, ← Real.rpow_add hn0, ← Real.rpow_add hn0]; ring_nf
  rw [h2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1.le]

/-- The iterated-logarithm law for the number of blocks of size `r`. -/
private lemma partR_lil (hα₀ : 0 < α) (hα₁ : α < 1) (hθ : -α < θ) {r : ℕ} (hr : 0 < r) :
    ∀ᵐ x ∂law α θ hα₀.le hα₁ hθ,
      limsup (fun n : ℕ ↦ (((((x n).parts.count r : ℝ) - centering α θ r x n) /
        √(2 * (n : ℝ) ^ α * Real.log (Real.log n)) : ℝ) : EReal)) atTop =
          ((√(blockFreq α r * diversity α x) : ℝ) : EReal) ∧
      liminf (fun n : ℕ ↦ (((((x n).parts.count r : ℝ) - centering α θ r x n) /
        √(2 * (n : ℝ) ^ α * Real.log (Real.log n)) : ℝ) : EReal)) atTop =
          -((√(blockFreq α r * diversity α x) : ℝ) : EReal) := by
  obtain ⟨hβ, hrα, hr0⟩ := beta_pos hα₁ hr
  have hc := cR_pos hα₁ hθ hr
  filter_upwards [lilR hα₀ hα₁ hθ hr, eR_eq hα₀ hα₁ hθ hr] with x ⟨h1, h2⟩ he
  have h3 := bR_inv hα₁ hθ hr
  have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((r : ℝ) - α)) atTop atTop :=
    (tendsto_rpow_atTop hrα).comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun n : ℕ ↦ √(2 * (n : ℝ) ^ α * Real.log (Real.log (n : ℝ)))) atTop
      atTop := by
    refine Real.tendsto_sqrt_atTop.comp (Tendsto.atTop_mul_atTop₀
      (((tendsto_rpow_atTop hα₀).comp tendsto_natCast_atTop_atTop).const_mul_atTop two_pos)
      (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)))
  have h5 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((r : ℝ) - α) / bR α θ r n *
      (MR α θ r 1 x / (n : ℝ) ^ ((r : ℝ) - α)) /
      √(2 * (n : ℝ) ^ α * Real.log (Real.log (n : ℝ)))) atTop (𝓝 0) :=
    (h3.mul (tendsto_const_nhds.div_atTop hpow)).div_atTop hll
  have key : ∀ᶠ n : ℕ in atTop, (((x n).parts.count r : ℝ) - centering α θ r x n) /
      √(2 * (n : ℝ) ^ α * Real.log (Real.log n)) =
      (n : ℝ) ^ ((r : ℝ) - α) / bR α θ r n *
        ((∑ k ∈ Finset.range n, eR α θ r k x) / √(2 * lil (2 * (r : ℝ) - α) n)) +
      (n : ℝ) ^ ((r : ℝ) - α) / bR α θ r n *
      (MR α θ r 1 x / (n : ℝ) ^ ((r : ℝ) - α)) /
      √(2 * (n : ℝ) ^ α * Real.log (Real.log (n : ℝ))) := by
    filter_upwards [loglog_pos, eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have h6 := Real.rpow_pos_of_pos hn0 ((r : ℝ) - α)
    have h7 := Real.rpow_pos_of_pos hn0 α
    have h8 : √(2 * lil (2 * (r : ℝ) - α) n) = (n : ℝ) ^ ((r : ℝ) - α) *
        √(2 * (n : ℝ) ^ α * Real.log (Real.log (n : ℝ))) := by
      rw [show 2 * lil (2 * (r : ℝ) - α) n =
        (n : ℝ) ^ (2 * (r : ℝ) - α) * (2 * Real.log (Real.log n)) by rw [lil]; ring,
        Real.sqrt_mul' _ (by linarith), sqrt_beta hn1, mul_assoc, ← Real.sqrt_mul h7.le]
      ring_nf
    have h9 := (bR_pos hα₁ hθ hr n).ne'
    have h10 : √(2 * (n : ℝ) ^ α * Real.log (Real.log (n : ℝ))) ≠ 0 :=
      (Real.sqrt_pos.2 (by positivity)).ne'
    rw [decompR hα₁ hθ hr he hn1, h8]
    generalize √(2 * (n : ℝ) ^ α * Real.log (Real.log (n : ℝ))) = B at h10 ⊢
    have h11 := h6.ne'
    generalize (n : ℝ) ^ ((r : ℝ) - α) = E at h11 ⊢
    field_simp
  have h6 := h1.transfer (inv_pos.2 hc) h3 h5 key
  have h5' := h5.neg
  rw [neg_zero] at h5'
  have h7 := h2.transfer (inv_pos.2 hc) h3 h5'
    (X := fun n ↦ -((((x n).parts.count r : ℝ) - centering α θ r x n) /
      √(2 * (n : ℝ) ^ α * Real.log (Real.log n)))) (by
      filter_upwards [key] with n hn
      rw [hn]
      ring)
  have h8 : (cR α θ r)⁻¹ * √(cR α θ r ^ 2 * (blockFreq α r * diversity α x)) =
      √(blockFreq α r * diversity α x) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc.le, inv_mul_cancel_left₀ hc.ne']
  rw [h8] at h6 h7
  exact ⟨h6.limsup_eq, h7.liminf_eq⟩

private lemma sqrt_atTop : Tendsto Nat.sqrt atTop atTop :=
  tendsto_atTop.2 fun m ↦ (eventually_ge_atTop (m * m)).mono fun _ hn ↦ Nat.le_sqrt.2 hn

private lemma sqrt_pow_le {β : ℝ} (hβ : 0 < β) (j : ℕ) :
    ((Nat.sqrt j : ℕ) : ℝ) ^ β * ((Nat.sqrt j : ℕ) : ℝ) ^ β ≤ (j : ℝ) ^ β := by
  rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.sqrt_le j) hβ.le

private lemma count_atTop (hα₀ : 0 < α) (hα₁ : α < 1) {r : ℕ} {x : (n : ℕ) → n.Partition}
    (hS : 0 < diversity α x) (h : CountLim α r x) :
    ∀ᶠ n : ℕ in atTop, (0 : ℝ) < (x n).parts.count r := by
  filter_upwards [h.eventually_const_lt (mul_pos (blockFreq_pos hα₀ hα₁ r) hS)] with n hn
  by_contra h1
  have h2 : ((x n).parts.count r : ℝ) = 0 := le_antisymm (not_lt.1 h1) (Nat.cast_nonneg _)
  rw [h2, zero_div] at hn
  exact lt_irrefl _ hn

/-- The central limit theorem for the number of blocks of size `r`. -/
private lemma partR_clt (hα₀ : 0 < α) (hα₁ : α < 1) (hθ : -α < θ) {r : ℕ} (hr : 0 < r) :
    TendstoInDistribution
      (fun (n : ℕ) (x : (m : ℕ) → m.Partition) ↦
        (((x n).parts.count r : ℝ) - centering α θ r x n) / √((x n).parts.count r : ℝ))
      atTop id (fun _ ↦ law α θ hα₀.le hα₁ hθ) (gaussianReal 0 1) := by
  obtain ⟨hβ, hrα, hr0⟩ := beta_pos hα₁ hr
  have hc := cR_pos hα₁ hθ hr
  have hKm : ∀ n : ℕ, Measurable fun x : (m : ℕ) → m.Partition ↦ ((x n).parts.count r : ℝ) :=
    fun n ↦ (measurable_of_finite fun π : n.Partition ↦ (π.parts.count r : ℝ)).comp
      (measurable_pi_apply n)
  have hcm : ∀ n : ℕ, Measurable fun x : (m : ℕ) → m.Partition ↦ centering α θ r x n := by
    intro n
    simp only [centering_eq, AR]
    refine (Finset.measurable_fun_sum _ fun k _ ↦ ?_).div_const _
    exact ((measurable_of_finite fun π : k.Partition ↦ birth α θ r k π).comp
      (measurable_pi_apply k)).const_mul _
  have hlogm : Tendsto (fun j : ℕ ↦ √(2 * (Real.log (Real.log (Nat.sqrt j : ℕ)) /
      ((Nat.sqrt j : ℕ) : ℝ) ^ (2 * (r : ℝ) - α)))) atTop (𝓝 0) := by
    have h1 := (((loglog_small hβ).comp sqrt_atTop).const_mul 2).sqrt
    rw [mul_zero, Real.sqrt_zero] at h1
    exact h1
  refine (diffsR hα₀ hα₁ hθ hr).clt_full (β := 2 * (r : ℝ) - α) (m := Nat.sqrt) (n := fun j ↦ j)
    (L := fun x ↦ cR α θ r ^ 2 * (blockFreq α r * diversity α x))
    (L' := fun j x ↦ cR α θ r ^ 2 * (blockFreq α r *
      (((x (Nat.sqrt j)).parts.card : ℝ) / ((Nat.sqrt j : ℕ) : ℝ) ^ α)))
    (ρ := fun n x ↦ (n : ℝ) ^ ((r : ℝ) - α) / bR α θ r n *
      (√((n : ℝ) ^ α) / √((x n).parts.count r : ℝ)))
    (fun j ↦ pred_eval le_rfl fun π : (Nat.sqrt j).Partition ↦ cR α θ r ^ 2 * (blockFreq α r *
      ((π.parts.card : ℝ) / ((Nat.sqrt j : ℕ) : ℝ) ^ α)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (conv_S hα₀ hα₁ hθ).mono fun x hx ↦
      mul_pos (pow_pos hc 2) (mul_pos (blockFreq_pos hα₀ hα₁ r) hx.1)
  · exact (conv_S hα₀ hα₁ hθ).mono fun x hx ↦
      ((hx.2.comp sqrt_atTop).const_mul _).const_mul _
  · filter_upwards [var_R hα₀ hα₁ hθ hr] with x hx
    have h1 := sum_asymp hβ hx
    rw [mul_div_cancel_right₀ _ hβ.ne'] at h1
    have h2 := h1.comp sqrt_atTop
    have h3 : Tendsto (fun j : ℕ ↦ ((Nat.sqrt j : ℕ) : ℝ) ^ (2 * (r : ℝ) - α) /
        (j : ℝ) ^ (2 * (r : ℝ) - α)) atTop (𝓝 0) := by
      have h4 := ((tendsto_rpow_neg_atTop hβ).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).comp sqrt_atTop
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4
        (Eventually.of_forall fun j ↦ by positivity) ?_
      filter_upwards [sqrt_atTop.eventually_ge_atTop 1, eventually_ge_atTop 1] with j hj hj1
      have h5 : (0 : ℝ) < ((Nat.sqrt j : ℕ) : ℝ) ^ (2 * (r : ℝ) - α) :=
        Real.rpow_pos_of_pos (by exact_mod_cast hj) _
      have h6 : (0 : ℝ) < (j : ℝ) ^ (2 * (r : ℝ) - α) :=
        Real.rpow_pos_of_pos (by exact_mod_cast hj1) _
      simp only [Function.comp_apply]
      rw [Real.rpow_neg (Nat.cast_nonneg _), div_le_iff₀ h6, ← div_eq_inv_mul, le_div_iff₀ h5]
      exact sqrt_pow_le hβ j
    have h4 := h1.sub (h2.mul h3)
    rw [mul_zero, sub_zero] at h4
    refine h4.congr' ?_
    filter_upwards [sqrt_atTop.eventually_ge_atTop 1] with j hj
    have h5 : ((Nat.sqrt j : ℕ) : ℝ) ^ (2 * (r : ℝ) - α) ≠ 0 :=
      (Real.rpow_pos_of_pos (by exact_mod_cast hj) _).ne'
    simp only [Function.comp_apply]
    rw [div_mul_div_cancel₀ h5, ← sub_div, ← Finset.sum_range_add_sum_Ico _ (Nat.sqrt_le_self j),
      add_sub_cancel_left]
  · intro δ hδ
    filter_upwards [small_R hα₀ hα₁ hθ hr δ hδ] with j hj k hk
    exact hj k (Finset.mem_Ico.1 hk).2
  · intro n
    exact (((hKm n).sub (hcm n)).div (hKm n).sqrt).aemeasurable
  · intro n
    exact (((hKm n).sqrt.const_div _).const_mul _).aemeasurable
  · filter_upwards [conv_S hα₀ hα₁ hθ, count_all hα₀ hα₁ hθ hr] with x ⟨hS, hK⟩ hx
    have hP := mul_pos (blockFreq_pos hα₀ hα₁ r) hS
    have h1 := (bR_inv hα₁ hθ hr).mul (hx.sqrt.inv₀ (Real.sqrt_pos.2 hP).ne')
    rw [← mul_inv] at h1
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc.le]
    refine h1.congr fun n ↦ ?_
    rw [Real.sqrt_div (Nat.cast_nonneg _), inv_div]
  · filter_upwards [conv_S hα₀ hα₁ hθ, count_all hα₀ hα₁ hθ hr, lilR hα₀ hα₁ hθ hr,
      eR_eq hα₀ hα₁ hθ hr] with x ⟨hS, hK⟩ hx ⟨h1, h2⟩ he
    set c : ℝ := √(cR α θ r ^ 2 * (blockFreq α r * diversity α x)) with hcd
    have hP := mul_pos (blockFreq_pos hα₀ hα₁ r) hS
    have h3 := (bR_inv hα₁ hθ hr).mul (hx.sqrt.inv₀ (Real.sqrt_pos.2 hP).ne')
    have hpow : Tendsto (fun n : ℕ ↦ √((n : ℝ) ^ (2 * (r : ℝ) - α))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp
        ((tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop)
    have h4 : Tendsto (fun j : ℕ ↦ (∑ k ∈ Finset.range (Nat.sqrt j), eR α θ r k x) /
        √((j : ℝ) ^ (2 * (r : ℝ) - α))) atTop (𝓝 0) := by
      have h6 := hlogm.const_mul (c + 1)
      rw [mul_zero] at h6
      refine squeeze_zero_norm' ?_ h6
      filter_upwards [sqrt_atTop.eventually (h1.bdd h2),
        sqrt_atTop.eventually (lil_pos (2 * (r : ℝ) - α)), sqrt_atTop.eventually_ge_atTop 1,
        eventually_ge_atTop 1, sqrt_atTop.eventually loglog_pos] with j h7 h8 hj hj1 hll
      have h9 : 0 < √(2 * lil (2 * (r : ℝ) - α) (Nat.sqrt j)) := Real.sqrt_pos.2 (by linarith)
      have h10 : (0 : ℝ) < (j : ℝ) ^ (2 * (r : ℝ) - α) :=
        Real.rpow_pos_of_pos (by exact_mod_cast hj1) _
      have h11 : (0 : ℝ) < ((Nat.sqrt j : ℕ) : ℝ) ^ (2 * (r : ℝ) - α) :=
        Real.rpow_pos_of_pos (by exact_mod_cast hj) _
      have hc0 : 0 ≤ c := Real.sqrt_nonneg _
      have hc1 : 0 ≤ c + 1 := by linarith
      rw [abs_div, abs_of_pos h9, div_le_iff₀ h9] at h7
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
        div_le_iff₀ (Real.sqrt_pos.2 h10), mul_assoc]
      refine h7.trans (mul_le_mul_of_nonneg_left ?_ hc1)
      rw [← Real.sqrt_mul' _ h10.le]
      refine Real.sqrt_le_sqrt ?_
      have h12 := sqrt_pow_le hβ j
      rw [lil, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      rw [div_mul_eq_mul_div, le_div_iff₀ h11]
      calc ((Nat.sqrt j : ℕ) : ℝ) ^ (2 * (r : ℝ) - α) * Real.log (Real.log (Nat.sqrt j : ℕ)) *
            ((Nat.sqrt j : ℕ) : ℝ) ^ (2 * (r : ℝ) - α)
          = Real.log (Real.log (Nat.sqrt j : ℕ)) * (((Nat.sqrt j : ℕ) : ℝ) ^ (2 * (r : ℝ) - α) *
            ((Nat.sqrt j : ℕ) : ℝ) ^ (2 * (r : ℝ) - α)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h12 hll.le
    have h5 := h3.mul (h4.add (tendsto_const_nhds.div_atTop hpow (a := MR α θ r 1 x)))
    rw [add_zero, mul_zero] at h5
    refine h5.congr' ?_
    filter_upwards [eventually_ge_atTop 1, count_atTop hα₀ hα₁ hS hx] with n hn hKp
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h6 := (Real.rpow_pos_of_pos hn0 ((r : ℝ) - α)).ne'
    have h7 := (Real.sqrt_pos.2 (Real.rpow_pos_of_pos hn0 α)).ne'
    have h8 := (Real.sqrt_pos.2 hKp).ne'
    have h9 := (bR_pos hα₁ hθ hr n).ne'
    rw [decompR hα₁ hθ hr he hn, sqrt_beta hn, Real.sqrt_div (Nat.cast_nonneg _), inv_div,
      ← Finset.sum_range_add_sum_Ico _ (Nat.sqrt_le_self n)]
    generalize ∑ k ∈ Finset.range (Nat.sqrt n), eR α θ r k x = s₁
    generalize ∑ k ∈ Finset.Ico (Nat.sqrt n) n, eR α θ r k x = s₂
    field_simp
    ring

end CountR

-- In Lean, division by zero gives `0` and `Real.sqrt` of a negative number is `0`. Along almost
-- every path this affects only finitely many `n` (`K_n ≥ 1` for `n ≥ 1`, `K_{r,n} → ∞`, and
-- `log (log n) > 0` for `n ≥ 3`), and for the convergence in distribution only events whose
-- probability tends to zero, so none of the limits below depends on it. For `n ≥ 3`,
-- `(K_{r,n} - A_{r,n} / b_{r,n}) / √(2 n^α log log n)` is the expression
-- `√(n^α / (2 log log n)) (K_{r,n} / n^α - A_{r,n} / (b_{r,n} n^α))` of Theorem 3.4.
-- The generalized Mittag-Leffler law of Theorem 2.1 is recorded by its moments, which Bercu and
-- Favaro compute in the proof of that theorem. By Stirling's formula the `p`-th moment is at most
-- `C ^ p * Γ(p + 1) ^ (1 - α)` for a constant `C`, so the moments satisfy Carleman's condition
-- and determine the law.

/-- **Gaussian fluctuations and iterated-logarithm law for Ewens–Pitman block counts**
(Bercu and Favaro 2024, Theorems 2.1, 2.3, 2.4, 3.1, 3.3 and 3.4). Let `0 < α < 1` and
`θ > -α`, and let `x` be the path of allelic partitions of the Ewens–Pitman urn (`law`), with
`K_n = (x n).parts.card` blocks after `n` draws, of which `K_{r,n} = (x n).parts.count r` have
size `r`. Then:

1. almost surely `K_n / n^α` converges to the `α`-diversity `S = diversity α x`, and `S > 0`;
   for every `p ∈ ℕ`, `E[S^p] = Γ(θ + 1) Γ(θ / α + p + 1) / (Γ(θ / α + 1) Γ(θ + p α + 1))`, the
   moments of the generalized Mittag-Leffler law (7) of Bercu and Favaro, computed in their
   proof of Theorem 2.1;
2. `(K_n - n^α S) / √K_n` converges in distribution to the standard Gaussian law;
3. almost surely `(K_n - n^α S) / √(2 K_n log log n)` has limit superior `1` and limit
   inferior `-1`;
4. for every `r ≥ 1`: almost surely `K_{r,n} / n^α` converges to `p_α(r) S`, where
   `p_α(r) = blockFreq α r`; `(K_{r,n} - A_{r,n} / b_{r,n}) / √K_{r,n}` converges in
   distribution to the standard Gaussian law, where `A_{r,n} / b_{r,n} = centering α θ r x n`;
   and almost surely `(K_{r,n} - A_{r,n} / b_{r,n}) / √(2 n^α log log n)` has limit superior
   `√(p_α(r) S)` and limit inferior `-√(p_α(r) S)`. -/
public theorem blockCounts_fluctuations_iteratedLog {α θ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hθ : -α < θ) :
    (∀ᵐ x ∂law α θ hα₀.le hα₁ hθ, 0 < diversity α x ∧
      Tendsto (fun n : ℕ ↦ ((x n).parts.card : ℝ) / (n : ℝ) ^ α) atTop
        (𝓝 (diversity α x))) ∧
    (∀ p : ℕ, ∫ x, diversity α x ^ p ∂law α θ hα₀.le hα₁ hθ =
      Real.Gamma (θ + 1) * Real.Gamma (θ / α + p + 1) /
        (Real.Gamma (θ / α + 1) * Real.Gamma (θ + p * α + 1))) ∧
    TendstoInDistribution
      (fun (n : ℕ) (x : (m : ℕ) → m.Partition) ↦
        (((x n).parts.card : ℝ) - (n : ℝ) ^ α * diversity α x) / √((x n).parts.card : ℝ))
      atTop id (fun _ ↦ law α θ hα₀.le hα₁ hθ) (gaussianReal 0 1) ∧
    (∀ᵐ x ∂law α θ hα₀.le hα₁ hθ,
      limsup (fun n : ℕ ↦ (((((x n).parts.card : ℝ) - (n : ℝ) ^ α * diversity α x) /
        √(2 * ((x n).parts.card : ℝ) * Real.log (Real.log n)) : ℝ) : EReal)) atTop = 1 ∧
      liminf (fun n : ℕ ↦ (((((x n).parts.card : ℝ) - (n : ℝ) ^ α * diversity α x) /
        √(2 * ((x n).parts.card : ℝ) * Real.log (Real.log n)) : ℝ) : EReal)) atTop = -1) ∧
    ∀ r : ℕ, 0 < r →
      (∀ᵐ x ∂law α θ hα₀.le hα₁ hθ,
        Tendsto (fun n : ℕ ↦ ((x n).parts.count r : ℝ) / (n : ℝ) ^ α) atTop
          (𝓝 (blockFreq α r * diversity α x))) ∧
      TendstoInDistribution
        (fun (n : ℕ) (x : (m : ℕ) → m.Partition) ↦
          (((x n).parts.count r : ℝ) - centering α θ r x n) / √((x n).parts.count r : ℝ))
        atTop id (fun _ ↦ law α θ hα₀.le hα₁ hθ) (gaussianReal 0 1) ∧
      (∀ᵐ x ∂law α θ hα₀.le hα₁ hθ,
        limsup (fun n : ℕ ↦ (((((x n).parts.count r : ℝ) - centering α θ r x n) /
          √(2 * (n : ℝ) ^ α * Real.log (Real.log n)) : ℝ) : EReal)) atTop =
            ((√(blockFreq α r * diversity α x) : ℝ) : EReal) ∧
        liminf (fun n : ℕ ↦ (((((x n).parts.count r : ℝ) - centering α θ r x n) /
          √(2 * (n : ℝ) ^ α * Real.log (Real.log n)) : ℝ) : EReal)) atTop =
            -((√(blockFreq α r * diversity α x) : ℝ) : EReal)) := by
  refine ⟨conv_S hα₀ hα₁ hθ, moments hα₀ hα₁ hθ, partK_clt hα₀ hα₁ hθ, partK_lil hα₀ hα₁ hθ,
    fun r hr ↦ ⟨count_all hα₀ hα₁ hθ hr, partR_clt hα₀ hα₁ hθ hr, partR_lil hα₀ hα₁ hθ hr⟩⟩

end WantedExt.Probability.EwensPitmanWanted
