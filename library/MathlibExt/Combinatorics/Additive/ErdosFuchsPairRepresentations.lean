/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import MathlibExt.Combinatorics.Additive.RepresentationCount
import Mathlib.Algebra.Group.Indicator
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.DiscreteConvolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The bounded-error Erdős–Fuchs theorem

The cumulative number of ordered representations by a set of natural numbers cannot be
`c * N` with uniformly bounded error for any `c > 0`. We use the generating function of the
indicator and Parseval on the circle. A finite geometric window supplies a lower bound from
its nonnegative integer coefficients; a second window controls the normalized geometric
kernel by Cauchy–Schwarz. The argument covers sets containing zero. The same window estimates
also give a bounded-error obstruction for the cube of an indicator series.

See P. Erdős and W. H. J. Fuchs, [*On a problem of additive number theory*](
https://users.renyi.hu/~p_erdos/1956-07.pdf), J. London Math. Soc. 31 (1956), 67–73, Theorem 1,
interpretation (I). This formalization proves the bounded-error consequence, not the paper's
stronger error estimate.

Source: T. F. Bloom, Erdős Problems, Problem #763, https://www.erdosproblems.com/763 (status
DISPROVED). UnsolvedMath record UM-30007021 (`EP-763`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

`1_A ∗ 1_A (n)` is the convolution, the number of ordered pairs `(a, b) ∈ A × A` with `a + b = n`,
`MathlibExt`'s `AdditiveCombinatorics.orderedRepresentationCount`; `A` may contain `0`. `c N + O(1)`
is a uniform bound `|∑_{n ≤ N} 1_A ∗ 1_A (n) - c N| ≤ C` for all `N` (equivalent to an eventual
bound, the sum being finite for each `N`). Compared with the formal-conjectures statement
`ErdosProblems/763.lean` (equivalent; no code imported).
-/

namespace MathlibExt.NumberTheory.ErdosFuchsPairRepresentationsErdosProblem763Wanted

noncomputable section

open Finset
open AdditiveCombinatorics (orderedRepresentationCount)

namespace EFDisk


/-- The generating series of a sequence at a point in the disk. -/
private def series (u : ℕ → ℂ) (z : ℂ) : ℂ := ∑' n, u n * z ^ n

/-- The length-`m` geometric polynomial. -/
private def window (m : ℕ) (z : ℂ) : ℂ := ∑ i ∈ range m, z ^ i

/-- The natural-valued convolution of the two membership indicators. -/
private abbrev pairCount (A B : Set ℕ) : ℕ → ℕ :=
  DiscreteConvolution.addRingConvolution (A.indicator (1 : ℕ → ℕ)) (B.indicator (1 : ℕ → ℕ))

private def indicatorCoeff (A : Set ℕ) (n : ℕ) : ℂ := (A.indicator (1 : ℕ → ℂ)) n

private lemma norm_indicatorCoeff_le (A : Set ℕ) (n : ℕ) : ‖indicatorCoeff A n‖ ≤ 1 := by
  classical
  by_cases ha : n ∈ A
  · simp [indicatorCoeff, ha]
  · simp [indicatorCoeff, ha]

private lemma summable_weighted {u : ℕ → ℂ} {z : ℂ} {C : ℝ} (hz : ‖z‖ < 1)
    (hu : ∀ n, ‖u n‖ ≤ C) : Summable (fun n ↦ ‖u n * z ^ n‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left C)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (hu n) (pow_nonneg (norm_nonneg z) n)

private lemma summable_indicator (A : Set ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n ↦ ‖indicatorCoeff A n * z ^ n‖) :=
  summable_weighted hz (norm_indicatorCoeff_le A)

private lemma series_window (m : ℕ) (z : ℂ) :
    series (indicatorCoeff (Set.Iio m)) z = window m z := by
  classical
  unfold series window
  rw [tsum_eq_sum (s := range m)]
  · exact sum_congr rfl fun i hi ↦ by
      have hm := mem_range.mp hi
      simp [indicatorCoeff, Set.mem_Iio.mpr hm]
  · intro i hi
    have hm : ¬ i < m := fun h ↦ hi (mem_range.mpr h)
    simp [indicatorCoeff, hm]

private lemma sum_pairCoeff (A B : Set ℕ) (n : ℕ) :
    ∑ p ∈ antidiagonal n, indicatorCoeff A p.1 * indicatorCoeff B p.2 =
      (pairCount A B n : ℂ) := by
  classical
  rw [pairCount, DiscreteConvolution.addRingConvolution_eq_sum_antidiagonal]
  push_cast
  apply sum_congr rfl
  intro p _
  by_cases ha : p.1 ∈ A <;> by_cases hb : p.2 ∈ B <;> simp [indicatorCoeff, ha, hb]

/-- The `n`-th Cauchy-product coefficient of the indicator series of `A` and `B` at `z` is
`pairCount A B n * z ^ n`. -/
private lemma sum_antidiagonal_indicator_mul_pow (A B : Set ℕ) (z : ℂ) (n : ℕ) :
    ∑ p ∈ antidiagonal n, indicatorCoeff A p.1 * z ^ p.1 * (indicatorCoeff B p.2 * z ^ p.2) =
      (pairCount A B n : ℂ) * z ^ n := by
  rw [← sum_pairCoeff A B n, sum_mul]
  apply sum_congr rfl
  intro p hp
  simp only [← mem_antidiagonal.mp hp, pow_add]
  ring

private lemma series_mul_indicator (A B : Set ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    series (indicatorCoeff A) z * series (indicatorCoeff B) z =
      series (fun n ↦ (pairCount A B n : ℂ)) z := by
  unfold series
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (summable_indicator A hz) (summable_indicator B hz)]
  exact tsum_congr (sum_antidiagonal_indicator_mul_pow A B z)

private lemma summable_pair_series (A B : Set ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n ↦ ‖(pairCount A B n : ℂ) * z ^ n‖) := by
  have hs := summable_norm_sum_mul_antidiagonal_of_summable_norm
    (summable_indicator A hz) (summable_indicator B hz)
  exact hs.congr fun n ↦ congrArg norm (sum_antidiagonal_indicator_mul_pow A B z n)

private lemma pairCount_self (A : Set ℕ) (n : ℕ) :
    pairCount A A n = orderedRepresentationCount A n := by
  classical
  rw [pairCount, DiscreteConvolution.addRingConvolution_eq_sum_antidiagonal]
  unfold orderedRepresentationCount
  rw [card_filter]
  apply sum_congr rfl
  intro p _
  by_cases ha : p.1 ∈ A <;> by_cases hb : p.2 ∈ A <;> simp [ha, hb]

private lemma series_succ {u : ℕ → ℂ} {z : ℂ} (hu : Summable (fun n ↦ u n * z ^ n)) :
    series u z = u 0 + z * series (fun n ↦ u (n + 1)) z := by
  unfold series
  rw [hu.tsum_eq_zero_add, pow_zero, mul_one, ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro n
  rw [pow_succ]
  ring

private lemma series_geom {z : ℂ} (hz : ‖z‖ < 1) : series (fun _ ↦ 1) z = (1 - z)⁻¹ := by
  simp only [series, one_mul, tsum_geometric_of_norm_lt_one hz]

/-- Dissolving the bounded prefix error into the first difference gives the generating identity;
this formulation makes the constant term explicit. -/
private lemma prefix_series_identity (count : ℕ → ℕ) {c C : ℝ}
    (h : ∀ n : ℕ, |(∑ j ∈ range (n + 1), (count j : ℝ)) - c * n| ≤ C)
    {z : ℂ} (hz : ‖z‖ < 1) :
    let error := fun n : ℕ ↦ (∑ j ∈ range (n + 1), (count j : ℝ)) - c * n
    series (fun n ↦ (count n : ℂ)) z = (c : ℂ) * z * (1 - z)⁻¹ +
      (1 - z) * series (fun n ↦ (error n : ℂ)) z := by
  dsimp only
  let e : ℕ → ℂ := fun n ↦ (((∑ j ∈ range (n + 1), (count j : ℝ)) - c * n : ℝ) : ℂ)
  let q : ℕ → ℂ := fun n ↦ (count n : ℂ)
  change series q z = (c : ℂ) * z * (1 - z)⁻¹ + (1 - z) * series e z
  have h0 : q 0 = e 0 := by simp [q, e]
  have hs (n : ℕ) : q (n + 1) = (c : ℂ) + e (n + 1) - e n := by
    push_cast [q, e, Finset.sum_range_succ]
    ring
  have he : ∀ n, ‖e n‖ ≤ C := by
    intro n
    simpa only [e, Complex.norm_real, Real.norm_eq_abs] using h n
  have hC : 0 ≤ C := (norm_nonneg _).trans (he 0)
  have hqBound (n : ℕ) : ‖q n‖ ≤ ‖(c : ℂ)‖ + 2 * C := by
    cases n with
    | zero => rw [h0]; linarith only [he 0, hC, norm_nonneg (c : ℂ)]
    | succ n =>
      rw [hs]
      linarith only [norm_sub_le ((c : ℂ) + e (n + 1)) (e n),
        norm_add_le (c : ℂ) (e (n + 1)), he (n + 1), he n]
  have he' : Summable (fun n ↦ e n * z ^ n) := Summable.of_norm (summable_weighted hz he)
  have he1 : Summable (fun n ↦ e (n + 1) * z ^ n) :=
    Summable.of_norm (summable_weighted hz (fun n ↦ he _))
  have hq : Summable (fun n ↦ q n * z ^ n) := Summable.of_norm (summable_weighted hz hqBound)
  have hg : Summable (fun n : ℕ ↦ (c : ℂ) * z ^ n) :=
    (summable_geometric_of_norm_lt_one hz).mul_left _
  have htail : series (fun n ↦ q (n + 1)) z =
      (c : ℂ) * (1 - z)⁻¹ + series (fun n ↦ e (n + 1)) z - series e z := by
    simp only [series, hs, sub_mul, add_mul]
    rw [Summable.tsum_sub (hg.add he1) he', Summable.tsum_add hg he1, tsum_mul_left,
      tsum_geometric_of_norm_lt_one hz]
  rw [series_succ hq, h0, htail, series_succ he']
  ring

private lemma generating_identity (A : Set ℕ) {c C : ℝ}
    (h : ∀ n : ℕ,
      |(∑ j ∈ range (n + 1), (orderedRepresentationCount A j : ℝ)) - c * n| ≤ C)
    {z : ℂ} (hz : ‖z‖ < 1) :
    let error := fun n : ℕ ↦
      (∑ j ∈ range (n + 1), (orderedRepresentationCount A j : ℝ)) - c * n
    (series (indicatorCoeff A) z) ^ 2 = (c : ℂ) * z * (1 - z)⁻¹ +
      (1 - z) * series (fun n ↦ (error n : ℂ)) z := by
  dsimp only
  rw [pow_two, series_mul_indicator A A hz]
  simp_rw [pairCount_self A]
  exact prefix_series_identity _ h hz

end EFDisk

open Filter Finset
open scoped Topology

namespace EFParameters

/-- Choose a fixed length for each polynomial window before taking a radius near one. -/
private theorem choose_windows {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) :
    ∃ m k : ℕ, 0 < m ∧ 0 < k ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, δ < ε →
      c * (m : ℝ) ^ 2 * ((Real.sqrt (k : ℝ))⁻¹ + (k : ℝ) * δ)
        + 2 * C * Real.sqrt (m : ℝ) < (m : ℝ) * Real.sqrt c / 4 := by
  let s := Real.sqrt c
  have hs : 0 < s := Real.sqrt_pos.2 hc
  obtain ⟨M, hM⟩ := exists_nat_gt (32 * C / s)
  have hM' : 0 < (M : ℝ) := (div_nonneg (mul_nonneg (by norm_num) hC) hs.le).trans_lt hM
  let m := M ^ 2
  have hMn : 0 < M := by exact_mod_cast hM'
  have hm : 0 < m := pow_pos hMn 2
  have hmr : 0 < (m : ℝ) := by exact_mod_cast hm
  have hm2 : (m : ℝ) = (M : ℝ) ^ 2 := by simp [m]
  have hms : Real.sqrt (m : ℝ) = M := by rw [hm2, Real.sqrt_sq_eq_abs, abs_of_nonneg hM'.le]
  have hsmall₁ : 2 * C * Real.sqrt (m : ℝ) < (m : ℝ) * s / 16 := by
    rw [hms, hm2]
    have h := mul_lt_mul_of_pos_left ((div_lt_iff₀ hs).mp hM) hM'
    nlinarith only [h]
  obtain ⟨K, hK⟩ := exists_nat_gt (16 * c * (m : ℝ) / s)
  have hK' : 0 < (K : ℝ) := (div_nonneg (by positivity) hs.le).trans_lt hK
  let k := K ^ 2
  have hKn : 0 < K := by exact_mod_cast hK'
  have hk : 0 < k := pow_pos hKn 2
  have hkr : 0 < (k : ℝ) := by exact_mod_cast hk
  have hks : Real.sqrt (k : ℝ) = K := by
    rw [show (k : ℝ) = (K : ℝ) ^ 2 by simp [k], Real.sqrt_sq_eq_abs, abs_of_nonneg hK'.le]
  have hsmall₂ : c * (m : ℝ) ^ 2 * (Real.sqrt (k : ℝ))⁻¹ < (m : ℝ) * s / 16 := by
    rw [hks, ← div_eq_mul_inv, div_lt_iff₀ hK']
    have h := mul_lt_mul_of_pos_left ((div_lt_iff₀ hs).mp hK) hmr
    nlinarith only [h]
  refine ⟨m, k, hm, hk, s / (16 * c * m * k), by positivity, ?_⟩
  intro δ hδ
  have hsmall₃ : c * (m : ℝ) ^ 2 * ((k : ℝ) * δ) < (m : ℝ) * s / 16 := by
    have hp : (0 : ℝ) < 16 * c * m * k := by positivity
    have h := mul_lt_mul_of_pos_left ((lt_div_iff₀ hp).mp hδ) hmr
    nlinarith only [h]
  rw [mul_add]
  linarith only [hsmall₁, hsmall₂, hsmall₃, mul_pos hmr hs]

/-- Pick a real radius below one satisfying all the fixed-window smallness conditions. -/
private theorem choose_radius {c C ε : ℝ} {m : ℕ}
    (hc : 0 < c) (hε : 0 < ε) (hm : 0 < m) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ 1 / 2 ≤ r ^ 2 ∧ C * (1 - r ^ 2) ≤ c / 4 ∧
      Real.sqrt (1 - r ^ 2) < ε ∧ (m : ℝ) / 2 ≤ ∑ i ∈ range m, (r ^ 2) ^ i := by
  let s : ℝ → ℝ := fun r ↦ ∑ i ∈ range m, (r ^ 2) ^ i
  have hs : Continuous s := by dsimp [s]; fun_prop
  have hmc : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : ∀ᶠ r : ℝ in 𝓝 (1 : ℝ), (1 : ℝ) / 2 < r ^ 2 := by
    exact ContinuousAt.eventually_lt continuous_const.continuousAt
      (continuous_pow 2).continuousAt (by norm_num)
  have h2 : ∀ᶠ r : ℝ in 𝓝 (1 : ℝ), C * (1 - r ^ 2) < c / 4 := by
    have h : Continuous (fun r : ℝ ↦ C * (1 - r ^ 2)) := by fun_prop
    exact ContinuousAt.eventually_lt h.continuousAt continuous_const.continuousAt
      (by simpa using hc)
  have h3 : ∀ᶠ r : ℝ in 𝓝 (1 : ℝ), Real.sqrt (1 - r ^ 2) < ε := by
    have h : Continuous (fun r : ℝ ↦ Real.sqrt (1 - r ^ 2)) := by fun_prop
    exact ContinuousAt.eventually_lt h.continuousAt continuous_const.continuousAt
      (by simpa using hε)
  have h4 : ∀ᶠ r : ℝ in 𝓝 (1 : ℝ), (m : ℝ) / 2 < s r := by
    exact ContinuousAt.eventually_lt continuous_const.continuousAt hs.continuousAt
      (by dsimp [s]; simpa using (show (m : ℝ) / 2 < m by linarith))
  have h5 : ∀ᶠ r : ℝ in 𝓝 (1 : ℝ), 0 < r := by
    exact ContinuousAt.eventually_lt continuous_const.continuousAt continuous_id.continuousAt
      (by norm_num)
  have hAll : ∀ᶠ r : ℝ in 𝓝 (1 : ℝ),
      (1 : ℝ) / 2 < r ^ 2 ∧ C * (1 - r ^ 2) < c / 4 ∧ Real.sqrt (1 - r ^ 2) < ε ∧
       (m : ℝ) / 2 < s r ∧ 0 < r := by
    filter_upwards [h1, h2, h3, h4, h5] with r a b d e f
    exact ⟨a, b, d, e, f⟩
  obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.mp hAll
  let d := η / 2
  let r := 1 - d
  have hd : 0 < d := by dsimp [d]; positivity
  have hr : r < 1 := by dsimp [r]; linarith
  have hmemb : dist r 1 < η := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hr.le)]
    dsimp [r, d]
    linarith
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hη' hmemb
  exact ⟨r, h₅, hr, h₁.le, h₂.le, h₃, h₄.le⟩

end EFParameters

open Finset MeasureTheory

namespace EFBounds


variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ]

private lemma integral_mul_le_of_sq_le (f g : C(X, ℝ)) {U V : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hf : (∫ t, (f t) ^ 2 ∂μ) ≤ U ^ 2)
    (hg : (∫ t, (g t) ^ 2 ∂μ) ≤ V ^ 2) : (∫ t, f t * g t ∂μ) ≤ U * V := by
  let v : C(X, ℝ) → Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ
  have hsq (a : C(X, ℝ)) : ‖v a‖ ^ 2 = ∫ t, (a t) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, ContinuousMap.inner_toLp]
    simp [pow_two]
  have hu : ‖v f‖ ≤ U := by
    have h := Real.sqrt_le_sqrt hf
    rw [← hsq f, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hU] at h
    exact h
  have hv : ‖v g‖ ≤ V := by
    have h := Real.sqrt_le_sqrt hg
    rw [← hsq g, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hV] at h
    exact h
  calc
    (∫ t, f t * g t ∂μ) = inner ℝ (v g) (v f) := by
      rw [ContinuousMap.inner_toLp]; simp
    _ ≤ ‖v g‖ * ‖v f‖ := real_inner_le_norm _ _
    _ ≤ V * U := mul_le_mul hv hu (norm_nonneg _) hV
    _ = U * V := mul_comm _ _

/-- A geometric-window bound for the integral of the absolute kernel. -/
private lemma normalized_kernel_bound (P G : C(X, ℂ)) {k δ : ℝ}
    (hk : 0 < k) (hd : 0 < δ)
    (hp : (∫ t, ‖P t‖ ^ 2 ∂μ) ≤ k)
    (hg : (∫ t, ‖G t‖ ^ 2 ∂μ) ≤ (δ⁻¹) ^ 2)
    (h : ∀ t, k * ‖G t‖ ≤ ‖P t‖ * ‖G t‖ + k ^ 2) :
    δ * (∫ t, ‖G t‖ ∂μ) ≤ (Real.sqrt k)⁻¹ + k * δ := by
  let a : C(X, ℝ) := ⟨fun t ↦ ‖P t‖, P.continuous.norm⟩
  let b : C(X, ℝ) := ⟨fun t ↦ ‖G t‖, G.continuous.norm⟩
  have hCS : (∫ t, ‖P t‖ * ‖G t‖ ∂μ) ≤ Real.sqrt k * δ⁻¹ := by
    apply integral_mul_le_of_sq_le (μ := μ) a b (Real.sqrt_nonneg _) (inv_nonneg.mpr hd.le)
    · change (∫ t, ‖P t‖ ^ 2 ∂μ) ≤ (Real.sqrt k) ^ 2
      rwa [Real.sq_sqrt hk.le]
    · exact hg
  have hpG : Integrable (fun t ↦ ‖P t‖ * ‖G t‖) μ :=
    (P.continuous.norm.mul G.continuous.norm).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi : (∫ t, k * ‖G t‖ ∂μ) ≤ ∫ t, ‖P t‖ * ‖G t‖ + k ^ 2 ∂μ := by
    refine integral_mono ?_ (hpG.add (integrable_const _)) h
    exact (continuous_const.mul G.continuous.norm).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [integral_const_mul, integral_add hpG (integrable_const _), integral_const] at hi
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hi
  have h1 : k * (∫ t, ‖G t‖ ∂μ) ≤ Real.sqrt k * δ⁻¹ + k ^ 2 :=
    hi.trans (add_le_add hCS le_rfl)
  have hδ : δ * (Real.sqrt k * δ⁻¹) = Real.sqrt k := by
    calc
      _ = Real.sqrt k * (δ * δ⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hd.ne', mul_one]
  have h2 := mul_le_mul_of_nonneg_left h1 hd.le
  rw [mul_add, hδ] at h2
  have h3 : k * (Real.sqrt k)⁻¹ = Real.sqrt k := calc
    _ = (Real.sqrt k) ^ 2 * (Real.sqrt k)⁻¹ :=
      congrArg (fun x : ℝ ↦ x * (Real.sqrt k)⁻¹) (Real.sq_sqrt hk.le).symm
    _ = _ := by rw [pow_two, mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 hk).ne', mul_one]
  apply (mul_le_mul_iff_of_pos_left hk).mp
  rw [mul_add, h3]
  calc
    k * (δ * (∫ t, ‖G t‖ ∂μ)) = δ * (k * (∫ t, ‖G t‖ ∂μ)) := by ring
    _ ≤ Real.sqrt k + δ * k ^ 2 := h2
    _ = _ := by ring

/-- Integrating the generating identity against a squared window. -/
private lemma window_upper (F P G E : C(X, ℂ)) (k : ℕ) {m c C δ : ℝ}
    (hm : 0 ≤ m) (hC : 0 ≤ C) (hd : 0 < δ)
    (hp : (∫ t, ‖P t‖ ^ 2 ∂μ) ≤ m)
    (he : (∫ t, ‖E t‖ ^ 2 ∂μ) ≤ (C * δ⁻¹) ^ 2)
    (h : ∀ t, ‖F t‖ ^ k * ‖P t‖ ^ 2 ≤ c * m ^ 2 * ‖G t‖ + 2 * (‖P t‖ * ‖E t‖)) :
    δ * (∫ t, ‖F t‖ ^ k * ‖P t‖ ^ 2 ∂μ) ≤
      c * m ^ 2 * (δ * (∫ t, ‖G t‖ ∂μ)) + 2 * C * Real.sqrt m := by
  let a : C(X, ℝ) := ⟨fun t ↦ ‖P t‖, P.continuous.norm⟩
  let b : C(X, ℝ) := ⟨fun t ↦ ‖E t‖, E.continuous.norm⟩
  have hCS : (∫ t, ‖P t‖ * ‖E t‖ ∂μ) ≤ Real.sqrt m * (C * δ⁻¹) := by
    apply integral_mul_le_of_sq_le (μ := μ) a b (Real.sqrt_nonneg _)
      (mul_nonneg hC (inv_nonneg.mpr hd.le))
    · change (∫ t, ‖P t‖ ^ 2 ∂μ) ≤ (Real.sqrt m) ^ 2
      rwa [Real.sq_sqrt hm]
    · exact he
  have hG : Integrable (fun t ↦ c * m ^ 2 * ‖G t‖) μ :=
    (continuous_const.mul G.continuous.norm).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hPE : Integrable (fun t ↦ 2 * (‖P t‖ * ‖E t‖)) μ :=
    (continuous_const.mul (P.continuous.norm.mul E.continuous.norm)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hInt : (∫ t, ‖F t‖ ^ k * ‖P t‖ ^ 2 ∂μ) ≤
      ∫ t, c * m ^ 2 * ‖G t‖ + 2 * (‖P t‖ * ‖E t‖) ∂μ := by
    refine integral_mono ?_ (hG.add hPE) h
    exact ((F.continuous.norm.pow k).mul (P.continuous.norm.pow 2)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [integral_add hG hPE, integral_const_mul, integral_const_mul] at hInt
  have hprod : 2 * (∫ t, ‖P t‖ * ‖E t‖ ∂μ) ≤ 2 * (Real.sqrt m * (C * δ⁻¹)) :=
    mul_le_mul_of_nonneg_left hCS (by norm_num)
  have hle := hInt.trans (add_le_add (le_refl _) hprod)
  refine (mul_le_mul_of_nonneg_left hle hd.le).trans_eq ?_
  calc
    _ = c * m ^ 2 * (δ * (∫ t, ‖G t‖ ∂μ)) + (2 * C * Real.sqrt m) * (δ * δ⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hd.ne', mul_one]

/-- A quadratic integral bound with a squared window implies the corresponding cubic bound.
The pointwise inequality is the tangent inequality for `s ↦ s ^ (3 / 2)` at `s = a ^ 2`. -/
private lemma cube_window_lower (F P : C(X, ℂ)) {a : ℝ} (ha : 0 ≤ a)
    (h : a ^ 2 * (∫ t, ‖P t‖ ^ 2 ∂μ) ≤ ∫ t, ‖F t * P t‖ ^ 2 ∂μ) :
    a ^ 3 * (∫ t, ‖P t‖ ^ 2 ∂μ) ≤ ∫ t, ‖F t‖ ^ 3 * ‖P t‖ ^ 2 ∂μ := by
  have hpoint (t : X) :
      (3 * a / 2) * ‖F t * P t‖ ^ 2 - (a ^ 3 / 2) * ‖P t‖ ^ 2 ≤ ‖F t‖ ^ 3 * ‖P t‖ ^ 2 := by
    rw [norm_mul, mul_pow]
    have h₀ : 0 ≤ (‖F t‖ - a) ^ 2 * (‖F t‖ + a / 2) := by positivity
    nlinarith only [mul_nonneg h₀ (sq_nonneg ‖P t‖)]
  have hF : Integrable (fun t ↦ ‖F t * P t‖ ^ 2) μ :=
    ((F.continuous.mul P.continuous).norm.pow 2).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hP : Integrable (fun t ↦ ‖P t‖ ^ 2) μ :=
    (P.continuous.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hCube : Integrable (fun t ↦ ‖F t‖ ^ 3 * ‖P t‖ ^ 2) μ :=
    ((F.continuous.norm.pow 3).mul (P.continuous.norm.pow 2)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hIntegral : (∫ t, (3 * a / 2) * ‖F t * P t‖ ^ 2 - (a ^ 3 / 2) * ‖P t‖ ^ 2 ∂μ) ≤
      ∫ t, ‖F t‖ ^ 3 * ‖P t‖ ^ 2 ∂μ :=
    integral_mono ((hF.const_mul _).sub (hP.const_mul _)) hCube hpoint
  rw [integral_sub (hF.const_mul _) (hP.const_mul _), integral_const_mul, integral_const_mul]
    at hIntegral
  have hScale := mul_le_mul_of_nonneg_left h (show 0 ≤ 3 * a / 2 by positivity)
  nlinarith only [hIntegral, hScale]

end EFBounds

open AddCircle ContinuousMap MeasureTheory


section

private theorem circleFourier_pow (n : ℕ) (x : AddCircle (1 : ℝ)) :
    AddCircle.fourier (n : ℤ) x = (AddCircle.fourier 1 x) ^ n := by
  induction n with
  | zero => rw [Nat.cast_zero, AddCircle.fourier_zero, pow_zero]
  | succ n ih => rw [Nat.cast_succ, AddCircle.fourier_add, ih, pow_succ]

private theorem circleFourier_norm (k : ℤ) (x : AddCircle (1 : ℝ)) :
    ‖AddCircle.fourier k x‖ = 1 :=
  Circle.norm_coe _

private def circleCoeff (u : ℕ → ℂ) : ℤ → ℂ
  | .ofNat n => u n
  | .negSucc _ => 0

/-- Reindex a series supported on the nonnegative integers by natural numbers. -/
private theorem circleHasSum_natCast_iff {A : Type*} [AddCommMonoid A] [TopologicalSpace A]
    {f : ℤ → A} {a : A} (hneg : ∀ n, f (.negSucc n) = 0) :
    HasSum (fun n : ℕ => f (n : ℤ)) a ↔ HasSum f a := by
  have hinj : Function.Injective (Int.ofNat : ℕ → ℤ) := by
    intro m n h
    exact Int.ofNat.inj h
  refine hinj.hasSum_iff ?_
  intro k hk
  cases k with
  | ofNat n => exact (hk ⟨n, rfl⟩).elim
  | negSucc n => exact hneg n

/-- The Fourier series, formed in the space of continuous maps with the sup norm. -/
private def circleSeries (u : ℕ → ℂ) : C(AddCircle (1 : ℝ), ℂ) :=
  ∑' n : ℕ, u n • AddCircle.fourier (T := (1 : ℝ)) (n : ℤ)

private theorem circleSeries_hasSum {u : ℕ → ℂ} (hu : Summable (fun n => ‖u n‖)) :
    HasSum (fun n : ℕ => u n • (AddCircle.fourier (T := (1 : ℝ)) (n : ℤ))) (circleSeries u) := by
  apply Summable.hasSum
  refine Summable.of_norm ?_
  simpa only [norm_smul, AddCircle.fourier_norm, mul_one] using hu

private theorem circleSeries_hasSum_apply {u : ℕ → ℂ} (hu : Summable (fun n => ‖u n‖))
    (x : AddCircle (1 : ℝ)) :
    HasSum (fun n : ℕ => u n * AddCircle.fourier (n : ℤ) x) (circleSeries u x) := by
  have h := (ContinuousMap.evalCLM ℂ x).hasSum (circleSeries_hasSum hu)
  change HasSum (fun n : ℕ => (u n • (AddCircle.fourier (T := (1 : ℝ)) (n : ℤ))) x)
    (circleSeries u x) at h
  simpa only [ContinuousMap.smul_apply, smul_eq_mul] using h

private theorem circleSeries_apply {u : ℕ → ℂ} (hu : Summable (fun n => ‖u n‖))
    (x : AddCircle (1 : ℝ)) : circleSeries u x = ∑' n : ℕ, u n * AddCircle.fourier (n : ℤ) x :=
  (circleSeries_hasSum_apply hu x).tsum_eq.symm

private theorem circleSeries_fourierCoeff {u : ℕ → ℂ} (hu : Summable (fun n => ‖u n‖)) :
    AddCircle.fourierCoeff (circleSeries u : AddCircle (1 : ℝ) → ℂ) = circleCoeff u := by
  apply AddCircle.fourierCoeff_eq_of_hasSum_of_summable_norm
  · intro x
    refine (circleHasSum_natCast_iff (f := fun k => AddCircle.fourier k x • circleCoeff u k)
      (fun n => by simp only [circleCoeff, smul_zero])).mp ?_
    exact (circleSeries_hasSum_apply hu x).congr_fun fun n => by
      change AddCircle.fourier (n : ℤ) x • u n = u n * AddCircle.fourier (n : ℤ) x
      rw [smul_eq_mul, mul_comm]
  · have hNat : HasSum (fun n : ℕ ↦ ‖u n‖) (∑' n : ℕ, ‖u n‖) := hu.hasSum
    exact ((circleHasSum_natCast_iff (f := fun k => ‖circleCoeff u k‖)
      (fun n => by simp only [circleCoeff, norm_zero])).mp hNat).summable

private theorem circleSeries_hasSum_sq {u : ℕ → ℂ} (hu : Summable (fun n => ‖u n‖)) :
    HasSum (fun n : ℕ => ‖u n‖ ^ 2)
      (∫ x : AddCircle (1 : ℝ), ‖circleSeries u x‖ ^ 2 ∂haarAddCircle) := by
  let g : Lp ℂ 2 (haarAddCircle (T := (1 : ℝ))) :=
    ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ (circleSeries u)
  have hg : (g : AddCircle (1 : ℝ) → ℂ) =ᵐ[haarAddCircle]
      (circleSeries u : AddCircle (1 : ℝ) → ℂ) :=
    ContinuousMap.coeFn_toLp (p := 2) haarAddCircle (circleSeries u)
  have hcoeff : AddCircle.fourierCoeff (g : AddCircle (1 : ℝ) → ℂ) = circleCoeff u :=
    (AddCircle.fourierCoeff_congr_ae hg).trans (circleSeries_fourierCoeff hu)
  have hi : (∫ x : AddCircle (1 : ℝ), ‖g x‖ ^ 2 ∂haarAddCircle) =
      ∫ x : AddCircle (1 : ℝ), ‖circleSeries u x‖ ^ 2 ∂haarAddCircle := by
    apply integral_congr_ae
    filter_upwards [hg] with x hx
    rw [hx]
  have hLp := AddCircle.hasSum_sq_fourierCoeff g
  rw [hcoeff, hi] at hLp
  exact (circleHasSum_natCast_iff (f := fun k => ‖circleCoeff u k‖ ^ 2)
    (fun n => by simp only [circleCoeff, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)])).mpr hLp

private theorem circleSeries_parseval {u : ℕ → ℂ} (hu : Summable (fun n => ‖u n‖)) :
    (∫ x : AddCircle (1 : ℝ), ‖circleSeries u x‖ ^ 2 ∂haarAddCircle) = ∑' n : ℕ, ‖u n‖ ^ 2 :=
  (circleSeries_hasSum_sq hu).tsum_eq.symm

end

section EFOnCircle

open EFDisk EFBounds
open AddCircle MeasureTheory

local notation "𝕋₁" => AddCircle (1 : ℝ)
local notation "μ₁" => AddCircle.haarAddCircle (T := (1 : ℝ))

private def radiusPoint (r : ℝ) (t : 𝕋₁) : ℂ := (r : ℂ) * AddCircle.fourier 1 t

private lemma norm_radiusPoint {r : ℝ} (hr : 0 ≤ r) (t : 𝕋₁) : ‖radiusPoint r t‖ = r := by
  rw [radiusPoint, norm_mul, circleFourier_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hr]

private def radial (u : ℕ → ℂ) (r : ℝ) : C(𝕋₁, ℂ) :=
  circleSeries (fun n ↦ u n * (r : ℂ) ^ n)

private lemma radial_eval {u : ℕ → ℂ} {r : ℝ}
    (h : Summable (fun n ↦ ‖u n * (r : ℂ) ^ n‖)) (t : 𝕋₁) :
    radial u r t = series u (radiusPoint r t) := by
  rw [radial, circleSeries_apply h, series]
  apply tsum_congr
  intro n
  simp only [radiusPoint, mul_pow, circleFourier_pow, mul_assoc]

private lemma radial_norm_sq (a : ℂ) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    ‖a * (r : ℂ) ^ n‖ ^ 2 = ‖a‖ ^ 2 * (r ^ 2) ^ n := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, mul_pow,
    ← pow_mul, Nat.mul_comm n 2, pow_mul]

private lemma real_radius_norm_lt {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) : ‖(r : ℂ)‖ < 1 := by
  rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]

/-- Parseval for a radial series: if `0 ≤ r` and `∑ ‖u n * r ^ n‖` converges, then the terms
`‖u n‖ ^ 2 * (r ^ 2) ^ n` sum to the square integral of `radial u r` over the circle. -/
private lemma radial_hasSum_sq {u : ℕ → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : Summable (fun n ↦ ‖u n * (r : ℂ) ^ n‖)) :
    HasSum (fun n ↦ ‖u n‖ ^ 2 * (r ^ 2) ^ n) (∫ t, ‖radial u r t‖ ^ 2 ∂μ₁) := by
  rw [radial]
  simpa only [radial_norm_sq _ hr] using circleSeries_hasSum_sq h

private lemma radial_square_le {u : ℕ → ℂ} {r M : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (hu : ∀ n, ‖u n‖ ≤ M) :
    (∫ t, ‖radial u r t‖ ^ 2 ∂μ₁) ≤ M ^ 2 * (1 - r ^ 2)⁻¹ := by
  have hsq := radial_hasSum_sq hr (summable_weighted (real_radius_norm_lt hr hr1) hu)
  have hr2 : r ^ 2 < 1 := by nlinarith only [mul_lt_mul_of_pos_left hr1 (by linarith : 0 < r + 1)]
  refine hasSum_le (fun n ↦ ?_) hsq
    ((hasSum_geometric_of_lt_one (sq_nonneg r) hr2).mul_left (M ^ 2))
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hu n) 2) (by positivity)

private lemma radial_window_eval {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (m : ℕ) (t : 𝕋₁) :
    radial (indicatorCoeff (Set.Iio m)) r t = window m (radiusPoint r t) := by
  rw [radial_eval (summable_indicator _ (real_radius_norm_lt hr hr1)), series_window]

private lemma radial_window_square {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    (∫ t, ‖radial (indicatorCoeff (Set.Iio m)) r t‖ ^ 2 ∂μ₁) = ∑ i ∈ range m, (r ^ 2) ^ i := by
  have h := radial_hasSum_sq hr (summable_indicator (Set.Iio m) (real_radius_norm_lt hr hr1))
  rw [← h.tsum_eq]
  classical
  rw [tsum_eq_sum (s := range m)]
  · apply sum_congr rfl
    intro n hn
    have hi : n ∈ Set.Iio m := mem_range.mp hn
    simp [indicatorCoeff, hi]
  · intro n hn
    have hi : n ∉ Set.Iio m := fun h ↦ hn (mem_range.mpr h)
    simp [indicatorCoeff, hi]

private lemma radial_window_square_le {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    (∫ t, ‖radial (indicatorCoeff (Set.Iio m)) r t‖ ^ 2 ∂μ₁) ≤ (m : ℝ) := by
  rw [radial_window_square hr hr1 m]
  calc
    _ ≤ ∑ _ ∈ range m, (1 : ℝ) := sum_le_sum (fun n _ ↦
      pow_le_one₀ (sq_nonneg r) (pow_le_one₀ hr hr1.le) (n := n))
    _ = _ := by simp

private lemma window_norm_le {z : ℂ} (hz : ‖z‖ ≤ 1) (m : ℕ) : ‖window m z‖ ≤ (m : ℝ) := by
  unfold window
  calc
    _ ≤ ∑ j ∈ range m, ‖z ^ j‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ range m, (1 : ℝ) := sum_le_sum (fun j _ ↦ by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz)
    _ = _ := by simp

private lemma window_telescopes (z : ℂ) (m : ℕ) : (1 - z) * window m z = 1 - z ^ m := by
  simpa only [window] using mul_neg_geom_sum z m

private lemma window_norm_mul_sub {z : ℂ} (hz : ‖z‖ ≤ 1) (m : ℕ) :
    ‖(1 - z) * window m z‖ ≤ 2 := by
  rw [window_telescopes]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_pow, show (2 : ℝ) = 1 + 1 by norm_num]
  exact add_le_add le_rfl (pow_le_one₀ (norm_nonneg _) hz)

private lemma window_kernel_identity {z : ℂ} (hz : 1 - z ≠ 0) (k : ℕ) :
    (k : ℂ) * (1 - z)⁻¹ = window k z * (1 - z)⁻¹ + ∑ j ∈ range k, window j z := by
  have hw : (1 - z) * (∑ j ∈ range k, window j z) = (k : ℂ) - window k z := by
    rw [mul_sum]
    simp only [window_telescopes, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
    rfl
  calc
    _ = (window k z + (1 - z) * ∑ j ∈ range k, window j z) * (1 - z)⁻¹ := by
      rw [hw]; ring
    _ = _ := by field_simp

private lemma window_kernel_pointwise {z : ℂ} (hz : ‖z‖ < 1) (k : ℕ) :
    (k : ℝ) * ‖(1 - z)⁻¹‖ ≤ ‖window k z‖ * ‖(1 - z)⁻¹‖ + (k : ℝ) ^ 2 := by
  have hn : 1 - z ≠ 0 := fun h ↦ by
    have he := sub_eq_zero.mp h
    rw [← he, norm_one] at hz
    exact (lt_irrefl _) hz
  have hsum : ‖∑ j ∈ range k, window j z‖ ≤ (k : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ j ∈ range k, ‖window j z‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ range k, (k : ℝ) := sum_le_sum (fun j hj ↦
        (window_norm_le hz.le j).trans (by exact_mod_cast (mem_range.mp hj).le))
      _ = _ := by simp [pow_two, nsmul_eq_mul]
  have h := congrArg norm (window_kernel_identity hn k)
  rw [norm_mul, Complex.norm_natCast] at h
  exact h.le.trans ((norm_add_le _ _).trans (by rw [norm_mul]; exact add_le_add le_rfl hsum))

private lemma radial_geom_eval {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (t : 𝕋₁) :
    radial (fun _ ↦ 1) r t = (1 - radiusPoint r t)⁻¹ := by
  have hz : ‖radiusPoint r t‖ < 1 := by rwa [norm_radiusPoint hr]
  rw [radial_eval (summable_weighted (real_radius_norm_lt hr hr1) (by simp : ∀ n : ℕ,
    ‖(1 : ℂ)‖ ≤ 1)), series_geom hz]

private lemma radial_kernel_bound {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) {k : ℕ} (hk : 0 < k) :
    let δ := Real.sqrt (1 - r ^ 2)
    δ * (∫ t, ‖radial (fun _ ↦ 1) r t‖ ∂μ₁) ≤ (Real.sqrt (k : ℝ))⁻¹ + (k : ℝ) * δ := by
  let δ := Real.sqrt (1 - r ^ 2)
  have hq : 0 < 1 - r ^ 2 := by nlinarith only [mul_pos (sub_pos.mpr hr1) (by linarith : 0 < 1 + r)]
  have hd : 0 < δ := Real.sqrt_pos.2 hq
  have hd' : (δ⁻¹) ^ 2 = (1 - r ^ 2)⁻¹ := by rw [inv_pow, Real.sq_sqrt hq.le]
  change δ * (∫ t, ‖radial (fun _ ↦ 1) r t‖ ∂μ₁) ≤ _
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  apply normalized_kernel_bound (μ := μ₁) (radial (indicatorCoeff (Set.Iio k)) r) _ hk' hd
  · exact radial_window_square_le hr hr1 k
  · rw [hd']; simpa only [one_pow, one_mul] using
      radial_square_le (u := fun _ ↦ 1) hr hr1 (by simp : ∀ _ : ℕ, ‖(1 : ℂ)‖ ≤ 1)
  · intro t
    rw [radial_window_eval hr hr1, radial_geom_eval hr hr1]
    exact window_kernel_pointwise (by rwa [norm_radiusPoint hr]) k

private lemma generating_window_pointwise {F G E P z : ℂ} {c : ℝ} {k : ℕ} (hc : 0 ≤ c)
    (hz : ‖z‖ ≤ 1) (m : ℕ) (hP : P = window m z)
    (hf : F ^ k = (c : ℂ) * z * G + (1 - z) * E) :
    ‖F‖ ^ k * ‖P‖ ^ 2 ≤ c * (m : ℝ) ^ 2 * ‖G‖ + 2 * (‖P‖ * ‖E‖) := by
  have hP' : ‖P‖ ≤ (m : ℝ) := hP ▸ window_norm_le hz m
  have hzP : ‖(1 - z) * P‖ ≤ 2 := hP ▸ window_norm_mul_sub hz m
  have hmain : ‖(c : ℂ) * z * G‖ * ‖P‖ ^ 2 ≤ c * (m : ℝ) ^ 2 * ‖G‖ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
    calc
      _ = ((c * ‖z‖) * ‖P‖ ^ 2) * ‖G‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hz hc)
          (pow_le_pow_left₀ (norm_nonneg _) hP' 2) (by positivity) hc) (norm_nonneg _)
  have herr : ‖(1 - z) * E‖ * ‖P‖ ^ 2 ≤ 2 * (‖P‖ * ‖E‖) := by
    calc
      _ = ‖(1 - z) * P‖ * (‖P‖ * ‖E‖) := by simp only [norm_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hzP (by positivity)
  calc
    _ = ‖F ^ k‖ * ‖P‖ ^ 2 := by rw [norm_pow]
    _ ≤ ‖(c : ℂ) * z * G‖ * ‖P‖ ^ 2 + ‖(1 - z) * E‖ * ‖P‖ ^ 2 := by
      rw [hf, ← add_mul]; exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)
    _ ≤ _ := add_le_add hmain herr

end EFOnCircle

section EFRefutation

open AddCircle MeasureTheory EFDisk EFBounds
open AdditiveCombinatorics (orderedRepresentationCount)

local notation "μ₁" => AddCircle.haarAddCircle (T := (1 : ℝ))

private def realDiskSum (u : ℕ → ℝ) (z : ℝ) : ℝ := ∑' n, u n * z ^ n

private lemma ofReal_realDiskSum (u : ℕ → ℝ) (z : ℝ) :
    (realDiskSum u z : ℂ) = series (fun n ↦ (u n : ℂ)) (z : ℂ) := by
  simp only [realDiskSum, series, Complex.ofReal_tsum, Complex.ofReal_mul, Complex.ofReal_pow]

private lemma cast_realIndicator (A : Set ℕ) (n : ℕ) :
    ((A.indicator (1 : ℕ → ℝ) n : ℝ) : ℂ) = indicatorCoeff A n := by
  classical
  by_cases h : n ∈ A <;> simp [indicatorCoeff, h]

private lemma cast_realWindow (m : ℕ) (q : ℝ) :
    ((∑ n ∈ range m, q ^ n : ℝ) : ℂ) = window m (q : ℂ) := by
  simp [window]

private lemma realDiskSum_norm_le {u : ℕ → ℝ} {q C : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hu : ∀ n, |u n| ≤ C) : |realDiskSum u q| ≤ C * (1 - q)⁻¹ := by
  have h (n) : ‖(u n : ℂ)‖ ≤ C := by simpa [Complex.norm_real, Real.norm_eq_abs] using hu n
  have hs := summable_weighted (real_radius_norm_lt hq0 hq1) h
  have hg := (summable_geometric_of_lt_one hq0 hq1).mul_left C
  have eq : |realDiskSum u q| = ‖series (fun n ↦ (u n : ℂ)) (q : ℂ)‖ := by
    rw [← ofReal_realDiskSum, Complex.norm_real, Real.norm_eq_abs]
  rw [eq, series, ← tsum_geometric_of_lt_one hq0 hq1, ← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun n ↦ ?_) hg)
  rw [norm_mul, norm_pow, Complex.norm_real q, Real.norm_eq_abs q, abs_of_nonneg hq0]
  exact mul_le_mul_of_nonneg_right (h n) (by positivity)

/-- The square integral of the windowed indicator series bounds its real value at `r²`.
This is where nonnegative integer coefficients give more than just the diagonal bound. -/
private lemma windowed_parseval_lower (A : Set ℕ) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    realDiskSum (A.indicator (1 : ℕ → ℝ)) (r ^ 2) * (∑ i ∈ range m, (r ^ 2) ^ i) ≤
      ∫ t, ‖radial (indicatorCoeff A) r t * radial (indicatorCoeff (Set.Iio m)) r t‖ ^ 2 ∂μ₁ := by
  let b : ℕ → ℕ := pairCount A (Set.Iio m)
  let u : ℕ → ℂ := fun n ↦ b n
  let q := r ^ 2
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := by
    dsimp [q]; nlinarith only [mul_pos (sub_pos.mpr hr1) (by linarith : 0 < 1 + r)]
  have hw := summable_pair_series A (Set.Iio m) (real_radius_norm_lt hr hr1)
  have hcont (t : AddCircle (1 : ℝ)) :
      radial (indicatorCoeff A) r t * radial (indicatorCoeff (Set.Iio m)) r t = radial u r t := by
    rw [radial_eval (summable_indicator _ (real_radius_norm_lt hr hr1)),
      radial_eval (summable_indicator _ (real_radius_norm_lt hr hr1)), radial_eval hw]
    exact series_mul_indicator A (Set.Iio m) (by rwa [norm_radiusPoint hr])
  have hb : realDiskSum (A.indicator (1 : ℕ → ℝ)) q * (∑ i ∈ range m, q ^ i) =
      ∑' n, (b n : ℝ) * q ^ n := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, ofReal_realDiskSum, cast_realWindow, ← series_window,
      show (fun n ↦ ((A.indicator (1 : ℕ → ℝ) n : ℝ) : ℂ)) = indicatorCoeff A from
        funext (cast_realIndicator A), series_mul_indicator A _ (real_radius_norm_lt hq hq1)]
    simp [series, b, Complex.ofReal_tsum]
  simp_rw [hcont]
  rw [hb]
  have hs : Summable (fun n ↦ (b n : ℝ) * q ^ n) := by
    simpa [u, b, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq] using
      summable_pair_series A (Set.Iio m) (real_radius_norm_lt hq hq1)
  refine hasSum_le (fun n ↦ ?_) hs.hasSum (radial_hasSum_sq hr hw)
  simp only [u, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  change (b n : ℝ) ≤ (b n : ℝ) ^ 2
  cases b n with
  | zero => norm_num
  | succ d =>
    push_cast
    nlinarith only [sq_nonneg (d : ℝ), Nat.cast_nonneg (α := ℝ) d]

private lemma normalized_indicator_value (A : Set ℕ) {c C q : ℝ}
    (hc : 0 < c) (hq0 : 0 ≤ q) (hq1 : q < 1) (hq : 1 / 2 ≤ q) (hsmall : C * (1 - q) ≤ c / 4)
    (h : ∀ n : ℕ,
      |(∑ j ∈ range (n + 1), (orderedRepresentationCount A j : ℝ)) - c * n| ≤ C) :
    Real.sqrt c / 2 ≤ Real.sqrt (1 - q) * realDiskSum (A.indicator (1 : ℕ → ℝ)) q := by
  let e : ℕ → ℝ := fun n ↦ (∑ j ∈ range (n + 1), (orderedRepresentationCount A j : ℝ)) - c * n
  let F := realDiskSum (A.indicator (1 : ℕ → ℝ)) q
  let E := realDiskSum e q
  have hpos : 0 < 1 - q := sub_pos.2 hq1
  have hF0 : 0 ≤ F := by
    apply tsum_nonneg
    intro n
    classical
    by_cases ha : n ∈ A <;> simp [Set.indicator, ha, pow_nonneg hq0]
  have hF : F ^ 2 = c * q * (1 - q)⁻¹ + (1 - q) * E := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_sub, Complex.ofReal_one, F, E, ofReal_realDiskSum, cast_realIndicator]
    exact generating_identity A h (real_radius_norm_lt hq0 hq1)
  have hE : -(C * (1 - q)⁻¹) ≤ E := (abs_le.mp (realDiskSum_norm_le hq0 hq1 h)).1
  have hEe : -C ≤ (1 - q) * E := by
    have z := mul_le_mul_of_nonneg_left hE hpos.le
    simpa [show (1 - q) * (-(C * (1 - q)⁻¹)) = -C by field_simp] using z
  have hl : c / 4 ≤ (Real.sqrt (1 - q) * F) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hpos.le, hF, mul_add]
    have hscale : (1 - q) * (c * q * (1 - q)⁻¹) = c * q := by field_simp
    rw [hscale]
    have hx := mul_le_mul_of_nonneg_left hEe hpos.le
    have hy := mul_le_mul_of_nonneg_left hq hc.le
    nlinarith only [hx, hy, hsmall]
  calc
    Real.sqrt c / 2 = Real.sqrt ((Real.sqrt c / 2) ^ 2) :=
      (Real.sqrt_sq (by positivity)).symm
    _ ≤ Real.sqrt ((Real.sqrt (1 - q) * F) ^ 2) := by
      apply Real.sqrt_le_sqrt
      convert hl using 1
      nlinarith only [Real.sq_sqrt hc.le]
    _ = Real.sqrt (1 - q) * F := Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hF0)

private lemma bounded_prefix_error_impossible (A : Set ℕ) {c C : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C)
    (h : ∀ n : ℕ,
      |(∑ j ∈ range (n + 1), (orderedRepresentationCount A j : ℝ)) - c * n| ≤ C) : False := by
  obtain ⟨m, k, hm, hk, ε, hε, hwin⟩ := EFParameters.choose_windows hc hC
  obtain ⟨r, hr, hr1, hhalf, hsmall, hdε, hmhalf⟩ :=
    EFParameters.choose_radius (C := C) hc hε hm
  let δ := Real.sqrt (1 - r ^ 2)
  have hr2 : r ^ 2 < 1 := by
    nlinarith only [mul_pos (sub_pos.mpr hr1) (by linarith : 0 < 1 + r)]
  have hd : 0 < δ := Real.sqrt_pos.2 (sub_pos.2 hr2)
  have hd' : (δ⁻¹) ^ 2 = (1 - r ^ 2)⁻¹ := by rw [inv_pow, Real.sq_sqrt (sub_nonneg.mpr hr2.le)]
  let e : ℕ → ℂ := fun n ↦
    (((∑ j ∈ range (n + 1), (orderedRepresentationCount A j : ℝ)) - c * n : ℝ) : ℂ)
  have he (n) : ‖e n‖ ≤ C := by simpa only [e, Complex.norm_real, Real.norm_eq_abs] using h n
  let F := radial (indicatorCoeff A) r
  let P := radial (indicatorCoeff (Set.Iio m)) r
  let G := radial (fun _ ↦ 1) r
  let E := radial e r
  have hp := radial_window_square_le hr.le hr1 m
  have hE : (∫ t, ‖E t‖ ^ 2 ∂μ₁) ≤ (C * δ⁻¹) ^ 2 := by
    rw [mul_pow, hd']; exact radial_square_le hr.le hr1 he
  have hpoint (t : AddCircle (1 : ℝ)) :
      ‖F t‖ ^ 2 * ‖P t‖ ^ 2 ≤ c * (m : ℝ) ^ 2 * ‖G t‖ + 2 * (‖P t‖ * ‖E t‖) := by
    have hz : ‖radiusPoint r t‖ < 1 := by rwa [norm_radiusPoint hr.le]
    apply generating_window_pointwise hc.le hz.le m (radial_window_eval hr.le hr1 m t)
    change (radial (indicatorCoeff A) r t) ^ 2 =
      (c : ℂ) * radiusPoint r t * radial (fun _ ↦ 1) r t + (1 - radiusPoint r t) * radial e r t
    rw [radial_eval (summable_indicator _ (real_radius_norm_lt hr.le hr1)),
      radial_geom_eval hr.le hr1,
      radial_eval (summable_weighted (real_radius_norm_lt hr.le hr1) he)]
    exact generating_identity A h hz
  have hu := window_upper (μ := μ₁) F P G E 2 (Nat.cast_nonneg m) hC hd hp hE hpoint
  have hG := radial_kernel_bound hr.le hr1 hk
  have hFin := normalized_indicator_value A hc (sq_nonneg r) hr2 hhalf hsmall h
  have hLo := windowed_parseval_lower A hr.le hr1 m
  have hL : (m : ℝ) * Real.sqrt c / 4 ≤ δ * (∫ t, ‖F t * P t‖ ^ 2 ∂μ₁) := by
    calc
      _ = (Real.sqrt c / 2) * ((m : ℝ) / 2) := by ring
      _ ≤ (δ * realDiskSum (A.indicator (1 : ℕ → ℝ)) (r ^ 2)) *
          (∑ i ∈ range m, (r ^ 2) ^ i) :=
        mul_le_mul hFin hmhalf (by positivity) ((by positivity : 0 ≤ Real.sqrt c / 2).trans hFin)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hLo hd.le
  have hU : δ * (∫ t, ‖F t * P t‖ ^ 2 ∂μ₁) < (m : ℝ) * Real.sqrt c / 4 := by
    simpa only [norm_mul, mul_pow] using hu.trans_lt (add_le_add
      (mul_le_mul_of_nonneg_left hG (by positivity : 0 ≤ c * (m : ℝ) ^ 2)) le_rfl |>.trans_lt
      (hwin δ hdε))
  exact (not_lt_of_ge hL) hU

/-- **Bounded-error obstruction for a cubed indicator series.** Let $A \subseteq \mathbb N$ and
$r : \mathbb N \to \mathbb N$. Suppose that for every complex $z$ with $|z| < 1$,

$$
\left(\sum_{n \ge 0} \mathbf 1_A(n) z^n\right)^3 = \sum_{n \ge 0} r(n) z^n .
$$

Then there are no real constants $c > 0$ and $C$ such that
$\left|\sum_{i=0}^{n}r(i)-cn\right| \le C$ for every $n \in \mathbb N$.

Derived here in the bounded-error setting by the Erdős–Fuchs window method.

Source: P. Erdős and W. H. J. Fuchs, *On a problem of additive number theory*, Journal of the
London Mathematical Society 31 (1956), 67–73, Theorem 1 (the two-fold case).

Source: R. C. Vaughan, *On the addition of sequences of integers*, Journal of Number Theory 4
(1972), 1–16 (the stronger three-fold result). -/
public theorem _root_.AdditiveCombinatorics.ErdosFuchs.bounded_cube_prefix_error_impossible
    (A : Set ℕ) (count : ℕ → ℕ) {c C : ℝ}
    (hc : 0 < c) (h : ∀ n, |(∑ i ∈ range (n + 1), (count i : ℝ)) - c * n| ≤ C)
    (hcount : ∀ z : ℂ, ‖z‖ < 1 →
      (∑' n, A.indicator (1 : ℕ → ℂ) n * z ^ n) ^ 3 = ∑' n, (count n : ℂ) * z ^ n) :
    False := by
  let error : ℕ → ℝ := fun n ↦ (∑ i ∈ range (n + 1), (count i : ℝ)) - c * n
  let e : ℕ → ℂ := fun n ↦ (error n : ℂ)
  have he (n : ℕ) : ‖e n‖ ≤ C := by simpa only [e, Complex.norm_real, Real.norm_eq_abs] using h n
  have hC : 0 ≤ C := (norm_nonneg _).trans (he 0)
  have hgen {z : ℂ} (hz : ‖z‖ < 1) :
      (series (indicatorCoeff A) z) ^ 3 = (c : ℂ) * z * (1 - z)⁻¹ + (1 - z) * series e z :=
    (hcount z hz).trans (prefix_series_identity count h hz)
  obtain ⟨m, k, hm, hk, ε, hε, hwin⟩ := EFParameters.choose_windows hc hC
  obtain ⟨r, hr, hr1, hhalf, hsmall, hdε, hmhalf⟩ :=
    EFParameters.choose_radius (C := C) hc hε hm
  let q := r ^ 2
  let δ := Real.sqrt (1 - q)
  have hq0 : 0 ≤ q := sq_nonneg r
  have hq1 : q < 1 := by
    dsimp [q]
    nlinarith only [mul_pos (sub_pos.mpr hr1) (by linarith : 0 < 1 + r)]
  have hd : 0 < δ := Real.sqrt_pos.2 (sub_pos.2 hq1)
  have hd' : (δ⁻¹) ^ 2 = (1 - q)⁻¹ := by rw [inv_pow, Real.sq_sqrt (sub_nonneg.mpr hq1.le)]
  let F := radial (indicatorCoeff A) r
  let P := radial (indicatorCoeff (Set.Iio m)) r
  let G := radial (fun _ ↦ 1) r
  let E := radial e r
  have hp := radial_window_square_le hr.le hr1 m
  have hE : (∫ t, ‖E t‖ ^ 2 ∂μ₁) ≤ (C * δ⁻¹) ^ 2 := by
    rw [mul_pow, hd']; exact radial_square_le hr.le hr1 he
  have hpoint (t : AddCircle (1 : ℝ)) :
      ‖F t‖ ^ 3 * ‖P t‖ ^ 2 ≤ c * (m : ℝ) ^ 2 * ‖G t‖ + 2 * (‖P t‖ * ‖E t‖) := by
    have hz : ‖radiusPoint r t‖ < 1 := by rwa [norm_radiusPoint hr.le]
    apply generating_window_pointwise hc.le hz.le m (radial_window_eval hr.le hr1 m t)
    change (radial (indicatorCoeff A) r t) ^ 3 =
      (c : ℂ) * radiusPoint r t * radial (fun _ ↦ 1) r t + (1 - radiusPoint r t) * radial e r t
    rw [radial_eval (summable_indicator _ (real_radius_norm_lt hr.le hr1)),
      radial_geom_eval hr.le hr1,
      radial_eval (summable_weighted (real_radius_norm_lt hr.le hr1) he)]
    exact hgen hz
  have hu := window_upper (μ := μ₁) F P G E 3 (Nat.cast_nonneg m) hC hd hp hE hpoint
  have hG := radial_kernel_bound hr.le hr1 hk
  have hU : δ * (∫ t, ‖F t‖ ^ 3 * ‖P t‖ ^ 2 ∂μ₁) < (m : ℝ) * Real.sqrt c / 4 :=
    hu.trans_lt ((add_le_add
      (mul_le_mul_of_nonneg_left hG (by positivity : 0 ≤ c * (m : ℝ) ^ 2)) le_rfl).trans_lt
      (hwin δ hdε))
  let f := realDiskSum (A.indicator (1 : ℕ → ℝ)) q
  let a := Real.sqrt f
  have hf0 : 0 ≤ f := by
    apply tsum_nonneg
    intro n
    classical
    by_cases ha : n ∈ A <;> simp [Set.indicator, ha, pow_nonneg hq0]
  have ha : 0 ≤ a := Real.sqrt_nonneg f
  have ha2 : a ^ 2 = f := Real.sq_sqrt hf0
  let Ereal := realDiskSum error q
  have hf3 : f ^ 3 = c * q * (1 - q)⁻¹ + (1 - q) * Ereal := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_sub, Complex.ofReal_one, f, Ereal, ofReal_realDiskSum, cast_realIndicator]
    exact hgen (real_radius_norm_lt hq0 hq1)
  have hpos : 0 < 1 - q := sub_pos.2 hq1
  have hErr : -C ≤ (1 - q) * Ereal := by
    have heLower : -(C * (1 - q)⁻¹) ≤ Ereal := (abs_le.mp (realDiskSum_norm_le hq0 hq1 h)).1
    have hScale := mul_le_mul_of_nonneg_left heLower hpos.le
    simpa [show (1 - q) * (-(C * (1 - q)⁻¹)) = -C by field_simp] using hScale
  have hscaled : c / 4 ≤ (δ * a ^ 3) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hpos.le, ← pow_mul, show 3 * 2 = 2 * 3 by decide, pow_mul, ha2,
      hf3, mul_add]
    rw [show (1 - q) * (c * q * (1 - q)⁻¹) = c * q by field_simp]
    nlinarith only [mul_le_mul_of_nonneg_left hErr hpos.le,
      mul_le_mul_of_nonneg_left hhalf hc.le, hsmall]
  have hNormalized : Real.sqrt c / 2 ≤ δ * a ^ 3 := by
    calc
      Real.sqrt c / 2 = Real.sqrt ((Real.sqrt c / 2) ^ 2) :=
        (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt ((δ * a ^ 3) ^ 2) := by
        apply Real.sqrt_le_sqrt
        convert hscaled using 1
        nlinarith only [Real.sq_sqrt hc.le]
      _ = δ * a ^ 3 := Real.sqrt_sq (mul_nonneg hd.le (pow_nonneg ha 3))
  have hpsq : (∫ t, ‖P t‖ ^ 2 ∂μ₁) = ∑ i ∈ range m, q ^ i := radial_window_square hr.le hr1 m
  have hsq : a ^ 2 * (∫ t, ‖P t‖ ^ 2 ∂μ₁) ≤ ∫ t, ‖F t * P t‖ ^ 2 ∂μ₁ := by
    rw [ha2, hpsq]
    exact windowed_parseval_lower A hr.le hr1 m
  have hCube := cube_window_lower (μ := μ₁) F P ha hsq
  have hL : (m : ℝ) * Real.sqrt c / 4 ≤ δ * (∫ t, ‖F t‖ ^ 3 * ‖P t‖ ^ 2 ∂μ₁) := by
    calc
      _ = (Real.sqrt c / 2) * ((m : ℝ) / 2) := by ring
      _ ≤ (δ * a ^ 3) * (∫ t, ‖P t‖ ^ 2 ∂μ₁) :=
        mul_le_mul hNormalized (hpsq ▸ hmhalf) (by positivity) (mul_nonneg hd.le (pow_nonneg ha 3))
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hCube hd.le
  exact (not_lt_of_ge hL) hU

end EFRefutation

/-- Erdős Problem 763 (Erdős and Turán): some `A ⊆ ℕ` and `c > 0` satisfy
`∑_{n ≤ N} 1_A ∗ 1_A (n) = c N + O(1)`, where `1_A ∗ 1_A (n)` is
`AdditiveCombinatorics.orderedRepresentationCount A n`, the number of ordered pairs of elements of
`A` with sum `n`. -/
@[expose] public def pairRepresentationSumLinear : Prop :=
  ∃ (A : Set ℕ) (c : ℝ), 0 < c ∧ ∃ C : ℝ, ∀ N : ℕ,
    |(∑ n ∈ Finset.range (N + 1),
      (AdditiveCombinatorics.orderedRepresentationCount A n : ℝ)) - c * N| ≤ C

/-- **Bounded-error Erdős–Fuchs theorem.** For every set `A` of natural numbers and positive
real `c`, the difference between `c * N` and the number of ordered pairs of elements of `A`
with sum at most `N` is not bounded in absolute value as `N` ranges over the natural numbers.
See Erdős and Fuchs, *On a problem of additive number theory*, J. London Math. Soc. 31 (1956),
67–73, Theorem 1. -/
public theorem pairRepresentationSumLinear_refuted : ¬ pairRepresentationSumLinear := by
  rintro ⟨A, c, hc, C, h⟩
  have hC := (abs_nonneg _).trans (h 0)
  exact bounded_prefix_error_impossible A hc hC h

end

end MathlibExt.NumberTheory.ErdosFuchsPairRepresentationsErdosProblem763Wanted
