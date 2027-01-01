/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.BetaOrderStatistic
public import Mathlib.Probability.CDF
import MathlibExt.Probability.Copula.Basic
import MathlibExt.Probability.Statistics.MultipleTesting.Sidak

/-!
# Tolerance limits from the extreme results of n runs

A simulation is run $n$ times and the law of its output is unknown. How many runs make the largest
result a safe upper bound, or the interval from the smallest to the largest result hold most of the
law? For independent runs the answer does not depend on the law, among laws with a continuous
distribution function for the interval: at $95$ percent coverage and $95$ percent confidence, $59$
runs suffice for the largest result and $93$ runs for the interval.

* `measureReal_coverage_min_max`: for $n \ge 2$ independent runs with a common law $\nu$ whose
  distribution function $F$ is continuous, and $0 \le p \le 1$, the interval $[X_{(1)}, X_{(n)}]$
  from the smallest to the largest result holds a fraction at least $p$ of the law,
  $\nu([X_{(1)}, X_{(n)}]) \ge p$, with probability $1 - n p^{n-1} + (n - 1) p^n$; so does the
  half-line up to the second largest result, $F(X_{(n-1)}) \ge p$.
* `measureReal_le_orderStatistic_last`: for $n \ge 1$ independent runs with any laws and a real
  $\xi$ such that each run is below $\xi$ with probability at most $p$, the largest result is at
  least $\xi$ with probability at least $1 - p^n$, and exactly $1 - p^n$ when each run is below
  $\xi$ with probability $p$.
* `isLeast_number_of_runs`: the least $n$ with $1 - (19/20)^n \ge 19/20$ is $59$, and the least
  $n \ge 2$ with $1 - n (19/20)^{n-1} + (n - 1) (19/20)^n \ge 19/20$ is $93$.

**Reading.** For independent runs with a common law whose distribution function is continuous, the
probability that the interval from the smallest to the largest result holds a given fraction of the
law is the same for every such law, so the number of runs can be fixed before anything is known
about the law: $93$ runs make the interval hold at least $95$ percent of the law with probability at
least $95$ percent. For independent runs with any laws, $59$ runs make the largest result at least a
point below which each run falls with probability at most $19/20$, with probability at least $95$
percent.

## References

* S. S. Wilks, *Determination of sample sizes for setting tolerance limits*, Annals of Mathematical
  Statistics 12 (1941).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set ProbabilityTheory MathlibExt.Probability.Statistics.Measurement
open scoped ENNReal

namespace MathlibExt.Probability

variable {n : ℕ}

-- The largest order statistic is at least every value.
private lemma le_orderStatistic_last (x : Fin n → ℝ) (h : n - 1 < n) (j : Fin n) :
    x j ≤ orderStatistic x ⟨n - 1, h⟩ := by
  have e : x j = orderStatistic x ((Tuple.sort x).symm j) := by simp [orderStatistic]
  rw [e]
  exact monotone_orderStatistic x (Fin.le_def.2 (by
    have := ((Tuple.sort x).symm j).isLt
    simp only
    omega))

-- The points whose first smallest coordinate is `i` and whose coordinates all lie below that
-- coordinate plus `p`.
private def cell (p : ℝ) (i : Fin n) : Set (Fin n → ℝ) :=
  {u | (∀ j, j < i → u i < u j) ∧ (∀ j, i < j → u i ≤ u j) ∧ ∀ j, u j < u i + p}

-- The points whose largest minus smallest coordinate is below `p` are cut into the cells.
private lemma range_lt_eq_iUnion (p : ℝ) (h : 0 < n) :
    {u : Fin n → ℝ | orderStatistic u ⟨n - 1, by omega⟩ - orderStatistic u ⟨0, h⟩ < p} =
      ⋃ i, cell p i := by
  classical
  ext u
  simp only [mem_ofPred_eq, mem_iUnion, cell]
  constructor
  · intro hu
    set S := Finset.univ.filter (fun j => ∀ k, u j ≤ u k) with hSdef
    have hmem : Tuple.sort u ⟨0, h⟩ ∈ S := by
      simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun k =>
        (orderStatistic_zero_eq_inf' u h).trans_le (Finset.inf'_le _ (Finset.mem_univ k))
    have hS : S.Nonempty := ⟨_, hmem⟩
    have hmin := Finset.mem_filter.1 (S.min'_mem hS)
    refine ⟨S.min' hS, fun j hj => ?_, fun j _ => hmin.2 j, fun j => ?_⟩
    · by_contra hle
      push Not at hle
      have hjS : j ∈ S := by
        simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun k => hle.trans (hmin.2 k)
      exact absurd (S.min'_le j hjS) (not_le.2 hj)
    · have h1 := le_orderStatistic_last u (by omega) j
      have h2 : orderStatistic u ⟨0, h⟩ ≤ u (S.min' hS) :=
        (orderStatistic_zero_eq_inf' u h).trans_le (Finset.inf'_le _ (Finset.mem_univ _))
      linarith
  · rintro ⟨i, hlt', hge, hlt⟩
    have hall : ∀ j, u i ≤ u j := fun j => by
      rcases lt_trichotomy j i with hji | rfl | hij
      · exact (hlt' j hji).le
      · exact le_rfl
      · exact hge j hij
    have h1 : orderStatistic u ⟨n - 1, by omega⟩ < u i + p := hlt _
    have h2 : u i ≤ orderStatistic u ⟨0, h⟩ := hall _
    linarith

-- Two different cells are disjoint.
private lemma pairwise_disjoint_cell (p : ℝ) :
    Pairwise (Function.onFun Disjoint (cell (n := n) p)) := by
  intro i k hik
  rw [Function.onFun, Set.disjoint_left]
  rintro u ⟨hi1, hi2, -⟩ ⟨hk1, hk2, -⟩
  rcases lt_or_gt_of_ne hik with h | h
  · exact absurd (hk1 i h) (not_lt.2 (hi2 k h))
  · exact absurd (hi1 k h) (not_lt.2 (hk2 i h))

-- The cells are measurable.
private lemma measurableSet_cell (p : ℝ) (i : Fin n) : MeasurableSet (cell p i) := by
  have e : cell p i = (⋂ j, {u : Fin n → ℝ | j < i → u i < u j}) ∩
      ((⋂ j, {u : Fin n → ℝ | i < j → u i ≤ u j}) ∩ ⋂ j, {u : Fin n → ℝ | u j < u i + p}) := by
    ext u
    simp [cell]
  rw [e]
  refine (MeasurableSet.iInter fun j => ?_).inter
    ((MeasurableSet.iInter fun j => ?_).inter (MeasurableSet.iInter fun j => ?_))
  · by_cases hj : j < i
    · simpa [hj] using measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
    · simp [hj]
  · by_cases hj : i < j
    · simpa [hj] using measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)
    · simp [hj]
  · exact measurableSet_lt (measurable_pi_apply j) (by fun_prop)

-- The uniform law on the unit interval gives mass `min (x + p) 1 - x` to an interval of length
-- `p > 0` starting at `x ∈ [0, 1]`, open or closed at its left end.
private lemma uniform_interval {x p : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (b : Prop) [Decidable b] :
    volume.restrict (Icc (0 : ℝ) 1) {y | (if b then x < y else x ≤ y) ∧ y < x + p} =
      ENNReal.ofReal (min (x + p) 1 - x) := by
  have hsm : {y : ℝ | (if b then x < y else x ≤ y) ∧ y < x + p} =ᵐ[volume] Icc x (x + p) := by
    by_cases hb : b
    · simpa [hb, Ioo] using (Ioo_ae_eq_Icc : Ioo x (x + p) =ᵐ[volume] Icc x (x + p))
    · simpa [hb, Ico] using (Ico_ae_eq_Icc : Ico x (x + p) =ᵐ[volume] Icc x (x + p))
  rw [Measure.restrict_apply' measurableSet_Icc, measure_congr (ae_eq_set_inter hsm .rfl),
    Icc_inter_Icc, Real.volume_Icc]
  congr 1
  simp [max_eq_left hx.1, min_def]

-- The integral that gives the mass of one cell.
private lemma integral_cell (m : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    ∫ x in Icc (0 : ℝ) 1, (min (x + p) 1 - x) ^ m = (1 - p) * p ^ m + p ^ (m + 1) / (m + 1) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hc : Continuous fun x : ℝ => (min (x + p) 1 - x) ^ m := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 - p)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h1 : ∫ x in (0 : ℝ)..1 - p, (min (x + p) 1 - x) ^ m = (1 - p) * p ^ m := by
    rw [intervalIntegral.integral_congr (g := fun _ => p ^ m), intervalIntegral.integral_const]
    · simp [smul_eq_mul]
    · intro x hx
      rw [uIcc_of_le (by linarith)] at hx
      simp only
      rw [min_eq_left (by linarith [hx.2])]
      ring_nf
  have h2 : ∫ x in (1 - p)..1, (min (x + p) 1 - x) ^ m = p ^ (m + 1) / (m + 1) := by
    rw [intervalIntegral.integral_congr (g := fun x => (1 - x) ^ m)]
    · rw [intervalIntegral.integral_comp_sub_left (fun x => x ^ m) 1, integral_pow]
      simp
    · intro x hx
      rw [uIcc_of_le (by linarith)] at hx
      simp only
      rw [min_eq_right (by linarith [hx.1])]
  rw [h1, h2]

-- For x ∈ [0, 1] and p > 0, the length min (x + p) 1 - x is nonnegative.
private lemma min_sub_nonneg {x p : ℝ} (hp : 0 < p) (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ min (x + p) 1 - x := by
  rw [sub_nonneg, le_min_iff]
  exact ⟨by linarith, hx.2⟩

-- The mass of one cell under the uniform law on the cube.
private lemma measure_cell (m : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (i : Fin (m + 1)) :
    Measure.pi (fun _ : Fin (m + 1) => volume.restrict (Icc (0 : ℝ) 1)) (cell p i) =
      ENNReal.ofReal ((1 - p) * p ^ m + p ^ (m + 1) / (m + 1)) := by
  classical
  have hmp :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => volume.restrict (Icc (0 : ℝ) 1)) i
  set B : Set (ℝ × (Fin m → ℝ)) :=
    {q | ∀ k, (if i.succAbove k < i then q.1 < q.2 k else q.1 ≤ q.2 k) ∧ q.2 k < q.1 + p}
    with hBdef
  have hBm : MeasurableSet B := by
    have e : B = ⋂ k, ({q : ℝ × (Fin m → ℝ) |
        if i.succAbove k < i then q.1 < q.2 k else q.1 ≤ q.2 k} ∩ {q | q.2 k < q.1 + p}) := by
      ext q
      simp [hBdef]
    rw [e]
    refine MeasurableSet.iInter fun k => ?_
    have h2 : Measurable fun q : ℝ × (Fin m → ℝ) => q.2 k :=
      (measurable_pi_apply k).comp measurable_snd
    refine MeasurableSet.inter ?_ (measurableSet_lt h2 (measurable_fst.add_const p))
    by_cases hk : i.succAbove k < i
    · simpa [hk] using measurableSet_lt measurable_fst h2
    · simpa [hk] using measurableSet_le measurable_fst h2
  have hcell : cell p i = (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i) ⁻¹' B := by
    ext u
    change u ∈ cell p i ↔ (u i, i.removeNth u) ∈ B
    simp only [cell, hBdef, mem_ofPred_eq, Fin.removeNth_apply]
    constructor
    · rintro ⟨h1, h2, h3⟩ k
      refine ⟨?_, h3 _⟩
      by_cases hk : i.succAbove k < i
      · simpa [hk] using h1 _ hk
      · have hne : i.succAbove k ≠ i := Fin.succAbove_ne i k
        have hgt : i < i.succAbove k := lt_of_le_of_ne (not_lt.1 hk) hne.symm
        simpa [hk] using h2 _ hgt
    · intro h
      refine ⟨fun j hj => ?_, fun j hj => ?_, fun j => ?_⟩
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj.ne
        simpa [hj] using (h k).1
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj.ne'
        simpa [not_lt.2 hj.le] using (h k).1
      · by_cases hji : j = i
        · subst hji
          linarith
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
          exact (h k).2
  rw [hcell, hmp.measure_preimage hBm.nullMeasurableSet, Measure.prod_apply hBm]
  have hslice : ∀ x, Prod.mk x ⁻¹' B =
      Set.pi univ (fun k => {y | (if i.succAbove k < i then x < y else x ≤ y) ∧ y < x + p}) := by
    intro x
    ext v
    simp [hBdef]
  simp_rw [hslice, Measure.pi_pi]
  rw [setLIntegral_congr_fun measurableSet_Icc
    (g := fun x => ENNReal.ofReal ((min (x + p) 1 - x) ^ m))]
  · rw [← ofReal_integral_eq_lintegral_ofReal, integral_cell m hp hp1]
    · exact (Continuous.integrableOn_Icc (by fun_prop))
    · refine (ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun x hx => ?_)
      exact pow_nonneg (min_sub_nonneg hp hx) m
  · intro x hx
    simp only [uniform_interval hx, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.ofReal_pow (min_sub_nonneg hp hx)]

-- The uniform law on the cube gives mass n p^(n-1) - (n-1) p^n to the points whose largest minus
-- smallest coordinate is below p, for 0 < p ≤ 1 and n = m + 1 ≥ 1.
private lemma measureReal_range_lt (m : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    (Measure.pi fun _ : Fin (m + 1) => volume.restrict (Icc (0 : ℝ) 1)).real
      {u | orderStatistic u ⟨m + 1 - 1, by omega⟩ - orderStatistic u ⟨0, by omega⟩ < p} =
      (m + 1) * p ^ m - m * p ^ (m + 1) := by
  rw [range_lt_eq_iUnion p (by omega), measureReal_def,
    measure_iUnion (pairwise_disjoint_cell p) (measurableSet_cell p)]
  simp_rw [measure_cell m hp hp1]
  rw [tsum_fintype (L := .unconditional _), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (by have := sub_nonneg.2 hp1; positivity), ENNReal.toReal_natCast]
  push_cast
  field_simp
  ring

-- For a law with continuous distribution function F, the interval [a, b] with a ≤ b has
-- mass F b - F a.
private lemma measureReal_Icc_of_continuous {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hF : Continuous (cdf ν)) {a b : ℝ} (hab : a ≤ b) :
    ν.real (Icc a b) = cdf ν b - cdf ν a := by
  have hl : Function.leftLim (cdf ν) a = cdf ν a :=
    ((cdf ν).mono.continuousWithinAt_Iio_iff_leftLim_eq).1 hF.continuousWithinAt
  rw [measureReal_def, show ν (Icc a b) = (cdf ν).measure (Icc a b) by rw [measure_cdf],
    StieltjesFunction.measure_Icc, hl, ENNReal.toReal_ofReal (sub_nonneg.2 ((cdf ν).mono hab))]

/-- **For $n \ge 2$ independent runs with a common law $\nu$ whose distribution function $F$ is
continuous, and $0 \le p \le 1$, the interval from the smallest to the largest result holds a
fraction at least $p$ of $\nu$ with probability $1 - n p^{n-1} + (n - 1) p^n$, and $F$ at the second
largest result is at least $p$ with the same probability.** Let $X_1, \dots, X_n$, with $n \ge 2$,
be independent measurable real random variables on a probability space, each with the law $\nu$, a
probability measure on $\mathbb{R}$ whose distribution function $F$ is continuous. Let
$X_{(1)} \le \dots \le X_{(n)}$ be the results in increasing order and $0 \le p \le 1$. Then:

1. the interval $[X_{(1)}, X_{(n)}]$ holds a fraction at least $p$ of the law,
   $\nu([X_{(1)}, X_{(n)}]) \ge p$, with probability $1 - n p^{n-1} + (n - 1) p^n$;
2. the half-line up to the second largest result holds a fraction at least $p$ of the law,
   $F(X_{(n-1)}) = \nu((-\infty, X_{(n-1)}]) \ge p$, with probability $1 - n p^{n-1} + (n - 1) p^n$.

Source: in substance, these probabilities are those of S. S. Wilks, *Determination of sample sizes
for setting tolerance limits*, Annals of Mathematical Statistics 12 (1941). Derived here: the
proofs. -/
theorem measureReal_coverage_min_max {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ν : Measure ℝ} [IsProbabilityMeasure ν] (hF : Continuous (cdf ν))
    {X : Fin n → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X μ)
    (hlaw : ∀ j, μ.map (X j) = ν) (hn : 2 ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    μ.real {ω | p ≤ ν.real (Icc (orderStatistic (fun j => X j ω) ⟨0, by omega⟩)
        (orderStatistic (fun j => X j ω) ⟨n - 1, by omega⟩))} =
      1 - n * p ^ (n - 1) + ((n : ℝ) - 1) * p ^ n ∧
    μ.real {ω | p ≤ cdf ν (orderStatistic (fun j => X j ω) ⟨n - 2, by omega⟩)} =
      1 - n * p ^ (n - 1) + ((n : ℝ) - 1) * p ^ n := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by simp [Measure.restrict_apply MeasurableSet.univ, Real.volume_Icc]⟩
  have hFm : Measurable (cdf ν) := (cdf ν).mono.measurable
  set U : Fin n → Ω → ℝ := fun j ω => cdf ν (X j ω) with hUdef
  have hUm : ∀ j, Measurable (U j) := fun j => hFm.comp (hX j)
  have hUind : iIndepFun U μ := hind.comp (fun _ => cdf ν) (fun _ => hFm)
  have hUlaw : ∀ j, μ.map (U j) = volume.restrict (Icc (0 : ℝ) 1) := fun j => by
    rw [show U j = cdf ν ∘ X j from rfl, ← Measure.map_map hFm (hX j), hlaw j]
    exact map_cdf_eq_uniform ν hF
  have hos : ∀ ω k, cdf ν (orderStatistic (fun j => X j ω) k) =
      orderStatistic (fun j => U j ω) k :=
    fun ω k => (orderStatistic_comp_of_monotone (x := fun j => X j ω) (cdf ν).mono k).symm
  have hVm : Measurable fun ω j => U j ω := measurable_pi_iff.2 hUm
  have hpi : μ.map (fun ω j => U j ω) =
      Measure.pi fun _ : Fin n => volume.restrict (Icc (0 : ℝ) 1) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun j => (hUm j).aemeasurable).1 hUind]
    simp_rw [hUlaw]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  refine ⟨?_, ?_⟩
  · have hS : MeasurableSet {u : Fin (m + 1) → ℝ |
        orderStatistic u ⟨m + 1 - 1, by omega⟩ - orderStatistic u ⟨0, by omega⟩ < p} :=
      measurableSet_lt ((measurable_orderStatistic _).sub (measurable_orderStatistic _))
        measurable_const
    have hset : {ω | p ≤ ν.real (Icc (orderStatistic (fun j => X j ω) ⟨0, by omega⟩)
        (orderStatistic (fun j => X j ω) ⟨m + 1 - 1, by omega⟩))} =
        (fun ω j => U j ω) ⁻¹' {u : Fin (m + 1) → ℝ |
          orderStatistic u ⟨m + 1 - 1, by omega⟩ - orderStatistic u ⟨0, by omega⟩ < p}ᶜ := by
      ext ω
      simp only [mem_ofPred_eq, mem_preimage, mem_compl_iff, not_lt]
      rw [measureReal_Icc_of_continuous hF
        (monotone_orderStatistic _ (Fin.le_def.2 (Nat.zero_le _))), hos, hos]
    rw [hset, ← map_measureReal_apply hVm hS.compl, hpi, probReal_compl_eq_one_sub hS]
    rcases hp0.eq_or_lt with rfl | hp
    · have hE : {u : Fin (m + 1) → ℝ |
          orderStatistic u ⟨m + 1 - 1, by omega⟩ - orderStatistic u ⟨0, by omega⟩ < 0} = ∅ := by
        ext u
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt, sub_nonneg]
        exact monotone_orderStatistic _ (Fin.le_def.2 (Nat.zero_le _))
      rw [hE, measureReal_empty]
      simp [zero_pow (show m ≠ 0 by omega)]
    · rw [measureReal_range_lt m hp hp1, show m + 1 - 1 = m by omega]
      push_cast
      ring
  · have hk : m + 1 - 2 < m + 1 := by omega
    have hS : MeasurableSet {ω | orderStatistic (fun j => U j ω) ⟨m + 1 - 2, hk⟩ < p} :=
      measurableSet_lt ((measurable_orderStatistic _).comp hVm) measurable_const
    have hset : {ω | p ≤ cdf ν (orderStatistic (fun j => X j ω) ⟨m + 1 - 2, hk⟩)} =
        {ω | orderStatistic (fun j => U j ω) ⟨m + 1 - 2, hk⟩ < p}ᶜ := by
      ext ω
      simp only [mem_ofPred_eq, mem_compl_iff, not_lt, hos]
    have hne : ∀ᵐ ω ∂μ, ∀ j, U j ω ≠ p := by
      refine ae_all_iff.2 fun j => ?_
      have h0 : μ {ω | U j ω = p} = 0 := by
        rw [show {ω | U j ω = p} = U j ⁻¹' {p} from rfl,
          ← Measure.map_apply (hUm j) (measurableSet_singleton p), hUlaw j,
          Measure.restrict_apply (measurableSet_singleton p)]
        exact measure_mono_null inter_subset_left Real.volume_singleton
      exact measure_eq_zero_iff_ae_notMem.1 h0
    have hae : {ω | orderStatistic (fun j => U j ω) ⟨m + 1 - 2, hk⟩ < p} =ᵐ[μ]
        {ω | orderStatistic (fun j => U j ω) ⟨m + 1 - 2, hk⟩ ≤ p} := by
      filter_upwards [hne] with ω hω
      exact ⟨fun h => h.le, fun h => lt_of_le_of_ne h (hω (Tuple.sort _ _))⟩
    have hUp : ∀ j, μ.real {ω | U j ω ≤ p} = p := fun j => by
      rw [show {ω | U j ω ≤ p} = U j ⁻¹' Iic p from rfl,
        ← map_measureReal_apply (hUm j) measurableSet_Iic, hUlaw j, measureReal_def,
        Measure.restrict_apply measurableSet_Iic,
        show Iic p ∩ Icc (0 : ℝ) 1 = Icc 0 p by
          ext y
          simp only [mem_inter_iff, mem_Iic, mem_Icc]
          constructor
          · rintro ⟨h1, h2, -⟩
            exact ⟨h2, h1⟩
          · rintro ⟨h1, h2⟩
            exact ⟨h2, h1, h2.trans hp1⟩,
        Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      ring
    rw [hset, probReal_compl_eq_one_sub hS, measureReal_congr hae,
      measureReal_orderStatistic_le hUm hUind hUp]
    rw [show ((⟨m + 1 - 2, hk⟩ : Fin (m + 1)) : ℕ) + 1 = m by simp; omega]
    rw [binomTail, Finset.sum_Icc_succ_top (by omega), Finset.Icc_self, Finset.sum_singleton,
      Nat.choose_succ_self_right, Nat.choose_self, show m + 1 - m = 1 by omega, Nat.sub_self,
      show m + 1 - 1 = m by omega]
    push_cast
    ring

/-- **For $n \ge 1$ independent real random variables and reals $\xi$ and $p$, if each variable is
below $\xi$ with probability at most $p$, the largest is at least $\xi$ with probability at least
$1 - p^n$, and exactly $1 - p^n$ when each is below $\xi$ with probability $p$.** Let
$X_1, \dots, X_n$, with $n \ge 1$, be independent measurable real random variables on a probability
space, with any laws, let $X_{(n)}$ be the largest of them, and let $\xi$ and $p$ be real numbers.
Then:

1. if $P(X_i < \xi) \le p$ for every $i$, then $P(X_{(n)} \ge \xi) \ge 1 - p^n$;
2. if $P(X_i < \xi) = p$ for every $i$, then $P(X_{(n)} \ge \xi) = 1 - p^n$.

Source: in substance, the bound is that of S. S. Wilks, *Determination of sample sizes for setting
tolerance limits*, Annals of Mathematical Statistics 12 (1941). Derived here: the proof. -/
theorem measureReal_le_orderStatistic_last {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Fin n → Ω → ℝ} (hX : ∀ j, Measurable (X j))
    (hind : iIndepFun X μ) (hn : 1 ≤ n) {ξ p : ℝ} :
    ((∀ j, μ.real {ω | X j ω < ξ} ≤ p) →
      1 - p ^ n ≤ μ.real {ω | ξ ≤ orderStatistic (fun j => X j ω) ⟨n - 1, by omega⟩}) ∧
    ((∀ j, μ.real {ω | X j ω < ξ} = p) →
      μ.real {ω | ξ ≤ orderStatistic (fun j => X j ω) ⟨n - 1, by omega⟩} = 1 - p ^ n) := by
  have hset : {ω | ξ ≤ orderStatistic (fun j => X j ω) ⟨n - 1, by omega⟩} =
      (⋂ j, X j ⁻¹' Iio ξ)ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_compl_iff, mem_iInter, mem_preimage, mem_Iio, not_forall,
      not_lt]
    constructor
    · intro h
      exact ⟨Tuple.sort (fun j => X j ω) ⟨n - 1, by omega⟩, h⟩
    · rintro ⟨j, hj⟩
      exact hj.trans (le_orderStatistic_last (fun j => X j ω) (by omega) j)
  have hmeas : MeasurableSet (⋂ j, X j ⁻¹' Iio ξ) :=
    MeasurableSet.iInter fun j => hX j measurableSet_Iio
  have hprod : μ.real (⋂ j, X j ⁻¹' Iio ξ) = ∏ j, μ.real {ω | X j ω < ξ} := by
    have h := hind.measure_inter_preimage_eq_mul Finset.univ (sets := fun _ => Iio ξ)
      (fun _ _ => measurableSet_Iio)
    simp only [Finset.mem_univ, iInter_true] at h
    rw [measureReal_def, h, ENNReal.toReal_prod]
    rfl
  rw [hset, probReal_compl_eq_one_sub hmeas, hprod]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have : ∏ j, μ.real {ω | X j ω < ξ} ≤ p ^ n := by
      calc ∏ j, μ.real {ω | X j ω < ξ} ≤ ∏ _j : Fin n, p :=
            Finset.prod_le_prod₀ (fun _ _ => measureReal_nonneg) fun j _ => h j
        _ = p ^ n := by simp
    linarith
  · simp [h]

-- The coverage 1 - n q^(n-1) + (n - 1) q^n of the interval between the extremes does not decrease
-- in n from n = 1 on, for q ≥ 0.
private lemma coverage_mono {q : ℝ} (hq : 0 ≤ q) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    1 - a * q ^ (a - 1) + ((a : ℝ) - 1) * q ^ a ≤
      1 - b * q ^ (b - 1) + ((b : ℝ) - 1) * q ^ b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    refine ih.trans ?_
    obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
    rw [show j + 1 + 1 - 1 = j + 1 by omega, show j + 1 - 1 = j by omega]
    push_cast
    have e : (1 - ((j : ℝ) + 1 + 1) * q ^ (j + 1) + ((j : ℝ) + 1 + 1 - 1) * q ^ (j + 1 + 1)) -
        (1 - ((j : ℝ) + 1) * q ^ j + ((j : ℝ) + 1 - 1) * q ^ (j + 1)) =
        ((j : ℝ) + 1) * q ^ j * (1 - q) ^ 2 := by
      ring
    have : 0 ≤ ((j : ℝ) + 1) * q ^ j * (1 - q) ^ 2 := by positivity
    linarith

/-- **The least $n$ with $1 - (19/20)^n \ge 19/20$ is $59$, and the least $n \ge 2$ with
$1 - n (19/20)^{n-1} + (n - 1) (19/20)^n \ge 19/20$ is $93$.** Here $1 - (19/20)^n$ is the
probability that the largest of $n$ independent runs is at least a point below which each run falls
with probability $19/20$, and $1 - n (19/20)^{n-1} + (n - 1) (19/20)^n$ is the probability that the
interval from the smallest to the largest of $n \ge 2$ independent runs with a common law of
continuous distribution function holds at least $19/20$ of that law. Then:

1. the least natural number $n$ with $1 - (19/20)^n \ge 19/20$ is $59$;
2. the least natural number $n \ge 2$ with $1 - n (19/20)^{n-1} + (n - 1) (19/20)^n \ge 19/20$ is
   $93$.

Source: in substance, these sample sizes are those of S. S. Wilks, *Determination of sample sizes
for setting tolerance limits*, Annals of Mathematical Statistics 12 (1941). Derived here: the proof.
-/
theorem isLeast_number_of_runs :
    IsLeast {n : ℕ | (19 / 20 : ℝ) ≤ 1 - (19 / 20) ^ n} 59 ∧
    IsLeast {n : ℕ | 2 ≤ n ∧
      (19 / 20 : ℝ) ≤ 1 - n * (19 / 20) ^ (n - 1) + ((n : ℝ) - 1) * (19 / 20) ^ n} 93 := by
  refine ⟨⟨by norm_num, fun n hn => ?_⟩, ⟨⟨le_refl _ |>.trans (by norm_num), by norm_num⟩,
    fun n hn => ?_⟩⟩
  · by_contra h
    push Not at h
    have h1 : ((19 : ℝ) / 20) ^ 58 ≤ (19 / 20) ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h2 : (19 / 20 : ℝ) ≤ 1 - (19 / 20) ^ n := hn
    norm_num at h1
    linarith
  · obtain ⟨hn2, hn⟩ := hn
    by_contra h
    push Not at h
    have h1 := coverage_mono (q := 19 / 20) (by norm_num) (show 1 ≤ n by omega)
      (show n ≤ 92 by omega)
    norm_num at h1
    linarith

end MathlibExt.Probability
