/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionMexSum
import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionMexAsymptotic
import MathlibExt.NumberTheory.PolygonalNumber
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Asymptotics of the overpartition least-gap sums

For each fixed positive multiplicity threshold $r$, the sum of the least $r$-gaps is
asymptotic to $e^{\pi\sqrt n}/(8\sqrt r\,n^{3/4})$.

## References

* [V. M. R. Aricheta and J. A. L. Donato, *A Minimal Excludant over Overpartitions*
  (Theorem 7)][ArichetaDonato2024]
-/

namespace MetaMathlibExt

open Filter Finset
open Nat (polygonalNumber)
open scoped Topology

private noncomputable def weight : ℕ → ℕ
  | 0 => overpartitionCount 0
  | n + 1 => overpartitionCount (n + 1) - overpartitionCount n

private lemma sum_weight (n : ℕ) : ∑ j ∈ range (n + 1), weight j = overpartitionCount n := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    rw [sum_range_succ, ih, weight]
    exact Nat.add_sub_of_le (overpartitionCount_mono (Nat.le_succ n))

private lemma exists_shift_gt {r : ℕ} (hr : 0 < r) (m : ℕ) : ∃ k, m < r * polygonalNumber 3 k :=
  ⟨m + 1, (Nat.lt_succ_self m).trans_le
    ((Nat.le_polygonalNumber 3 _).trans (Nat.le_mul_of_pos_left _ hr))⟩

-- The admissible triangular indices form the initial segment below this cutoff.
private def cutoff {r : ℕ} (hr : 0 < r) (m : ℕ) := Nat.find (exists_shift_gt hr m)

private lemma lt_cutoff {r k m : ℕ} (hr : 0 < r) :
    k < cutoff hr m ↔ r * polygonalNumber 3 k ≤ m := by
  rw [cutoff, Nat.lt_find_iff]
  constructor
  · intro h
    exact le_of_not_gt (h k le_rfl)
  · intro h i hi
    exact not_lt_of_ge ((Nat.mul_le_mul_left _ (Nat.polygonalNumber_mono 3 hi)).trans h)

private lemma count_as_weights (n s : ℕ) :
    (if s ≤ n then overpartitionCount (n - s) else 0) =
      ∑ j ∈ range (n + 1), if j + s ≤ n then weight j else 0 := by
  rw [← sum_filter]
  split_ifs with h
  · rw [← sum_weight]
    congr 1
    ext j
    simp only [mem_filter, mem_range]
    omega
  · have he : (range (n + 1)).filter (fun j => j + s ≤ n) = ∅ := by
      ext j
      simp only [mem_filter, mem_range, notMem_empty, iff_false]
      omega
    simp [he]

-- Exchange the staircase index with the index of the count increment.
private lemma sigma_as_weights (n : ℕ) {r : ℕ} (hr : 0 < r) :
    sigmaMexOverpartition r n = ∑ j ∈ range (n + 1), weight j * cutoff hr (n - j) := by
  rw [← sigmaMexOverpartition_eq_sum_shifted_count n r hr, sum_filter]
  simp_rw [← Nat.polygonalNumber_three, count_as_weights]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [← sum_filter]
  have hj' := mem_range.mp hj
  have he : ((range (n + 1)).filter fun k => j + r * polygonalNumber 3 k ≤ n) =
      range (cutoff hr (n - j)) := by
    ext k
    simp only [mem_filter, mem_range, lt_cutoff]
    have := (Nat.le_polygonalNumber 3 k).trans (Nat.le_mul_of_pos_left _ hr)
    omega
  rw [he, sum_const, card_range, smul_eq_mul, mul_comm]

-- The first excluded triangular index differs from √(2m/r) by at most one.
private lemma cutoff_error {r : ℕ} (hr : 0 < r) (m : ℕ) :
    |Real.sqrt r * cutoff hr m - Real.sqrt (2 * m)| ≤ Real.sqrt r := by
  have hpos : 0 < cutoff hr m := (lt_cutoff hr).mpr (by simp)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hlo : r * polygonalNumber 3 k ≤ m := (lt_cutoff hr).mp (by omega)
  have hhi : m < r * polygonalNumber 3 (k + 1) := by
    have hm : m < r * polygonalNumber 3 (cutoff hr m) := Nat.find_spec (exists_shift_gt hr m)
    rwa [hk] at hm
  have twice (j : ℕ) : 2 * polygonalNumber 3 j = j * (j + 1) := by
    rw [Nat.polygonalNumber_three]
    exact Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self j)
  have hl : r * k ^ 2 ≤ 2 * m := by
    nlinarith [congrArg (r * ·) (twice k)]
  have hu : 2 * m ≤ r * (k + 2) ^ 2 := by
    nlinarith [congrArg (r * ·) (twice (k + 1))]
  have hl' : Real.sqrt r * k ≤ Real.sqrt (2 * m) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact_mod_cast hl
  have hu' : Real.sqrt (2 * m) ≤ Real.sqrt r * (k + 2) := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact_mod_cast hu
  rw [hk, Nat.cast_succ, abs_le]
  constructor <;> linarith

private lemma sigma_error (n : ℕ) {r : ℕ} (hr : 0 < r) :
    |Real.sqrt r * sigmaMexOverpartition r n - sigmaMexOverpartition 1 n| ≤
      (Real.sqrt r + 1) * overpartitionCount n := by
  have h (m : ℕ) : |Real.sqrt r * cutoff hr m - cutoff one_pos m| ≤ Real.sqrt r + 1 := by
    have h₁ := abs_le.mp (cutoff_error hr m)
    have h₂ := abs_le.mp (cutoff_error (r := 1) one_pos m)
    simp only [Nat.cast_one, Real.sqrt_one, one_mul] at h₂
    rw [abs_le]
    constructor <;> linarith
  rw [sigma_as_weights n hr, sigma_as_weights n one_pos, ← sum_weight n]
  simp only [Nat.cast_sum, Nat.cast_mul, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [show Real.sqrt r * (weight j * (cutoff hr (n - j) : ℝ)) -
    weight j * (cutoff one_pos (n - j) : ℝ) =
    (Real.sqrt r * cutoff hr (n - j) - cutoff one_pos (n - j)) * weight j by ring,
    abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (weight j))]
  exact mul_le_mul_of_nonneg_right (h _) (Nat.cast_nonneg _)

-- Each of the first K staircase shifts at n + T_K leaves a remainder at least n.
private lemma count_le_shift (K n : ℕ) :
    K * overpartitionCount n ≤ sigmaMexOverpartition 1 (n + polygonalNumber 3 K) := by
  rw [← sigmaMexOverpartition_eq_sum_shifted_count _ _ le_rfl]
  simp only [one_mul, ← Nat.polygonalNumber_three]
  let s := (range (n + polygonalNumber 3 K + 1)).filter fun k =>
    polygonalNumber 3 k ≤ n + polygonalNumber 3 K
  have hs : range K ⊆ s := by
    intro k hk
    have hk' := (mem_range.mp hk).le
    have := Nat.polygonalNumber_mono 3 hk'
    have := Nat.le_polygonalNumber 3 K
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩
  calc
    K * overpartitionCount n = ∑ _k ∈ range K, overpartitionCount n := by simp
    _ ≤ ∑ k ∈ range K, overpartitionCount (n + polygonalNumber 3 K - polygonalNumber 3 k) := by
      refine sum_le_sum fun k hk => overpartitionCount_mono ?_
      have := Nat.polygonalNumber_mono 3 (mem_range.mp hk).le
      omega
    _ ≤ ∑ k ∈ s, overpartitionCount (n + polygonalNumber 3 K - polygonalNumber 3 k) :=
      sum_le_sum_of_subset hs

private noncomputable def mainTerm (n : ℕ) : ℝ :=
  Real.exp (Real.pi * Real.sqrt n) / (8 * (n : ℝ) ^ ((3 : ℝ) / 4))

private lemma mainTerm_pos {n : ℕ} (hn : 0 < n) : 0 < mainTerm n := by
  unfold mainTerm
  positivity

private lemma sqrt_shift (d : ℕ) :
    Tendsto (fun n : ℕ => Real.sqrt (n + (d : ℝ)) - Real.sqrt n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => Real.sqrt (n + (d : ℝ)) + Real.sqrt n) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_left (Real.sqrt_nonneg _))
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  apply (tendsto_const_nhds (x := (d : ℝ))).div_atTop ht |>.congr' _
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  apply (div_eq_iff (by positivity)).mpr
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) + d), Real.sq_sqrt hn'.le]

private lemma mainTerm_shift (d : ℕ) :
    Tendsto (fun n : ℕ => mainTerm (n + d) / mainTerm n) atTop (𝓝 1) := by
  have h₁ := ((sqrt_shift d).const_mul Real.pi).rexp
  have h₂ := (tendsto_const_nhds (x := (1 : ℝ))).add
    ((tendsto_const_nhds (x := (d : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  simp only [mul_zero, Real.exp_zero] at h₁
  simp only [add_zero] at h₂
  have h₃ := h₂.rpow_const (p := (3 : ℝ) / 4) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at h₃
  have h := h₁.div h₃ one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have he : 1 + (d : ℝ) / n = (n + d) / n := by field_simp
  simp only [Pi.div_apply, mainTerm, Nat.cast_add, mul_sub, Real.exp_sub, he,
    Real.div_rpow (by positivity : 0 ≤ (n : ℝ) + d) hn'.le]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

private lemma base_ratio :
    Tendsto (fun n => (sigmaMexOverpartition 1 n : ℝ) / mainTerm n) atTop (𝓝 1) :=
  (Asymptotics.isEquivalent_iff_tendsto_one ((eventually_gt_atTop 0).mono
    fun _ hn => (mainTerm_pos hn).ne')).mp sigmaMexOverpartition_asymptotic

private lemma shifted_ratio (d : ℕ) :
    Tendsto (fun n => (sigmaMexOverpartition 1 (n + d) : ℝ) / mainTerm n) atTop (𝓝 1) := by
  have h := (base_ratio.comp (tendsto_add_atTop_nat d)).mul (mainTerm_shift d)
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  change _ / mainTerm (n + d) * (mainTerm (n + d) / mainTerm n) = _
  field_simp [(mainTerm_pos (by omega : 0 < n + d)).ne']

private lemma count_ratio :
    Tendsto (fun n => (overpartitionCount n : ℝ) / mainTerm n) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
  have hKε := (div_lt_iff₀ hε).mp hK
  filter_upwards [eventually_gt_atTop 0,
    (shifted_ratio (polygonalNumber 3 K)).eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))]
    with n hn hb
  have hpos := mainTerm_pos hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hpos.le)]
  have h : (K : ℝ) * overpartitionCount n ≤ sigmaMexOverpartition 1 (n + polygonalNumber 3 K) :=
    mod_cast count_le_shift K n
  have hlt : (K : ℝ) * ((overpartitionCount n : ℝ) / mainTerm n) < 2 := by
    rw [← mul_div_assoc]
    exact (div_le_div_of_nonneg_right h hpos.le).trans_lt hb
  by_contra! hle
  linarith [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg K : (0 : ℝ) ≤ K)]

private lemma error_ratio {r : ℕ} (hr : 0 < r) :
    Tendsto (fun n => (Real.sqrt r * sigmaMexOverpartition r n - sigmaMexOverpartition 1 n) /
      mainTerm n) atTop (𝓝 0) := by
  have h := count_ratio.const_mul (Real.sqrt r + 1)
  rw [mul_zero] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Real.norm_eq_abs, abs_div, abs_of_pos (mainTerm_pos hn), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (sigma_error n hr) (mainTerm_pos hn).le

/--
**Asymptotic formula for the overpartition r-mex sums.** Let $r$ be a positive integer and let
$\sigma_r\overline{\mathrm{mex}}(n)$ be the sum over all overpartitions $\pi$ of $n$ of
$\overline{\mathrm{mex}}_r(\pi)$, the least positive integer occurring fewer than $r$ times among
the non-overlined parts of $\pi$. Then
$\sigma_r\overline{\mathrm{mex}}(n) \sim e^{\pi\sqrt{n}} / (8 \sqrt{r}\, n^{3/4})$ as
$n \to \infty$, that is, the ratio of the two sides tends to $1$.

The denominator $8\sqrt{r}$ follows the published version of the paper; arXiv v1 prints $8r$.

Source: Victor Manuel R. Aricheta, Judy Ann L. Donato, *A Minimal Excludant over Overpartitions*,
Journal of Integer Sequences 27 (2024), Article 24.7.1, Theorem 7.
-/
public theorem sigmaMexOverpartition_r_asymptotic (r : ℕ) (hr : 0 < r) :
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (sigmaMexOverpartition r n : ℝ))
      (fun n => Real.exp (Real.pi * Real.sqrt n) /
        (8 * Real.sqrt r * (n : ℝ) ^ ((3 : ℝ) / 4))) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have h := (error_ratio hr).add base_ratio
  rw [zero_add] at h
  apply h.congr fun n => ?_
  simp only [Pi.div_apply, mainTerm, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

end MetaMathlibExt
