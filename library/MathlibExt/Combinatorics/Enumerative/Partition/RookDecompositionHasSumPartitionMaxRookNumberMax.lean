/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.QPochhammer
public import MathlibExt.Combinatorics.Enumerative.Partition.RookDecomposition
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import MathlibExt.Analysis.SpecialFunctions.JacobiTripleProduct

/-!
# Generating function of the largest max-rook number

The largest max-rook number is determined by the size of the staircases in a partition.
Its generating function is expressed using infinite q-Pochhammer products.

## References

* N. Guru Sharan, "Rook Decomposition of the Partition Function", *Journal of Integer
  Sequences* 29 (2026), Article 26.2.6 (arXiv:2507.20260), Theorem 1.
-/

namespace MetaMathlibExt

open Finset Finset.HasAntidiagonal

private theorem sum_triangular (k : ℕ) :
    (∑ i ∈ range k, (i + 1)) = (k + 1).choose 2 := by
  cases k with
  | zero => simp
  | succ k => simpa [Nat.add_assoc] using Nat.sum_range_add_choose k 1

private theorem le_triangular (k : ℕ) : k ≤ (k + 1).choose 2 := by
  calc
    k = ∑ _ ∈ range k, 1 := by simp
    _ ≤ ∑ i ∈ range k, (i + 1) := sum_le_sum fun i _ => by omega
    _ = (k + 1).choose 2 := sum_triangular k

private def staircaseCells (k : ℕ) : Finset (ℕ × ℕ) :=
  (range k).biUnion antidiagonal

private theorem mem_staircaseCells (k i j : ℕ) :
    (i, j) ∈ staircaseCells k ↔ i + j < k := by
  simp only [staircaseCells, mem_biUnion, mem_range, mem_antidiagonal]
  exact ⟨fun ⟨a, ha, he⟩ => he ▸ ha, fun h => ⟨i + j, h, rfl⟩⟩

private theorem card_staircaseCells (k : ℕ) :
    (staircaseCells k).card = (k + 1).choose 2 := by
  rw [staircaseCells, card_biUnion]
  · simpa only [Finset.Nat.card_antidiagonal] using sum_triangular k
  · intro a _ b _ hab
    apply disjoint_left.mpr
    intro c hca hcb
    exact hab ((mem_antidiagonal.mp hca).symm.trans (mem_antidiagonal.mp hcb))

private theorem triangular_le_of_staircase (μ : YoungDiagram) (k : ℕ)
    (hk : HasStaircase k μ) : (k + 1).choose 2 ≤ μ.card := by
  rw [← card_staircaseCells]
  apply card_le_card
  rintro ⟨i, j⟩ hc
  have hij := (mem_staircaseCells k i j).mp hc
  exact (YoungDiagram.mem_cells _).mpr
    (μ.up_left_mem (le_refl i) (by omega) (hk i (k - 1 - i) (by omega)))

private theorem exists_partition_staircase (n k : ℕ) (hkn : (k + 1).choose 2 ≤ n) :
    ∃ p : Nat.Partition n, k ≤ partitionMaxRookNumber p := by
  let s : Multiset ℕ := (range k).val.map (fun i => i + 1)
  have hs : s.sum = (k + 1).choose 2 := sum_triangular k
  let p : Nat.Partition n :=
    { parts := s + Multiset.replicate (n - (k + 1).choose 2) 1
      parts_pos := by
        intro a ha
        rcases Multiset.mem_add.mp ha with ha | ha
        · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
          omega
        · have : a = 1 := (Multiset.mem_replicate.mp ha).2
          omega
      parts_sum := by simp [hs, Nat.add_sub_of_le hkn] }
  refine ⟨p, ?_⟩
  rw [partitionMaxRookNumber, partitionFerrersBoard_eq_cells,
    le_boardMaxRookNumber_iff_hasStaircase]
  intro i j hij
  rw [← YoungDiagram.mem_cells, ← partitionFerrersBoard_eq_cells, partitionFerrersBoard,
    mem_filter, mem_product, mem_range, mem_range]
  have hkn' : k ≤ n := (le_triangular k).trans hkn
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  have hcount : (s.filter (j < ·)).card = k - j := by
    simp only [s, Multiset.filter_map, Multiset.card_map]
    change ((range k).filter (fun a => j < a + 1)).card = k - j
    have heq : (range k).filter (fun a => j < a + 1) = range k \ range j := by
      ext a
      simp only [mem_filter, mem_range, mem_sdiff]
      omega
    rw [heq, card_sdiff_of_subset (range_mono (by omega)), card_range, card_range]
  change i < ((s + Multiset.replicate (n - (k + 1).choose 2) 1).filter (j < ·)).card
  rw [Multiset.filter_add, Multiset.card_add, hcount]
  omega

private theorem le_maxRook_iff_triangular (n k : ℕ) (hn : n ≠ 0) :
    k ≤ partitionMaxRookNumberMax n ↔ (k + 1).choose 2 ≤ n := by
  rw [partitionMaxRookNumberMax, ite_eq_right hn]
  constructor
  · intro hk
    by_cases hk0 : k = 0
    · simp [hk0]
    obtain ⟨p, _, hpk⟩ := (Finset.le_sup_iff (by omega : 0 < k)).mp hk
    have hs : HasStaircase k (YoungDiagram.ofPartition p) := by
      apply (le_boardMaxRookNumber_iff_hasStaircase _ _).mp
      simpa [partitionMaxRookNumber, partitionFerrersBoard_eq_cells] using hpk
    simpa using triangular_le_of_staircase _ k hs
  · intro hk
    obtain ⟨p, hp⟩ := exists_partition_staircase n k hk
    exact hp.trans (Finset.le_sup (Finset.mem_univ p))

private theorem triangular_even (n : ℕ) : (2 * n + 1).choose 2 = 2 * n * n + n := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel]
  have h : (2 * n + 1) * (2 * n) = (2 * n * n + n) * 2 := by ring
  rw [h, Nat.mul_div_cancel _ (by decide)]

private theorem triangular_odd (n : ℕ) :
    (2 * n + 1 + 1).choose 2 = 2 * n * n + 3 * n + 1 := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel]
  have h : (2 * n + 1 + 1) * (2 * n + 1) = (2 * n * n + 3 * n + 1) * 2 := by ring
  rw [h, Nat.mul_div_cancel _ (by decide)]

private theorem summable_norm_triangular (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ‖q ^ ((n + 1).choose 2)‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => ?_) (summable_geometric_of_lt_one (norm_nonneg q) hq)
  rw [norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (le_triangular n)

private theorem jacobi_triangular_term (q : ℂ) (hq : q ≠ 0) (n : ℤ) :
    q ^ n * (q ^ 2) ^ (n * n).toNat = q ^ (2 * n * n + n) := by
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul,
    Int.toNat_of_nonneg (mul_self_nonneg n), ← zpow_add₀ hq]
  congr 1
  ring

private theorem jacobi_product_value (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (∏' n : ℕ, (1 - (q ^ 2) ^ (2 * n + 2)) *
      (1 + q * (q ^ 2) ^ (2 * n + 1)) * (1 + q⁻¹ * (q ^ 2) ^ (2 * n + 1))) =
      QPochhammer.qPochhammerInf (q ^ 2) (q ^ 2)
          (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero) *
        QPochhammer.qPochhammerInf (-q) q hq := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hq4 : ‖(q ^ 2) ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq2 two_ne_zero
  -- Separate the even exponents, then split the odd ones modulo four.
  have hsplit := QPochhammer.qPochhammerInfRaw_split (-q) q hq 2
  have hodd := QPochhammer.qPochhammerInfRaw_split (-q) (q ^ 2) hq2 2
  simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, pow_zero, mul_one, pow_one]
    at hsplit hodd
  unfold QPochhammer.qPochhammerInf
  rw [hsplit, hodd]
  have hEvenMinus := QPochhammer.hasProd_qPochhammerInf (q ^ 2) (q ^ 2) hq2
  have hOneModFour := QPochhammer.hasProd_qPochhammerInf (-q) ((q ^ 2) ^ 2) hq4
  have hThreeModFour := QPochhammer.hasProd_qPochhammerInf (-q * q ^ 2) ((q ^ 2) ^ 2) hq4
  have hEvenPlus := QPochhammer.hasProd_qPochhammerInf (-q * q) (q ^ 2) hq2
  apply HasProd.tprod_eq
  apply (hEvenMinus.mul ((hOneModFour.mul hThreeModFour).mul hEvenPlus)).congr_fun
  intro n
  have hinv : q⁻¹ * q ^ 2 = q := by rw [sq, inv_mul_cancel_left₀ hq0]
  rw [pow_succ' (q ^ 2) (2 * n), ← mul_assoc q⁻¹, hinv, pow_add (q ^ 2) (2 * n),
    pow_mul, pow_right_comm (q ^ 2) 2 n]
  ring

private theorem jacobi_triangular_hasSum (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    HasSum (fun n : ℕ =>
      q ^ ((2 * n + 1).choose 2) + q ^ ((2 * n + 1 + 1).choose 2))
      (QPochhammer.qPochhammerInf (q ^ 2) (q ^ 2)
          (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero) *
        QPochhammer.qPochhammerInf (-q) q hq) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  obtain ⟨hj, _, he⟩ :=
    Analysis.SpecialFunctions.JacobiTripleProduct.jacobi_triple_product q (q ^ 2) hq0 hq2
  have hj' := hj.hasSum.nat_add_neg_add_one
  have ht : HasSum (fun n : ℕ =>
      q ^ ((2 * n + 1).choose 2) + q ^ ((2 * n + 1 + 1).choose 2))
      (∏' n : ℕ, (1 - (q ^ 2) ^ (2 * n + 2)) *
        (1 + q * (q ^ 2) ^ (2 * n + 1)) * (1 + q⁻¹ * (q ^ 2) ^ (2 * n + 1))) := by
    rw [he] at hj'
    apply hj'.congr_fun
    intro n
    rw [jacobi_triangular_term q hq0, jacobi_triangular_term q hq0,
      triangular_even, triangular_odd]
    congr 1
    rw [← zpow_natCast]
    congr 1
    push_cast
    ring
  rwa [jacobi_product_value q hq hq0] at ht

private theorem triangular_product (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => q ^ ((n + 1).choose 2))
      (QPochhammer.qPochhammerInf (q ^ 2) (q ^ 2)
          (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero) *
        QPochhammer.qPochhammerInf (-q) q hq) := by
  by_cases hq0 : q = 0
  · subst q
    simp only [zero_pow two_ne_zero, neg_zero, QPochhammer.qPochhammerInf_zero_left, mul_one]
    apply (hasSum_ite_eq 0 (1 : ℂ)).congr_fun
    intro n
    by_cases hn : n = 0
    · simp [hn]
    · have ht : (n + 1).choose 2 ≠ 0 := by have := le_triangular n; omega
      simp [hn, ht]
  have hs := (summable_norm_triangular q hq).of_norm
  have ht := jacobi_triangular_hasSum q hq hq0
  have he : Summable (fun n : ℕ => q ^ ((2 * n + 1).choose 2)) :=
    hs.comp_injective (mul_right_injective₀ (by decide : (2 : ℕ) ≠ 0))
  have ho : Summable (fun n : ℕ => q ^ ((2 * n + 1 + 1).choose 2)) :=
    hs.comp_injective ((add_left_injective 1).comp
      (mul_right_injective₀ (by decide : (2 : ℕ) ≠ 0)))
  have htotal : HasSum (fun n : ℕ => q ^ ((n + 1).choose 2))
      ((∑' n : ℕ, q ^ ((2 * n + 1).choose 2)) +
        ∑' n : ℕ, q ^ ((2 * n + 1 + 1).choose 2)) :=
    he.hasSum.even_add_odd ho.hasSum
  rw [(he.hasSum.add ho.hasSum).unique ht] at htotal
  exact htotal


private theorem triangular_strictMono : StrictMono (fun k : ℕ => (k + 1).choose 2) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [Nat.choose_succ_succ' (n + 1) 1, Nat.choose_one_right]
  change (n + 1).choose 2 < (n + 1) + (n + 1).choose 2
  omega

open scoped Classical in
private noncomputable def triangularDegrees (n : ℕ) : Finset ℕ :=
  (range (n + 1)).filter (fun d => ∃ k : ℕ, (k + 1).choose 2 = d)

private theorem card_triangularDegrees (n : ℕ) (hn : n ≠ 0) :
    (triangularDegrees n).card = partitionMaxRookNumberMax n + 1 := by
  classical
  let s := (range (n + 1)).filter (fun k => (k + 1).choose 2 ≤ n)
  have himage : s.image (fun k => (k + 1).choose 2) = triangularDegrees n := by
    ext d
    simp only [s, triangularDegrees, mem_image, mem_filter, mem_range]
    constructor
    · rintro ⟨k, ⟨hk, hkn⟩, rfl⟩
      exact ⟨by omega, k, rfl⟩
    · rintro ⟨hd, k, rfl⟩
      exact ⟨k, ⟨by have := le_triangular k; omega, by omega⟩, rfl⟩
  have hbound : partitionMaxRookNumberMax n ≤ n :=
    (le_triangular _).trans ((le_maxRook_iff_triangular n _ hn).mp le_rfl)
  have hs : s = range (partitionMaxRookNumberMax n + 1) := by
    ext k
    simp only [s, mem_filter, mem_range]
    rw [← le_maxRook_iff_triangular n k hn]
    omega
  rw [← himage, card_image_of_injOn triangular_strictMono.injective.injOn, hs, card_range]

open scoped Classical in
private noncomputable def triangularSeries (q : ℂ) (n : ℕ) : ℂ :=
  if ∃ k : ℕ, (k + 1).choose 2 = n then q ^ n else 0

private theorem hasSum_triangularSeries (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (triangularSeries q)
      (QPochhammer.qPochhammerInf (q ^ 2) (q ^ 2)
          (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero) *
        QPochhammer.qPochhammerInf (-q) q hq) := by
  classical
  apply (triangular_strictMono.injective.hasSum_iff (fun n hn => ?_)).mp
  · apply (triangular_product q hq).congr_fun
    intro n
    change triangularSeries q ((n + 1).choose 2) = q ^ ((n + 1).choose 2)
    have hn : ∃ k : ℕ, (k + 1).choose 2 = (n + 1).choose 2 := ⟨n, rfl⟩
    simp only [triangularSeries, hn, ite_true]
  · simp only [Set.mem_range] at hn
    simp [triangularSeries, hn]

private theorem summable_norm_triangularSeries (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ‖triangularSeries q n‖) := by
  classical
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => ?_) (summable_norm_geometric_of_norm_lt_one hq)
  unfold triangularSeries
  split_ifs
  · exact le_rfl
  · simp

private theorem triangular_convolution (q : ℂ) (n : ℕ) :
    (∑ k ∈ range (n + 1), triangularSeries q k * q ^ (n - k)) =
      ((triangularDegrees n).card : ℂ) * q ^ n := by
  classical
  have hterm (k : ℕ) (hk : k ∈ range (n + 1)) :
      triangularSeries q k * q ^ (n - k) =
        if ∃ j : ℕ, (j + 1).choose 2 = k then q ^ n else 0 := by
    unfold triangularSeries
    split_ifs
    · rw [← pow_add, Nat.add_sub_of_le (by have := mem_range.mp hk; omega)]
    · simp
  rw [sum_congr rfl hterm, ← sum_filter]
  simp only [triangularDegrees, sum_const, nsmul_eq_mul]

/-- **Generating function of the largest max-rook number.** Let $F(n)$ be the largest max-rook
number of a partition of $n$ for $n \ge 1$, and $F(0) = 1$. For every complex number $q$ with
$|q| < 1$, the series $\sum_{n \ge 0} F(n) q^n$ is summable with sum
$$\frac{(q^2;q^2)_\infty \, (-q;q)_\infty - q}{1 - q},$$
where $(a;q)_\infty = \prod_{k \ge 0} (1 - a q^k)$ is the infinite q-Pochhammer symbol.

Source: N. Guru Sharan, *Rook Decomposition of the Partition Function*,
Journal of Integer Sequences 29 (2026), Article 26.2.6, Theorem 1
(`jis-2026-26.2.6-thm-1`). -/
public theorem hasSum_partitionMaxRookNumberMax (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => (partitionMaxRookNumberMax n : ℂ) * q ^ n)
      ((1 - q)⁻¹ *
        (QPochhammer.qPochhammerInf (q ^ 2) (q ^ 2)
            (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero) *
          QPochhammer.qPochhammerInf (-q) q hq - q))
    := by
  classical
  have hgeom := hasSum_geometric_of_norm_lt_one hq
  have hsparse := hasSum_triangularSeries q hq
  have hconv := hasSum_sum_range_mul_of_summable_norm
    (summable_norm_triangularSeries q hq) (summable_norm_geometric_of_norm_lt_one hq)
  rw [hsparse.tsum_eq, hgeom.tsum_eq] at hconv
  have hzero : HasSum (fun n : ℕ => if n = 0 then (1 : ℂ) else 0) 1 :=
    hasSum_ite_eq 0 1
  have hsum := hconv.sub (hgeom.sub hzero)
  have hne : (1 : ℂ) - q ≠ 0 := by
    intro h
    have hq1 : q = 1 := (sub_eq_zero.mp h).symm
    simp [hq1] at hq
  have hvalue (P : ℂ) : P * (1 - q)⁻¹ - ((1 - q)⁻¹ - 1) =
      (1 - q)⁻¹ * (P - q) := by
    calc
      _ = (1 - q)⁻¹ * (P - q) + (1 - (1 - q)⁻¹ * (1 - q)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hne]; ring
  rw [hvalue] at hsum
  apply hsum.congr_fun
  intro n
  rw [triangular_convolution]
  by_cases hn : n = 0
  · subst n
    have h0 : ∃ k : ℕ, (k + 1).choose 2 = 0 := ⟨0, by simp⟩
    have hdeg : triangularDegrees 0 = {0} := by
      rw [triangularDegrees, range_one]
      apply filter_eq_self.mpr
      intro d hd
      have hd0 := mem_singleton.mp hd
      subst d
      exact h0
    simp [hdeg]
  · rw [card_triangularDegrees n hn]
    simp only [hn, ite_false, Nat.cast_add, Nat.cast_one]
    ring

end MetaMathlibExt
