/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import MathlibExt.Combinatorics.Enumerative.Partition.NColorEvenPartsDivisorSum
public import MathlibExt.Combinatorics.Enumerative.Partition.StanleyElderParts
public import MathlibExt.Combinatorics.Enumerative.Partition.NColorDistinctPartCountSeries
public import MathlibExt.Combinatorics.Enumerative.Partition.NColorOddPartsDivisorSum
public import MathlibExt.Combinatorics.Enumerative.Partition.NColorOddPartitionParts
public import MathlibExt.Combinatorics.Enumerative.Partition.NColorResidueParts
public import MathlibExt.Combinatorics.Enumerative.Partition.StanleyElderPartsNColorDistinctTotalPartsGeneratingFunction
public import MathlibExt.Combinatorics.Enumerative.Partition.StanleyElderPartsSigmaOddEqSumNColorPartsDiffMulDistinct
public import MathlibExt.Combinatorics.Enumerative.Partition.StanleyElderPartsSigmaOddEqSumNColorDistinctTotalPartsMulSigned
public import MathlibExt.Combinatorics.Enumerative.Partition.StanleyElderPartsNegOnePowMulSigmaOddEqSumNColorOddPartsDiff

/-!
# Parts of n-color partitions into odd parts, by parity

* `nColor_oddPartitionParts_byParity_generatingFunction` gives the generating functions
  for the sum and difference of the total part counts split by parity.
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

@[expose] public section

section Helpers

private lemma size_sum_mod_two (s : Multiset (ℕ × ℕ)) (h : ∀ p ∈ s, Odd p.1) :
    (s.map Prod.fst).sum % 2 = s.card % 2 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons p s ih =>
    have hp := Nat.odd_iff.mp (h p (Multiset.mem_cons_self _ _))
    have hs := ih (fun q hq => h q (Multiset.mem_cons_of_mem hq))
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    omega

private lemma parity_counts (n : ℕ) :
    let total : ℚ := ∑ s ∈ (nColorPartitions n).filter (fun s => ∀ p ∈ s, Odd p.1), s.card
    let odd : ℚ := (∑ s ∈ (nColorPartitions n).filter
      (fun s => (∀ p ∈ s, Odd p.1) ∧ Odd s.card), s.card : ℕ)
    let even : ℚ := (∑ s ∈ (nColorPartitions n).filter
      (fun s => (∀ p ∈ s, Odd p.1) ∧ Even s.card), s.card : ℕ)
    odd + even = total ∧ odd - even = -((-1 : ℚ) ^ n * total) := by
  let S := (nColorPartitions n).filter (fun s => ∀ p ∈ s, Odd p.1)
  have hpar s (hs : s ∈ S) : s.card % 2 = n % 2 := by
    obtain ⟨hs, ho⟩ := Finset.mem_filter.mp hs
    rw [← (mem_nColorPartitions n s).mp hs |>.2]
    exact (size_sum_mod_two s ho).symm
  have ho : S.filter (fun s => Odd s.card) = S.filter (fun _ => Odd n) :=
    Finset.filter_congr fun s hs => by simp only [Nat.odd_iff, hpar s hs]
  have he : S.filter (fun s => Even s.card) = S.filter (fun _ => Even n) :=
    Finset.filter_congr fun s hs => by simp only [Nat.even_iff, hpar s hs]
  simp only [← Finset.filter_filter]
  change _ + _ = (∑ s ∈ S, (s.card : ℚ)) ∧ _ - _ = -((-1 : ℚ) ^ n * ∑ s ∈ S, (s.card : ℚ))
  rw [ho, he]
  rcases Nat.even_or_odd n with h | h
  · simp [h, Nat.not_odd_iff_even.mpr h, h.neg_one_pow]
  · simp [h, Nat.not_even_iff_odd.mpr h, h.neg_one_pow]

open Filter PowerSeries.WithPiTopology
open scoped Topology

private lemma rescale_neg_continuous : Continuous (rescale (-1 : ℚ) : ℚ⟦X⟧ → ℚ⟦X⟧) := by
  rw [continuous_iff_continuousAt]
  intro f
  rw [ContinuousAt, tendsto_iff_coeff_tendsto]
  intro n
  simpa only [coeff_rescale] using
    ((continuous_coeff ℚ n).tendsto f).const_mul ((-1 : ℚ) ^ n)

private lemma rescale_odd_power {k : ℕ} (hk : Odd k) :
    rescale (-1 : ℚ) (X ^ k) = -(X ^ k) := by
  rw [map_pow, rescale_neg_one_X, neg_pow, hk.neg_one_pow, neg_one_mul]

private lemma rescale_inverse {k : ℕ} (hk : Odd k) :
    rescale (-1 : ℚ) ((1 - X ^ k)⁻¹) = (1 + X ^ k)⁻¹ := by
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk
  have hbase : rescale (-1 : ℚ) (1 - X ^ k) = 1 + X ^ k := by
    rw [map_sub, map_one, rescale_odd_power hk, sub_neg_eq_add]
  have h : rescale (-1 : ℚ) ((1 - X ^ k)⁻¹) * (1 + X ^ k) = 1 := by
    rw [← hbase, ← map_mul, PowerSeries.inv_mul_cancel _ (by simp [hk0]), map_one]
  calc
    _ = (rescale (-1 : ℚ) ((1 - X ^ k)⁻¹) * (1 + X ^ k)) * (1 + X ^ k)⁻¹ := by
      rw [mul_assoc, PowerSeries.mul_inv_cancel _ (by simp [hk0]), mul_one]
    _ = _ := by rw [h, one_mul]

private lemma odd_index (m : ℕ) : Odd (2 * m + 1) := ⟨m, rfl⟩

private lemma summable_odd_terms :
    Summable (fun m : ℕ => ((2 * m + 1 : ℕ) : ℚ⟦X⟧) * X ^ (2 * m + 1) *
      (1 - X ^ (2 * m + 1))⁻¹) := by
  apply summable_of_tendsto_order_atTop_nhds_top
  apply ENat.tendsto_nhds_top_iff_natCast_lt.mpr
  intro n
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [order_mul, order_mul, order_X_pow]
  exact lt_of_lt_of_le (by exact_mod_cast (show n < 2 * m + 1 by omega))
    (le_add_self.trans le_self_add)

private lemma multipliable_odd_factors :
    Multipliable (fun m : ℕ => (1 - X ^ (2 * m + 1)) ^ (2 * m + 1) : ℕ → ℚ⟦X⟧) := by
  rw [show (fun m : ℕ => (1 - X ^ (2 * m + 1)) ^ (2 * m + 1) : ℕ → ℚ⟦X⟧) =
      fun m => 1 + ((1 - X ^ (2 * m + 1)) ^ (2 * m + 1) - 1) by
    funext m
    abel]
  apply multipliable_one_add_of_tendsto_order_atTop_nhds_top
  apply ENat.tendsto_nhds_top_iff_natCast_lt.mpr
  intro n
  filter_upwards [eventually_ge_atTop n] with m hm
  obtain ⟨g, hg⟩ := sub_one_dvd_pow_sub_one (1 - X ^ (2 * m + 1) : ℚ⟦X⟧) (2 * m + 1)
  rw [hg, show (1 - X ^ (2 * m + 1) : ℚ⟦X⟧) - 1 = -X ^ (2 * m + 1) by abel,
    order_mul, order_neg, order_X_pow]
  exact lt_of_lt_of_le (by exact_mod_cast (show n < 2 * m + 1 by omega)) le_self_add

end Helpers

/-- **Parts of n-color partitions into odd parts, by parity of the number of parts.** For
$i \ge 0$ let $U_o(i)$ (resp. $U_e(i)$) be the total number of parts, counted with multiplicity,
over the $n$-color partitions of $i$ into odd parts (every part has odd size) that have an odd
(resp. even) number of parts. Then in the ring $\mathbb{Q}[[q]]$ of formal power series, with
infinite sums and products taken coefficientwise,
$$
\sum_{m \ge 0} \frac{(2m+1)\,q^{2m+1}}{1 - q^{2m+1}} =
\prod_{m \ge 0} (1 - q^{2m+1})^{2m+1} \sum_{i \ge 0} \bigl(U_o(i) + U_e(i)\bigr) q^i
$$
and
$$
\sum_{m \ge 0} \frac{(2m+1)\,q^{2m+1}}{1 + q^{2m+1}} =
\prod_{m \ge 0} (1 + q^{2m+1})^{2m+1} \sum_{i \ge 0} \bigl(U_o(i) - U_e(i)\bigr) q^i.
$$

The paper's printed definition swaps the subscripts ($U_e$ for an odd number of parts); with it
the second identity fails at $q^1$: the left side has coefficient $1$, the right side
$U_o(1) - U_e(1) = 0 - 1 = -1$.

Source: Shruti Sharma and Amandeep Kaur, *Enumerating Parts of n-Color Partitions*,
INTEGERS 25 (2025), Article A94, Theorem 12 (`integers-2025-A94-thm-12`). -/
public theorem nColor_oddPartitionParts_byParity_generatingFunction :
    (∑' m : ℕ, ((2 * m + 1 : ℕ) : ℚ⟦X⟧) * X ^ (2 * m + 1) * (1 - X ^ (2 * m + 1))⁻¹ =
        (∏' m : ℕ, (1 - X ^ (2 * m + 1)) ^ (2 * m + 1) : ℚ⟦X⟧) *
          PowerSeries.mk fun n =>
            ((∑ s ∈ (nColorPartitions n).filter (fun s => (∀ p ∈ s, Odd p.1) ∧ Odd s.card), s.card :
              ℕ) : ℚ) +
            ((∑ s ∈ (nColorPartitions n).filter (fun s => (∀ p ∈ s, Odd p.1) ∧ Even s.card),
              s.card : ℕ) : ℚ)) ∧
      ∑' m : ℕ, ((2 * m + 1 : ℕ) : ℚ⟦X⟧) * X ^ (2 * m + 1) * (1 + X ^ (2 * m + 1))⁻¹ =
        (∏' m : ℕ, (1 + X ^ (2 * m + 1)) ^ (2 * m + 1) : ℚ⟦X⟧) *
          PowerSeries.mk fun n =>
            ((∑ s ∈ (nColorPartitions n).filter (fun s => (∀ p ∈ s, Odd p.1) ∧ Odd s.card), s.card :
              ℕ) : ℚ) -
            ((∑ s ∈ (nColorPartitions n).filter (fun s => (∀ p ∈ s, Odd p.1) ∧ Even s.card),
              s.card : ℕ) : ℚ)
 := by
  have h := nColor_oddPartitionParts_generatingFunction
  constructor
  · rw [h]
    congr 1
    ext n
    simpa only [coeff_mk, Nat.cast_sum] using (parity_counts n).1.symm
  · have hs := congrArg (rescale (-1 : ℚ)) h
    rw [summable_odd_terms.map_tsum _ rescale_neg_continuous, map_mul,
      multipliable_odd_factors.map_tprod _ rescale_neg_continuous] at hs
    simp only [map_mul, map_natCast, rescale_odd_power (odd_index _), rescale_inverse (odd_index _),
      map_pow, map_sub, map_one, sub_neg_eq_add, mul_neg, neg_mul, tsum_neg] at hs
    apply_fun Neg.neg at hs
    rw [neg_neg, ← mul_neg] at hs
    rw [hs]
    congr 1
    ext n
    simpa only [map_neg, coeff_rescale, coeff_mk, Nat.cast_sum] using (parity_counts n).2.symm

end

end MetaMathlibExt
