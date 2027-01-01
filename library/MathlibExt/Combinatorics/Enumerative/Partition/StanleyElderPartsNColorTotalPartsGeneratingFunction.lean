/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.StanleyElderParts
import Mathlib.Algebra.Ring.GeomSum

/-!
# Total parts of n-color partitions

Marking all sizes in `nColor_partsFilter_generatingFunction` gives the unsigned identity.
For the signed identity we adapt the finite-palette argument and coefficientwise limit from
`MathlibExt.Combinatorics.Enumerative.Partition.StanleyElderParts`. Adding one copy of a color
reverses the sign of the partition and increases its number of parts by one. The two resulting
recurrences track the signed count and the signed part total together.

## References

* [S. Sharma and A. Kaur, *Enumerating Parts of n-Color Partitions*
  (Theorem 3, p. 4)][sharmaKaur2025enumerating].
-/

open Finset Filter PowerSeries PowerSeries.WithPiTopology
open scoped Topology PowerSeries.WithPiTopology

namespace MetaMathlibExt

open nColor_evenParts_generatingFunction

private def signedParts (s : Multiset (ℕ × ℕ)) : ℚ := -(s.card : ℚ) * (-1) ^ s.card

-- The two weights for a partition of length r are (-1)^r and -r(-1)^r. After multiplying
-- by the finite Euler product, they give 1 and one Lambert term per color, respectively.
private lemma finite_signed_parts (S : Finset (ℕ × ℕ)) (hS : ∀ c ∈ S, 0 < c.1) :
    (∏ c ∈ S, (1 + X ^ c.1 : ℚ⟦X⟧)) * series S (fun s => (-1) ^ s.card) = 1 ∧
      (∏ c ∈ S, (1 + X ^ c.1 : ℚ⟦X⟧)) * series S signedParts =
        ∑ c ∈ S, X ^ c.1 * (1 + X ^ c.1)⁻¹ := by
  induction S using Finset.induction_on with
  | empty =>
    constructor <;> ext n <;> cases n <;>
      simp [series, bounded, multisetsWithSizeSum, signedParts]
  | @insert c S hc ih =>
    obtain ⟨hcount, hparts⟩ := ih fun p hp => hS p (mem_insert_of_mem hp)
    let x : ℚ⟦X⟧ := X ^ c.1
    let D := ∏ p ∈ S, (1 + X ^ p.1 : ℚ⟦X⟧)
    let ε := fun s : Multiset (ℕ × ℕ) => (-1 : ℚ) ^ s.card
    have hsign : series (insert c S) (fun s => ε (c ::ₘ s)) = -series (insert c S) ε := by
      ext n
      simp [series, ε, pow_succ]
    have hstep : series (insert c S) (fun s => signedParts (c ::ₘ s)) =
        series (insert c S) ε - series (insert c S) signedParts := by
      ext n
      simp only [series, coeff_mk, map_sub, ← sum_sub_distrib]
      refine sum_congr rfl fun s _ => ?_
      simp only [signedParts, ε, Multiset.card_cons, Nat.cast_add, Nat.cast_one, pow_succ]
      ring
    have he := series_insert hc hS ε
    have ht := series_insert hc hS signedParts
    rw [hsign] at he
    rw [hstep] at ht
    rw [prod_insert hc, sum_insert hc]
    have hnew : (1 + x) * D * series (insert c S) ε = 1 := by
      change D * series S ε = 1 at hcount
      linear_combination D * he + hcount
    refine ⟨hnew, ?_⟩
    have hinv : (1 + x)⁻¹ * (1 + x) = 1 := by
      have hpos := hS c (mem_insert_self ..)
      exact PowerSeries.inv_mul_cancel _ (by simp [x, hpos.ne'])
    have hcancel := congrArg ((1 + x)⁻¹ * ·) hnew
    rw [← mul_assoc, ← mul_assoc, hinv, one_mul, mul_one] at hcancel
    rw [← hparts]
    change (1 + x) * D * _ = x * (1 + x)⁻¹ + D * _
    linear_combination D * ht + x * hcancel

private lemma signed_palette (N : ℕ) :
    (∏ i ∈ range N, (1 + X ^ (i + 1) : ℚ⟦X⟧) ^ (i + 1)) * series (palette N) signedParts =
      ∑ i ∈ range N, ((i + 1 : ℕ) : ℚ⟦X⟧) * X ^ (i + 1) * (1 + X ^ (i + 1))⁻¹ := by
  have hd : (range N : Set ℕ).PairwiseDisjoint colors := fun _ _ _ _ h => disjoint_colors h
  have hpos : ∀ p ∈ palette N, 0 < p.1 := fun _ hp =>
    (mem_palette.mp hp).1.trans (mem_palette.mp hp).2.1
  simpa only [palette, prod_biUnion hd, sum_biUnion hd, colors, prod_map, sum_map, color_apply,
    prod_const, sum_const, card_range, nsmul_eq_mul, mul_assoc] using
    (finite_signed_parts (palette N) hpos).2

private lemma signed_limit :
    ∑' m : ℕ, ((m + 1 : ℕ) : ℚ⟦X⟧) * X ^ (m + 1) * (1 + X ^ (m + 1))⁻¹ =
      (∏' m : ℕ, (1 + X ^ (m + 1)) ^ (m + 1) : ℚ⟦X⟧) *
        PowerSeries.mk fun n => ∑ s ∈ nColorPartitions n, signedParts s := by
  have growth (f : ℕ → ℚ⟦X⟧) (h : ∀ i, X ^ (i + 1) ∣ f i) :
      Tendsto (fun i => (f i).order) atTop (𝓝 ⊤) := by
    refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n => ?_
    filter_upwards [eventually_ge_atTop n] with i hi
    obtain ⟨g, hg⟩ := h i
    rw [hg, order_mul, order_X_pow]
    exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_of_le hi) le_self_add
  have hs : Summable (fun i : ℕ => ((i + 1 : ℕ) : ℚ⟦X⟧) * X ^ (i + 1) *
      (1 + X ^ (i + 1))⁻¹) := by
    apply summable_of_tendsto_order_atTop_nhds_top
    exact growth _ fun i => dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hp : Multipliable (fun i : ℕ => (1 + X ^ (i + 1) : ℚ⟦X⟧) ^ (i + 1)) := by
    have hg := growth (fun i => (1 + X ^ (i + 1)) ^ (i + 1) - 1) fun i => by
      have hd := sub_one_dvd_pow_sub_one (1 + X ^ (i + 1) : ℚ⟦X⟧) (i + 1)
      rwa [add_sub_cancel_left] at hd
    simpa only [add_sub_cancel] using multipliable_one_add_of_tendsto_order_atTop_nhds_top ℚ hg
  have ht : Tendsto (fun N => series (palette N) signedParts) atTop
      (𝓝 (PowerSeries.mk fun n => ∑ s ∈ nColorPartitions n, signedParts s)) := by
    refine (tendsto_iff_coeff_tendsto ..).mpr fun n => ?_
    apply tendsto_atTop_of_eventually_const (i₀ := n)
    intro N hN
    simp only [series, coeff_mk, bounded_stable hN]
  exact tendsto_nhds_unique hs.hasSum.tendsto_sum_nat
    ((hp.tendsto_prod_tprod_nat.mul ht).congr signed_palette)

/-- **Generating functions for the total number of parts of $n$-color partitions.** For
$m \ge 0$ let $T_o(m)$ (resp. $T_e(m)$) be the total number of parts, counted with
multiplicity, over the $n$-color partitions of $m$ having an odd (resp. even) number of parts.
Then, as formal power series in $q$ with rational coefficients,
$$\sum_{m \ge 1} \frac{m q^m}{1 - q^m} =
\prod_{m \ge 1} (1 - q^m)^m \sum_{m \ge 0} \bigl(T_o(m) + T_e(m)\bigr) q^m$$
and
$$\sum_{m \ge 1} \frac{m q^m}{1 + q^m} =
\prod_{m \ge 1} (1 + q^m)^m \sum_{m \ge 0} \bigl(T_o(m) - T_e(m)\bigr) q^m.$$

Source: Shruti Sharma and Amandeep Kaur, *Enumerating Parts of n-Color Partitions*,
INTEGERS 25 (2025), Article A94, Theorem 3 (`integers-2025-A94-thm-3`). -/
public theorem nColor_totalParts_generatingFunction :
    (∑' m : ℕ, ((m + 1 : ℕ) : ℚ⟦X⟧) * X ^ (m + 1) * (1 - X ^ (m + 1))⁻¹ =
        (∏' m : ℕ, (1 - X ^ (m + 1)) ^ (m + 1) : ℚ⟦X⟧) *
          PowerSeries.mk fun n =>
            ((∑ s ∈ (nColorPartitions n).filter (fun s => Odd s.card), s.card : ℕ) : ℚ) +
              ((∑ s ∈ (nColorPartitions n).filter (fun s => Even s.card), s.card : ℕ) : ℚ)) ∧
      ∑' m : ℕ, ((m + 1 : ℕ) : ℚ⟦X⟧) * X ^ (m + 1) * (1 + X ^ (m + 1))⁻¹ =
        (∏' m : ℕ, (1 + X ^ (m + 1)) ^ (m + 1) : ℚ⟦X⟧) *
          PowerSeries.mk fun n =>
            ((∑ s ∈ (nColorPartitions n).filter (fun s => Odd s.card), s.card : ℕ) : ℚ) -
              ((∑ s ∈ (nColorPartitions n).filter (fun s => Even s.card), s.card : ℕ) : ℚ) := by
  constructor
  · have h := nColor_partsFilter_generatingFunction (fun _ => True)
    simp only [ite_true, Multiset.filter_true] at h
    rw [h]
    congr 1
    ext n
    simp only [coeff_mk, Nat.cast_sum]
    simpa only [Nat.not_odd_iff_even] using
      (sum_filter_add_sum_filter_not (nColorPartitions n) (fun s => Odd s.card)
        (fun s => (s.card : ℚ))).symm
  · rw [signed_limit]
    congr 1
    ext n
    simp only [coeff_mk, Nat.cast_sum, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    rcases Nat.even_or_odd s.card with he | ho
    · simp [signedParts, he.neg_one_pow, he, Nat.not_odd_iff_even.mpr he]
    · simp [signedParts, ho.neg_one_pow, ho, Nat.not_even_iff_odd.mpr ho]

end MetaMathlibExt
