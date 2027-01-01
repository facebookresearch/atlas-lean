/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.YangChen
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Equality in the Yang–Chen bound for four terms

For four strictly increasing integers with positive capacities, suppose at least two terms are
chosen and at least two slots remain unused. If both middle capacities are one, equality holds
exactly when the outer gaps agree; otherwise, it holds exactly when all three gaps agree.

## References

* [Raj Kumar Mistri, *Subset and Subsequence Sums with Bounded Numbers of Terms*
  (Theorem 5, p. 5)][mistri2024bounded].
-/

namespace MetaMathlibExt

-- The indices of the increasing tuple in a progression run either forward or backward.
private lemma affine_of_range_isAP {a : Fin 4 → ℤ} (ha : StrictMono a)
    (hap : (Set.range a).IsAPOfLength 4) : ∃ b d : ℤ, ∀ i, a i = b + (i.val : ℤ) * d := by
  obtain ⟨b, d, hA⟩ := hap.eq
  have hterm (i : Fin 4) : ∃ j : Fin 4, a i = b + (j.val : ℤ) * d := by
    have hi := Set.mem_range_self (f := a) i
    rw [hA] at hi
    obtain ⟨n, hn, he⟩ := hi
    exact ⟨⟨n, by exact_mod_cast hn⟩, by simpa only [nsmul_eq_mul] using he.symm⟩
  choose f hf using hterm
  have hmul {i j : Fin 4} (hij : i < j) : (f i).val * d < (f j).val * d := by
    have hlt := ha hij
    rw [hf i, hf j] at hlt
    exact lt_of_add_lt_add_left hlt
  rcases le_total 0 d with hd | hd
  · have hm : StrictMono f := fun _ _ hij => Int.ofNat_lt.mp (lt_of_mul_lt_mul_right (hmul hij) hd)
    exact ⟨b, d, by simpa only [hm.eq_id, id_eq] using hf⟩
  · have hm : StrictAnti f := fun _ _ hij =>
      Int.ofNat_lt.mp (lt_of_mul_lt_mul_of_nonpos_right (hmul hij) hd)
    have hrev (i : Fin 4) : f i = i.rev := by
      simpa using congrFun (hm.comp Fin.rev_strictAnti).eq_id i.rev
    refine ⟨b + 3 * d, -d, fun i => ?_⟩
    rw [hf, hrev]
    have hi : (i.rev.val : ℤ) = 3 - i.val := by rw [Fin.val_rev]; omega
    rw [hi, sub_mul, mul_neg]
    omega

-- Equal successive gaps give the increasing enumeration of the progression.
private lemma range_isAP_of_gaps {a : Fin 4 → ℤ} (ha : StrictMono a)
    (h₁ : a 1 - a 0 = a 2 - a 1) (h₂ : a 1 - a 0 = a 3 - a 2) :
    (Set.range a).IsAPOfLength 4 := by
  let d := a 1 - a 0
  have hterm (i : Fin 4) : a i = a 0 + i.val • d := by
    fin_cases i <;> simp [d] <;> omega
  refine ⟨a 0, d, ?_, ?_⟩
  · rw [ENat.card_congr (Equiv.ofInjective _ ha.injective).symm,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    rfl
  · ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, by exact_mod_cast i.isLt, (hterm i).symm⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨⟨n, by exact_mod_cast hn⟩, hterm _⟩

-- With binary middle coefficients, the index sum is three times the number of terms in
-- the last two positions, plus the difference of the two middle coefficients (−1, 0 or 1).
private lemma card_eq_of_outer_gaps {a : Fin 4 → ℤ} {r : Fin 4 → ℕ} {h : ℕ}
    (ha : StrictMono a) (hr : ∀ i, 0 < r i) (hh : 0 < h) (hcap : h < ∑ i, r i)
    (hr₁ : r 1 = 1) (hr₂ : r 2 = 1) (hgap : a 1 - a 0 = a 3 - a 2) :
    ((generalizedHFoldSumset a r h).card : ℤ) = yangChenBound r h := by
  apply (YangChen.card_eq_iff_weight_eq ha hr hh hcap).2
  intro s t hs ht es et hw
  have hlen := es.trans et.symm
  simp only [Fin.sum_univ_four] at hlen hw ⊢
  have hmass : (s 0 : ℤ) + s 1 + s 2 + s 3 = (t 0 : ℤ) + t 1 + t 2 + t 3 := by
    exact_mod_cast hlen
  change 0 * (s 0 : ℤ) + 1 * s 1 + 2 * s 2 + 3 * s 3 =
    0 * (t 0 : ℤ) + 1 * t 1 + 2 * t 2 + 3 * t 3 at hw
  have hlast : (s 2 : ℤ) + s 3 = (t 2 : ℤ) + t 3 := by
    have delta (u : Fin 4 → ℕ) (hu : u ≤ r) : -1 ≤ (u 1 : ℤ) - u 2 ∧ (u 1 : ℤ) - u 2 ≤ 1 := by
      have h₁ : u 1 ≤ 1 := (hu 1).trans_eq hr₁
      have h₂ : u 2 ≤ 1 := (hu 2).trans_eq hr₂
      omega
    have e : 3 * ((s 2 : ℤ) + s 3 - ((t 2 : ℤ) + t 3)) =
        ((t 1 : ℤ) - t 2) - ((s 1 : ℤ) - s 2) := by omega
    obtain ⟨hslo, hshi⟩ := delta s hs
    obtain ⟨htlo, hthi⟩ := delta t ht
    omega
  have hodd : (s 1 : ℤ) + s 3 = (t 1 : ℤ) + t 3 := by omega
  rw [show a 3 = a 1 + a 2 - a 0 by omega]
  linear_combination a 0 * hmass + (a 1 - a 0) * hodd + (a 2 - a 0) * hlast

-- On a progression the value of a sum is affine in its index sum at fixed length.
private lemma card_eq_of_range_isAP {a : Fin 4 → ℤ} {r : Fin 4 → ℕ} {h : ℕ}
    (ha : StrictMono a) (hr : ∀ i, 0 < r i) (hh : 0 < h) (hcap : h < ∑ i, r i)
    (hap : (Set.range a).IsAPOfLength 4) :
    ((generalizedHFoldSumset a r h).card : ℤ) = yangChenBound r h := by
  obtain ⟨b, d, hterm⟩ := affine_of_range_isAP ha hap
  apply (YangChen.card_eq_iff_weight_eq ha hr hh hcap).2
  intro s t _ _ es et hw
  have value (u : Fin 4 → ℕ) (hu : ∑ i, u i = h) :
      ∑ i, a i * u i = b * h + (∑ i, (i.val : ℤ) * u i) * d := by
    simp only [hterm, add_mul, mul_right_comm _ d, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, ← Nat.cast_sum, hu]
  rw [value s es, value t et, hw]

/-- **Yang–Chen inverse theorem for four terms.** Let $a_0 < a_1 < a_2 < a_3$ be integers,
$A = \{a_0, a_1, a_2, a_3\}$, $\bar r = (r_0, r_1, r_2, r_3)$ positive integers and $h \ge 2$ an
integer with $h \le r_0 + r_1 + r_2 + r_3 - 2$, and let $L(\bar r, h)$ be the Yang–Chen bound.
If $r_1 = r_2 = 1$, then the generalized $h$-fold sumset $h^{(\bar r)}A$ has exactly
$L(\bar r, h)$ elements if and only if $a_1 - a_0 = a_3 - a_2$. If $r_1 \ge 2$ or $r_2 \ge 2$,
then $h^{(\bar r)}A$ has exactly $L(\bar r, h)$ elements if and only if $A$ is an arithmetic
progression of length $4$.

Source: Raj Kumar Mistri, *Subset and Subsequence Sums with Bounded Numbers of Terms*, INTEGERS 24
(2024), Article A116, Theorem 5 (Yang and Chen) (`integers-2024-A116-thm-5`). -/
public theorem yangChen_card_generalizedHFoldSumset_eq_four (a : Fin 4 → ℤ)
    (ha : StrictMono a) (r : Fin 4 → ℕ) (hr : ∀ i, 0 < r i) (h : ℕ) (hh : 2 ≤ h)
    (hhr : h + 2 ≤ r 0 + r 1 + r 2 + r 3) :
    (r 1 = 1 → r 2 = 1 → (((generalizedHFoldSumset a r h).card : ℤ) = yangChenBound r h ↔
      a 1 - a 0 = a 3 - a 2)) ∧
    (2 ≤ r 1 ∨ 2 ≤ r 2 → (((generalizedHFoldSumset a r h).card : ℤ) = yangChenBound r h ↔
      (Set.range a).IsAPOfLength 4)) := by
  have hcap : h + 2 ≤ ∑ i, r i := by rwa [Fin.sum_univ_four]
  have outer (hc : ((generalizedHFoldSumset a r h).card : ℤ) = yangChenBound r h) :
      a 1 - a 0 = a 3 - a 2 :=
    YangChen.gap_eq_of_card_eq ha hr hh hcap hc rfl rfl (by decide)
      (fun he => absurd he (by decide))
  constructor
  · intro hr₁ hr₂
    exact ⟨outer, card_eq_of_outer_gaps ha hr (by omega) (by omega) hr₁ hr₂⟩
  · intro hmid
    refine ⟨fun hc => ?_, card_eq_of_range_isAP ha hr (by omega) (by omega)⟩
    apply range_isAP_of_gaps ha _ (outer hc)
    rcases hmid with h₁ | h₂
    · exact YangChen.gap_eq_of_card_eq ha hr hh hcap hc rfl rfl le_rfl (fun _ => h₁)
    · have he : a 2 - a 1 = a 3 - a 2 :=
        YangChen.gap_eq_of_card_eq ha hr hh hcap hc rfl rfl le_rfl (fun _ => h₂)
      exact (outer hc).trans he.symm

end MetaMathlibExt
