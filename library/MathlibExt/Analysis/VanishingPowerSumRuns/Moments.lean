/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Consecutive vanishing moments and the products of pairwise differences

Multiplying the weights by one linear factor consumes one vanishing moment.
Choosing the factors to exclude all but two indices makes the weighted
products of pairwise differences equal. At the distinguished value 1,
a separate argument excludes repeated copies of 1 before any cancellation.

Two runs then give roots of unity. Reversing and conjugating a run gives
another system of weights with the same normalization. Comparing those
weights gives the squared identity used by the polynomial argument.

## References

* ATLAS, *Tijdeman's theorem on runs of vanishing power sums*.
* T. F. Bloom, [Erdős Problem 974](https://www.erdosproblems.com/974).
-/

open Finset
open scoped ComplexConjugate

namespace MathlibExt.Analysis.TuranRuns

variable {n k l : ℕ} {z w : Fin (n + 1) → ℂ}

/-- A block of n vanishing power sums, starting at k, for n + 1 entries. -/
@[expose] public def Run (z : Fin (n + 1) → ℂ) (k : ℕ) : Prop :=
  ∀ j < n, ∑ i, z i ^ (k + j) = 0

/-- The product of the differences between one entry and all the other entries. -/
@[expose] public noncomputable def cofactor (z : Fin (n + 1) → ℂ) (i : Fin (n + 1)) : ℂ :=
  ∏ j ∈ univ.erase i, (z i - z j)

private def Vanishes (z w : Fin (n + 1) → ℂ) : Prop :=
  ∀ j < n, ∑ i, w i * z i ^ j = 0

private lemma weights (h : Run z k) : Vanishes z (fun i => z i ^ k) := by
  intro j hj
  simpa only [pow_add] using h j hj

private lemma eliminate (h : Vanishes z w) (s : Finset (Fin (n + 1))) (j : ℕ)
    (hj : j + s.card < n) :
    ∑ i, w i * z i ^ j * ∏ a ∈ s, (z i - z a) = 0 := by
  induction s using Finset.induction_on generalizing j with
  | empty => simpa using h j (by simpa using hj)
  | @insert a s ha ih =>
    rw [card_insert_of_notMem ha] at hj
    calc
      _ = (∑ i, w i * z i ^ (j + 1) * ∏ b ∈ s, (z i - z b)) -
          (∑ i, w i * z i ^ j * ∏ b ∈ s, (z i - z b)) * z a := by
        rw [sum_mul, ← sum_sub_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [prod_insert ha, pow_succ]
        ring
      _ = 0 := by rw [ih (j + 1) (by omega), ih j (by omega), zero_mul, sub_zero]

private lemma omit_factors (h : Vanishes z w) {s : Finset (Fin (n + 1))} (hs : s.card < n) :
    ∑ i, w i * ∏ a ∈ s, (z i - z a) = 0 := by
  simpa only [pow_zero, mul_one] using eliminate h s 0 (by simpa using hs)

-- Every copy of 1 contributes the same nonzero term. If there were at least
-- two copies, the remaining indices would fit into the elimination product.
private lemma unique_one (h0 : z 0 = 1) (hk : Run z k) {i : Fin (n + 1)} (hi : i ≠ 0) :
    z i ≠ 1 := by
  intro he
  let s := univ.filter (fun a => z a = 1)
  let t := univ \ s
  have hs0 : 0 ∈ s := mem_filter.mpr ⟨mem_univ _, h0⟩
  have hs : 1 < s.card := one_lt_card.mpr
    ⟨i, mem_filter.mpr ⟨mem_univ _, he⟩, 0, hs0, hi⟩
  have ht : t.card < n := by
    have hcard : t.card + s.card = n + 1 :=
      (card_sdiff_add_card_eq_card (subset_univ s)).trans (card_fin _)
    omega
  let p := ∏ a ∈ t, (1 - z a)
  have hp : p ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun a ha => sub_ne_zero.mpr fun h => ?_
    exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨mem_univ _, h.symm⟩)
  let f := fun b => z b ^ k * ∏ a ∈ t, (z b - z a)
  have hsum : ∑ b, f b = 0 := omit_factors (weights hk) ht
  have hrest : ∑ b ∈ s, f b = ∑ b, f b := by
    refine sum_subset (subset_univ s) fun b hb hbs => ?_
    have hbt : b ∈ t := mem_sdiff.mpr ⟨hb, hbs⟩
    unfold f
    have heq : ∏ a ∈ t, (z b - z a) = 0 := prod_eq_zero hbt (sub_self _)
    rw [heq, mul_zero]
  have hev : ∑ b ∈ s, f b = ∑ _b ∈ s, p := by
    refine sum_congr rfl fun b hb => ?_
    have hb1 : z b = 1 := (mem_filter.mp hb).2
    simp only [f, p, hb1, one_pow, one_mul]
  rw [← hrest, hev, sum_const, nsmul_eq_mul] at hsum
  have hc : (s.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact (mul_ne_zero hc hp) hsum

private lemma balanced (h : Vanishes z w) (hw : w 0 = 1) (i : Fin (n + 1)) :
    w i * cofactor z i = cofactor z 0 := by
  by_cases hi : i = 0
  · rw [hi, hw, one_mul]
  have hi' : i ∈ (univ : Finset (Fin (n + 1))).erase 0 := by simp [hi]
  have h0' : 0 ∈ (univ : Finset (Fin (n + 1))).erase i := by simp [Ne.symm hi]
  let s := ((univ : Finset (Fin (n + 1))).erase 0).erase i
  have hs : s.card < n := by
    have hcard : (univ.erase (0 : Fin (n + 1))).card = n := by
      rw [card_erase_of_mem (mem_univ _), card_fin, Nat.add_sub_cancel]
    exact (card_erase_lt_of_mem hi').trans_eq hcard
  let f := fun b => w b * ∏ a ∈ s, (z b - z a)
  have hsum : ∑ b, f b = 0 := omit_factors h hs
  have hz : ∑ b ∈ s, f b = 0 := by
    refine sum_eq_zero fun b hb => ?_
    unfold f
    have heq : ∏ a ∈ s, (z b - z a) = 0 := prod_eq_zero hb (sub_self _)
    rw [heq, mul_zero]
  rw [← sum_erase_add univ f (mem_univ 0), ← sum_erase_add _ f hi', hz, zero_add] at hsum
  dsimp only [f, s] at hsum
  rw [hw, one_mul] at hsum
  unfold cofactor
  rw [← mul_prod_erase _ _ h0', ← mul_prod_erase _ _ hi', erase_right_comm (a := i)]
  linear_combination (z i - z 0) * hsum

private lemma balance_run (h0 : z 0 = 1) (hk : Run z k) (i : Fin (n + 1)) :
    z i ^ k * cofactor z i = cofactor z 0 :=
  balanced (weights hk) (by simp [h0]) i

/-- A single block already forces all the pairwise differences to be nonzero. -/
public lemma cofactor_ne (h0 : z 0 = 1) (hk : Run z k) (i : Fin (n + 1)) :
    cofactor z i ≠ 0 := by
  have hc : cofactor z 0 ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun a ha => sub_ne_zero.mpr ?_
    rw [h0]
    exact Ne.symm (unique_one h0 hk (mem_erase.mp ha).1)
  intro hi
  apply hc
  rw [← balance_run h0 hk i, hi, mul_zero]

/-- No distinctness assumption is needed for the input tuple. -/
public lemma injective_of_run (h0 : z 0 = 1) (hk : Run z k) : Function.Injective z := by
  intro i j hij
  by_contra hne
  apply cofactor_ne h0 hk i
  exact prod_eq_zero (mem_erase.mpr ⟨Ne.symm hne, mem_univ _⟩) (sub_eq_zero.mpr hij)

/-- The separation between two starts is a common exponent for all entries. -/
public lemma root_of_two_runs (h0 : z 0 = 1) (hk : Run z k) (hl : Run z l) (hkl : k < l)
    (i : Fin (n + 1)) : z i ^ (l - k) = 1 := by
  have hc := cofactor_ne h0 hk i
  have hpow : z i ^ k ≠ 0 := by
    intro h
    apply cofactor_ne h0 hk 0
    rw [← balance_run h0 hk i, h, zero_mul]
  apply mul_left_cancel₀ hpow
  rw [mul_one, ← pow_add, Nat.add_sub_of_le hkl.le]
  exact mul_right_cancel₀ hc ((balance_run h0 hl i).trans (balance_run h0 hk i).symm)

/-- Two distinct runs place all entries on the unit circle. -/
public lemma norm_of_two_runs (h0 : z 0 = 1) (hk : Run z k) (hl : Run z l) (hkl : k < l)
    (i : Fin (n + 1)) : ‖z i‖ = 1 := by
  apply (pow_left_inj₀ (Complex.norm_nonneg _) zero_le_one (Nat.sub_ne_zero_of_lt hkl)).mp
  rw [← Complex.norm_pow, root_of_two_runs h0 hk hl hkl, one_pow]
  simpa using Complex.norm_natCast 1

-- The product of an entry and its conjugate is one. Reversing the order
-- of the original block therefore gives a second choice of normalized weights.
private lemma reverse_weights (hk : Run z k) (hu : ∀ i, z i * conj (z i) = 1) :
    Vanishes z (fun i => conj (z i ^ (k + n - 1))) := by
  intro j hj
  have hj' : n - 1 - j < n := by omega
  calc
    _ = conj (∑ i, z i ^ (k + (n - 1 - j))) := by
      rw [map_sum]
      refine sum_congr rfl fun i _ => ?_
      dsimp only
      rw [show k + n - 1 = k + (n - 1 - j) + j by omega,
        pow_add (z i) (k + (n - 1 - j)) j, map_mul, mul_assoc, map_pow _ (z i) j,
        ← mul_pow, mul_comm (conj (z i)), hu, one_pow, mul_one]
    _ = 0 := by rw [hk _ hj', map_zero]

/-- The squared Euler derivative takes a fixed multiple of the (n + 1)-st
power at all entries, with the value at 1 fixing the multiplier. -/
public lemma square_identity (h0 : z 0 = 1) (hk : Run z k) (hp : 0 < k)
    (hnorm : ∀ i, ‖z i‖ = 1) (i : Fin (n + 1)) :
    (z i * cofactor z i) ^ 2 = cofactor z 0 ^ 2 * z i ^ (n + 1) := by
  have hu (j : Fin (n + 1)) : z j * conj (z j) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one]
  have hrev := balanced (reverse_weights hk hu) (by simp [h0]) i
  have hw : z i ^ k = conj (z i ^ (k + n - 1)) :=
    mul_right_cancel₀ (cofactor_ne h0 hk i) ((balance_run h0 hk i).trans hrev.symm)
  have he : z i ^ k * z i ^ (k + n - 1) = 1 := by
    rw [hw, map_pow, ← mul_pow, mul_comm (conj (z i)), hu, one_pow]
  have hscale : (z i ^ k) ^ 2 * z i ^ (n + 1) = z i ^ 2 := by
    rw [← pow_mul, ← pow_add, show k * 2 + (n + 1) = k + (k + n - 1) + 2 by omega,
      pow_add, pow_add, he, one_mul]
  rw [← balance_run h0 hk i, mul_pow, mul_pow]
  linear_combination -(cofactor z i ^ 2) * hscale

end MathlibExt.Analysis.TuranRuns
