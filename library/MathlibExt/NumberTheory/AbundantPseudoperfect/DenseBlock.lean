/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.AbundantPseudoperfect.DivisorExtension
public import MathlibExt.NumberTheory.AbundantPseudoperfect.ResidueFill
import Mathlib.Tactic

/-!
# A block of primes with many attainable sums

For `u ≥ 16` and at least `u ^ 19` primes in `[u ^ 20, u ^ 21]`, use three disjoint
groups of pair products. The first supplies a progression to combine
with the single primes. The second widens the interval, and the third
gives enough width to begin adjoining products of three primes.
-/

open scoped ArithmeticFunction.sigma

namespace MathlibExt.NumberTheory.AbundantPseudoperfect

variable {P V : Finset ℕ} {u : ℕ}

/-- Absorb a coefficient at most the base using one step of
`Nat.pow_le_pow_right`. -/
private lemma absorb {a i j : ℕ} (hu : 16 ≤ u) (ha : a ≤ 16) (h : i < j) :
    a * u ^ i ≤ u ^ j := by
  calc
    _ ≤ u * u ^ i := Nat.mul_le_mul_right _ (ha.trans hu)
    _ = u ^ (i + 1) := (pow_succ' ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) h

/-- A lower bound from `Nat.choose_two_right` when the set has at least two elements. -/
private lemma pairs_lower {n t : ℕ} (hn : 2 ≤ n) (h : 4 * t ≤ n ^ 2) :
    t ≤ n.choose 2 := by
  rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by decide)]
  have h' := Nat.mul_le_mul_left n (show n ≤ 2 * (n - 1) by omega)
  nlinarith only [h, h']

private lemma pair_interval (hu : 16 ≤ u)
    (hp : ∀ p ∈ P, Nat.Prime p) (hb : ∀ p ∈ P, u ^ 20 ≤ p ∧ p ≤ u ^ 21)
    (hc : u ^ 19 ≤ P.card) (hV : ∀ x ∈ V, u ^ 40 ≤ x ∧ x ≤ u ^ 42)
    (hn : 4 * u ^ 37 ≤ V.card) (hne : Disjoint P V) :
    ∃ l w, Cover (P ∪ V) l w ∧ l ≤ u ^ 80 ∧ u ^ 77 ≤ w := by
  have hu' : 1 < u := by omega
  obtain ⟨T, ht, hct⟩ := Finset.exists_subset_card_eq (show u ^ 37 ≤ V.card by omega)
  have hvt := Finset.card_sdiff_of_subset ht
  obtain ⟨R, hr, hcr⟩ :=
    Finset.exists_subset_card_eq (show u ^ 37 ≤ (V \ T).card by omega)
  let S := (V \ T) \ R
  have hrs : S.card = (V \ T).card - R.card := Finset.card_sdiff_of_subset hr
  have hs : S ⊆ V := Finset.sdiff_subset.trans Finset.sdiff_subset
  have hps : ∀ p ∈ P, Nat.Prime p ∧ u ^ 6 < p ∧ p ≤ u ^ 21 := by
    intro p h
    exact ⟨hp p h, (Nat.pow_lt_pow_right hu' (by decide : 6 < 20)).trans_le
      (hb p h).1, (hb p h).2⟩
  have hsmall : ∀ x ∈ V, x < u ^ 43 := fun x h ↦
    (hV x h).2.trans_lt (Nat.pow_lt_pow_right hu' (by decide))
  obtain ⟨l, hl, hlc⟩ := seed_interval (H := u ^ 37) (m := u ^ 30) (w := u ^ 29)
    (S := S) (by positivity : 0 < u ^ 6)
    (by rw [← pow_add]; exact fun x h ↦ hsmall x (hs h))
    (by norm_num only [← pow_add]
        have := absorb hu (by decide : 2 ≤ 16) (by decide : 36 < 37)
        omega) hps
    (by rw [← pow_add]; exact (Nat.pow_le_pow_right (by omega) (by decide)).trans hc)
    (hne.mono_right hs)
    (by norm_num only [← pow_add]
        have := absorb hu (by decide : 2 ≤ 16) (by decide : 29 < 30)
        have := Nat.pow_le_pow_right (show 0 < u by omega) (by decide : 27 ≤ 29)
        omega)
  have hd : Disjoint (P ∪ S) R := Finset.disjoint_union_left.mpr
    ⟨hne.mono_right (hr.trans Finset.sdiff_subset), Finset.sdiff_disjoint⟩
  obtain ⟨L, hL, hLc⟩ := hlc.widen (H := u ^ 14) (k := u ^ 36) hd
    (by positivity : 0 < u ^ 20) (by positivity : 0 < u ^ 29) (by omega)
    (by rw [← pow_add]; exact fun x h ↦ hsmall x (Finset.sdiff_subset (hr h)))
    (by norm_num only [← pow_add]
        have := absorb hu (by decide : 3 ≤ 16) (by decide : 36 < 37)
        have := Nat.pow_le_pow_right (show 0 < u by omega) (by decide : 34 ≤ 36)
        omega)
  rw [Finset.union_assoc, show S ∪ R = V \ T from Finset.sdiff_union_of_subset hr,
    ← pow_add, show 36 + 20 = 56 by decide] at hLc
  have hd' : Disjoint (P ∪ (V \ T)) T :=
    Finset.disjoint_union_left.mpr ⟨hne.mono_right ht, Finset.sdiff_disjoint⟩
  have hcT := hLc.extend hd' (by
    intro x hx
    obtain ⟨h₁, h₂⟩ := hV x (ht hx)
    have := Nat.pow_le_pow_right (show 0 < u by omega) (by decide : 42 ≤ 56)
    exact ⟨lt_of_lt_of_le (by positivity) h₁, by omega⟩)
  rw [Finset.union_assoc, Finset.sdiff_union_of_subset ht] at hcT
  refine ⟨L, _, hcT, ?_, ?_⟩
  · norm_num only [← pow_add] at hl hL
    have := absorb hu (by decide : 3 ≤ 16) (by decide : 79 < 80)
    have := Nat.pow_le_pow_right (show 0 < u by omega) (by decide : 27 ≤ 79)
    omega
  · have hsum : ∑ _x ∈ T, u ^ 40 ≤ ∑ x ∈ T, x :=
      Finset.sum_le_sum fun x h ↦ (hV x (ht h)).1
    rw [Finset.sum_const, smul_eq_mul, hct, ← pow_add] at hsum
    exact hsum.trans (Nat.le_add_left ..)

/-- If `u ≥ 16` and at least `u ^ 19` distinct primes lie in `[u ^ 20, u ^ 21]`,
the proper divisors of their product `a` give an interval of subset sums
starting at most at `a / u ^ 20` with width at least `a` times the sum of
the reciprocals of the primes. -/
public theorem dense_interval (hu : 16 ≤ u) (hp : ∀ p ∈ P, Nat.Prime p)
    (hb : ∀ p ∈ P, u ^ 20 ≤ p ∧ p ≤ u ^ 21) (hc : u ^ 19 ≤ P.card) :
    let a := ∏ p ∈ P, p
    ∃ l w, Cover a.properDivisors l w ∧ l * u ^ 20 ≤ a ∧
      (∑ p ∈ P, (1 : ℝ) / p) ≤ (w : ℝ) / a := by
  have hu0 : 0 < u := by omega
  have hu19 := Nat.le_self_pow (by decide : 19 ≠ 0) u
  have hcard : 4 * u ^ 37 ≤ (layer P 2).card := by
    rw [card_layer hp]
    refine le_trans ?_ (Nat.choose_le_choose 2 hc)
    apply pairs_lower (by omega)
    rw [← pow_mul, ← mul_assoc]
    exact absorb hu (by decide) (by decide)
  have hne : Disjoint P (layer P 2) := by
    refine Finset.disjoint_left.mpr fun p h h' ↦ ?_
    have he := layer_rank hp h'
    rw [(hp p h).primeFactors, Finset.card_singleton] at he
    contradiction
  have hV : ∀ x ∈ layer P 2, u ^ 40 ≤ x ∧ x ≤ u ^ 42 := by
    intro x hx
    simpa only [← pow_mul] using layer_bounds hb hx
  obtain ⟨l, w, hcov, hl, hw⟩ := pair_interval hu hp hb hc hV hcard hne
  have hb' : ∀ p ∈ P, u ^ 20 ≤ p ∧ p ≤ u * u ^ 20 := by
    rw [← pow_succ']
    exact hb
  have hpair : u ^ 3 * u ^ 20 ≤ (u ^ 18).choose 2 := by
    have := Nat.le_self_pow (by decide : 18 ≠ 0) u
    apply pairs_lower (by omega)
    rw [← pow_mul, ← pow_add]
    exact absorb hu (by decide) (by decide)
  obtain ⟨W, hW, hmass⟩ := extend_layers hu0 (by positivity) hp hb'
    ((absorb hu (by decide : 2 ≤ 16) (by decide : 18 < 19)).trans hc)
    hpair (by omega) hcov (by
      rw [← pow_succ', ← pow_mul]
      exact (Nat.pow_le_pow_right hu0 (by decide)).trans hw)
  refine ⟨l, W, hW, ?_, hmass⟩
  calc
    l * u ^ 20 ≤ u ^ 80 * u ^ 20 := Nat.mul_le_mul_right _ hl
    _ = (u ^ 20) ^ 5 := by rw [← pow_mul, ← pow_add]
    _ ≤ (u ^ 20) ^ P.card := Nat.pow_le_pow_right (by positivity) (by omega)
    _ ≤ ∏ p ∈ P, p := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod fun p h ↦ (hb p h).1

end MathlibExt.NumberTheory.AbundantPseudoperfect
