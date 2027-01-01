/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.AperySumsDefs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Defs
import MathlibExt.NumberTheory.OeisA357960.BinomialMoments
import MathlibExt.NumberTheory.OeisA357960.Moments
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Binomial products modulo the fifth power of a prime

Pairing opposite shifts leaves factors $1-(p/k)^2$. In each interior summand, only the
first correction of that product contributes. On summing, the correction is proportional
to the sum of the pairwise products of squared reciprocals, which vanishes.
-/

namespace MathlibExt.NumberTheory.AperyCongruences

open Finset MathlibExt.NumberTheory.AperySumsWanted

private abbrev R (p : ℕ) := ZMod (p ^ 5)
private abbrev x (p j : ℕ) : R p := p * ((j + 1 : ℕ) : R p)⁻¹
private abbrev lower (p j : ℕ) : R p := (-1) ^ j * (p - 1).choose j
private abbrev upper (p j : ℕ) : R p := (p + j).choose j
private abbrev coeff (p j : ℕ) : R p := (-1) ^ j * p.choose (j + 1)
private abbrev pair (p j : ℕ) : R p := lower p j * upper p j
private abbrev squares (p n : ℕ) : R p := ∑ j ∈ range n, x p j ^ 2
private abbrev cross (p n : ℕ) : R p := ∑ j ∈ range n, x p j ^ 2 * squares p j

private lemma nil_five (p : ℕ) : (p : R p) ^ 5 = 0 := by
  exact_mod_cast ZMod.natCast_self (p ^ 5)

private lemma inv_index {p j : ℕ} (hp : p.Prime) (hj : j < p - 1) :
    ((j + 1 : ℕ) : R p) * ((j + 1 : ℕ) : R p)⁻¹ = 1 :=
  ZMod.coe_mul_inv_eq_one _ ((Nat.coprime_of_lt_prime (by omega) (by omega) hp).symm.pow_right 5)

private lemma lower_step {p j : ℕ} (hp : p.Prime) (hj : j < p - 1) :
    lower p (j + 1) = (1 - x p j) * lower p j := by
  have hb := congrArg (Nat.cast : ℕ → R p) (Nat.choose_succ_right_eq (p - 1) j)
  have hsub : (p - 1 - j : ℕ) + (j + 1) = p := by omega
  have hc := congrArg (Nat.cast : ℕ → R p) hsub
  simp only [Nat.cast_add] at hc
  simp only [Nat.cast_mul, Nat.cast_add] at hb
  have hu := inv_index hp hj
  dsimp only [lower, x]
  simp only [pow_succ, Nat.cast_add] at *
  grind only

private lemma shifted_step {p j : ℕ} (hp : p.Prime) (hj : j < p - 1) :
    ((p + j).choose (j + 1) : R p) = x p j * upper p j := by
  have hb := congrArg (Nat.cast : ℕ → R p) (Nat.choose_succ_right_eq (p + j) j)
  simp only [Nat.cast_mul, Nat.add_sub_cancel] at hb
  have hu := inv_index hp hj
  dsimp only [x, upper]
  grind only

private lemma upper_step {p j : ℕ} (hp : p.Prime) (hj : j < p - 1) :
    upper p (j + 1) = (1 + x p j) * upper p j := by
  have h := shifted_step hp hj
  dsimp only [upper] at *
  rw [← Nat.add_assoc, Nat.choose_succ_succ', Nat.cast_add, h]
  ring

private lemma coeff_step {p j : ℕ} (hp : p.Prime) (hj : j < p - 1) :
    coeff p j = x p j * lower p j := by
  have hb := congrArg (Nat.cast : ℕ → R p) (Nat.add_one_mul_choose_eq (p - 1) j)
  rw [Nat.sub_add_cancel hp.pos] at hb
  simp only [Nat.cast_mul] at hb
  have hu := inv_index hp hj
  dsimp only [coeff, x, lower]
  grind only

private lemma pair_step {p j : ℕ} (hp : p.Prime) (hj : j < p - 1) :
    pair p (j + 1) = (1 - x p j ^ 2) * pair p j := by
  dsimp only [pair]
  rw [lower_step hp hj, upper_step hp hj]
  ring

private lemma lower_mul {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : n ≤ p - 1) :
    ∃ a : R p, lower p n = 1 + p * a := by
  induction n with
  | zero => exact ⟨0, by simp [lower]⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih (by omega)
    rw [lower_step hp (by omega : n < p - 1), ha]
    exact ⟨a - ((n + 1 : ℕ) : R p)⁻¹ * (1 + p * a), by dsimp only [x]; ring⟩

private lemma squares_multiple (p n : ℕ) : (p : R p) ^ 2 ∣ squares p n := by
  simp only [squares, x, mul_pow, ← mul_sum, dvd_mul_right]

private lemma cross_multiple (p n : ℕ) : (p : R p) ^ 4 ∣ cross p n := by
  apply Finset.dvd_sum
  intro j _
  obtain ⟨a, ha⟩ := squares_multiple p j
  rw [ha]
  exact ⟨((j + 1 : ℕ) : R p)⁻¹ ^ 2 * a, by dsimp only [x]; ring⟩

private lemma pair_expand {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : n ≤ p - 1) :
    pair p n = 1 - squares p n + cross p n := by
  induction n with
  | zero => simp [pair, squares, cross, lower, upper]
  | succ n ih =>
    rw [pair_step hp (by omega : n < p - 1), ih (by omega)]
    rw [show squares p (n + 1) = squares p n + x p n ^ 2 from sum_range_succ ..]
    rw [show cross p (n + 1) = cross p n + x p n ^ 2 * squares p n from sum_range_succ ..]
    obtain ⟨a, ha⟩ := cross_multiple p n
    rw [ha]
    have h5 := nil_five p
    dsimp only [x]
    grind only

private lemma double_cross (p n : ℕ) : 2 * cross p n =
    squares p n ^ 2 - ∑ j ∈ range n, x p j ^ 4 := by
  induction n with
  | zero => simp [cross, squares]
  | succ n ih =>
    rw [show squares p (n + 1) = squares p n + x p n ^ 2 from sum_range_succ ..,
      show cross p (n + 1) = cross p n + x p n ^ 2 * squares p n from sum_range_succ ..,
      sum_range_succ (fun j ↦ x p j ^ 4)]
    linear_combination ih

private lemma sign_sq (p j : ℕ) : ((-1 : R p) ^ j) ^ 2 = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  simp

private lemma left_term {p j : ℕ} (hp : p.Prime) (hj : j < p - 1) :
    ((p - 1).choose (j + 1) : R p) ^ 2 * ((p - 1 + (j + 1)).choose (j + 1) : R p) ^ 2 =
      x p j ^ 2 - 2 * x p j ^ 3 + x p j ^ 4 - 2 * x p j ^ 2 * squares p j := by
  have hl : lower p (j + 1) ^ 2 = ((p - 1).choose (j + 1) : R p) ^ 2 := by
    rw [lower, mul_pow, sign_sq, one_mul]
  rw [show p - 1 + (j + 1) = p + j by omega, ← hl, lower_step hp hj, shifted_step hp hj]
  calc
    _ = x p j ^ 2 * (1 - x p j) ^ 2 * pair p j ^ 2 := by dsimp only [pair]; ring
    _ = _ := by
      rw [pair_expand hp j hj.le]
      obtain ⟨a, ha⟩ := squares_multiple p j
      obtain ⟨b, hb⟩ := cross_multiple p j
      rw [ha, hb]
      have h5 := nil_five p
      dsimp only [x]
      grind only

private lemma right_term {p j : ℕ} (hp : p.Prime) (hj : j < p - 1) :
    (p.choose (j + 1) : R p) ^ 2 * upper p (j + 1) =
      coeff p j * x p j + coeff p j * x p j ^ 2 - x p j ^ 2 * squares p j := by
  have hc : coeff p j ^ 2 = (p.choose (j + 1) : R p) ^ 2 := by
    rw [coeff, mul_pow, sign_sq, one_mul]
  rw [← hc, upper_step hp hj, coeff_step hp hj]
  calc
    _ = x p j ^ 2 * lower p j * (1 + x p j) * pair p j := by dsimp only [pair]; ring
    _ = _ := by
      rw [pair_expand hp j hj.le]
      obtain ⟨a, ha⟩ := squares_multiple p j
      obtain ⟨b, hb⟩ := cross_multiple p j
      obtain ⟨c, hc'⟩ := lower_mul hp j hj.le
      rw [ha, hb, hc']
      have h5 := nil_five p
      dsimp only [x]
      grind only

private lemma left_sum {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) :
    (aperyZetaThree (p - 1) : R p) = 1 + squares p (p - 1) := by
  let n := p - 1
  obtain ⟨hq, h4⟩ := even_moments hp h7
  obtain ⟨a, ha⟩ := hq
  have h3 := (odd_moments hp h7).1
  have hz := double_cross p n
  have h5 := nil_five p
  have hc : 2 * cross p n = 0 := by
    rw [hz, show squares p n = _ from ha, h4]
    grind only
  unfold aperyZetaThree
  rw [Nat.cast_sum, sum_range_succ']
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.choose_zero_right, Nat.cast_one, one_pow, mul_one]
  rw [sum_congr rfl (fun j hj ↦ left_term hp (mem_range.mp hj))]
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, h3, h4, mul_zero, sub_zero, add_zero]
  change squares p n - (∑ j ∈ range n, 2 * x p j ^ 2 * squares p j) + 1 = _
  simp only [mul_assoc, ← mul_sum]
  linear_combination -hc

private lemma upper_endpoint {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) :
    upper p p = 2 * pair p (p - 1) := by
  let n := p - 1
  have he : Even n := by obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega); exact ⟨t, by omega⟩
  have hl : lower p n = 1 := by simp [lower, n, he.neg_one_pow (α := R p)]
  change upper p p = 2 * (lower p n * upper p n)
  rw [hl, one_mul]
  have hc := Nat.choose_mul_right (m := 2) hp.ne_zero
  dsimp only [upper]
  rw [← two_mul, hc, Nat.cast_mul, Nat.cast_ofNat,
    show 2 * p - 1 = p + n by dsimp [n]; omega]

/-- **Linear Apéry corrections.** For primes $p\ge7$, write $B$ and $A$ for the Apéry
numbers associated with $\zeta(3)$ and $\zeta(2)$, respectively. Modulo $p^5$, the
correction $B(p-1)-1$ is a multiple of $p^3$ and $2(A(p)-3)=-5(B(p-1)-1)$.

Source: [P. Bala, *A357960* (Conjecture 1)][oeisA357960] for the target; derived here. -/
public theorem linear_corrections {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) :
    ∃ a : ZMod (p ^ 5), (aperyZetaThree (p - 1) : ZMod (p ^ 5)) =
      1 + (p : ZMod (p ^ 5)) ^ 3 * a ∧ 2 * ((aperyZetaTwo p : ZMod (p ^ 5)) - 3) =
        -5 * ((p : ZMod (p ^ 5)) ^ 3 * a) := by
  let n := p - 1
  have hlast : n + 1 = p := Nat.sub_add_cancel hp.pos
  obtain ⟨⟨a, ha⟩, h4⟩ := even_moments hp h7
  obtain ⟨h3, h1⟩ := odd_moments hp h7
  obtain ⟨hb1, hb2⟩ := binomial_moments hp (by omega)
  have h5 := nil_five p
  have hq : squares p n = (p : R p) ^ 3 * a := ha
  have hq2 : squares p n ^ 2 = 0 := by rw [hq]; grind only
  have hcross : 2 * cross p n = 0 := by rw [double_cross, hq2, h4, sub_self]
  refine ⟨a, (left_sum hp h7).trans (congrArg (1 + ·) hq), ?_⟩
  have he : upper p p = 2 * (1 - squares p n + cross p n) :=
    (upper_endpoint hp (by omega)).trans (congrArg (2 * ·) (pair_expand hp n le_rfl))
  have hr : (aperyZetaTwo p : R p) = (∑ j ∈ range n,
      (coeff p j * x p j + coeff p j * x p j ^ 2 - x p j ^ 2 * squares p j)) + 1 + upper p p := by
    unfold aperyZetaTwo
    rw [Nat.cast_sum, sum_range_succ, ← congrArg range hlast, sum_range_succ']
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.choose_self, Nat.cast_one, one_pow, one_mul,
      Nat.choose_zero_right]
    rw [sum_congr rfl (fun j hj ↦ right_term hp (mem_range.mp hj))]
  have hs : (2 : R p) * (∑ j ∈ range n, x p j) = -squares p n := by linear_combination h1
  have hu : IsUnit (2 : R p) := (ZMod.isUnit_iff_coprime 2 _).mpr
    ((Nat.coprime_of_lt_prime (by decide) (by omega) hp).symm.pow_right 5)
  have hs2 : (∑ j ∈ range n, x p j) ^ 2 = 0 := by
    apply hu.pow 2 |>.mul_right_inj.mp
    linear_combination (2 * (∑ j ∈ range n, x p j) - squares p n) * hs + hq2
  change (∑ j ∈ range n, coeff p j * x p j) = _ at hb1
  change 2 * (∑ j ∈ range n, coeff p j * x p j ^ 2) = _ at hb2
  simp only [sum_sub_distrib, sum_add_distrib] at hr
  change (aperyZetaTwo p : R p) = (_ + _ - cross p n) + 1 + upper p p at hr
  rw [hb1, he] at hr
  linear_combination 2 * hr + hb2 + hs2 + 2 * hs + hcross - 5 * hq

end MathlibExt.NumberTheory.AperyCongruences
