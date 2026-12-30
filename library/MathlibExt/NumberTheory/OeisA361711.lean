/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The Meta notice covers integration/adaptation changes and freshly written documentation.
Original software notices retain their own scope; no software license is assigned to
website or paper prose. Exact source excerpts are kept in private review evidence.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.DixonSummation

@[expose] public section

/-!
# Alternating binomial-square supercongruence

This module proves `alternating_binomial_square_prime_power_congruence_holds` for OEIS A361711.

The proof uses Dixon's identity (via `MathlibExt.Combinatorics.DixonSummation`) to get a
factorial closed form for the odd terms, then a p-adic pairing argument modulo `p^(3k)`.

Statement sources:

* https://oeis.org/A361711
* https://en.wikipedia.org/wiki/Dixon%27s_identity
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/A361711_conjecture.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/361711_10bc62a7.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/361711_10bc62a7.lean
-/

namespace MathlibExt.NumberTheory.OeisA361711Wanted

/-- 0 at n = 0, 1 at n = 1, and Σ_{k=0}^{n−2} (−1)ᵏ·C(n,k)²·C(n−2,k) for n ≥ 2. -/
def alternatingBinomialSquareSum : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => ∑ k ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ k * ((n + 2).choose k : ℤ) ^ 2 * (n.choose k : ℤ)

/-- OEIS A361711: for every prime p ≥ 5 and k ≥ 1, a(pᵏ) ≡ a(pᵏ⁻¹) (mod p^(3k)). -/
def alternating_binomial_square_prime_power_congruence : Prop :=
  ∀ p k : ℕ, p.Prime → 5 ≤ p → 1 ≤ k →
    Int.ModEq (p ^ (3 * k)) (alternatingBinomialSquareSum (p ^ k))
      (alternatingBinomialSquareSum (p ^ (k - 1)))

section Helpers

open Finset MetaMathlibExt

private def shiftedChoose (n k : ℕ) : ℕ :=
  if k = 0 then 0 else n.choose (k - 1)

private lemma choose_split (n k : ℕ) :
    (n + 1).choose k = n.choose k + shiftedChoose n k := by
  cases k with
  | zero => simp [shiftedChoose]
  | succ k => simp [shiftedChoose, Nat.choose_succ_succ, add_comm]

private lemma choose_shift_reflect (n k : ℕ) (hk : k ≤ n + 1) :
    shiftedChoose n (n + 1 - k) = n.choose k := by
  by_cases h : k ≤ n
  · have hs : n + 1 - k - 1 = n - k := by omega
    rw [shiftedChoose, ite_eq_right (by omega), hs, Nat.choose_symm h]
  · have he : k = n + 1 := by omega
    subst k
    simp [shiftedChoose]

private lemma neg_one_reflect {n k : ℕ} (hn : Odd n) (hk : k ≤ n) :
    (-1 : ℤ) ^ (n - k) = -((-1 : ℤ) ^ k) := by
  have h := hn.neg_one_pow (α := ℤ)
  rw [← Nat.sub_add_cancel hk, pow_add] at h
  apply mul_right_cancel₀ (pow_ne_zero k (by norm_num : (-1 : ℤ) ≠ 0))
  rw [h, neg_mul, ← pow_add, ← two_mul]
  simp [pow_mul]

private lemma alternating_sum_eq_zero {n : ℕ} (hn : Odd n) (f : ℕ → ℤ)
    (hf : ∀ k ≤ n, f (n - k) = f k) :
    ∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * f k = 0 := by
  let S : ℤ := ∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * f k
  have h : S = -S := by
    dsimp [S]
    conv_lhs => rw [← sum_range_reflect (fun k => (-1 : ℤ) ^ k * f k)]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun k hk => ?_
    have hkn := mem_range_succ_iff.mp hk
    rw [Nat.add_sub_cancel, neg_one_reflect hn hkn, hf k hkn, neg_mul]
  omega

-- Pascal’s identity and reflection move both squared factors to the even row.
private lemma alternating_reduction (m : ℕ) :
    2 * alternatingBinomialSquareSum (2 * m + 1) =
      ∑ k ∈ range (2 * m + 1), (-1 : ℤ) ^ k *
        ((2 * m).choose k : ℤ) ^ 2 * ((2 * m + 2).choose (k + 1) : ℤ) := by
  cases m with
  | zero => decide
  | succ m =>
    let b := 2 * (m + 1)
    let n := b + 1
    have hn : Odd n := ⟨m + 1, by omega⟩
    have hnb : n = b + 1 := rfl
    have hnb' : n = (b - 1) + 2 := by omega
    change 2 * alternatingBinomialSquareSum n = _
    have hstart : alternatingBinomialSquareSum n =
        ∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * (n.choose k : ℤ) ^ 2 *
          ((b - 1).choose k : ℤ) := by
      rw [show n + 1 = b + 1 + 1 by omega, sum_range_succ, sum_range_succ]
      simp only [Nat.choose_eq_zero_of_lt (show b - 1 < b by omega),
        Nat.choose_eq_zero_of_lt (show b - 1 < b + 1 by omega), Nat.cast_zero, mul_zero, add_zero]
      rw [hnb']
      rfl
    have hsym₁ : ∀ k ≤ n, shiftedChoose (b - 1) (n - k) = shiftedChoose (b - 1) k := by
      intro k hk
      by_cases hz : k = 0 ∨ k = n
      · have hz' : shiftedChoose (b - 1) n = 0 := by
          simp [shiftedChoose, show n ≠ 0 by omega, show n - 1 = b by omega,
            Nat.choose_eq_zero_of_lt (show b - 1 < b by omega)]
        have hzero : shiftedChoose (b - 1) 0 = 0 := by simp [shiftedChoose]
        rcases hz with rfl | rfl <;> simp only [Nat.sub_zero, Nat.sub_self, hz', hzero]
      · have hk₁ : k - 1 ≤ b - 1 := by omega
        have hs : n - k - 1 = b - 1 - (k - 1) := by omega
        simp only [shiftedChoose, ite_eq_right (show n - k ≠ 0 by omega),
          ite_eq_right (show k ≠ 0 by omega), hs, Nat.choose_symm hk₁]
    have h₁ := alternating_sum_eq_zero hn
      (fun k => (n.choose k : ℤ) ^ 2 * shiftedChoose (b - 1) k)
      (fun k hk => by rw [Nat.choose_symm hk, hsym₁ k hk])
    have h₂ := alternating_sum_eq_zero hn
      (fun k => (n.choose k : ℤ) * b.choose k * shiftedChoose b k)
      (fun k hk => by
        rw [Nat.choose_symm hk, choose_shift_reflect b k hk]
        have hr := choose_shift_reflect b (n - k) (by omega)
        change shiftedChoose b (n - (n - k)) = _ at hr
        rw [Nat.sub_sub_self hk] at hr
        rw [← hr]
        ring)
    have hmid : alternatingBinomialSquareSum n =
        ∑ k ∈ range (b + 1), (-1 : ℤ) ^ k * (b.choose k : ℤ) ^ 2 * n.choose k := by
      rw [hstart, ← add_zero (∑ k ∈ range (n + 1), _), ← h₁, ← sum_add_distrib]
      have he : ∀ k, b.choose k = (b - 1).choose k + shiftedChoose (b - 1) k := by
        intro k
        simpa only [show b - 1 + 1 = b by omega] using choose_split (b - 1) k
      simp_rw [mul_assoc, ← mul_add, ← Nat.cast_add, ← he]
      rw [← sub_zero (∑ k ∈ range (n + 1), _), ← h₂, ← sum_sub_distrib]
      rw [hnb, sum_range_succ]
      simp only [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self b), Nat.cast_zero, mul_zero,
        zero_mul, sub_zero, add_zero]
      refine sum_congr rfl fun k _ => ?_
      have hc : ((b + 1).choose k : ℤ) = (b.choose k : ℤ) + shiftedChoose b k := by
        exact_mod_cast choose_split b k
      rw [hc]
      ring
    have hrefl :
        ∑ k ∈ range (b + 1), (-1 : ℤ) ^ k * (b.choose k : ℤ) ^ 2 * n.choose (k + 1) =
        ∑ k ∈ range (b + 1), (-1 : ℤ) ^ k * (b.choose k : ℤ) ^ 2 * n.choose k := by
      rw [← sum_range_reflect (fun k => (-1 : ℤ) ^ k * (b.choose k : ℤ) ^ 2 * n.choose k)]
      refine sum_congr rfl fun k hk => ?_
      have hkb := mem_range_succ_iff.mp hk
      rw [Nat.add_sub_cancel, Nat.choose_symm hkb, show b - k = n - (k + 1) by omega,
        Nat.choose_symm (show k + 1 ≤ n by omega)]
      have hs : (-1 : ℤ) ^ (b - k) = (-1 : ℤ) ^ k := by
        apply mul_right_cancel₀ (pow_ne_zero k (by norm_num : (-1 : ℤ) ≠ 0))
        rw [← pow_add, Nat.sub_add_cancel hkb, ← pow_add, ← two_mul]
        simp [b, pow_mul]
      rw [← show b - k = n - (k + 1) by omega, hs]
    change _ = ∑ k ∈ range (b + 1), (-1 : ℤ) ^ k *
      (b.choose k : ℤ) ^ 2 * ((b + 2).choose (k + 1) : ℤ)
    rw [hmid, two_mul]
    conv_lhs => arg 1; rw [← hrefl]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    have hpas : (b + 2).choose (k + 1) = n.choose k + n.choose (k + 1) :=
      Nat.choose_succ_succ n k
    rw [hpas, Nat.cast_add, mul_add]
    ac_rfl

private lemma sign_shift (m k : ℕ) :
    (-1 : ℚ) ^ m * (-1 : ℚ) ^ ((k : ℤ) - m).natAbs = (-1 : ℚ) ^ k := by
  rw [← pow_add]
  by_cases h : m ≤ k
  · congr 1
    omega
  · rw [show m + ((k : ℤ) - m).natAbs = 2 * (m - k) + k by omega, pow_add, pow_mul]
    simp

private lemma odd_factorial_formula (m : ℕ) :
    alternatingBinomialSquareSum (2 * m + 1) * (2 * (m : ℤ) + 1) *
        (m.factorial : ℤ) ^ 3 =
      (-1 : ℤ) ^ m * ((3 * m + 1).factorial : ℤ) := by
  have hs := congrArg (fun z : ℤ => (z : ℚ)) (alternating_reduction m)
  push_cast at hs
  have hd := dixon_summation (m : ℤ) (m : ℤ) ((m : ℤ) + 1)
  have hwindow : dixonBound (m : ℤ) (m : ℤ) ((m : ℤ) + 1) = (m : ℤ) + 1 := by
    simp only [dixonBound, abs_of_nonneg (Int.natCast_nonneg m),
      abs_of_nonneg (show 0 ≤ (m : ℤ) + 1 by omega)]
    omega
  have hsum : (-1 : ℚ) ^ m * upsilon₃ (m : ℤ) (m : ℤ) ((m : ℤ) + 1) =
      ∑ k ∈ range (2 * m + 1), (-1 : ℚ) ^ k *
        ((2 * m).choose k : ℚ) ^ 2 * ((2 * m + 2).choose (k + 1) : ℚ) := by
    rw [upsilon₃, hwindow, mul_sum]
    have hsmall : Icc (-(m : ℤ)) (m : ℤ) ⊆ Icc (-((m : ℤ) + 1)) ((m : ℤ) + 1) := by
      simp only [subset_iff, mem_Icc]
      omega
    rw [← sum_subset hsmall (fun k hk hkn => ?_)]
    · symm
      refine sum_bij (fun k _ => (k : ℤ) - m) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [mem_range, mem_Icc] at hk ⊢
        omega
      · intro i _ j _ hij
        omega
      · intro j hj
        simp only [mem_Icc] at hj
        refine ⟨(j + m).toNat, mem_range.mpr (by omega), by omega⟩
      · intro k hk
        have hkm : k ≤ 2 * m := mem_range_succ_iff.mp hk
        unfold dixonSummand
        rw [show (m : ℤ) + ((k : ℤ) - m) = (k : ℤ) by omega,
          show (m : ℤ) + 1 + ((k : ℤ) - m) = ((k + 1 : ℕ) : ℤ) by omega,
          show 2 * (m : ℤ) = ((2 * m : ℕ) : ℤ) by push_cast; ring,
          show 2 * ((m : ℤ) + 1) = ((2 * m + 2 : ℕ) : ℤ) by push_cast; ring,
          intBinom_natCast hkm, intBinom_natCast (by omega : k + 1 ≤ 2 * m + 2)]
        have h := sign_shift m k
        linear_combination -((2 * m).choose k : ℚ) ^ 2 *
          ((2 * m + 2).choose (k + 1) : ℚ) * h
    · simp only [mem_Icc] at hk hkn
      unfold dixonSummand
      rcases lt_or_ge k (-(m : ℤ)) with h | h
      · rw [intBinom_of_neg_right (show (m : ℤ) + k < 0 by omega)]
        ring
      · rw [intBinom_of_lt (show 2 * (m : ℤ) < m + k by omega)]
        ring
  rw [← hsum, hd] at hs
  rw [show 2 * (m : ℤ) = ((2 * m : ℕ) : ℤ) by push_cast; ring,
    show 2 * ((m : ℤ) + 1) = ((2 * m + 2 : ℕ) : ℤ) by push_cast; ring,
    show (m : ℤ) + m + (m + 1) = ((3 * m + 1 : ℕ) : ℤ) by push_cast; ring,
    show (m : ℤ) + (m + 1) = ((2 * m + 1 : ℕ) : ℤ) by push_cast; ring,
    show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
    show (m : ℤ) + m = ((2 * m : ℕ) : ℤ) by push_cast; ring] at hs
  simp only [extFact_natCast, invFact_natCast] at hs
  have hfac (j : ℕ) : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega,
    Nat.factorial_succ (2 * m + 1), Nat.factorial_succ m] at hs
  push_cast at hs
  field_simp [hfac] at hs
  rw [Nat.factorial_succ (2 * m)] at hs
  push_cast at hs
  have hcancel : (alternatingBinomialSquareSum (2 * m + 1) : ℚ) * (2 * (m : ℚ) + 1) *
        (m.factorial : ℚ) ^ 3 = (-1 : ℚ) ^ m * ((3 * m + 1).factorial : ℚ) := by
    -- Cancel the nonzero factorials and the factor m + 1.
    apply mul_right_cancel₀ (show 2 * ((m : ℚ) + 1) * ((2 * m).factorial : ℚ) ≠ 0 by positivity)
    linear_combination hs
  apply (Int.cast_injective (α := ℚ))
  push_cast
  exact hcancel

private noncomputable def unitInvSquare {n : ℕ} (x : ZMod n) : ZMod n := by
  classical
  exact if IsUnit x then x⁻¹ ^ 2 else 0

private lemma unitInvSquare_mul {n : ℕ} {u : ZMod n} (hu : IsUnit u) (x : ZMod n) :
    u ^ 2 * unitInvSquare (u * x) = unitInvSquare x := by
  classical
  have hu' : IsUnit (u * x) ↔ IsUnit x := by
    obtain ⟨v, rfl⟩ := hu
    exact v.isUnit_units_mul x
  by_cases hx : IsUnit x
  · have hix : x⁻¹ = u * (u * x)⁻¹ := by
      apply ZMod.inv_eq_of_mul_eq_one
      rw [mul_left_comm, ← mul_assoc, ZMod.mul_inv_of_unit _ (hu'.mpr hx)]
    simp only [unitInvSquare, ite_eq_left hx, ite_eq_left (hu'.mpr hx)]
    conv_rhs => rw [hix]
    ring
  · simp [unitInvSquare, hx, hu']

private lemma unit_cast_small {p k a : ℕ} (hp : p.Prime) (hpa : a < p) (ha : 0 < a) :
    IsUnit (a : ZMod (p ^ k)) :=
  (ZMod.isUnit_iff_coprime ..).mpr
    ((hp.coprime_iff_not_dvd.mpr fun hd =>
      (not_le_of_gt hpa) (Nat.le_of_dvd ha hd)).symm.pow_right _)

-- Multiplication by 2 permutes the residues and scales inverse squares by 1/4.
private lemma sum_unitInvSquare {p k : ℕ} [NeZero (p ^ k)] (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∑ x : ZMod (p ^ k), unitInvSquare x = 0 := by
  have htwo : IsUnit (2 : ZMod (p ^ k)) := by
    exact_mod_cast unit_cast_small (a := 2) hp (by omega) (by decide)
  have hthree : IsUnit (3 : ZMod (p ^ k)) := by
    exact_mod_cast unit_cast_small (a := 3) hp (by omega) (by decide)
  let e := htwo.unit.mulLeft
  have hsum : ∑ x : ZMod (p ^ k), unitInvSquare (e x) = ∑ x, unitInvSquare x :=
    Fintype.sum_equiv e _ _ fun _ => rfl
  have hpt (x : ZMod (p ^ k)) : (2 : ZMod (p ^ k)) ^ 2 * unitInvSquare (e x) =
      unitInvSquare x := by
    change (2 : ZMod (p ^ k)) ^ 2 * unitInvSquare ((htwo.unit : ZMod (p ^ k)) * x) = _
    rw [htwo.unit_spec]
    exact unitInvSquare_mul htwo x
  have he : (2 : ZMod (p ^ k)) ^ 2 * (∑ x, unitInvSquare x) =
      ∑ x, unitInvSquare x := by
    conv_lhs => rw [← hsum]
    rw [mul_sum]
    exact sum_congr rfl fun x _ => hpt x
  apply hthree.mul_left_cancel
  rw [mul_zero]
  linear_combination he

private noncomputable def reciprocalSquare (p n i : ℕ) : ZMod n :=
  if p ∣ i then 0 else (i : ZMod n)⁻¹ ^ 2

private lemma reciprocalSquare_eq {p k i : ℕ} (hp : p.Prime) (hk : 0 < k) :
    reciprocalSquare p (p ^ k) i = unitInvSquare (i : ZMod (p ^ k)) := by
  classical
  by_cases hi : p ∣ i <;>
    simp [reciprocalSquare, unitInvSquare, ZMod.isUnit_natCast_iff_not_dvd_pow hp hk, hi]

private lemma half_reciprocal_sum {p k m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 0 < k)
    (hm : p ^ k = 2 * m + 1) :
    ∑ i ∈ range m, reciprocalSquare p (p ^ k) (i + 1) = 0 := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hfull : ∑ i ∈ range (p ^ k), reciprocalSquare p (p ^ k) i = 0 := by
    rw [← sum_unitInvSquare (k := k) hp hp5]
    refine sum_bij (fun i _ => (i : ZMod (p ^ k))) (fun _ _ => mem_univ _) ?_ ?_ ?_
    · intro i hi j hj he
      simpa only [ZMod.val_natCast_of_lt (mem_range.mp hi),
        ZMod.val_natCast_of_lt (mem_range.mp hj)] using congrArg ZMod.val he
    · intro x _
      exact ⟨x.val, mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
    · intro i _
      exact reciprocalSquare_eq hp hk
  have hshift : ∑ i ∈ range (m + m), reciprocalSquare p (p ^ k) (i + 1) = 0 := by
    have hr : range (p ^ k) = range (m + m + 1) := congrArg range (by omega)
    rw [hr, sum_range_succ'] at hfull
    simpa [reciprocalSquare, dvd_zero] using hfull
  have hrefl : ∑ i ∈ range m, reciprocalSquare p (p ^ k) (m + i + 1) =
      ∑ i ∈ range m, reciprocalSquare p (p ^ k) (i + 1) := by
    conv_lhs => rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have he : m + (m - 1 - i) + 1 + (i + 1) = p ^ k := by
      have := mem_range.mp hi
      omega
    have hc : ((m + (m - 1 - i) + 1 : ℕ) : ZMod (p ^ k)) = -(i + 1 : ℕ) := by
      apply eq_neg_of_add_eq_zero_left
      exact_mod_cast (show ((m + (m - 1 - i) + 1 + (i + 1) : ℕ) : ZMod (p ^ k)) = 0 by
        rw [he, ZMod.natCast_self])
    simp only [reciprocalSquare_eq hp hk, hc]
    simpa using unitInvSquare_mul (isUnit_one.neg : IsUnit (-1 : ZMod (p ^ k)))
      ((i + 1 : ℕ) : ZMod (p ^ k))
  rw [sum_range_add, hrefl, ← two_mul] at hshift
  have ht := unit_cast_small (k := k) (a := 2) hp (by omega) (by decide)
  exact ht.mul_left_cancel (hshift.trans (mul_zero _).symm)

private lemma mul_sq_eq_zero_of_reduce_eq_zero {n : ℕ} [NeZero (n ^ 3)]
    (x : ZMod (n ^ 3)) (hx : ZMod.castHom (dvd_pow_self n (by decide : 3 ≠ 0)) (ZMod n) x = 0) :
    (n : ZMod (n ^ 3)) ^ 2 * x = 0 := by
  rw [← ZMod.natCast_zmod_val x, map_natCast, CharP.cast_eq_zero_iff] at hx
  obtain ⟨t, ht⟩ := hx
  rw [← ZMod.natCast_zmod_val x, ht, Nat.cast_mul, ← mul_assoc, ← pow_succ,
    ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

private lemma map_reciprocalSquare {p k i : ℕ} (hp : p.Prime) (hk : 0 < k) :
    ZMod.castHom (dvd_pow_self (p ^ k) (by decide : 3 ≠ 0)) (ZMod (p ^ k))
      (reciprocalSquare p ((p ^ k) ^ 3) i) = reciprocalSquare p (p ^ k) i := by
  let f := ZMod.castHom (dvd_pow_self (p ^ k) (by decide : 3 ≠ 0)) (ZMod (p ^ k))
  change f (reciprocalSquare p ((p ^ k) ^ 3) i) = _
  by_cases hi : p ∣ i
  · simp [reciprocalSquare, hi]
  · simp only [reciprocalSquare, ite_eq_right hi, map_pow]
    congr 1
    symm
    apply ZMod.inv_eq_of_mul_eq_one
    have hu : IsUnit (i : ZMod ((p ^ k) ^ 3)) := by
      rw [← pow_mul]
      exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)).mpr hi
    rw [← map_natCast f i, ← map_mul, ZMod.mul_inv_of_unit _ hu, map_one]

private lemma prod_one_sub_sq {n m : ℕ} (f : ℕ → ZMod (n ^ 3)) :
    ∏ i ∈ range m, (1 - (n : ZMod (n ^ 3)) ^ 2 * f i) =
      1 - (n : ZMod (n ^ 3)) ^ 2 * ∑ i ∈ range m, f i := by
  have hn : (n : ZMod (n ^ 3)) ^ 3 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, ih, sum_range_succ]
    linear_combination ((n : ZMod (n ^ 3)) * (∑ i ∈ range m, f i) * f m) * hn

private def pFreeFactor (p i : ℕ) : ℤ := if p ∣ i then 1 else i

private def omittedFactorial (p m : ℕ) : ℤ := ∏ i ∈ range m, pFreeFactor p (i + 1)

private lemma factorial_split (p m : ℕ) :
    (m.factorial : ℤ) =
      (p : ℤ) ^ (m / p) * ((m / p).factorial : ℤ) * omittedFactorial p m := by
  induction m with
  | zero => simp [omittedFactorial]
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, ih]
    unfold omittedFactorial
    rw [prod_range_succ]
    by_cases h : p ∣ m + 1
    · have he : m + 1 = p * ((m + 1) / p) := (Nat.mul_div_cancel' h).symm
      have hd := Nat.succ_div_of_dvd h
      have he' : ((m + 1 : ℕ) : ℤ) = (p : ℤ) * ((m / p : ℕ) + 1) := by
        exact_mod_cast he.trans (congrArg (p * ·) hd)
      rw [hd, pow_succ, Nat.factorial_succ, Nat.cast_mul]
      simp only [pFreeFactor, ite_eq_left h, mul_one]
      simp only [Nat.cast_succ] at he' ⊢
      rw [he']
      ring
    · rw [Nat.succ_div_of_not_dvd h]
      simp only [pFreeFactor, ite_eq_right h, Nat.cast_succ]
      ring

private lemma omitted_sign {p : ℕ} (m : ℕ) :
    ∏ i ∈ range m, (if p ∣ i + 1 then (1 : ℤ) else -1) = (-1 : ℤ) ^ (m - m / p) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, ih]
    by_cases h : p ∣ m + 1
    · rw [ite_eq_left h, mul_one, Nat.succ_div_of_dvd h, Nat.add_sub_add_right]
    · rw [ite_eq_right h, Nat.succ_div_of_not_dvd h,
        show m + 1 - m / p = m - m / p + 1 by have := Nat.div_le_self m p; omega, pow_succ]

-- Pair the factors at p^k - i and p^k + i around the middle multiple of p.
private lemma omitted_factorial_congr {p k m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 0 < k)
    (hm : p ^ k = 2 * m + 1) :
    (omittedFactorial p (3 * m + 1) : ZMod ((p ^ k) ^ 3)) =
      (-1) ^ (m - m / p) * (omittedFactorial p m : ZMod ((p ^ k) ^ 3)) ^ 3 := by
  let n := p ^ k
  let R := ZMod (n ^ 3)
  have hn : n = m + m + 1 := by omega
  have hpn : p ∣ n := dvd_pow_self p hk.ne'
  have : NeZero (n ^ 3) := ⟨pow_ne_zero _ (pow_ne_zero _ hp.ne_zero)⟩
  let f (i : ℕ) : R := (pFreeFactor p i : R)
  let w (i : ℕ) : R := if p ∣ i then 1 else -1
  let g (i : ℕ) : R := 1 - (n : R) ^ 2 * reciprocalSquare p (n ^ 3) i
  have hcast (j : ℕ) : (omittedFactorial p j : R) = ∏ i ∈ range j, f (i + 1) := by
    simp [omittedFactorial, f, Int.cast_prod]
  have hs : ∏ i ∈ range m, w (i + 1) = (-1 : R) ^ (m - m / p) := by
    have h := congrArg (fun z : ℤ => (z : R)) (omitted_sign (p := p) m)
    simpa only [Int.cast_prod, Int.cast_pow, Int.cast_neg, Int.cast_one,
      w, apply_ite (Int.cast : ℤ → R)] using h
  have hprod : ∏ i ∈ range m, g (i + 1) = 1 := by
    change ∏ i ∈ range m, (1 - (n : R) ^ 2 * reciprocalSquare p (n ^ 3) (i + 1)) = 1
    rw [prod_one_sub_sq]
    have hreduce : ZMod.castHom (dvd_pow_self n (by decide : 3 ≠ 0)) (ZMod n)
        (∑ i ∈ range m, reciprocalSquare p (n ^ 3) (i + 1)) = 0 := by
      rw [map_sum]
      calc
        _ = ∑ i ∈ range m, reciprocalSquare p n (i + 1) :=
          sum_congr rfl fun i _ => map_reciprocalSquare (i := i + 1) hp hk
        _ = 0 := half_reciprocal_sum hp hp5 hk hm
    rw [mul_sq_eq_zero_of_reduce_eq_zero _ hreduce, sub_zero]
  have hreflect : ∏ i ∈ range m, f (m + i + 1) =
      ∏ i ∈ range m, f (n - (i + 1)) := by
    conv_lhs => rw [← prod_range_reflect]
    refine prod_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    congr 1
    omega
  have hsplit : (omittedFactorial p (3 * m + 1) : R) = (omittedFactorial p m : R) *
      ∏ i ∈ range m, (f (n - (i + 1)) * f (n + (i + 1))) := by
    rw [hcast, hcast, show 3 * m + 1 = n + m by omega, prod_range_add,
      congrArg range hn, prod_range_succ, prod_range_add, hreflect]
    have hfn : f (m + (m + 1)) = 1 := by
      rw [← add_assoc, ← hn]
      simp [f, pFreeFactor, hpn]
    simp only [prod_mul_distrib, add_assoc, hfn, one_mul, mul_assoc]
  have hpair (i : ℕ) (hi : i < m) :
      f (n - (i + 1)) * f (n + (i + 1)) = w (i + 1) * f (i + 1) ^ 2 * g (i + 1) := by
    have hil : i + 1 ≤ n := by omega
    have hd : p ∣ n - (i + 1) ↔ p ∣ i + 1 := by
      have he := Nat.sub_add_cancel hil
      have hsum : p ∣ (n - (i + 1)) + (i + 1) := by rwa [he]
      constructor
      · intro hd
        exact (Nat.dvd_add_right hd).mp hsum
      · intro hd
        exact (Nat.dvd_add_left hd).mp hsum
    have hda : p ∣ n + (i + 1) ↔ p ∣ i + 1 := Nat.dvd_add_right hpn
    by_cases h : p ∣ i + 1
    · simp [f, w, g, pFreeFactor, reciprocalSquare, hd, hda, h]
    · have hu : IsUnit ((i + 1 : ℕ) : R) := by
        change IsUnit ((i + 1 : ℕ) : ZMod ((p ^ k) ^ 3))
        rw [← pow_mul]
        exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)).mpr h
      have hf (a : ℕ) (ha : ¬p ∣ a) : f a = (a : R) := by
        dsimp [f]
        rw [pFreeFactor, ite_eq_right ha, Int.cast_natCast]
      rw [hf _ (fun hd' => h (hd.mp hd')), hf _ (fun hd' => h (hda.mp hd')), hf _ h]
      simp only [w, g, reciprocalSquare, ite_eq_right h]
      rw [Nat.cast_sub hil, Nat.cast_add (R := R) n (i + 1)]
      have hiu := ZMod.mul_inv_of_unit ((i + 1 : ℕ) : R) hu
      have hiu2 := congrArg (fun x : R => x ^ 2) hiu
      simp only [mul_pow, one_pow] at hiu2
      linear_combination -((n : R) ^ 2) * hiu2
  rw [hsplit, prod_congr rfl (fun i hi => hpair i (mem_range.mp hi)), prod_mul_distrib,
    prod_mul_distrib, hs, hprod, mul_one, prod_pow, ← hcast]
  ring

private lemma odd_step_exact {p m M : ℕ} (hp : 0 < p) (hn : 2 * m + 1 = p * (2 * M + 1))
    (hm : m / p = M) (ht : (3 * m + 1) / p = 3 * M + 1) :
    alternatingBinomialSquareSum (2 * m + 1) * omittedFactorial p m ^ 3 =
      (-1 : ℤ) ^ (m - M) * alternatingBinomialSquareSum (2 * M + 1) *
        omittedFactorial p (3 * m + 1) := by
  have h := odd_factorial_formula m
  have h' := odd_factorial_formula M
  have hn' : 2 * (m : ℤ) + 1 = (p : ℤ) * (2 * (M : ℤ) + 1) := by exact_mod_cast hn
  have hmM : M ≤ m := hm ▸ Nat.div_le_self m p
  have hsign : (-1 : ℤ) ^ m = (-1) ^ (m - M) * (-1) ^ M := by
    rw [← pow_add, Nat.sub_add_cancel hmM]
  rw [factorial_split p m, factorial_split p (3 * m + 1), hm, ht, hn', hsign] at h
  apply mul_right_cancel₀
    (show ((p : ℤ) ^ M) ^ 3 * p * (2 * (M : ℤ) + 1) * (M.factorial : ℤ) ^ 3 ≠ 0
      by positivity)
  have hp3 : (p : ℤ) ^ (3 * M + 1) = ((p : ℤ) ^ M) ^ 3 * p := by
    rw [pow_add, pow_one, Nat.mul_comm 3 M, pow_mul]
  rw [hp3] at h
  linear_combination h - ((p : ℤ) ^ M) ^ 3 * p * (-1 : ℤ) ^ (m - M) *
    omittedFactorial p (3 * m + 1) * h'

private lemma unit_omittedFactorial {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (m : ℕ) :
    IsUnit (omittedFactorial p m : ZMod ((p ^ k) ^ 3)) := by
  simp only [omittedFactorial, Int.cast_prod, IsUnit.prod_iff]
  intro i _
  by_cases h : p ∣ i + 1
  · simp [pFreeFactor, h]
  · rw [pFreeFactor, ite_eq_right h, Int.cast_natCast, ← pow_mul]
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)).mpr h

private lemma prime_power_step {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (j : ℕ) :
    Int.ModEq (p ^ (3 * (j + 1))) (alternatingBinomialSquareSum (p ^ (j + 1)))
      (alternatingBinomialSquareSum (p ^ j)) := by
  have hodd := hp.odd_of_ne_two (by omega)
  obtain ⟨m, hm⟩ := hodd.pow (n := j + 1)
  obtain ⟨M, hM⟩ := hodd.pow (n := j)
  obtain ⟨s, hs⟩ := hodd
  have hm' : p ^ (j + 1) = 2 * m + 1 := by omega
  have hM' : p ^ j = 2 * M + 1 := by omega
  have hn : 2 * m + 1 = p * (2 * M + 1) := by rw [← hm', ← hM', pow_succ, mul_comm]
  have hmid : m = p * M + s := by nlinarith
  have htop : 3 * m + 1 = p * (3 * M + 1) + s := by nlinarith
  have hsm : s / p = 0 := Nat.div_eq_of_lt (by omega)
  have hdiv : m / p = M := by rw [hmid, Nat.mul_add_div hp.pos, hsm, add_zero]
  have hdiv' : (3 * m + 1) / p = 3 * M + 1 := by
    rw [htop, Nat.mul_add_div hp.pos, hsm, add_zero]
  rw [mul_comm 3, pow_mul]
  change _ ≡ _ [ZMOD (((p ^ (j + 1)) ^ 3 : ℕ) : ℤ)]
  rw [← ZMod.intCast_eq_intCast_iff]
  let R := ZMod ((p ^ (j + 1)) ^ 3)
  have he := congrArg (fun z : ℤ => (z : R)) (odd_step_exact hp.pos hn hdiv hdiv')
  push_cast at he
  have hc := omitted_factorial_congr hp hp5 (k := j + 1) (by omega) hm'
  rw [hdiv] at hc
  change (omittedFactorial p (3 * m + 1) : R) = _ at hc
  rw [hc] at he
  have hsign : (-1 : R) ^ (m - M) * (-1 : R) ^ (m - M) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hlarge := congrArg (fun n : ℕ => (alternatingBinomialSquareSum n : R)) hm'
  have hsmall := congrArg (fun n : ℕ => (alternatingBinomialSquareSum n : R)) hM'
  change (alternatingBinomialSquareSum (p ^ (j + 1)) : R) =
    (alternatingBinomialSquareSum (p ^ j) : R)
  rw [hlarge, hsmall]
  apply ((unit_omittedFactorial hp (k := j + 1) (by omega) m).pow 3).mul_right_cancel
  linear_combination he + (alternatingBinomialSquareSum (2 * M + 1) : R) *
    (omittedFactorial p m : R) ^ 3 * hsign

end Helpers

/-- OEIS A361711: for every prime p ≥ 5 and k ≥ 1, a(pᵏ) ≡ a(pᵏ⁻¹) (mod p^(3k)).

Moved from `OpenConjectures/NumberTheory/OeisA361711`. -/
public theorem alternating_binomial_square_prime_power_congruence_holds :
    alternating_binomial_square_prime_power_congruence := by
  intro p k hp hp5 hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  simpa only [Nat.succ_sub_one] using prime_power_step hp hp5 j

end MathlibExt.NumberTheory.OeisA361711Wanted
