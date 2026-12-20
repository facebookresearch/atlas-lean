/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod

/-!
# The MacWilliams identity for binary linear codes

For a binary linear code `C ⊆ (ZMod 2)ⁿ` with dual code `D`, the Hamming weight enumerators satisfy
`#C * W_D(X) = ∑ x ∈ C, (1 + X) ^ (n - wt x) * (1 - X) ^ wt x`.

The proof is the character-sum argument: the sum of `(-1) ^ ⟪x, y⟫` over `y ∈ C` is `#C` when `x`
is orthogonal to `C` and `0` otherwise, and the Fourier transform of `X ^ wt y` over `(ZMod 2)ⁿ`
factors coordinatewise into `(1 + X) ^ (n - wt x) * (1 - X) ^ wt x`.

## Main results

* `macWilliams_identity_zmod_two`: the identity, with the weight `hammingNorm`.
-/

@[expose] public section

open Finset

private def sign (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

private lemma sign_add (a b : ZMod 2) : sign (a + b) = sign a * sign b := by
  fin_cases a
  all_goals fin_cases b
  all_goals decide

private lemma binary_sign_sum {n : ℕ} (x y : Fin n → ZMod 2) :
    sign (∑ i, x i * y i) = ∏ i, sign (x i * y i) := by
  induction n with
  | zero => simp [sign]
  | succ n ih =>
      rw [Fin.sum_univ_succ, sign_add, Fin.prod_univ_succ, ih]

private lemma weight_eq_sum_val {n : ℕ} (x : Fin n → ZMod 2) :
    hammingNorm x = ∑ i, (x i).val := by
  rw [hammingNorm, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i hi
  generalize hxi : x i = a
  fin_cases a
  all_goals rfl

private lemma prod_weight_factor {n : ℕ} (x : Fin n → ZMod 2) :
    ∏ i, (if x i = 0 then (1 + Polynomial.X : Polynomial ℤ)
      else (1 - Polynomial.X : Polynomial ℤ)) =
      (1 + Polynomial.X : Polynomial ℤ) ^ (n - hammingNorm x) *
        (1 - Polynomial.X : Polynomial ℤ) ^ hammingNorm x := by
  rw [Finset.prod_ite]
  simp only [Finset.prod_const]
  have hcard := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun i => x i = 0)
  have hne : (Finset.univ.filter fun a : Fin n => ¬x a = 0).card = hammingNorm x := rfl
  rw [hne] at hcard ⊢
  simpa only [Finset.card_univ, Fintype.card_fin] using hcard
    |> Nat.eq_sub_of_add_eq |> congrArg (fun e =>
      (1 + Polynomial.X : Polynomial ℤ) ^ e *
        (1 - Polynomial.X : Polynomial ℤ) ^ hammingNorm x)

private lemma local_factor_zero :
    ∑ b : ZMod 2, (Polynomial.X : Polynomial ℤ) ^ b.val *
      Polynomial.C (sign (0 * b)) = (1 + Polynomial.X : Polynomial ℤ) := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
  simp only [Finset.sum_insert, Finset.mem_singleton, zero_ne_one,
    not_false_eq_true, Finset.sum_singleton]
  norm_num [sign, ZMod.val_zero, ZMod.val_one]

private lemma local_factor_one :
    ∑ b : ZMod 2, (Polynomial.X : Polynomial ℤ) ^ b.val *
      Polynomial.C (sign (1 * b)) = (1 - Polynomial.X : Polynomial ℤ) := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
  simp only [Finset.sum_insert, Finset.mem_singleton, zero_ne_one,
    not_false_eq_true, Finset.sum_singleton]
  norm_num [sign, ZMod.val_zero, ZMod.val_one]
  rw [sub_eq_add_neg]

private lemma local_factor (a : ZMod 2) :
    ∑ b : ZMod 2, (Polynomial.X : Polynomial ℤ) ^ b.val *
      Polynomial.C (sign (a * b)) =
      if a = 0 then (1 + Polynomial.X : Polynomial ℤ) else 1 - Polynomial.X := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact local_factor_zero
  · have hva : a.val = 1 := by
      have hv := ZMod.val_lt a
      have hn : a.val ≠ 0 := by
        intro h
        exact ha ((ZMod.val_eq_zero a).mp h)
      omega
    have ha1 : a = 1 := by
      apply ZMod.val_injective 2
      rw [hva, ZMod.val_one]
    rw [ha1]
    exact local_factor_one

private lemma fourier_factor {n : ℕ} (x : Fin n → ZMod 2) :
    ∑ y : Fin n → ZMod 2,
      Polynomial.X ^ hammingNorm y *
        Polynomial.C (sign (∑ i, x i * y i)) =
      (1 + Polynomial.X : Polynomial ℤ) ^ (n - hammingNorm x) *
        (1 - Polynomial.X : Polynomial ℤ) ^ hammingNorm x := by
  rw [← prod_weight_factor x]
  calc
    ∑ y : Fin n → ZMod 2,
        Polynomial.X ^ hammingNorm y *
          Polynomial.C (sign (∑ i, x i * y i)) =
        ∑ y : Fin n → ZMod 2,
          ∏ i, (Polynomial.X ^ (y i).val * Polynomial.C (sign (x i * y i))) := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [binary_sign_sum, weight_eq_sum_val, Finset.prod_mul_distrib,
        ← map_prod Polynomial.C, ← Finset.prod_pow_eq_pow_sum]
    _ = ∏ i, ∑ a : ZMod 2,
        (Polynomial.X ^ a.val * Polynomial.C (sign (x i * a))) := by
      exact (Fintype.prod_sum (fun i a =>
        Polynomial.X ^ a.val * Polynomial.C (sign (x i * a)))).symm
    _ = ∏ i, if x i = 0 then (1 + Polynomial.X : Polynomial ℤ)
        else (1 - Polynomial.X : Polynomial ℤ) := by
      apply Finset.prod_congr rfl
      intro i hi
      exact local_factor (x i)

private lemma orthogonality {n : ℕ} (C : Finset (Fin n → ZMod 2))
    (hadd : ∀ x ∈ C, ∀ y ∈ C, x + y ∈ C)
    (x : Fin n → ZMod 2) :
    ∑ y ∈ C, sign (∑ i, x i * y i) =
      if (∀ y ∈ C, ∑ i, x i * y i = 0) then C.card else 0 := by
  split_ifs with hx
  · rw [Finset.sum_congr rfl (fun y hy => by rw [hx y hy])]
    simp [sign]
  · push Not at hx
    obtain ⟨z, hzC, hz⟩ := hx
    have htrans : (C.image fun y => z + y) = C := by
      apply Finset.Subset.antisymm
      · intro w hw
        rw [Finset.mem_image] at hw
        obtain ⟨y, hyC, rfl⟩ := hw
        exact hadd z hzC y hyC
      · intro w hw
        rw [Finset.mem_image]
        refine ⟨z + w, hadd z hzC w hw, ?_⟩
        ext i
        change z i + (z i + w i) = w i
        rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    have heq : ∑ y ∈ C, sign (∑ i, x i * y i) =
        sign (∑ i, x i * z i) * ∑ y ∈ C, sign (∑ i, x i * y i) := by
      calc
        ∑ y ∈ C, sign (∑ i, x i * y i) =
            ∑ y ∈ C.image fun y => z + y, sign (∑ i, x i * y i) := by rw [htrans]
        _ = ∑ y ∈ C, sign (∑ i, x i * (z + y) i) := by
          rw [Finset.sum_image]
          intro a ha b hb hab
          funext i
          have := congrFun hab i
          simpa using congrArg (fun t : ZMod 2 => z i + t) this
        _ = sign (∑ i, x i * z i) * ∑ y ∈ C, sign (∑ i, x i * y i) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y hy
          rw [← sign_add]
          congr 1
          simp [mul_add, Finset.sum_add_distrib]
    have hsign : sign (∑ i, x i * z i) = -1 := by
      generalize hs : (∑ i, x i * z i) = a at hz ⊢
      fin_cases a
      · contradiction
      · rfl
    rw [hsign, neg_one_mul] at heq
    omega

/-- **MacWilliams identity** for binary linear codes. Let `C ⊆ (ZMod 2)ⁿ` be closed under addition
and let `D` be its dual code, the words orthogonal to every word of `C`. Then the Hamming weight
enumerators satisfy `#C * W_D(X) = ∑ x ∈ C, (1 + X) ^ (n - wt x) * (1 - X) ^ wt x`, where
`W_D(X) = ∑ x ∈ D, X ^ wt x` and `wt` is `hammingNorm`. -/
theorem macWilliams_identity_zmod_two {n : ℕ} (C D : Finset (Fin n → ZMod 2))
    (hadd : ∀ x ∈ C, ∀ y ∈ C, x + y ∈ C)
    (hdual : ∀ x, x ∈ D ↔ ∀ y ∈ C, ∑ i : Fin n, x i * y i = 0) :
    Polynomial.C (#C : ℤ) * ∑ x ∈ D, (Polynomial.X : Polynomial ℤ) ^ hammingNorm x =
      ∑ x ∈ C, (1 + (Polynomial.X : Polynomial ℤ)) ^ (n - hammingNorm x) *
        (1 - (Polynomial.X : Polynomial ℤ)) ^ hammingNorm x := by
  rw [Finset.mul_sum]
  calc
    ∑ x ∈ D, Polynomial.C (C.card : ℤ) *
        Polynomial.X ^ (Finset.univ.filter fun i : Fin n => x i ≠ 0).card =
        ∑ x : Fin n → ZMod 2,
          if x ∈ D then Polynomial.C (C.card : ℤ) *
            Polynomial.X ^ (Finset.univ.filter fun i : Fin n => x i ≠ 0).card
          else 0 := by
      rw [← Finset.sum_filter]
      apply Finset.sum_congr
      · ext x
        simp
      · intro x hx
        simp
    _ = ∑ x : Fin n → ZMod 2,
        Polynomial.X ^ (Finset.univ.filter fun i : Fin n => x i ≠ 0).card *
          Polynomial.C (∑ y ∈ C, sign (∑ i, x i * y i)) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [orthogonality C hadd x]
      by_cases h : x ∈ D
      · rw [ite_eq_left h, ite_eq_left ((hdual x).mp h), map_natCast, mul_comm]
      · rw [ite_eq_right h, ite_eq_right (fun hd => h ((hdual x).mpr hd))]
        simp
    _ = ∑ x : Fin n → ZMod 2, ∑ y ∈ C,
        Polynomial.X ^ (Finset.univ.filter fun i : Fin n => x i ≠ 0).card *
          Polynomial.C (sign (∑ i, x i * y i)) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [map_sum, Finset.mul_sum]
    _ = ∑ y ∈ C, ∑ x : Fin n → ZMod 2,
        Polynomial.X ^ (Finset.univ.filter fun i : Fin n => x i ≠ 0).card *
          Polynomial.C (sign (∑ i, x i * y i)) := by
      rw [Finset.sum_comm]
    _ = ∑ y ∈ C,
        (1 + Polynomial.X : Polynomial ℤ) ^
            (n - (Finset.univ.filter fun i : Fin n => y i ≠ 0).card) *
          (1 - Polynomial.X : Polynomial ℤ) ^
            (Finset.univ.filter fun i : Fin n => y i ≠ 0).card := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [show (∑ x : Fin n → ZMod 2,
          Polynomial.X ^ (Finset.univ.filter fun i : Fin n => x i ≠ 0).card *
            Polynomial.C (sign (∑ i, x i * y i))) =
          (1 + Polynomial.X : Polynomial ℤ) ^
              (n - (Finset.univ.filter fun i : Fin n => y i ≠ 0).card) *
            (1 - Polynomial.X : Polynomial ℤ) ^
              (Finset.univ.filter fun i : Fin n => y i ≠ 0).card by
        simpa only [hammingNorm, mul_comm] using fourier_factor y]
