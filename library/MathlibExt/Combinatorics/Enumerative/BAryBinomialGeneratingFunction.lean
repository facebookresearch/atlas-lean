/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Ring.Basic
public import MathlibExt.Combinatorics.Enumerative.BAryBinomialCoefficient
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Digits.Lemmas

@[expose] public section

namespace MetaMathlibExt

/-! # Generating function of b-ary binomial coefficients
-/

private lemma base_digits_ofDigits_ofFn_sum (b L : ℕ) (f : Fin L → ℕ) :
    Nat.ofDigits b (List.ofFn f) = ∑ l : Fin L, f l * b ^ (l.val : ℕ) := by
  rw [Nat.ofDigits_eq_sum_mapIdx, ← List.sum_ofFn]
  congr 1
  exact List.ext_getElem (by simp) (by simp)

private lemma base_digits_phi_getD (b n : ℕ) (hb : 2 ≤ b)
    (p : (l : Fin (Nat.digits b n).length) → Fin ((Nat.digits b n).getD l.val 0 + 1))
    (l : Fin (Nat.digits b n).length) :
    (Nat.digits b (∑ j, (p j).val * b ^ (j.val : ℕ))).getD l.val 0 = (p l).val := by
  have hp : ∀ j, (p j).val < b := fun j => (Nat.lt_succ_iff.mp (p j).isLt).trans_lt <| by
    rw [Nat.getD_digits _ _ hb]
    exact Nat.mod_lt _ (by omega)
  rw [Nat.getD_digits _ _ hb, ← base_digits_ofDigits_ofFn_sum b _ fun j => (p j).val,
    Nat.ofDigits_div_pow_eq_ofDigits_drop _ (by omega) _ (by simpa [List.mem_ofFn] using hp),
    Nat.ofDigits_mod_eq_head!, List.drop_eq_getElem_cons (by simp)]
  simpa using Nat.mod_eq_of_lt (hp l)

private lemma base_digits_phi_digits (b n k : ℕ) (hkn : k ≤ n) :
    (∑ l : Fin (Nat.digits b n).length, (Nat.digits b k).getD l.val 0 * b ^ (l.val : ℕ))
      = k := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (Nat.digits b k).getD i 0 * b ^ i),
    ← Finset.sum_subset (Finset.range_subset_range.mpr (Nat.le_length_digits_le b k n hkn))
      fun i _ hi => by rw [List.getD_eq_default _ _ (by simpa using hi), zero_mul],
    Finset.sum_range]
  simpa [Nat.ofDigits_digits] using
    (base_digits_ofDigits_ofFn_sum b _ (Nat.digits b k).get).symm

private lemma base_digits_phi_le (b n : ℕ)
    (p : (l : Fin (Nat.digits b n).length) → Fin ((Nat.digits b n).getD l.val 0 + 1)) :
    (∑ l, (p l).val * b ^ (l.val : ℕ)) ≤ n := by
  have hbound : ∀ l : Fin (Nat.digits b n).length,
      (p l).val ≤ (Nat.digits b n).getD l.val 0 :=
    fun l => Nat.lt_succ_iff.mp (p l).isLt
  calc (∑ l : Fin (Nat.digits b n).length, (p l).val * b ^ (l.val : ℕ))
      ≤ ∑ l : Fin (Nat.digits b n).length,
        (Nat.digits b n).getD l.val 0 * b ^ l.val :=
        Finset.sum_le_sum (fun l _ => Nat.mul_le_mul_right _ (hbound l))
    _ = n := base_digits_phi_digits b n n le_rfl

private lemma base_digits_expand_factor {R : Type*} [CommSemiring R] (y : R) (m : ℕ) :
    (1 + y) ^ m = ∑ j : Fin (m + 1), (m.choose j.val : R) * y ^ j.val := by
  simp [add_comm (1 : R) y, add_pow, mul_comm, Finset.sum_range]

private lemma base_digits_sum_cast_coef {R : Type*} [CommSemiring R] (b n : ℕ) (x : R)
    (hb : 2 ≤ b) :
    ∑ k ∈ Finset.range (n + 1), (bAryBinomialCoefficient b n k hb : R) * x ^ k =
      ∑ k ∈ Finset.range (n + 1),
        (∏ l ∈ Finset.range (Nat.digits b n).length,
          (((Nat.digits b n).getD l 0).choose ((Nat.digits b k).getD l 0) : R)) * x ^ k :=
  Finset.sum_congr rfl fun k hk => by
    rw [bAryBinomialCoefficient_eq_prod_getD b n k hb le_rfl
      (Nat.le_length_digits_le b k n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))),
      Nat.cast_prod]

/--
**Generating function of the $b$-ary binomial coefficients.** Let $R$ be a commutative semiring,
let $x \in R$, let $b \ge 2$, and write $\binom{n}{k}_b$ for the $b$-ary binomial coefficient of
natural numbers $n$ and $k$. Let $n$ have base-$b$ digits $n_0, \dots, n_{m-1}$, where $m$ is
the number of base-$b$ digits of $n$ ($m = 0$ for $n = 0$). Then
$$
\sum_{k=0}^{n} \binom{n}{k}_b x^k = \prod_{l=0}^{m-1} \left(1 + x^{b^l}\right)^{n_l}.
$$

Source: Lin Jiu and Christophe Vignat, "On Binomial Identities in Arbitrary
Bases," Journal of Integer Sequences 19 (2016), Article 16.5.5, Theorem
(equation eq:barybinomialgeneratingfunction), lines 322–329,
https://cs.uwaterloo.ca/journals/JIS/VOL19/Jiu/jiu4.tex
-/
theorem bAryBinomialCoefficient_generating_function {R : Type*} [CommSemiring R] (b n : ℕ)
    (x : R) (hb : 2 ≤ b) :
    ∑ k ∈ Finset.range (n + 1), (bAryBinomialCoefficient b n k hb : R) * x ^ k =
      ∏ l ∈ Finset.range (Nat.digits b n).length,
        (1 + x ^ (b ^ l)) ^ ((Nat.digits b n).getD l 0) := by
  rw [base_digits_sum_cast_coef, ← Fin.prod_univ_eq_prod_range
    (fun l => (1 + x ^ b ^ l) ^ (Nat.digits b n).getD l 0)]
  simp only [base_digits_expand_factor, Fintype.prod_sum, Finset.prod_mul_distrib,
    ← pow_mul, mul_comm (b ^ _), Finset.prod_pow_eq_pow_sum]
  symm
  refine Finset.sum_of_injOn
    (fun p : (l : Fin (Nat.digits b n).length) → Fin ((Nat.digits b n).getD l.val 0 + 1) =>
      ∑ l, (p l).val * b ^ (l.val : ℕ))
    (fun p _ q _ h => ?_) (fun p _ => ?_) (fun k hk hkp => ?_) fun p _ => ?_
  · funext l
    rw [Fin.ext_iff, ← base_digits_phi_getD b n hb p l, ← base_digits_phi_getD b n hb q l]
    exact congrArg (fun k => (Nat.digits b k).getD l.val 0) h
  · simpa [Nat.lt_succ_iff] using base_digits_phi_le b n p
  · by_cases hlt : ∀ l : Fin (Nat.digits b n).length,
        (Nat.digits b k).getD l.val 0 < (Nat.digits b n).getD l.val 0 + 1
    · exact absurd ⟨fun l => ⟨_, hlt l⟩, by simp,
        base_digits_phi_digits b n k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))⟩ hkp
    · obtain ⟨l, hl⟩ := not_forall.mp hlt
      rw [Finset.prod_eq_zero (Finset.mem_range.mpr l.isLt), zero_mul]
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  · rw [Finset.prod_range]
    simp only [base_digits_phi_getD b n hb p]

/--
**Generating function of digitwise binomial products.** Let $R$ be a commutative ring, let
$x \in R$, let $b \ge 2$, and let $n$ have base-$b$ digits $n_0, \dots, n_{m-1}$, where $m$ is
the number of base-$b$ digits of $n$ ($m = 0$ for $n = 0$). For each natural number $k$ let
$k_l$ be its $l$-th base-$b$ digit, taken to be $0$ beyond the last digit. Then
$$
\sum_{k=0}^{n} \Bigl(\prod_{l=0}^{m-1} \binom{n_l}{k_l}\Bigr) x^k
= \prod_{l=0}^{m-1} \left(1 + x^{b^l}\right)^{n_l}.
$$

The product $\prod_{l=0}^{m-1} \binom{n_l}{k_l}$ is the $b$-ary binomial coefficient of $n$
and $k$ whenever $k \le n$.

Proves `Wanted` entry `base_digits_binomial_generating_function`.

Source: Lin Jiu and Christophe Vignat, "On Binomial Identities in Arbitrary
Bases," Journal of Integer Sequences 19 (2016), Article 16.5.5, Theorem
(equation eq:barybinomialgeneratingfunction), lines 322–329,
https://cs.uwaterloo.ca/journals/JIS/VOL19/Jiu/jiu4.tex
-/
theorem base_digits_binomial_generating_function
    {R : Type*} [CommRing R] (b n : ℕ) (x : R) (hb : 2 ≤ b) :
    ∑ k ∈ Finset.range (n + 1),
        (∏ l ∈ Finset.range (Nat.digits b n).length,
          (((Nat.digits b n).getD l 0).choose ((Nat.digits b k).getD l 0) : R)) * x ^ k =
    ∏ l ∈ Finset.range (Nat.digits b n).length,
      (1 + x ^ (b ^ l)) ^ ((Nat.digits b n).getD l 0) := by
  rw [← base_digits_sum_cast_coef b n x hb]
  exact bAryBinomialCoefficient_generating_function b n x hb

end MetaMathlibExt
