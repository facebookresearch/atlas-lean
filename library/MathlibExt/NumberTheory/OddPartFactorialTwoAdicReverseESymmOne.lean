/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.OddPartFactorialTwoAdic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The first reversed elementary symmetric function of the dyadic odd numbers

We use the linear coefficient of the product of the linear factors indexed by the odd
numbers. Pairing complementary odd numbers extracts a common power of two. The remaining
coefficient is computed inductively using a congruence for the squares in the two halves.

## References

* Donald M. Davis, *Some 2-adic Integers Related to the Odd Part of 2^e!*, Journal of Integer
  Sequences 29 (2026), Article 26.3.1, Lemma 18 (p. 8). The pairing is Davis's; using
  polynomial coefficients avoids the divisions in the paper's argument.
-/

namespace MetaMathlibExt

open Finset Polynomial

noncomputable section

private theorem coeff_one_mul_int (p q : Polynomial ℤ) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [Polynomial.coeff_mul]
  simp [Finset.Nat.antidiagonal_succ 0]

private theorem coeff_zero_mul_int (p q : Polynomial ℤ) :
    (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  rw [Polynomial.coeff_mul]
  simp

private theorem coeff_X_add_C_one_int (a : ℤ) : (X + C a).coeff 1 = 1 := by
  rw [coeff_add, coeff_X_one, coeff_C]
  simp

private theorem prod_coeff_modEq {ι : Type*} (s : Finset ι) (p q : ι → Polynomial ℤ) (m : ℤ)
    (h₀ : ∀ i ∈ s, (p i).coeff 0 ≡ (q i).coeff 0 [ZMOD m])
    (h₁ : ∀ i ∈ s, (p i).coeff 1 ≡ (q i).coeff 1 [ZMOD m]) :
    (∏ i ∈ s, p i).coeff 0 ≡ (∏ i ∈ s, q i).coeff 0 [ZMOD m] ∧
    (∏ i ∈ s, p i).coeff 1 ≡ (∏ i ∈ s, q i).coeff 1 [ZMOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty, Int.ModEq.rfl, and_self]
  | insert i s hi ih =>
    obtain ⟨hs₀, hs₁⟩ := ih (fun j hj => h₀ j (mem_insert_of_mem hj))
      (fun j hj => h₁ j (mem_insert_of_mem hj))
    have hi₀ := h₀ i (mem_insert_self i s)
    have hi₁ := h₁ i (mem_insert_self i s)
    simp only [prod_insert hi, coeff_zero_mul_int, coeff_one_mul_int]
    exact ⟨hi₀.mul hs₀, (hi₀.mul hs₁).add (hi₁.mul hs₀)⟩

private theorem prod_coeff_scale {ι : Type*} (s : Finset ι) (p q : ι → Polynomial ℤ) (k : ℤ)
    (h₀ : ∀ i ∈ s, (p i).coeff 0 = (q i).coeff 0)
    (h₁ : ∀ i ∈ s, (p i).coeff 1 = k * (q i).coeff 1) :
    (∏ i ∈ s, p i).coeff 0 = (∏ i ∈ s, q i).coeff 0 ∧
    (∏ i ∈ s, p i).coeff 1 = k * (∏ i ∈ s, q i).coeff 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty, Polynomial.coeff_one, Nat.one_ne_zero,
      ite_false, mul_zero, and_self, eq_self]
  | insert i s hi ih =>
    obtain ⟨hs₀, hs₁⟩ := ih (fun j hj => h₀ j (mem_insert_of_mem hj))
      (fun j hj => h₁ j (mem_insert_of_mem hj))
    have hi₀ := h₀ i (mem_insert_self i s)
    have hi₁ := h₁ i (mem_insert_self i s)
    simp only [prod_insert hi, coeff_zero_mul_int, coeff_one_mul_int, hi₀, hi₁, hs₀, hs₁]
    constructor
    · trivial
    · ring

private def oddAt (i : ℕ) : ℤ := 2 * (i : ℤ) + 1

private def negSquareFactor (i : ℕ) : Polynomial ℤ := X + C (-(oddAt i)^2)

private def negSquareProd (n : ℕ) : Polynomial ℤ :=
  ∏ i ∈ Finset.range (2 ^ n), negSquareFactor i

private theorem odd_coeff_zero_negSquare (s : Finset ℕ) :
    Odd ((∏ i ∈ s, negSquareFactor i).coeff 0) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, coeff_zero_mul_int]
    apply Odd.mul _ ih
    simp only [negSquareFactor, coeff_add, coeff_X_zero, coeff_C_zero, zero_add]
    have hi' : Odd (oddAt i) := ⟨i, by simp [oddAt, two_mul]⟩
    exact (show Odd (oddAt i ^ 2) from hi'.pow).neg

-- Translation to the upper half changes a square by a multiple of the next power of two.
private theorem negSquare_modEq_shift (n i : ℕ) :
    -(oddAt (2 ^ n + i))^2 ≡ -(oddAt i)^2 [ZMOD (2 : ℤ) ^ (n + 2)] := by
  rw [Int.modEq_iff_dvd]
  refine ⟨oddAt i + (2 : ℤ) ^ n, ?_⟩
  simp only [oddAt, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
  ring

private theorem negSquareProd_linear (n : ℕ) :
    (negSquareProd n).coeff 1 ≡ (2 : ℤ) ^ n [ZMOD (2 : ℤ) ^ (n + 1)] := by
  induction n with
  | zero => simp only [negSquareProd, pow_zero, Finset.range_one, Finset.prod_singleton,
      negSquareFactor, coeff_X_add_C_one_int, Int.ModEq.rfl]
  | succ n ih =>
    let lo := negSquareProd n
    let hi := ∏ i ∈ Finset.range (2 ^ n), negSquareFactor (2 ^ n + i)
    have hsplit : negSquareProd (n + 1) = lo * hi := by
      simp only [negSquareProd, lo, hi, pow_succ]
      rw [mul_two, Finset.prod_range_add]
    have hhi := prod_coeff_modEq (Finset.range (2 ^ n))
      (fun i => negSquareFactor (2 ^ n + i)) negSquareFactor ((2 : ℤ) ^ (n + 2))
      (fun i _ => by
        simpa only [negSquareFactor, coeff_add, coeff_X_zero, coeff_C_zero, zero_add]
          using negSquare_modEq_shift n i)
      (fun i _ => by simp only [negSquareFactor, coeff_X_add_C_one_int, Int.ModEq.rfl])
    change hi.coeff 0 ≡ lo.coeff 0 [ZMOD (2 : ℤ) ^ (n + 2)] ∧
      hi.coeff 1 ≡ lo.coeff 1 [ZMOD (2 : ℤ) ^ (n + 2)] at hhi
    have hstep : (negSquareProd (n + 1)).coeff 1 ≡
        2 * lo.coeff 0 * lo.coeff 1 [ZMOD (2 : ℤ) ^ (n + 2)] := by
      rw [hsplit, coeff_one_mul_int]
      convert (hhi.2.mul_left (lo.coeff 0)).add (hhi.1.mul_left (lo.coeff 1)) using 1
      ring
    refine hstep.trans ?_
    have hodd : Odd (lo.coeff 0) := odd_coeff_zero_negSquare _
    obtain ⟨v, hv⟩ := hodd
    have iu : (2 : ℤ) ^ (n + 1) ∣ lo.coeff 1 - (2 : ℤ) ^ n := ih.symm.dvd
    obtain ⟨u, hu⟩ := iu
    have hu' : lo.coeff 1 = (2 : ℤ) ^ n + (2 : ℤ) ^ (n + 1) * u := by omega
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd]
    refine ⟨v + lo.coeff 0 * u, ?_⟩
    rw [hu']
    simp only [pow_succ]
    linear_combination (2 : ℤ)^n * 2 * hv

private theorem oddBelowTwoPow_image (n : ℕ) :
    oddBelowTwoPow (n + 1) = (Finset.range (2 ^ n)).image (fun i : ℕ => 2 * i + 1) := by
  ext i
  rw [mem_oddSet, Finset.mem_image, pow_succ]
  constructor
  · rintro ⟨_, hi, j, rfl⟩
    exact ⟨j, Finset.mem_range.mpr (by omega), by omega⟩
  · rintro ⟨j, hj, rfl⟩
    have hj' := Finset.mem_range.mp hj
    exact ⟨by omega, by omega, j, by omega⟩

private def oddFactor (i : ℕ) : Polynomial ℤ := X + C (oddAt i)

private theorem prod_range_pairs (n : ℕ) (f : ℕ → Polynomial ℤ) :
    (∏ i ∈ Finset.range (n + n), f i) =
      ∏ i ∈ Finset.range n, (f i * f (n + (n - 1 - i))) := by
  rw [Finset.prod_range_add, Finset.prod_mul_distrib]
  congr 1
  exact (Finset.prod_range_reflect (fun i => f (n + i)) n).symm

private theorem oddAt_partner (n i : ℕ) (hi : i < 2 ^ n) :
    oddAt (2 ^ n + (2 ^ n - 1 - i)) = (2 : ℤ) ^ (n + 2) - oddAt i := by
  have h : (2 ^ n - 1 - i) + i + 1 = (2 ^ n : ℕ) := by omega
  have hz : ((2 ^ n - 1 - i : ℕ) : ℤ) + (i : ℤ) + 1 = (2 : ℤ) ^ n := by
    exact_mod_cast h
  simp only [oddAt, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
  linear_combination 2 * hz

private theorem oddFactorProd_linear (n : ℕ) :
    (∏ i ∈ Finset.range (2 ^ (n + 1)), oddFactor i).coeff 1 ≡ (2 : ℤ) ^ (2 * n + 2)
      [ZMOD (2 : ℤ) ^ (2 * n + 3)] := by
  let k : ℤ := 2 ^ (n + 2)
  let s := Finset.range ((2 : ℕ) ^ n)
  let q : ℕ → Polynomial ℤ := fun i => X + C (oddAt i * (k - oddAt i))
  let paired : ℕ → Polynomial ℤ := fun i => (X + C (oddAt i)) * (X + C (k - oddAt i))
  have hprod : (∏ i ∈ Finset.range (2 ^ (n + 1)), oddFactor i) = ∏ i ∈ s, paired i := by
    rw [pow_succ, mul_two, prod_range_pairs]
    apply Finset.prod_congr rfl
    intro i hi
    rw [oddFactor, oddFactor, oddAt_partner n i (Finset.mem_range.mp hi)]
  have hlin := (prod_coeff_scale s paired q k
    (fun i _ => by simp only [paired, q, coeff_zero_mul_int, coeff_add,
      coeff_X_zero, coeff_C_zero, zero_add])
    (fun i _ => by
      simp only [paired, q, coeff_one_mul_int, coeff_X_add_C_one_int]
      simp only [coeff_add, coeff_X_zero, coeff_C_zero, zero_add, mul_one, one_mul]
      ring)).2
  have hmod := (prod_coeff_modEq s q negSquareFactor ((2 : ℤ) ^ (n + 1))
    (fun i _ => by
      simp only [q, negSquareFactor, coeff_add, coeff_X_zero, coeff_C_zero, zero_add]
      rw [Int.modEq_iff_dvd]
      refine ⟨-2 * oddAt i, ?_⟩
      simp only [k, pow_succ]; ring)
    (fun i _ => by simp only [q, negSquareFactor, coeff_X_add_C_one_int, Int.ModEq.rfl])).2
  have hh : (∏ i ∈ s, q i).coeff 1 ≡ (2 : ℤ) ^ n [ZMOD (2 : ℤ) ^ (n + 1)] :=
    hmod.trans (negSquareProd_linear n)
  have h₁ : k * (2 : ℤ) ^ n = (2 : ℤ) ^ (2 * n + 2) := by
    change (2 : ℤ) ^ (n + 2) * 2 ^ n = _
    rw [← pow_add]
    congr 1
    omega
  have h₂ : k * (2 : ℤ) ^ (n + 1) = (2 : ℤ) ^ (2 * n + 3) := by
    change (2 : ℤ) ^ (n + 2) * 2 ^ (n + 1) = _
    rw [← pow_add]
    congr 1
    omega
  have hs := hh.mul_left' (c := k)
  rwa [← h₁, ← h₂, hprod, hlin]

private theorem reverseESymm_oddFactorProd (n : ℕ) :
    reverseESymm 1 (integerMultiset (oddBelowTwoPow (n + 1))) =
      (∏ i ∈ Finset.range (2 ^ n), oddFactor i).coeff 1 := by
  have h := oddBelowTwoPow_image n
  have hc : 1 ≤ (integerMultiset (oddBelowTwoPow (n + 1))).card := by
    rw [integerMultiset_card, h, Finset.card_image_of_injective _ (by
      intro a b hab
      change 2 * a + 1 = 2 * b + 1 at hab
      omega), Finset.card_range]
    exact Nat.one_le_pow _ _ (by decide)
  rw [reverseESymm_eq, ← Multiset.prod_X_add_C_coeff _ hc]
  apply congrArg (fun p : Polynomial ℤ => p.coeff 1)
  simp only [integerMultiset, Multiset.map_map, Function.comp_apply]
  change (∏ j ∈ oddBelowTwoPow (n + 1), (X + C (j : ℤ))) =
    ∏ i ∈ Finset.range (2 ^ n), oddFactor i
  rw [h, Finset.prod_image (by
    intro a _ b _ hab
    change 2 * a + 1 = 2 * b + 1 at hab
    omega)]
  apply Finset.prod_congr rfl
  intro i _
  simp [oddFactor, oddAt, Nat.cast_add, Nat.cast_mul]

/--
**$\hat\sigma_1$ of the odd numbers below $2^e$.** Let $e \ge 2$ and let $S_e$ be the set of odd
natural numbers $i$ with $1 \le i < 2^e$, regarded as a multiset of integers with $n$ elements,
and write $\sigma_k$ for the elementary symmetric function of degree $k$. Then the reversed
elementary symmetric function $\hat\sigma_1(S_e) = \sigma_{n-1}(S_e)$ satisfies
$\hat\sigma_1(S_e) \equiv 2^{2e-2} \pmod{2^{2e-1}}$ in $\mathbb{Z}$.

Source: Donald M. Davis, *Some 2-adic Integers Related to the Odd Part of 2^e!*, Journal of Integer
Sequences 29 (2026), Article 26.3.1, Lemma 18.
-/
public theorem reverseESymm_one_oddSet_congr (e : ℕ) (he : 2 ≤ e) :
    (2 : ℤ) ^ (2 * e - 1) ∣
      reverseESymm 1 (integerMultiset (oddBelowTwoPow e)) - (2 : ℤ) ^ (2 * e - 2) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le he
  have he' : e = n + 2 := by omega
  have hrev : reverseESymm 1 (integerMultiset (oddBelowTwoPow (n + 2))) =
      (∏ i ∈ Finset.range (2 ^ (n + 1)), oddFactor i).coeff 1 :=
    reverseESymm_oddFactorProd (n + 1)
  rw [he', hrev, show 2 * (n + 2) - 1 = 2 * n + 3 by omega,
    show 2 * (n + 2) - 2 = 2 * n + 2 by omega]
  exact (oddFactorProd_linear n).symm.dvd

end

end MetaMathlibExt
