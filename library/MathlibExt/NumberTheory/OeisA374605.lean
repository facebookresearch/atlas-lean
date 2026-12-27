/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The definitions and theorem statement are adapted from the following source files.

google-deepmind/formal-conjectures, revision 67338a157bbb8d87e9a349d662f82a868bda6327
  FormalConjectures/OEIS/Auto/374605_232ef4ac.lean
epoch-research/LeanOpenProblems, revision 782ad77ad7dd1182f7b21c1601f9b50a14344a35
  apn/data/oeis/Isolated/oeis_374605_conjecture_0.lean
  apn/data/oeis/Sources/374605_232ef4ac.lean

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

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.SylvesterSchur.Bridge

@[expose] public section

/-!
# Prime-cube divisibility for a weighted Apéry sum

For primes `p ≥ 5` and `⌈(2p + 1)/3⌉ ≤ n ≤ p - 1`,
`MathlibExt.NumberTheory.OeisA374605Wanted.apery_weighted_interval_prime_cube_divisibility_holds`
proves that `p ^ 3` divides `MathlibExt.NumberTheory.OeisA374605Wanted.weightedAperyBinomialSum n`.
A rising-factorial convolution gives a factor `(3 * n).choose n` and a squared binomial
coefficient in each nonzero term. Both coefficients are divisible by `p`, and the remaining
denominators are coprime to `p`.

Statement source: [OEIS A374605, revision 19](https://oeis.org/A374605).


## Attribution
* https://oeis.org/A374605
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_374605_conjecture_0.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/374605_232ef4ac.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/374605_232ef4ac.lean
-/

namespace MathlibExt.NumberTheory.OeisA374605Wanted

/-- Σ_{k=0}^{n} C(n,k)²·C(n+k,k)·C(3n+2k,n). -/
def weightedAperyBinomialSum (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k) ^ 2 * (n + k).choose k *
    (3 * n + 2 * k).choose n

/-- OEIS A374605: for every prime p ≥ 5, p³ divides a(n) for every n with ⌈(2p + 1)/3⌉ ≤ n ≤ p − 1.
-/
def apery_weighted_interval_prime_cube_divisibility : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n : ℕ,
    (2 * p + 3) / 3 ≤ n → n ≤ p - 1 → p ^ 3 ∣ weightedAperyBinomialSum n

open Finset Polynomial

private noncomputable abbrev rising (x : ℚ) (k : ℕ) : ℚ := (ascPochhammer ℚ k).eval x

private noncomputable def risingTerm (x : ℚ) (k : ℕ) : ℚ := rising x k / k.factorial

private noncomputable def hyperTerm (a b c : ℚ) (k : ℕ) : ℚ :=
  rising a k * rising b k / (rising c k * k.factorial)

private lemma factorial_ne_zero_rat (k : ℕ) : (k.factorial : ℚ) ≠ 0 := by positivity

@[simp] private lemma rising_zero (x : ℚ) : rising x 0 = 1 := by simp [rising]

private lemma rising_succ (x : ℚ) (k : ℕ) :
    rising x (k + 1) = rising x k * (x + k) := ascPochhammer_succ_eval k x

private lemma risingTerm_step (x : ℚ) (k : ℕ) :
    ((k : ℚ) + 1) * risingTerm x (k + 1) = (x + k) * risingTerm x k := by
  rw [risingTerm, risingTerm, rising_succ, Nat.factorial_succ]
  push_cast
  have hk : (k : ℚ) + 1 ≠ 0 := by positivity
  field_simp [hk, factorial_ne_zero_rat]

private lemma hyperTerm_step {c : ℚ} (hc : 0 < c) (a b : ℚ) (k : ℕ) :
    ((k : ℚ) + 1) * (c + k) * hyperTerm a b c (k + 1) =
      (a + k) * (b + k) * hyperTerm a b c k := by
  rw [hyperTerm, hyperTerm, rising_succ, rising_succ, rising_succ, Nat.factorial_succ]
  push_cast
  have hk : (k : ℚ) + 1 ≠ 0 := by positivity
  have hck : c + (k : ℚ) ≠ 0 := by positivity
  field_simp [hk, hck, (ascPochhammer_pos k c hc).ne', factorial_ne_zero_rat]

-- The convolution and its proposed value obey the same first-order recurrence.
private lemma euler_convolution (a b c : ℚ) (hc : 0 < c) (m : ℕ) :
    (∑ ij ∈ antidiagonal m, hyperTerm a b c ij.1 * risingTerm (c - a - b) ij.2) =
      hyperTerm (c - a) (c - b) c m := by
  let x := c - a - b
  let A := hyperTerm a b c
  let B := risingTerm x
  let S (n : ℕ) := ∑ ij ∈ antidiagonal n, A ij.1 * B ij.2
  change S m = _
  induction m with
  | zero => simp [S, A, B, hyperTerm, risingTerm]
  | succ m ih =>
    have h₁ :
        (∑ ij ∈ antidiagonal (m + 1),
          (ij.1 : ℚ) * (c + ij.1 - 1) * A ij.1 * B ij.2) =
        ∑ ij ∈ antidiagonal m, (a + ij.1) * (b + ij.1) * A ij.1 * B ij.2 := by
      rw [Finset.Nat.sum_antidiagonal_succ]
      simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_succ, ← add_assoc,
        add_sub_cancel_right]
      exact sum_congr rfl fun ij _ => by rw [hyperTerm_step hc a b]
    have h₂ :
        (∑ ij ∈ antidiagonal (m + 1),
          (c + m + ij.1) * (ij.2 * B ij.2) * A ij.1) =
        ∑ ij ∈ antidiagonal m, (c + m + ij.1) * (x + ij.2) * B ij.2 * A ij.1 := by
      rw [Finset.Nat.sum_antidiagonal_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.cast_succ]
      exact sum_congr rfl fun ij _ => by rw [risingTerm_step, ← mul_assoc]
    have hrec : ((m : ℚ) + 1) * (c + m) * S (m + 1) =
        (c - a + m) * (c - b + m) * S m := by
      calc
        _ = (∑ ij ∈ antidiagonal (m + 1),
              (ij.1 : ℚ) * (c + ij.1 - 1) * A ij.1 * B ij.2) +
            ∑ ij ∈ antidiagonal (m + 1), (c + m + ij.1) * (ij.2 * B ij.2) * A ij.1 := by
          simp only [S, mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun ij hij => ?_
          have hs : (ij.1 : ℚ) + ij.2 = (m : ℚ) + 1 := by
            exact_mod_cast mem_antidiagonal.mp hij
          linear_combination -(c + (m : ℚ) + ij.1) * A ij.1 * B ij.2 * hs
        _ = _ := by
          rw [h₁, h₂]
          simp only [S, mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun ij hij => ?_
          have hs : (ij.1 : ℚ) + ij.2 = (m : ℚ) := by
            exact_mod_cast mem_antidiagonal.mp hij
          dsimp [x]
          linear_combination (c + (m : ℚ) + ij.1) * A ij.1 * B ij.2 * hs
    rw [ih, ← hyperTerm_step hc] at hrec
    exact mul_left_cancel₀ (by positivity) hrec

private lemma rising_add (x : ℚ) (i j : ℕ) :
    rising x (i + j) = rising x i * rising (x + i) j := by
  simpa only [rising, Polynomial.eval_mul, eval_comp, eval_add, eval_X, eval_natCast] using
    congrArg (Polynomial.eval x) (ascPochhammer_mul ℚ i j).symm

private lemma rising_choose (a k : ℕ) :
    risingTerm ((a : ℚ) + 1) k = ((a + k).choose k : ℚ) := by
  have h := rising_add 1 a k
  simp only [rising, ascPochhammer_eval_one, add_comm (1 : ℚ)] at h
  have hc : ((a + k).choose k : ℚ) * (k.factorial : ℚ) * a.factorial =
      ((a + k).factorial : ℚ) := by
    have he := Nat.choose_mul_factorial_mul_factorial (n := a + k) (k := k) (by omega)
    rw [Nat.add_sub_cancel_right] at he
    exact_mod_cast he
  apply (div_eq_iff (factorial_ne_zero_rat k)).2
  apply mul_left_cancel₀ (factorial_ne_zero_rat a)
  linear_combination -h - hc

private lemma hyperTerm_neg_nat (n k : ℕ) :
    hyperTerm (-(n : ℚ)) (-(n : ℚ)) 1 k = (n.choose k : ℚ) ^ 2 := by
  unfold hyperTerm
  simp only [rising, ascPochhammer_eval_one, ascPochhammer_eval_neg_eq_descPochhammer,
    descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul]
  have hs : ((-1 : ℚ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  field_simp [factorial_ne_zero_rat]
  linear_combination (n.choose k : ℚ) ^ 2 * hs

private lemma rising_double (x : ℚ) (k : ℕ) :
    rising (x / 2) k * rising ((x + 1) / 2) k * 4 ^ k = rising x (2 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [rising_succ, rising_succ, pow_succ, show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
      rising_succ, rising_succ, ← ih]
    push_cast
    ring

private lemma weightedTerm_eq (n k : ℕ) :
    ((n + k).choose k : ℚ) * ((3 * n + 2 * k).choose n : ℚ) =
      ((3 * n).choose n : ℚ) *
        hyperTerm ((3 * (n : ℚ) + 1) / 2) ((3 * n + 2) / 2) (n + 1 / 2) k := by
  have h₁ := rising_double (3 * (n : ℚ) + 1) k
  have h₂ := rising_double (2 * (n : ℚ) + 1) k
  rw [show (3 * (n : ℚ) + 1 + 1) / 2 = (3 * n + 2) / 2 by ring] at h₁
  rw [show (2 * (n : ℚ) + 1) / 2 = n + 1 / 2 by ring,
    show (2 * (n : ℚ) + 1 + 1) / 2 = n + 1 by ring] at h₂
  have h₃ := (rising_add (2 * (n : ℚ) + 1) n (2 * k)).symm.trans
    ((congrArg (rising (2 * (n : ℚ) + 1)) (Nat.add_comm n (2 * k))).trans
      (rising_add _ (2 * k) n))
  rw [show 2 * (n : ℚ) + 1 + n = 3 * n + 1 by ring] at h₃
  push_cast at h₃
  rw [show 2 * (n : ℚ) + 1 + 2 * k = 2 * n + 2 * k + 1 by ring] at h₃
  rw [← rising_choose, show 3 * n + 2 * k = (2 * n + 2 * k) + n by omega,
    ← rising_choose, show 3 * n = 2 * n + n by omega, ← rising_choose]
  unfold risingTerm hyperTerm
  push_cast
  have hnonzero : rising ((n : ℚ) + 1 / 2) k ≠ 0 :=
    (ascPochhammer_pos k _ (by positivity)).ne'
  have hprod :
      rising (n + 1) k * rising (2 * n + 2 * k + 1) n * rising (n + 1 / 2) k =
        rising (2 * n + 1) n * (rising ((3 * n + 1) / 2) k * rising ((3 * n + 2) / 2) k) := by
    apply mul_right_cancel₀ (pow_ne_zero k (by norm_num : (4 : ℚ) ≠ 0))
    calc
      _ = rising (2 * (n : ℚ) + 1) (2 * k) * rising (2 * n + 2 * k + 1) n := by rw [← h₂]; ring
      _ = _ := by rw [← h₃, ← h₁]; ring
  rw [div_mul_div_comm, div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (factorial_ne_zero_rat k) (factorial_ne_zero_rat n))
    (mul_ne_zero (factorial_ne_zero_rat n) (mul_ne_zero hnonzero (factorial_ne_zero_rat k)))).mpr
  linear_combination (k.factorial : ℚ) * n.factorial * hprod

private lemma coeff_mul_mk (f : ℕ → ℚ) (B : PowerSeries ℚ) (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.mk f * B) =
      ∑ k ∈ range (m + 1), f k * PowerSeries.coeff (m - k) B := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk]

private lemma mk_hyperTerm_mul (a b c : ℚ) (hc : 0 < c) :
    PowerSeries.mk (hyperTerm a b c) * PowerSeries.mk (risingTerm (c - a - b)) =
      PowerSeries.mk (hyperTerm (c - a) (c - b) c) := by
  ext m
  simpa only [PowerSeries.coeff_mul, PowerSeries.coeff_mk] using euler_convolution a b c hc m

private lemma weightedSum_transform (n : ℕ) :
    (weightedAperyBinomialSum n : ℚ) =
      ((3 * n).choose n : ℚ) *
        ∑ k ∈ range (n + 1),
          hyperTerm (-(n : ℚ) / 2) (-((n : ℚ) + 1) / 2) (n + 1 / 2) k *
            ((2 * n - k).choose n : ℚ) ^ 2 := by
  let a : ℚ := -(n : ℚ) / 2
  let b : ℚ := -((n : ℚ) + 1) / 2
  let c : ℚ := n + 1 / 2
  let T := PowerSeries.mk (risingTerm (2 * (n : ℚ) + 1))
  let B := PowerSeries.mk fun k => (n.choose k : ℚ) ^ 2
  have hx : c - a - b = 2 * (n : ℚ) + 1 := by dsimp [a, b, c]; ring
  have ha : c - a = (3 * (n : ℚ) + 1) / 2 := by dsimp [a, c]; ring
  have hb : c - b = (3 * (n : ℚ) + 2) / 2 := by dsimp [b, c]; ring
  have he := mk_hyperTerm_mul a b c (by dsimp [c]; positivity)
  rw [hx] at he
  have hT : T * B = PowerSeries.mk fun k => ((n + k).choose k : ℚ) ^ 2 := by
    have h := mk_hyperTerm_mul (-(n : ℚ)) (-(n : ℚ)) 1 (by norm_num)
    rw [show (1 : ℚ) - -n - -n = 2 * n + 1 by ring,
      show (1 : ℚ) - -n = n + 1 by ring] at h
    have ht (k : ℕ) : hyperTerm ((n : ℚ) + 1) (n + 1) 1 k =
        ((n + k).choose k : ℚ) ^ 2 := by
      unfold hyperTerm
      rw [show rising (1 : ℚ) k = (k.factorial : ℚ) from ascPochhammer_eval_one ℚ k,
        ← rising_choose]
      unfold risingTerm
      ring
    rw [mul_comm]
    simpa only [B, T, funext (hyperTerm_neg_nat n), funext ht] using h
  calc
    _ = ((3 * n).choose n : ℚ) *
        PowerSeries.coeff n (PowerSeries.mk (hyperTerm (c - a) (c - b) c) * B) := by
      rw [weightedAperyBinomialSum, Nat.cast_sum, coeff_mul_mk, mul_sum, ha, hb]
      refine sum_congr rfl fun k hk => ?_
      simp only [Nat.cast_mul, Nat.cast_pow]
      simp only [B, PowerSeries.coeff_mk, Nat.choose_symm (Nat.le_of_lt_succ (mem_range.mp hk))]
      rw [mul_assoc, weightedTerm_eq]
      dsimp [c]
      ring
    _ = ((3 * n).choose n : ℚ) *
        PowerSeries.coeff n (PowerSeries.mk (hyperTerm a b c) * (T * B)) := by
      rw [← mul_assoc, he]
    _ = _ := by
      rw [hT, coeff_mul_mk]
      congr 1
      refine sum_congr rfl fun k hk => ?_
      simp only [PowerSeries.coeff_mk]
      rw [show n + (n - k) = 2 * n - k by have := mem_range.mp hk; omega,
        ← Nat.choose_symm (n := 2 * n - k) (k := n) (by have := mem_range.mp hk; omega),
        show 2 * n - k - n = n - k by omega]

private def oddProduct (n k : ℕ) : ℕ := ∏ j ∈ range k, (2 * n + 2 * j + 1)

private lemma rising_half (n k : ℕ) :
    rising ((n : ℚ) + 1 / 2) k * 2 ^ k = (oddProduct n k : ℚ) := by
  induction k with
  | zero => simp [oddProduct]
  | succ k ih =>
    rw [rising_succ, pow_succ, oddProduct, prod_range_succ, Nat.cast_mul, ← oddProduct, ← ih]
    push_cast
    ring

private lemma hyperTerm_half (n k : ℕ) :
    hyperTerm (-(n : ℚ) / 2) (-((n : ℚ) + 1) / 2) (n + 1 / 2) k =
      ((n + 1).descFactorial (2 * k) : ℚ) / (2 ^ k * oddProduct n k * k.factorial) := by
  have h := rising_double (-((n : ℚ) + 1)) k
  rw [show (-((n : ℚ) + 1) + 1) / 2 = -n / 2 by ring] at h
  have hsign : (-1 : ℚ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
  have hneg : rising (-((n + 1 : ℕ) : ℚ)) (2 * k) = ((n + 1).descFactorial (2 * k) : ℚ) := by
    simp only [rising, ascPochhammer_eval_neg_eq_descPochhammer, hsign, one_mul,
      descPochhammer_eval_eq_descFactorial]
  rw [show -((n : ℚ) + 1) = -((n + 1 : ℕ) : ℚ) by push_cast; rfl, hneg] at h
  rw [hyperTerm, ← rising_half, ← h, Nat.cast_succ]
  rw [show (4 : ℚ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]
  have hd : rising ((n : ℚ) + 1 / 2) k ≠ 0 :=
    (ascPochhammer_pos k _ (by positivity)).ne'
  field_simp [hd, factorial_ne_zero_rat]

private lemma sum_primeCube_fraction {ι : Type*} (s : Finset ι) (f : ι → ℚ) {p : ℕ}
    (hp : p.Prime)
    (h : ∀ i ∈ s, ∃ u v : ℕ, ¬p ∣ v ∧ f i = (p ^ 3 * u : ℕ) / (v : ℚ)) :
    ∃ u v : ℕ, ¬p ∣ v ∧ (∑ i ∈ s, f i) = (p ^ 3 * u : ℕ) / (v : ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 1, hp.not_dvd_one, by simp⟩
  | insert a s ha ih =>
    obtain ⟨u, v, hv, hf⟩ := h a (mem_insert_self _ _)
    obtain ⟨U, V, hV, hS⟩ := ih fun i hi => h i (mem_insert_of_mem hi)
    refine ⟨u * V + U * v, v * V, fun hd => (hp.dvd_mul.mp hd).elim hv hV, ?_⟩
    rw [sum_insert ha, hf, hS]
    have hv' : (v : ℚ) ≠ 0 := by
      exact_mod_cast (fun hz : v = 0 => hv (hz ▸ dvd_zero p))
    have hV' : (V : ℚ) ≠ 0 := by
      exact_mod_cast (fun hz : V = 0 => hV (hz ▸ dvd_zero p))
    push_cast
    field_simp [hv', hV']

/-- OEIS A374605: for every prime p ≥ 5, p³ divides a(n) for every n with ⌈(2p + 1)/3⌉ ≤ n ≤ p − 1.

Moved from `OpenConjectures/NumberTheory/OeisA374605`. -/
public theorem apery_weighted_interval_prime_cube_divisibility_holds :
    apery_weighted_interval_prime_cube_divisibility := by
  intro p hp hp₅ n hlo hhi
  have hn : n < p := by omega
  have hbound : 2 * p + 1 ≤ 3 * n := by omega
  have hC : p ∣ (3 * n).choose n := by
    rw [show 3 * n = (2 * n + 1) + n - 1 by omega]
    apply Nat.SylvesterSchur.prime_dvd_choose_of_dvd_consecutive
      (j := 2 * p - (2 * n + 1)) hp hn (by omega)
    rw [Nat.add_sub_of_le (by omega : 2 * n + 1 ≤ 2 * p)]
    exact dvd_mul_left p 2
  have ht (k : ℕ) (hk : k ∈ range (n + 1)) :
      ∃ u v : ℕ, ¬p ∣ v ∧
        ((3 * n).choose n : ℚ) *
          (hyperTerm (-(n : ℚ) / 2) (-((n : ℚ) + 1) / 2) (n + 1 / 2) k *
            ((2 * n - k).choose n : ℚ) ^ 2) = (p ^ 3 * u : ℕ) / (v : ℚ) := by
    have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [hyperTerm_half]
    by_cases hb : 2 * k ≤ n + 1
    · have hB : p ∣ (2 * n - k).choose n := hp.dvd_choose hn (by omega) (by omega)
      have h₂ : ¬p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
      have hodd : ¬p ∣ oddProduct n k := by
        rw [oddProduct, hp.prime.dvd_finsetProd_iff]
        rintro ⟨j, hj, t, ht⟩
        have hjk := mem_range.mp hj
        have hlo' : p < 2 * n + 2 * j + 1 := by omega
        have hhi' : 2 * n + 2 * j + 1 < 3 * p := by omega
        have hmul₁ : p * 1 < p * t := by simpa only [mul_one, ← ht] using hlo'
        have hmul₂ : p * t < p * 3 := by simpa only [← ht, Nat.mul_comm 3 p] using hhi'
        have heq : t = 2 := by
          have := Nat.lt_of_mul_lt_mul_left hmul₁
          have := Nat.lt_of_mul_lt_mul_left hmul₂
          omega
        rw [heq, Nat.mul_comm p 2] at ht
        omega
      have hv : ¬p ∣ 2 ^ k * oddProduct n k * k.factorial := fun hd => by
        rcases hp.dvd_mul.mp hd with h | h
        · exact (hp.dvd_mul.mp h).elim (fun h => h₂ (hp.dvd_of_dvd_pow h)) hodd
        · exact (Nat.not_le.mpr (hkn.trans_lt hn)) ((hp.dvd_factorial).mp h)
      obtain ⟨u, hu⟩ := hC
      obtain ⟨v, hv'⟩ := hB
      refine ⟨u * (n + 1).descFactorial (2 * k) * v ^ 2, _, hv, ?_⟩
      rw [hu, hv']
      push_cast
      ring
    · refine ⟨0, 1, hp.not_dvd_one, ?_⟩
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
      simp
  have hs := sum_primeCube_fraction (range (n + 1)) _ hp ht
  obtain ⟨u, v, hv, he⟩ := hs
  have hv' : (v : ℚ) ≠ 0 := by
    exact_mod_cast (fun hz : v = 0 => hv (hz ▸ dvd_zero p))
  have he' : weightedAperyBinomialSum n * v = p ^ 3 * u := by
    apply Nat.cast_injective (R := ℚ)
    push_cast
    apply (eq_div_iff hv').mp
    rw [weightedSum_transform, mul_sum, he]
    push_cast
    rfl
  exact ((hp.coprime_iff_not_dvd.mpr hv).pow_left 3).dvd_of_dvd_mul_right ⟨u, he'⟩

end MathlibExt.NumberTheory.OeisA374605Wanted
