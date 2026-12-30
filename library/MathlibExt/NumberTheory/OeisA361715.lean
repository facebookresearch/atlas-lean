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
The Formal Conjectures notice above covers the adapted statement declarations
(`truncatedAperySum` and `truncated_apery_prime_power_congruence`). The Meta notice
covers the new proof, integration/adaptation changes, and freshly written documentation;
no software license is assigned to website or paper prose.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.ModEq

import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Truncated Apéry supercongruence

For every prime `p ≥ 5` and `r ≥ 2`, the truncated sums at `p^r` and `p^(r-1)` agree
modulo `p^(3*r+3)`. This proves Conjecture 2 of [OEIS A361715](https://oeis.org/A361715).

We factor each nonconstant summand in the p-adic integers. At indices divisible by `p`,
the summand at the previous exponent reappears with an extra product over units.
Pairing reciprocals in that product gives the precision needed after summing over
indices with the same power of `p` dividing them. At the other indices we use summation
by parts with reciprocal cubes. We evaluate the case `p = 5`, `r = 2` directly.


## Statement sources

Statement from OEIS A361715, revision 22 (full statement credits in PR #15683); the proof in this file is newly written.

* https://oeis.org/A361715
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_361715_conjecture_2.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/361715_aa75c176.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/361715_aa75c176.lean
-/

namespace MathlibExt.NumberTheory.OeisA361715Wanted

/-- Σ_{k=0}^{n−1} C(n,k)²·C(n+k−1,k). -/
def truncatedAperySum (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, (n.choose k) ^ 2 * n.multichoose k

/-- Conjecture 2 of OEIS A361715: for every prime p ≥ 5 and r ≥ 2, a(pʳ) ≡ a(pʳ⁻¹) (mod p^(3r+3)).
-/
def truncated_apery_prime_power_congruence : Prop :=
  ∀ p r : ℕ, p.Prime → 5 ≤ p → 2 ≤ r →
    Int.ModEq (p ^ (3 * r + 3)) (truncatedAperySum (p ^ r))
      (truncatedAperySum (p ^ (r - 1)))

open Finset
noncomputable section
variable {p : ℕ} [Fact p.Prime]

private abbrev D (m : ℕ) (x : ℤ_[p]) := (p : ℤ_[p]) ^ m ∣ x

variable {a b c : ℕ}

private lemma D.low {x : ℤ_[p]} (h : D a x) (e : b ≤ a) : D b x :=
  (pow_dvd_pow _ e).trans h

private lemma D.times {x y : ℤ_[p]} (h : D a x) (k : D b y) (e : c ≤ a + b) : D c (x * y) :=
  D.low (p := p) (a := a + b) (by rw [D, pow_add]; exact mul_dvd_mul h k) e

private lemma D.left {x : ℤ_[p]} (h : D a x) (z : ℤ_[p]) : D a (z * x) := dvd_mul_of_dvd_right h _

private lemma D.right {x : ℤ_[p]} (h : D a x) (z : ℤ_[p]) : D a (x * z) := dvd_mul_of_dvd_left h _

private lemma D.via {x y z : ℤ_[p]} (h : D a x) (k : D a y) (e : z = x + y) : D a z :=
  by rw [e]; exact dvd_add h k

private lemma dp (p : ℕ) [Fact p.Prime] (a : ℕ) : D a ((p : ℤ_[p]) ^ a) := dvd_refl _

private lemma d1 (p : ℕ) [Fact p.Prime] : D 1 (p : ℤ_[p]) := by simp [D]

private lemma dmod (x : ℤ_[p]) : D 1 x ↔ PadicInt.toZMod x = 0 := by
  rw [D, pow_one, ← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
    ← PadicInt.ker_toZMod, RingHom.mem_ker]

private lemma half {x : ℤ_[p]} (hp : 5 ≤ p) (h : D a (2 * x)) : D a x := by
  have hu : IsUnit (2 : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff]
    simpa using (PadicInt.norm_natCast_eq_one_iff (p := p) (n := 2)).mpr
      (Nat.coprime_of_lt_prime (by decide) (by omega) Fact.out)
  exact hu.dvd_mul_left.mp h

-- Extend reciprocals by zero on multiples of p so every sum can use a full range.
private def u (p : ℕ) [Fact p.Prime] (i : ℕ) : ℤ_[p] :=
  if p ∣ i then 0 else (i : ℤ_[p]).inv

private lemma umul (hi : ¬ p ∣ a) : (a : ℤ_[p]) * u p a = 1 := by
  rw [u, ite_eq_right hi]
  exact PadicInt.mul_inv (PadicInt.norm_natCast_eq_one_iff.mpr
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hi))

private lemma uz (hi : p ∣ a) : u p a = 0 := ite_eq_left hi

private lemma umod (p i : ℕ) [Fact p.Prime] :
    PadicInt.toZMod (u p i) = (i : ZMod p)⁻¹ := by
  by_cases h : p ∣ i
  · rw [uz h, map_zero, (ZMod.natCast_eq_zero_iff i p).mpr h, inv_zero]
  apply eq_inv_of_mul_eq_one_right
  simpa using congrArg (PadicInt.toZMod (p := p)) (umul h)

private def H (p : ℕ) [Fact p.Prime] (m n : ℕ) : ℤ_[p] :=
  ∑ i ∈ range n, u p i ^ m

private lemma blockMod (ha : p ∣ a) (m n : ℕ) :
    PadicInt.toZMod (H p m (a + n)) =
      PadicInt.toZMod (H p m a) + PadicInt.toZMod (H p m n) := by
  simp only [H, sum_range_add, map_add, map_sum, map_pow, umod, Nat.cast_add,
    (ZMod.natCast_eq_zero_iff a p).mpr ha, zero_add]

private lemma harmonicMod (ha : p ∣ a) (m : ℕ) :
    PadicInt.toZMod (H p m a) = (↑(a / p) : ZMod p) * PadicInt.toZMod (H p m p) := by
  obtain ⟨b, rfl⟩ := ha
  rw [Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos]
  induction b with
  | zero => simp [H]
  | succ b ih =>
    rw [Nat.mul_succ, blockMod (dvd_mul_right p b), ih, Nat.cast_succ, add_mul, one_mul]

private lemma smallH (ha : p ∣ a) (hm : b < p - 1) : D 1 (H p b a) := by
  rw [dmod, harmonicMod ha]
  suffices PadicInt.toZMod (H p b p) = 0 by rw [this, mul_zero]
  simp only [H, map_sum, map_pow, umod]
  rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => (i : ZMod p)⁻¹ ^ b)]
  have he : (∑ i : Fin p, (i.val : ZMod p)⁻¹ ^ b) = ∑ i : ZMod p, i⁻¹ ^ b := by
    apply Fintype.sum_equiv (ZMod.finEquiv p)
    intro i
    have e : (ZMod.finEquiv p i).val = i.val := by
      cases p with
      | zero => exact Fin.elim0 i
      | succ => rfl
    change (i.val : ZMod p)⁻¹ ^ b = ((ZMod.finEquiv p) i)⁻¹ ^ b
    rw [← e, ZMod.natCast_zmod_val]
  rw [he]
  refine (Equiv.sum_comp (Equiv.inv (ZMod p)) (fun i => i ^ b)).trans ?_
  exact FiniteField.sum_pow_lt_card_sub_one _ _ (by rw [ZMod.card]; exact hm)

private lemma hFour (ha : p ∣ a) (h : 5 < p ∨ p ^ 2 ∣ a) : D 1 (H p 4 a) := by
  rcases h with h | h
  · exact smallH ha (by omega)
  rw [dmod, harmonicMod ha, (ZMod.natCast_eq_zero_iff _ _).mpr
    ((Nat.dvd_div_iff_mul_dvd ha).mpr (by simpa [sq] using h)), zero_mul]

@[to_additive]
private lemma reflectProd {M : Type} [CommMonoid M] (f : ℕ → M) (n : ℕ)
    (hf : f n = f 0) : (∏ i ∈ range n, f (n - i)) = ∏ i ∈ range n, f i := by
  cases n with
  | zero => simp
  | succ n =>
    rw [prod_range_succ', prod_range_succ', Nat.sub_zero, hf]
    simp only [Nat.succ_sub_succ_eq_sub]
    rw [← prod_range_reflect (fun i => f (i + 1)) n]
    congr 1
    apply prod_congr rfl
    intro i hi
    rw [show n - 1 - i + 1 = n - i by have := mem_range.mp hi; omega]

private lemma pairU (ha : p ∣ a) (hi : b ≤ a) :
    u p b + u p (a - b) = a * (u p b * u p (a - b)) := by
  by_cases h : p ∣ b
  · rw [uz h, uz ((Nat.dvd_sub_iff_right hi ha).mpr h)]
    ring
  have e := umul (mt (Nat.dvd_sub_iff_right hi ha).mp h)
  rw [Nat.cast_sub hi] at e
  linear_combination -u p b * e - u p (a - b) * umul h

private def J (p : ℕ) [Fact p.Prime] (m n : ℕ) : ℤ_[p] :=
  ∑ i ∈ range n, (u p i * u p (n - i)) ^ m

private lemma Jmod (ha : p ∣ a) (h4 : D 1 (H p 4 a)) : D 1 (J p 2 a) := by
  rw [dmod] at h4 ⊢
  rw [← h4, J, H, map_sum, map_sum]
  apply sum_congr rfl
  intro i hi
  simp only [map_pow, map_mul, umod, Nat.cast_sub (mem_range.mp hi).le,
    (ZMod.natCast_eq_zero_iff a p).mpr ha, zero_sub, inv_neg]
  ring

-- Pair i with a - i. Their reciprocal sum has a factor of a.
private lemma pairedSums (ha : p ∣ a) :
    2 * H p 1 a = a * J p 1 a ∧
    2 * (J p 1 a + H p 2 a) = (a : ℤ_[p]) ^ 2 * J p 2 a ∧
    2 * H p 3 a = (a : ℤ_[p]) ^ 3 * J p 3 a - 3 * a * J p 2 a := by
  have he (m : ℕ) : 2 * H p m a =
      ∑ i ∈ range a, (u p i ^ m + u p (a - i) ^ m) := by
    rw [two_mul, H, sum_add_distrib, reflectSum (fun i => u p i ^ m) a
      (by rw [uz ha, uz (dvd_zero p)])]
  constructor
  · rw [he, J, mul_sum]
    exact sum_congr rfl fun i hi => by simpa using pairU ha (mem_range.mp hi).le
  constructor
  · rw [mul_add, he, J, J, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have e := congrArg (fun t : ℤ_[p] => t ^ 2) (pairU ha (mem_range.mp hi).le)
    linear_combination e
  rw [he, J, J, mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  have e := pairU ha (mem_range.mp hi).le
  have e3 := congrArg (fun t : ℤ_[p] => t ^ 3) e
  linear_combination e3 - 3 * u p i * u p (a - i) * e

private lemma castD (h : p ^ b ∣ a) : D b (a : ℤ_[p]) := by
  rw [D, ← Nat.cast_pow]
  exact map_dvd (Nat.castRingHom ℤ_[p]) h

private lemma hCube (hp : 5 ≤ p) (ha : p ∣ a) (hs : p ^ b ∣ a) (hb : 0 < b)
    (hc : c ≤ b + 1) (he : c ≤ b ∨ 5 < p ∨ p ^ 2 ∣ a) : D c (H p 3 a) := by
  apply half hp
  rw [(pairedSums ha).2.2, pow_succ, sq]
  have d := castD hs
  refine dvd_sub (((d.times d (le_refl _)).times d (by omega : c ≤ b + b + b)).right _) ?_
  rcases he with h | h
  · exact ((d.low h).left _).right _
  exact (d.left _).times (Jmod ha (hFour ha h)) hc

private lemma shiftU (ha : p ∣ a) (i : ℕ) :
    u p (a + i) - u p i = -(a : ℤ_[p]) * u p i * u p (a + i) := by
  by_cases h : p ∣ i
  · rw [uz h, uz (dvd_add ha h)]
    ring
  have e := umul (mt (Nat.dvd_add_right ha).mp h)
  rw [Nat.cast_add] at e
  linear_combination u p i * e - u p (a + i) * umul h

-- Translating a block changes the sum of reciprocal squares by a multiple of p^(s+e).
-- The linear term uses reciprocal cubes and the quadratic term uses fourth powers.
private lemma shiftSquare (hp : 5 ≤ p) {s e n : ℕ} (hn : p ^ s ∣ n)
    (hs : 0 < s) (he : e ≤ 2) (he' : e ≤ s ∨ 5 < p) (hy : p ^ s ∣ a) :
    D (s + e) (H p 2 (a + n) - H p 2 a - H p 2 n) := by
  have hn' := (dvd_pow_self p hs.ne').trans hn
  have ha := (dvd_pow_self p hs.ne').trans hy
  let w (i : ℕ) := 2 * u p i ^ 3 * u p (a + i) + u p i ^ 2 * u p (a + i) ^ 2
  have hw : D (s + e) ((a : ℤ_[p]) ^ 2 * ∑ i ∈ range n, w i) := by
    rw [sq]
    have d := (castD hy).times (castD hy) (le_refl _)
    by_cases h : e ≤ s
    · exact (d.low (by omega : s + e ≤ s + s)).right _
    refine d.times (b := 1) ?_ (by omega)
    rw [dmod]
    have h4 := (dmod _).mp (hFour hn' (.inl (he'.resolve_left h)))
    rw [← mul_zero (3 : ZMod p), ← h4, H, map_sum, map_sum, mul_sum]
    apply sum_congr rfl
    intro i hi
    simp only [w, map_add, map_mul, map_pow, map_ofNat, umod, Nat.cast_add,
      (ZMod.natCast_eq_zero_iff a p).mpr ha, zero_add]
    ring
  refine D.via hw (((castD hy).times
    (hCube hp hn' hn hs (by omega : e ≤ s + 1) (by tauto)) (le_refl _)).left (-2)) ?_
  simp only [H, sum_range_add, add_sub_cancel_left, mul_sum, ← sum_sub_distrib,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  dsimp [w]
  linear_combination (u p (a + i) + u p i - a * u p i * (u p (a + i) + 2 * u p i)) *
    shiftU ha i

private lemma squareBlocks (hp : 5 ≤ p) {s e : ℕ} (hs : 0 < s)
    (he : e ≤ 2) (he' : e ≤ s ∨ 5 < p) (a : ℕ) :
    D (s + e) (H p 2 (p ^ s * a) - (a : ℤ_[p]) * H p 2 (p ^ s)) := by
  induction a with
  | zero => simp [H, D]
  | succ a ih =>
    rw [Nat.mul_succ, Nat.cast_succ]
    exact D.via (shiftSquare hp (dvd_refl _) hs he he' (dvd_mul_right _ a)) ih (by ring)

private lemma squareDiv (hp : 5 ≤ p) {s : ℕ} (hs : 0 < s) : D s (H p 2 (p ^ s)) := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases h : 0 < s
    · rw [pow_succ]
      exact D.via (squareBlocks hp h (by decide : 1 ≤ 2)
        (.inl h) p) ((d1 p).times (ih h) (by omega : s + 1 ≤ 1 + s)) (by ring)
    rw [show s = 0 by omega, pow_one]
    exact smallH (dvd_refl _) (by omega)

private lemma pairEstimate (hp : 5 ≤ p) {s e : ℕ} (hs : 0 < s)
    (he : e ≤ 2) (he' : e ≤ s ∨ 5 < p) (a : ℕ) :
    D (s + e) (J p 1 (p ^ s * a) + (a : ℤ_[p]) * H p 2 (p ^ s)) := by
  have ha := dvd_mul_of_dvd_left (dvd_pow_self p hs.ne') a
  have d := castD (b := s) (dvd_mul_right (p ^ s) a)
  have hj : D (s + e) (J p 1 (p ^ s * a) + H p 2 (p ^ s * a)) := by
    apply half hp
    rw [(pairedSums ha).2.1, sq]
    by_cases h : e ≤ s
    · exact (d.times d (by omega : s + e ≤ s + s)).right _
    exact (d.times d (le_refl _)).times
      (Jmod ha (hFour ha (.inl (he'.resolve_left h)))) (by omega)
  exact D.via hj ((squareBlocks hp hs he he' a).left (-1)) (by ring)

private def f (t : ℤ_[p]) := (1 - t) ^ 2 * (1 + t)

-- The factors contributed by the indices prime to p.
private def G (p : ℕ) [Fact p.Prime] (r n : ℕ) : ℤ_[p] :=
  ∏ i ∈ range n, f ((p : ℤ_[p]) ^ r * u p i)

private lemma prodLinear (v w : ℕ → ℤ_[p]) (n m : ℕ)
    (hv : ∀ i < n, D m (w i)) (hw : ∀ i < n, D (m + m) (v i - 1 - w i)) :
    D (m + m) ((∏ i ∈ range n, v i) - 1 - ∑ i ∈ range n, w i) := by
  induction n with
  | zero => simp [D]
  | succ n ih =>
    rw [prod_range_succ, sum_range_succ]
    have hs : D m (∑ i ∈ range n, w i) :=
      dvd_sum fun i hi => hv i (Nat.lt_succ_of_lt (mem_range.mp hi))
    have h := hw n (Nat.lt_succ_self n)
    have d := hv n (Nat.lt_succ_self n)
    have h' : D m (v n - 1) := D.via (h.low (by omega : m ≤ m + m)) d (by ring)
    have e := ih (fun i hi => hv i (by omega)) (fun i hi => hw i (by omega))
    refine D.via (e.right (v n)) (dvd_add h (hs.times h' (le_refl _))) ?_
    ring

private lemma fLinear {x : ℤ_[p]} (h : D a x) : D (a + a) (f x - 1 - (-x)) := by
  rw [show f x - 1 - (-x) = x * x * (x - 1) by unfold f; ring]
  exact (h.times h (le_refl _)).right _

private lemma prodF (v : ℕ → ℤ_[p]) (n m : ℕ) (hv : ∀ i < n, D m (v i)) :
    D (m + m) ((∏ i ∈ range n, f (v i)) - 1 + ∑ i ∈ range n, v i) := by
  simpa only [sum_neg_distrib, sub_neg_eq_add] using
    prodLinear (fun i => f (v i)) (fun i => -v i) n m
      (fun i hi => dvd_neg.mpr (hv i hi)) (fun i hi => fLinear (hv i hi))

private lemma prodFDiv (v : ℕ → ℤ_[p]) (n m : ℕ) (hv : ∀ i < n, D m (v i)) :
    D m ((∏ i ∈ range n, f (v i)) - 1) :=
  D.via ((prodF v n m hv).low (by omega : m ≤ m + m))
    (dvd_neg.mpr (dvd_sum (s := range n) (f := v) fun i hi => hv i (mem_range.mp hi))) (by ring)

private lemma gDiv (p : ℕ) [Fact p.Prime] (r n : ℕ) : D r (G p r n - 1) :=
  prodFDiv _ _ _ fun _ _ => (dp p r).right _

private lemma pairedF {x y : ℤ_[p]} (hx : D a x) (hy : D a y) :
    D (a + a) ((1 + x) ^ 2 * (1 + y) - 1 - (2 * x + y)) := by
  exact D.via ((hx.times hx (le_refl _)).right (1 + y))
    ((hx.times hy (le_refl _)).left 2) (by ring)

-- Multiply by the reflected product. Each paired factor is 1 modulo p^(r+s),
-- so its linear term suffices modulo p^(2*(r+s)).
private lemma gSquare {r s n : ℕ} (hs : 0 < s) (hr : s ≤ r) (hn : p ^ s ∣ n) :
    D (r + s + (r + s)) (G p r n ^ 2 - 1 -
      ((p : ℤ_[p]) ^ r * (3 * (p : ℤ_[p]) ^ r - (n : ℤ_[p]))) * J p 1 n) := by
  have ha := (dvd_pow_self p hs.ne').trans hn
  let N := (p : ℤ_[p]) ^ r
  let A := N * (N - (n : ℤ_[p]))
  let B := N * (N + (n : ℤ_[p]))
  have d : D s N := (dp p r).low hr
  have da : D (r + s) A := (dp p r).times (dvd_sub d (castD hn)) (le_refl _)
  have db : D (r + s) B := (dp p r).times (dvd_add d (castD hn)) (le_refl _)
  let v i := u p i * u p (n - i)
  have h : G p r n ^ 2 = ∏ i ∈ range n, (1 + A * v i) ^ 2 * (1 + B * v i) := by
    rw [sq, G]
    conv_lhs =>
      rhs
      rw [← reflectProd _ n (by rw [uz ha, uz (dvd_zero p)])]
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    have h₁ : (1 - N * u p i) * (1 - N * u p (n - i)) = 1 + A * v i := by
      dsimp [v, A]
      linear_combination -N * pairU ha (mem_range.mp hi).le
    have h₂ : (1 + N * u p i) * (1 + N * u p (n - i)) = 1 + B * v i := by
      dsimp [v, B]
      linear_combination N * pairU ha (mem_range.mp hi).le
    rw [← h₁, ← h₂]
    unfold f
    dsimp [N]
    ring
  have h' : N * (3 * N - (n : ℤ_[p])) * J p 1 n = ∑ i ∈ range n, (2 * (A * v i) + B * v i) := by
    rw [J, mul_sum]
    apply sum_congr rfl
    intro i _
    dsimp [A, B, v]
    ring
  rw [h, h']
  refine prodLinear _ _ _ _ (fun i _ => dvd_add ((da.right _).left _) (db.right _))
    fun i _ => pairedF (da.right _) (db.right _)

private lemma gEstimate (hp : 5 ≤ p) {s r e : ℕ} (hs : 0 < s) (hr : s < r)
    (he : e ≤ 2) (he' : e ≤ s ∨ 5 < p) (a : ℕ) :
    D (r + s + (s + e)) (2 * (G p r (p ^ s * a) - 1) +
      (p : ℤ_[p]) ^ r * (3 * (p : ℤ_[p]) ^ r - ((p ^ s * a : ℕ) : ℤ_[p])) *
        ((a : ℤ_[p]) * H p 2 (p ^ s))) := by
  let n := p ^ s * a
  have hn : p ^ s ∣ n := dvd_mul_right _ _
  have ha := (dvd_pow_self p hs.ne').trans hn
  have h₁ : D s (H p 1 n) := by
    apply half hp
    rw [(pairedSums ha).1]
    exact (castD hn).right _
  have dg : D (r + s) (G p r n - 1) := by
    have h := prodF (fun i => (p : ℤ_[p]) ^ r * u p i) n r
      (fun _ _ => (dp p r).right _)
    rw [← mul_sum] at h
    have h' := (dp p r).times h₁ (le_refl _)
    simp only [H, pow_one] at h'
    unfold G
    exact D.via (h.low (by omega : r + s ≤ r + r)) (h'.left (-1)) (by ring)
  have dc : D (r + s) ((p : ℤ_[p]) ^ r * (3 * (p : ℤ_[p]) ^ r - (n : ℤ_[p]))) :=
    (dp p r).times (b := s) (dvd_sub (((dp p r).low hr.le).left 3) (castD hn)) (le_refl _)
  have h := gSquare (r := r) hs hr.le hn
  have hv := D.via h ((dg.times dg (le_refl _)).left (-1))
    (z := 2 * (G p r n - 1) - (p : ℤ_[p]) ^ r * (3 * (p : ℤ_[p]) ^ r - (n : ℤ_[p])) * J p 1 n)
    (by ring)
  exact D.via (hv.low (by omega : r + s + (s + e) ≤ r + s + (r + s)))
    (dc.times (pairEstimate hp hs he he' a) (le_refl _)) (by unfold n; ring)

-- The quotient p^r / k is integral on the range of the sum. At zero we use zero.
private def q (p : ℕ) [Fact p.Prime] : ℕ → ℕ → ℤ_[p]
  | 0, k => u p k
  | r + 1, k => if p ∣ k then q p r (k / p) else (p : ℤ_[p]) ^ (r + 1) * u p k

private lemma qMul (r k : ℕ) : q p (r + 1) (p * k) = q p r k := by
  rw [q, ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos]

private lemma qUnit (r : ℕ) (hk : ¬ p ∣ a) : q p r a = (p : ℤ_[p]) ^ r * u p a := by
  cases r with
  | zero => simp [q]
  | succ r => rw [q, ite_eq_right hk]

private lemma qZero (r : ℕ) : q p r 0 = 0 := by
  induction r with
  | zero => exact uz (dvd_zero p)
  | succ r ih => simpa using (qMul (p := p) r 0).trans ih

private lemma qProp {r k : ℕ} (hk : k < p ^ r) :
    D 1 (q p r k) ∧ (0 < k → (k : ℤ_[p]) * q p r k = ↑(p ^ r : ℕ)) := by
  induction r generalizing k with
  | zero =>
    rw [pow_zero] at hk
    rw [show k = 0 by omega, qZero]
    exact ⟨dvd_zero _, by omega⟩
  | succ r ih =>
    rw [pow_succ'] at hk
    by_cases h : p ∣ k
    · obtain ⟨k, rfl⟩ := h
      rw [qMul, pow_succ', Nat.cast_mul, Nat.cast_mul, mul_assoc]
      obtain ⟨hd, he⟩ := ih (Nat.lt_of_mul_lt_mul_left hk)
      exact ⟨hd, fun hpos => by rw [he (Nat.pos_of_mul_pos_left hpos)]⟩
    rw [qUnit _ h]
    refine ⟨((dp p (r + 1)).low (by omega : 1 ≤ r + 1)).right _, fun _ => ?_⟩
    rw [mul_left_comm, umul h, mul_one, Nat.cast_pow]

private def P (p : ℕ) [Fact p.Prime] (r k : ℕ) : ℤ_[p] :=
  ∏ i ∈ range k, f (q p r i)

private lemma pDiv {r k : ℕ} (hk : k ≤ p ^ r) : D 1 (P p r k - 1) :=
  prodFDiv _ _ _ fun _ hi => (qProp (hi.trans_le hk)).1

private lemma pSucc (r k : ℕ) : P p r (k + 1) = P p r k * f (q p r k) :=
  prod_range_succ _ _

private lemma pChoose {r k : ℕ} (hk : k < p ^ r) :
    P p r (k + 1) =
      ((p ^ r - 1).choose k : ℤ_[p]) ^ 2 * ((p ^ r + k).choose k : ℤ_[p]) := by
  induction k with
  | zero => simp [P, qZero, f]
  | succ k ih =>
    let n := p ^ r
    have he := (qProp hk).2 (Nat.succ_pos _)
    have hnz : ((k + 1 : ℕ) : ℤ_[p]) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have h₁ : ((n - 1).choose (k + 1) : ℤ_[p]) =
        ((n - 1).choose k : ℤ_[p]) * (q p r (k + 1) - 1) := by
      apply mul_right_cancel₀ hnz
      rw [← Nat.cast_mul, Nat.choose_succ_right_eq, Nat.cast_mul, Nat.sub_sub,
        Nat.add_comm 1 k, Nat.cast_sub (show k + 1 ≤ n from hk.le), mul_assoc, sub_mul, one_mul,
        mul_comm (q _ _ _), he]
    have h₂ : ((n + (k + 1)).choose (k + 1) : ℤ_[p]) =
        ((n + k).choose k : ℤ_[p]) * (1 + q p r (k + 1)) := by
      apply mul_right_cancel₀ hnz
      rw [← Nat.cast_mul, ← Nat.add_assoc, ← Nat.add_one_mul_choose_eq, Nat.cast_mul,
        mul_assoc, add_mul, one_mul, mul_comm (q _ _ _), he]
      simp only [n, Nat.cast_add, Nat.cast_one]
      ring
    rw [pSucc, ih (by omega)]
    change _ = ((n - 1).choose (k + 1) : ℤ_[p]) ^ 2 * ((n + (k + 1)).choose (k + 1) : ℤ_[p])
    rw [h₁, h₂]
    unfold f n
    ring

private def T (p : ℕ) [Fact p.Prime] (r k : ℕ) := q p r k ^ 3 * P p r k

private lemma sumFormula (p r : ℕ) [Fact p.Prime] :
    (truncatedAperySum (p ^ r) : ℤ_[p]) = 1 + ∑ k ∈ range (p ^ r), T p r k := by
  have hn : 0 < p ^ r := pow_pos (Fact.out : p.Prime).pos _
  unfold truncatedAperySum
  rw [Nat.cast_sum]
  conv_rhs => lhs; rw [← show (∑ k ∈ range (p ^ r), if k = 0 then (1 : ℤ_[p]) else 0) = 1 by
    simp [hn]]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  cases k with
  | zero => simp [T, qZero, Nat.multichoose_eq]
  | succ k =>
    have he := (qProp (mem_range.mp hk)).2 (Nat.succ_pos _)
    have hnz : ((k + 1 : ℕ) : ℤ_[p]) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have h₁ : ((p ^ r).choose (k + 1) : ℤ_[p]) =
        q p r (k + 1) * ((p ^ r - 1).choose k : ℤ_[p]) := by
      apply mul_right_cancel₀ hnz
      have h := Nat.add_one_mul_choose_eq (p ^ r - 1) k
      rw [Nat.sub_add_cancel hn] at h
      rw [← Nat.cast_mul, ← h, Nat.cast_mul, mul_right_comm (q _ _ _), mul_comm (q _ _ _), he]
    have h₂ : ((p ^ r).multichoose (k + 1) : ℤ_[p]) =
        q p r (k + 1) * ((p ^ r + k).choose k : ℤ_[p]) := by
      apply mul_right_cancel₀ hnz
      rw [Nat.multichoose_eq, ← Nat.add_assoc, Nat.add_sub_cancel, ← Nat.cast_mul,
        Nat.choose_succ_right_eq, Nat.add_sub_cancel, Nat.cast_mul,
        mul_right_comm (q _ _ _), mul_comm (q _ _ _), he, mul_comm]
    rw [ite_eq_right (Nat.succ_ne_zero _), zero_add, T, pChoose (by have := mem_range.mp hk; omega),
      Nat.cast_mul, Nat.cast_pow, h₁, h₂]
    ring

@[to_additive]
private lemma splitProd {M : Type} [CommMonoid M] (p n : ℕ) (hp : 0 < p)
    (v w : ℕ → M) (hz : ∀ k, p ∣ k → w k = 1) (hu : ∀ k, ¬p ∣ k → w k = v k) :
    (∏ k ∈ range (p * n), v k) =
      (∏ k ∈ range (p * n), w k) * ∏ k ∈ range n, v (p * k) := by
  have e : (∏ k ∈ range n, v (p * k)) =
      ∏ k ∈ range (p * n), if p ∣ k then v k else 1 := by
    rw [← prod_filter]
    refine prod_bij (fun k _ => p * k) ?_ ?_ ?_ (fun _ _ => rfl)
    · exact fun k hk => mem_filter.mpr
        ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hk) hp), dvd_mul_right _ _⟩
    · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h
    · intro k hk
      obtain ⟨hm, j, rfl⟩ := mem_filter.mp hk
      exact ⟨j, mem_range.mpr (Nat.lt_of_mul_lt_mul_left (mem_range.mp hm)), rfl⟩
  rw [e, ← prod_mul_distrib]
  apply prod_congr rfl
  intro k _
  by_cases h : p ∣ k
  · rw [hz k h, ite_eq_left h, one_mul]
  rw [hu k h, ite_eq_right h, mul_one]

private lemma pMul (r k : ℕ) :
    P p (r + 1) (p * k) = G p (r + 1) (p * k) * P p r k := by
  unfold P G
  rw [splitProd p k (Fact.out : p.Prime).pos (fun i => f (q p (r + 1) i))
    (fun i => f ((p : ℤ_[p]) ^ (r + 1) * u p i))
    (fun i h => by simp [uz h, f]) (fun i h => by rw [qUnit _ h])]
  simp only [qMul]

private lemma tMul (r k : ℕ) :
    T p (r + 1) (p * k) = T p r k * G p (r + 1) (p * k) := by
  rw [T, qMul, pMul, T]
  ring

private lemma Hstep (p m k : ℕ) [Fact p.Prime] :
    H p m (k + 1) = H p m k + u p k ^ m := sum_range_succ _ _

private lemma hOne (hp : 5 ≤ p) : D 2 (H p 1 p) := by
  have h : D 1 (J p 1 p + H p 2 p) := by
    apply half hp
    rw [(pairedSums (dvd_refl p)).2.1]
    exact ((dp p 2).low (by decide : 1 ≤ 2)).right _
  have hj : D 1 (J p 1 p) :=
    D.via h ((smallH (dvd_refl p) (by omega : 2 < p - 1)).left (-1)) (by ring)
  apply half hp
  rw [(pairedSums (dvd_refl p)).1]
  exact (d1 p).times hj (le_refl _)

private lemma crossDiv (hp : 5 ≤ p) :
    D 1 (∑ i ∈ range p, u p i * H p 1 i) := by
  have e (n : ℕ) : 2 * (∑ i ∈ range n, u p i * H p 1 i) =
      (H p 1 n) ^ 2 - H p 2 n := by
    induction n with
    | zero => simp [H]
    | succ n ih =>
      rw [sum_range_succ, mul_add, ih, Hstep p 1, Hstep p 2]
      ring
  apply half hp
  rw [e, sq]
  exact dvd_sub (((hOne hp).low (by decide : 1 ≤ 2)).right _)
    (smallH (dvd_refl p) (by omega))

private lemma pOne (i : ℕ) (hi : i < p) :
    D 2 (P p 1 i - 1 + (p : ℤ_[p]) * H p 1 i) := by
  have e (j : ℕ) (hj : j < i) : q p 1 j = (p : ℤ_[p]) * u p j := by
    by_cases hz : j = 0
    · simp [hz, qZero, uz (dvd_zero p)]
    have h : ¬p ∣ j := fun h => (hj.trans hi).not_ge (Nat.le_of_dvd (by omega) h)
    rw [qUnit _ h, pow_one]
  have h := prodF (q p 1) i 1 fun j hj => by rw [e j hj]; exact (d1 p).right _
  rw [sum_congr (s₂ := range i) (g := fun j => (p : ℤ_[p]) * u p j)
    rfl (fun j hj => e j (mem_range.mp hj)), ← mul_sum] at h
  simpa only [H, pow_one, P] using h

-- At the last two levels of the sum we need cancellation between unit indices.
private lemma weightedMod {d m : ℕ} (hd : 0 < d) (hm : m < p - 1)
    (X : ℕ → ℤ_[p]) (hx : ∀ i, D 2 (X i - 1)) :
    D 1 (∑ i ∈ range (p ^ d), u p i ^ m * (P p d i * X i)) := by
  refine D.via (smallH (dvd_pow_self p hd.ne') hm) (x := H p m (p ^ d))
    (y := ∑ i ∈ range (p ^ d), u p i ^ m * (P p d i * X i - 1)) ?_ ?_
  · apply dvd_sum
    intro i hi
    apply D.left
    exact D.via ((pDiv (mem_range.mp hi).le).right (X i))
      ((hx i).low (by decide : 1 ≤ 2)) (by ring)
  rw [H, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

private lemma weightedOne (hp : 5 ≤ p) (X : ℕ → ℤ_[p]) (hx : ∀ i, D 2 (X i - 1)) :
    D 2 (∑ i ∈ range p, u p i * (P p 1 i * X i)) := by
  have h : D 2 (∑ i ∈ range p, u p i * (P p 1 i * X i - 1 + (p : ℤ_[p]) * H p 1 i)) := by
    apply dvd_sum
    intro i hi
    exact (D.via (pOne i (mem_range.mp hi)) ((hx i).left (P p 1 i))
      (z := P p 1 i * X i - 1 + (p : ℤ_[p]) * H p 1 i) (by ring)).left _
  have h' : D 2 (H p 1 p - (p : ℤ_[p]) * ∑ i ∈ range p, u p i * H p 1 i) :=
    dvd_sub (hOne hp) ((d1 p).times (crossDiv hp) (le_refl _))
  refine D.via h h' ?_
  rw [H, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

private lemma weighted (hp : 5 ≤ p) {d : ℕ} (hd : 0 < d)
    (X : ℕ → ℤ_[p]) (hx : ∀ i, D 2 (X i - 1)) :
    D (3 - d) (∑ i ∈ range (p ^ d),
      (3 * (p : ℤ_[p]) ^ d * u p i ^ 2 - u p i) * (P p d i * X i)) := by
  have h : D (3 - d) (∑ i ∈ range (p ^ d), u p i * (P p d i * X i)) := by
    by_cases hd' : d = 1
    · rw [hd', pow_one]
      exact weightedOne hp X hx
    simpa only [pow_one] using (weightedMod hd (by omega : 1 < p - 1) X hx).low
      (by omega : 3 - d ≤ 1)
  have h₂ := (dp p d).times (weightedMod hd (by omega : 2 < p - 1) X hx)
    (by omega : 3 - d ≤ d + 1)
  refine D.via (h₂.left 3) (h.left (-1)) ?_
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

private lemma D.cube {x : ℤ_[p]} (h : D a x) : D (3 * a) (x ^ 3) := by
  rw [pow_succ, sq]
  exact (h.times h (le_refl _)).times h (by omega)

private lemma unitSimplify (k : ℕ) (v : ℤ_[p]) :
    u p k ^ 3 * (3 * v - (k : ℤ_[p])) * (k : ℤ_[p]) =
      3 * v * u p k ^ 2 - u p k := by
  by_cases hk : p ∣ k
  · simp [uz hk]
  linear_combination (3 * v * u p k ^ 2 - (k : ℤ_[p]) * u p k ^ 2 - u p k) * umul hk

-- For indices p^s * i with p ∤ i, put d = r - s. After removing the common factor C,
-- only d = 1 and d = 2 need further powers of p from the weighted sum.
private lemma layer (hp : 5 ≤ p) {s d : ℕ} (hs : 0 < s) (hd : 0 < d)
    (hr : 3 ≤ d + s ∨ 5 < p) (X : ℕ → ℤ_[p]) (hx : ∀ i, D 2 (X i - 1)) :
    D (3 * (d + s) + 3) (∑ i ∈ range (p ^ d),
      ((p : ℤ_[p]) ^ d * u p i) ^ 3 * (P p d i * X i) *
        (G p (d + s) (p ^ s * i) - 1)) := by
  let C := ((p : ℤ_[p]) ^ d) ^ 3 * (p : ℤ_[p]) ^ (d + s) * (p : ℤ_[p]) ^ s *
    H p 2 (p ^ s)
  have dc : D (3 * d + (d + s) + s + s) C :=
    (((dp p d).cube.times (dp p (d + s)) (le_refl _)).times (dp p s) (le_refl _)).times
      (squareDiv hp hs) (le_refl _)
  have h := dc.times (weighted hp hd X hx)
    (by omega : 3 * (d + s) + 3 ≤ 3 * d + (d + s) + s + s + (3 - d))
  apply half hp
  apply (dvd_add_left h).mp
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply dvd_sum
  intro i _
  have hg := gEstimate hp hs (by omega : s < d + s) (by omega : 3 - d ≤ 2)
    (by omega : 3 - d ≤ s ∨ 5 < p) i
  have ht := (((dp p d).right (u p i)).cube.right (P p d i * X i)).times hg
    (by omega : 3 * (d + s) + 3 ≤ 3 * d + (d + s + s + (s + (3 - d))))
  refine D.via ht (dvd_zero _) ?_
  rw [add_zero]
  rw [← unitSimplify, Nat.cast_mul, Nat.cast_pow, pow_add]
  unfold C
  rw [pow_add]
  ring

-- Descend through the multiples of p, retaining the product from the higher levels.
private lemma multiples (hp : 5 ≤ p) (d s : ℕ) (hs : 0 < s) (hr : 3 ≤ d + s ∨ 5 < p)
    (X : ℕ → ℤ_[p]) (hx : ∀ i, D 2 (X i - 1)) :
    D (3 * (d + s) + 3) (∑ i ∈ range (p ^ d),
      T p d i * X i * (G p (d + s) (p ^ s * i) - 1)) := by
  induction d generalizing s X with
  | zero => simp [T, qZero, D]
  | succ d ih =>
    have hl := layer hp hs (Nat.succ_pos d) hr X hx
    rw [pow_succ'] at hl ⊢
    rw [splitSum p (p ^ d) (Fact.out : p.Prime).pos _
      (fun i => ((p : ℤ_[p]) ^ (d + 1) * u p i) ^ 3 * (P p (d + 1) i * X i) *
        (G p (d + 1 + s) (p ^ s * i) - 1))
      (fun i h => by simp [uz h]) (fun i h => by rw [T, qUnit _ h]; ring)]
    apply dvd_add hl
    by_cases hd : d = 0
    · subst d
      simp [T, qZero]
    let Y (i : ℕ) := G p (d + 1) (p * i) * X (p * i)
    have hy (i : ℕ) : D 2 (Y i - 1) :=
      D.via (((gDiv p (d + 1) (p * i)).low (by omega : 2 ≤ d + 1)).right (X (p * i)))
        (hx (p * i)) (by unfold Y; ring)
    have hi := ih (s + 1) (by omega) (by omega) Y hy
    rw [show d + (s + 1) = d + 1 + s by omega] at hi
    refine D.via hi (dvd_zero _) ?_
    rw [add_zero]
    apply sum_congr rfl
    intro i _
    rw [tMul, pow_succ p s, mul_assoc (p ^ s)]
    unfold Y
    ring

-- The first-order correction to summation by parts repeats modulo p on each block.
private lemma correction (hp : 5 ≤ p) {r : ℕ} (hr : 2 ≤ r) :
    D 3 ((p : ℤ_[p]) ^ r * ∑ i ∈ range (p ^ r), H p 3 (i + 1) * u p i) := by
  by_cases h : 3 ≤ r
  · exact ((dp p r).low h).right _
  have h' : r = 2 := by omega
  subst r
  refine (dp p 2).times (b := 1) ?_ (by decide)
  rw [dmod, sq, map_sum]
  let v (i : ℕ) := PadicInt.toZMod (H p 3 (i + 1) * u p i)
  have e (b : ℕ) : (∑ i ∈ range (p * b), v i) = (b : ZMod p) * ∑ i ∈ range p, v i := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.mul_succ, sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
      congr 1
      apply sum_congr rfl
      intro i _
      have ha := dvd_mul_right p b
      have h₃ := (dmod _).mp (smallH ha (by omega : 3 < p - 1))
      simp only [v, map_mul, Nat.add_assoc, blockMod ha, h₃, zero_add, umod, Nat.cast_add,
        (ZMod.natCast_eq_zero_iff _ _).mpr ha]
  exact (e p).trans (by simp)

private lemma hq (hp : 5 ≤ p) {r k : ℕ} (hr : 2 ≤ r) (he : 3 ≤ r ∨ 5 < p)
    (hk : k < p ^ r) (hd : p ∣ k) : D 3 (H p 3 k * q p r k) := by
  by_cases hz : k = 0
  · simp [hz, qZero, D]
  have eq := (qProp hk).2 (Nat.pos_of_ne_zero hz)
  rw [Nat.cast_pow] at eq
  have d : D 1 (k : ℤ_[p]) := castD (by simpa using hd : p ^ 1 ∣ k)
  have h : D 3 ((p : ℤ_[p]) ^ r * J p 2 k) := by
    rcases he with h | h
    · exact ((dp p r).low h).right _
    exact (dp p r).times (Jmod hd (hFour hd (.inl h))) (by omega)
  apply half hp
  rw [← mul_assoc, (pairedSums hd).2.2]
  refine D.via (((dp p r).times d (by omega : 3 ≤ r + 1)).right
    ((k : ℤ_[p]) * J p 3 k)) (h.left (-3)) ?_
  rw [← eq]
  ring

private lemma unitStep (hp : 5 ≤ p) {r k : ℕ} (hr : 2 ≤ r) (he : 3 ≤ r ∨ 5 < p)
    (hk : k < p ^ r) :
    D 3 (H p 3 (k + 1) * (P p r (k + 1) - P p r k) +
      (p : ℤ_[p]) ^ r * (H p 3 (k + 1) * u p k)) := by
  rw [pSucc]
  by_cases hd : p ∣ k
  · rw [Hstep, uz hd]
    refine D.via ((hq hp hr he hk hd).right
      (P p r k * (q p r k ^ 2 - q p r k - 1))) (dvd_zero _) ?_
    unfold f
    ring
  rw [qUnit r hd]
  have d := (dp p r).right (u p k)
  have h := (fLinear d).low (by omega : 3 ≤ r + r)
  refine D.via ((h.left (P p r k)).left (H p 3 (k + 1)))
    ((d.times (pDiv hk.le) (by omega : 3 ≤ r + 1)).left (-H p 3 (k + 1))) ?_
  ring

private lemma unitSum (hp : 5 ≤ p) {r : ℕ} (hr : 2 ≤ r) (he : 3 ≤ r ∨ 5 < p) :
    D 3 (∑ k ∈ range (p ^ r), u p k ^ 3 * P p r k) := by
  have ht (n : ℕ) : (∑ k ∈ range n, u p k ^ 3 * P p r k) =
      H p 3 n * P p r n - ∑ k ∈ range n, H p 3 (k + 1) * (P p r (k + 1) - P p r k) := by
    induction n with
    | zero => simp [H]
    | succ n ih =>
      rw [sum_range_succ, sum_range_succ, ih, Hstep p 3 n]
      ring
  have hc := hCube hp (dvd_pow_self p (by omega : r ≠ 0)) (dvd_refl _)
    (by omega : 0 < r) (by omega : 3 ≤ r + 1) (by omega)
  rw [ht]
  refine dvd_sub (hc.right _) ((dvd_add_left (correction hp hr)).mp ?_)
  rw [mul_sum, ← sum_add_distrib]
  exact dvd_sum fun k hk => unitStep hp hr he (mem_range.mp hk)

private lemma difference (hp : 5 ≤ p) {r : ℕ} (hr : 2 ≤ r + 1)
    (he : 3 ≤ r + 1 ∨ 5 < p) :
    D (3 * (r + 1) + 3) ((truncatedAperySum (p ^ (r + 1)) : ℤ_[p]) -
      (truncatedAperySum (p ^ r) : ℤ_[p])) := by
  have hu := (dp p (r + 1)).cube.times (unitSum hp hr he) (le_refl _)
  have hm := multiples hp r 1 (by decide) he (fun _ => 1) (fun _ => by simp [D])
  simp only [mul_one, pow_one] at hm
  rw [sumFormula, sumFormula, pow_succ' p r,
    splitSum p (p ^ r) (Fact.out : p.Prime).pos (T p (r + 1))
      (fun i => ((p : ℤ_[p]) ^ (r + 1)) ^ 3 * (u p i ^ 3 * P p (r + 1) i))
      (fun i h => by simp [uz h]) (fun i h => by rw [T, qUnit _ h]; ring)]
  refine D.via hu hm ?_
  rw [pow_succ' p r, mul_sum]
  simp only [tMul, mul_sub, mul_one, sum_sub_distrib]
  ring

private lemma intCongruence {m x y : ℕ} (h : D m ((x : ℤ_[p]) - (y : ℤ_[p]))) :
    Int.ModEq ((p : ℤ) ^ m) (x : ℤ) (y : ℤ) := by
  rw [D, ← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
    map_sub, map_natCast, map_natCast, sub_eq_zero] at h
  rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff]
  simpa using h

set_option maxHeartbeats 2000000 in
-- Expanding the 25 summands and their factorials requires extra reduction steps.
private lemma fiveTwo : Int.ModEq (5 ^ 9) (truncatedAperySum 25) (truncatedAperySum 5) := by
  norm_num [truncatedAperySum, sum_range_succ, Nat.multichoose_eq,
    Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial, Int.ModEq]

end

/-- Conjecture 2 of OEIS A361715: for every prime p ≥ 5 and r ≥ 2, a(pʳ) ≡ a(pʳ⁻¹) (mod p^(3r+3)).

Moved from `OpenConjectures/NumberTheory/OeisA361715`. -/
public theorem truncated_apery_prime_power_congruence_holds : truncated_apery_prime_power_congruence
    := by
  intro p r hp h₅ hr
  have primeFact : Fact p.Prime := ⟨hp⟩
  by_cases he : 3 ≤ r ∨ 5 < p
  · cases r with
    | zero => omega
    | succ r => exact intCongruence (difference h₅ hr he)
  have hp' : p = 5 := by omega
  have hr' : r = 2 := by omega
  subst p r
  exact fiveTwo

end MathlibExt.NumberTheory.OeisA361715Wanted
