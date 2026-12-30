/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The definitions and theorem statement are adapted from the following source files.

google-deepmind/formal-conjectures, revision 67338a157bbb8d87e9a349d662f82a868bda6327
  FormalConjectures/OEIS/Auto/357565_28f73f3b.lean
epoch-research/LeanOpenProblems, revision 782ad77ad7dd1182f7b21c1601f9b50a14344a35
  apn/data/oeis/Isolated/A357565_conjecture_2.lean
  apn/data/oeis/Sources/357565_28f73f3b.lean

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

import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Weighted multichoose supercongruence

Write `n = p*m`. Separate the terms at multiples of `p` from the terms inside each block
of length `p`, then divide the difference of the weighted sums by `n³`. Pairing the unit
factors at the end of each block and summing by parts leaves two harmonic sums. The
triangular partial fraction identity in `triangle` relates them to the required precision.

We keep the terms rational until the last divisibility test. In particular the scaled
reciprocal-square average carries a factor of three, even at the prime three.

Statement: OEIS A357565, revision 10, Conjecture 2 (not read; unverified).

Statement sources, from the module's former `SOURCE-CONTEXT.md` (kept in pull request #15683):

* https://oeis.org/A357565
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/A357565_conjecture_2.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/357565_28f73f3b.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/357565_28f73f3b.lean
-/

open Finset

namespace MathlibExt.NumberTheory.OeisA357565Wanted

/-- At least `k` digits of divisibility, including the case of zero. -/
private def P (p k : ℕ) (x : ℚ) : Prop := padicNorm p x ≤ padicNorm p p ^ k

variable {p k d : ℕ} [hp : Fact p.Prime] {x y z : ℚ}

omit hp in
private lemma P.eq (h : P p k x) (e : x = y) : P p k y := e ▸ h

private lemma P.weaken (h : P p k x) (e : d ≤ k) : P p d x :=
  le_trans h (pow_le_pow_of_le_one (padicNorm.nonneg _) (padicNorm.of_nat _) e)

private lemma P.int (h : P p k x) : P p 0 x := h.weaken (Nat.zero_le _)

omit hp in
private lemma P.zero : P p k 0 := by
  unfold P
  rw [padicNorm.zero]
  exact pow_nonneg (padicNorm.nonneg _) _

private lemma P.nat (m : ℕ) : P p 0 m := by simpa [P] using padicNorm.of_nat (p := p) m

private lemma P.one : P p 0 1 := by simp [P]

private lemma P.two : P p 0 2 := by simpa using P.nat (p := p) 2

private lemma P.three : P p 0 3 := by simpa using P.nat (p := p) 3

private lemma P.six : P p 0 6 := by simpa using P.nat (p := p) 6

private lemma P.prime : P p 1 p := by simp [P]

private lemma P.add (h : P p k x) (g : P p k y) : P p k (x + y) :=
  padicNorm.nonarchimedean.trans (max_le h g)

private lemma P.sub (h : P p k x) (g : P p k y) : P p k (x - y) :=
  padicNorm.sub.trans (max_le h g)

private lemma P.neg (h : P p k x) : P p k (-x) := by simpa [P] using h

private lemma P.mul (h : P p k x) (g : P p d y) : P p (k + d) (x * y) := by
  unfold P
  rw [padicNorm.mul, pow_add]
  exact mul_le_mul h g (padicNorm.nonneg _) (pow_nonneg (padicNorm.nonneg _) _)

private lemma P.right (h : P p k x) (g : P p 0 y) : P p k (x * y) := h.mul g

private lemma P.left (h : P p k y) (g : P p 0 x) : P p k (x * y) := (h.right g).eq (mul_comm ..)

private lemma P.pow (h : P p k x) (n : ℕ) : P p (k * n) (x ^ n) := by
  induction n with
  | zero => simpa using (P.one (p := p))
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul h

private lemma P.pow₀ (h : P p 0 x) (n : ℕ) : P p 0 (x ^ n) := by simpa using h.pow n

private lemma P.inv (h : ¬p ∣ d) : P p 0 (d : ℚ)⁻¹ := by
  rw [P, ← one_div, padicNorm.div, (padicNorm.nat_eq_one_iff _).mpr h]
  simp

private lemma P.cancel (h : P p k (d * x)) (hd : ¬p ∣ d) : P p k x := by
  simpa [P, padicNorm.mul, (padicNorm.nat_eq_one_iff _).mpr hd] using h

private lemma P.cancelP (h : P p (k + 1) (p * x)) : P p k x := by
  have hn := padicNorm.nonneg (p := p) (p : ℚ)
  have ht : 0 < padicNorm p p := lt_of_le_of_ne hn
    (Ne.symm (padicNorm.ne_zero (by exact_mod_cast hp.out.ne_zero)))
  rw [P, padicNorm.mul, pow_succ', mul_le_mul_iff_right₀ ht] at h
  exact h

private lemma P.half (h : P p k x) (hp3 : 3 ≤ p) : P p k (x / 2) := by
  have hn : ¬p ∣ 2 := fun hd => by have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega
  simpa [div_eq_mul_inv] using h.right (P.inv hn)

private lemma P.ctwo (h : P p k (2 * x)) (hp3 : 3 ≤ p) : P p k x :=
  (h.half hp3).eq (by ring)

private lemma P.sum {α : Type*} {s : Finset α} {f : α → ℚ} (h : ∀ i ∈ s, P p k (f i)) :
    P p k (∑ i ∈ s, f i) := padicNorm.sum_le' h (pow_nonneg (padicNorm.nonneg _) _)

private lemma P.sumSub {α : Type*} {s : Finset α} {f g : α → ℚ}
    (h : ∀ i ∈ s, P p k (f i - g i)) : P p k (∑ i ∈ s, f i - ∑ i ∈ s, g i) := by
  rw [← sum_sub_distrib]
  exact P.sum h

private lemma P.powSub (h : P p k (x - y)) (g : P p 0 y) (n : ℕ) : P p k (x ^ n - y ^ n) := by
  have hx := (h.int.add g).eq (show x - y + y = x by ring)
  induction n with
  | zero => simp only [pow_zero, sub_self]; exact P.zero
  | succ n ih => exact ((ih.right hx).add (h.left (g.pow₀ n))).eq (by ring)

private lemma P.unitSub (h : P p 1 (x - 1)) : P p 0 x :=
  (h.int.add P.one).eq (by ring)

private lemma P.mulSub {u v : ℚ} (h : P p k (x - y)) (g : P p k (u - v))
    (hy : P p 0 y) (hu : P p 0 u) : P p k (x * u - y * v) :=
  ((h.right hu).add (g.left hy)).eq (by ring)

omit hp in
private lemma below {i : ℕ} (hi : i ∈ Ico 1 p) : ¬p ∣ i :=
  fun h => (mem_Ico.mp hi).2.not_ge (Nat.le_of_dvd (mem_Ico.mp hi).1 h)

private lemma recip {i : ℕ} (hi : i ∈ Ico 1 p) : P p 0 (i : ℚ)⁻¹ := P.inv (below hi)

private lemma reflect (m : ℕ) (f : ℕ → ℚ) :
    (∑ i ∈ Ico 1 m, f (m - i)) = ∑ i ∈ Ico 1 m, f i := by
  rw [sum_Ico_reflect f _ (by omega), show m + 1 - m = 1 by omega, Nat.add_sub_cancel]

private def H (p d : ℕ) : ℚ := ∑ i ∈ Ico 1 p, (i : ℚ)⁻¹ ^ d

private lemma Hint (n : ℕ) : P p 0 (H p n) := P.sum fun _ hi => (recip hi).pow₀ n

private lemma negRecip {i : ℕ} (hi : i ∈ Ico 1 p) :
    P p 1 (((p - i : ℕ) : ℚ)⁻¹ - -(i : ℚ)⁻¹) := by
  have h := mem_Ico.mp hi
  have hj : p-i ∈ Ico 1 p := mem_Ico.mpr (by omega)
  refine ((P.prime.right (recip hi)).right (recip hj)).eq ?_
  have ha : (i : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h.1
  have hb : (p : ℚ) - i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h.2.ne')
  rw [Nat.cast_sub h.2.le]
  field_simp
  ring

private lemma Hodd (n : ℕ) (ho : Odd n) (hp3 : 3 ≤ p) : P p 1 (H p n) := by
  apply P.ctwo _ hp3
  rw [two_mul, H]
  conv => arg 3; lhs; rw [← reflect p (fun i => (i : ℚ)⁻¹ ^ n)]
  rw [← sum_add_distrib]
  apply P.sum
  intro i hi
  simpa only [ho.neg_pow, sub_neg_eq_add] using (negRecip hi).powSub (recip hi).neg n

private lemma doubleSum {m : ℕ} (hm : Odd m) (f : ℕ → ℚ) :
    (∑ i ∈ Ico 1 m, f (2 * i % m)) = ∑ i ∈ Ico 1 m, f i := by
  have hc := Nat.coprime_two_right.mpr hm
  have h : ∀ i ∈ Ico 1 m, 2 * i % m ∈ Ico 1 m := by
    intro i hi
    refine mem_Ico.mpr ⟨Nat.pos_of_ne_zero fun e => ?_, Nat.mod_lt _ hm.pos⟩
    exact below hi (hc.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero e))
  have inj : ∀ i j, i ∈ Ico 1 m → j ∈ Ico 1 m → 2 * i % m = 2 * j % m → i = j :=
    fun i j hi hj e => (Nat.ModEq.cancel_left_of_coprime hc (show 2*i ≡ 2*j [MOD m] from e)
      ).eq_of_lt_of_lt (mem_Ico.mp hi).2 (mem_Ico.mp hj).2
  refine sum_bij (fun i _ => 2 * i % m) h (fun i hi j hj => inj i j hi hj) ?_ (fun _ _ => rfl)
  intro j hj
  obtain ⟨i, hi, e⟩ := surj_on_of_inj_on_of_card_le (fun i _ => 2 * i % m) h inj le_rfl j hj
  exact ⟨i, hi, e.symm⟩

/-- Doubling also works for the scaled reciprocals of a longer prime-power interval. -/
private lemma doubled {m c : ℕ} (hm : Odd m) (hc : m = p * c)
    (hu : ∀ i ∈ Ico 1 m, P p 0 ((c : ℚ) / i)) (n : ℕ) :
    P p 1 ((2 ^ n - 1) * ∑ i ∈ Ico 1 m, ((c : ℚ) / i) ^ n) := by
  rw [sub_mul, one_mul]
  conv => arg 3; lhs; rhs; rw [← doubleSum hm (fun i => ((c : ℚ) / i) ^ n)]
  rw [mul_sum]
  apply P.sumSub
  intro i hi
  let j := 2 * i % m
  have hj : j ∈ Ico 1 m := by
    refine mem_Ico.mpr ⟨Nat.pos_of_ne_zero fun e => ?_, Nat.mod_lt _ hm.pos⟩
    exact below hi ((Nat.coprime_two_right.mpr hm).dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero e))
  have hi0 : (i : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (mem_Ico.mp hi).1
  have hj0 : (j : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (mem_Ico.mp hj).1
  have hr : (j : ℚ) + p * c * ↑(2 * i / m) = 2 * i := by
    exact_mod_cast (show j + p * c * (2 * i / m) = 2 * i by rw [← hc]; exact Nat.mod_add_div ..)
  rw [← mul_pow]
  refine P.powSub ?_ (hu i hi) n
  change P p 1 (2 * ((c : ℚ) / j) - c / i)
  refine (((P.prime.right (P.nat (2 * i / m))).right (hu i hi)).right (hu j hj)).eq ?_
  field_simp
  linear_combination (c : ℚ) * hr

private lemma Hdouble (hp3 : 3 ≤ p) (n : ℕ) : P p 1 ((2 ^ n - 1) * H p n) := by
  simpa [H, one_div] using doubled (hp.out.odd_of_ne_two (by omega)) (mul_one p).symm
    (fun i hi => by simpa [one_div] using recip hi) n

private lemma Htwo (hp5 : 5 ≤ p) : P p 1 (H p 2) := by
  apply P.cancel (d := 3)
  · convert Hdouble (by omega : 3 ≤ p) 2 using 2
    norm_num
  · exact below (mem_Ico.mpr (by omega))

private lemma Hfour (hp7 : 7 ≤ p) : P p 1 (H p 4) := by
  apply P.cancel (d := 3 * 5)
  · convert Hdouble (by omega : 3 ≤ p) 4 using 2
    norm_num
  · rw [hp.out.dvd_mul]
    exact not_or.mpr ⟨below (mem_Ico.mpr (by omega)), below (mem_Ico.mpr (by omega))⟩

private lemma pairSum (m : ℕ) (f g : ℕ → ℚ) :
    (∑ i ∈ Ico 1 m, f i) * (∑ i ∈ Ico 1 m, g i) =
    (∑ i ∈ Ico 1 m, f i * g i) +
      (∑ j ∈ Ico 1 m, ∑ i ∈ Ico 1 j, f i * g j) +
      (∑ j ∈ Ico 1 m, ∑ i ∈ Ico 1 j, f j * g i) := by
  rw [sum_mul_sum, ← sum_Ico_Ico_comm' 1 m (fun i j => f i * g j), ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨h, g'⟩ := mem_Ico.mp hi
  rw [← sum_Ico_consecutive (fun j => f i * g j) (by omega : 1 ≤ i + 1) g',
    sum_Ico_succ_top h]
  ring

private def K (p a b : ℕ) : ℚ :=
  ∑ j ∈ Ico 1 p, ∑ i ∈ Ico 1 j, (i : ℚ)⁻¹ ^ a * (j : ℚ)⁻¹ ^ b

private lemma Hcross (p a b : ℕ) : H p a * H p b = H p (a + b) + K p a b + K p b a := by
  unfold H K
  rw [pairSum]
  simp only [pow_add, mul_comm]

private lemma K13 (hp7 : 7 ≤ p) : P p 1 (K p 1 3) := by
  have he : P p 1 (K p 3 1 - K p 1 3) := by
    unfold K
    conv => arg 3; lhs; rw [← reflect p (fun j => ∑ i ∈ Ico 1 j,
      (i : ℚ)⁻¹ ^ 3 * (j : ℚ)⁻¹ ^ 1)]
    rw [← sum_Ico_Ico_comm' 1 p (fun i j => (i : ℚ)⁻¹ ^ 1 * (j : ℚ)⁻¹ ^ 3)]
    apply P.sumSub
    intro i hi
    have hi' := mem_Ico.mp hi
    rw [← show (∑ j ∈ Ico (i+1) p, ((p-j : ℕ) : ℚ)⁻¹ ^ 3 * ((p-i : ℕ) : ℚ)⁻¹ ^ 1) =
      ∑ j ∈ Ico 1 (p-i), (j : ℚ)⁻¹ ^ 3 * ((p-i : ℕ) : ℚ)⁻¹ ^ 1 by
        rw [sum_Ico_reflect (fun j => (j : ℚ)⁻¹ ^ 3 * ((p-i : ℕ) : ℚ)⁻¹ ^ 1) _ (by omega),
          show p+1-p = 1 by omega, show p+1-(i+1) = p-i by omega]]
    apply P.sumSub
    intro j hj
    have hj' : j ∈ Ico 1 p := by simp only [mem_Ico] at *; omega
    have h := ((negRecip hj').powSub (recip hj').neg 3).mulSub (negRecip hi)
      ((recip hj').neg.pow₀ 3) (recip (mem_Ico.mpr (by omega) : p-i ∈ Ico 1 p))
    exact h.eq (by ring)
  apply P.ctwo _ (by omega)
  have hs := ((Hodd 1 (by decide) (by omega : 3 ≤ p)).right (Hint 3)).sub (Hfour hp7)
  refine (hs.sub he).eq ?_
  rw [Hcross, show 1 + 3 = 4 by rfl]
  ring

private lemma Hone (hp5 : 5 ≤ p) : P p 2 (H p 1) := by
  have e : P p 2 (2 * H p 1 + p * H p 2) := by
    rw [two_mul, H, H]
    conv => arg 3; lhs; lhs; rw [← reflect p (fun i => (i : ℚ)⁻¹ ^ 1)]
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply P.sum
    intro i hi
    have h := mem_Ico.mp hi
    have hj : p-i ∈ Ico 1 p := mem_Ico.mpr (by omega)
    refine (((P.prime.pow 2).right ((recip hi).pow₀ 2)).right (recip hj)).eq ?_
    have ha : (i : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h.1
    have hb : (p : ℚ) - i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h.2.ne')
    rw [Nat.cast_sub h.2.le]
    field_simp
    ring
  exact ((e.sub (P.prime.mul (Htwo hp5))).eq (add_sub_cancel_right ..)).ctwo (by omega)

/-- Sum over `i + k < p` in two ways, using `1/(i k) = (1/i + 1/k)/(i+k)`. -/
private lemma triangle (p : ℕ) :
    (∑ j ∈ Ico 1 p, ∑ i ∈ Ico 1 j, (i : ℚ)⁻¹ * ((p-j : ℕ) : ℚ)⁻¹) =
      2 * K p 1 1 := by
  trans ∑ j ∈ Ico 1 p, ∑ i ∈ Ico 1 j, (i : ℚ)⁻¹ * ((j-i : ℕ) : ℚ)⁻¹
  · rw [← sum_Ico_Ico_comm' 1 p (fun i j => (i : ℚ)⁻¹ * ((p-j : ℕ) : ℚ)⁻¹),
      ← sum_Ico_Ico_comm' 1 p (fun i j => (i : ℚ)⁻¹ * ((j-i : ℕ) : ℚ)⁻¹)]
    apply sum_congr rfl
    intro i hi
    refine sum_nbij' (fun j => p+i-j) (fun j => p+i-j) ?_ ?_ ?_ ?_ ?_ <;>
      simp only [mem_Ico] at * <;> intros <;> first | omega | (congr 3; omega)
  unfold K
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  simp only [pow_one, two_mul]
  conv => rhs; rhs; rw [← reflect j (fun i => (i : ℚ)⁻¹ * (j : ℚ)⁻¹)]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_Ico.mp hi
  have ha : (i : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h.1
  have hb : (j : ℚ) - i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h.2.ne')
  have hc : (j : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (mem_Ico.mp hj).1
  rw [Nat.cast_sub h.2.le]
  field_simp
  ring

private lemma K12 (hp7 : 7 ≤ p) : P p 3 (2 * p * K p 1 2 - 3 * H p 2) := by
  have he : P p 3 (2 * K p 1 1 + K p 1 1 + p * K p 1 2 + (p : ℚ)^2 * K p 1 3) := by
    rw [← triangle]
    unfold K
    simp only [mul_sum, ← sum_add_distrib]
    apply P.sum
    intro j hj
    apply P.sum
    intro i hi
    have h := mem_Ico.mp hj
    have hi' : i ∈ Ico 1 p := by simp only [mem_Ico] at *; omega
    have hr : p-j ∈ Ico 1 p := mem_Ico.mpr (by omega)
    refine ((((P.prime.pow 3).right (recip hi')).right ((recip hj).pow₀ 3)).right (recip hr)).eq ?_
    have ha : (j : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h.1
    have hb : (p : ℚ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h.2.ne')
    rw [Nat.cast_sub h.2.le]
    field_simp
    ring
  have hg := he.sub ((P.prime.pow 2).mul (K13 hp7))
  have hh := ((Hone (by omega : 5 ≤ p)).pow 2).weaken (by decide : 3 ≤ 2*2)
  refine ((hg.left P.two).sub (hh.left P.three)).eq ?_
  rw [sq (H p 1), Hcross, show 1 + 1 = 2 by rfl]
  ring

private lemma P.four : P p 0 4 := by simpa using P.nat (p := p) 4
private lemma P.five : P p 0 5 := by simpa using P.nat (p := p) 5

local macro "integral" : tactic => `(tactic|
  with_reducible repeat' first
    | assumption | exact P.zero | exact P.one | exact P.two | exact P.three
    | exact P.four | exact P.five | exact P.six | apply P.nat | apply P.pow₀ | apply P.right
    | apply P.neg | apply P.add | apply P.sub | apply Hint)

private lemma cast_ne {i m : ℕ} (h : i ∈ Ico 1 m) : (i : ℚ) ≠ 0 := by
  exact_mod_cast Nat.ne_of_gt (mem_Ico.mp h).1

private lemma pn : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero

/-- A second-order expansion, used both after reflection and on a translated block. -/
private lemma shiftCube (hx : P p 0 x⁻¹) (hz : P p 0 (x + y)⁻¹)
    (hy : P p 1 y) (hx0 : x ≠ 0) (hz0 : x + y ≠ 0) :
    P p 3 ((x + y)⁻¹ ^ 3 - (x⁻¹ ^ 3 - 3 * y * x⁻¹ ^ 4 + 6 * y ^ 2 * x⁻¹ ^ 5)) := by
  have ht := hy.int
  have ht' : P p 0 (10 + 15 * (y * x⁻¹) + 6 * (y * x⁻¹)^2) := by
    have h10 : P p 0 10 := by simpa using P.nat (p := p) 10
    have h15 : P p 0 15 := by simpa using P.nat (p := p) 15
    integral
  refine ((((hy.pow 3).neg.right (hx.pow₀ 3)).right (hz.pow₀ 3)).right ht').eq ?_
  field_simp
  ring

private lemma Hthree (hp3 : 3 ≤ p) : P p 3 (2 * H p 3 + 3 * p * H p 4) := by
  have he : P p 3 (H p 3 - (-(H p 3) - 3 * p * H p 4 - 6 * (p : ℚ)^2 * H p 5)) := by
    unfold H
    conv => arg 3; lhs; rw [← reflect p (fun i => (i : ℚ)⁻¹ ^ 3)]
    simp only [mul_sum, ← sum_neg_distrib, ← sum_sub_distrib]
    apply P.sum
    intro i hi
    have h := mem_Ico.mp hi
    have hj : p-i ∈ Ico 1 p := mem_Ico.mpr (by omega)
    have hu := recip hj
    have hn := cast_ne hj
    have eq : ((p-i : ℕ) : ℚ) = -(i : ℚ) + p := by rw [Nat.cast_sub h.2.le]; ring
    rw [eq] at hu hn ⊢
    have hx : P p 0 (-(i : ℚ))⁻¹ := by rw [inv_neg]; exact (recip hi).neg
    refine (shiftCube hx hu P.prime (neg_ne_zero.mpr (cast_ne hi)) hn).eq ?_
    rw [inv_neg]
    ring
  exact (he.sub (((P.prime.pow 2).mul (Hodd 5 (by decide) hp3)).left P.six)).eq (by ring)

private lemma Hthree' (hp7 : 7 ≤ p) : P p 2 (H p 3) := by
  have h := Hthree (by omega : 3 ≤ p)
  apply P.ctwo _ (by omega)
  exact ((h.weaken (by decide : 2 ≤ 3)).sub ((P.prime.mul (Hfour hp7)).left P.three)).eq (by ring)

private def U (p b i : ℕ) : ℚ := ((p : ℚ) * b + i)⁻¹

private lemma Uint (b : ℕ) {i : ℕ} (hi : i ∈ Ico 1 p) : P p 0 (U p b i) := by
  have h : ¬p ∣ p * b + i := fun hd => below hi ((Nat.dvd_add_right (dvd_mul_right p b)).mp hd)
  simpa [U] using P.inv h

omit hp in
private lemma Une (b : ℕ) {i : ℕ} (hi : i ∈ Ico 1 p) : (p : ℚ) * b + i ≠ 0 := by
  have : 0 < i := (mem_Ico.mp hi).1
  positivity

private lemma Udiff {i b c : ℕ} (hi : i ∈ Ico 1 p) (h : P p k ((b : ℚ) - c)) :
    P p (k+1) (U p b i - U p c i) := by
  refine (((h.mul P.prime).neg.right (Uint b hi)).right (Uint c hi)).eq ?_
  unfold U
  rw [inv_sub_inv' (Une b hi) (Une c hi)]
  ring

private lemma Umod (b : ℕ) {i : ℕ} (hi : i ∈ Ico 1 p) : P p 1 (U p b i - (i : ℚ)⁻¹) := by
  simpa [U] using Udiff hi ((P.nat b).sub (P.nat 0))

/-- The average of an integral 1-Lipschitz function loses at most one digit.
We only need the bound on integer intervals, not a continuous extension. -/
private lemma average (f : ℕ → ℚ) (hi : ∀ i, P p 0 (f i))
    (hl : ∀ k b c : ℕ, P p k ((b : ℚ) - c) → P p k (f b - f c))
    (j : ℕ) : P p 0 ((p : ℚ) * (∑ i ∈ range j, f i) / j) := by
  have aux (n a : ℕ) : P p n (p * ∑ i ∈ range (p^n * a), f i) := by
    induction n with
    | zero => exact (P.sum (fun i _ => hi i)).left (P.nat p)
    | succ n ih =>
      let m := p^n * a
      have hm : P p n m := by
        simpa [m] using ((P.prime (p := p)).pow n).right (P.nat a)
      have hr (b : ℕ) : P p (n + 1) (p * ∑ i ∈ range (b*m), f i -
          b * (p * ∑ i ∈ range m, f i)) := by
        induction b with
        | zero =>
          simp only [Nat.cast_zero, zero_mul, range_zero, sum_empty, mul_zero, sub_zero]
          exact P.zero
        | succ b hb =>
          rw [Nat.succ_mul, sum_range_add, Nat.cast_succ]
          have e : P p n ((∑ i ∈ range m, f (b*m+i)) - ∑ i ∈ range m, f i) := by
            refine P.sumSub fun i _ => hl n _ _ ?_
            push_cast
            simpa only [add_sub_cancel_right] using (hm.left (P.nat b))
          exact (hb.add (e.mul P.prime)).eq (by ring)
      rw [pow_succ', mul_assoc]
      exact ((hr p).add ((ih.mul P.prime).eq (mul_comm ..))).eq (by dsimp [m]; ring)
  by_cases hj : j = 0
  · rw [hj, Nat.cast_zero, div_zero]; exact P.zero
  obtain ⟨n, a, ha, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hj p hp.out.ne_one
  clear hj
  have hn : padicNorm p ((p : ℚ)^n) = padicNorm p p ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, padicNorm.mul, ih, pow_succ]
  rw [P, padicNorm.div, Nat.cast_mul, Nat.cast_pow, padicNorm.mul ((p : ℚ)^n), hn,
    (padicNorm.nat_eq_one_iff _).mpr ha, mul_one, pow_zero]
  apply div_le_one_of_le₀ (aux n a)
  exact pow_nonneg (padicNorm.nonneg _) _

private def I (p d j : ℕ) : ℚ := ∑ b ∈ range j, ∑ i ∈ Ico 1 p, U p b i ^ d

private def tailSq (p b : ℕ) : ℚ :=
  ∑ i ∈ Ico 1 p, -3 * (b * (i : ℚ)⁻¹)^5 *
    (6 + 5 * p * (b * (i : ℚ)⁻¹)) * U p b i ^ 2

private lemma tailAvg (j : ℕ) : P p 0 (p * (∑ b ∈ range j, tailSq p b) / (j : ℚ)) := by
  apply average
  · intro b
    apply P.sum
    intro i hi
    have hu := Uint b hi
    have ht := recip hi
    integral
  intro k b c h
  apply P.sumSub
  intro i hi
  have hb := (P.nat b).right (recip hi)
  have hc := (P.nat c).right (recip hi)
  have e := (h.right (recip hi)).eq (show _ = b * (i : ℚ)⁻¹ - c * (i : ℚ)⁻¹ by ring)
  have f := ((e.powSub hc 5).left P.three.neg).eq
    (show _ = -3 * (b * (i : ℚ)⁻¹)^5 - -3 * (c * (i : ℚ)⁻¹)^5 by ring)
  have g := (e.left (P.five.right (P.nat p))).eq
    (show _ = (6 + 5*p*(b*(i : ℚ)⁻¹)) - (6 + 5*p*(c*(i : ℚ)⁻¹)) by ring)
  have t := ((Udiff hi h).weaken (Nat.le_succ k)).powSub (Uint c hi) 2
  exact (f.mulSub g (by integral) (by integral)).mulSub t (by integral) ((Uint b hi).pow₀ 2)

private lemma blockSq (p b : ℕ) :
    3 * (∑ i ∈ Ico 1 p, U p b i ^ 2) =
      3 * H p 2 - 6 * (p*b : ℚ) * H p 3 + 9 * (p*b : ℚ)^2 * H p 4 -
      12 * (p*b : ℚ)^3 * H p 5 + 15 * (p*b : ℚ)^4 * H p 6 + (p : ℚ)^5 * tailSq p b := by
  unfold H tailSq
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hi0 := cast_ne hi
  have hu := Une b hi
  unfold U
  field_simp
  ring

private def C (p : ℕ) : ℚ := 3 * H p 2 / p - 3 * p * H p 4
private def A (p : ℕ) : ℚ := 3 * p * H p 4

/-- The correction terms in the discrete antiderivative of a block, after factoring out
its argument. The denominators of the power sums cancel except for a factor of two. -/
private def correction (p : ℕ) (x : ℚ) : ℚ :=
  -(3 * p * (2 * H p 3 + 3 * p * H p 4) * (x - 1) / 2) -
    3 * (p : ℚ)^3 * H p 5 * x * (x-1)^2 +
    (p : ℚ)^4 * H p 6 * (x-1) * (2*x-1) * (3*x^2-3*x-1) / 2

private lemma smallCorrection (hp3 : 3 ≤ p) (j : ℕ) : P p 4 (correction p j) := by
  unfold correction
  apply P.add
  · apply P.sub
    · exact ((((P.prime.left P.three).mul (Hthree hp3)).right
        ((P.nat j).sub P.one)).half hp3).neg
    · exact ((((P.prime.pow 3).left P.three).mul (Hodd 5 (by decide) hp3)).right
        (P.nat j)).right (by integral)
  · exact (((((P.prime.pow 4).right (Hint 6)).right (by integral)).right (by integral)).right
      (by integral)).half hp3

private def F (p j : ℕ) : ℚ := 3 * I p 2 j / ((p : ℚ) * j)

set_option maxHeartbeats 600000 in
-- Normalize the finite difference of the degree-five primitive after clearing denominators.
private lemma prefixSq (j : ℕ) :
    3 * I p 2 j = j * ((p : ℚ) * (C p + A p * j^2) + correction p j) +
      (p : ℚ)^5 * ∑ b ∈ range j, tailSq p b := by
  induction j with
  | zero => simp [I]
  | succ j ih =>
    rw [show I p 2 (j+1) = I p 2 j + ∑ i ∈ Ico 1 p, U p j i ^ 2 from sum_range_succ ..,
      mul_add, ih, blockSq, sum_range_succ, Nat.cast_succ]
    unfold C A correction
    have h := pn (p := p)
    field_simp
    ring

private lemma Fmod (hp3 : 3 ≤ p) {j : ℕ} (hj : 0 < j) :
    P p 3 (F p j - (C p + A p * j^2)) := by
  apply P.cancelP
  refine ((smallCorrection hp3 j).add ((P.prime.pow 4).right (tailAvg j))).eq ?_
  have h := pn (p := p)
  unfold F
  rw [prefixSq]
  field_simp
  ring

/-! ### Product expansion and polynomial moments -/

private lemma prodExpansion {α : Type*} (s : Finset α) (f : α → ℚ) (hx : P p 0 x)
    (hu : ∀ i ∈ s, P p 0 (f i)) (hp3 : 3 ≤ p) :
    ∃ r : ℚ, P p 0 r ∧ (∏ i ∈ s, (1 + x * f i)) =
      1 + x * (∑ i ∈ s, f i) + x^2 * (((∑ i ∈ s, f i)^2 - ∑ i ∈ s, f i^2) / 2 + x*r) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, P.zero, by simp⟩
  | @insert a s ha ih =>
    have hu' : ∀ i ∈ s, P p 0 (f i) := fun i hi => hu i (mem_insert_of_mem hi)
    obtain ⟨r, hr, e⟩ := ih hu'
    have h2 := P.sum (fun i hi => (hu' i hi).pow₀ 2)
    have h := (((P.sum hu').pow₀ 2).sub h2).half hp3
    refine ⟨r + f a * (((∑ i ∈ s, f i)^2 - ∑ i ∈ s, f i^2) / 2 + x*r),
      hr.add ((hu a (mem_insert_self ..)).right (h.add (hx.right hr))), ?_⟩
    rw [prod_insert ha, sum_insert ha, sum_insert ha, e]
    ring

private lemma prodClose {α : Type*} (s : Finset α) (f : α → ℚ) (h : ∀ i ∈ s, P p k (f i)) :
    P p k ((∏ i ∈ s, (1 + f i)) - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, sub_self]; exact P.zero
  | @insert a s ha ih =>
    have e := ih fun i hi => h i (mem_insert_of_mem hi)
    have ht := (e.int.add P.one).eq (sub_add_cancel ..)
    rw [prod_insert ha]
    exact (e.add ((h a (mem_insert_self ..)).right ht)).eq (by ring)

/-- All the small prime cases outside this range are checked separately. -/
private structure Scale (p m : ℕ) : Prop where
  odd : 3 ≤ p
  power : ∃ k : ℕ, m = p ^ (k+1)
  large : 7 ≤ p ∨ P p 3 m

variable {m j : ℕ}

private lemma Scale.pos (h : Scale p m) : 0 < m := by
  obtain ⟨k, rfl⟩ := h.power
  exact pow_pos hp.out.pos _

private lemma Scale.small (h : Scale p m) : P p 1 m := by
  obtain ⟨k, rfl⟩ := h.power
  rw [pow_succ, Nat.cast_mul]
  exact P.prime.left (P.nat _)

private lemma Scale.kill (h : Scale p m) (hx : P p 0 x) (hx' : 7 ≤ p → P p 2 x) :
    P p 3 (m * x) := by
  rcases h.large with e | e
  · exact h.small.mul (hx' e)
  · exact e.right hx

private lemma Scale.drop (h : Scale p m) (hx : P p 0 x) (hx' : 7 ≤ p → P p 1 x) :
    P p 3 (p * m * x) := by
  rcases h.large with e | e
  · exact (P.prime.mul h.small).mul (hx' e)
  · exact (e.left (P.nat _)).right hx

private def X (m i : ℕ) : ℚ := (m : ℚ) / i
private def B (m j : ℕ) : ℚ := ∏ i ∈ Ico 1 j, (1 + X m i)
private def Y (m j : ℕ) : ℚ := X m j * B m j

private lemma Xmul (m : ℕ) (hj : 0 < j) : j * X m j = m := by
  unfold X
  field_simp

private lemma Xsmall (h : Scale p m) (hj : j ∈ Ico 1 m) : P p 1 (X m j) := by
  obtain ⟨k, rfl⟩ := h.power
  obtain ⟨hj1, hjm⟩ := mem_Ico.mp hj
  obtain ⟨s, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.ne_of_gt hj1) p hp.out.ne_one
  have hs : s < k + 1 := by
    have ht := Nat.le_of_dvd hj1 (dvd_mul_right (p^s) u)
    exact lt_of_not_ge fun e => hjm.not_ge ((Nat.pow_le_pow_right hp.out.pos e).trans ht)
  unfold X
  rw [show k+1 = (k-s+1)+s by omega, pow_add, Nat.cast_mul, Nat.cast_mul,
    mul_comm ((p^s : ℕ) : ℚ) (u : ℚ),
    mul_div_mul_right _ _ (by exact_mod_cast pow_ne_zero s hp.out.ne_zero : (p^s : ℕ) ≠ (0 : ℚ))]
  rw [pow_succ, Nat.cast_mul, div_eq_mul_inv]
  exact (P.prime.left (P.nat _)).right (P.inv hu)

private lemma Xint (h : Scale p m) (hj : j ∈ Ico 1 (m + 1)) : P p 0 (X m j) := by
  have e := mem_Ico.mp hj
  by_cases he : j = m
  · subst j
    have hm : (m : ℚ) ≠ 0 := by exact_mod_cast h.pos.ne'
    rw [X, div_self hm]; exact P.one
  exact (Xsmall h (mem_Ico.mpr (by omega) : j ∈ Ico 1 m)).int

private lemma Bone (h : Scale p m) (hj : j ≤ m) : P p 1 (B m j - 1) := by
  refine prodClose _ _ fun i hi => Xsmall h ?_
  simp only [mem_Ico] at *
  omega

private lemma Bint (h : Scale p m) (hj : j ≤ m + 1) : P p 0 (B m j) := by
  have e : P p 0 (B m j - 1) := by
    refine prodClose _ _ fun i hi => Xint h ?_
    simp only [mem_Ico] at *
    omega
  exact (e.add P.one).eq (sub_add_cancel ..)

private lemma Bsucc (m : ℕ) (hj : 0 < j) : B m (j+1) = B m j + Y m j := by
  unfold B Y
  rw [prod_Ico_succ_top hj]
  unfold B
  ring

private lemma Btop (hm : 0 < m) : B m (m + 1) = 2 * B m m := by
  rw [Bsucc m hm, Y, X, div_self (by positivity : (m : ℚ) ≠ 0)]
  ring

private lemma incBound (h : Scale p m) (hj : j ∈ Ico 1 (m + 1)) (n : ℕ) (hm : P p k m) :
    P p k (j * (B m (j+1)^n - B m j^n)) := by
  have e := mem_Ico.mp hj
  have hb := Bint h (by omega : j ≤ m + 1)
  have hs := Bint h (by omega : j+1 ≤ m + 1)
  induction n with
  | zero => rw [pow_zero, pow_zero, sub_self, mul_zero]; exact P.zero
  | succ n ih =>
    refine ((ih.right hs).add ((hm.right hb).right (hb.pow₀ n))).eq ?_
    rw [Bsucc m e.1, Y, ← Xmul m e.1]
    ring

/-- Summation by parts. For the constant, linear and quadratic moments the discrete
primitive is `j * Q j` with `Q` integral (multiply the quadratic moment by three). -/
private lemma moment (h : Scale p m) (hm : P p k m) (n : ℕ) (Q f : ℕ → ℚ)
    (hq : ∀ i, P p 0 (Q i)) (hf : ∀ i : ℕ, 0 < i →
      f i = i * Q i - ((i : ℚ)-1) * Q (i-1)) :
    P p k (∑ j ∈ Ico 1 (m + 1), B m j ^ n * f j) := by
  let g (i : ℕ) := ((i : ℚ)-1) * Q (i-1) * B m i^n
  have hs : P p k (∑ j ∈ Ico 1 (m + 1), (g (j+1) - g j)) := by
    rw [sum_Ico_sub _ (by omega : 1 ≤ m + 1)]
    refine ((hm.right (hq m)).right ((Bint h le_rfl).pow₀ n)).eq ?_
    simp [g]
  have ht : P p k (∑ j ∈ Ico 1 (m + 1), (g (j+1) - g j - B m j^n * f j)) := by
    refine P.sum fun i hi => ((incBound h hi n hm).right (hq i)).eq ?_
    rw [hf i (mem_Ico.mp hi).1]
    simp only [g, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    ring
  rw [sum_sub_distrib] at ht
  exact (hs.sub ht).eq (by ring)

private lemma moment0 (h : Scale p m) (hm : P p k m) (n : ℕ) :
    P p k (∑ j ∈ Ico 1 (m + 1), B m j ^ n) := by
  simpa only [mul_one] using moment h hm n (fun _ => 1) (fun _ => 1)
    (fun _ => P.one) (fun _ _ => by ring)

private lemma moment1 (h : Scale p m) (hm : P p k m) (n : ℕ) :
    P p k (∑ j ∈ Ico 1 (m + 1), B m j ^ n * (j : ℚ)) := by
  refine moment h hm n (fun i => (i+1 : ℚ)/2) (fun i => i)
    (fun _ => P.half (by integral) h.odd) ?_
  intro i hi
  rw [Nat.cast_sub hi, Nat.cast_one]
  ring

private lemma moment2 (h : Scale p m) (hm : P p k m) (n : ℕ) :
    P p k (∑ j ∈ Ico 1 (m + 1), B m j ^ n * (3 * (j : ℚ)^2)) := by
  refine moment h hm n (fun i => ((i : ℚ)+1)*(2*i+1)/2) (fun i => 3 * (i : ℚ)^2)
    (fun _ => P.half (by integral) h.odd) ?_
  intro i hi
  rw [Nat.cast_sub hi, Nat.cast_one]
  ring

private def Good (p : ℕ) (c : ℚ) : Prop := P p 0 c ∧ (7 ≤ p → P p 2 c)

omit hp in
private lemma Good.zero : Good p 0 := ⟨P.zero, fun _ => P.zero⟩

private lemma Good.add (hx : Good p x) (hy : Good p y) : Good p (x + y) :=
  ⟨hx.1.add hy.1, fun h => (hx.2 h).add (hy.2 h)⟩

private lemma Good.neg (hx : Good p x) : Good p (-x) := ⟨hx.1.neg, fun h => (hx.2 h).neg⟩

private lemma Good.right (hx : Good p x) (hy : P p 0 y) : Good p (x * y) :=
  ⟨hx.1.right hy, fun h => (hx.2 h).right hy⟩

private lemma Good.of_two (hx : P p 2 x) : Good p x := ⟨hx.int, fun _ => hx⟩

private lemma Good.kill (h : Scale p m) (hx : Good p x) (hy : ∀ k, P p k m → P p k y) :
    P p 3 (y * x) := by
  rcases h.large with e | e
  · exact (hy 1 h.small).mul (hx.2 e)
  · exact (hy 3 e).right hx.1

private lemma vanish (h : Scale p m) (n : ℕ) (hx : Good p x) (hy : Good p y) (hz : Good p z) :
    P p 3 (∑ j ∈ Ico 1 (m + 1), B m j^n * (x + y * (j-1 : ℚ) + 3*z*(j-1 : ℚ)^2)) := by
  have c := (hx.add hy.neg).add (hz.right P.three)
  have l := hy.add (hz.right P.six).neg
  have e := ((c.kill h (fun _ e => moment0 h e n)).add
    (l.kill h (fun _ e => moment1 h e n))).add (hz.kill h (fun _ e => moment2 h e n))
  refine e.eq ?_
  simp only [sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

private lemma Cint (hp3 : 3 ≤ p) : P p 0 (C p) := by
  have hh : P p 1 (3 * H p 2) := by
    convert Hdouble hp3 2 using 2
    norm_num
  have h : P p 0 (3 * H p 2 / p) := by
    apply P.cancelP
    exact hh.eq (by have := pn (p := p); field_simp)
  exact h.sub (by integral)

private lemma Acoef : Good p ((p : ℚ) * H p 4) :=
  ⟨(P.nat p).right (Hint 4), fun h => P.prime.mul (Hfour h)⟩

private lemma mainCoefficient (hp3 : 3 ≤ p) : Good p (6 * K p 1 2 - 3 * C p) := by
  have hK : P p 0 (K p 1 2) := by
    refine P.sum fun j hj => P.sum fun i hi => ?_
    have hi' : i ∈ Ico 1 p := by simp only [mem_Ico] at *; omega
    exact ((recip hi').pow₀ 1).right ((recip hj).pow₀ 2)
  refine ⟨(P.six.right hK).sub (P.three.right (Cint hp3)), fun hp7 => ?_⟩
  apply P.cancelP
  have h := pn (p := p)
  unfold C
  refine (((K12 hp7).left P.three).add (((P.prime.pow 2).mul (Hfour hp7)).left
    (P.three.right P.three))).eq ?_
  field_simp
  ring

/-! ### The endpoint of summation by parts -/

private lemma pairX (hj : j ∈ Ico 1 m) : X m j + X m (m-j) = X m j * X m (m-j) := by
  obtain ⟨hl, hr⟩ := mem_Ico.mp hj
  have hn := cast_ne hj
  have hn' : (m : ℚ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hr.ne')
  unfold X
  rw [Nat.cast_sub hr.le]
  field_simp
  ring

private lemma sumX (h : Scale p m) :
    P p 3 (2 * (∑ j ∈ Ico 1 m, X m j) + ∑ j ∈ Ico 1 m, X m j ^ 2) := by
  rw [two_mul]
  conv => arg 3; lhs; rhs; rw [← reflect m (X m)]
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply P.sum
  intro i hi
  have h' := mem_Ico.mp hi
  have hr := Xsmall h (mem_Ico.mpr (by omega) : m-i ∈ Ico 1 m)
  refine (((Xsmall h hi).pow 2).mul hr).eq ?_
  linear_combination -(1 + X m i) * pairX hi

private lemma cubeY (h : Scale p m) : P p 4 (∑ i ∈ Ico 1 m, Y m i ^ 3) := by
  have hx : P p 4 (∑ i ∈ Ico 1 m, X m i^3) := by
    apply P.ctwo _ h.odd
    rw [two_mul]
    conv => arg 3; rhs; rw [← reflect m (fun i => X m i^3)]
    rw [← sum_add_distrib]
    apply P.sum
    intro i hi
    have h' := mem_Ico.mp hi
    have ha := Xsmall h hi
    have hb := Xsmall h (mem_Ico.mpr (by omega) : m-i ∈ Ico 1 m)
    have hab := ha.mul hb
    refine ((hab.eq (pairX hi).symm).mul (((ha.pow 2).sub hab).add (hb.pow 2))).eq ?_
    ring
  have hy : P p 4 ((∑ i ∈ Ico 1 m, Y m i^3) - ∑ i ∈ Ico 1 m, X m i^3) := by
    refine P.sumSub fun i hi => ?_
    have hb := (Bone h (mem_Ico.mp hi).2.le).powSub P.one 3
    refine (((Xsmall h hi).pow 3).mul hb).eq ?_
    unfold Y
    ring
  exact (hy.add hx).eq (sub_add_cancel ..)

private lemma scaledX (h : Scale p m) : ∃ c : ℕ, m = p * c ∧
    (∀ i ∈ Ico 1 m, P p 0 (X c i)) ∧ ∀ i, X m i = p * X c i := by
  obtain ⟨k, hk⟩ := h.power
  rw [pow_succ'] at hk
  have he (i : ℕ) : X m i = p * X (p^k) i := by rw [X, X, hk, Nat.cast_mul]; ring
  exact ⟨_, hk, fun i hi => P.cancelP ((Xsmall h hi).eq (he i)), he⟩

private lemma squareX (h : Scale p m) : P p 3 (3 * ∑ i ∈ Ico 1 m, X m i^2) := by
  obtain ⟨c, he, hu, hx⟩ := scaledX h
  have hm : Odd m := by
    obtain ⟨k, hk⟩ := h.power
    rw [hk]
    exact (hp.out.odd_of_ne_two (by have := h.odd; omega)).pow
  have hd := doubled hm he hu 2
  change P p 1 ((2^2 - 1) * ∑ i ∈ Ico 1 m, X c i^2) at hd
  refine ((P.prime.pow 2).mul hd).eq ?_
  simp only [hx, mul_pow, ← mul_sum]
  ring

private lemma endpoint (h : Scale p m) : P p 3 (B m m - 1 + ∑ i ∈ Ico 1 m, X m i^2) := by
  have hs := sumX h
  have ht := P.sum (fun i hi => (Xsmall h hi).pow 2)
  have hv : P p 2 (∑ i ∈ Ico 1 m, X m i) := by
    apply P.ctwo _ h.odd
    exact ((hs.weaken (by decide : 2 ≤ 3)).sub ht).eq (add_sub_cancel_right ..)
  obtain ⟨c, _, hu, hx⟩ := scaledX h
  obtain ⟨r, hr, e⟩ := prodExpansion _ _ P.prime.int hu h.odd
  have h1 : (∑ i ∈ Ico 1 m, X m i) = p * ∑ i ∈ Ico 1 m, X c i := by
    simp only [hx, mul_sum]
  have h2 : (∑ i ∈ Ico 1 m, X m i^2) = (p : ℚ)^2 * ∑ i ∈ Ico 1 m, X c i^2 := by
    simp only [hx, mul_pow, mul_sum]
  refine (((hs.add ((hv.pow 2).weaken (by decide : 3 ≤ 2*2))).half h.odd).add
    ((P.prime.pow 3).right hr)).eq ?_
  rw [B, h1, h2]
  simp only [hx, e]
  ring

private lemma P.third (h : P p 4 x) (hp3 : 3 ≤ p) : P p 3 (x / 3) := by
  by_cases he : p = 3
  · apply P.cancelP
    exact h.eq (by rw [he]; norm_num; ring)
  have h3 : ¬p ∣ 3 := below (mem_Ico.mpr (by omega))
  simpa [div_eq_mul_inv] using (h.weaken (by decide : 3 ≤ 4)).right (P.inv h3)

private lemma residual (h : Scale p m) :
    P p 3 ((4 - 7 * B m m^3 + 3 * B m m^2 + (∑ i ∈ Ico 1 m, Y m i^3)) / 3 +
      ∑ i ∈ Ico 1 m, Y m i^2) := by
  have hy : P p 3 ((∑ i ∈ Ico 1 m, Y m i^2) - ∑ i ∈ Ico 1 m, X m i^2) := by
    refine P.sumSub fun i hi => ?_
    have hb := (Bone h (mem_Ico.mp hi).2.le).powSub P.one 2
    refine (((Xsmall h hi).pow 2).mul hb).eq ?_
    unfold Y
    ring
  have ht := P.sum (fun i hi => (Xsmall h hi).pow 2)
  have hd := (((endpoint h).weaken (by decide : 2 ≤ 3)).sub ht).eq (add_sub_cancel_right ..)
  have h18 : P p 0 18 := by simpa using P.nat (p := p) 18
  have h7 : P p 0 7 := by simpa using P.nat (p := p) 7
  have hhigh := (((cubeY h).sub ((hd.pow 2).left h18)).sub
    (((hd.pow 3).weaken (by decide : 4 ≤ 2*3)).left h7)).third h.odd
  exact (((hhigh.add hy).sub ((endpoint h).left P.five)).add ((squareX h).left P.two)).eq (by ring)

private def coeff (m j : ℕ) : ℚ := B m j ^ 2 * (3 + 2*X m j + Y m j + X m j * Y m j)

private lemma telescope (h : Scale p m) :
    P p 3 (B m (m + 1)^2 - (∑ j ∈ Ico 1 (m + 1), coeff m j) +
      3 * ∑ j ∈ Ico 1 (m + 1), B m j^2) := by
  have he (j : ℕ) (hj : 0 < j) : coeff m j = 3 * B m j^2 +
      (B m (j+1)^2 - B m j^2) + (B m (j+1)^3 - B m j^3) / 3 - Y m j^2 - Y m j^3 / 3 := by
    rw [coeff, Bsucc m hj, Y]
    ring
  refine (residual h).eq ?_
  rw [Btop h.pos, sum_Ico_succ_top h.pos, sum_Ico_succ_top h.pos,
    sum_congr rfl (fun i hi => he i (mem_Ico.mp hi).1)]
  rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum]
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_Ico_sub (fun i => B m i^2) h.pos, sum_Ico_sub (fun i => B m i^3) h.pos]
  have h1 : B m 1 = 1 := by simp [B]
  have hx : X m m = 1 := div_self (by exact_mod_cast h.pos.ne')
  rw [h1, coeff, Y, hx]
  ring

/-! ### Pairing the unit factors -/

private def units (p j : ℕ) := range j ×ˢ Ico 1 p
private def V (p : ℕ) (z : ℕ × ℕ) := U p z.1 z.2
private def rev (p j : ℕ) (z : ℕ × ℕ) := (j-1-z.1, p-z.2)
private def T (p j : ℕ) (z : ℕ × ℕ) := V p z * V p (rev p j z)
private def J (p j : ℕ) := ∑ z ∈ units p j, T p j z^2
private def L (p j : ℕ) := ∑ z ∈ units p j, T p j z
private def W (p m j : ℕ) := ∏ z ∈ units p j, (1 + (p : ℚ)*m * V p z)

omit hp in
private lemma revMem {t : ℕ × ℕ} (ht : t ∈ units p j) : rev p j t ∈ units p j := by
  simp only [units, mem_product, mem_range, mem_Ico, rev] at *
  omega

omit hp in
private lemma revRev {t : ℕ × ℕ} (ht : t ∈ units p j) : rev p j (rev p j t) = t := by
  simp only [units, mem_product, mem_range, mem_Ico, rev] at *
  ext <;> simp only <;> omega

private lemma Vint {t : ℕ × ℕ} (ht : t ∈ units p j) : P p 0 (V p t) :=
  Uint _ (mem_product.mp ht).2

private lemma Tint {t : ℕ × ℕ} (ht : t ∈ units p j) : P p 0 (T p j t) :=
  (Vint ht).right (Vint (revMem ht))

omit hp in
private lemma Vpair {t : ℕ × ℕ} (ht : t ∈ units p j) :
    V p t + V p (rev p j t) = p * j * T p j t := by
  have hu := Une t.1 (mem_product.mp ht).2
  have hv := Une (rev p j t).1 (mem_product.mp (revMem ht)).2
  have h := mem_range.mp (mem_product.mp ht).1
  have h' := mem_Ico.mp (mem_product.mp ht).2
  unfold T V U
  field_simp
  simp only [rev, Nat.cast_sub (by omega : t.1 ≤ j-1), Nat.cast_sub (by omega : 1 ≤ j),
    Nat.cast_sub h'.2.le, Nat.cast_one]
  ring

omit hp in
private lemma Lpair (p j : ℕ) : L p j = -I p 2 j + (p * j : ℚ)^2 * J p j / 2 := by
  have he : (∑ z ∈ units p j, V p (rev p j z)^2) = I p 2 j := by
    rw [I, ← sum_product' _ _ (fun b i => U p b i ^ 2)]
    exact sum_nbij' (rev p j) (rev p j) (fun _ => revMem) (fun _ => revMem)
      (fun _ => revRev) (fun _ => revRev) (fun _ _ => rfl)
  have hf : (∑ z ∈ units p j, V p z ^ 2) = I p 2 j := sum_product ..
  have ha : (p*j : ℚ)^2 * J p j = I p 2 j + 2 * L p j + I p 2 j := by
    conv => rhs; lhs; lhs; rw [← hf]
    conv => rhs; rhs; rw [← he]
    unfold J L
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun z hz => ?_
    rw [← mul_pow, ← Vpair hz]
    unfold T
    ring
  linear_combination -ha / 2

omit hp in
private lemma Wpair (p m j : ℕ) : W p m j ^ 2 =
    ∏ z ∈ units p j, (1 + (p*m : ℚ) * (p*m + p*j) * T p j z) := by
  have he : (∏ z ∈ units p j, (1 + (p : ℚ)*m * V p (rev p j z))) = W p m j :=
    prod_nbij' (rev p j) (rev p j) (fun _ => revMem) (fun _ => revMem)
      (fun _ => revRev) (fun _ => revRev) (fun _ _ => rfl)
  rw [sq]
  conv => lhs; rhs; rw [← he]
  rw [W, ← prod_mul_distrib]
  refine prod_congr rfl fun z hz => ?_
  have h := Vpair hz
  unfold T at *
  linear_combination (p*m : ℚ) * h

private lemma Ibase (j d : ℕ) : P p 1 (I p d j - j * H p d) := by
  have e : (j : ℚ) * H p d = ∑ _ ∈ range j, H p d := by simp
  rw [e]
  refine P.sumSub fun b _ => P.sumSub fun i hi => ?_
  exact (Umod b hi).powSub (recip hi) d

private lemma Ulinear {i : ℕ} (hi : i ∈ Ico 1 p) (b d : ℕ) :
    P p 2 (U p b i^d - ((i : ℚ)⁻¹ ^ d - d * (p*b : ℚ) * (i : ℚ)⁻¹ ^ (d+1))) := by
  have he : U p b i - (i : ℚ)⁻¹ = -(p*b : ℚ) * U p b i * (i : ℚ)⁻¹ := by
    unfold U
    rw [inv_sub_inv' (Une b hi) (cast_ne hi)]
    ring
  induction d with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul, sub_zero, sub_self]; exact P.zero
  | succ d ih =>
    have g := ((P.prime.right (P.nat b)).mul (Umod b hi)).right ((recip hi).pow₀ (d+1))
    refine ((ih.right (Uint b hi)).sub (g.left ((P.nat d).add P.one))).eq ?_
    rw [Nat.cast_succ]
    linear_combination -((i : ℚ)⁻¹ ^ d) * he

private lemma Ifour (hp3 : 3 ≤ p) (j : ℕ) : P p 2 (I p 4 j - j * H p 4) := by
  have e : (j : ℚ) * H p 4 = ∑ _ ∈ range j, H p 4 := by simp
  rw [e]
  refine P.sumSub fun b _ => ?_
  have he : P p 2 ((∑ i ∈ Ico 1 p, U p b i^4) - (H p 4 - 4 * (p*b : ℚ) * H p 5)) := by
    rw [H, H, mul_sum, ← sum_sub_distrib]
    apply P.sumSub
    intro i hi
    simpa using Ulinear hi b 4
  exact (he.sub (((P.prime.right (P.nat b)).mul (Hodd 5 (by decide) hp3)).left P.four)).eq (by ring)

private lemma Jmod (hp3 : 3 ≤ p) (j : ℕ) : P p 2 (J p j - j * H p 4) := by
  have hf := (Ibase (p := p) j 5).add ((Hodd 5 (by decide) hp3).left (P.nat j))
  have hg := hf.eq (sub_add_cancel ..)
  have he : P p 2 (J p j - (I p 4 j + 2 * (p*j : ℚ) * I p 5 j)) := by
    rw [I, I, ← sum_product' _ _ (fun b i => U p b i ^ 4),
      ← sum_product' _ _ (fun b i => U p b i ^ 5), mul_sum, ← sum_add_distrib]
    apply P.sumSub
    intro z hz
    have hv := Vint hz
    have ht := Tint hz
    have hw : P p 0 (T p j z ^ 2 * V p z ^ 2 - 2 * V p z^4 * T p j z) := by integral
    refine (((P.prime.right (P.nat j)).pow 2).right hw).eq ?_
    change _ = T p j z^2 - (V p z^4 + 2 * (p*j : ℚ) * V p z^5)
    have h : (p*j : ℚ) * T p j z = V p z + V p (rev p j z) := (Vpair hz).symm
    generalize hm : (p*j : ℚ) = a at *
    have hx : a * V p z * T p j z = V p z^2 + T p j z := by
      rw [mul_right_comm, h, T]; ring
    linear_combination (a * V p z * T p j z + T p j z - V p z^2) * hx -
      2 * a * V p z^3 * hx
  exact (he.add ((Ifour hp3 j).add (((P.prime.right (P.nat j)).mul hg).left P.two))).eq (by ring)

private lemma Lmod (hp3 : 3 ≤ p) (hj : 0 < j) :
    P p 3 (3 * L p j / (p*j : ℚ) + (C p + A p * j^2 / 2)) := by
  have hn := pn (p := p)
  have e := (((P.prime.right (P.nat j)).mul (Jmod hp3 j)).left P.three).half hp3
  refine (e.sub (Fmod hp3 hj)).eq ?_
  rw [Lpair, F, A]
  field_simp
  ring

/-- The extra digit in the paired product matters at exponent two. -/
private def Extra (p : ℕ) (x : ℚ) : Prop := P p 0 x ∧ (7 ≤ p → P p 1 x)

private lemma Extra.right (hx : Extra p x) (hy : P p 0 y) : Extra p (x * y) :=
  ⟨hx.1.right hy, fun h => (hx.2 h).right hy⟩

private lemma Extra.add (hx : Extra p x) (hy : Extra p y) : Extra p (x + y) :=
  ⟨hx.1.add hy.1, fun h => (hx.2 h).add (hy.2 h)⟩

private lemma Extra.drop (hx : Extra p x) (h : Scale p m) : P p 3 (p * m * x) :=
  h.drop hx.1 hx.2

private lemma lextra (hp3 : 3 ≤ p) (j : ℕ) : Extra p (L p j) := by
  refine ⟨P.sum fun _ ht => Tint ht, fun e => ?_⟩
  rw [Lpair]
  have ht := (Ibase (p := p) j 2).add ((Htwo (by omega : 5 ≤ p)).left (P.nat j))
  have hu : P p 0 (J p j) := P.sum fun _ hz => (Tint hz).pow₀ 2
  exact (ht.eq (sub_add_cancel ..)).neg.add
    ((((P.prime.right (P.nat j)).pow 2).weaken (by decide : 1 ≤ 1*2)).right hu |>.half hp3)

private lemma jextra (hp3 : 3 ≤ p) (j : ℕ) : Extra p (J p j) := by
  refine ⟨P.sum fun _ hz => (Tint hz).pow₀ 2, fun e => ?_⟩
  have ht := ((Jmod hp3 j).weaken (by decide : 1 ≤ 2)).add ((Hfour e).left (P.nat j))
  exact ht.eq (sub_add_cancel ..)

private lemma pairedExpansion (hp3 : 3 ≤ p) (m j : ℕ) : ∃ r, Extra p r ∧
    W p m j ^ 2 - 1 = (p*m : ℚ) * (p*m + p*j) *
      (L p j + (p*m : ℚ) * (p*m + p*j) * r) := by
  let t : ℚ := p * m * (p*m + p*j)
  have ht : P p 1 t := (P.prime.right (P.nat m)).right (by integral)
  obtain ⟨r, hr, e⟩ := prodExpansion (units p j) (T p j) ht.int (fun _ => Tint) hp3
  have hl := lextra hp3 j
  have hq := jextra hp3 j
  have hz : Extra p ((L p j ^ 2 - J p j) / 2) := by
    exact ⟨(((hl.1.pow₀ 2).sub hq.1).half hp3), fun h =>
      ((((hl.2 h).pow 2).weaken (by decide : 1 ≤ 1*2)).sub (hq.2 h)).half hp3⟩
  refine ⟨_, hz.add ⟨ht.int.right hr, fun _ => ht.right hr⟩, ?_⟩
  rw [Wpair]
  change (∏ z ∈ units p j, (1 + t * T p j z)) - 1 = t * _
  rw [e]
  unfold L J
  dsimp [t]
  ring

private lemma Wone (p m j : ℕ) [Fact p.Prime] : P p 1 (W p m j - 1) :=
  prodClose _ _ fun _ hz => (P.prime.right (P.nat m)).right (Vint hz)

private lemma Wnorm (hp3 : 3 ≤ p) (m j : ℕ) : padicNorm p (W p m j + 1) = 1 := by
  have ht : padicNorm p 2 = 1 := by
    simpa using (padicNorm.nat_eq_one_iff (p := p) 2).mpr (below (mem_Ico.mpr (by omega)))
  have hw : padicNorm p (W p m j - 1) < 1 := by
    have h := Wone p m j
    rw [P, pow_one] at h
    exact lt_of_le_of_lt h padicNorm.padicNorm_p_lt_one_of_prime
  rw [show W p m j + 1 = W p m j - 1 + 2 by ring, padicNorm.add_eq_max_of_ne
    (by rw [ht]; exact hw.ne), ht, max_eq_right hw.le]

private def w (x : ℚ) : ℚ := 3*x^2 + 2*x^3

private lemma changeWeight (x y : ℚ) :
    w (x*y) - w x = 3*x^2*(1+x)*(y^2-1) + x^3*(y-1)^2*(1+2*y) := by
  unfold w
  ring

private def paired (p m j : ℕ) : ℚ :=
  (w (Y m j * W p m j) - w (Y m j)) / (p*m : ℚ)^3

private lemma pairApprox (h : Scale p m) (hj : j ∈ Ico 1 (m + 1)) :
    P p 3 (paired p m j + B m j^2 * (1 + Y m j) * (1 + X m j) * (C p + A p * j^2/2)) := by
  have hx := Xint h hj
  have hb := Bint h (mem_Ico.mp hj).2.le
  have hy : P p 0 (Y m j) := hx.right hb
  have hw := (Wone p m j).unitSub
  have hp0 := pn (p := p)
  have hm := h.pos
  have hj0 : 0 < j := (mem_Ico.mp hj).1
  have ha : (p*m : ℚ) = p*j*X m j := by rw [mul_assoc, Xmul m hj0]
  obtain ⟨r, hr, e⟩ := pairedExpansion h.odd m j
  let d := L p j + (p*m : ℚ) * (p*m + p*j) * r
  have hd : Extra p d := (lextra h.odd j).add (by
    have ht := ((P.prime.right (P.nat m)).right
      (show P p 0 (p*m + p*j : ℚ) by integral)).right hr.1
    exact ⟨ht.int, fun _ => ht⟩)
  have hmain : P p 3 (3*d/(p*j : ℚ) + (C p + A p * j^2/2)) := by
    refine ((Lmod h.odd hj0).add ((hr.right (P.one.add hx)).drop h |>.left P.three)).eq ?_
    dsimp [d]
    rw [ha]
    field_simp
    ring
  let t := d * (1 + X m j) * (W p m j + 1)⁻¹
  have hw' := Wnorm h.odd m j
  have hu : P p 0 (W p m j + 1)⁻¹ := by rw [P, ← one_div, padicNorm.div, hw']; simp
  have ht : Extra p t := (hd.right (P.one.add hx)).right hu
  have he : W p m j - 1 = (p*m : ℚ) * (p*j) * t := by
    have hw0 : W p m j + 1 ≠ 0 := by
      intro he
      rw [he, padicNorm.zero] at hw'
      exact zero_ne_one hw'
    dsimp [t]
    change W p m j ^ 2 - 1 = (p*m : ℚ) * (p*m + p*j) * d at e
    rw [ha] at e ⊢
    field_simp
    linear_combination e
  have rem := (((ht.right ht.1).right hx).right (hb.pow₀ 3)).right (P.one.add (P.two.right hw))
  refine ((hmain.left (((hb.pow₀ 2).right (P.one.add hy)).right (P.one.add hx))).add
    (rem.drop h)).eq ?_
  change W p m j ^ 2 - 1 = (p*m : ℚ) * (p*m + p*j) * d at e
  rw [paired, changeWeight, e, he, Y, ha]
  have hx0 : X m j ≠ 0 := by unfold X; positivity
  field_simp
  ring

private def lead (p m j : ℕ) := B m j^2 * 3 * (I p 2 j - I p 2 (j-1)) / (p*m : ℚ)
private def boundary (p m j : ℕ) := B m (j+1)^2 * 3 * I p 2 j / (p*m : ℚ)

private lemma parts (h : Scale p m) (hj : 0 < j) :
    lead p m j = boundary p m j - boundary p m (j-1) - B m j^2 * (2+X m j) * F p j := by
  have hm := h.pos
  have hp0 := pn (p := p)
  rw [lead, boundary, boundary, Nat.sub_add_cancel hj, Bsucc _ hj, Y, F, X]
  field_simp
  ring

private lemma combine (h : Scale p m) (hj : j ∈ Ico 1 (m + 1)) :
    P p 3 (paired p m j + lead p m j + coeff m j * C p +
      B m j^2 * (3 * (j : ℚ)^2) * (p * H p 4 * 5 / 2) -
        (boundary p m j - boundary p m (j-1))) := by
  have hj0 := (mem_Ico.mp hj).1
  have hx := Xint h hj
  have hb := Bint h (mem_Ico.mp hj).2.le
  have hy : P p 0 (Y m j) := hx.right hb
  have e := (Fmod h.odd hj0).left ((hb.pow₀ 2).right (P.two.add hx))
  have g := h.kill Acoef.1 Acoef.2
  have hv : P p 0 (B m j^2 * 3 * j * (3 + B m j + Y m j) / 2) := P.half (by integral) h.odd
  refine (((pairApprox h hj).sub e).sub (g.right hv)).eq ?_
  rw [parts h hj0, coeff, A, Y]
  linear_combination ((p : ℚ) * H p 4 * B m j^2 * 3 * j * (3 + B m j + X m j * B m j) / 2) *
    (Xmul m hj0)

private lemma boundaryMod (h : Scale p m) :
    P p 3 (boundary p m m - B m (m + 1)^2 * C p) := by
  have he := h.kill Acoef.1 Acoef.2
  have hx := (he.right (P.nat m)).left P.three
  have hb := (Bint h le_rfl).pow₀ 2
  refine (((Fmod h.odd h.pos).add hx).left hb).eq ?_
  unfold boundary F A
  ring

private lemma collected (h : Scale p m) :
    P p 3 (∑ j ∈ Ico 1 (m + 1), (paired p m j + lead p m j + B m j^2 * (6*K p 1 2))) := by
  have hc := P.sum (fun _ hj => combine h hj)
  have hg : Good p (p * H p 4 * 5 / 2) := by
    exact ⟨(Acoef.1.right P.five).half h.odd, fun e => ((Acoef.2 e).right P.five).half h.odd⟩
  have ha := hg.kill h (fun _ hm => moment2 h hm 2)
  have ht := (mainCoefficient h.odd).kill h (fun _ hm => moment0 h hm 2)
  have hb : (∑ i ∈ Ico 1 (m + 1), (boundary p m i - boundary p m (i-1))) = boundary p m m := by
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    simp only [add_comm 1, Nat.add_sub_cancel, sum_range_sub]
    simp [boundary, I]
  rw [sum_sub_distrib, hb] at hc
  refine ((((hc.sub ha).add (boundaryMod h)).add ((telescope h).right (Cint h.odd))).add ht).eq ?_
  simp only [sum_add_distrib, ← sum_mul]
  ring

/-! ### Terms inside a block -/

private def partialUnits (p b t : ℕ) := units p b ∪ ({b} ×ˢ Ico 1 t)
private def R (p b t d : ℕ) := ∑ z ∈ partialUnits p b t, V p z^d
private def Q (p m b t : ℕ) := ∏ z ∈ partialUnits p b t, (1 + (p*m : ℚ) * V p z)

variable {b t : ℕ}

omit hp in
private lemma disjointPartial (p b t : ℕ) : Disjoint (units p b) ({b} ×ˢ Ico 1 t) := by
  rw [disjoint_left]
  simp only [units, mem_product, mem_range, mem_singleton, mem_Ico]
  rintro z ⟨h, _⟩ ⟨e, _⟩
  omega

omit hp in
private lemma Rsplit (p b t d : ℕ) :
    R p b t d = I p d b + ∑ i ∈ Ico 1 t, U p b i^d := by
  rw [R, partialUnits, sum_union (disjointPartial ..)]
  simp only [units, sum_product, sum_singleton, I, V]

omit hp in
private lemma Qsplit (p m b t : ℕ) :
    Q p m b t = W p m b * ∏ i ∈ Ico 1 t, (1 + (p*m : ℚ) * U p b i) := by
  rw [Q, partialUnits, prod_union (disjointPartial ..), prod_product, prod_singleton]
  rfl

private lemma Vpartial (ht : t ∈ Ico 1 p) {z : ℕ × ℕ} (hz : z ∈ partialUnits p b t) :
    P p 0 (V p z) := by
  apply Uint
  simp only [partialUnits, units, mem_union, mem_product, mem_range, mem_singleton, mem_Ico] at *
  omega

private lemma Rint (b d : ℕ) (ht : t ∈ Ico 1 p) : P p 0 (R p b t d) :=
  P.sum fun _ hz => (Vpartial ht hz).pow₀ d

private lemma Hpartial (d : ℕ) (ht : t ∈ Ico 1 p) : P p 0 (H t d) := by
  refine P.sum fun i hi => (recip (p := p) (i := i) ?_).pow₀ d
  simp only [mem_Ico] at *
  omega

private lemma Rmod (b : ℕ) (ht : t ∈ Ico 1 p) (hd : P p 1 (H p d)) :
    P p 1 (R p b t d - H t d) := by
  rw [Rsplit]
  have he := ((Ibase b d).add (hd.left (P.nat b))).eq (sub_add_cancel ..)
  have hf : P p 1 ((∑ i ∈ Ico 1 t, U p b i^d) - H t d) := by
    refine P.sumSub fun i hi => ?_
    have hi' : i ∈ Ico 1 p := by simp only [mem_Ico] at *; omega
    exact (Umod b hi').powSub (recip hi') d
  exact (he.add hf).eq (by ring)

private def second (a u s v : ℚ) := 3*a^2*u^2*(2*s^2-v) + 6*a^3*u^3*s

private lemma secondInt {a u s v : ℚ} (ha : P p 0 a) (hu : P p 0 u)
    (hs : P p 0 s) (hv : P p 0 v) : P p 0 (second a u s v) := by
  unfold second
  integral

private lemma secondMod {a u s v u' s' v' : ℚ} (ha : P p 1 (a - 1)) (hu : P p 1 (u - u'))
    (hs : P p 1 (s - s')) (hv : P p 1 (v - v')) (hu0 : P p 0 u) (hu' : P p 0 u')
    (hs0 : P p 0 s) (hs' : P p 0 s') (hv0 : P p 0 v) :
    P p 1 (second a u s v - second 1 u' s' v') := by
  have e (d : ℕ) : P p 1 (a^d*u^d - 1^d*u'^d) :=
    (ha.powSub P.one d).mulSub (hu.powSub hu' d) (P.one.pow₀ d) (hu0.pow₀ d)
  have g := (((hs.powSub hs' 2).left P.two).sub hv).eq
    (show _ = (2*s^2-v) - (2*s'^2-v') by ring)
  have e₂ := (e 2).mulSub g (by integral) (by integral)
  have e₃ := (e 3).mulSub hs (by integral) hs0
  unfold second
  exact ((e₂.left P.three).add (e₃.left P.six)).eq (by ring)

private def secondTerm (t : ℕ) := second 1 (t : ℚ)⁻¹ (H t 1) (H t 2)

private lemma reduceSecond (h : Scale p m) (hb : b < m) (ht : t ∈ Ico 1 p) :
    P p 3 (p * m * (second (B m (b+1)) (U p b t) (R p b t 1) (R p b t 2) - secondTerm t)) := by
  apply h.drop
  · exact (secondInt (Bint h (by omega)) (Uint b ht) (Rint b 1 ht) (Rint b 2 ht)).sub
      (secondInt P.one (recip ht) (Hpartial 1 ht) (Hpartial 2 ht))
  intro hp7
  exact secondMod (Bone h hb) (Umod b ht) (Rmod b ht (Hodd 1 (by decide) h.odd))
    (Rmod b ht (Htwo (by omega : 5 ≤ p))) (Uint b ht) (recip ht) (Rint b 1 ht)
    (Hpartial 1 ht) (Rint b 2 ht)

private def firstTerm (a u s : ℚ) := 6*a^2*u^2*s + 2*a^3*u^3

set_option maxHeartbeats 600000 in
-- The polynomial remainder combines the square and cube of a second-order expansion.
private lemma unitExpansion {a n u s v q r : ℚ} (hp3 : 3 ≤ p) (hn : P p 2 n) (hn0 : n ≠ 0)
    (ha : P p 0 a) (hu : P p 0 u) (hs : P p 0 s) (hv : P p 0 v) (hr : P p 0 r)
    (he : q = 1 + n * s + n ^ 2 * ((s ^ 2 - v) / 2 + n * r)) :
    P p 3 (w (a*n*u*q)/n^3 -
      (a^2*3*u^2/n + firstTerm a u s + n * second a u s v)) := by
  let l := (s^2-v)/2 + n*r
  let g := s + n*l
  have hn' := hn.int
  have hl : P p 0 l := (((hs.pow₀ 2).sub hv).half hp3).add (hn'.right hr)
  have hg : P p 0 g := hs.add (hn'.right hl)
  have h2 : P p 0 (3*a^2*u^2 * (2*r + 2*s*l + n*l^2)) := by integral
  have h3 : P p 0 (2*a^3*u^3 * (3*l + 3*g^2 + n*g^3)) := by integral
  refine ((((hn.pow 2).weaken (by decide : 3 ≤ 2*2)).right (h2.add h3))).eq ?_
  have hq : q = 1 + n*g := by rw [he]; dsimp [g, l]; ring
  have hL : 2*l = s^2 - v + 2*n*r := by dsimp [l]; ring
  rw [hq, w, firstTerm, second]
  dsimp [g]
  field_simp
  linear_combination -3 * a^2 * u^2 * n^2 * hL

private def inside (p m b t : ℕ) :=
  w (B m (b+1) * (p*m : ℚ) * U p b t * Q p m b t) / (p*m : ℚ)^3

private lemma insideMod (h : Scale p m) (hb : b < m) (ht : t ∈ Ico 1 p) :
    P p 3 (inside p m b t - (B m (b+1)^2 * 3 * U p b t^2 / (p*m : ℚ) +
      firstTerm (B m (b+1)) (U p b t) (R p b t 1) + (p*m : ℚ) * secondTerm t)) := by
  have hn := P.prime.mul h.small
  obtain ⟨r, hr, he⟩ := prodExpansion (partialUnits p b t) (V p) hn.int (fun _ => Vpartial ht) h.odd
  have h0 : (p*m : ℚ) ≠ 0 := mul_ne_zero pn (by exact_mod_cast h.pos.ne')
  have h1 : (∑ z ∈ partialUnits p b t, V p z) = R p b t 1 := by simp [R]
  rw [h1] at he
  have e := unitExpansion h.odd hn h0 (Bint h (by omega : b+1 ≤ m + 1)) (Uint b ht)
    (Rint b 1 ht) (Rint b 2 ht) hr he
  unfold inside Q
  exact (e.add (reduceSecond h hb ht)).eq (by ring)

/-! ### Translating a single block -/

private def block (p d b : ℕ) := ∑ t ∈ Ico 1 p, U p b t ^ d
private def mixed (p b : ℕ) :=
  ∑ t ∈ Ico 1 p, ∑ i ∈ Ico 1 t, U p b i * U p b t^2

private lemma blockMod (d b : ℕ) : P p 1 (block p d b - H p d) :=
  P.sumSub fun _ hi => (Umod b hi).powSub (recip hi) d

private lemma blockCube (hp3 : 3 ≤ p) (b : ℕ) :
    P p 3 (block p 3 b - (H p 3 - 3 * (p*b : ℚ) * H p 4)) := by
  have e : P p 3 (block p 3 b - (H p 3 - 3 * (p*b : ℚ) * H p 4 +
      6 * (p*b : ℚ)^2 * H p 5)) := by
    unfold H
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply P.sumSub
    intro i hi
    have he := add_comm (i : ℚ) (p*b : ℚ)
    unfold U
    rw [← he]
    exact shiftCube (recip hi) (by rw [he]; exact Uint b hi) (P.prime.right (P.nat b))
      (cast_ne hi) (by rw [he]; exact Une b hi)
  exact (e.add ((((P.prime.right (P.nat b)).pow 2).mul (Hodd 5 (by decide) hp3)).left P.six)).eq
    (by ring)

private lemma prefixOne (hp3 : 3 ≤ p) (b : ℕ) :
    P p 2 (2 * I p 1 b + p * (b : ℚ)^2 * H p 2) := by
  have e : 2 * I p 1 b = (p*b : ℚ) * L p b := by
    have h1 : I p 1 b = ∑ z ∈ units p b, V p z := by simp [I, units, V, sum_product]
    have h2 : (∑ z ∈ units p b, V p (rev p b z)) = I p 1 b := by
      rw [h1]
      exact sum_nbij' (rev p b) (rev p b) (fun _ => revMem) (fun _ => revMem)
        (fun _ => revRev) (fun _ => revRev) (fun _ _ => rfl)
    rw [two_mul]
    conv => lhs; rhs; rw [← h2]
    rw [h1, ← sum_add_distrib, L, mul_sum]
    exact sum_congr rfl fun _ hz => Vpair hz
  have hi := (P.prime (p := p)).right (P.nat b)
  have hJ := (jextra hp3 b).1
  refine ((((hi.pow 3).weaken (by decide : 2 ≤ 1*3)).right hJ |>.half hp3).sub
    (hi.mul (Ibase b 2))).eq ?_
  rw [e, Lpair]
  ring

private lemma prefixPart (hp3 : 3 ≤ p) (b : ℕ) :
    P p 3 (6 * I p 1 b * block p 2 b + 3 * p * (b : ℚ)^2 * H p 2 ^ 2) := by
  have e := prefixOne hp3 b
  have hu : P p 0 (block p 2 b) := P.sum fun _ hi => (Uint b hi).pow₀ 2
  have hv := (P.prime.right ((P.nat b).pow₀ 2)).right (Hint (p := p) 2)
  have he := (e.right hu).sub (hv.mul (blockMod 2 b))
  by_cases h : p = 3
  · have ht : P p 1 3 := by simpa [h] using (P.prime (p := p))
    exact (ht.mul he).eq (by ring)
  have hf : 5 ≤ p := by
    by_contra! h'
    have : p = 4 := by omega
    have pp := hp.out
    rw [this] at pp
    exact absurd pp (by decide)
  have ha := Htwo hf
  have hb := ((blockMod 2 b).add ha).eq (sub_add_cancel ..)
  exact (((e.mul hb).sub (((P.prime.right ((P.nat b).pow₀ 2)).mul ha).mul (blockMod 2 b))).left
    P.three).eq (by ring)

private def lin (p : ℕ) := K p 2 2 + 2*K p 1 3
private def quad (p : ℕ) := K p 3 2 + 2*K p 2 3 + 3*K p 1 4

private lemma Kint (a d : ℕ) : P p 0 (K p a d) := by
  refine P.sum fun j hj => P.sum fun i hi => ?_
  have hi' : i ∈ Ico 1 p := by simp only [mem_Ico] at *; omega
  exact ((recip hi').pow₀ a).right ((recip hj).pow₀ d)

private lemma linGood (hp3 : 3 ≤ p) : Good p ((p : ℚ) * lin p) := by
  refine ⟨(P.nat p).right ((Kint 2 2).add (P.two.right (Kint 1 3))), fun hp7 => ?_⟩
  have h := ((Htwo (by omega : 5 ≤ p)).right (Hint 2)).sub (Hfour hp7)
  have hk : P p 1 (K p 2 2) := by
    apply P.ctwo _ hp3
    refine h.eq ?_
    rw [Hcross, show 2+2 = 4 by rfl]
    ring
  exact P.prime.mul (hk.add ((K13 hp7).left P.two))

private lemma mixedTerm {a c u v y : ℚ} (ha : P p 0 a) (hc : P p 0 c) (hu : P p 0 u)
    (hv : P p 0 v) (hy : P p 1 y) (eu : u - a = -y * u * a) (ev : v - c = -y * v * c) :
    P p 3 (u*v^2 - (a*c^2 - y*(a^2*c^2 + 2*a*c^3) +
      y^2*(a^3*c^2 + 2*a^2*c^3 + 3*a*c^4))) := by
  have e₁ : P p 3 (u - (a-y*a^2+y^2*a^3)) := by
    refine (((hy.pow 3).neg.right hu).right (ha.pow₀ 3)).eq ?_
    linear_combination -(1-y*a+y^2*a^2) * eu
  have hy0 := hy.int
  have e₂ : P p 3 (v^2 - (c^2-2*y*c^3+3*y^2*c^4)) := by
    have e : (v*(1+y*c))^2 = c^2 := by
      have he : v*(1+y*c) = c := by linear_combination ev
      rw [he]
    refine ((((hy.pow 3).neg.right (hc.pow₀ 3)).right (hv.pow₀ 2)).right
      (P.four.add (P.three.right (hy0.right hc)))).eq ?_
    linear_combination -(1-2*y*c+3*y^2*c^2) * e
  have he := e₁.mulSub e₂ (by integral) (hv.pow₀ 2)
  have hr : P p 0 (-3*a^2*c^4 - 2*a^3*c^3 + 3*y*a^3*c^4) := by integral
  exact (he.add ((hy.pow 3).right hr)).eq (by ring)

set_option maxHeartbeats 450000 in
-- Distribute the five double sums before applying the termwise estimate.
private lemma mixedMod (b : ℕ) :
    P p 3 (mixed p b - (K p 1 2 - (p*b : ℚ)*lin p + (p*b : ℚ)^2*quad p)) := by
  have he {i : ℕ} (hi : i ∈ Ico 1 p) :
      U p b i - (i : ℚ)⁻¹ = -(p*b : ℚ) * U p b i * (i : ℚ)⁻¹ := by
    unfold U
    rw [inv_sub_inv' (Une b hi) (cast_ne hi)]
    ring
  unfold lin quad K
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib, pow_one]
  apply P.sumSub
  intro t ht
  apply P.sumSub
  intro i hi
  have hi' : i ∈ Ico 1 p := by simp only [mem_Ico] at *; omega
  refine (mixedTerm (recip hi') (recip ht) (Uint b hi') (Uint b ht) (P.prime.right (P.nat b))
    (he hi') (he ht)).eq ?_
  ring

private def squareCoeff (p : ℕ) := -(p * H p 2 ^ 2) + 2 * (p : ℚ)^2 * quad p
private def linearCoeff (p : ℕ) := -((p : ℚ) * lin p) * 6
private def cubeCoeff (p : ℕ) := -((p : ℚ) * H p 4) * 6

private lemma squareGood : Good p (squareCoeff p) := by
  have h : Good p (p * H p 2^2) := ⟨(P.nat p).right ((Hint 2).pow₀ 2), fun hp7 =>
    ((Htwo (by omega : 5 ≤ p)).pow 2).left (P.nat p)⟩
  have hq : P p 0 (quad p) :=
    ((Kint 3 2).add (P.two.right (Kint 2 3))).add (P.three.right (Kint 1 4))
  exact h.neg.add (Good.of_two (((P.prime.pow 2).left P.two).right hq))

private def partPoly (p m j : ℕ) :=
  B m j^2 * (0 + linearCoeff p * (j-1 : ℚ) + 3 * squareCoeff p * (j-1 : ℚ)^2) +
    B m j^3 * (2 * H p 3 + cubeCoeff p * (j-1 : ℚ) + 3 * 0 * (j-1 : ℚ)^2)

private lemma polySum (h : Scale p m) : P p 3 (∑ j ∈ Ico 1 (m + 1), partPoly p m j) := by
  unfold partPoly
  rw [sum_add_distrib]
  have hg : Good p (2 * H p 3) := ⟨P.two.right (Hint 3), fun e => (Hthree' e).left P.two⟩
  exact (vanish h 2 Good.zero ((linGood h.odd).neg.right P.six) squareGood).add
    (vanish h 3 hg (Acoef.neg.right P.six) Good.zero)

private lemma firstSum (h : Scale p m) (hb : b < m) :
    P p 3 ((∑ t ∈ Ico 1 p, firstTerm (B m (b+1)) (U p b t) (R p b t 1)) -
      (B m (b+1)^2 * (6*K p 1 2) + partPoly p m (b+1))) := by
  have hh := Bint h (by omega : b+1 ≤ m + 1)
  have e : (∑ t ∈ Ico 1 p, firstTerm (B m (b+1)) (U p b t) (R p b t 1)) =
      B m (b+1)^2 * (6 * I p 1 b * block p 2 b + 6 * mixed p b) +
        B m (b+1)^3 * (2 * block p 3 b) := by
    unfold block mixed firstTerm
    simp only [Rsplit, pow_one, mul_sum, ← sum_add_distrib, ← sum_mul]
    refine sum_congr rfl fun i _ => ?_
    ring
  have he := (prefixPart h.odd b).add ((mixedMod (p := p) b).left P.six)
  refine ((he.left (hh.pow₀ 2)).add (((blockCube h.odd b).left P.two).left (hh.pow₀ 3))).eq ?_
  rw [e, partPoly, linearCoeff, squareCoeff, cubeCoeff, Nat.cast_succ]
  ring

private def secondSum (p : ℕ) := ∑ t ∈ Ico 1 p, secondTerm t

private lemma offBlock (h : Scale p m) (hj : j ∈ Ico 1 (m + 1)) :
    P p 3 ((∑ t ∈ Ico 1 p, inside p m (j-1) t) - (lead p m j + B m j^2*(6*K p 1 2) +
      partPoly p m j + (p*m : ℚ) * secondSum p)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (mem_Ico.mp hj).1)
  have hb : j < m := by simp only [mem_Ico] at hj; omega
  have e := P.sumSub (fun _ ht => insideMod h hb ht)
  refine (e.add (firstSum h hb)).eq ?_
  rw [lead, secondSum, Nat.succ_sub_one, I, I, sum_range_succ]
  simp only [sum_add_distrib, div_eq_mul_inv, ← sum_mul, ← mul_sum]
  ring

private lemma allBlocks (h : Scale p m) :
    P p 3 (∑ j ∈ Ico 1 (m + 1), (paired p m j + ∑ t ∈ Ico 1 p, inside p m (j-1) t)) := by
  have hs : P p 0 (secondSum p) := P.sum fun _ ht =>
    secondInt P.one (recip ht) (Hpartial 1 ht) (Hpartial 2 ht)
  have hr := (h.small.mul (P.prime.mul h.small)).right hs
  have he := P.sum fun _ hj => offBlock h hj
  refine ((((collected h).add he).add (polySum h)).add hr).eq ?_
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, Nat.card_Ico, Nat.add_sub_cancel,
    nsmul_eq_mul]
  ring

/-! ### Returning to multichoose coefficients -/

private lemma Bchoose (n i : ℕ) : B n (i+1) = (↑((n+i).choose i) : ℚ) := by
  induction i with
  | zero => simp [B]
  | succ i ih =>
    have h : ((n+i : ℚ)+1) * ((n+i).choose i : ℚ) =
        (((n+i+1).choose (i+1)) : ℚ) * ((i : ℚ)+1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (n+i) i
    rw [Bsucc n (Nat.succ_pos i), Y, X, ih, Nat.cast_succ, ← Nat.add_assoc]
    field_simp
    linear_combination h

private lemma Ychoose (n i : ℕ) (hi : 0 < i) : Y n i = (n.multichoose i : ℚ) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have h : ((n+i).choose (i+1) : ℚ) * ((i : ℚ)+1) = ((n+i).choose i : ℚ) * n := by
    exact_mod_cast (show (n+i).choose (i+1) * (i+1) = (n+i).choose i * n by
      rw [Nat.choose_succ_right_eq, Nat.add_sub_cancel])
  rw [Y, X, Bchoose, Nat.multichoose_eq, Nat.add_succ, Nat.succ_sub_one, Nat.cast_succ]
  field_simp
  linear_combination -h

private lemma Binterval (p m b t : ℕ) (ht : 0 < t) :
    B (p*m) (p*b+t) = B (p*m) (p*b+1) * ∏ i ∈ Ico 1 t, (1 + (p*m : ℚ)*U p b i) := by
  rw [B, B, ← prod_Ico_consecutive _ (by omega : 1 ≤ p*b+1) (by omega : p*b+1 ≤ p*b+t)]
  congr 1
  rw [← show (∏ i ∈ Ico 1 t, (1 + X (p*m) (p*b+i))) =
    ∏ i ∈ Ico (p*b+1) (p*b+t), (1 + X (p*m) i) by
      rw [prod_Ico_add (fun i => 1 + X (p*m) i), add_comm 1, add_comm t]]
  simp only [X, U, Nat.cast_mul, Nat.cast_add, div_eq_mul_inv]

private lemma Wsucc (p m b : ℕ) : W p m (b+1) = W p m b *
    ∏ i ∈ Ico 1 p, (1 + (p*m : ℚ)*U p b i) := by
  simp only [W, units, prod_product, V, prod_range_succ]

private lemma Bblock (p m b : ℕ) (hp0 : 0 < p) :
    B (p*m) (p*b+1) = B m (b+1) * W p m b := by
  induction b with
  | zero => simp [B, W, units]
  | succ b ih =>
    have e : X (p*m) (p*(b+1)) = X m (b+1) := by
      rw [X, X, Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ (by positivity)]
    rw [Bsucc _ (Nat.mul_pos hp0 (Nat.succ_pos _)), Y, e, Nat.mul_succ, Binterval _ _ _ _ hp0,
      ih, Bsucc _ (Nat.succ_pos _), Y, Wsucc]
    ring

private lemma Yblock (p m j : ℕ) (hp0 : 0 < p) (hj : 0 < j) :
    Y (p*m) (p*j) = Y m j * W p m j := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [Y, Y, X, Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ (by positivity),
    Nat.mul_succ, Binterval _ _ _ _ hp0, Bblock _ _ _ hp0, Wsucc, X]
  ring

private lemma Yinside (p m b t : ℕ) (hp0 : 0 < p) (ht : 0 < t) :
    Y (p*m) (p*b+t) = B m (b+1) * (p*m : ℚ) * U p b t * Q p m b t := by
  rw [Y, Binterval _ _ _ _ ht, Bblock _ _ _ hp0, Qsplit, X, Nat.cast_mul, Nat.cast_add,
    Nat.cast_mul, U]
  ring

private lemma sumBlocks (p m : ℕ) (hp0 : 0 < p) (f : ℕ → ℚ) :
    (∑ i ∈ Ico 1 (p*m + 1), f i) =
      ∑ j ∈ Ico 1 (m + 1), (f (p*j) + ∑ t ∈ Ico 1 p, f (p*(j-1)+t)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Ico_succ_top (Nat.succ_pos m), Nat.succ_sub_one, ← ih,
      ← sum_Ico_consecutive f (by omega : 1 ≤ p*m + 1)
        (by rw [Nat.mul_succ]; omega : p*m + 1 ≤ p*(m + 1)+1),
      sum_Ico_succ_top (by rw [Nat.mul_succ]; omega : p*m + 1 ≤ p*(m + 1)),
      sum_Ico_add, Nat.mul_succ, add_comm 1 (p*m), add_comm p (p*m),
      add_comm (f (p*m+p))]

/-- Σ_{k=0}^{n} (3·C(n+k−1,k)² + 2·C(n+k−1,k)³). -/
@[expose] public def weightedMultichooseSum (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1),
    (3 * (n.multichoose k) ^ 2 + 2 * (n.multichoose k) ^ 3)

/-- Conjecture 2 of OEIS A357565: for every prime p ≥ 3 and r ≥ 2, a(pʳ) ≡ a(pʳ⁻¹) (mod p^(3r+3)).
-/
@[expose] public def weighted_multichoose_prime_power_congruence : Prop :=
  ∀ p r : ℕ, p.Prime → 3 ≤ p → 2 ≤ r →
    Nat.ModEq (p ^ (3 * r + 3)) (weightedMultichooseSum (p ^ r))
      (weightedMultichooseSum (p ^ (r - 1)))

private lemma sumWeight (n : ℕ) : (weightedMultichooseSum n : ℚ) =
    5 + ∑ i ∈ Ico 1 (n+1), w (Y n i) := by
  rw [weightedMultichooseSum, sum_range_eq_add_Ico _ (Nat.succ_pos n), Nat.multichoose_zero_right,
    Nat.cast_add, Nat.cast_sum]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [Ychoose n i (mem_Ico.mp hi).1, w]
  push_cast
  rfl

private lemma normalized (h : Scale p m) :
    P p 3 (((weightedMultichooseSum (p*m) : ℚ) - weightedMultichooseSum m) / (p*m : ℚ)^3) := by
  refine (allBlocks h).eq ?_
  rw [sumWeight, sumWeight, sumBlocks p m hp.out.pos, add_sub_add_left_eq_sub,
    ← sum_sub_distrib, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [Yblock p m _ hp.out.pos (mem_Ico.mp hj).1, paired]
  have e : (∑ t ∈ Ico 1 p, inside p m (j-1) t) =
      (∑ t ∈ Ico 1 p, w (Y (p*m) (p*(j-1)+t))) * ((p*m : ℚ)^3)⁻¹ := by
    rw [sum_mul]
    refine sum_congr rfl fun t ht => ?_
    rw [Yinside p m _ _ hp.out.pos (mem_Ico.mp ht).1, inside, div_eq_mul_inv]
  rw [e]
  ring

private lemma result (r : ℕ) (h : Scale p (p ^ (r + 1))) :
    Nat.ModEq (p ^ (3 * (r+2) + 3)) (weightedMultichooseSum (p^(r+2)))
      (weightedMultichooseSum (p^(r+1))) := by
  have he := normalized h
  rw [← pow_succ', Nat.cast_pow, ← pow_succ'] at he
  have hn : P p (r+2) ((p : ℚ)^(r+2)) := by simpa using (P.prime (p := p)).pow (r+2)
  have ht := (hn.pow 3).mul he
  rw [Nat.mul_comm (r+2) 3] at ht
  apply Nat.ModEq.symm
  rw [Nat.modEq_iff_dvd, padicNorm.dvd_iff_norm_le, Int.cast_sub, Int.cast_natCast,
    Int.cast_natCast, zpow_neg, zpow_natCast, ← inv_pow, ← padicNorm.padicNorm_p_of_prime]
  have hp0 := pn (p := p)
  exact ht.eq (by field_simp)

/-- Compute the last multichoose coefficient and the running sum together, so the four
small prime powers require only a linear number of recurrence steps. -/
private def accumulate (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 5)
  | i+1 =>
    let a := accumulate n i
    let c := (n+i)*a.1 / (i+1)
    (c, a.2 + (3*c^2 + 2*c^3))

private lemma calculate (n : ℕ) (hn : 0 < n) : weightedMultichooseSum n = (accumulate n n).2 := by
  have aux (i : ℕ) : accumulate n i =
      (n.multichoose i, ∑ k ∈ range (i+1), (3*(n.multichoose k)^2 + 2*(n.multichoose k)^3)) := by
    induction i with
    | zero => simp [accumulate]
    | succ i ih =>
      have e : (n+i)*n.multichoose i / (i+1) = n.multichoose (i+1) := by
        have he := Nat.add_one_mul_choose_eq (n+i-1) i
        rw [Nat.sub_add_cancel (by omega : 1 ≤ n+i)] at he
        rw [Nat.multichoose_eq, he, Nat.mul_div_cancel _ (Nat.succ_pos i),
          Nat.multichoose_eq, ← Nat.add_assoc, Nat.add_sub_cancel]
      rw [accumulate, ih, sum_range_succ _ (i+1)]
      simp only [e]
  rw [aux, weightedMultichooseSum]

set_option maxRecDepth 4096 in
private lemma small (p r : ℕ) (hp : p = 3 ∨ p = 5) (hr : r = 2 ∨ r = 3) :
    Nat.ModEq (p ^ (3 * r + 3)) (weightedMultichooseSum (p ^ r))
      (weightedMultichooseSum (p ^ (r - 1))) := by
  have hp0 : 0 < p := by omega
  rw [calculate _ (pow_pos hp0 _), calculate _ (pow_pos hp0 _)]
  rcases hp with rfl | rfl <;> rcases hr with rfl | rfl <;> decide +kernel

/-- Conjecture 2 of OEIS A357565: for every prime p ≥ 3 and r ≥ 2, a(pʳ) ≡ a(pʳ⁻¹) (mod p^(3r+3)).

Moved from `OpenConjectures/NumberTheory/OeisA357565`. -/
public theorem weighted_multichoose_prime_power_congruence_holds :
    weighted_multichoose_prime_power_congruence := by
  intro p r hprime hp3 hr
  have : Fact p.Prime := ⟨hprime⟩
  by_cases h : 7 ≤ p ∨ 4 ≤ r
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [add_comm 2 r, show r + 2 - 1 = r + 1 by omega]
    apply result r
    refine ⟨hp3, ⟨r, rfl⟩, h.imp_right fun h4 => ?_⟩
    rw [Nat.cast_pow]
    exact ((P.prime (p := p)).pow (r+1)).weaken (by omega)
  have e : p = 3 ∨ p = 5 := by
    by_contra! ne
    have : p = 4 ∨ p = 6 := by omega
    rcases this with rfl | rfl <;> exact absurd hprime (by decide)
  exact small p r e (by omega)

end MathlibExt.NumberTheory.OeisA357565Wanted
