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
The Meta notice covers integration and adaptation changes.
Upstream portions retain the notices and license terms above.
-/

module
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Set.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.RingNF

/-!
# Ternary minus binary digit sums

`MathlibExt.NumberTheory.OeisA180017Wanted.digitSumDifferencesRecur_holds` proves that each
integer occurs infinitely often as the ternary digit sum minus the binary digit sum.

Source for the question: OEIS A180017, https://oeis.org/A180017.
-/

@[expose] public section
open Nat
namespace MathlibExt.NumberTheory.OeisA180017Wanted
/-- Subtract the binary digit sum from the ternary digit sum in the integers. -/
def a (n : ℕ) : ℤ :=
  Int.ofNat (Nat.digits 3 n |>.sum) - Int.ofNat (Nat.digits 2 n |>.sum)
/-- The affirmative answer to Charles R Greathouse IV's question (OEIS A180017, 2013): every integer
z equals a n, the ternary digit sum of n minus its binary digit sum, for infinitely many n. -/
def digitSumDifferencesRecur : Prop := ∀ z : ℤ, Set.Infinite { n : ℕ | a n = z }

section Helpers

open Finset

private def digitSum (b n : ℕ) : ℤ := (b.digits n).sum

private lemma digitSum_block {b r n : ℕ} (hb : 1 < b) (x : ℕ) (hn : n < b ^ r) :
    digitSum b (n + b ^ r * x) = digitSum b n + digitSum b x := by
  by_cases hx : x = 0
  · simp [hx, digitSum]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ((Nat.digits_length_le_iff hb n).2 hn)
  have h := congrArg List.sum
    (Nat.digits_append_zeroes_append_digits (n := n) (k := k) hb (Nat.pos_of_ne_zero hx))
  rw [hk]
  simpa [digitSum, List.sum_append, List.sum_replicate] using congrArg Int.ofNat h.symm

private lemma digitSum_split {b : ℕ} (hb : 1 < b) (r n : ℕ) :
    digitSum b n = digitSum b (n % b ^ r) + digitSum b (n / b ^ r) := by
  conv_lhs => rw [← Nat.mod_add_div n (b ^ r)]
  exact digitSum_block hb _ (Nat.mod_lt _ (by positivity))

private lemma digitSum_digit {b d : ℕ} (hd : d < b) (hb : 1 < b) (n : ℕ) :
    digitSum b (n * b + d) = digitSum b n + d := by
  have h := digitSum_block (r := 1) hb n (by simpa using hd)
  rw [pow_one, Nat.mul_comm b] at h
  have hd' : digitSum b d = d := by
    rcases eq_or_ne d 0 with rfl | h0
    · simp [digitSum]
    · simp [digitSum, Nat.digits_of_lt b d h0 hd]
  simpa [hd', add_comm] using h

-- The digit sum is centered using the full width, including leading zeroes.
private def centered (b k n : ℕ) : ℤ :=
  2 * digitSum b n - (b - 1 : ℤ) * k

private lemma sum_blocks (f : ℕ → ℤ) (b m : ℕ) :
    ∑ n ∈ range (m * b), f n = ∑ q ∈ range m, ∑ d ∈ range b, f (q * b + d) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

private lemma moment (b : ℕ) (hb : b = 2 ∨ b = 3) (k : ℕ) :
    ∑ n ∈ range (b ^ k), centered b k n ^ 2 ≤ (b - 1 : ℤ) ^ 2 * k * (b ^ k : ℕ) := by
  induction k with
  | zero => simp [centered, digitSum]
  | succ k ih =>
    rw [pow_succ b, sum_blocks]
    have hrow (n : ℕ) :
        ∑ d ∈ range b, centered b (k + 1) (n * b + d) ^ 2 ≤
          (b : ℤ) * (centered b k n ^ 2 + (b - 1 : ℤ) ^ 2) := by
      have hd (d : ℕ) (h : d < b) :
          centered b (k + 1) (n * b + d) =
            centered b k n + (2 * d - (b - 1 : ℤ)) := by
        unfold centered
        rw [digitSum_digit h (by omega)]
        push_cast
        ring
      rcases hb with rfl | rfl
      · simp only [sum_range_succ, range_zero, sum_empty, zero_add,
          hd 0 (by decide), hd 1 (by decide)]
        norm_num
        ring_nf
        norm_num
      · simp only [sum_range_succ, range_zero, sum_empty, zero_add,
          hd 0 (by decide), hd 1 (by decide), hd 2 (by decide)]
        norm_num
        ring_nf
        norm_num
    calc
      _ ≤ ∑ n ∈ range (b ^ k),
          (b : ℤ) * (centered b k n ^ 2 + (b - 1 : ℤ) ^ 2) :=
        sum_le_sum fun n _ => hrow n
      _ ≤ _ := by
        rw [← mul_sum, sum_add_distrib]
        simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_succ, Nat.cast_pow]
        push_cast at ih ⊢
        have h := mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg (α := ℤ) b)
        nlinarith

-- A bounded-fiber map is encoded as an injection into a rectangle.
private lemma sum_box_le {N K T : ℕ} (g h : ℕ → ℕ) (f : ℕ → ℤ)
    (hg : ∀ n < N, g n < K) (hh : ∀ n < N, h n < T)
    (hinj : Set.InjOn (fun n => (g n, h n)) (range N : Set ℕ)) (hf : ∀ x, 0 ≤ f x) :
    ∑ n ∈ range N, f (h n) ≤ (K : ℤ) * ∑ x ∈ range T, f x := by
  rw [← nsmul_eq_mul, ← card_range (n := K), ← sum_const,
    ← sum_product _ _ (fun x : ℕ × ℕ => f x.2)]
  refine sum_le_sum_of_injOn (fun n => (g n, h n)) hinj ?_
    (fun _ _ => le_rfl) (fun x _ _ => hf x.2)
  intro x hx
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
  exact mem_product.mpr ⟨mem_range.mpr (hg n (mem_range.mp hn)),
    mem_range.mpr (hh n (mem_range.mp hn))⟩

private lemma low_moment {b M r L : ℕ} (hb : b = 2 ∨ b = 3)
    (hc : (b ^ r).Coprime M) :
    ∑ n ∈ range (b ^ r * L), centered b r (M * n % b ^ r) ^ 2 ≤
      (b - 1 : ℤ) ^ 2 * r * (b ^ r * L : ℕ) := by
  have hb0 : 0 < b ^ r := Nat.pow_pos (by omega)
  have h := sum_box_le (fun n => n / b ^ r) (fun n => M * n % b ^ r)
    (fun x => centered b r x ^ 2)
    (N := b ^ r * L) (K := L) (T := b ^ r)
    (fun n hn => (Nat.div_lt_iff_lt_mul hb0).2 (by rwa [mul_comm]))
    (fun n _ => Nat.mod_lt (M * n) hb0) ?_ (fun _ => sq_nonneg _)
  · have hm := mul_le_mul_of_nonneg_left (moment b hb r) (Nat.cast_nonneg (α := ℤ) L)
    exact h.trans (hm.trans_eq (by push_cast; ring))
  · intro i _ j _ hij
    have hdiv := congrArg Prod.fst hij
    have hmod : i % b ^ r = j % b ^ r :=
      Nat.ModEq.cancel_left_of_coprime hc (congrArg Prod.snd hij)
    simpa only [Nat.mod_add_div] using congrArg₂ (fun x y => x + b ^ r * y) hmod hdiv

-- In a quotient fiber, division of the remainder by the stride distinguishes the indices.
private lemma high_moment {b M r L : ℕ} (hb : b = 2 ∨ b = 3)
    (hM : 0 < M) (hMB : M ≤ b ^ r) (hX : 1 < M * L) :
    let s := Nat.clog b (M * L)
    ∑ n ∈ range (b ^ r * L), centered b s (M * n / b ^ r) ^ 2 ≤
      2 * b * (b - 1 : ℤ) ^ 2 * s * (b ^ r * L : ℕ) := by
  let B := b ^ r
  let X := M * L
  let s := Nat.clog b X
  let K := B / M + 1
  have hb1 : 1 < b := by omega
  have hB : 0 < B := lt_of_lt_of_le hM hMB
  have hK : K * M ≤ 2 * B := by
    have h := Nat.div_mul_le_self B M
    dsimp [K, B] at *
    rw [Nat.add_mul, one_mul]
    omega
  have hp : b ^ s ≤ b * X := by
    have hpos : 0 < s := Nat.clog_pos hb1 hX
    have h := Nat.pow_pred_clog_lt_self b hX
    change b ^ (s - 1) < X at h
    have hs : s = (s - 1) + 1 := by omega
    calc
      b ^ s = b * b ^ (s - 1) := by rw [← _root_.pow_succ', ← hs]
      _ ≤ b * X := Nat.mul_le_mul_left _ h.le
  have hK' : K * b ^ s ≤ 2 * b * (B * L) := by
    calc
      _ ≤ K * (b * X) := Nat.mul_le_mul_left _ hp
      _ = b * L * (K * M) := by dsimp [X]; ring
      _ ≤ b * L * (2 * B) := Nat.mul_le_mul_left _ hK
      _ = _ := by ring
  have hinj : Set.InjOn (fun n : ℕ => ((M * n % B) / M, M * n / B))
      (range (B * L) : Set ℕ) := by
    intro i _ j _ hij
    have hdiv := congrArg Prod.snd hij
    have hrem := congrArg Prod.fst hij
    dsimp at hdiv hrem
    have aux (i j : ℕ) (hij : i < j) (hd : M * i / B = M * j / B)
        (hr : M * i % B / M = M * j % B / M) : False := by
      have h₁ := Nat.mod_add_div (M * i) B
      have h₂ := Nat.mod_add_div (M * j) B
      have h₃ := Nat.mod_add_div (M * i % B) M
      have h₄ := Nat.mod_add_div (M * j % B) M
      have h₅ := Nat.mod_lt (M * j % B) hM
      have h₆ := Nat.mul_le_mul_left M (Nat.succ_le_of_lt hij)
      rw [Nat.mul_succ] at h₆
      rw [hd] at h₁
      rw [hr] at h₃
      omega
    rcases lt_trichotomy i j with hij' | rfl | hij'
    · exact (aux i j hij' hdiv hrem).elim
    · rfl
    · exact (aux j i hij' hdiv.symm hrem.symm).elim
  have h := sum_box_le (fun n => M * n % B / M) (fun n => M * n / B)
    (fun x => centered b s x ^ 2)
    (fun n _ => Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.mod_lt _ hB).le))
    (fun n hn => (Nat.div_lt_iff_lt_mul hB).2 (by
      calc
        M * n < M * (B * L) := Nat.mul_lt_mul_of_pos_left hn hM
        _ = X * B := by dsimp [X]; ring
        _ ≤ b ^ s * B := Nat.mul_le_mul_right B (Nat.le_pow_clog hb1 X)))
    hinj (fun _ => sq_nonneg _)
  change _ ≤ 2 * (b : ℤ) * _ * _ * (B * L : ℕ)
  have hm := mul_le_mul_of_nonneg_left (moment b hb s) (Nat.cast_nonneg (α := ℤ) K)
  have hK'' : (K : ℤ) * (b ^ s : ℕ) ≤ 2 * b * (B * L : ℕ) := by exact_mod_cast hK'
  refine h.trans (hm.trans ?_)
  have hw : 0 ≤ (b - 1 : ℤ) ^ 2 * s := by positivity
  calc
    _ = ((b - 1 : ℤ) ^ 2 * s) * ((K : ℤ) * (b ^ s : ℕ)) := by ring
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_left hK'' hw using 1
      ring

private lemma shifted_moment {b M r L : ℕ} (hb : b = 2 ∨ b = 3)
    (hc : (b ^ r).Coprime M) (hM : 0 < M) (hMB : M ≤ b ^ r) (hX : 1 < M * L) :
    let s := Nat.clog b (M * L)
    ∑ n ∈ range (b ^ r * L), centered b (r + s) (M * n) ^ 2 ≤
      2 * (b - 1 : ℤ) ^ 2 * (r + 2 * b * s) * (b ^ r * L : ℕ) := by
  let s := Nat.clog b (M * L)
  have hb1 : 1 < b := by omega
  have hsplit (n : ℕ) :
      centered b (r + s) (M * n) =
        centered b r (M * n % b ^ r) + centered b s (M * n / b ^ r) := by
    unfold centered
    rw [digitSum_split hb1 r (M * n)]
    push_cast
    ring
  change ∑ n ∈ range (b ^ r * L), centered b (r + s) (M * n) ^ 2 ≤ _
  simp only [hsplit]
  calc
    _ ≤ ∑ n ∈ range (b ^ r * L), (2 * centered b r (M * n % b ^ r) ^ 2 +
        2 * centered b s (M * n / b ^ r) ^ 2) := by
      apply sum_le_sum
      intro n _
      nlinarith [sq_nonneg (centered b r (M * n % b ^ r) - centered b s (M * n / b ^ r))]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      have hl := low_moment (L := L) hb hc
      have hh := high_moment hb hM hMB hX
      change _ ≤ 2 * (b - 1 : ℤ) ^ 2 * ((r : ℤ) + 2 * b * s) * (b ^ r * L : ℕ)
      dsimp only at hh
      change _ ≤ 2 * b * (b - 1 : ℤ) ^ 2 * s * (b ^ r * L : ℕ) at hh
      linarith only [hl, hh]

private lemma shift {p q m x : ℕ} (h2 : 2 ^ p ∣ m) (h3 : 3 ^ q ∣ m)
    (hx2 : x < 2 ^ p) (hx3 : x < 3 ^ q) :
    a (m + x) = a m + a x := by
  have h (b r : ℕ) (hb : 1 < b) (hd : b ^ r ∣ m) (hx : x < b ^ r) :
      digitSum b (m + x) = digitSum b m + digitSum b x := by
    obtain ⟨y, rfl⟩ := hd
    have h0 := digitSum_block (r := r) hb y (n := 0) (by positivity)
    have hzero : digitSum b 0 = 0 := by simp [digitSum]
    rw [zero_add, hzero, zero_add] at h0
    rw [add_comm, digitSum_block hb y hx]
    change digitSum b x + digitSum b y = _
    rw [h0, add_comm]
  change digitSum 3 (m + x) - digitSum 2 (m + x) = _
  rw [h 3 q (by decide) h3 hx3, h 2 p (by decide) h2 hx2]
  change digitSum 3 m + digitSum 3 x - (digitSum 2 m + digitSum 2 x) =
    (digitSum 3 m - digitSum 2 m) + (digitSum 3 x - digitSum 2 x)
  omega

private lemma digitSum_mul_pow {b : ℕ} (hb : 1 < b) (r n : ℕ) :
    digitSum b (b ^ r * n) = digitSum b n := by
  simpa [digitSum] using digitSum_block (r := r) hb n (n := 0) (by positivity)

private lemma pow_compare {x y i j : ℕ} (h : x ^ i ≤ y ^ j) (k : ℕ) :
    x ^ (i * k) ≤ y ^ (j * k) := by
  rw [pow_mul, pow_mul]
  exact Nat.pow_le_pow_left h _

private def center (p q : ℕ) : ℤ :=
  2 * ((p : ℤ) + Nat.clog 3 (2 ^ (8 * p))) - (7 * (p : ℤ) + Nat.clog 2 (3 ^ (p + q)))

-- Vary the exponent of 3. Its contribution to the centered binary width rises by at most two.
private lemma center_step (p q : ℕ) : center p q - 2 ≤ center p (q + 1) := by
  have h : Nat.clog 2 (3 ^ (p + (q + 1))) ≤ Nat.clog 2 (3 ^ (p + q)) + 2 := by
    apply Nat.clog_le_of_le_pow
    rw [← add_assoc, pow_succ (3 : ℕ) (p + q), pow_add (2 : ℕ) _ 2]
    exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (by decide)
  unfold center
  omega

private lemma center_range {p : ℕ} (hp : 6 ∣ p) (w : ℤ) (hw : |w| ≤ (p : ℤ) / 2) :
    ∃ q, p ≤ q ∧ q ≤ 4 * p ∧ |center p q - 2 * w| ≤ 1 := by
  have hlow : 5 * p ≤ Nat.clog 3 (2 ^ (8 * p)) := by
    have h := pow_compare (x := 3) (y := 2) (i := 5) (j := 8) (by decide) p
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp
      (h.trans (Nat.le_pow_clog (by decide) _))
  have hleft : Nat.clog 2 (3 ^ (p + p)) ≤ 4 * p := by
    apply Nat.clog_le_of_le_pow
    rw [← two_mul p]
    exact pow_compare (i := 2) (j := 4) (by decide) p
  obtain ⟨k, rfl⟩ := hp
  have hupp : Nat.clog 3 (2 ^ (8 * (6 * k))) ≤ 32 * k := by
    apply Nat.clog_le_of_le_pow
    convert pow_compare (x := 2) (y := 3) (i := 3) (j := 2) (by decide) (16 * k)
      using 2 <;> omega
  have hright : 45 * k ≤ Nat.clog 2 (3 ^ (6 * k + 4 * (6 * k))) := by
    have h : 2 ^ (45 * k) ≤ 3 ^ (6 * k + 4 * (6 * k)) := by
      convert pow_compare (x := 2) (y := 3) (i := 3) (j := 2) (by decide) (15 * k)
        using 2 <;> omega
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (h.trans (Nat.le_pow_clog (by decide) _))
  let p := 6 * k
  have hstart : 2 * w ≤ center p p := by
    simp only [center, p]
    rw [abs_le] at hw
    omega
  have hend : center p (4 * p) ≤ 2 * w := by
    simp only [center, p]
    rw [abs_le] at hw
    omega
  classical
  have heq : p + 3 * p = 4 * p := by omega
  have hlast : center p (p + 3 * p) ≤ 2 * w := by rwa [heq]
  have hex : ∃ n, center p (p + n) ≤ 2 * w := ⟨3 * p, hlast⟩
  let n := Nat.find hex
  have hn : center p (p + n) ≤ 2 * w := Nat.find_spec hex
  have hnle : n ≤ 3 * p := Nat.find_min' hex hlast
  change ∃ q, p ≤ q ∧ q ≤ 4 * p ∧ |center p q - 2 * w| ≤ 1
  refine ⟨p + n, by omega, by omega, abs_le.mpr ⟨?_, by omega⟩⟩
  cases he : n with
  | zero => simpa [he] using (show -1 ≤ center p p - 2 * w by omega)
  | succ j =>
    have hj : ¬center p (p + j) ≤ 2 * w := Nat.find_min hex (by omega : j < n)
    have h := center_step p (p + j)
    rw [add_assoc] at h
    omega

private lemma offset_moment {p q : ℕ} (hp : 0 < p) (hq : q ≤ 4 * p) :
    let N := 2 ^ (7 * p) * 3 ^ p
    ∑ c ∈ range N, (2 * a (2 ^ p * 3 ^ q * c) - center p q) ^ 2 ≤
      750 * (p : ℤ) * (N : ℕ) := by
  let N := 2 ^ (7 * p) * 3 ^ p
  let s₂ := Nat.clog 2 (3 ^ (p + q))
  let s₃ := Nat.clog 3 (2 ^ (8 * p))
  have hb₂ : 3 ^ q ≤ 2 ^ (7 * p) :=
    (Nat.pow_le_pow_right (by decide) hq).trans (pow_compare (i := 4) (j := 7) (by decide) p)
  have hb₃ : 2 ^ p ≤ 3 ^ p := Nat.pow_le_pow_left (by decide) p
  have h₂ : s₂ ≤ 8 * p := by
    apply Nat.clog_le_of_le_pow
    exact (Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (show p + q ≤ 5 * p by omega)).trans
      (pow_compare (i := 5) (j := 8) (by decide) p)
  have h₃ : s₃ ≤ 6 * p := by
    apply Nat.clog_le_of_le_pow
    exact pow_compare (i := 8) (j := 6) (by decide) p
  have hx₂ : 1 < 3 ^ q * 3 ^ p :=
    (Nat.one_lt_pow (by omega) (by decide : 1 < (3 : ℕ))).trans_le
      (Nat.le_mul_of_pos_left _ (by positivity))
  have hx₃ : 1 < 2 ^ p * 2 ^ (7 * p) :=
    (Nat.one_lt_pow (by omega) (by decide : 1 < (2 : ℕ))).trans_le
      (Nat.le_mul_of_pos_right _ (by positivity))
  have hm₂ := shifted_moment (b := 2) (r := 7 * p) (L := 3 ^ p) (Or.inl rfl)
    (((by decide : Nat.Coprime 2 3).pow_left _).pow_right _) (by positivity) hb₂ hx₂
  have hm₃ := shifted_moment (b := 3) (r := p) (L := 2 ^ (7 * p)) (Or.inr rfl)
    (((by decide : Nat.Coprime 3 2).pow_left _).pow_right _) (by positivity) hb₃ hx₃
  dsimp only at hm₂ hm₃
  rw [← pow_add, show p + 7 * p = 8 * p by omega,
    Nat.mul_comm (3 ^ p) (2 ^ (7 * p))] at hm₃
  rw [← pow_add, add_comm q p] at hm₂
  change _ ≤ 750 * (p : ℤ) * (N : ℕ)
  have hdiff (c : ℕ) : 2 * a (2 ^ p * 3 ^ q * c) - center p q =
      centered 3 (p + s₃) (2 ^ p * c) - centered 2 (7 * p + s₂) (3 ^ q * c) := by
    unfold centered center
    change 2 * (digitSum 3 (2 ^ p * 3 ^ q * c) - digitSum 2 (2 ^ p * 3 ^ q * c)) - _ = _
    rw [show 2 ^ p * 3 ^ q * c = 3 ^ q * (2 ^ p * c) by ring,
      digitSum_mul_pow (by decide), ← mul_assoc, mul_comm (3 ^ q), mul_assoc,
      digitSum_mul_pow (by decide)]
    dsimp [s₂, s₃]
    ring
  simp only [hdiff]
  calc
    _ ≤ ∑ c ∈ range N, (2 * centered 3 (p + s₃) (2 ^ p * c) ^ 2 +
        2 * centered 2 (7 * p + s₂) (3 ^ q * c) ^ 2) := by
      apply sum_le_sum
      intro c _
      nlinarith [
        sq_nonneg (centered 3 (p + s₃) (2 ^ p * c) + centered 2 (7 * p + s₂) (3 ^ q * c))]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      change _ ≤ 2 * ((3 : ℤ) - 1) ^ 2 * ((p : ℤ) + 2 * 3 * s₃) * (N : ℕ) at hm₃
      change _ ≤ 2 * ((2 : ℤ) - 1) ^ 2 * ((7 * p : ℕ) + 2 * 2 * (s₂ : ℤ)) * (N : ℕ) at hm₂
      have h₂' : (s₂ : ℤ) ≤ 8 * p := by exact_mod_cast h₂
      have h₃' : (s₃ : ℤ) ≤ 6 * p := by exact_mod_cast h₃
      have hn : 0 ≤ (N : ℤ) := Nat.cast_nonneg _
      push_cast at hm₂
      nlinarith only [hm₂, hm₃, mul_le_mul_of_nonneg_right h₂' hn,
        mul_le_mul_of_nonneg_right h₃' hn, mul_nonneg (Nat.cast_nonneg (α := ℤ) p) hn]

private lemma exists_offset {p S : ℕ} (hp : 0 < p) (hp6 : 6 ∣ p) (hS : 400 * p < S ^ 2)
    {w : ℤ} (hw : |w| ≤ (p : ℤ) / 2) :
    ∃ m, 2 ^ p ≤ m ∧ m + 2 ^ p ≤ 2 ^ (16 * p) ∧
      2 ^ p ∣ m ∧ ∃ q, p ≤ q ∧ 3 ^ q ∣ m ∧ |a m - w| ≤ S := by
  obtain ⟨q, hpq, hq, hcenter⟩ := center_range hp6 w hw
  let N := 2 ^ (7 * p) * 3 ^ p
  let f := fun c : ℕ => 2 * a (2 ^ p * 3 ^ q * c) - center p q
  have hsum : ∑ c ∈ range N, f c ^ 2 ≤ 750 * (p : ℤ) * (N : ℕ) := offset_moment hp hq
  have hN : 2 ≤ N := calc
    2 = 2 ^ (1 : ℕ) := by decide
    _ ≤ 2 ^ (7 * p) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ N := Nat.le_mul_of_pos_right _ (by positivity)
  have hex : ∃ c, 0 < c ∧ c < N ∧ |a (2 ^ p * 3 ^ q * c) - w| ≤ S := by
    by_contra! h
    have hpoint (c : ℕ) (hc : c < N - 1) : 4 * (S : ℤ) ^ 2 ≤ f (c + 1) ^ 2 := by
      have hbad := h (c + 1) (by omega) (by omega)
      have hneg : f (c + 1) ≤ -2 * (S : ℤ) ∨ 2 * (S : ℤ) ≤ f (c + 1) := by
        dsimp [f]
        rw [abs_le] at hcenter
        rw [lt_abs] at hbad
        omega
      rcases hneg with hn | hn
      · have hp' : 2 * (S : ℤ) ≤ -f (c + 1) := by omega
        nlinarith [mul_le_mul hp' hp' (by positivity : 0 ≤ (2 : ℤ) * S)
          (le_trans (by positivity : 0 ≤ (2 : ℤ) * S) hp')]
      · nlinarith [mul_le_mul hn hn (by positivity : 0 ≤ (2 : ℤ) * S)
          (le_trans (by positivity : 0 ≤ (2 : ℤ) * S) hn)]
    have hlo := sum_le_sum (s := range (N - 1)) fun c hc => hpoint c (mem_range.mp hc)
    simp only [sum_const, card_range, nsmul_eq_mul] at hlo
    have hsum' : ∑ c ∈ range (N - 1), f (c + 1) ^ 2 ≤ 750 * (p : ℤ) * (N : ℕ) := by
      have he : N = (N - 1) + 1 := by omega
      conv_lhs at hsum => rw [he, sum_range_succ']
      linarith only [hsum, sq_nonneg (f 0)]
    have hS' : 400 * (p : ℤ) < (S : ℤ) ^ 2 := by exact_mod_cast hS
    have hN' : (N : ℤ) ≤ 2 * ((N - 1 : ℕ) : ℤ) := by omega
    have hpos : (0 : ℤ) < ((N - 1 : ℕ) : ℤ) := by omega
    nlinarith only [hlo, hsum', mul_lt_mul_of_pos_right hS' hpos,
      mul_le_mul_of_nonneg_left hN' (by positivity : 0 ≤ 750 * (p : ℤ)),
      mul_pos (by omega : (0 : ℤ) < p) hpos]
  obtain ⟨c, hc, hcN, hcw⟩ := hex
  refine ⟨2 ^ p * 3 ^ q * c, ?_, ?_, ?_, q, hpq, ?_, hcw⟩
  · exact Nat.le_mul_of_pos_right _ (by positivity) |>.trans
      (Nat.le_mul_of_pos_right _ hc)
  · have hbig : 3 ^ (q + p) ≤ 2 ^ (8 * p) :=
      (Nat.pow_le_pow_right (by decide) (show q + p ≤ 5 * p by omega)).trans
        (pow_compare (i := 5) (j := 8) (by decide) p)
    calc
      2 ^ p * 3 ^ q * c + 2 ^ p ≤ 2 ^ p * 3 ^ q * (c + 1) := by
        rw [mul_add, mul_one]
        exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by positivity)) _
      _ ≤ 2 ^ p * 3 ^ q * N := Nat.mul_le_mul_left _ hcN
      _ = 2 ^ (8 * p) * 3 ^ (q + p) := by
        dsimp [N]
        rw [show 8 * p = p + 7 * p by omega, pow_add, pow_add]
        ring
      _ ≤ 2 ^ (16 * p) := by
        rw [show 16 * p = 8 * p + 8 * p by omega, pow_add (2 : ℕ) (8 * p) (8 * p)]
        exact Nat.mul_le_mul_left _ hbig
  · exact dvd_mul_right _ _ |>.trans (dvd_mul_right _ _)
  · exact dvd_mul_left _ _ |>.trans (dvd_mul_right _ _)

private def Covers (p S : ℕ) : Prop :=
  ∀ w : ℤ, |w| ≤ (S : ℤ) → ∃ x < 2 ^ p, a x = w

private lemma covers_step {p S : ℕ} (hp : 0 < p) (hp6 : 6 ∣ p) (hS : 400 * p < S ^ 2)
    (hcov : Covers p S) {w : ℤ} (hw : |w| ≤ (p : ℤ) / 2) :
    ∃ x, 2 ^ p ≤ x ∧ x < 2 ^ (16 * p) ∧ a x = w := by
  obtain ⟨m, hm, hmb, h2, q, hq, h3, hw'⟩ := exists_offset hp hp6 hS hw
  have herr : |w - a m| ≤ (S : ℤ) := by rwa [abs_sub_comm]
  obtain ⟨x, hx, hax⟩ := hcov (w - a m) herr
  have hx3 : x < 3 ^ q := hx.trans_le <|
    (Nat.pow_le_pow_left (by decide : 2 ≤ 3) p).trans (Nat.pow_le_pow_right (by decide) hq)
  refine ⟨m + x, by omega, by omega, ?_⟩
  rw [shift h2 h3 hx hx3, hax]
  omega

-- The finite starting interval is certified by splitting the digit expansion in halves.
private def blockBase (b : ℕ) : ℕ → ℕ
  | 0 => b
  | k + 1 => blockBase b k * blockBase b k

private lemma blockBase_eq (b : ℕ) (k : ℕ) : blockBase b k = b ^ (2 ^ k) := by
  induction k with
  | zero => simp [blockBase]
  | succ k ih => rw [blockBase, ih, pow_succ, Nat.mul_two, pow_add]

private def readSum (b : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n =>
    let d := blockBase b k
    if n < d then readSum b k n else readSum b k (n % d) + readSum b k (n / d)

private lemma readSum_eq {b : ℕ} (hb : 1 < b) (k n : ℕ) (hn : n < blockBase b k) :
    (readSum b k n : ℤ) = digitSum b n := by
  induction k generalizing n with
  | zero =>
    change (n : ℤ) = digitSum b n
    rcases eq_or_ne n 0 with rfl | h0
    · simp [digitSum]
    · simp [digitSum, Nat.digits_of_lt b n h0 hn]
  | succ k ih =>
    rw [readSum]
    split_ifs with h
    · exact ih n h
    · have hd : 0 < blockBase b k := by rw [blockBase_eq]; positivity
      rw [Nat.cast_add, ih _ (Nat.mod_lt _ hd), ih _ ((Nat.div_lt_iff_lt_mul hd).2 hn),
        blockBase_eq, ← digitSum_split hb]

private def powerForCertificate (b e : ℕ) : ℕ :=
  (b ^ 128) ^ (e / 128) * b ^ (e % 128)

private lemma powerForCertificate_eq (b e : ℕ) : powerForCertificate b e = b ^ e := by
  rw [powerForCertificate, ← pow_mul, ← pow_add, add_comm, Nat.mod_add_div]

private lemma offset_certificate (i j : ℕ) (v : ℤ) (hi : i < 32768) (hj : 2 * j < 32768)
    (h : (readSum 3 15 (powerForCertificate 2 i) : ℤ) -
      (readSum 2 15 (powerForCertificate 3 j) : ℤ) = v) :
    a (2 ^ i * 3 ^ j) = v := by
  rw [powerForCertificate_eq, powerForCertificate_eq] at h
  have h₃ : 2 ^ i < blockBase 3 15 := by
    rw [blockBase_eq]
    exact (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _).trans_lt
      (Nat.pow_lt_pow_right (by decide) hi)
  have h₂ : 3 ^ j < blockBase 2 15 := by
    rw [blockBase_eq]
    have h : 3 ^ j ≤ 2 ^ (2 * j) := by
      simpa only [one_mul] using pow_compare (x := 3) (y := 2) (i := 1) (j := 2) (by decide) j
    exact h.trans_lt (Nat.pow_lt_pow_right (by decide) hj)
  rw [readSum_eq (by decide) _ _ h₃, readSum_eq (by decide) _ _ h₂] at h
  change digitSum 3 (2 ^ i * 3 ^ j) - digitSum 2 (2 ^ i * 3 ^ j) = v
  rw [digitSum_mul_pow (by decide), mul_comm, digitSum_mul_pow (by decide)]
  exact h

private lemma translate_cover {p P S i j : ℕ} {v w : ℤ} (hcov : Covers p S)
    (hi : p ≤ i) (hj : p ≤ 19 * (j / 12)) (hb : i + 8 * (j / 5 + 1) + 1 ≤ P)
    (hav : a (2 ^ i * 3 ^ j) = v) (hw : |w - v| ≤ (S : ℤ)) :
    ∃ x < 2 ^ P, a x = w := by
  obtain ⟨x, hx, ha⟩ := hcov (w - v) hw
  have hx₂ : x < 2 ^ i := hx.trans_le (Nat.pow_le_pow_right (by decide) hi)
  have hx₃ : x < 3 ^ j := hx.trans_le (calc
    2 ^ p ≤ 2 ^ (19 * (j / 12)) := Nat.pow_le_pow_right (by decide) hj
    _ ≤ 3 ^ (12 * (j / 12)) := pow_compare (by decide) _
    _ ≤ 3 ^ j := Nat.pow_le_pow_right (by decide) (by omega))
  have hpow : 3 ^ j ≤ 2 ^ (8 * (j / 5 + 1)) := calc
    _ ≤ 3 ^ (5 * (j / 5 + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := pow_compare (by decide) _
  refine ⟨2 ^ i * 3 ^ j + x, ?_, ?_⟩
  · calc
      _ < 2 ^ i * 3 ^ j + 2 ^ i := Nat.add_lt_add_left hx₂ _
      _ ≤ 2 ^ i * 2 ^ (8 * (j / 5 + 1)) + 2 ^ i :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ hpow) _
      _ ≤ 2 ^ (i + 8 * (j / 5 + 1) + 1) := by
        rw [pow_succ, pow_add, Nat.mul_two]
        exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by positivity)) _
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hb
  · rw [shift (dvd_mul_right _ _) (dvd_mul_left _ _) hx₂ hx₃, hav, ha]
    omega

private lemma cover_mono {p P S : ℕ} (hp : p ≤ P) (h : Covers p S) {w : ℤ}
    (hw : |w| ≤ (S : ℤ)) : ∃ x < 2 ^ P, a x = w := by
  obtain ⟨x, hx, ha⟩ := h w hw
  exact ⟨x, hx.trans_le (Nat.pow_le_pow_right (by decide) hp), ha⟩

private lemma cover_seed : Covers 16 9 := by
  intro w hw
  have hlo : (-9 : ℤ) ≤ w := (abs_le.mp hw).1
  have hhi : w ≤ (9 : ℤ) := (abs_le.mp hw).2
  interval_cases w
  · exact ⟨20415, by decide, by decide⟩
  · exact ⟨19710, by decide, by decide⟩
  · exact ⟨2943, by decide, by decide⟩
  · exact ⟨2430, by decide, by decide⟩
  · exact ⟨243, by decide, by decide⟩
  · exact ⟨246, by decide, by decide⟩
  · exact ⟨27, by decide, by decide⟩
  · exact ⟨30, by decide, by decide⟩
  · exact ⟨3, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨20, by decide, by decide⟩
  · exact ⟨8, by decide, by decide⟩
  · exact ⟨68, by decide, by decide⟩
  · exact ⟨128, by decide, by decide⟩
  · exact ⟨80, by decide, by decide⟩
  · exact ⟨512, by decide, by decide⟩
  · exact ⟨1376, by decide, by decide⟩
  · exact ⟨2048, by decide, by decide⟩

private lemma cover_75 : Covers 75 31 := by
  intro w hw
  have h : |w| ≤ 9 ∨
      |w + 18| ≤ 9 ∨
      |w + 22| ≤ 9 ∨
      |w - 18| ≤ 9 ∨
      |w - 28| ≤ 9 := by
    simp only [abs_le] at hw ⊢
    omega
  rcases h with h | h | h | h | h
  · exact cover_mono (by decide) cover_seed h
  · apply translate_cover cover_seed (i := 16) (j := 27)
      (by decide) (by decide) (by decide)
      (offset_certificate 16 27 (-18) (by decide) (by decide) (by decide))
    simpa only [sub_neg_eq_add, Nat.cast_ofNat] using h
  · apply translate_cover cover_seed (i := 16) (j := 33)
      (by decide) (by decide) (by decide)
      (offset_certificate 16 33 (-22) (by decide) (by decide) (by decide))
    simpa only [sub_neg_eq_add, Nat.cast_ofNat] using h
  · apply translate_cover cover_seed (i := 41) (j := 12)
      (by decide) (by decide) (by decide)
      (offset_certificate 41 12 18 (by decide) (by decide) (by decide))
    exact h
  · apply translate_cover cover_seed (i := 50) (j := 12)
      (by decide) (by decide) (by decide)
      (offset_certificate 50 12 28 (by decide) (by decide) (by decide))
    exact h

private lemma cover_375 : Covers 375 139 := by
  intro w hw
  have h : |w| ≤ 31 ∨
      |w + 63| ≤ 31 ∨
      |w + 108| ≤ 31 ∨
      |w - 63| ≤ 31 ∨
      |w - 125| ≤ 31 := by
    simp only [abs_le] at hw ⊢
    omega
  rcases h with h | h | h | h | h
  · exact cover_mono (by decide) cover_75 h
  · apply translate_cover cover_75 (i := 75) (j := 119)
      (by decide) (by decide) (by decide)
      (offset_certificate 75 119 (-63) (by decide) (by decide) (by decide))
    simpa only [sub_neg_eq_add, Nat.cast_ofNat] using h
  · apply translate_cover cover_75 (i := 75) (j := 182)
      (by decide) (by decide) (by decide)
      (offset_certificate 75 182 (-108) (by decide) (by decide) (by decide))
    simpa only [sub_neg_eq_add, Nat.cast_ofNat] using h
  · apply translate_cover cover_75 (i := 161) (j := 48)
      (by decide) (by decide) (by decide)
      (offset_certificate 161 48 63 (by decide) (by decide) (by decide))
    exact h
  · apply translate_cover cover_75 (i := 266) (j := 48)
      (by decide) (by decide) (by decide)
      (offset_certificate 266 48 125 (by decide) (by decide) (by decide))
    exact h

private lemma cover_1875 : Covers 1875 684 := by
  intro w hw
  have h : |w| ≤ 139 ∨
      |w + 279| ≤ 139 ∨
      |w + 545| ≤ 139 ∨
      |w - 279| ≤ 139 ∨
      |w - 557| ≤ 139 := by
    simp only [abs_le] at hw ⊢
    omega
  rcases h with h | h | h | h | h
  · exact cover_mono (by decide) cover_375 h
  · apply translate_cover cover_375 (i := 375) (j := 667)
      (by decide) (by decide) (by decide)
      (offset_certificate 375 667 (-279) (by decide) (by decide) (by decide))
    simpa only [sub_neg_eq_add, Nat.cast_ofNat] using h
  · apply translate_cover cover_375 (i := 375) (j := 931)
      (by decide) (by decide) (by decide)
      (offset_certificate 375 931 (-545) (by decide) (by decide) (by decide))
    simpa only [sub_neg_eq_add, Nat.cast_ofNat] using h
  · apply translate_cover cover_375 (i := 781) (j := 240)
      (by decide) (by decide) (by decide)
      (offset_certificate 781 240 279 (by decide) (by decide) (by decide))
    exact h
  · apply translate_cover cover_375 (i := 1166) (j := 240)
      (by decide) (by decide) (by decide)
      (offset_certificate 1166 240 557 (by decide) (by decide) (by decide))
    exact h

private lemma cover_7500 : Covers 7500 2369 := by
  intro w hw
  have h : |w| ≤ 684 ∨
      |w + 1369| ≤ 684 ∨
      |w + 1685| ≤ 684 ∨
      |w - 1366| ≤ 684 ∨
      |w - 2686| ≤ 684 := by
    simp only [abs_le] at hw ⊢
    omega
  rcases h with h | h | h | h | h
  · exact cover_mono (by decide) cover_1875 h
  · apply translate_cover cover_1875 (i := 1875) (j := 3232)
      (by decide) (by decide) (by decide)
      (offset_certificate 1875 3232 (-1369) (by decide) (by decide) (by decide))
    simpa only [sub_neg_eq_add, Nat.cast_ofNat] using h
  · apply translate_cover cover_1875 (i := 1875) (j := 3513)
      (by decide) (by decide) (by decide)
      (offset_certificate 1875 3513 (-1685) (by decide) (by decide) (by decide))
    simpa only [sub_neg_eq_add, Nat.cast_ofNat] using h
  · apply translate_cover cover_1875 (i := 3800) (j := 1188)
      (by decide) (by decide) (by decide)
      (offset_certificate 3800 1188 1366 (by decide) (by decide) (by decide))
    exact h
  · apply translate_cover cover_1875 (i := 5539) (j := 1188)
      (by decide) (by decide) (by decide)
      (offset_certificate 5539 1188 2686 (by decide) (by decide) (by decide))
    exact h

private lemma cover_30000 : Covers 30000 7000 := by
  intro w hw
  have h : |w| ≤ 2369 ∨
      |w + 4739| ≤ 2369 ∨
      |w - 4738| ≤ 2369 := by
    simp only [abs_le] at hw ⊢
    omega
  rcases h with h | h | h
  · exact cover_mono (by decide) cover_7500 h
  · apply translate_cover cover_7500 (i := 7500) (j := 11851)
      (by decide) (by decide) (by decide)
      (offset_certificate 7500 11851 (-4739) (by decide) (by decide) (by decide))
    simpa only [sub_neg_eq_add, Nat.cast_ofNat] using h
  · apply translate_cover cover_7500 (i := 13403) (j := 4740)
      (by decide) (by decide) (by decide)
      (offset_certificate 13403 4740 4738 (by decide) (by decide) (by decide))
    exact h

private lemma cover_iter (k : ℕ) :
    ∃ p S, 30000 + k ≤ p ∧ 6 ∣ p ∧ 400 * p < S ^ 2 ∧ Covers p S := by
  induction k with
  | zero => exact ⟨30000, 7000, by decide, by decide, by decide, cover_30000⟩
  | succ k ih =>
    obtain ⟨p, S, hp, hp6, hS, hcov⟩ := ih
    have hp0 : 0 < p := by omega
    have hstep : Covers (16 * p) (p / 2) := by
      intro w hw
      have hw' : |w| ≤ (p : ℤ) / 2 := by omega
      obtain ⟨x, -, hx, hax⟩ := covers_step hp0 hp6 hS hcov hw'
      exact ⟨x, hx, hax⟩
    have hsq : 400 * (16 * p) < (p / 2) ^ 2 := by
      have hd : 2 * (p / 2) = p := by obtain ⟨j, rfl⟩ := hp6; omega
      have hgt : 12800 < p / 2 := by omega
      nlinarith [Nat.mul_lt_mul_of_pos_left hgt (show 0 < p / 2 by omega)]
    exact ⟨16 * p, p / 2, by omega, hp6.mul_left _, hsq, hstep⟩

end Helpers

/-- The affirmative answer to Charles R Greathouse IV's question (OEIS A180017, 2013): every integer
z equals a n, the ternary digit sum of n minus its binary digit sum, for infinitely many n.

Moved from `OpenConjectures/NumberTheory/OeisA180017`. -/
public theorem digitSumDifferencesRecur_holds : digitSumDifferencesRecur := by
  intro z
  refine Set.infinite_iff_exists_gt.mpr ?_
  intro B
  obtain ⟨p, S, hp, hp6, hS, hcov⟩ := cover_iter (B + 2 * z.natAbs)
  have hp0 : 0 < p := by omega
  have hz : |z| ≤ (p : ℤ) / 2 := by
    rw [← Int.natCast_natAbs]
    omega
  obtain ⟨n, hn, -, han⟩ := covers_step hp0 hp6 hS hcov hz
  exact ⟨n, han, (show B < p + 1 by omega).trans_le
    ((Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := p))).trans hn)⟩

end MathlibExt.NumberTheory.OeisA180017Wanted
