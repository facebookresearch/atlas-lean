/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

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
The Meta notice covers integration and adaptation changes.
Upstream portions retain the notices and license terms above.
-/

module
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Find
public import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# A multiple in the decimal digit sum orbit

`MathlibExt.NumberTheory.OeisA100800Wanted.digitSumMultipleExists_holds` proves
that for every positive natural number, repeatedly adding the sum of its decimal
digits eventually produces a multiple of the starting number.

A fixed prefix gives the orbit a nearly constant stride. Carries in a middle
block of digits allow the digit sum to change by prescribed multiples of nine.
A counting argument finds segments with the same starting residue and the same
initial increments. Since the residue modulo nine repeats every six steps,
one of the available changes yields a multiple of the starting number.

Source: https://oeis.org/A100800
Attribution: Amarnath Murthy (2004).
-/

@[expose] public section
open Nat Function
namespace MathlibExt.NumberTheory.OeisA100800Wanted
/-- Sum of the decimal digits. -/
def digitSum (n : ℕ) : ℕ :=
  (Nat.digits 10 n).sum
/-- Add the decimal digit sum to the current natural value. -/
def f (n : ℕ) : ℕ := n + digitSum n
open Classical in
/-- First positive iterate divisible by the starting value; zero if none exists. -/
noncomputable def firstDigitSumMultiple (n : ℕ) : ℕ :=
  let P (k : ℕ) : Prop := n ∣ Nat.iterate f (k + 1) n
  dite (∃ k, P k)
    (fun h_exists =>
      let k₀ : ℕ := Nat.find h_exists
      Nat.iterate f (k₀ + 1) n)
    (fun _ => 0)
/-- The conjecture of OEIS A100800 ("No term is zero."): for every n > 0 some iterate f^[j] n with j
≥ 1 is divisible by n, that is, firstDigitSumMultiple n ≠ 0. -/
def digitSumMultipleExists : Prop := ∀ (n : ℕ), n ≠ 0 → firstDigitSumMultiple n ≠ 0

private lemma splitDigit (a b : ℕ) (ha : a < 10) :
    digitSum (a + 10 * b) = a + digitSum b := by
  by_cases h : a = 0 ∧ b = 0
  · simp [h.1, h.2, digitSum]
  rw [digitSum, Nat.digits_add 10 (by decide) _ _ ha (by omega), List.sum_cons]
  rfl

private lemma splitSum (k a b : ℕ) (ha : a < 10 ^ k) :
    digitSum (a + 10 ^ k * b) = digitSum a + digitSum b := by
  induction k generalizing a with
  | zero =>
    have : a = 0 := by simpa using ha
    simp [this, digitSum]
  | succ k ih =>
    rw [pow_succ] at ha ⊢
    have h : a / 10 < 10 ^ k := (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).2 ha
    conv_lhs => rw [← Nat.mod_add_div a 10, show
      a % 10 + 10 * (a / 10) + 10 ^ k * 10 * b =
      a % 10 + 10 * (a / 10 + 10 ^ k * b) by ring]
    rw [splitDigit _ _ (by omega), ih _ h, ← add_assoc, ← splitDigit (a % 10) (a / 10) (by omega),
      Nat.mod_add_div]

private lemma sumBound (k a : ℕ) (ha : a < 10 ^ k) : digitSum a ≤ 9 * k := by
  induction k generalizing a with
  | zero =>
    have : a = 0 := by simpa using ha
    simp [this, digitSum]
  | succ k ih =>
    rw [pow_succ] at ha
    have h := ih (a / 10) ((Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).2 ha)
    rw [← Nat.mod_add_div a 10, splitDigit _ _ (by omega)]
    omega

private lemma decLarge (k : ℕ) : 9 * k + 1 ≤ 10 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega

private lemma sumExists (k : ℕ) : ∃ a, 0 < a ∧ a < 10 ^ (k + 1) ∧ digitSum a = k + 1 := by
  induction k with
  | zero => exact ⟨1, by decide, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨a, ha, hb, hc⟩ := ih
    refine ⟨1 + 10 * a, by omega, ?_, ?_⟩
    · rw [pow_succ]; omega
    rw [splitDigit _ _ (by decide), hc, add_comm]

private abbrev Word := ℕ → ℕ

-- The stride and the baseline are fixed before choosing the input word.
private def Enc (T m : ℕ) (g : Word → ℕ → ℕ) : Prop :=
  ∃ A : ℕ, ∃ base : ℕ → ℕ, A.Coprime 10 ∧ A < 10 ^ m ∧ ∀ u : Word, ∃ B : ℕ,
    ∀ j < T, B + A * j < 10 ^ m ∧ digitSum (B + A * j) = base j + 9 * g u j

private lemma Enc.add {T m l : ℕ} {g h : Word → ℕ → ℕ}
    (hg : Enc T m g) (hh : Enc T l h) :
    Enc T (m + l) (fun u j => g u j + h u j) := by
  obtain ⟨a, b, ha, ha', hf⟩ := hg
  obtain ⟨c, d, _, hc', hi⟩ := hh
  have hm : 0 < m := by
    by_contra! hm
    have : m = 0 := by omega
    simp [this] at ha'
    simp [ha'] at ha
  refine ⟨a + 10 ^ m * c, fun j => b j + d j, ?_, ?_, fun u => ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [pow_succ, mul_right_comm (10 ^ k), Nat.coprime_add_mul_right_left]
    exact ha
  · rw [pow_add]
    nlinarith
  obtain ⟨x, hx⟩ := hf u
  obtain ⟨y, hy⟩ := hi u
  refine ⟨x + 10 ^ m * y, fun j hj => ?_⟩
  obtain ⟨hl, he⟩ := hx j hj
  obtain ⟨hr, he'⟩ := hy j hj
  dsimp
  rw [show x + 10 ^ m * y + (a + 10 ^ m * c) * j =
    x + a * j + 10 ^ m * (y + c * j) by ring, pow_add, splitSum _ _ _ hl, he, he']
  constructor
  · nlinarith
  · ring

-- The carry into 18 increases its digit sum by one. Into 9 it decreases it by eight.
private lemma gate (T i : ℕ) (hi : i ≤ T) (p : Word → Prop) [DecidablePred p] :
    Enc T (T + 3) (fun u j => if i ≤ j ∧ p u then 1 else 0) := by
  let D := 10 ^ (T + 1)
  have hD : T < D := by unfold D; have := decLarge (T + 1); omega
  refine ⟨1, fun j => digitSum (D - i + D * 9 + j), Nat.coprime_one_left _, ?_, fun u =>
    ⟨D - i + D * (if p u then 18 else 9), fun j hj => ?_⟩⟩
  · have := decLarge (T + 3)
    omega
  dsimp only
  rw [one_mul]
  constructor
  · rw [show 10 ^ (T + 3) = D * 100 by unfold D; rw [pow_add _ (T + 1) 2]; rfl]
    split <;> omega
  by_cases hp : p u
  · rw [ite_eq_left hp]
    by_cases hij : i ≤ j
    · rw [ite_eq_left ⟨hij, hp⟩, show D - i + D * 18 + j = j - i + D * 19 by omega,
        show D - i + D * 9 + j = j - i + D * 10 by omega,
        splitSum (T + 1) _ _ (by change j - i < D; omega),
        splitSum (T + 1) _ _ (by change j - i < D; omega)]
      rw [show digitSum 19 = 10 by decide, show digitSum 10 = 1 by decide]
    rw [ite_eq_right (by simp [hij]), show D - i + D * 18 + j = D - i + j + D * 18 by omega,
      show D - i + D * 9 + j = D - i + j + D * 9 by omega,
      splitSum (T + 1) _ _ (by change D - i + j < D; omega),
      splitSum (T + 1) _ _ (by change D - i + j < D; omega)]
    rw [show digitSum 18 = digitSum 9 by decide]
    simp
  simp [hp]

private def acc (u : Word) (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => acc u j i + if i ≤ j then u i else 0

private lemma encode (T n : ℕ) (hn : 0 < n) :
    Enc T ((T + 3) * (1 + n * T)) (fun u j => acc (fun i => min (u i) n) j T) := by
  have row (i : ℕ) (hi : i ≤ T) (r : ℕ) (hr : 0 < r) :
      Enc T ((T + 3) * r) (fun u j => if i ≤ j then min (u i) r else 0) := by
    induction r, hr using Nat.le_induction with
    | base =>
      rw [Nat.succ_eq_add_one, zero_add, mul_one]
      convert gate T i hi (fun u => 0 < u i) using 1
      funext u j
      split_ifs <;> omega
    | succ r _ ih =>
      rw [mul_add, mul_one]
      convert ih.add (gate T i hi (fun u => r < u i)) using 1
      funext u j
      split_ifs <;> omega
  suffices ∀ k ≤ T, Enc T ((T + 3) * (1 + n * k))
      (fun u j => acc (fun i => min (u i) n) j k) from this T le_rfl
  intro k hk
  induction k with
  | zero =>
    simp only [mul_zero, add_zero, mul_one, acc]
    exact gate T 0 (by omega) (fun _ => False) |>.imp fun a ha => by simpa using ha
  | succ k ih =>
    rw [mul_succ n, ← add_assoc, mul_add (T + 3)]
    exact (ih (by omega)).add (row k (by omega) n hn)

private lemma acc_eq (u v : Word) (j k : ℕ) (h : ∀ i ≤ j, u i = v i) :
    acc u j k = acc v j k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [acc, acc, ih]
    by_cases hk : k ≤ j
    · rw [h k hk]
    simp [hk]

private lemma acc_change (u v : Word) (j k : ℕ) (hj : j < k)
    (h : ∀ i < j, u i = v i) :
    acc u j k + v j = acc v j k + u j := by
  induction k, hj using Nat.le_induction with
  | base =>
    have aux : ∀ l ≤ j, acc u j l = acc v j l := by
      intro l hl
      induction l with
      | zero => rfl
      | succ l ih => rw [acc, acc, ih (by omega), h l (by omega)]
    simp [acc, aux j le_rfl, add_right_comm]
  | succ k hk ih =>
    simp only [acc, ite_eq_right (show ¬ k ≤ j by omega), add_zero]
    exact ih

open Finset

-- If every colour misses some next letter, following a most frequently missed
-- letter reduces the palette by a factor of at least (b - 1) / b.
private lemma branch {α β : Type} [Fintype α] [Nonempty α] [Fintype β]
    (F : (ℕ → α) → β) (r : ℕ)
    (hr : Fintype.card β * (Fintype.card α - 1) ^ r < Fintype.card α ^ r) :
    ∃ t < r, ∃ w : ℕ → α, ∃ y : β,
      ∀ a : α, ∃ v : ℕ → α, (∀ i < t, v i = w i) ∧ v t = a ∧ F v = y := by
  classical
  by_contra! bad
  let b := Fintype.card α
  have hb : 0 < b := Fintype.card_pos
  suffices ∀ k t, t + k = r → ∀ (w : ℕ → α) (s : Finset β),
      (∀ v, (∀ i < t, v i = w i) → F v ∈ s) → b ^ k ≤ s.card * (b - 1) ^ k by
    obtain ⟨a⟩ := ‹Nonempty α›
    have h := this r 0 (by omega) (fun _ => a) univ (by simp)
    rw [card_univ] at h
    exact hr.not_ge h
  intro k
  induction k with
  | zero =>
    intro t _ w s hs
    simpa using card_pos.mpr (show s.Nonempty from ⟨F w, hs w (by simp)⟩)
  | succ k ih =>
    intro t ht w s hs
    choose miss hmiss using bad t (by omega) w
    let count := fun a => #{y ∈ s | miss y = a}
    obtain ⟨a, _, ha⟩ := exists_max_image univ count univ_nonempty
    have hcount : s.card ≤ b * count a := by
      calc
        s.card = ∑ x : α, count x := card_eq_sum_card_fiberwise (f := miss) (by intro x _; simp)
        _ ≤ ∑ _x : α, count a := sum_le_sum ha
        _ = b * count a := by simp [b]
    let w' := fun i => if i = t then a else w i
    let s' := s \ {y ∈ s | miss y = a}
    have hc : s'.card * b ≤ s.card * (b - 1) := by
      have he : s'.card + count a = s.card :=
        card_sdiff_add_card_eq_card (filter_subset _ _)
      rw [Nat.mul_sub, mul_one]
      apply Nat.le_sub_of_add_le
      nlinarith [congrArg (· * b) he]
    have h := ih (t + 1) (by omega) w' s' (by
      intro v hv
      have hpre : ∀ i < t, v i = w i := fun i hi => by
        simpa [w', hi.ne] using hv i (by omega)
      refine mem_sdiff.mpr ⟨hs v hpre, fun he => ?_⟩
      have heq := (mem_filter.mp he).2
      exact hmiss (F v) v hpre (by simpa [w', heq] using hv t (by omega)) rfl)
    rw [pow_succ, pow_succ]
    exact (Nat.mul_le_mul_right b h).trans (by
      simpa only [mul_assoc, mul_comm, mul_left_comm] using
        Nat.mul_le_mul_right ((b - 1) ^ k) hc)

private lemma twicePow (b : ℕ) (hb : 1 < b) : 2 * (b - 1) ^ b ≤ b ^ b := by
  have aux (i : ℕ) : (b - 1 + i) * (b - 1) ^ i ≤ (b - 1) * b ^ i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, pow_succ]
      apply le_trans _ (show ((b - 1) * b ^ i) * b ≤ _ from le_of_eq (mul_assoc ..))
      apply le_trans _ (Nat.mul_le_mul_right b ih)
      rw [← mul_assoc, mul_right_comm (b - 1 + i),
        mul_right_comm (b - 1 + (i + 1))]
      apply Nat.mul_le_mul_right
      nlinarith [Nat.sub_add_cancel (show 1 ≤ b by omega)]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < b - 1 by omega)
  exact le_trans (by rw [← mul_assoc]; gcongr; omega) (aux b)

private lemma digitPos (n : ℕ) (hn : 0 < n) : 0 < digitSum n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [← Nat.mod_add_div n 10, splitDigit _ _ (by omega)]
    by_cases h : n / 10 = 0
    · omega
    have := ih (n / 10) (by omega) (by omega)
    omega

private abbrev orbit (n i : ℕ) := f^[i] n

private lemma orbitStep (n i : ℕ) :
    orbit n (i + 1) = orbit n i + digitSum (orbit n i) :=
  Function.iterate_succ_apply' f i n

private lemma grows (n : ℕ) (hn : 0 < n) (i : ℕ) : n + i ≤ orbit n i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [orbitStep]
    have := digitPos (orbit n i) (by omega)
    omega

private lemma cross (n x k : ℕ) (hn : 0 < n) (hx : n < x) (hk : x < 10 ^ k) :
    ∃ i, x ≤ orbit n i ∧ orbit n i ≤ x + 9 * k := by
  have h : ∃ i, x ≤ orbit n i := ⟨x, by have := grows n hn x; omega⟩
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  generalize he : Nat.find h = j
  cases j with
  | zero => change n ≤ _; omega
  | succ j =>
    have hl : orbit n j < x := lt_of_not_ge (Nat.find_min h (by omega))
    rw [orbitStep]
    have := sumBound k _ (hl.trans hk)
    omega

-- Subtract the large fixed part of each step. When the remainder first crosses
-- a multiple of L, there is room for a full interval of small increments.
private lemma drift (u : ℕ → ℕ) (L A P N : ℕ) (hl : 0 < L)
    (hu : ∀ i < L + N, u i + L * A < u (i + 1) ∧ u (i + 1) ≤ u i + L * A + P)
    (hp : (N + 1) * P < L) :
    ∃ z ≤ L, ∃ Q : ℕ, ∃ e : ℕ → ℕ, ∀ i ≤ N,
      u (z + i) = e i + L * (Q + A * i) ∧ e i < L ∧
      (i < N → e i < e (i + 1) ∧ e (i + 1) ≤ e i + P) := by
  let q := u 0 / L + 1
  let v := fun i => L * (q + A * i)
  have hv (i : ℕ) : v (i + 1) = v i + L * A := by unfold v; ring
  have hq : u 0 < v 0 ∧ v 0 ≤ u 0 + L := by
    have := Nat.mod_add_div (u 0) L
    have := Nat.mod_lt (u 0) hl
    simp only [v, q, mul_zero, add_zero, mul_add, mul_one]
    omega
  have aux (i : ℕ) (hi : i ≤ L) : v i + i ≤ u i + L := by
    induction i with
    | zero => omega
    | succ i ih =>
      rw [hv]
      have := (hu i (by omega)).1
      specialize ih (by omega)
      omega
  have hL : v L ≤ u L := by have := aux L le_rfl; omega
  have h : ∃ i, v i ≤ u i := ⟨L, hL⟩
  let z := Nat.find h
  have hz : v z ≤ u z := Nat.find_spec h
  have hzL : z ≤ L := Nat.find_min' h hL
  have hzP : u z ≤ v z + P := by
    have hz0 : z ≠ 0 := fun he => hq.1.not_ge (he ▸ hz)
    have hprev : u (z - 1) < v (z - 1) :=
      lt_of_not_ge (Nat.find_min h (show z - 1 < z by omega))
    have hstep := (hu (z - 1) (by omega)).2
    have he := hv (z - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ z)] at hstep he
    omega
  let e := fun i => u (z + i) - v (z + i)
  have aux (i : ℕ) (hi : i ≤ N) :
      v (z + i) ≤ u (z + i) ∧ u (z + i) ≤ v (z + i) + (i + 1) * P := by
    induction i with
    | zero => simpa using And.intro hz hzP
    | succ i ih =>
      specialize ih (by omega)
      have := hu (z + i) (by omega)
      rw [← add_assoc z i 1, hv, Nat.succ_mul (i + 1)]
      omega
  refine ⟨z, hzL, q + A * z, e, fun i hi => ?_⟩
  have := aux i hi
  have hlt := (Nat.mul_le_mul_right P (Nat.succ_le_succ hi)).trans_lt hp
  change (i + 1) * P < L at hlt
  rw [show L * (q + A * z + A * i) = v (z + i) by unfold v; ring]
  unfold e
  refine ⟨by omega, by omega, fun hin => ?_⟩
  have := hu (z + i) (by omega)
  rw [← add_assoc z i 1, hv]
  omega

-- A prefix with digit sum L * A + 1 gives a nearly constant stride.
-- The next 10m digits accommodate both the initial overshoot and the drift.
private lemma window (n m A : ℕ) (hn : 0 < n) (hm : 0 < m)
    (hD : 100 * m < 10 ^ m) (hnD : n < 10 ^ m) (ha : A < 10 ^ m) :
    let D := 10 ^ m
    let L := 10 ^ (m * 3)
    ∃ k Q : ℕ, ∃ e : ℕ → ℕ, ∀ i < 2 * D,
      e i < L ∧ digitSum (Q + A * i) ≤ 90 * m ∧
      e (i + 1) ≤ e i + 100 * m ∧
      e (i + 1) = e i + 1 + digitSum (e i) + digitSum (Q + A * i) ∧
      digitSum (orbit n (k + i)) = L * A + 1 + digitSum (e i) + digitSum (Q + A * i) := by
  intro D L
  have hd : 100 * m < D := hD
  have hd' : 100 ≤ D := by omega
  have hdL : D ≤ L := Nat.pow_le_pow_right (by decide) (by omega)
  have hl : L = D ^ 3 := pow_mul 10 m 3
  have hL : 0 < L := by omega
  have hsize : (2 * D + 1) * (100 * m) < L := by
    calc
      _ ≤ 3 * D * D := Nat.mul_le_mul (by omega) hd.le
      _ < D * D * D := by gcongr; omega
      _ = L := by rw [hl]; ring
  let K := m * 10
  let X := 10 ^ K
  have hX : X = D ^ 10 := pow_mul 10 m 10
  have hDX : D ≤ X := Nat.pow_le_pow_right (by decide) (by unfold K; omega)
  obtain ⟨H, hH, hlen, hsum⟩ := sumExists (L * A)
  have hstart : n < X * H := by
    exact lt_of_lt_of_le (show n < D from hnD) (hDX.trans (Nat.le_mul_of_pos_right _ hH))
  obtain ⟨t, ht, ht'⟩ := cross n (X * H) (K + (L * A + 1)) hn hstart (by
    rw [pow_add]; exact Nat.mul_lt_mul_of_pos_left hlen (by positivity))
  have hspace : 9 * (K + (L * A + 1)) + (L + 2 * D) * (L * A + 100 * m) < X := by
    have hA : A < D := ha
    have h1 : 9 * (K + (L * A + 1)) ≤ 20 * (L * D) := by
      have := Nat.mul_le_mul_left L hA.le
      have := Nat.le_mul_of_pos_left D hL
      unfold K
      omega
    have h2 : L * A + 100 * m ≤ 2 * (L * D) := by
      have := Nat.mul_le_mul_left L hA.le
      have := Nat.le_mul_of_pos_left D hL
      omega
    calc
      _ ≤ 20 * (L * D) + 3 * L * (2 * (L * D)) :=
        Nat.add_le_add h1 (Nat.mul_le_mul (by omega) h2)
      _ = (20 + 6 * L) * (L * D) := by ring
      _ < (D * L) * (L * D) := by
        have := Nat.mul_le_mul_right L hd'
        gcongr; omega
      _ = D ^ 8 := by rw [hl]; ring
      _ ≤ X := by rw [hX]; exact Nat.pow_le_pow_right (by omega) (by decide)
  let u := fun i => orbit n (t + i) - X * H
  have hu (i : ℕ) (hi : i ≤ L + 2 * D) :
      orbit n (t + i) = u i + X * H ∧
      u i ≤ 9 * (K + (L * A + 1)) + i * (L * A + 100 * m) := by
    induction i with
    | zero => simp only [u, add_zero, zero_mul]; omega
    | succ i ih =>
      obtain ⟨he, hb⟩ := ih (by omega)
      have hx : u i < X := lt_of_le_of_lt hb (lt_of_le_of_lt
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : i ≤ L + 2 * D)) _) hspace)
      have hs := sumBound K _ hx
      have he' : orbit n (t + (i + 1)) = u i + X * H + (digitSum (u i) + (L * A + 1)) := by
        rw [← add_assoc, orbitStep, he, splitSum K _ H hx, hsum]
      have hsub : u (i + 1) = orbit n (t + (i + 1)) - X * H := rfl
      rw [Nat.succ_mul i]
      unfold K at hs hb ⊢
      omega
  have hu' (i : ℕ) (hi : i ≤ L + 2 * D) :
      orbit n (t + i) = u i + X * H ∧ u i < X := by
    obtain ⟨he, hb⟩ := hu i hi
    exact ⟨he, hb.trans_lt ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _).trans_lt hspace)⟩
  have step (i : ℕ) (hi : i < L + 2 * D) :
      u (i + 1) = u i + L * A + 1 + digitSum (u i) := by
    obtain ⟨he, hx⟩ := hu' i hi.le
    have h := (hu' (i + 1) hi).1
    rw [← add_assoc, orbitStep, he, splitSum K _ H hx, hsum] at h
    omega
  obtain ⟨z, hz, Q, e, he⟩ := drift u L A (100 * m) (2 * D) hL (by
    intro i hi
    have hs := sumBound K _ (hu' i hi.le).2
    unfold K at hs
    rw [step i hi]
    omega) hsize
  refine ⟨t + z, Q, e, fun i hi => ?_⟩
  obtain ⟨heq, hel, hb⟩ := he i hi.le
  obtain ⟨hor, hx⟩ := hu' (z + i) (by omega)
  have hdig : digitSum (u (z + i)) = digitSum (e i) + digitSum (Q + A * i) := by
    rw [heq, splitSum (m * 3) _ _ hel]
  have hs := sumBound K _ hx
  rw [hdig] at hs
  unfold K at hs
  refine ⟨hel, by omega, (hb hi).2, ?_, ?_⟩
  · have h := step (z + i) (by omega)
    rw [add_assoc z i 1, (he (i + 1) hi).1, hdig, heq,
      show L * (Q + A * (i + 1)) = L * (Q + A * i) + L * A by ring] at h
    omega
  rw [add_assoc, hor, splitSum K _ H hx, hsum, hdig]
  omega

private lemma visit (Q A D B : ℕ) (hc : A.Coprime D) (hb : B < D) :
    ∃ i < D, ∃ p, Q + A * i = B + D * p := by
  have hd : 0 < D := by omega
  let g : Fin D → Fin D := fun i => ⟨(Q + A * i.val) % D, Nat.mod_lt _ hd⟩
  have hinj : Injective g := by
    intro i j he
    have hm : Q + A * i.val ≡ Q + A * j.val [MOD D] := congrArg Fin.val he
    have he' : i.val ≡ j.val [MOD D] :=
      Nat.ModEq.cancel_left_of_coprime hc.symm (Nat.ModEq.add_left_cancel .rfl hm)
    unfold Nat.ModEq at he'
    rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at he'
    exact Fin.ext he'
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective hinj ⟨B, hb⟩
  have he : (Q + A * i.val) % D = B := congrArg Fin.val hi
  refine ⟨i.val, i.isLt, (Q + A * i.val) / D, ?_⟩
  rw [← he, Nat.mod_add_div]

-- A colour records the residue, the low digits and two digit sums, one
-- for each possible carry out of the low digits during the segment.
private abbrev Colour (s : ℕ) :=
  Fin (10 ^ s) × Fin (10 ^ s) × Fin (10 ^ s) × Fin (10 ^ s)

private def readSum {s : ℕ} (c : Colour s) (x : ℕ) : ℕ :=
  let y := c.2.1.val + x
  if y < 10 ^ s then digitSum y + c.2.2.1.val
  else digitSum (y - 10 ^ s) + c.2.2.2.val

private lemma colourExists (s m n a b p : ℕ) (hm : 0 < m)
    (hr : 200 * m < 10 ^ s) (hn : 0 < n) (hnr : n < 10 ^ s)
    (hb : b < 10 ^ (m * 3)) (hp : digitSum p ≤ 90 * m) :
    ∃ c : Colour s, a % n = c.1.val ∧ ∀ x < 10 ^ s,
      1 + digitSum (b + x) + digitSum p = readSum c x := by
  let R := 10 ^ s
  let q := b / R
  let r := b % R
  have hR : 0 < R := by unfold R; positivity
  have hq : q ≤ b := Nat.div_le_self _ _
  have hr' : r < R := Nat.mod_lt _ hR
  have hq0 := sumBound (m * 3) q (hq.trans_lt hb)
  have hq1 := sumBound (m * 3 + 1) (q + 1) (by rw [pow_succ]; omega)
  refine ⟨(⟨a % n, (Nat.mod_lt _ hn).trans hnr⟩, ⟨r, hr'⟩,
    ⟨1 + digitSum q + digitSum p, by omega⟩,
    ⟨1 + digitSum (q + 1) + digitSum p, by omega⟩), rfl, fun x hx => ?_⟩
  have he : r + R * q = b := Nat.mod_add_div b R
  simp only [readSum]
  split
  next h =>
    rw [show b + x = r + x + R * q by omega, splitSum s _ _ h]
    omega
  next h =>
    have ht : r + x - 10 ^ s < R := by omega
    rw [show b + x = r + x - 10 ^ s + R * (q + 1) by rw [mul_add, mul_one]; omega,
      splitSum s _ _ ht]
    omega

private def Segment (n T stride k : ℕ) {s : ℕ} (c : Colour s) (g d : ℕ → ℕ) : Prop :=
  orbit n k % n = c.1.val ∧ d 0 = 0 ∧ ∀ j < T,
    d (j + 1) = d j + (readSum c (d j) + g j) ∧
    digitSum (orbit n (k + j)) = stride + (readSum c (d j) + g j)

private lemma sample (n m s T A : ℕ) (hn : 0 < n) (hm : 0 < m) (hsm : s ≤ m)
    (hnr : n < 10 ^ s) (hr : (T + 1) * (200 * m) < 10 ^ s)
    (ha : A < 10 ^ m) (hc : A.Coprime 10) :
    ∀ B : ℕ, ∀ g : ℕ → ℕ, (∀ j < T, B + A * j < 10 ^ m ∧ digitSum (B + A * j) = g j) →
    ∃ c : Colour s, ∃ k d, Segment n T (10 ^ (m * 3) * A) k c g d := by
  let D := 10 ^ m
  have hrd : 10 ^ s ≤ D := Nat.pow_le_pow_right (by decide) hsm
  have hr' : 200 * m < 10 ^ s := by rw [add_mul, one_mul] at hr; omega
  have ht : T < D := by
    have := Nat.le_mul_of_pos_right (T + 1) (by omega : 0 < 200 * m)
    omega
  obtain ⟨k, Q, e, hw⟩ := window n m A hn hm (by omega) (by omega) ha
  intro B g hg
  by_cases ht0 : T = 0
  · exact ⟨(⟨n % n, (Nat.mod_lt _ hn).trans hnr⟩, ⟨0, by omega⟩,
      ⟨0, by omega⟩, ⟨0, by omega⟩), 0, fun _ => 0, rfl, rfl, by simp [ht0]⟩
  have hB : B < D := by simpa using (hg 0 (by omega)).1
  obtain ⟨i, hi, p, he⟩ := visit Q A D B (hc.pow_right m) hB
  obtain ⟨hel, hb, _⟩ := hw i (by omega)
  rw [he, splitSum m _ _ hB] at hb
  obtain ⟨c, hres, hread⟩ := colourExists s m n (orbit n (k + i)) (e i) p hm hr'
    hn hnr hel (by omega)
  let d := fun j => e (i + j) - e i
  have hd (j : ℕ) (hj : j ≤ T) : e i ≤ e (i + j) ∧ e (i + j) ≤ e i + j * (100 * m) := by
    induction j with
    | zero => simp
    | succ j ih =>
      specialize ih (by omega)
      obtain ⟨_, _, hu, hv, _⟩ := hw (i + j) (by omega)
      rw [← add_assoc, Nat.succ_mul j]
      omega
  refine ⟨c, k + i, d, hres, by simp [d], fun j hj => ?_⟩
  obtain ⟨_, _, _, hv, hx⟩ := hw (i + j) (by omega)
  have hg' : digitSum (Q + A * (i + j)) = g j + digitSum p := by
    rw [show Q + A * (i + j) = B + A * j + D * p by
      rw [mul_add, ← add_assoc, he]; ring, splitSum m _ _ (hg j hj).1, (hg j hj).2]
  have hdj := hd j hj.le
  have hlt : d j < 10 ^ s := by
    have := (Nat.mul_le_mul (by omega : j ≤ T + 1) (by omega : 100 * m ≤ 200 * m)).trans_lt hr
    unfold d
    omega
  have hs := hread (d j) hlt
  rw [show e i + d j = e (i + j) by unfold d; omega] at hs
  rw [add_assoc k i j, hx, show d (j + 1) = e (i + j + 1) - e i by
    unfold d; rw [add_assoc]]
  have : d j = e (i + j) - e i := rfl
  omega

private lemma compareSegments {n T stride k l s : ℕ} {c : Colour s}
    {g h d e : ℕ → ℕ} (hk : Segment n T stride k c g d)
    (hl : Segment n T stride l c h e) (j a : ℕ) (hj : j < T)
    (he : ∀ i < j, g i = h i) (ha : h j = g j + a) :
    orbit n (l + (j + 1)) ≡ orbit n (k + (j + 1)) + a [MOD n] := by
  have aux (i : ℕ) (hi : i ≤ j) :
      d i = e i ∧ orbit n (l + i) ≡ orbit n (k + i) [MOD n] := by
    induction i with
    | zero => exact ⟨hk.2.1.trans hl.2.1.symm, hl.1.trans hk.1.symm⟩
    | succ i ih =>
      obtain ⟨hd, ho⟩ := ih (by omega)
      obtain ⟨hd', hx⟩ := hk.2.2 i (by omega)
      obtain ⟨he', hy⟩ := hl.2.2 i (by omega)
      rw [hd, he i hi] at hd' hx
      refine ⟨hd'.trans he'.symm, ?_⟩
      rw [← add_assoc, ← add_assoc, orbitStep, orbitStep n (k + i), hx, hy]
      exact ho.add .rfl
  obtain ⟨hd, ho⟩ := aux j le_rfl
  rw [← add_assoc l, ← add_assoc k, orbitStep, orbitStep n (k + j),
    (hl.2.2 j hj).2, (hk.2.2 j hj).2, ha, hd, add_assoc (orbit n (k + j)),
    add_assoc stride, add_assoc]
  exact ho.add .rfl

private lemma orbitMod (n i : ℕ) : orbit n i ≡ n * 2 ^ i [MOD 9] := by
  induction i with
  | zero => rw [pow_zero, mul_one]; exact .rfl
  | succ i ih =>
    have h : orbit n i ≡ digitSum (orbit n i) [MOD 9] :=
      Nat.modEq_digits_sum 9 10 (by decide) _
    rw [orbitStep, pow_succ, ← mul_assoc, mul_two]
    exact ih.add (h.symm.trans ih)

-- At one of the next six steps we recover n modulo nine. An adjustment
-- between zero and 9 * n in multiples of nine can then force divisibility.
private lemma adjustment (n k t : ℕ) (hn : 0 < n) :
    ∃ j, 6 * t ≤ j ∧ j < 6 * (t + 1) ∧
      ∃ a ≤ n, n ∣ orbit n (k + (j + 1)) + 9 * a := by
  let j := 6 * t + (5 - k % 6)
  let z := k / 6 + t + 1
  have he : k + (j + 1) = 6 * z := by unfold j z; omega
  refine ⟨j, by unfold j; omega, by unfold j; omega, ?_⟩
  rw [he]
  have hpow : 2 ^ (6 * z) ≡ 1 [MOD 9] := by
    rw [pow_mul]
    simpa only [one_pow] using (show 2 ^ 6 ≡ 1 [MOD 9] by decide).pow z
  have h : n ≡ orbit n (6 * z) [MOD 9] := by
    simpa only [mul_one] using ((orbitMod n (6 * z)).trans (hpow.mul_left n)).symm
  have hle : n ≤ orbit n (6 * z) := (Nat.le_add_right _ _).trans (grows n hn _)
  obtain ⟨w, hw⟩ := (Nat.modEq_iff_dvd' hle).mp h
  refine ⟨n - w % n, by omega, 1 + 9 * (w / n + 1), ?_⟩
  have := Nat.mod_add_div w n
  have := Nat.mod_lt w hn
  rw [show n * (1 + 9 * (w / n + 1)) = n + 9 * (n * (w / n)) + 9 * n by ring]
  omega

private abbrev Letter (n : ℕ) := Fin 6 → Fin (n + 1)

private def expand {n : ℕ} (v : ℕ → Letter n) : Word :=
  fun i => (v (i / 6) ⟨i % 6, by omega⟩).val

private def signal (T : ℕ) (base : ℕ → ℕ) (u : Word) (j : ℕ) :=
  base j + 9 * acc u j T

private lemma findMultiple (n r s : ℕ) (hn : 0 < n)
    (hm : Fintype.card (Colour s) * (Fintype.card (Letter n) - 1) ^ r <
      Fintype.card (Letter n) ^ r)
    (stride : ℕ) (base : ℕ → ℕ)
    (hs : ∀ v : ℕ → Letter n, ∃ c : Colour s, ∃ k d,
      Segment n (6 * r) stride k c (signal (6 * r) base (expand v)) d) :
    ∃ i, n ∣ orbit n (i + 1) := by
  choose F K d h using hs
  obtain ⟨t, ht, w, y, hy⟩ := branch F r hm
  obtain ⟨u, hu, hu0, huy⟩ := hy (fun _ => 0)
  obtain ⟨j, hj, hj', a, ha, had⟩ := adjustment n (K u) t hn
  let letter : Letter n := fun i => if i.val = j % 6 then ⟨a, by omega⟩ else 0
  obtain ⟨v, hv, hva, hvy⟩ := hy letter
  have hpre (i : ℕ) (hi : i < j) : expand u i = expand v i := by
    unfold expand
    by_cases hi' : i / 6 < t
    · rw [hu _ hi', hv _ hi']
    rw [show i / 6 = t by omega, hu0, hva]
    simp [letter, show i % 6 ≠ j % 6 by omega]
  have hju : expand u j = 0 := by
    unfold expand
    rw [show j / 6 = t by omega, hu0]
    rfl
  have hjv : expand v j = a := by
    unfold expand
    rw [show j / 6 = t by omega, hva]
    simp [letter]
  have hsig : signal (6 * r) base (expand v) j = signal (6 * r) base (expand u) j + 9 * a := by
    have he := acc_change (expand u) (expand v) j (6 * r) (by omega) hpre
    rw [hju, hjv] at he
    unfold signal
    omega
  have hseg := h v
  rw [hvy, ← huy] at hseg
  have he := compareSegments (h u) hseg j (9 * a) (by omega) (by
    intro i hi
    unfold signal
    rw [acc_eq (expand u) (expand v) i (6 * r) (fun l hl => hpre l (by omega))]) hsig
  refine ⟨K v + j, ?_⟩
  rw [add_assoc]
  exact (he.dvd_iff dvd_rfl).mpr had

-- The branching bound grows exponentially with the number of groups of
-- six steps. The digit sums and the accumulated drift grow only polynomially.
private lemma palette (n s : ℕ) (hn : 0 < n) (hs : 0 < s) :
    let b := Fintype.card (Letter n)
    let r := b * (16 * s)
    Fintype.card (Colour s) * (b - 1) ^ r < b ^ r := by
  intro b r
  have hb : 1 < b := by
    have hi : Injective (fun x : Fin (n + 1) => (fun _ : Fin 6 => x)) :=
      fun _ _ he => congrFun he 0
    have h := Fintype.card_le_of_injective _ hi
    rw [Fintype.card_fin] at h
    exact lt_of_lt_of_le (by omega) h
  have hcard : Fintype.card (Colour s) < 2 ^ (16 * s) := by
    simp only [Colour, Fintype.card_prod, Fintype.card_fin]
    rw [show 10 ^ s * (10 ^ s * (10 ^ s * 10 ^ s)) = (10 ^ 4) ^ s by
      rw [← pow_mul, mul_comm 4 s, pow_mul]; ring, pow_mul 2]
    exact Nat.pow_lt_pow_left (by decide) hs.ne'
  calc
    _ < 2 ^ (16 * s) * (b - 1) ^ r :=
      Nat.mul_lt_mul_of_pos_right hcard (pow_pos (by omega) _)
    _ ≤ b ^ r := by
      unfold r
      rw [pow_mul (b - 1), pow_mul b, ← mul_pow]
      exact Nat.pow_le_pow_left (twicePow b hb) _

private lemma squareBound (w : ℕ) : w * w < 10 ^ w := by
  induction w with
  | zero => decide
  | succ w ih =>
    rw [pow_succ]
    nlinarith [decLarge w]

private lemma parameters (n : ℕ) (hn : 0 < n) :
    ∃ r s : ℕ, let T := 6 * r
               let m := (T + 3) * (1 + n * T)
               0 < m ∧ s ≤ m ∧ n < 10 ^ s ∧ (T + 1) * (200 * m) < 10 ^ s ∧
               Fintype.card (Colour s) * (Fintype.card (Letter n) - 1) ^ r <
                 Fintype.card (Letter n) ^ r := by
  let b := Fintype.card (Letter n)
  let w := 384 * b + n + 201
  let s := w * 4
  let r := b * (16 * s)
  have hb : 0 < b := Fintype.card_pos
  have hw' : 200 ≤ w := by unfold w; omega
  have hs : 0 < s := by unfold s; omega
  refine ⟨r, s, ?_⟩
  intro T m
  have ht : T = 384 * b * w := by unfold T r s; ring
  have ht' : T + 3 ≤ w * w := by
    have := Nat.mul_le_mul_right w (by omega : 384 * b + 1 ≤ w)
    rw [add_mul, one_mul] at this
    omega
  have hm : m ≤ (w * w) * (w * (w * w)) := by
    unfold m
    apply Nat.mul_le_mul ht'
    calc
      _ ≤ (n + 1) * (T + 3) := by nlinarith
      _ ≤ _ := Nat.mul_le_mul (by omega) ht'
  have hsm : s ≤ m := by
    have hst : s ≤ T := by
      exact le_trans (Nat.le_mul_of_pos_left s (by decide : 0 < 16))
        ((Nat.le_mul_of_pos_left _ hb).trans (Nat.le_mul_of_pos_left r (by decide : 0 < 6)))
    exact le_trans (by omega : s ≤ T + 3) (Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨by omega, hsm, ?_, ?_, palette n s hn hs⟩
  · have := decLarge s
    unfold s at *
    omega
  calc
    _ ≤ (w * w) * (w * ((w * w) * (w * (w * w)))) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul hw' hm)
    _ = (w * w) ^ 4 := by ring
    _ < (10 ^ w) ^ 4 := Nat.pow_lt_pow_left (squareBound w) (by decide)
    _ = 10 ^ s := (pow_mul 10 w 4).symm

private lemma multiple (n : ℕ) (hn : 0 < n) : ∃ i, n ∣ orbit n (i + 1) := by
  obtain ⟨r, s, hm, hsm, hnr, hr, hcard⟩ := parameters n hn
  let T := 6 * r
  let m := (T + 3) * (1 + n * T)
  obtain ⟨A, base, hc, ha, h⟩ := encode T n hn
  refine findMultiple n r s hn hcard (10 ^ (m * 3) * A) base (fun v => ?_)
  obtain ⟨B, hB⟩ := h (expand v)
  apply sample n m s T A hn hm hsm hnr hr ha hc B
  have hmin : (fun i => min (expand v i) n) = expand v := by
    funext i
    apply min_eq_left
    exact Nat.le_of_lt_succ (v (i / 6) ⟨i % 6, by omega⟩).isLt
  dsimp only at hB
  rw [hmin] at hB
  exact hB

/-- The conjecture of OEIS A100800 ("No term is zero."): for every n > 0 some iterate f^[j] n with j
≥ 1 is divisible by n, that is, firstDigitSumMultiple n ≠ 0.

Moved from `OpenConjectures/NumberTheory/OeisA100800`. -/
public theorem digitSumMultipleExists_holds : digitSumMultipleExists
    := by
  intro n hn
  have hp := Nat.pos_of_ne_zero hn
  unfold firstDigitSumMultiple
  dsimp only
  split
  next h =>
    have hg := grows n hp (Nat.find h + 1)
    exact ne_of_gt (lt_of_lt_of_le (by omega : 0 < n + (Nat.find h + 1)) hg)
  next h => exact (h (multiple n hp)).elim

end MathlibExt.NumberTheory.OeisA100800Wanted
