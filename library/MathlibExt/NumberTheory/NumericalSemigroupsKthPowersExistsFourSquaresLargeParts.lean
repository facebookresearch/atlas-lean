/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumericalSemigroupsKthPowers
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.FrobeniusNumber
public import MathlibExt.NumberTheory.NumericalSemigroupsKthPowersEmbeddingDimensionSquaresIsBigO
public import MathlibExt.NumberTheory.NumericalSemigroupsKthPowersFrobeniusNumberPowersIsBigO
import MathlibExt.NumberTheory.QuadraticForms.LegendreThreeSquare
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Four squares with large nonzero parts

`MetaMathlibExt.exists_four_squares_large_parts` gives a uniform lower bound on the
nonzero coordinates of a representation by four squares.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

private def Large (n : ℕ) (x : ℤ) : Prop :=
  x = 0 ∨ Real.sqrt n / 512 ≤ x

private def Represented (n : ℕ) : Prop :=
  ∃ f : Fin 4 → ℤ, (n : ℤ) = ∑ i, f i ^ 2 ∧ ∀ i, Large n (f i)

private lemma assemble {n : ℕ} {x y z w : ℤ}
    (he : (n : ℤ) = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2)
    (hx : Large n x) (hy : Large n y) (hz : Large n z) (hw : Large n w) :
    Represented n := by
  refine ⟨![x, y, z, w], by simpa [Fin.sum_univ_succ, add_assoc] using he, ?_⟩
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz
  · exact hw

private lemma large_of_bound {n : ℕ} {t x : ℤ} (ht : 0 ≤ t)
    (hn : (n : ℤ) ≤ t ^ 2) (hx : t ≤ 512 * x) : Large n x := by
  right
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 512)).mpr
  rw [mul_comm]
  exact (Real.sqrt_le_iff.mpr ⟨by exact_mod_cast ht, by exact_mod_cast hn⟩ :
    Real.sqrt n ≤ (t : ℝ)).trans (by exact_mod_cast hx)

private lemma small {n : ℕ} (hn : n ≤ 512 ^ 2) : Represented n := by
  obtain ⟨x, y, z, w, he⟩ := Nat.sum_four_squares n
  have h (a : ℕ) : Large n a := by
    by_cases ha : a = 0
    · exact Or.inl (by simp [ha])
    exact large_of_bound (t := 512) (by norm_num) (by exact_mod_cast hn) (by omega)
  exact assemble (by exact_mod_cast he.symm) (h x) (h y) (h z) (h w)

private lemma scale {n : ℕ} (h : Represented n) : Represented (4 * n) := by
  obtain ⟨f, he, hf⟩ := h
  refine ⟨fun i => 2 * f i, ?_, ?_⟩
  · push_cast
    rw [he, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  intro i
  rcases hf i with hi | hi
  · exact Or.inl (by simp [hi])
  right
  push_cast
  rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  linarith

-- A Hadamard transform distributes the dominant coordinate among all four parts.
private lemma transform {n : ℕ} {a b c d k : ℤ}
    (he : k ^ 2 * n = 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2))
    (hn : (n : ℤ) ≤ (a + 2) ^ 2) (ha : 400 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : 6 * b ≤ a) (ht : 6 * c ≤ a)
    (hd : -a ≤ 6 * d ∧ 6 * d ≤ a) (hk : 0 < k ∧ k ≤ 4)
    (hx : k ∣ a + b + c + d) (hy : k ∣ a + b - c - d)
    (hz : k ∣ a - b + c - d) (hw : k ∣ a - b - c + d) : Represented n := by
  obtain ⟨x, hx⟩ := hx
  obtain ⟨y, hy⟩ := hy
  obtain ⟨z, hz⟩ := hz
  obtain ⟨w, hw⟩ := hw
  have bound (u : ℤ) (hu : a ≤ 2 * (k * u)) : Large n u := by
    apply large_of_bound (by omega : 0 ≤ a + 2) hn
    have hp : 0 ≤ u := by
      by_contra! h
      linarith [mul_nonpos_of_nonneg_of_nonpos hk.1.le h.le]
    linarith [mul_le_mul_of_nonneg_right hk.2 hp]
  refine assemble (x := x) (y := y) (z := z) (w := w) ?_
    (bound x (by omega)) (bound y (by omega)) (bound z (by omega)) (bound w (by omega))
  apply mul_left_cancel₀ (pow_ne_zero 2 hk.1.ne')
  rw [mul_add, mul_add, mul_add, he, ← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow,
    ← hx, ← hy, ← hz, ← hw]
  ring

private lemma square_parity (x : ℕ) :
    (x % 2 = 0 ∧ x ^ 2 % 4 = 0) ∨ (x % 2 = 1 ∧ x ^ 2 % 8 = 1) := by
  rw [Nat.pow_mod x 2 4, Nat.pow_mod x 2 8]
  have h : x % 4 = x % 8 % 4 := by omega
  have h' : x % 2 = x % 8 % 2 := by omega
  rw [h, h']
  have hl := Nat.mod_lt x (by decide : 0 < 8)
  generalize x % 8 = r at *
  interval_cases r <;> decide

private lemma remainder {m : ℕ} (hm : m % 4 = 2 ∨ m % 8 = 3) :
    ∃ b c d : ℕ, b ^ 2 + c ^ 2 + d ^ 2 = m := by
  apply Nat.exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven
  rintro ⟨e, t, rfl⟩
  cases e with
  | zero => simp only [pow_zero, one_mul] at hm; omega
  | succ e => rw [pow_succ', mul_assoc] at hm; omega

private lemma component_bound {a b : ℕ} (ha : 400 ≤ a)
    (hb : b ^ 2 ≤ 4 * a + 4) : 6 * b ≤ a := by
  nlinarith [Nat.mul_le_mul_right a ha]

private lemma choose_sign {a b c d : ℤ} (ha : a % 2 = 1) (hb : b % 2 = 1)
    (hc : c % 2 = 1) (hd : d % 2 = 1) :
    ∃ e : ℤ, (e = d ∨ e = -d) ∧ 4 ∣ a + b + c + e ∧ 4 ∣ a + b - c - e ∧
      4 ∣ a - b + c - e ∧ 4 ∣ a - b - c + e := by
  by_cases h : 4 ∣ a + b + c + d
  · exact ⟨d, Or.inl rfl, h, by omega, by omega, by omega⟩
  exact ⟨-d, Or.inr rfl, by omega, by omega, by omega, by omega⟩

-- For odd n work with 4n so that all four coordinates are odd. For n ≡ 2 (mod 4)
-- the ordinary transform with denominator two already gives integers.
private lemma dominant {n m a : ℕ}
    (hm : (m = n ∧ n % 4 = 2 ∧ a % 2 = 0) ∨ (m = 4 * n ∧ n % 2 = 1 ∧ a % 2 = 1))
    (ha : 400 ≤ a) (hl : a ^ 2 ≤ m) (hu : m ≤ (a + 2) ^ 2) : Represented n := by
  have hr : (m - a ^ 2) % 4 = 2 ∨ (m - a ^ 2) % 8 = 3 := by
    have := square_parity a
    omega
  obtain ⟨b, c, d, h⟩ := remainder hr
  have he : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = m := by omega
  have hsmall : b ^ 2 + c ^ 2 + d ^ 2 ≤ 4 * a + 4 := by nlinarith
  have hb := component_bound (b := b) ha (by omega)
  have hc := component_bound (b := c) ha (by omega)
  have hd := component_bound (b := d) ha (by omega)
  have hn : (n : ℤ) ≤ ((a : ℤ) + 2) ^ 2 := by
    exact_mod_cast (show n ≤ (a + 2) ^ 2 by omega)
  have he' : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 + (d : ℤ) ^ 2 = m := by
    exact_mod_cast he
  have pb := square_parity b
  have pc := square_parity c
  have pd := square_parity d
  rcases hm with ⟨rfl, hn', pa⟩ | ⟨rfl, hn', pa⟩
  · have hr' : (b ^ 2 + c ^ 2 + d ^ 2) % 4 = 2 := by
      have := square_parity a
      omega
    have par : (b + c + d) % 2 = 0 := by omega
    refine transform (b := b) (c := c) (d := d) (k := 2) ?_ hn (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) ?_ ?_ ?_ ?_
    · linarith
    all_goals omega
  · have hr' : (b ^ 2 + c ^ 2 + d ^ 2) % 8 = 3 := by
      have := square_parity a
      omega
    obtain ⟨e, heq, hx, hy, hz, hw⟩ := choose_sign (a := a) (b := b) (c := c) (d := d)
      (by omega) (by omega) (by omega) (by omega)
    refine transform ?_ hn (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by decide) hx hy hz hw
    push_cast at he'
    rcases heq with rfl | rfl <;> nlinarith

private lemma represented (n : ℕ) : Represented n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hs : n ≤ 512 ^ 2
    · exact small hs
    by_cases h4 : n % 4 = 0
    · rw [show n = 4 * (n / 4) by omega]
      exact scale (ih _ (by omega))
    let m := if n % 4 = 2 then n else 4 * n
    have hm : (m = n ∧ n % 4 = 2) ∨ (m = 4 * n ∧ n % 2 = 1) := by
      unfold m
      split <;> omega
    have ht : 512 ≤ m.sqrt := Nat.le_sqrt'.mpr (by omega)
    let a := m.sqrt - (m.sqrt + n) % 2
    have ha : a ≤ m.sqrt := Nat.sub_le _ _
    have hb : m.sqrt + 1 ≤ a + 2 := by unfold a; omega
    refine dominant (m := m) (a := a) (by unfold a; omega) (by omega) ?_ ?_
    · exact (Nat.pow_le_pow_left ha 2).trans (Nat.sqrt_le' m)
    · exact (Nat.lt_succ_sqrt' m).le.trans (Nat.pow_le_pow_left hb 2)

end Helpers

/-- **Four squares with large nonzero parts.** There is a real constant $C > 0$ such that every
positive integer $n$ can be written as $n = a_1^2 + a_2^2 + a_3^2 + a_4^2$ with integers
$a_1, a_2, a_3, a_4$, each of which is either $0$ or at least $\sqrt{n} / C$.

Source: Fabián Arias, Jerson Borja and Jaider Terán, *A Note on Numerical Semigroups Generated
by k-th Powers*, INTEGERS 25 (2025), Article A11, Lemma 2, quoting A. Moscariello
(`integers-2025-A11-lem-2`). -/
public theorem exists_four_squares_large_parts :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∃ a : Fin 4 → ℤ,
      (n : ℤ) = ∑ i, a i ^ 2 ∧ ∀ i, a i = 0 ∨ Real.sqrt n / C ≤ a i
    := by
  exact ⟨512, by norm_num, fun n _ => represented n⟩

end

end MetaMathlibExt
