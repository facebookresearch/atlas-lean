/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.TopologicalChordDiagrams
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Integrality of the Li–Reidys coefficients

We clear the denominator in two ways. Multiplication by `4 ^ g` leaves a Catalan number
multiplied by an integer (the recurrence for odd-cycle permutations). At the prime two,
expand a power of the series with coefficients `1 / (2i + 1)` for `i > 0`: the coefficients
have odd denominators, and the power of two in the normalization absorbs that of a factorial.

Source: T. J. X. Li and C. M. Reidys, *A combinatorial interpretation of the κ⋆ coefficients*,
arXiv:1406.3162v2 (2014), Lemma 6, Proposition 6 and Theorem 3. The denominator argument below
uses the recurrences rather than the bijections with maps.
-/

namespace WantedExt.Combinatorics.Enumerative.TopologicalChordDiagramsWanted

open MetaMathlibExt.HarerZagier PowerSeries

private lemma catalan_step (n : ℕ) : ((n : ℚ) + 2) * catalan (n + 1) =
    2 * (2 * (n : ℚ) + 1) * catalan n := by
  have h := Nat.succ_mul_centralBinom_succ n
  rw [← succ_mul_catalan_eq_centralBinom, ← succ_mul_catalan_eq_centralBinom] at h
  have h' : (n + 1) * ((n + 1 + 1) * catalan (n + 1)) =
      (n + 1) * (2 * (2 * n + 1) * catalan n) := by rw [h]; ring
  exact_mod_cast Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) h'

private lemma kappa_step (g m : ℕ) : ((m : ℚ) + 4) * kappa (g + 2) (m + 3) =
    ((m : ℚ) + 2) * (2 * m + 5) * (2 * m + 3) * kappa (g + 1) (m + 1) +
      2 * (2 * m + 5) * (2 * m + 3) * (2 * m + 1) * kappa (g + 1) m := by
  rw [kappa]; simp only [show 2 ≤ m + 3 by omega, show 3 ≤ m + 3 by omega, ite_true,
    show m + 3 - 2 = m + 1 by omega, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_ofNat]
  field_simp; ring

-- The same two steps, after rescaling, both have the integer multiplier n(n−1).
private lemma cleared : ∀ g n : ℕ, ∃ a : ℕ,
    (4 : ℚ) ^ g * kappa g n = (catalan n : ℚ) * a
  | 0, n => ⟨0, by simp [kappa]⟩
  | 1, n => by
    by_cases hn : n = 2
    · subst n; exact ⟨2, by norm_num [kappa, catalan_succ, Fin.sum_univ_two, Fin.sum_univ_one]⟩
    · exact ⟨0, by simp [kappa, hn]⟩
  | g + 2, n => by
    by_cases small : n < 3
    · exact ⟨0, by rw [kappa_eq_zero_of_lt (by omega : n < 2 * (g + 2))]; simp⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 3 ≤ n)
    rw [Nat.add_comm 3 m]
    obtain ⟨a, ha⟩ := cleared (g + 1) (m + 1)
    obtain ⟨b, hb⟩ := cleared (g + 1) m
    refine ⟨(m + 3) * (m + 2) * (a + b), ?_⟩
    have c₁ := catalan_step m
    have c₂ := catalan_step (m + 1)
    have c₃ := catalan_step (m + 2)
    push_cast at c₁ c₂ c₃ ⊢
    have h₁ : ((m : ℚ) + 4) * (m + 3) * (m + 2) * catalan (m + 3) =
        4 * (m + 2) * (2 * m + 5) * (2 * m + 3) * catalan (m + 1) := by
      linear_combination (m + 3 : ℚ) * (m + 2) * c₃ + 2 * (2 * m + 5) * (m + 2) * c₂
    have h₂ : ((m : ℚ) + 4) * (m + 3) * (m + 2) * catalan (m + 3) =
        8 * (2 * m + 5) * (2 * m + 3) * (2 * m + 1) * catalan m := by
      linear_combination h₁ + 4 * (2 * m + 5 : ℚ) * (2 * m + 3) * c₁
    apply mul_left_cancel₀ (show (m : ℚ) + 4 ≠ 0 by positivity)
    rw [show g + 2 = (g + 1) + 1 by omega, pow_succ]
    linear_combination 4 * (4 : ℚ) ^ (g + 1) * kappa_step g m +
      4 * (m + 2 : ℚ) * (2 * m + 5) * (2 * m + 3) * ha +
      8 * (2 * m + 5 : ℚ) * (2 * m + 3) * (2 * m + 1) * hb - (a : ℚ) * h₁ - (b : ℚ) * h₂

-- The coefficient in degree i marks a cycle of length 2i+1, excluding fixed points.
private noncomputable def cycles : ℚ⟦X⟧ := mk fun i =>
  if i = 0 then 0 else (2 * (i : ℚ) + 1)⁻¹

private noncomputable def weighted (t : ℕ) (F : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  C 2 * (X * derivative F) + C (t : ℚ) * F

private lemma weighted_coeff (t i : ℕ) (F : ℚ⟦X⟧) :
    coeff i (weighted t F) = (2 * (i : ℚ) + t) * coeff i F := by
  cases i with
  | zero => simp [weighted]
  | succ i =>
    rw [weighted, map_add, coeff_C_mul, coeff_C_mul, coeff_succ_X_mul, coeff_derivative]
    push_cast; ring

private lemma cycle_identity : (1 - X) * weighted 1 cycles = X := by
  ext i
  rw [sub_mul, one_mul, map_sub]
  cases i with
  | zero => simp [weighted_coeff, cycles]
  | succ i =>
    rw [coeff_succ_X_mul, weighted_coeff, weighted_coeff]
    cases i with
    | zero => norm_num [cycles, coeff_X]
    | succ i => simp [cycles, coeff_X]; field_simp; ring

private noncomputable abbrev H (g t : ℕ) := coeff g (cycles ^ t)

-- Apply the product rule to mark one of the cycles; extracting the next coefficient
-- gives the same two predecessor indices as in the defining recursion.
private lemma marked_step (g t : ℕ) :
    (2 * ((g : ℚ) + 1) + (t + 1)) * H (g + 1) (t + 1) =
      (2 * (g : ℚ) + (t + 1)) * H g (t + 1) + (t + 1) * H g t := by
  have h : (1 - X) * weighted (t + 1) (cycles ^ (t + 1)) =
      C ((t : ℚ) + 1) * (X * cycles ^ t) := by
    calc
      _ = C ((t : ℚ) + 1) * cycles ^ t * ((1 - X) * weighted 1 cycles) := by
        unfold weighted
        rw [derivative_pow, Nat.add_sub_cancel, pow_succ]
        simp only [Nat.cast_succ, map_add, map_one, map_natCast]; ring
      _ = _ := by rw [cycle_identity]; ring
  have hc := congrArg (coeff (R := ℚ) (g + 1)) h
  rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul, coeff_C_mul, coeff_succ_X_mul,
    weighted_coeff, weighted_coeff] at hc
  push_cast at hc
  exact sub_eq_iff_eq_add'.mp hc

private lemma H_zero (t : ℕ) : H 0 (t + 1) = 0 := by
  have z : constantCoeff cycles = 0 := by rw [← coeff_zero_eq_constantCoeff]; simp [cycles]
  rw [H, coeff_zero_eq_constantCoeff, map_pow, z, zero_pow (Nat.succ_ne_zero _)]

private lemma H_one (t : ℕ) : H 1 (t + 1) = if t = 0 then 1 / 3 else 0 := by
  cases t with
  | zero => norm_num [H, cycles]
  | succ t =>
    have h := marked_step 0 (t + 1)
    rw [H_zero, H_zero, mul_zero, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (by positivity)

-- Keep the odd factors in the normalization separate from the factorial.
private def oddProd : ℕ → ℕ
  | 0 => 1
  | n + 1 => (2 * n + 1) * oddProd n

private def scale (t : ℕ) : ℚ := 2 ^ t / ((t + 1).factorial : ℕ)

private lemma scale_step (t : ℕ) : ((t : ℚ) + 2) * scale (t + 1) = 2 * scale t := by
  simp only [scale, Nat.factorial_succ (t + 1), Nat.cast_mul, Nat.cast_succ, pow_succ]
  field_simp; ring

-- The comparison is with column t+1 and size 2g+t. This reindexing avoids
-- introducing a fictitious coefficient of genus zero into the initial row.
private lemma marked_formula : ∀ (g t : ℕ), kappa (g + 1) (2 * (g + 1) + t) =
    (oddProd (2 * (g + 1) + t) : ℚ) * scale t * H (g + 1) (t + 1)
  | 0, t => by
    cases t with
    | zero => norm_num [kappa, oddProd, scale, H_one]
    | succ t => rw [H_one]; simp [kappa]
  | g + 1, t => by
    let m := 2 * g + 1 + t
    have e : 2 * (g + 1 + 1) + t = m + 3 := by dsimp [m]; omega
    have e₁ : m + 1 = 2 * (g + 1) + t := by dsimp [m]; omega
    have h₁ := marked_formula g t
    rw [← e₁] at h₁
    have h := kappa_step g m
    rw [h₁] at h
    have hH := marked_step (g + 1) t
    have sz : (m : ℚ) = 2 * g + 1 + t := by simp [m]
    push_cast at hH
    have hd₁ : (oddProd (m + 3) : ℚ) =
        (2 * m + 5 : ℚ) * (2 * m + 3) * oddProd (m + 1) := by
      simp only [oddProd, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]; ring
    have hd₂ : (oddProd (m + 1) : ℚ) = (2 * m + 1 : ℚ) * oddProd m := by simp [oddProd]
    rw [e]; apply mul_left_cancel₀ (show (m : ℚ) + 4 ≠ 0 by positivity)
    rw [h, hd₁, hd₂]
    have bridge : 2 * kappa (g + 1) m =
        (oddProd m : ℚ) * scale t * ((t : ℚ) + 1) * H (g + 1) t := by
      cases t with
      | zero =>
        rw [kappa_eq_zero_of_lt (by dsimp [m]; omega : m < 2 * (g + 1))]
        simp [H, coeff_one]
      | succ t =>
        have em : m = 2 * (g + 1) + t := by dsimp [m]; omega
        have ih := marked_formula g t
        rw [← em] at ih
        rw [ih]; push_cast
        linear_combination -(oddProd m : ℚ) * H (g + 1) (t + 1) * scale_step t
    rw [show 2 * ((g : ℚ) + 1 + 1) + (t + 1) = m + 4 by rw [sz]; ring,
        show 2 * ((g : ℚ) + 1) + (t + 1) = m + 2 by rw [sz]; ring] at hH
    linear_combination -(2 * m + 5 : ℚ) * (2 * m + 3) * (2 * m + 1) *
      oddProd m * scale t * hH + (2 * m + 5 : ℚ) * (2 * m + 3) * (2 * m + 1) * bridge

private lemma quotient_den (a d : ℕ) : ((a : ℚ) / d).den ∣ d := by
  exact_mod_cast (show (((a : ℚ) / d).den : ℤ) ∣ (d : ℤ) by
    simpa only [Rat.divInt_eq_div, Int.cast_natCast] using Rat.den_dvd (a : ℤ) (d : ℤ))

private lemma odd_mul {a b : ℚ} (ha : Odd a.den) (hb : Odd b.den) : Odd (a * b).den :=
  (ha.mul hb).of_dvd_nat (Rat.mul_den_dvd a b)

private lemma odd_sum {ι : Type*} (F : Finset ι) (f : ι → ℚ) (hf : ∀ i, Odd (f i).den) :
    Odd (∑ i ∈ F, f i).den := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert i F hi ih =>
    rw [Finset.sum_insert hi]; exact ((hf i).mul ih).of_dvd_nat (Rat.add_den_dvd ..)

-- In (t+1)! the multiplicity of two is at most t, so 2ᵗ cancels its entire even part.
private lemma scale_odd (t : ℕ) : Odd (scale t).den := by
  let v := multiplicity 2 (t + 1).factorial
  let d := (t + 1).factorial.divMaxPow 2
  have hv : v ≤ t := Nat.le_of_lt_succ (multiplicity_factorial_lt_of_ne_zero 2 (Nat.succ_ne_zero t))
  have hd : Odd d := Nat.not_even_iff_odd.mp fun ev =>
    Nat.not_dvd_divMaxPow (by decide : 1 < 2) (Nat.factorial_ne_zero _) (even_iff_two_dvd.mp ev)
  have fac : 2 ^ v * d = (t + 1).factorial := Nat.pow_multiplicity_mul_divMaxPow ..
  have e : scale t = (((2 ^ (t - v) : ℕ) : ℚ) / d) := by
    rw [scale, ← fac, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
      show (2 : ℚ) ^ t = 2 ^ (t - v) * 2 ^ v by rw [← pow_add, Nat.sub_add_cancel hv]]
    field_simp
  rw [e]; exact hd.of_dvd_nat (quotient_den ..)

private lemma marked_odd (g t : ℕ) : Odd (H g t).den := by
  induction t generalizing g with
  | zero => simp [H, coeff_one]; split <;> simp
  | succ t ih =>
    rw [H, pow_succ, coeff_mul]
    apply odd_sum; intro p
    apply odd_mul (ih p.1)
    rw [cycles, coeff_mk]; split_ifs with h
    · simp
    · have : 0 < 2 * p.2 + 1 := by omega
      have eq : (2 * (p.2 : ℚ) + 1) = ((2 * p.2 + 1 : ℕ) : ℚ) := by push_cast; ring
      rw [eq, Rat.inv_natCast_den_of_pos this]; exact ⟨p.2, rfl⟩

private lemma kappa_odd (g n : ℕ) : Odd (kappa g n).den := by
  cases g with
  | zero => simp [kappa]
  | succ g =>
    by_cases small : n < 2 * (g + 1)
    · simp [kappa_eq_zero_of_lt small]
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt small)
    rw [marked_formula]; exact odd_mul (odd_mul (by simp) (scale_odd t)) (marked_odd ..)

/-- **The coefficients `κ_g(n)` are integers** (Li–Reidys 2016, Theorem 3): for all `g` and `n`,
`κ_g(n)` is a natural number.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 3, attributed there to T. J. X. Li and C. M. Reidys, *A
combinatorial interpretation of the `κ*_g(n)` coefficients*, arXiv:1406.3162 (2014). -/
public theorem exists_nat_kappa_eq (g n : ℕ) :
    ∃ k : ℕ, kappa g n = k := by
  obtain ⟨a, ha⟩ := cleared g n
  have q : kappa g n = ((catalan n * a : ℕ) : ℚ) / ((4 ^ g : ℕ) : ℚ) := by
    apply (eq_div_iff (by positivity)).mpr; push_cast; rw [mul_comm]; exact ha
  have dvd : (kappa g n).den ∣ 4 ^ g := q ▸ quotient_den ..
  have cop := Nat.coprime_two_right.mpr (kappa_odd g n)
  have den := ((show (kappa g n).den.Coprime 4 from cop.pow_right 2).pow_right g).eq_one_of_dvd dvd
  have num := Rat.intCast_num_of_den_eq_one den
  have nn : 0 ≤ (kappa g n).num := by exact_mod_cast num.symm ▸ kappa_nonneg g n
  exact ⟨(kappa g n).num.toNat, by rw [← Int.cast_natCast, Int.toNat_of_nonneg nn, num]⟩

end WantedExt.Combinatorics.Enumerative.TopologicalChordDiagramsWanted
