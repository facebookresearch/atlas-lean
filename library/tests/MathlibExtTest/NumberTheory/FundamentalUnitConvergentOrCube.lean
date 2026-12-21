/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FundamentalUnitConvergentOrCube
import Mathlib.Algebra.ContinuedFractions.Computation.ApproximationCorollaries
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two alternatives at period one

The least units for the radicands two and five are different from one, and their first
convergents select different alternatives of the theorem.
-/

open GenContFract MetaMathlibExt

private theorem period_one {s : ℝ} {a : ℤ} (hn : Int.fract s ≠ 0)
    (hi : (Int.fract s)⁻¹ = s + a) :
    IsLeast {l : ℕ | 0 < l ∧ ∀ k : ℕ, (GenContFract.of s).partDens.get? (k + l) =
      (GenContFract.of s).partDens.get? k} 1 := by
  have ht : Int.fract (s + a) = Int.fract s := by simp
  have h (n : ℕ) : IntFractPair.stream s (n + 1) = some (IntFractPair.of (s + a)) := by
    induction n with
    | zero =>
      have h₀ : IntFractPair.stream s 0 = some (IntFractPair.of s) := rfl
      rw [IntFractPair.stream_succ_of_some h₀ hn]
      change some (IntFractPair.of (Int.fract s)⁻¹) = _
      rw [hi]
    | succ n ih =>
      have hfr : (IntFractPair.of (s + a)).fr ≠ 0 := ht.trans_ne hn
      rw [IntFractPair.stream_succ_of_some ih hfr]
      change some (IntFractPair.of (Int.fract (s + a))⁻¹) = _
      rw [ht, hi]
  have hd (n : ℕ) : (GenContFract.of s).partDens.get? n = some ((⌊s + a⌋ : ℤ) : ℝ) :=
    partDen_eq_s_b (get?_of_eq_some_of_succ_get?_intFractPair_stream (h n))
  exact ⟨⟨by decide, fun n => (hd (n + 1)).trans (hd n).symm⟩, fun _ h => h.1⟩

private theorem near_square {d : ℕ} {a : ℤ} (h : (a : ℝ) ^ 2 + 1 = d) (ha : 1 ≤ a) :
    ⌊√(d : ℝ)⌋ = a ∧ IsLeast {l : ℕ | 0 < l ∧ ∀ k : ℕ,
      (GenContFract.of √(d : ℝ)).partDens.get? (k + l) =
        (GenContFract.of √(d : ℝ)).partDens.get? k} 1 := by
  let s := √(d : ℝ)
  have hs : s ^ 2 = d := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hlo : (a : ℝ) < s := by
    by_contra! hle
    nlinarith [mul_self_le_mul_self hs0 hle]
  have hhi : s < (a : ℝ) + 1 := by
    by_contra! hle
    nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ (a : ℝ) + 1) hle]
  have hf : ⌊s⌋ = a := Int.floor_eq_iff.mpr ⟨hlo.le, hhi⟩
  have hfr : Int.fract s = s - a := by simp [Int.fract, hf]
  refine ⟨hf, period_one (a := a) (hfr.trans_ne (sub_ne_zero.mpr hlo.ne')) ?_⟩
  rw [hfr, inv_eq_one_div, div_eq_iff (sub_ne_zero.mpr hlo.ne')]
  nlinarith

private theorem pos_coords {d : ℕ} {x y : ℤ} {u : ℝ} (hd : 0 < d) (hu : 1 < u)
    (hn : x ^ 2 - (d : ℤ) * y ^ 2 = 4 ∨ x ^ 2 - (d : ℤ) * y ^ 2 = -4)
    (he : u = (x + y * √(d : ℝ)) / 2) : 0 < x ∧ 0 < y := by
  let s := √(d : ℝ)
  let v := ((x : ℝ) - y * s) / 2
  have hs : s ^ 2 = d := Real.sq_sqrt (by positivity)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have hprod : 4 * (u * v) = (x : ℝ) ^ 2 - d * (y : ℝ) ^ 2 := by
    rw [he]; dsimp only [v, s] at *
    linear_combination -(y : ℝ) ^ 2 * hs
  have hpm : u * v = 1 ∨ u * v = -1 := by
    have h : (x : ℝ) ^ 2 - d * (y : ℝ) ^ 2 = 4 ∨
        (x : ℝ) ^ 2 - d * (y : ℝ) ^ 2 = -4 := by exact_mod_cast hn
    rcases h with h | h
    · left; linarith
    · right; linarith
  have h1 : -1 < v := by
    by_contra! hh
    have := mul_le_mul_of_nonneg_left hh (zero_lt_one.trans hu).le
    rcases hpm with h | h <;> linarith
  have h2 : v < 1 := by
    by_contra! hh
    have := mul_le_mul_of_nonneg_left hh (zero_lt_one.trans hu).le
    rcases hpm with h | h <;> linarith
  change u = (x + y * s) / 2 at he
  dsimp only [v] at h1 h2
  constructor
  · exact_mod_cast (show 0 < (x : ℝ) by linarith)
  · exact_mod_cast ((mul_pos_iff_of_pos_right hs0).mp (show 0 < (y : ℝ) * s by linarith))

private theorem eps_two : IsLeast {u : ℝ | 1 < u ∧ ∃ x y : ℤ,
    (x ^ 2 - 2 * y ^ 2 = 4 ∨ x ^ 2 - 2 * y ^ 2 = -4) ∧ u = (x + y * √2) / 2} (1 + √2) := by
  have hs := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)
  refine ⟨⟨by linarith, 2, 2, Or.inr (by decide), by ring⟩, ?_⟩
  rintro u ⟨hu, x, y, hn, he⟩
  obtain ⟨hx, hy⟩ := pos_coords (d := 2) (by decide) hu hn he
  have h4 : (x ^ 2 - 2 * y ^ 2) % 4 = 0 := by rcases hn with h | h <;> simp [h]
  rw [Int.sub_emod, Int.mul_emod, Int.sq_emod_four, Int.sq_emod_four] at h4
  norm_num at h4
  have hx' : (2 : ℝ) ≤ x := by exact_mod_cast (show 2 ≤ x by omega)
  have hy' : (2 : ℝ) ≤ y := by exact_mod_cast (show 2 ≤ y by omega)
  linarith [mul_le_mul_of_nonneg_right hy' (Real.sqrt_nonneg 2)]

private theorem eps_five : IsLeast {u : ℝ | 1 < u ∧ ∃ x y : ℤ,
    (x ^ 2 - 5 * y ^ 2 = 4 ∨ x ^ 2 - 5 * y ^ 2 = -4) ∧ u = (x + y * √5) / 2} ((1 + √5) / 2) := by
  have h : 1 < √(5 : ℝ) := by
    by_contra! h
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5),
      mul_self_le_mul_self (Real.sqrt_nonneg 5) h]
  refine ⟨⟨by linarith, 1, 1, Or.inr (by decide), by norm_num⟩, ?_⟩
  rintro u ⟨hu, x, y, hn, he⟩
  obtain ⟨hx, hy⟩ := pos_coords (d := 5) (by decide) hu hn he
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have hy' : (1 : ℝ) ≤ y := by exact_mod_cast (show 1 ≤ y by omega)
  linarith [mul_le_mul_of_nonneg_right hy' (Real.sqrt_nonneg 5)]

example : (GenContFract.of √(2 : ℝ)).nums 0 + (GenContFract.of √(2 : ℝ)).dens 0 * √2 = 1 + √2 := by
  obtain ⟨_, hl⟩ := near_square (d := 2) (a := 1) (by norm_num) (by decide)
  have h := fundamentalUnit_eq_convergent_or_cube (d := 2) (hd := Nat.prime_two.squarefree)
    (hd2 := by decide) (ε := 1 + √2) (hε := eps_two) (l := 1) (hl := hl)
  exact h.resolve_right (fun h => (by decide : ¬ 2 % 8 = 5) h.2)

example : (GenContFract.of √(5 : ℝ)).nums 0 + (GenContFract.of √(5 : ℝ)).dens 0 * √5 =
    ((1 + √5) / 2) ^ 3 ∧ 5 % 8 = 5 := by
  obtain ⟨hf, hl⟩ := near_square (d := 5) (a := 2) (by norm_num) (by decide)
  have h := fundamentalUnit_eq_convergent_or_cube (d := 5)
    (hd := (by decide : Nat.Prime 5).squarefree)
    (hd2 := by decide) (ε := (1 + √5) / 2) (hε := eps_five) (l := 1) (hl := hl)
  apply h.resolve_left
  intro he
  change (GenContFract.of √(5 : ℝ)).nums 0 + (GenContFract.of √(5 : ℝ)).dens 0 * √5 =
    (1 + √5) / 2 at he
  rw [zeroth_num_eq_h, zeroth_den_eq_one, of_h_eq_floor] at he
  norm_num at hf
  rw [hf] at he
  push_cast at he
  linarith [Real.sqrt_nonneg 5]
