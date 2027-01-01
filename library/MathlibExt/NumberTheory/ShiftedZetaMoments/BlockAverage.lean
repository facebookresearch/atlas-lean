/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ShiftedZetaMoments.Cutoff
public import MathlibExt.NumberTheory.ShiftedZetaMoments.LocalAverage
import MathlibExt.NumberTheory.ShiftedZetaMoments.IndependentCoordinates

/-!
# Exponential averages of the prime blocks

For a finite set of primes contained in the coordinate set, independence reduces the
exponential average of the block majorant to one factor per prime. For nonnegative weights
and `0 < l ≤ L`, each logarithmic cost at scale one is at most the variance term at
`1 + 1/L` plus a constant times the reciprocal prime square. For nonnegative weights
and `l > 0`, at any real scale `z` the logarithmic cost at `p` is at most `4 (∑ β)² z² / p`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ShiftedZetaMoments

open Finset Complex
open scoped BigOperators

variable {P S : Finset ℕ} {m : ℕ} {β : Fin m → ℝ} {l L : ℝ}

private lemma expect_exp_block (hS : ∀ p ∈ S, p.Prime) (hp : S ⊆ P) (c : ℕ → ℂ) (z : ℝ)
    (g : ℕ → ℝ) (hg : ∀ p ∈ S, (𝔼 j : Fin 4, Real.exp (2 * z *
      ((‖c p‖ : ℂ) * I ^ j.val + (‖c (p ^ 2)‖ : ℂ) * (I ^ j.val) ^ 2).re)) ≤ Real.exp (g p)) :
    (𝔼 w : P → Fin 4, Real.exp (2 * z * (rootBlock c S w).re)) ≤ Real.exp (∑ p ∈ S, g p) := by
  let f (p : ℕ) (w : P → Fin 4) :=
    Real.exp (2 * z * ((‖c p‖ : ℂ) * rootPhase p w +
      (‖c (p ^ 2)‖ : ℂ) * rootPhase (p ^ 2) w).re)
  let U (p : ℕ) := {i : P | i.val = p}
  have hd : (S : Set ℕ).PairwiseDisjoint U := by
    intro p _ q _ h
    exact Set.disjoint_left.mpr fun _ hi hj => h (Eq.trans (Eq.symm hi) hj)
  have hf (p) (h : p ∈ S) : DependsOn (f p) (U p) := by
    intro x y hxy
    unfold f
    rw [root_pair (hS p h) (hp h), root_pair (hS p h) (hp h), hxy ⟨p, hp h⟩ rfl]
  simp only [rootBlock, re_sum, mul_sum, Real.exp_sum]
  change (𝔼 w, ∏ p ∈ S, f p w) ≤ ∏ p ∈ S, Real.exp (g p)
  rw [expect_prod_disjoint S f U hd hf]
  refine prod_le_prod₀ (fun _ _ => expect_nonneg fun _ _ => (Real.exp_pos _).le) ?_
  intro p h
  unfold f
  simp_rw [root_pair (hS p h) (hp h)]
  exact (expect_coord (⟨p, hp h⟩ : P) (fun j : Fin 4 => Real.exp (2 * z *
    ((‖c p‖ : ℂ) * I ^ j.val + (‖c (p ^ 2)‖ : ℂ) * (I ^ j.val) ^ 2).re))).le.trans (hg p h)

private lemma amplitudes (hβ : ∀ k, 0 ≤ β k) (α : Fin m → ℝ) (hl : 0 < l) (p : ℕ) :
    ‖cutCoeff β α l p‖ ^ 2 ≤ (∑ k, β k) ^ 2 / p ∧
    ‖cutCoeff β α l (p ^ 2)‖ ≤ (∑ k, β k) / p := by
  constructor
  · simpa only [div_pow, Real.sq_sqrt (Nat.cast_nonneg p)] using
      pow_le_pow_left₀ (norm_nonneg _) (norm_cutCoeff_le hβ α hl p) 2
  · have hn := norm_cutCoeff_le hβ α hl (p ^ 2)
    rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg p)] at hn
    exact hn

/-- Variance at a prime plus a summable allowance for the square and the higher
terms in the logarithmic cost of the fourth-root average. -/
noncomputable def primeCost (β α : Fin m → ℝ) (L : ℝ) (p : ℕ) : ℝ :=
  varianceTerm β α (1 + 1 / L) p +
    (2 * (∑ k, β k) + (∑ k, β k) ^ 2) ^ 2 / 2 * (1 / (p : ℝ) ^ 2)

/-- For nonnegative weights, `0 < l ≤ L` and a set of primes contained in the coordinate
set, the exponential average of twice the real part of the majorant is bounded by the
exponential of the sum of `primeCost` on those primes. -/
theorem expect_exp_sharp (hβ : ∀ k, 0 ≤ β k) (α : Fin m → ℝ) (hl : 0 < l) (hL : l ≤ L)
    (hS : ∀ p ∈ S, p.Prime) (hp : S ⊆ P) :
    (𝔼 w : P → Fin 4, Real.exp (2 * (rootBlock (cutCoeff β α l) S w).re)) ≤
      Real.exp (∑ p ∈ S, primeCost β α L p) := by
  suffices h : (𝔼 w : P → Fin 4, Real.exp (2 * 1 * (rootBlock (cutCoeff β α l) S w).re)) ≤
      Real.exp (∑ p ∈ S, primeCost β α L p) by simpa using h
  refine expect_exp_block hS hp _ _ _ fun p _ => ?_
  rw [mul_one]
  refine (average_exp_sharp _ _).trans (Real.exp_le_exp.mpr
    (add_le_add (norm_cutCoeff_sq_le β α hl hL p) ?_))
  obtain ⟨ha, hb⟩ := amplitudes hβ α hl p
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (add_le_add (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 2)) ha) 2)
      (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  ring

/-- For nonnegative weights, `l > 0`, a set of primes contained in the coordinate set
and real `z`, the average of `exp(2z Re G)` for the majorant `G` is bounded by the
exponential of `4 (∑ β)² z²` times the sum of reciprocal primes. -/
theorem expect_exp_scaled (hβ : ∀ k, 0 ≤ β k) (α : Fin m → ℝ) (hl : 0 < l)
    (hS : ∀ p ∈ S, p.Prime) (hp : S ⊆ P) (z : ℝ) :
    (𝔼 w : P → Fin 4, Real.exp (2 * z * (rootBlock (cutCoeff β α l) S w).re)) ≤
      Real.exp (4 * (∑ k, β k) ^ 2 * z ^ 2 * ∑ p ∈ S, (p : ℝ)⁻¹) := by
  rw [mul_sum]
  refine expect_exp_block hS hp _ _ _ fun p h => ?_
  refine (average_exp_scaled _ _ _).trans (Real.exp_le_exp.mpr ?_)
  obtain ⟨ha, hb⟩ := amplitudes hβ α hl p
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast (hS p h).one_le
  have hb' := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [div_pow] at hb'
  have he := hb'.trans (div_le_div_of_nonneg_left (sq_nonneg _)
    (zero_lt_one.trans_le hp') (by nlinarith))
  refine (mul_le_mul_of_nonneg_left (add_le_add ha he)
    (by positivity : 0 ≤ 2 * z ^ 2)).trans_eq ?_
  ring

end MathlibExt.NumberTheory.ShiftedZetaMoments
