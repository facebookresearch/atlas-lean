/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Scaled reciprocal moments

The reflections $k\mapsto p-k$ and inversion in the residue field control the first four
moments of $p/k$ modulo $p^5$.
-/

namespace MathlibExt.NumberTheory.AperyCongruences

open Finset

private abbrev R (p : ℕ) := ZMod (p ^ 5)

private lemma unit_index {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : j < p - 1) :
    IsUnit ((j + 1 : ℕ) : R p) := by
  exact (ZMod.isUnit_iff_coprime _ _).mpr
    ((Nat.coprime_of_lt_prime (by omega) (by omega) hp).symm.pow_right 5)

private lemma sum_field {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (hlt : m < p - 1) :
    ∑ j ∈ range (p - 1), (((j + 1 : ℕ) : ZMod p)⁻¹) ^ m = 0 := by
  let prime : Fact p.Prime := ⟨hp⟩
  have hs : ∑ j ∈ range p, ((j : ZMod p)⁻¹) ^ m = ∑ x : ZMod p, x⁻¹ ^ m := by
    refine sum_bij' (fun j _ ↦ (j : ZMod p)) (fun x _ ↦ x.val) ?_ ?_ ?_ ?_ ?_
    · simp
    · exact fun x _ ↦ mem_range.mpr (ZMod.val_lt x)
    · exact fun j hj ↦ ZMod.val_natCast_of_lt (mem_range.mp hj)
    · exact fun x _ ↦ ZMod.natCast_zmod_val x
    · intros; rfl
  have hlast : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
  rw [← congrArg range hlast, sum_range_succ'] at hs
  simp only [Nat.cast_zero, inv_zero, zero_pow hm.ne', add_zero] at hs
  rw [hs, show (∑ x : ZMod p, x⁻¹ ^ m) = ∑ x : ZMod p, x ^ m from
    Equiv.sum_comp (Equiv.inv (ZMod p)) (· ^ m)]
  exact FiniteField.sum_pow_lt_card_sub_one _ _ (by simpa using hlt)

private lemma moment_multiple {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (hlt : m < p - 1) :
    (p : R p) ∣ ∑ j ∈ range (p - 1), (((j + 1 : ℕ) : R p)⁻¹) ^ m := by
  let nonzero : NeZero (p ^ 5) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let prime : Fact p.Prime := ⟨hp⟩
  let f := ZMod.castHom (dvd_pow_self p (by decide : 5 ≠ 0)) (ZMod p)
  let s := ∑ j ∈ range (p - 1), (((j + 1 : ℕ) : R p)⁻¹) ^ m
  have hs : f s = 0 := by
    rw [show f s = _ from map_sum f _ _, ← sum_field hp hm hlt]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [map_pow]
    congr 1
    apply eq_inv_of_mul_eq_one_right
    simpa only [map_mul, map_natCast, map_one] using
      congrArg f (ZMod.mul_inv_of_unit _ (unit_index hp (mem_range.mp hj)))
  have hz : (s.val : ZMod p) = 0 := by
    simpa only [← map_natCast f, ZMod.natCast_zmod_val] using hs
  obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hz
  exact ⟨t, by change s = _; rw [← ZMod.natCast_zmod_val s, ht, Nat.cast_mul]⟩

/-- **Scaled reciprocal moments.** In $\mathbb Z/p^5$, the second moment of $p/k$
for $1\le k<p$ is a multiple of $p^3$, and the fourth moment vanishes, for primes $p\ge7$.

Source: [P. Bala, *A357960* (Conjecture 1)][oeisA357960] for the target; derived here. -/
public theorem even_moments {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) :
    let x := fun j : ℕ ↦ (p : ZMod (p ^ 5)) * ((j + 1 : ℕ) : ZMod (p ^ 5))⁻¹
    (p : ZMod (p ^ 5)) ^ 3 ∣ ∑ j ∈ range (p - 1), x j ^ 2 ∧
      ∑ j ∈ range (p - 1), x j ^ 4 = 0 := by
  dsimp only
  simp only [mul_pow, ← mul_sum]
  obtain ⟨a, ha⟩ := moment_multiple hp (m := 2) (by decide) (by omega)
  obtain ⟨b, hb⟩ := moment_multiple hp (m := 4) (by decide) (by omega)
  have hz : (p : R p) ^ 5 = 0 := by exact_mod_cast ZMod.natCast_self (p ^ 5)
  rw [ha, hb]
  exact ⟨⟨a, by ring⟩, by linear_combination b * hz⟩

private lemma reflected {p j : ℕ} (hp : p.Prime) (hj : j < p - 1) :
    let x := fun i : ℕ ↦ (p : R p) * ((i + 1 : ℕ) : R p)⁻¹
    x (p - 1 - 1 - j) = -(x j + x j ^ 2 + x j ^ 3 + x j ^ 4) := by
  let k : R p := (j + 1 : ℕ)
  let t : R p := (p - 1 - 1 - j + 1 : ℕ)
  let x := (p : R p) * k⁻¹
  have hk : k * k⁻¹ = 1 := ZMod.mul_inv_of_unit _ (unit_index hp hj)
  have ht : t * t⁻¹ = 1 := ZMod.mul_inv_of_unit _ (unit_index hp (by omega))
  have htk : t + k = p := by
    dsimp only [t, k]
    rw [← Nat.cast_add]
    exact congrArg (Nat.cast : ℕ → R p) (show p - 1 - 1 - j + 1 + (j + 1) = p by omega)
  have hx : x * k = p := by dsimp [x]; linear_combination (p : R p) * hk
  have h5 : x ^ 5 = 0 := by
    dsimp [x]
    rw [mul_pow, show (p : R p) ^ 5 = 0 by exact_mod_cast ZMod.natCast_self (p ^ 5), zero_mul]
  change (p : R p) * t⁻¹ = -(x + x ^ 2 + x ^ 3 + x ^ 4)
  have he : t * -(x + x ^ 2 + x ^ 3 + x ^ 4) = p := by
    rw [show t = k * (x - 1) by linear_combination htk - hx]
    linear_combination hx - k * h5
  linear_combination -(t⁻¹) * he - (x + x ^ 2 + x ^ 3 + x ^ 4) * ht

/-- **Odd reciprocal moments.** For primes $p\ge7$, in $\mathbb Z/p^5$ the cubed
scaled reciprocals $p/k$ sum to zero and twice their first moment is minus their second.

Source: [P. Bala, *A357960* (Conjecture 1)][oeisA357960] for the target; derived here. -/
public theorem odd_moments {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) :
    let x := fun j : ℕ ↦ (p : ZMod (p ^ 5)) * ((j + 1 : ℕ) : ZMod (p ^ 5))⁻¹
    (∑ j ∈ range (p - 1), x j ^ 3) = 0 ∧
      2 * (∑ j ∈ range (p - 1), x j) + (∑ j ∈ range (p - 1), x j ^ 2) = 0 := by
  intro x
  let n := p - 1
  have hr (j : ℕ) (hj : j ∈ range n) := reflected hp (mem_range.mp hj)
  have h4 : (∑ j ∈ range n, x j ^ 4) = 0 := (even_moments hp h7).2
  have he : (∑ j ∈ range n, x j) =
      ∑ j ∈ range n, -(x j + x j ^ 2 + x j ^ 3 + x j ^ 4) :=
    (sum_range_reflect x n).symm.trans (sum_congr rfl hr)
  have he3 : (∑ j ∈ range n, x j ^ 3) = ∑ j ∈ range n, -(x j ^ 3 + 3 * x j ^ 4) := by
    rw [← sum_range_reflect (fun j ↦ x j ^ 3) n]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [show x (n - 1 - j) = _ from hr j hj]
    have h5 : x j ^ 5 = 0 := by
      dsimp [x]
      rw [mul_pow, show (p : R p) ^ 5 = 0 by exact_mod_cast ZMod.natCast_self (p ^ 5), zero_mul]
    grind only
  simp only [sum_neg_distrib, sum_add_distrib, ← mul_sum, h4, mul_zero, add_zero] at he3 he
  have hu : IsUnit (2 : R p) := by
    exact_mod_cast unit_index hp (j := 1) (by omega)
  have h3 : (∑ j ∈ range n, x j ^ 3) = 0 :=
    hu.mul_right_inj.mp (by linear_combination he3)
  exact ⟨h3, by linear_combination he - h3⟩

end MathlibExt.NumberTheory.AperyCongruences
