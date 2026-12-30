/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.BoundedVCErdosHajnal.NeighborhoodCover
public import MathlibExt.Combinatorics.BoundedVCErdosHajnal.WeakSelection
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-size row approximations at integral scales

The relative packing estimate at scale `1/(64 k³)` bounds the number of labels by a fixed
power of `k` depending only on the VC-dimension.
-/

namespace MathlibExt.Combinatorics.PureBlocks

open Finset VCPacking

private def coef (d : ℕ) := 2 * (d + 1) * (8 * d + 1) ^ d * 64 ^ d

private def cost (d : ℕ) := coef d * (d + 1) * (coef d + 1) ^ d

/-- Exponent bounding the label count in the row model at error rate `1/(64 k³)` for
VC-dimension at most `d` and `k ≥ 2`. -/
@[expose] public def labelExponent (d : ℕ) :=
  let c := 2 * (d + 1) * (8 * d + 1) ^ d * 64 ^ d
  c * (d + 1) * (c + 1) ^ d + 3 * d * (d + 1)

private theorem label_count {d k m : ℕ} (hk : 2 ≤ k) (hm : m ≤ coef d * k ^ (3 * d)) :
    m * ∑ j ∈ range (d + 1), m.choose j ≤ k ^ labelExponent d := by
  let t := k ^ (3 * d)
  have ht : 1 ≤ t := Nat.pow_pos (by omega : 0 < k)
  have hsucc : m + 1 ≤ (coef d + 1) * t := by
    rw [Nat.add_mul, one_mul]
    exact Nat.add_le_add hm ht
  have hu := choose_sum_le d m
  have hC : cost d ≤ k ^ cost d := (Nat.le_of_lt (Nat.lt_two_pow_self)).trans
    (Nat.pow_le_pow_left hk _)
  calc
    _ ≤ (coef d * t) * ((d + 1) * ((coef d + 1) * t) ^ d) :=
      Nat.mul_le_mul hm (hu.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsucc _)))
    _ = cost d * t ^ (d + 1) := by simp only [cost, mul_pow, pow_succ]; ring
    _ ≤ k ^ cost d * t ^ (d + 1) := Nat.mul_le_mul_right _ hC
    _ = _ := by simp [labelExponent, cost, coef, t, pow_add, pow_mul]

/-- The true entries in one row of a finite Boolean table, including a true diagonal entry. -/
@[expose] public def row {V : Type*} [Fintype V] (R : V → V → Bool) (x : V) : Finset V :=
  univ.filter fun y => R x y

/-- A symmetric Boolean relation of neighborhood VC-dimension at most `d` has a model with at
most `k ^ labelExponent d` labels and at most `⌊|V|/(64 k³)⌋` errors in each row, for `k ≥ 2`. -/
public theorem integral_row_model {V : Type*} [Fintype V] [DecidableEq V] (R : V → V → Bool)
    (hsym : ∀ x y, R x y = R y x) {d k : ℕ} (hd : (univ.image (row R)).vcDim ≤ d) (hk : 2 ≤ k) :
    ∃ (f : V → V × Finset V) (p : (V × Finset V) → (V × Finset V) → Bool) (E : V → Finset V),
      (univ.image f).card ≤ k ^ labelExponent d ∧
      (∀ x, (E x).card ≤ Fintype.card V / (64 * k ^ 3)) ∧
      ∀ x y, y ∉ E x → R x y = p (f x) (f y) := by
  classical
  let den := 64 * k ^ 3
  have hden : 0 < den := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
  have hpos : (0 : ℝ) < den := by exact_mod_cast hden
  have hone : (1 : ℝ) ≤ den := by exact_mod_cast hden
  have symN (x y : V) : x ∈ row R y ↔ y ∈ row R x := by simp [row, hsym y x]
  obtain ⟨m, f, p, hm, hf, hE⟩ := exists_row_model (row R) symN hd (inv_pos.mpr hpos)
    ((inv_le_one₀ hpos).mpr hone)
  choose E he hr using hE
  have hm' : m ≤ coef d * k ^ (3 * d) := by
    rw [inv_inv, ← Nat.cast_pow] at hm
    exact_mod_cast (show (m : ℝ) ≤ ((coef d * k ^ (3 * d) : ℕ) : ℝ) by
      simpa [coef, den, mul_pow, pow_mul, mul_assoc] using hm)
  refine ⟨f, fun a b => decide (p a b), E, hf.trans (label_count hk hm'), fun x => ?_, ?_⟩
  · apply (Nat.le_div_iff_mul_le hden).mpr
    have hu := (le_div_iff₀ hpos).mp (by simpa [div_eq_inv_mul] using he x :
      ((E x).card : ℝ) ≤ Fintype.card V / (den : ℝ))
    exact_mod_cast hu
  · intro x y hy
    apply Bool.eq_iff_iff.mpr
    simpa [row] using hr x y hy

end MathlibExt.Combinatorics.PureBlocks
