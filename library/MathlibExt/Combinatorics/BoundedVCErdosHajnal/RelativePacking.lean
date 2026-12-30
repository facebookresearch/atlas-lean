/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.BoundedVCErdosHajnal.Packing
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The VC packing bound at a relative separation scale

For fixed VC-dimension `d` and normalized Hamming separation `δ`, the packing number is at
most a constant depending only on `d` times `(1 / δ) ^ d`.
-/

namespace MathlibExt.Combinatorics.VCPacking

/-- A family of subsets of a finite ground type, with VC-dimension at most `d` and distinct
members differing on at least a `δ` fraction of the ground points, has cardinality at most
`2(d+1)(8d+1)^d / δ^d` for `0 < δ ≤ 1`.

Source: [J. Fox, J. Pach and A. Suk, *Erdős–Hajnal Conjecture for Graphs with Bounded
VC-Dimension* (§2, Lemmas 2.1 and 2.2)][foxPachSuk2019boundedVC]. -/
public theorem card_le_of_relative_separation {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset (Finset V)) {d : ℕ} (hd : F.vcDim ≤ d) {δ : ℝ} (hδ : 0 < δ) (h₁ : δ ≤ 1)
    (hsep : ∀ s ∈ F, ∀ t ∈ F, s ≠ t → δ * Fintype.card V ≤ (s \ t).card + (t \ s).card) :
    (F.card : ℝ) ≤ 2 * (d + 1) * (8 * d + 1 : ℝ) ^ d * δ⁻¹ ^ d := by
  let D := ⌈δ * Fintype.card V⌉₊
  let q := ⌈δ⁻¹⌉₊
  have dist (s : Finset V) (hs : s ∈ F) (t : Finset V) (ht : t ∈ F) (hst : s ≠ t) :
      D ≤ (s \ t).card + (t \ s).card := by
    apply Nat.ceil_le.mpr
    exact_mod_cast hsep s hs t ht hst
  have hq : (Fintype.card V : ℝ) ≤ (q : ℝ) * D := calc
    _ = δ⁻¹ * (δ * Fintype.card V) := by rw [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul]
    _ ≤ _ := mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (by positivity) (by positivity)
  have hh := card_le_of_mul_separation F hd dist (by exact_mod_cast hq)
  have hh' : (F.card : ℝ) ≤ 2 * (d + 1) * (4 * d * q + 1 : ℝ) ^ d := by exact_mod_cast hh
  have inv : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).mpr h₁
  have hq' : (q : ℝ) ≤ 2 * δ⁻¹ :=
    (Nat.ceil_lt_add_one (inv_nonneg.mpr hδ.le)).le.trans (by linarith)
  have h : 4 * (d : ℝ) * q + 1 ≤ (8 * d + 1) * δ⁻¹ := by
    nlinarith [mul_le_mul_of_nonneg_left hq' (by positivity : 0 ≤ 4 * (d : ℝ))]
  grw [hh', pow_le_pow_left₀ (by positivity) h]
  simp only [mul_pow, mul_assoc, le_refl]

end MathlibExt.Combinatorics.VCPacking
