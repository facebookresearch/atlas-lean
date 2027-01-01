/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ShiftedZetaMoments.BlockEstimates
public import MathlibExt.NumberTheory.ShiftedZetaMoments.Length
public import MathlibExt.NumberTheory.ShiftedZetaMoments.PrimeLayers

/-!
# Polynomials for moderate and exceptional values

Take the product of truncated exponentials on layers `i ≤ j < J`. A separate power
tests a single layer at any coefficient level. For nonnegative weights, `L > 0` and
`b ≥ 4`, the product has logarithmic length bound `L / 8`. If also `A ≥ 1` and
`b² ≥ 512 (∑ β)² exp(2A)`, the power has bound `L / 32` and contributes a saving
of `A` times the fourth power of the layer size in the logarithmic mean-square bound.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ShiftedZetaMoments

open Finset

variable {m : ℕ} {β : Fin m → ℝ} {b : ℕ} {L A : ℝ}

/-- The block on layer `j` with coefficients cut off at level `i`. -/
noncomputable def layerValue (β α : Fin m → ℝ) (b : ℕ) (L : ℝ) (i j : ℕ) (t : ℝ) : ℂ :=
  block (cutCoeff β α (level b L i)) (primeLayer b L j) t

/-- The product of the truncated exponentials on layers `i ≤ j < J`, with the same
coefficient parameter from level `i` in every layer. -/
noncomputable def layerProduct (β α : Fin m → ℝ) (b : ℕ) (L : ℝ) (J i : ℕ) (t : ℝ) : ℂ :=
  ∏ j ∈ Ico i J, truncExp (8 * blockSize b j ^ 3) (layerValue β α b L i j t)

/-- At layer `j`, raise the block with coefficients from level `i`, divided by the cube
of the layer size, to the fourth power of the size. -/
noncomputable def layerPower (β α : Fin m → ℝ) (b : ℕ) (L : ℝ) (i j : ℕ) (t : ℝ) : ℂ :=
  (((((blockSize b j : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) * layerValue β α b L i j t) ^ (blockSize b j ^ 4)

/-- For nonnegative weights, `b ≥ 4` and `L > 0`, the truncated product on `i ≤ j < J`
has logarithmic length bound `L/8` and logarithmic mean-square bound given by the sum
of the prime costs on the union of those layers. -/
theorem layerProduct_bound (hβ : ∀ k, 0 ≤ β k) (α : Fin m → ℝ) (hb : 4 ≤ b) (hL : 0 < L)
    (J i : ℕ) :
    BlockBound ((Ico i J).biUnion (primeLayer b L)) (L / 8)
      (∑ p ∈ (Ico i J).biUnion (primeLayer b L), primeCost β α L p)
      (layerProduct β α b L J i) := by
  have hb' : 0 < b := by omega
  have hd := layers_disjoint hb' hL (Ico i J)
  have hu : level b L i ≤ L := (level_le hb' hL i).trans (by linarith)
  have h := BlockBound.prod (Ico i J) (primeLayer b L)
    (fun j => ((8 * blockSize b j ^ 3 : ℕ) : ℝ) * (2 * level b L j))
    (fun j => ∑ p ∈ primeLayer b L j, primeCost β α L p)
    (fun j t => truncExp (8 * blockSize b j ^ 3) (layerValue β α b L i j t)) hd
    (fun j _ => bound_trunc_block hβ α (level_pos hb' hL i) hu (level_pos hb' hL j)
      sdiff_subset _)
  intro P hp
  obtain ⟨g, hg, dg, ag⟩ := h P hp
  rw [sum_biUnion hd]
  exact ⟨g, hg.mono (truncation_length hb hL _), dg, ag⟩

/-- With nonnegative weights and `b, L > 0`, if `A ≥ 1` and `b² ≥ 512 (∑ β)² exp(2A)`,
the normalized power at layer `j` for any cutoff level has logarithmic length bound
`L/32` and logarithmic mean-square bound `-A` times the fourth power of the size. -/
theorem layerPower_bound (hβ : ∀ k, 0 ≤ β k) (α : Fin m → ℝ) (hb : 0 < b) (hL : 0 < L)
    (hA : 1 ≤ A) (hc : 512 * (∑ k, β k) ^ 2 * Real.exp (2 * A) ≤ (b : ℝ) ^ 2) (i j : ℕ) :
    BlockBound (primeLayer b L j) (L / 32) (-A * (blockSize b j : ℝ) ^ 4)
      (layerPower β α b L i j) := by
  have hs := hb.trans_le (le_blockSize b j)
  have hr : 0 < blockSize b j ^ 4 := pow_pos hs _
  have hk : 0 < (blockSize b j : ℝ) ^ 3 := by positivity
  rw [← power_length hb L j, ← Nat.cast_pow]
  refine bound_power_block hβ α (level_pos hb hL i) (level_pos hb hL j) sdiff_subset
    hr hA hk ?_
  have h := layer_reciprocal hb hL j
  rw [Nat.cast_pow]
  have he : (b : ℝ) ^ 2 ≤ (blockSize b j : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast le_blockSize b j) 2
  calc
    _ ≤ 4 * (∑ k, β k) ^ 2 * 128 * Real.exp (2 * A) * (blockSize b j : ℝ) ^ 4 := by gcongr
    _ = 512 * (∑ k, β k) ^ 2 * Real.exp (2 * A) * (blockSize b j : ℝ) ^ 4 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (hc.trans he)
      (by positivity : 0 ≤ (blockSize b j : ℝ) ^ 4)).trans_eq (by ring)

end MathlibExt.NumberTheory.ShiftedZetaMoments
