/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# A minimal-norm vertex among affine combinations

Let `e 0, …, e t` be vectors in a real inner product space with `⟪e t, e i⟫ = ‖e t‖²` for every `i`, i.e.
`e t` is orthogonal to every `e i - e t`. Then `e t` has norm at most that of every combination
`∑ ζ i • e i` whose coefficient sum satisfies `1 ≤ |∑ ζ i|`. In particular `e t` has the least norm
among all affine combinations (`∑ ζ i = 1`).

## Main declarations

* `inner_self_le_inner_sum_smul_of_inner_last_eq`
-/

@[expose] public section

open scoped BigOperators

/-- In a real inner product space, if `⟪e (last t), e i⟫ = ⟪e (last t), e (last t)⟫` for all
`i`, then every combination `v = ∑ ζ i • e i` with `1 ≤ |∑ ζ i|` satisfies
`⟪e (last t), e (last t)⟫ ≤ ⟪v, v⟫`. Writing `s = ∑ ζ i` and `u = e (last t)`, the vector
`v - s • u` is orthogonal to `u`, so `⟪v, v⟫ = ‖v - s • u‖² + s² ‖u‖² ≥ ‖u‖²`. Every affine
combination (`∑ ζ i = 1`) is a special case. -/
theorem inner_self_le_inner_sum_smul_of_inner_last_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t : ℕ) (e : Fin (t + 1) → E)
    (hband : ∀ i : Fin (t + 1),
      inner ℝ (e (Fin.last t)) (e i) =
        inner ℝ (e (Fin.last t)) (e (Fin.last t))) :
    ∀ ζ : Fin (t + 1) → ℝ,
      (1 ≤ |∑ i, ζ i|) →
        inner ℝ (e (Fin.last t)) (e (Fin.last t)) ≤
          inner ℝ (∑ i, ζ i • e i) (∑ i, ζ i • e i) := by
  intro ζ hζ
  set u := e (Fin.last t)
  set w : E := ∑ i, ζ i • e i
  set s : ℝ := ∑ i, ζ i
  have hcross : inner ℝ u w = s * inner ℝ u u := by
    simp only [w, s, inner_sum, inner_smul_right, hband, Finset.sum_mul, u]
  have horth : inner ℝ u (w - s • u) = 0 := by
    rw [inner_sub_right, inner_smul_right, hcross, sub_self]
  have hsplit : inner ℝ w w = inner ℝ (w - s • u) (w - s • u) + s ^ 2 * inner ℝ u u := by
    have hw : w = (w - s • u) + s • u := by abel
    conv_lhs => rw [hw]
    rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right]
    have horth' : inner ℝ (w - s • u) u = 0 := by rw [real_inner_comm]; exact horth
    simp only [horth', horth, conj_trivial]
    ring
  have h1 : 0 ≤ inner ℝ (w - s • u) (w - s • u) := real_inner_self_nonneg
  have h2 : 0 ≤ inner ℝ u u := real_inner_self_nonneg
  have hs2 : 1 ≤ s ^ 2 := by
    have := mul_le_mul hζ hζ zero_le_one (abs_nonneg s)
    simpa [← sq, sq_abs] using this
  rw [hsplit]
  nlinarith
