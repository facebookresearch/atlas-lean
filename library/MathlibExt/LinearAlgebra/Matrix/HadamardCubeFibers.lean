/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:
`lean/ComparatorChallenges/HadamardCubeFiber.lean` in OpenAI's `openai/math` repository,
revision `3344da59991ed94f9ba711217b29c1d760badfa6`.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The pinned source file records no separate copyright notice or author list.
Authors: OpenAI (project attribution in `lean/formalization.yaml`).
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cube-fiber cancellation for complex Hadamard matrices

For a finite family of unit complex numbers, vanishing first and second moments imply
cancellation in each cube fiber when there are at most two cube values. Indeed,
$z^2=z^3\overline{z}$, so the two moment identities give a linear system for the conjugates
of the two fiber sums. Applied to the entrywise ratios of distinct rows of a complex
Hadamard matrix, the two moment identities come from orthogonality in the original matrix
and in its entrywise square.
-/

open scoped BigOperators Matrix

namespace Complex

open Classical in
/-- If a finite family of unit complex numbers has first and second power sums zero and its
cubes lie in $\{a,b\}$ with $a\ne b$, the sum over the fiber $z^3=a$ is zero. The fiber may be
empty. The second-power identity follows the partition by writing $z^2=z^3\overline z$. -/
public lemma sum_eq_zero_filter_cube_of_two_values {ι : Type*} [Fintype ι]
    (z : ι → ℂ) (hunit : ∀ i, ‖z i‖ = 1) (h₁ : ∑ i, z i = 0)
    (h₂ : ∑ i, z i ^ 2 = 0) (a b : ℂ) (hab : a ≠ b)
    (hcubes : ∀ i, z i ^ 3 = a ∨ z i ^ 3 = b) :
    ∑ i ∈ Finset.univ.filter (fun i => z i ^ 3 = a), z i = 0 := by
  classical
  let s := Finset.univ.filter (fun i => z i ^ 3 = a)
  let t := Finset.univ.filter (fun i => z i ^ 3 ≠ a)
  change ∑ i ∈ s, z i = 0
  have hsplit (f : ι → ℂ) : (∑ i ∈ s, f i) + ∑ i ∈ t, f i = ∑ i, f i := by
    exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => z i ^ 3 = a) f
  have hstar (i : ι) : z i * star (z i) = 1 := by
    change z i * starRingEnd ℂ (z i) = 1
    rw [Complex.mul_conj', hunit i]
    norm_num
  have hpow (i : ι) : z i ^ 2 = z i ^ 3 * star (z i) := by
    calc
      _ = z i ^ 2 * (z i * star (z i)) := by rw [hstar, mul_one]
      _ = _ := by ring
  have hfiber (u : Finset ι) (c : ℂ) (hu : ∀ i ∈ u, z i ^ 3 = c) :
      (∑ i ∈ u, z i ^ 2) = c * star (∑ i ∈ u, z i) := by
    rw [star_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [hpow, hu i hi]
  have hs (i : ι) (hi : i ∈ s) : z i ^ 3 = a := (Finset.mem_filter.mp hi).2
  have ht (i : ι) (hi : i ∈ t) : z i ^ 3 = b :=
    (hcubes i).resolve_left (Finset.mem_filter.mp hi).2
  have hneg : (∑ i ∈ t, z i) = -(∑ i ∈ s, z i) := by
    calc
      _ = ((∑ i ∈ s, z i) + ∑ i ∈ t, z i) - ∑ i ∈ s, z i := by ring
      _ = _ := by rw [hsplit, h₁, zero_sub]
  have hz : (a - b) * star (∑ i ∈ s, z i) = 0 := by
    calc
      _ = a * star (∑ i ∈ s, z i) + b * star (∑ i ∈ t, z i) := by
        rw [hneg, star_neg]
        ring
      _ = (∑ i ∈ s, z i ^ 2) + ∑ i ∈ t, z i ^ 2 := by rw [hfiber s a hs, hfiber t b ht]
      _ = _ := by rw [hsplit, h₂]
  have hz' := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hab)
  simpa only [star_star, star_zero] using congrArg star hz'

end Complex

namespace Matrix

private lemma row_product_sum_eq_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {c : ℂ} (hc : c ≠ 0) (hA : A.conjTranspose * A = c • 1)
    {i j : Fin n} (hij : i ≠ j) : ∑ k, A i k * star (A j k) = 0 := by
  have hi : (c⁻¹ • A.conjTranspose) * A = 1 := by
    rw [Matrix.smul_mul, hA, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hj : A * (c⁻¹ • A.conjTranspose) = 1 := mul_eq_one_symm hi
  have hrow : A * A.conjTranspose = c • 1 := by
    calc
      _ = c • (A * (c⁻¹ • A.conjTranspose)) := by
        rw [Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
      _ = _ := by rw [hj]
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_ne hij]
    using congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) hrow

open Classical in
/-- **Cube-fiber cancellation for order-six complex Hadamard matrices.** Suppose a complex
$6\times6$ matrix $H$ and its entrywise square both have unit-modulus entries and satisfy
$A^*A=6I$. Fix two distinct rows $i,j$ and set $r_k=H_{ik}\overline{H_{jk}}$.
If $a,b$ are distinct complex numbers and every $r_k^3$ equals either $a$ or $b$, then
$\sum_{k:r_k^3=a}r_k=0$. Neither fiber is required to be nonempty.

Source: OpenAI, [Hadamard cube-fiber comparator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/HadamardCubeFiber.lean#L9-L34).

Sources: The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source. -/
public theorem sum_rowRatio_eq_zero_of_two_cube_values
    {H : Matrix (Fin 6) (Fin 6) ℂ}
    (hH : (∀ i k, ‖H i k‖ = 1) ∧ H.conjTranspose * H = (6 : ℂ) • 1)
    (hSq : let S : Matrix (Fin 6) (Fin 6) ℂ := fun i k => H i k ^ 2
           (∀ i k, ‖S i k‖ = 1) ∧ S.conjTranspose * S = (6 : ℂ) • 1)
    {i j : Fin 6} (hij : i ≠ j) (a b : ℂ) (hab : a ≠ b) :
    let r := fun k : Fin 6 => H i k * star (H j k)
    (∀ k, r k ^ 3 = a ∨ r k ^ 3 = b) →
      ∑ k ∈ Finset.univ.filter (fun k => r k ^ 3 = a), r k = 0 := by
  let r := fun k : Fin 6 => H i k * star (H j k)
  change (∀ k, r k ^ 3 = a ∨ r k ^ 3 = b) → ∑ k ∈ _, r k = 0
  intro hcubes
  have h6 : (6 : ℂ) ≠ 0 := by norm_num
  have hunit (k : Fin 6) : ‖r k‖ = 1 := by simp [r, hH.1]
  have h₁ : ∑ k, r k = 0 := row_product_sum_eq_zero H h6 hH.2 hij
  let S : Matrix (Fin 6) (Fin 6) ℂ := fun i k => H i k ^ 2
  have h₂ : ∑ k, r k ^ 2 = 0 := by
    simpa [r, S, mul_pow, star_pow] using row_product_sum_eq_zero S h6 hSq.2 hij
  exact Complex.sum_eq_zero_filter_cube_of_two_values r hunit h₁ h₂ a b hab hcubes

end Matrix
