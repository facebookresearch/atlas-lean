/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.Complex.Basic
public import MathlibExt.Complexity.SequentialBornRegisters
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.Linarith

/-! # Finite norm tests for complex unitarity -/

@[expose] public section

namespace Matrix.UnitaryProbes

open Matrix Complex
open BornRegisters (weight)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/- **Squared Euclidean length of a column vector.**
For a complex vector on a finite index set, add the squared moduli of all coordinates. The
vector need not be normalized; its squared length in dimension zero is zero.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
8 January 2007 draft, Claim 20.11, p. 409, compares Euclidean lengths before and after a square
complex matrix. Here their squares are used, with arbitrary finite coordinate labels. -/

private abbrev basisVec (i : ι) : ι → ℂ := Pi.single i 1

/-- **Finite norm-preservation tests on one- and two-coordinate vectors.**
For a complex square matrix on finitely many labelled coordinates, require output squared
length one for each input basis vector $e_i$. For each pair $i\ne j$, require squared length
two on both $e_i+e_j$ and $e_i+\mathrm i e_j$, where $\mathrm i^2=-1$. These inputs are not
rescaled to unit length. Empty sets of tests impose no conditions.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
8 January 2007 draft, Claim 20.11, p. 409, characterizes unitarity by length preservation for
all vectors. The finite test family, including the imaginary relative phase, is defined here. -/
def Passes (A : Matrix ι ι ℂ) : Prop :=
  (∀ i, weight (A *ᵥ Pi.single i 1) = 1) ∧ ∀ i j, i ≠ j →
    weight (A *ᵥ (Pi.single i 1 + Pi.single j 1)) = 2 ∧
    weight (A *ᵥ (Pi.single i 1 + I • Pi.single j 1)) = 2

omit [DecidableEq ι] in
private theorem gram_diag (A : Matrix ι ι ℂ) (i : ι) :
    (Aᴴ * A) i i = (weight (A.col i) : ℂ) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, weight, ofReal_sum, Matrix.col_apply]
  exact Finset.sum_congr rfl fun r _ => by rw [mul_comm]; exact mul_conj _

omit [DecidableEq ι] in
private theorem gram_pair (A : Matrix ι ι ℂ) (i j : ι) (z : ℂ) :
    weight (A.col i + z • A.col j) = weight (A.col i) + normSq z * weight (A.col j) +
      2 * ((Aᴴ * A) j i * star z).re := by
  simp only [weight, Pi.add_apply, Pi.smul_apply, smul_eq_mul, normSq_add,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.col_apply, Finset.sum_mul,
    Finset.mul_sum, Finset.sum_add_distrib, Complex.re_sum, map_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rw [show A r i * ((starRingEnd ℂ) z * (starRingEnd ℂ) (A r j)) =
    star (A r j) * A r i * star z by change _ = (starRingEnd ℂ) _ * _ * (starRingEnd ℂ) _; ring]

private theorem gram_one_preserves {A : Matrix ι ι ℂ} (h : Aᴴ * A = 1) (v : ι → ℂ) :
    weight (A *ᵥ v) = weight v := by
  have en (x : ι → ℂ) : (weight x : ℂ) = star x ⬝ᵥ x := by
    rw [weight, ofReal_sum, dotProduct]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.star_apply, mul_comm]; exact (mul_conj _).symm
  apply Complex.ofReal_injective
  rw [en, en, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h, one_mulVec]

private theorem passes_of_preserves {A : Matrix ι ι ℂ} (h : ∀ v, weight (A *ᵥ v) = weight v) :
    Passes A := by
  have single (i : ι) : weight (basisVec i) = 1 := by simp [weight, basisVec, Pi.single_apply]
  refine ⟨fun i => (h _).trans (single i), fun i j hij => ?_⟩
  have hz (z : ℂ) (h1 : normSq z = 1) : weight (basisVec i + z • basisVec j) = 2 := by
    have aux := gram_pair (1 : Matrix ι ι ℂ) i j z
    simp only [conjTranspose_one, one_mul, Matrix.one_apply_ne hij.symm, zero_mul,
      zero_re, mul_zero, add_zero, h1] at aux
    have hc (k : ι) : (1 : Matrix ι ι ℂ).col k = basisVec k := by
      simpa only [one_mulVec] using (mulVec_single_one (1 : Matrix ι ι ℂ) k).symm
    simpa [hc, single, one_add_one_eq_two] using aux
  constructor
  · rw [h]; simpa only [one_smul] using hz 1 (by simp)
  · rw [h]; exact hz I normSq_I

/-- **Sparse probes characterize a unitary matrix.**
A complex square matrix $A$ on any finite index set is unitary exactly when all basis probes
have squared output length one and both probes $e_i+e_j,e_i+\mathrm i e_j$ have squared output
length two for each $i\ne j$. The real-sum probe $e_i+e_j$ detects the real part of the inner
product of columns $i$ and $j$, and the imaginary-phase probe $e_i+\mathrm i e_j$ detects its
imaginary part. The equivalence includes dimensions zero and one.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
8 January 2007 draft, Claim 20.11, p. 409, equates unitarity, norm preservation on all complex
vectors, and orthonormal columns (also preservation of every orthonormal basis). The finite
sparse certificate is an additional equivalent condition proved here. -/
theorem unitary_iff_passes (A : Matrix ι ι ℂ) : A ∈ Matrix.unitaryGroup ι ℂ ↔ Passes A := by
  constructor
  · intro h
    exact passes_of_preserves (gram_one_preserves (Matrix.mem_unitaryGroup_iff'.mp h))
  · rintro ⟨h, hp⟩
    simp only [mulVec_single_one, mulVec_add, mulVec_smul] at h hp
    apply Matrix.mem_unitaryGroup_iff'.mpr
    ext i j
    by_cases hij : i = j
    · subst j; simp [Matrix.star_eq_conjTranspose, gram_diag, h]
    · rw [Matrix.one_apply_ne hij]
      change (Aᴴ * A) i j = 0
      obtain ⟨hr, hi⟩ := hp j i (Ne.symm hij)
      have pr := gram_pair A j i 1
      have pi := gram_pair A j i I
      simp [h, hr] at pr
      simp [h, hi, Complex.mul_re] at pi
      exact Complex.ext (by change _ = 0; linarith) (by change _ = 0; linarith)

/-- **Unitarity and preservation of Euclidean length on all complex vectors.**
For a square complex matrix on a finite set of coordinates, membership in the unitary group is
equivalent to preserving the squared Euclidean length of every complex vector. No test input
is required to have length one. Equality of squared lengths is equivalent to equality of lengths.

Source: Sanjeev Arora and Boaz Barak,
[*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf),
8 January 2007 draft, Claim 20.11, p. 409, conditions (1) and (2). Here the squares of the
norms are compared and the proof also supplies a finite certificate. -/
theorem unitary_iff_preserves_energy (A : Matrix ι ι ℂ) :
    A ∈ Matrix.unitaryGroup ι ℂ ↔ ∀ v, weight (A *ᵥ v) = weight v :=
  ⟨fun h => gram_one_preserves (Matrix.mem_unitaryGroup_iff'.mp h),
    fun h => (unitary_iff_passes A).mpr (passes_of_preserves h)⟩

end Matrix.UnitaryProbes
