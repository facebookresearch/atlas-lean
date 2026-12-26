/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Based binary chain complexes of length two

In the chosen bases the boundary maps are binary matrices. Transposition gives the dual
complex. Middle homology and cohomology both have dimension equal to the number of middle
basis vectors less the ranks of both boundary maps. Hamming weight is a function on chains,
not on their homology classes.

## References

* N. P. Breuckmann and J. N. Eberhardt, *Balanced Product Quantum Codes*, §II.A–B.
  <https://arxiv.org/abs/2012.09271>
-/

@[expose] public section

open Module LinearMap Matrix

namespace Cslib.CodingTheory

/-- **Binary chain complex of length two.** The three based vector spaces have respectively
`n₂`, `n₁`, and `n₀` coordinates over $\mathbb{Z}/2\mathbb{Z}$. The boundary `d₂` is an
$n_1 \times n_2$ matrix, `d₁` is an $n_0 \times n_1$ matrix, and $d_1 d_2 = 0$. -/
structure BinaryShortComplex (n₂ n₁ n₀ : ℕ) where
  /-- Boundary from degree two to degree one. -/
  d₂ : Matrix (Fin n₁) (Fin n₂) (ZMod 2)
  /-- Boundary from degree one to degree zero. -/
  d₁ : Matrix (Fin n₀) (Fin n₁) (ZMod 2)
  /-- Boundaries are cycles. -/
  comp_zero : d₁ * d₂ = 0

namespace BinaryShortComplex

variable {n₂ n₁ n₀ : ℕ} (C : BinaryShortComplex n₂ n₁ n₀)

/-- **Dual binary complex.** Transpose both boundary matrices in the chosen bases and reverse
arrows: $C_0 \xrightarrow{d_1^{\mathsf T}} C_1 \xrightarrow{d_2^{\mathsf T}} C_2$, that is,
$d_2 := d_1^{\mathsf T}$ and $d_1 := d_2^{\mathsf T}$. This exchanges the roles of the two outer
coordinate spaces. -/
def dual : BinaryShortComplex n₀ n₁ n₂ where
  d₂ := C.d₁.transpose
  d₁ := C.d₂.transpose
  comp_zero := by rw [← Matrix.transpose_mul, C.comp_zero, Matrix.transpose_zero]

/-- Dualizing twice recovers the based complex. -/
@[simp] theorem dual_dual : C.dual.dual = C := by cases C; rfl

/-- The middle boundary subspace is contained in the middle cycle subspace. -/
theorem boundaries_le_cycles : range C.d₂.mulVecLin ≤ ker C.d₁.mulVecLin := by
  apply LinearMap.range_le_ker_iff.mpr
  rw [← Matrix.mulVecLin_mul, C.comp_zero, Matrix.mulVecLin_zero]

/-- **First homology of a based binary complex.** The quotient of `ker d₁` by `im d₂`,
with the latter viewed as a subspace of the kernel. -/
abbrev Homology := ↥(ker C.d₁.mulVecLin) ⧸ (range C.d₂.mulVecLin).submoduleOf (ker C.d₁.mulVecLin)

/-- **First cohomology of a based binary complex.** The quotient of `ker d₂ᵀ` by `im d₁ᵀ`. -/
abbrev Cohomology := C.dual.Homology

/-- The first homology dimension plus the ranks of the two differentials is the number
of middle coordinates. The addition form avoids truncated subtraction. -/
theorem finrank_homology_add_ranks : finrank (ZMod 2) C.Homology + C.d₂.rank + C.d₁.rank = n₁ := by
  let Z := ker C.d₁.mulVecLin
  let B := range C.d₂.mulVecLin
  have hq := (B.submoduleOf Z).finrank_quotient_add_finrank (R := ZMod 2)
  have he := (Submodule.submoduleOfEquivOfLe C.boundaries_le_cycles).finrank_eq
  have hr := C.d₁.mulVecLin.finrank_range_add_finrank_ker
  have hn : finrank (ZMod 2) (Fin n₁ → ZMod 2) = n₁ := by simp
  change finrank (ZMod 2) C.Homology + finrank (ZMod 2) (B.submoduleOf Z) = finrank (ZMod 2) Z at hq
  change finrank (ZMod 2) (B.submoduleOf Z) = finrank (ZMod 2) B at he
  have hB : finrank (ZMod 2) B = C.d₂.rank := Matrix.finrank_range_mulVecLin C.d₂
  rw [hB] at he
  rw [Matrix.finrank_range_mulVecLin] at hr
  change C.d₁.rank + finrank (ZMod 2) Z = _ at hr
  omega

/-- **Homology and cohomology have equal dimensions.** For a based binary complex, transposing
the boundary matrices does not change their ranks. -/
theorem finrank_homology_eq_cohomology : finrank (ZMod 2) C.Homology =
    finrank (ZMod 2) C.Cohomology := by
  have h := C.finrank_homology_add_ranks
  have h' := C.dual.finrank_homology_add_ranks
  change finrank (ZMod 2) C.Cohomology + C.d₁.transpose.rank + C.d₂.transpose.rank = n₁ at h'
  rw [Matrix.rank_transpose, Matrix.rank_transpose] at h'
  omega

end BinaryShortComplex
end Cslib.CodingTheory
