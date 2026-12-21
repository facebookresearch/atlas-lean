/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import MathlibExt.LinearAlgebra.Eigenspace.MulComm

/-!
# Spectral radii of the products AB and BA

For an `m × n` complex matrix `A` and an `n × m` complex matrix `B`, the square matrices `A B` and
`B A` have the same nonzero eigenvalues (`MathlibExt.LinearAlgebra.Eigenspace.MulComm`), so the
same spectral radius.

## Main results

* `Matrix.spectralRadius_mul_comm`: `ρ(A B) = ρ(B A)`, where `ρ` is the spectral radius
  `spectralRadius ℂ`, the largest modulus of a complex eigenvalue (`0` for an empty matrix).

## References

* A. Iggidr, G. Sallet and M. O. Souza, *On the dynamics of a class of multi-group models for
  vector-borne diseases*, arXiv:1409.1470 (2014), Proposition 2.1, which states `ρ(L M) = ρ(M L)`
  for square nonnegative `L` and `M` with `[[0, L], [M, 0]]` irreducible; published in J. Math.
  Anal. Appl. 441 (2016) 723–743.
-/

@[expose] public section

open Matrix

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n]

-- `A B` and `B A` have the same nonzero eigenvalues
-- (`MathlibExt.LinearAlgebra.Eigenspace.MulComm.Matrix.hasEigenvalue_mul_iff`), so the same
-- quasispectrum.
private theorem quasispectrum_mul_comm (A : Matrix m n ℂ) (B : Matrix n m ℂ) :
    quasispectrum ℂ (A * B) = quasispectrum ℂ (B * A) := by
  classical
  have key : ∀ μ : ℂ, μ ≠ 0 → (μ ∈ spectrum ℂ (A * B) ↔ μ ∈ spectrum ℂ (B * A)) := by
    intro μ hμ
    rw [← spectrum_toLin', ← spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum,
      ← Module.End.hasEigenvalue_iff_mem_spectrum]
    exact MathlibExt.LinearAlgebra.Eigenspace.MulComm.Matrix.hasEigenvalue_mul_iff A B hμ
  ext μ
  rw [quasispectrum_eq_spectrum_union_zero, quasispectrum_eq_spectrum_union_zero, Set.mem_union,
    Set.mem_union, Set.mem_singleton_iff]
  by_cases hμ : μ = 0
  · simp [hμ]
  · rw [key μ hμ]

/-- **Equal spectral radii of the products AB and BA.** Let `m` and `n` be finite index sets, `A`
an `m × n` and `B` an `n × m` complex matrix. The square matrices `A B` and `B A` have the same
spectral radius, the largest modulus of a complex eigenvalue (`0` for an empty matrix): they have
the same nonzero eigenvalues.

Source: A. Iggidr, G. Sallet and M. O. Souza, arXiv:1409.1470 (2014), Proposition 2.1, state
`ρ(L M) = ρ(M L)` for square nonnegative real `L` and `M` with `[[0, L], [M, 0]]` irreducible; the
general case is not stated there. -/
theorem spectralRadius_mul_comm (A : Matrix m n ℂ) (B : Matrix n m ℂ) :
    spectralRadius ℂ (A * B) = spectralRadius ℂ (B * A) := by
  unfold spectralRadius
  rw [quasispectrum_mul_comm]

end Matrix
