/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.SimpleModule.Basic

@[expose] public section

namespace MathlibExt.Algebra.ColumnLeftIdealsMatrixAlgebraWanted

/-- **The column left ideals of a matrix algebra over a division algebra.**
Let `D` be a finite-dimensional division algebra over a field `F`, and let `n ≥ 1`.
For each column index `i : Fin n`, the matrices whose columns other than `i` vanish form
a minimal nonzero left ideal `L i`. These ideals give an internal direct sum decomposition
of the matrix algebra as a left module over itself, with scalar action by left multiplication.
Here `Fin n` indexes columns from `0` to `n - 1`, and `IsSimpleModule` expresses that each
ideal is nonzero and minimal among nonzero left ideals.

Source: J. S. Milne, *Group Theory*, version 4.01, Chapter 7, conventions on p. 101 and
Example 7.19(b), p. 109, https://www.jmilne.org/math/CourseNotes/GT.pdf. -/
public theorem_wanted columnLeftIdeals_isSimpleModule_isInternal
    (F D : Type*) [Field F] [DivisionRing D] [Algebra F D] [FiniteDimensional F D]
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ L : Fin n → Submodule (Matrix (Fin n) (Fin n) D) (Matrix (Fin n) (Fin n) D),
      (∀ (i : Fin n) (A : Matrix (Fin n) (Fin n) D),
        A ∈ L i ↔ ∀ (j : Fin n), j ≠ i → ∀ (r : Fin n), A r j = 0) ∧
      (∀ i : Fin n, IsSimpleModule (Matrix (Fin n) (Fin n) D) (L i)) ∧
      DirectSum.IsInternal L

end MathlibExt.Algebra.ColumnLeftIdealsMatrixAlgebraWanted
