/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Central.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.SimpleRing.Basic

import MathlibExt.Algebra.Central.SkolemNoether
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# The dimension of a central simple algebra is a square

The dimension of a finite-dimensional central simple algebra over a field is a square.
The proof extends scalars to an algebraic closure and applies the matrix-algebra classification
of finite-dimensional simple algebras over algebraically closed fields.

Source: J. S. Milne, *Class Field Theory*, version 4.03 (2020), Chapter IV, Corollary 2.16
("For a central simple algebra A over k, [A : k] is a square"), p. 131,
https://www.jmilne.org/math/CourseNotes/CFT.pdf.
-/

@[expose] public section

open TensorProduct

namespace MathlibExt.Algebra.CentralSimpleAlgebraDimensionSquareWanted

/-- **The dimension of a central simple algebra is a square.** Let `k` be a field and `A` a
finite-dimensional central simple `k`-algebra. Then the dimension of `A` over `k` is the square
of some natural number `n`: `Module.finrank k A = n ^ 2`. In particular, a division ring that is
finite-dimensional over its center has square dimension over its center, since it is a central
simple algebra over its center.

Source: J. S. Milne, *Class Field Theory*, version 4.03 (2020), Chapter IV, Corollary 2.16
("For a central simple algebra A over k, [A : k] is a square"), p. 131,
https://www.jmilne.org/math/CourseNotes/CFT.pdf. -/
public theorem finrank_centralSimple_eq_sq {k A : Type*} [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] [Algebra.IsCentral k A] [IsSimpleRing A] :
    ∃ n : ℕ, Module.finrank k A = n ^ 2 := by
  let K := AlgebraicClosure k
  let : IsSimpleRing (A ⊗[k] K) :=
    MathlibExt.Algebra.Central.SkolemNoether.isSimpleRing_tensorProduct
  let : IsSimpleRing (K ⊗[k] A) :=
    IsSimpleRing.of_ringEquiv (Algebra.TensorProduct.comm k A K).toRingEquiv inferInstance
  obtain ⟨n, _, ⟨e⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed K (K ⊗[k] A)
  refine ⟨n, ?_⟩
  calc
    Module.finrank k A = Module.finrank K (K ⊗[k] A) :=
      Module.finrank_baseChange.symm
    _ = Module.finrank K (Matrix (Fin n) (Fin n) K) := e.toLinearEquiv.finrank_eq
    _ = n ^ 2 := by simp [Module.finrank_matrix, pow_two]

end MathlibExt.Algebra.CentralSimpleAlgebraDimensionSquareWanted
