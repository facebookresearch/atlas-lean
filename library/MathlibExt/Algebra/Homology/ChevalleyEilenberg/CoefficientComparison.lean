/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


/-
Author: @toskua
-/
module

public import Mathlib.Data.Fin.VecNotation
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientComplex

/-!
# Bracket and action terms in the coefficient differential

Let R be commutative, L an R-Lie algebra and M a compatible left Lie
module. On exterior-first tensors, the homogeneous coefficient
differential is
d_n^M=(d_n^trivial⊗id_M)+A_n,
where
A_n((x_0∧⋯∧x_n)⊗m)=
∑_i(−1)^{i+1}(x with entry i deleted)⊗[x_i,m].

The bracket term puts each [x_i,x_j] first, with coefficient
(−1)^{i+j} and the other entries in their given order. If the coefficient
action is trivial, only the bracket differential tensored with M remains.
The formulas apply to arbitrary Lie algebras and modules over R.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped TensorProduct

universe u v w

namespace ChevalleyEilenberg

variable (R : Type u) [CommRing R]
variable (L : Type v) [LieRing L] [LieAlgebra R L]
variable (M : Type w) [AddCommGroup M] [Module R M]
  [LieRingModule L M] [LieModule R L M]

/-- Let R be commutative, L an R-Lie algebra and M a compatible
left Lie module. The coefficient tensor order is Λ_R^nL⊗M.
If the Lie action on M is trivial, then
 d_n^M=d_n^trivial⊗id_M in every exterior degree. -/
theorem coefficientDifferential_eq_bracket_of_isTrivial
    [LieModule.IsTrivial L M] (n : ℕ) :
    coefficientDifferential R L M n = (differential R L n).rTensor M := by
  rw [coefficientDifferential_eq_bracket_add_action, coefficientActionBoundary_eq_zero,
    add_zero]

end ChevalleyEilenberg
