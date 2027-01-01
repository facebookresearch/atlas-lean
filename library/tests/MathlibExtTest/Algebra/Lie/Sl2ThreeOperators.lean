/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Lie.Sl2ThreeOperators

/-!
# Tests for representations of $\mathfrak{sl}_2$ by three operators

The zero triple satisfies the relations and gives the zero representation, whose triple is zero
again; and the adjoint action of $\mathfrak{sl}_2(\mathbb C)$ on itself, as an object of the
category of Lie modules, is the combination of the brackets with $e$, $f$ and $h$.
-/

namespace MathlibExt.LieAlgebra

open _root_.LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

/- The zero triple is allowed (no condition $H \ne 0$) and gives the zero representation. -/
example (V : Type) [AddCommGroup V] [Module ℂ V] :
    (sl2RepresentationEquiv V).symm ⟨(0, 0, 0), by simp⟩ = 0 := by
  refine LieHom.ext fun x => ?_
  rw [sl2RepresentationEquiv_spec.2.1]
  simp

/- The triple of the zero representation is the zero triple. -/
example (V : Type) [AddCommGroup V] [Module ℂ V] :
    (sl2RepresentationEquiv V 0).1 = (0, 0, 0) := by
  rw [sl2RepresentationEquiv_spec.1]
  rfl

/- The adjoint Lie module: the bracket of two traceless matrices through the three operators. -/
example (x y : sl (Fin 2) ℂ) :
    ⁅x, y⁆ = x.1 0 1 • ⁅single (0 : Fin 2) 1 (by decide) (1 : ℂ), y⁆ +
      x.1 1 0 • ⁅single (1 : Fin 2) 0 (by decide) (1 : ℂ), y⁆ +
      x.1 0 0 • ⁅singleSubSingle (0 : Fin 2) 1 (1 : ℂ), y⁆ :=
  sl2RepresentationEquiv_spec.2.2 (LieModuleCat.of ℂ (sl (Fin 2) ℂ) (sl (Fin 2) ℂ)) x y

end MathlibExt.LieAlgebra
