/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ConstantGroupScheme
import MathlibExt.AlgebraicGeometry.GroupSchemes

/-!
# Tests for the characterization of group schemes

The examples use the constant group scheme on the integers under addition.
-/

namespace MathlibExtTest.AlgebraicGeometry.GroupSchemes

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open _root_.AlgebraicGeometry WantedExt.AlgebraicGeometry.GroupSchemes
open scoped MonObj

private noncomputable abbrev integerScheme (S : Scheme.{0}) : Over S :=
  Scheme.constant S (Multiplicative ℤ)

/-- The multiplication on the constant integer group scheme gives a group law on points. -/
example (S : Scheme.{0}) :
    hasGroupLawOnPoints (integerScheme S) μ[integerScheme S] :=
  ((groupSchemeCharacterization S).1 _ _).mpr ⟨inferInstance, rfl⟩

/-- A multiplication giving groups on points of the constant integer scheme admits
a scheme morphism satisfying the left inverse law. -/
example (S : Scheme.{0}) (m : integerScheme S ⊗ integerScheme S ⟶ integerScheme S)
    (h : hasGroupLawOnPoints (integerScheme S) m) :
    ∃ (e : 𝟙_ (Over S) ⟶ integerScheme S) (i : integerScheme S ⟶ integerScheme S),
      lift i (𝟙 _) ≫ m = toUnit _ ≫ e := by
  obtain ⟨g, rfl⟩ := ((groupSchemeCharacterization S).1 _ _).mp h
  let := g
  exact ⟨η, ι, GrpObj.left_inv _⟩

/-- Inversion on the constant integer group scheme preserves multiplication. -/
example (S : Scheme.{0}) :
    preservesMultiplication (Grp.mk (integerScheme S)) (Grp.mk (integerScheme S))
      ι[integerScheme S] := by
  have : IsCommMonObj (integerScheme S) := by
    apply (isCommMonObj_iff_isMulCommutative (integerScheme S)).mpr
    intro T
    refine ⟨⟨fun a b => (Scheme.constantHomEquiv S (Multiplicative ℤ) T).injective ?_⟩⟩
    rw [Scheme.constantHomEquiv_mul, Scheme.constantHomEquiv_mul, mul_comm]
  exact ((groupSchemeCharacterization S).2 _ _ _).mp inferInstance

/-- A multiplication-preserving endomorphism of the constant integer group scheme
commutes with inversion. -/
example (S : Scheme.{0}) (f : integerScheme S ⟶ integerScheme S)
    (h : preservesMultiplication (Grp.mk (integerScheme S)) (Grp.mk (integerScheme S)) f) :
    ι[integerScheme S] ≫ f = f ≫ ι[integerScheme S] := by
  let G := Grp.mk (integerScheme S)
  have : IsMonHom f := ((groupSchemeCharacterization S).2 G G f).mpr h
  exact GrpObj.inv_hom f

end MathlibExtTest.AlgebraicGeometry.GroupSchemes
