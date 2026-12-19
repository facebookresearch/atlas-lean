/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleRepresentable

/-!
Consumer checks for represented module presheaves, with independent scalar and module value
universes over a possibly noncommutative represented ring: the represented action and addition on
generalized points, their dependence on the parameter object, both distributivity laws, and
the semilinear equivalence with its inverse.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open scoped MonObj AddMonObj RingObj ModObj ModuleObj

universe wM wR v u

namespace ModuleRepresentableTest

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R M : C) (A : Cᵒᵖ ⥤ RingCat.{wR}) (P : PresheafOfModules.{wM} A)
  (α : (A ⋙ forget RingCat).RepresentableBy R)
  (β : (P.presheaf ⋙ forget Ab).RepresentableBy M)

example {X : C} (r : X ⟶ R) (x : X ⟶ M) :
    β.homEquiv' (lift r x ≫ ModuleObj.representedScalarAction R M A P α β) =
      α.homEquiv' r • β.homEquiv' x :=
  ModuleObj.homEquiv_representedScalarAction R M A P α β r x

/-- Both distributivity laws, read through the representations. -/
example {X : C} (r s : X ⟶ R) (x y : X ⟶ M) :
    letI := RingObj.ofRepresentableBy R A α
    letI := ModuleObj.ofRepresentableBy R M A P α β
    β.homEquiv' (r • (x + y)) = α.homEquiv' r • β.homEquiv' x + α.homEquiv' r • β.homEquiv' y ∧
      β.homEquiv' ((r + s) • x) =
        α.homEquiv' r • β.homEquiv' x + α.homEquiv' s • β.homEquiv' x := by
  let := RingObj.ofRepresentableBy R A α
  let := ModuleObj.ofRepresentableBy R M A P α β
  constructor
  · rw [smul_add, ModuleObj.homEquiv_add, ModuleObj.homEquiv_smul, ModuleObj.homEquiv_smul]
  · rw [add_smul, ModuleObj.homEquiv_add, ModuleObj.homEquiv_smul, ModuleObj.homEquiv_smul]

example (X : C) (x : X ⟶ M) (y : P.presheaf.obj (op X)) :
    letI := RingObj.ofRepresentableBy R A α
    letI := ModuleObj.ofRepresentableBy R M A P α β
    ModuleObj.homSemilinearEquiv R M A P α β X x = β.homEquiv' x ∧
      (ModuleObj.homSemilinearEquiv R M A P α β X).symm y = β.homEquiv'.symm y := by
  let := RingObj.ofRepresentableBy R A α
  let := ModuleObj.ofRepresentableBy R M A P α β
  exact ⟨rfl, rfl⟩

/-- The represented action at a restricted parameter is the restriction of the represented
action: `β((f ≫ r) • (f ≫ x)) = P(f)(α(r) • β(x))`. -/
example {X Y : C} (f : Y ⟶ X) (r : X ⟶ R) (x : X ⟶ M) :
    letI := RingObj.ofRepresentableBy R A α
    letI := ModuleObj.ofRepresentableBy R M A P α β
    β.homEquiv' ((f ≫ r) • (f ≫ x)) = P.presheaf.map f.op (α.homEquiv' r • β.homEquiv' x) := by
  let := RingObj.ofRepresentableBy R A α
  let := ModuleObj.ofRepresentableBy R M A P α β
  rw [← ModObj.comp_smul, β.homEquiv'_comp, ModuleObj.homEquiv_smul]

example :
    letI := RingObj.ofRepresentableBy R A α
    (ModuleObj.catOfRepresentableBy R M A P α β).X = M := rfl

end ModuleRepresentableTest
