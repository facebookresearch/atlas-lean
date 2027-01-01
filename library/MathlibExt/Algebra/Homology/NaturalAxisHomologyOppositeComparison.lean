/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.Algebra.Homology.Opposite
public import MathlibExt.Algebra.Homology.NaturalAxisHomologyComparison

/-!
# Opposite naturality for the homology of resolution-axis functors

The native comparison on the natural resolution axis gives a comparison on
opposite complexes. The two preservation witnesses are explicit parameters.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite HomologicalComplex

namespace HomologicalComplex₂

local notation "cN" => ComplexShape.down ℕ
local notation "cZ" => ComplexShape.down ℤ

private theorem mapOppositeSquare {D E : Type*} [Category* D] [Category* E]
    (F : Dᵒᵖ ⥤ E) {W S T Z : D}
    (f : W ⟶ S) (u : W ⟶ T) (v : S ⟶ Z) (g : T ⟶ Z)
    (h : f ≫ v = u ≫ g) :
    F.map v.op ≫ F.map f.op = F.map g.op ≫ F.map u.op := by
  have hOp : F.map (f ≫ v).op = F.map (u ≫ g).op :=
    congrArg (fun a : W ⟶ Z => F.map a.op) h
  exact Eq.trans (F.map_comp v.op f.op).symm (Eq.trans hOp (F.map_comp g.op u.op))

variable {A D : Type*} [Category* A] [Category* D] [Abelian A] [Abelian D]

/-- The canonical homology comparison after taking the opposite of the axis complex. -/
def unopMappedNaturalAxisHomologyIso (F : ChainComplex A ℕ ⥤ ChainComplex Dᵒᵖ ℕ)
    [hZero : F.PreservesZeroMorphisms] (I : HomologicalComplex₂ A cZ cN) (q : ℤ)
    (hF : ∀ n : ℕ, (naturalAxisEval F n).PreservesLeftHomologyOf (I.sc q)) :
    (F.obj (I.homology q)).unop ≅ (mappedNaturalAxisHomology F I q).unop :=
  (unopFunctor D cN).mapIso
    (@mappedNaturalAxisHomologyIso A Dᵒᵖ inferInstance inferInstance inferInstance inferInstance
      F hZero I q hF).op

/-- The opposite comparison uses the same native horizontal homology naturality square. -/
theorem unopMappedNaturalAxisHomologyIso_naturality
    {F G : ChainComplex A ℕ ⥤ ChainComplex Dᵒᵖ ℕ}
    [hFZero : F.PreservesZeroMorphisms] [hGZero : G.PreservesZeroMorphisms]
    (a : F ⟶ G) (I : HomologicalComplex₂ A cZ cN) (q : ℤ)
    (hF : ∀ n : ℕ, (naturalAxisEval F n).PreservesLeftHomologyOf (I.sc q))
    (hG : ∀ n : ℕ, (naturalAxisEval G n).PreservesLeftHomologyOf (I.sc q)) :
    (unopMappedNaturalAxisHomologyIso G I q hG).hom ≫
        (unopFunctor D cN).map (mappedNaturalAxisHomologyMap a I q).op =
      (unopFunctor D cN).map (a.app (I.homology q)).op ≫
        (unopMappedNaturalAxisHomologyIso F I q hF).hom := by
  let L := mappedNaturalAxisHomology F I q
  let M := mappedNaturalAxisHomology G I q
  let H := I.homology q
  let eF : L ≅ F.obj H :=
    @mappedNaturalAxisHomologyIso A Dᵒᵖ inferInstance inferInstance inferInstance inferInstance
      F hFZero I q hF
  let eG : M ≅ G.obj H :=
    @mappedNaturalAxisHomologyIso A Dᵒᵖ inferInstance inferInstance inferInstance inferInstance
      G hGZero I q hG
  let f : L ⟶ M := mappedNaturalAxisHomologyMap a I q
  let g : F.obj H ⟶ G.obj H := a.app H
  have h : f ≫ eG.hom = eF.hom ≫ g :=
    @mappedNaturalAxisHomologyIso_naturality A Dᵒᵖ
      inferInstance inferInstance inferInstance inferInstance F G hFZero hGZero a I q hF hG
  exact mapOppositeSquare (unopFunctor D cN) f eF.hom eG.hom g h

end HomologicalComplex₂
