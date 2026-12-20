/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.DerivedSingleZeroClass
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# A nonzero reduction class in derived degree-zero cohomology

The integer-linear map `ℤ → ZMod 9` sends `1` to `3`. Its canonical derived
class for the identity functor is nonzero, and the degree-zero projection
recovers that map. Multiplication by `3` on the residue coefficient
kills this class. This is a statement in the category of integer modules.
-/

@[expose] public section

namespace CategoryTheory.Functor

open Limits

universe w

variable [HasDerivedCategory.{w} (ModuleCat ℤ)] [EnoughInjectives (ModuleCat ℤ)]

/-- The integer coefficient module. -/
abbrev sourceCoefficient := ModuleCat.of ℤ ℤ
/-- The integer module with coefficients in `ZMod 9`. -/
abbrev residueCoefficient := ModuleCat.of ℤ (ZMod 9)

/-- The integer-linear coefficient map whose value at one is `3 mod 9`. -/
def integralModNineThree : sourceCoefficient ⟶ residueCoefficient :=
  ModuleCat.ofHom
    { toFun := fun n => (n : ZMod 9) * 3
      map_add' := by intro m n; simp [add_mul]
      map_smul' := by intro m n; simp [smul_eq_mul, mul_assoc] }

/-- Evaluation at one fixes the nonzero coefficient value. -/
theorem integralModNineThree_one : integralModNineThree.hom (1 : ℤ) = (3 : ZMod 9) := by
  change (1 : ZMod 9) * 3 = 3
  norm_num

/-- The coefficient map is nonzero because its value at one is nonzero. -/
theorem integralModNineThree_ne_zero : integralModNineThree ≠ 0 := by
  intro h
  have hv := congrArg (fun f : sourceCoefficient ⟶ residueCoefficient => f.hom (1 : ℤ)) h
  rw [integralModNineThree_one] at hv
  norm_num at hv

/-- The degree-zero derived cohomology class of the reduction
map, transported through the canonical identity-functor comparison. -/
noncomputable def integralModNineDerivedClass :
    sourceCoefficient ⟶ (DerivedCategory.Plus.homologyFunctor (ModuleCat ℤ) 0).obj
      ((𝟭 (ModuleCat ℤ)).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor (ModuleCat ℤ) 0).obj residueCoefficient)) :=
  (𝟭 (ModuleCat ℤ)).derivedSingleZeroClass residueCoefficient integralModNineThree

/-- The canonical projection recovers the coefficient map exactly. -/
theorem integralModNineDerivedClass_projection :
    integralModNineDerivedClass ≫
      (𝟭 (ModuleCat ℤ)).rightDerivedFunctorPlusZeroIso.hom.app residueCoefficient =
        integralModNineThree :=
  (𝟭 (ModuleCat ℤ)).derivedSingleZeroClass_projection residueCoefficient integralModNineThree

/-- The nonzero value survives in the derived-single class. -/
theorem integralModNineDerivedClass_ne_zero : integralModNineDerivedClass ≠ 0 :=
  (𝟭 (ModuleCat ℤ)).derivedSingleZeroClass_ne_zero residueCoefficient
    integralModNineThree integralModNineThree_ne_zero

/-- Multiplication by `3` on the residue coefficient module. -/
def modNineMultiplyThree : residueCoefficient ⟶ residueCoefficient :=
  ModuleCat.ofHom
    { toFun := fun x => x * 3
      map_add' := by intro x y; simp [add_mul]
      map_smul' := by intro m x; simp [smul_eq_mul, mul_assoc] }

/-- The literal coefficient transition kills the reduction class because
`3 · 3 = 0` in `ZMod 9`. -/
theorem integralModNineThree_multiplyThree :
    integralModNineThree ≫ modNineMultiplyThree = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro n
  change ((n : ZMod 9) * 3) * 3 = 0
  calc
    ((n : ZMod 9) * 3) * 3 = (n : ZMod 9) * (3 * 3) := by rw [mul_assoc]
    _ = 0 := by norm_num

/-- The induced derived cohomology map also kills the transported
class, by the coefficient naturality equation. -/
theorem integralModNineDerivedClass_multiplyThree :
    integralModNineDerivedClass ≫
      (DerivedCategory.Plus.homologyFunctor (ModuleCat ℤ) 0).map
        ((𝟭 (ModuleCat ℤ)).rightDerivedFunctorPlus.map
          ((DerivedCategory.Plus.singleFunctor (ModuleCat ℤ) 0).map modNineMultiplyThree)) = 0 := by
  dsimp only [integralModNineDerivedClass]
  rw [(𝟭 (ModuleCat ℤ)).derivedSingleZeroClass_naturality]
  simp only [Functor.id_map, integralModNineThree_multiplyThree, derivedSingleZeroClass,
    Limits.zero_comp]

end CategoryTheory.Functor
