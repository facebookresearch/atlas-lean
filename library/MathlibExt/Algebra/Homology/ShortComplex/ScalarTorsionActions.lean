/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.ScalarTorsionCoinvariantSequence
public import MathlibExt.Algebra.Homology.ShortComplex.ScalarCokernelActions

/-!
# Original endomorphism actions on scalar torsion

Every original endomorphism commutes with an integer scalar map and therefore
acts on its native kernel. The inclusion characteristic gives the full ring
laws, with the original noncommutative order. Original commuting coefficient
squares preserve this torsion action without a supplied kernel isomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] (M : C) (n : ℤ)
local notation "a" => n • 𝟙 M

/-- The original object endomorphism induces its native action on scalar torsion. -/
def scalarTorsionCoefficient (r : End M) : kernel a ⟶ kernel a :=
  kernel.map a a r.asHom r.asHom (scalarEndomorphism_comm M n r)

/-- The torsion action retains its original kernel inclusion characteristic. -/
@[reassoc] theorem scalarTorsionCoefficient_ι (r : End M) :
    scalarTorsionCoefficient M n r ≫ kernel.ι a = kernel.ι a ≫ r.asHom := by
  simp only [scalarTorsionCoefficient, kernel.map, kernel.lift_ι]

/-- The original endomorphism ring acts on the actual scalar-torsion object. -/
def scalarTorsionEndRingHom : End M →+* End (kernel a) where
  toFun r := End.of (scalarTorsionCoefficient M n r)
  map_one' := by
    apply End.ext
    change scalarTorsionCoefficient M n 1 = 𝟙 _
    simp only [scalarTorsionCoefficient, End.one_asHom, kernel.map_id]
  map_mul' r s := by
    apply End.ext
    change scalarTorsionCoefficient M n (r * s) =
      scalarTorsionCoefficient M n s ≫ scalarTorsionCoefficient M n r
    apply (cancel_mono (kernel.ι a)).1
    simp only [Category.assoc, scalarTorsionCoefficient_ι,
      scalarTorsionCoefficient_ι_assoc, End.mul_asHom]
  map_zero' := by
    apply End.ext
    change scalarTorsionCoefficient M n 0 = 0
    have hz : (0 : End M).asHom = 0 := (End.addEquiv (X := M)).map_zero
    simp only [scalarTorsionCoefficient, hz, kernel.map_zero]
  map_add' r s := by
    apply End.ext
    change scalarTorsionCoefficient M n (r + s) =
      scalarTorsionCoefficient M n r + scalarTorsionCoefficient M n s
    apply (cancel_mono (kernel.ι a)).1
    have ha : (r + s).asHom = r.asHom + s.asHom := (End.addEquiv (X := M)).map_add r s
    simp only [Preadditive.add_comp, scalarTorsionCoefficient_ι,
      ha, Preadditive.comp_add]

/-- The bundled torsion action keeps exactly the original inclusion value. -/
@[reassoc] theorem scalarTorsionEndRingHom_ι (r : End M) :
    (scalarTorsionEndRingHom M n r).asHom ≫ kernel.ι a = kernel.ι a ≫ r.asHom :=
  scalarTorsionCoefficient_ι M n r

variable {N : C} (u : M ⟶ N)
local notation "b" => n • 𝟙 N

/-- Original object maps give the native scalar-torsion map. -/
def scalarTorsionOriginalMap : kernel a ⟶ kernel b :=
  kernel.map a b u u (by
    simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul,
      Category.id_comp, Category.comp_id])

/-- The original scalar-torsion map retains its inclusion characteristic. -/
@[reassoc] theorem scalarTorsionOriginalMap_ι :
    scalarTorsionOriginalMap M n u ≫ kernel.ι b = kernel.ι a ≫ u := by
  simp only [scalarTorsionOriginalMap, kernel.map, kernel.lift_ι]

/-- A primitive original coefficient square intertwines the actual scalar-torsion actions. -/
@[reassoc] theorem scalarTorsionCoefficient_naturality (r : End M) (s : End N)
    (hrs : r.asHom ≫ u = u ≫ s.asHom) :
    scalarTorsionCoefficient M n r ≫ scalarTorsionOriginalMap M n u =
      scalarTorsionOriginalMap M n u ≫ scalarTorsionCoefficient N n s := by
  apply (cancel_mono (kernel.ι b)).1
  simpa only [Category.assoc, scalarTorsionCoefficient_ι,
    scalarTorsionCoefficient_ι_assoc, scalarTorsionOriginalMap_ι,
    scalarTorsionOriginalMap_ι_assoc] using congrArg (fun a => kernel.ι (n • 𝟙 M) ≫ a) hrs

/-- A primitive coefficient unit acts invertibly on scalar torsion. -/
theorem scalarTorsionEndRingHom_isIso (r : End M) (hr : IsUnit r) :
    IsIso ((scalarTorsionEndRingHom M n r).asHom) :=
  (isUnit_iff_isIso _).1 (hr.map ((scalarTorsionEndRingHom M n).toMonoidHom))

end CategoryTheory.ShortComplex
