/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DGModuleBiproductDesc
import MathlibExt.AlgebraicGeometry.DGRelativeCYDiagramLedgerDgMoritaBarCounitPushoutDual
import MathlibExt.CategoryTheory.DGModuleBiproduct
import MathlibExt.CategoryTheory.DGModuleCone
import MathlibExt.CategoryTheory.DGSource.DGTensorProduct

/-!
# Testing the dual bar-counit map

Over a field, fix a bar-counit square and a homotopy pushout of that square. After augmentation,
the lifted comparison agrees as a cochain map with precomposition by the supplied total-cofiber
comparison into each swapped representable. The second test takes the identity cospan on the
one-object zero-Hom DG category over `ℚ`. It constructs the pushout witness and checks the
normalization at the unique object in degree zero.
-/

open CategoryTheory Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.CategoryTheory.DGModuleUniversalConeModels
open MathlibExt.CategoryTheory.DGRelativeCYDiagramLedger
open MathlibExt.Algebra.Homology.DGCategoryTraceModels
open WantedExt.AlgebraicGeometry.DGRelativeCYDiagramLedgerWanted

universe u

example (k : Type u) [Field k] (P : Cospan (k := k)) (S : NegativeTraceSystem k)
    (n : ℤ) (D : ModuleData P S n) (K : InductionData D) (B : BarCounitSquare D K)
    (Q : ModuleHomotopyPushout B.square) (x : P.Z) (y : P.Zᵒᵖ) :
    let A := dg_morita_bar_counit_pushout_dual k P S n D K B Q
    let w := moduleIndex P.Z P.Z x y
    moduleComponent A.comparison.map w ≫ moduleComponent A.coneDual.replacement.augmentation w ≫
      (A.coneDual.valueIso x y).hom =
      moduleComponent D.DZ.inverse.replacement.augmentation w ≫ (D.DZ.inverse.valueIso x y).hom ≫
        homPrecompose Q.comparison.map
          ((dgYoneda k (C := enveloping P.Z P.Z)).obj (op y.unop, x)) := by
  ext1 r
  exact (dg_morita_bar_counit_pushout_dual k P S n D K B Q).comparison.normalized x y r

open CategoryTheory.Limits CochainComplex.HomComplex
open scoped ZeroObject
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGModuleBiproductModels
open WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted

namespace ZeroCospanTest

noncomputable section

local instance unitZeroDG : DGCategory ℚ Unit where
  Hom _ _ := 0
  id _ := 0
  comp _ _ _ := 0
  id_comp _ _ := (isZero_zero (Cochains ℚ)).eq_of_tgt _ _
  comp_id _ _ := (isZero_zero (Cochains ℚ)).eq_of_tgt _ _
  assoc _ _ _ _ := (isZero_zero (Cochains ℚ)).eq_of_tgt _ _

private abbrev point : DGCat ℚ := DGCat.of ℚ Unit

private abbrev diagram : Cospan (k := ℚ) :=
  ⟨point, point, point, point, point, point, 𝟙 _, 𝟙 _, 𝟙 _, 𝟙 _, 𝟙 _, 𝟙 _, rfl⟩

private abbrev E := enveloping point point

private theorem zeroId (x : Eᵒᵖ) : dgId ℚ x = 0 := by
  have he : dgId (C := Unit) ℚ x.unop.2 = 0 := by
    change (_ : (0 : Cochains ℚ).X 0) = 0
    have hz := (HomologicalComplex.eval (ModuleCat ℚ) (ComplexShape.up ℤ) 0).map_isZero
      (isZero_zero (Cochains ℚ))
    exact (ModuleCat.subsingleton_of_isZero hz).elim _ _
  change dgId ℚ (op x.unop) = 0
  rw [dgId_op]
  refine (dgId_tensor (C := Unitᵒᵖ) (D := Unit) ℚ x.unop).trans ?_
  rw [he]
  exact dgTensorHom_zero (X := (x.unop : Unitᵒᵖ × Unit)) (Y := x.unop) (R := ℚ) _ _

-- A module over this enveloping category sends the zero DG identity to its own identity.
private theorem valueZero (M : RightModule ℚ E) (x : Eᵒᵖ) : IsZero (M.toEnrichedFunctor.obj x) := by
  have h := M.toEnrichedFunctor.dgMap_dgId x
  rw [zeroId, map_zero, dgId_linearHomComplex] at h
  apply (IsZero.iff_id_eq_zero _).2
  ext1 i
  exact (Cochain.ofHom_v _ i).symm.trans ((Cochain.congr_v h.symm i i (add_zero i)).trans
    (Cochain.zero_v i i (add_zero i)))

private theorem mapsEqual {M N : RightModule ℚ E} (f g : M ⟶ N) : f = g :=
  moduleMap_ext_of_components fun x ↦ (valueZero M x).eq_of_src _ _

private def zeroMap (M N : RightModule ℚ E) : M ⟶ N :=
  (DGFunctor.homEquivDGCycles ℚ M N).symm 0

-- Use the usual biproduct and cone. Their component modules are zero, so the computed
-- comparison is an isomorphism at every object.
private def pushout (T : ModuleHomotopySquare E) : ModuleHomotopyPushout T := by
  let P := dg_module_biproduct ℚ E T.topRight T.bottomLeft
  let L := coneModelOfMap (T.difference P)
  have hL : IsCofibrantModule L.module := fun N _ p _ f ↦ ⟨zeroMap _ N, mapsEqual _ f⟩
  let d := dg_diagram_biproduct_desc ℚ E _ _ _ P.toModuleBiproductModel T.right T.bottom
  have hb : dgDifferential ℚ (-1) T.cell = moduleCycle (T.difference P ≫ d.map) := by
    rw [T.cell_boundary, mapsEqual (T.top ≫ T.right) (T.left ≫ T.bottom), sub_self]
    let z := zeroMap T.topLeft.obj T.bottomRight.obj
    rw [mapsEqual (T.difference P ≫ d.map) z]
    exact (congrArg Subtype.val
      ((DGFunctor.homEquivDGCycles ℚ T.topLeft.obj T.bottomRight.obj).apply_symm_apply 0)).symm
  let f := zeroMap L.module T.bottomRight.obj
  refine ⟨P, ⟨L, hL⟩, d, hb, ⟨f, fun x r ↦ ?_⟩, fun x ↦ ?_⟩
  · exact ((HomologicalComplex.eval _ _ r).map_isZero (valueZero L.module x)).eq_of_src _ _
  · exact @quasiIso_of_isIso _ _ _ _ _ _ _ (moduleComponent f x)
      ((valueZero L.module x).isIso (valueZero T.bottomRight.obj x) _) _ _

/-- At the single object and in degree zero, the comparison induces the prescribed Hom map. -/
private theorem normalizedAtZero (S : NegativeTraceSystem ℚ) (D : ModuleData diagram S 0)
    (K : InductionData D) :
    let B : BarCounitSquare D K := ⟨mapsEqual _ _⟩
    let Q := pushout B.square
    let A := dg_morita_bar_counit_pushout_dual ℚ diagram S 0 D K B Q
    let w := moduleIndex point point () (op ())
    (moduleComponent A.comparison.map w).f 0 ≫
        (moduleComponent A.coneDual.replacement.augmentation w).f 0 ≫
        (A.coneDual.valueIso () (op ())).hom.f 0 =
      (moduleComponent D.DZ.inverse.replacement.augmentation w).f 0 ≫
        (D.DZ.inverse.valueIso () (op ())).hom.f 0 ≫
          (homPrecompose Q.comparison.map ((dgYoneda ℚ (C := E)).obj (op (), ()))).f 0 := by
  exact (dg_morita_bar_counit_pushout_dual ℚ diagram S 0 D K ⟨mapsEqual _ _⟩
    (pushout _)).comparison.normalized () (op ()) 0

end

end ZeroCospanTest
