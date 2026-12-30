/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.SourceShiftFamilies

/-! # Evaluation on the generator of a shifted representable module -/

@[expose] public noncomputable section

open CategoryTheory Opposite MathlibExt.DGSource CochainComplex.HomComplex
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleShifts

namespace MathlibExt.CategoryTheory.DGModuleCells

universe u
variable {k : Type u} [CommRing k] {C : DGCat k}

/-- The representable module with its identity generator in degree `n`. -/
abbrev sphere (x : C) (n : ℤ) : RightModule k C :=
  (shiftModel (C := C) (DGFunctor.mk (dgRepresentable k x)) (-n)).module

/-- The identity at `x`, now in degree `n` of the shifted representable. -/
def generator (x : C) (n : ℤ) : ((sphere x n).toEnrichedFunctor.obj (op x)).X n :=
  (((dgHomComplex k x x).shiftFunctorObjXIso (-n) n 0 (by omega)).inv (dgId k x))

/-- The sphere generator is a cycle. -/
theorem generator_closed (x : C) (n : ℤ) :
    ((sphere x n).toEnrichedFunctor.obj (op x)).d n (n + 1) (generator x n) = 0 := by
  let K := dgHomComplex k x x
  change (K⟦-n⟧.d n (n + 1)) (((K.shiftFunctorObjXIso (-n) n 0 (by omega)).inv) (dgId k x)) = 0
  rw [CochainComplex.shiftFunctor_obj_d']
  change (-n).negOnePow • K.d (n + -n) (n + 1 + -n)
    ((K.shiftFunctorObjXIso (-n) n 0 (by omega)).inv (dgId k x)) = 0
  suffices h : K.d (n + -n) (n + 1 + -n)
      ((K.XIsoOfEq (show n + -n = 0 by omega)).inv (dgId k x)) = 0 by
    rw [show K.shiftFunctorObjXIso (-n) n 0 (by omega) = K.XIsoOfEq (by omega) from rfl]
    exact (congrArg ((-n).negOnePow • ·) h).trans (smul_zero _)
  rw [← ModuleCat.comp_apply, HomologicalComplex.XIsoOfEq_inv_comp_d]
  have hd (j : ℤ) (hj : j = 1) : K.d 0 j (dgId k x) = 0 := by
    subst j
    exact dgDifferential_dgId k x
  exact hd _ (by omega)

/-- Reindexing natural families by source translation is an equivalence. -/
def reindexFamilies (P M : RightModule k C) (d s r : ℤ) (h : d + s = r) :
    P.natTransSubmodule M d ≃ (shiftModel P s).module.natTransSubmodule M r :=
  (Equiv.piCongrRight (fun x ↦ sourceReindex (K := P.toEnrichedFunctor.obj x)
    (L := M.toEnrichedFunctor.obj x) d s r h)).subtypeEquiv fun b ↦
      DGFunctor.mem_natTransSubmodule.trans ((sourceReindex_natural (P := P) (M := M)
        (b := b) (h := h)).symm.trans DGFunctor.mem_natTransSubmodule.symm)

/-- Translation of the source on homogeneous module morphisms. -/
def reindexHom (P M : RightModule k C) (d s r : ℤ) (h : d + s = r) :
    DGHom k d P M ≃ DGHom k r (shiftModel P s).module M :=
  (DGFunctor.dgHomEquiv k P M d).toEquiv.trans ((reindexFamilies P M d s r h).trans
    (DGFunctor.dgHomEquiv k _ M r).symm.toEquiv)

/-- The reindexed homogeneous map is the reindexed cochain at every object. -/
theorem reindexHom_app {P M : RightModule k C} {d s r : ℤ} (h : d + s = r) (a : DGHom k d P M)
    (y : Cᵒᵖ) : DGFunctor.dgApp k r y (reindexHom P M d s r h a) =
      sourceReindex d s r h (DGFunctor.dgApp k d y a) := by
  rw [DGFunctor.dgApp_apply k a y]
  exact DGFunctor.dgApp_dgHomEquiv_symm_apply k _ y

/-- Giving a degree-`r` map out of the degree-`n` sphere amounts to giving one coefficient
in degree `n+r`. -/
def sphereHom (x : C) (n r : ℤ) (M : RightModule k C) :
    (M.toEnrichedFunctor.obj (op x)).X (n + r) ≃ DGHom k r (sphere x n) M :=
  (dgRepresentableHomEquiv k x M.toEnrichedFunctor (n + r)).symm.toEquiv.trans
    (reindexHom _ M (n + r) (-n) r (by omega))

/-- Evaluation of a homogeneous map on the single free generator. -/
def readGenerator {M : RightModule k C} {x : C} {n r : ℤ} (a : DGHom k r (sphere x n) M) :
    (M.toEnrichedFunctor.obj (op x)).X (n + r) :=
  (DGFunctor.dgApp k r (op x) a : Cochain _ _ r).v n (n + r) rfl (generator x n)

/-- The identification with an arbitrary coefficient is evaluation on the identity generator. -/
theorem readGenerator_sphereHom (x : C) (n r : ℤ) (M : RightModule k C)
    (v : (M.toEnrichedFunctor.obj (op x)).X (n + r)) :
    readGenerator (sphereHom x n r M v) = v := by
  let H : RightModule k C := ⟨dgRepresentable k x⟩
  let a : DGHom k (n + r) H M := (dgRepresentableHomEquiv k x M.toEnrichedFunctor _).symm v
  let K := dgHomComplex k x x
  let c : Cochain K (M.toEnrichedFunctor.obj (op x)) (n + r) := DGFunctor.dgApp k (n + r) (op x) a
  have hdeg : n + r + -n = r := by omega
  have h₁ : (sourceReindex (n + r) (-n) r hdeg c).v n (n + r) rfl =
      (K.shiftFunctorObjXIso (-n) n 0 (by omega)).hom ≫ c.v 0 (n + r) (zero_add _) := by
    have e (i : ℤ) (hi : i = n + -n) : (sourceReindex (n + r) (-n) r hdeg c).v n (n + r) rfl =
        (K.shiftFunctorObjXIso (-n) n i hi).hom ≫ c.v i (n + r) (by omega) := by
      subst i
      rw [sourceReindex_v]
      simp [CochainComplex.shiftFunctorObjXIso]
    exact e 0 (by omega)
  let ev (z : Cochain (K⟦-n⟧) (M.toEnrichedFunctor.obj (op x)) r) :=
    (z.v n (n + r) rfl).hom (generator x n)
  refine (congrArg ev (reindexHom_app (P := H) hdeg a (op x))).trans ?_
  refine (CategoryTheory.congr_fun h₁ (generator x n)).trans ?_
  have e : (K.shiftFunctorObjXIso (-n) n 0 (by omega)).hom (generator x n) = dgId k x :=
    Iso.inv_hom_id_apply _ _
  change (c.v 0 (n + r) (zero_add _)) ((K.shiftFunctorObjXIso (-n) n 0 (by omega)).hom
    (generator x n)) = v
  rw [e]
  exact (dgRepresentableHomEquiv_apply k x M.toEnrichedFunctor a).symm.trans
    (LinearEquiv.apply_symm_apply _ v)

/-- Evaluation on the generator is injective in every degree. -/
theorem readGenerator_injective (x : C) (n r : ℤ) (M : RightModule k C) :
    Function.Injective (readGenerator : DGHom k r (sphere x n) M → _) := by
  intro a b h
  obtain ⟨v, rfl⟩ := (sphereHom x n r M).surjective a
  obtain ⟨w, rfl⟩ := (sphereHom x n r M).surjective b
  exact congrArg _ ((readGenerator_sphereHom x n r M v).symm.trans
    (h.trans (readGenerator_sphereHom x n r M w)))

end MathlibExt.CategoryTheory.DGModuleCells
