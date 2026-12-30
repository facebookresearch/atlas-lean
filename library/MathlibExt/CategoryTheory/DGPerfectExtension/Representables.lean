/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGPerfectExtension.ModuleMaps
public import MathlibExt.CategoryTheory.DGPerfectExtension.CellRealization

/-!
# Scalar extension on representable modules

For a DG functor `f : C ⟶ D` and any given extension model along `f`, the extension of the right
module represented by `c` is isomorphic to the right module represented by `f.obj c`.
-/

public noncomputable section

open CategoryTheory Opposite MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open CochainComplex.HomComplex

namespace MathlibExt.DGPerfectExtension

universe u
variable {k : Type u} [CommRing k] {C D : DGCat k} {f : C ⟶ D} {R : RestrictionModel f}

private def cyclesEquiv {X Y : Cochains k} (e : X ≅ Y) : cycles X ≃ cycles Y where
  toFun := onCycles e.hom
  invFun := onCycles e.inv
  left_inv a := Subtype.ext <| congrArg (fun g : X ⟶ X => (g.f 0) a.val) e.hom_inv_id
  right_inv a := Subtype.ext <| congrArg (fun g : Y ⟶ Y => (g.f 0) a.val) e.inv_hom_id

private def adjOnHom (L : ExtensionModel f R) (M : DGDerivedModules k C) (N : RightModule k D) :
    ((L.functor.obj M).obj ⟶ N) ≃ (M.obj ⟶ R.functor.obj N) :=
  (DGFunctor.homEquivDGCycles k _ _).trans <| (cycleCoordinates _ _).trans <|
    (cyclesEquiv (L.homIso M N)).trans <| (cycleCoordinates _ _).symm.trans
      (DGFunctor.homEquivDGCycles k _ _).symm

private def restrictMap (R : RestrictionModel f) {M N : RightModule k D} (m : M ⟶ N) :
    R.functor.obj M ⟶ R.functor.obj N :=
  (DGFunctor.homEquivDGCycles k _ _).symm ⟨R.functor.dgMap 0 (asCycle m).val,
    (mem_dgCycles k).mpr (R.functor.dgDifferential_dgMap_eq_zero ((mem_dgCycles k).mp
      (asCycle m).property))⟩

private theorem restrictMap_cycle {M N : RightModule k D} (m : M ⟶ N) :
    (asCycle (restrictMap R m)).val = R.functor.dgMap 0 (asCycle m).val :=
  congrArg Subtype.val ((DGFunctor.homEquivDGCycles k _ _).apply_symm_apply _)

private theorem adjOnHom_cycle (L : ExtensionModel f R) (M : DGDerivedModules k C)
    {N : RightModule k D} (m : (L.functor.obj M).obj ⟶ N) :
    (asCycle (adjOnHom L M N m)).val = (L.homIso M N).hom.f 0 (asCycle m).val :=
  congrArg Subtype.val ((DGFunctor.homEquivDGCycles k _ _).apply_symm_apply _)

private theorem adjOnHom_comp (L : ExtensionModel f R) (M : DGDerivedModules k C)
    {N P : RightModule k D} (a : (L.functor.obj M).obj ⟶ N) (b : N ⟶ P) :
    adjOnHom L M P (a ≫ b) = adjOnHom L M N a ≫ restrictMap R b := by
  apply (DGFunctor.homEquivDGCycles k _ _).injective
  apply Subtype.ext
  change (asCycle _).val = (asCycle _).val
  rw [adjOnHom_cycle, DGFunctor.homEquivDGCycles_comp, DGFunctor.homEquivDGCycles_comp]
  simpa only [dgCompZero_def, ← adjOnHom_cycle, ← restrictMap_cycle] using
    L.target_naturality M N P 0 0 0 (asCycle a).val (asCycle b).val rfl

private theorem valueEq (R : RestrictionModel f) (N : RightModule k D) (x : Cᵒᵖ) :
    (R.functor.obj N).toEnrichedFunctor.obj x = N.toEnrichedFunctor.obj (op (f.obj x.unop)) :=
  congrArg (fun W : RightModule k C => W.toEnrichedFunctor.obj x) (R.object_eq N)

private theorem component_conj {K K' H H' : Cochains k} (s : K = K') (t : H = H')
    (a : Cochain K H 0) (b : Cochain K' H' 0) (hab : HEq a b) (j : ℤ) :
    a.v j j (add_zero j) ≫ (eqToHom t).f j = (eqToHom s).f j ≫ b.v j j (add_zero j) := by
  subst K'
  subst H'
  cases hab
  simp

private theorem restrictMap_component {M N : RightModule k D} (m : M ⟶ N) (x : Cᵒᵖ) :
    moduleComponent (restrictMap R m) x ≫ eqToHom (valueEq R N x) =
      eqToHom (valueEq R M x) ≫ moduleComponent m (op (f.obj x.unop)) := by
  have h := R.component_eq M N 0 (asCycle m).val x
  rw [← restrictMap_cycle, asCycle_app, asCycle_app] at h
  ext1 j
  exact component_conj (valueEq R M x) (valueEq R N x) _ _ h j

private def generatorHom (L : ExtensionModel f R) (c : C) (N : RightModule k D) :
    ((L.functor.obj (generator c)).obj ⟶ N) ≃ ((dgYoneda k).obj (f.obj c) ⟶ N) :=
  (adjOnHom L (generator c) N).trans <| (dgYonedaEquiv c (R.functor.obj N).toEnrichedFunctor).trans
    <| (cyclesEquiv (eqToIso (valueEq R N (op c)))).trans
      (dgYonedaEquiv (f.obj c) N.toEnrichedFunctor).symm

private theorem generatorHom_value (L : ExtensionModel f R) (c : C) {N : RightModule k D}
    (a : (L.functor.obj (generator c)).obj ⟶ N) :
    (dgYonedaEquiv (f.obj c) N.toEnrichedFunctor (generatorHom L c N a)).val =
      (eqToHom (valueEq R N (op c))).f 0
        (dgYonedaEquiv c (R.functor.obj N).toEnrichedFunctor
          (adjOnHom L (generator c) N a)).val := by
  exact congrArg Subtype.val ((dgYonedaEquiv (f.obj c) N.toEnrichedFunctor).apply_symm_apply
    (onCycles (eqToHom (valueEq R N (op c)))
      (dgYonedaEquiv c (R.functor.obj N).toEnrichedFunctor (adjOnHom L (generator c) N a))))

private theorem generatorHom_comp (L : ExtensionModel f R) (c : C) {N P : RightModule k D}
    (a : (L.functor.obj (generator c)).obj ⟶ N) (b : N ⟶ P) :
    generatorHom L c P (a ≫ b) = generatorHom L c N a ≫ b := by
  let y := op (f.obj c)
  let x := op c
  let t := dgYonedaEquiv c (R.functor.obj N).toEnrichedFunctor (adjOnHom L (generator c) N a)
  let pull := fun m : (generator c).obj ⟶ R.functor.obj P =>
    (eqToHom (valueEq R P x)).f 0 (dgYonedaEquiv c (R.functor.obj P).toEnrichedFunctor m).val
  let u := (eqToHom (valueEq R N x)).f 0 t.val
  apply (dgYonedaEquiv (f.obj c) P.toEnrichedFunctor).injective
  apply Subtype.ext
  calc
    _ = pull (adjOnHom L (generator c) P (a ≫ b)) := generatorHom_value L c _
    _ = pull (adjOnHom L (generator c) N a ≫ restrictMap R b) :=
      congrArg pull (adjOnHom_comp L (generator c) a b)
    _ = (eqToHom (valueEq R P x)).f 0 ((moduleComponent (restrictMap R b) x).f 0 t.val) :=
      congrArg ((eqToHom (valueEq R P x)).f 0) (dgYonedaEquiv_comp_coe c _ (restrictMap R b))
    _ = (moduleComponent b y).f 0 u :=
      congrArg (fun s : (R.functor.obj N).toEnrichedFunctor.obj x ⟶ P.toEnrichedFunctor.obj y =>
        s.f 0 t.val) (restrictMap_component b x)
    _ = _ := (congrArg ((moduleComponent b y).f 0) (generatorHom_value L c a).symm).trans
      (dgYonedaEquiv_comp_coe (f.obj c) (generatorHom L c N a) b).symm

/-- The extension of a Yoneda module is represented by the image object. -/
def extensionRepresentable (L : ExtensionModel f R) (c : C) :
    (L.functor.obj (generator c)).obj ≅ (dgYoneda k).obj (f.obj c) where
  hom := (generatorHom L c _).symm (𝟙 _)
  inv := generatorHom L c _ (𝟙 _)
  hom_inv_id := by
    apply (generatorHom L c _).injective
    rw [generatorHom_comp, Equiv.apply_symm_apply, Category.id_comp]
  inv_hom_id := by
    rw [← generatorHom_comp, Category.id_comp, Equiv.apply_symm_apply]

/-- The comparison from the Yoneda module to the module of its embedded one-term cell. -/
@[expose] def intoCell (c : C) : (dgYoneda k).obj c ⟶
    realization (rawCellEmbedding C) ((rawCellEmbedding C).obj c) :=
  (dgYonedaEquiv c _).symm ⟨dgId k ((rawCellEmbedding C).obj c),
    dgDifferential_dgId k ((rawCellEmbedding C).obj c)⟩

/-- At an object the generator comparison is the Hom map of the cell embedding. -/
theorem intoCell_component (c y : C) :
    moduleComponent (intoCell c) (op y) = (rawCellEmbedding C).map y c := by
  ext1 n
  refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
  change DGHom k n y c at a
  let X := (rawCellEmbedding C).obj c
  let Y := (rawCellEmbedding C).obj y
  let W := realization (rawCellEmbedding C) X
  let x : cycles (W.toEnrichedFunctor.obj (op c)) := ⟨dgId k X, dgDifferential_dgId k X⟩
  refine (dgApp_dgYonedaEquiv_symm_v c W.toEnrichedFunctor x a).trans ?_
  change ((((rawCellEmbedding C).op.comp (Cochains k) (dgRepresentable k X)).dgMap n
    (X := op c) (Y := op y) a : Cochain _ _ n).v 0 n (zero_add n)).hom x.val = _
  erw [EnrichedFunctor.comp_dgMap, EnrichedFunctor.op_dgMap]
  change (((dgRepresentable k X).dgMap n (X := op X) (Y := op Y) ((rawCellEmbedding C).dgMap n a) :
    Cochain _ _ n).v 0 n (zero_add n)).hom (dgId k X) = _
  rw [dgRepresentable_dgMap]
  exact (dgPrecomp_v k X ((rawCellEmbedding C).dgMap n a) 0 n (zero_add n) (dgId k X)).trans
    ((dgComp_dgId k _).trans ((rawCellEmbedding C).dgMap_apply a))

/-- The embedding into shifts, finite sums and zero twists is an isomorphism on Hom complexes. -/
theorem embedding_iso (y c : C) : IsIso ((rawCellEmbedding C).map y c) := by
  change IsIso (((DGShiftClosure.ι k).map y c ≫ (DGAdditiveClosure.embedding k).map _ _) ≫
    (DGTwistedObject.embedding k).map _ _)
  infer_instance

end MathlibExt.DGPerfectExtension
