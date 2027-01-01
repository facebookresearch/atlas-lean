/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGInductionCoherenceModels

/-!
# Composition of induction on DG bimodules

The unit-normalized comparison between direct and iterated induction is a homotopy
equivalence of modules, natural for homogeneous morphisms of every degree.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted

open CategoryTheory Opposite CochainComplex.HomComplex
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.CategoryTheory.DGBimodulePushforwardModels
open MathlibExt.CategoryTheory.DGInductionCoherenceModels

universe u

variable {k : Type u} [Field k]

-- The two evaluations of each restricted cochain agree up to transport.
private theorem restrictionApp {A B : DGCat k} {f : A ⟶ B} (T : EnvelopingMap f)
    (R : RestrictionModel T.functor) {M N : RightModule k (enveloping B B)}
    {p : ℤ} (a : DGHom k p M N) (x : A) (y : Aᵒᵖ) :
    HEq (DGFunctor.dgApp k p (moduleIndex A A x y) (R.functor.dgMap p a))
      (DGFunctor.dgApp k p (moduleIndex B B (f.obj x) (op (f.obj y.unop))) a) := by
  have h := R.component_eq M N p a (moduleIndex A A x y)
  change HEq _ (DGFunctor.dgApp k p (op (T.functor.obj (op x, y.unop))) a) at h
  rw [T.object_eq] at h
  exact h

private theorem inverseTransport {X Y Z W : Cochains k} (i : X ≅ Y)
    {e : Y = Z} {e' : Z = W} {e'' : X = W}
    (h : i.hom ≫ eqToHom e ≫ eqToHom e' = eqToHom e'') :
    ∃ d : Y = X, i.inv = eqToHom d := by
  subst W Z Y
  simp only [eqToHom_refl, Category.comp_id] at h
  exact ⟨rfl, by rw [← Category.comp_id i.inv, ← h, i.inv_hom_id]; rfl⟩

private theorem transportSquare {X Y X' Y' : Cochains k} {p : ℤ}
    (a : DGHom k p X Y) (b : DGHom k p X' Y') (h : HEq a b)
    {i : X ⟶ X'} {j : Y ⟶ Y'} (hi : ∃ d, i = eqToHom d) (hj : ∃ d, j = eqToHom d) :
    dgComp k (X := X) (Y := X') (Z := Y') (Cochain.ofHom i) b (zero_add p) =
      dgComp k (X := X) (Y := Y) (Z := Y') a (Cochain.ofHom j) (add_zero p) := by
  obtain ⟨rfl, rfl⟩ := hi
  obtain ⟨rfl, rfl⟩ := hj
  cases h
  rw [eqToHom_refl, eqToHom_refl, ← dgId_linearHomComplex, ← dgId_linearHomComplex,
    dgId_dgComp, dgComp_dgId]

private theorem cycleApp {C : DGCat k} {M N : RightModule k C} (a : M ⟶ N) (x : Cᵒᵖ) :
    DGFunctor.dgApp k 0 x (moduleCycle a) = Cochain.ofHom (moduleComponent a x) := by
  rw [moduleCycle, DGFunctor.dgApp_homEquivDGCycles_apply]
  apply Cochain.ext₀
  intro r
  simp only [moduleComponent, Cocycle.homOf, Cocycle.mk, DGNatTrans.dgApp_eq_dgClosedHom,
    Cochain.ofHom_v]

variable {A B C : DGCat k} {f : A ⟶ B} {g : B ⟶ C}
  {Tf : EnvelopingMap f} {Tg : EnvelopingMap g} {Tfg : EnvelopingMap (f ≫ g)}
  {Rf : RestrictionModel Tf.functor} {Rg : RestrictionModel Tg.functor}
  {Rfg : RestrictionModel Tfg.functor}
  (Lf : ExtensionModel Tf.functor Rf) (Lg : ExtensionModel Tg.functor Rg)
  (Lfg : ExtensionModel Tfg.functor Rfg)
  (R : RestrictionCompositionModel f g Tf Tg Tfg Rf Rg Rfg)

private theorem restrictionNatural {M N : RightModule k (enveloping C C)}
    {p : ℤ} (a : DGHom k p M N) :
    dgComp k (moduleCycle (R.iso M).inv) (Rfg.functor.dgMap p a) (zero_add p) =
      dgComp k (Rf.functor.dgMap p (Rg.functor.dgMap p a)) (moduleCycle (R.iso N).inv)
        (add_zero p) := by
  apply DGFunctor.dgHom_ext k
  intro q
  let x : A := q.unop.1.unop
  let y : Aᵒᵖ := op q.unop.2
  have hi (P : RightModule k (enveloping C C)) :
      ∃ d, moduleComponent (R.iso P).inv q = eqToHom d := by
    have h := R.value_eq P x y
    simp only [restrictionValueIso, eqToIso.hom] at h
    exact inverseTransport ((moduleEvaluationFunctor q).mapIso (R.iso P)) h
  rw [DGFunctor.dgApp_dgComp, DGFunctor.dgApp_dgComp, cycleApp, cycleApp]
  refine transportSquare _ _ ?_ (hi M) (hi N)
  exact ((restrictionApp Tf Rf (Rg.functor.dgMap p a) x y).trans
    (restrictionApp Tg Rg a (f.obj x) (op (f.obj y.unop)))).trans
      (restrictionApp Tfg Rfg a x y).symm

private def atDegree {X Y : Cochains k} (e : X ≅ Y) (p : ℤ) : X.X p ≃ Y.X p :=
  ((HomologicalComplex.eval (ModuleCat k) (ComplexShape.up ℤ) p).mapIso e).toLinearEquiv.toEquiv

private theorem postCancel {D : DGCat k} {M N P : RightModule k D} (i : N ≅ P)
    {p : ℤ} (a : DGHom k p M N) :
    dgComp k (dgComp k a (moduleCycle i.hom) (add_zero p)) (moduleCycle i.inv) (add_zero p) =
      a := by
  rw [dgComp_assoc k a _ _ (add_zero p) (zero_add 0) (by omega : p + 0 + 0 = p)]
  simp only [moduleCycle, ← dgCompZero_def, ← DGFunctor.homEquivDGCycles_comp,
    i.hom_inv_id, DGFunctor.homEquivDGCycles_id, dgComp_dgId]

private def postIso {D : DGCat k} (M : RightModule k D) {N P : RightModule k D}
    (i : N ≅ P) (p : ℤ) : DGHom k p M N ≃ DGHom k p M P where
  toFun a := dgComp k a (moduleCycle i.hom) (add_zero p)
  invFun a := dgComp k a (moduleCycle i.inv) (add_zero p)
  left_inv := postCancel i
  right_inv := postCancel i.symm

private def iterated (M : DGDerivedModules k (enveloping A A))
    (P : RightModule k (enveloping C C)) (p : ℤ) :
    DGHom k p (Lg.functor.obj (Lf.functor.obj M)).obj P ≃ DGHom k p M.obj (Rfg.functor.obj P) :=
  (atDegree (Lg.homIso (Lf.functor.obj M) P) p).trans
    ((atDegree (Lf.homIso M (Rg.functor.obj P)) p).trans (postIso M.obj (R.iso P).symm p))

private theorem iterated_apply (M : DGDerivedModules k (enveloping A A))
    {P : RightModule k (enveloping C C)} {p : ℤ}
    (b : DGHom k p (Lg.functor.obj (Lf.functor.obj M)).obj P) :
    iterated Lf Lg R M P p b = dgComp k ((Lf.homIso M (Rg.functor.obj P)).hom.f p
      ((Lg.homIso (Lf.functor.obj M) P).hom.f p b)) (moduleCycle (R.iso P).inv) (add_zero p) :=
  rfl

private def mate (M : DGDerivedModules k (enveloping A A)) :
    { m : (Lfg.functor.obj M).obj ⟶ (Lg.functor.obj (Lf.functor.obj M)).obj //
      (Lfg.homIso M _).hom.f 0 (moduleCycle m) = compositionUnit Lf Lg R M } := by
  let P := (Lg.functor.obj (Lf.functor.obj M)).obj
  let e := Lfg.homIso M P
  let a := compositionUnit Lf Lg R M
  have ha : dgDifferential k 0 a = 0 := by
    apply (mem_dgCycles k).mp
    dsimp only [a, compositionUnit]
    rw [← dgCompZero_def, ← dgCompZero_def]
    exact dgCompZero_mem_dgCycles k ((mem_dgCycles k).mpr (Lf.unit_closed M))
      (dgCompZero_mem_dgCycles k
        (Rf.functor.dgMap_mem_dgCycles ((mem_dgCycles k).mpr (Lg.unit_closed _)))
        (DGFunctor.homEquivDGCycles k _ _ (R.iso P).inv).property)
  let c : dgCycles k (Lfg.functor.obj M).obj P := ⟨e.inv.f 0 a, by
    apply (mem_dgCycles k).mpr
    exact (congrArg (fun t => (ModuleCat.Hom.hom t) a) (e.inv.comm 0 (0 + 1))).trans
      ((congrArg (e.inv.f (0 + 1)).hom ha).trans (map_zero _))⟩
  refine ⟨(DGFunctor.homEquivDGCycles k _ _).symm c, ?_⟩
  unfold moduleCycle
  rw [Equiv.apply_symm_apply]
  exact (atDegree e 0).apply_symm_apply a

private theorem iterated_id (M : DGDerivedModules k (enveloping A A)) :
    iterated Lf Lg R M _ 0 (dgId k (Lg.functor.obj (Lf.functor.obj M)).obj) =
      compositionUnit Lf Lg R M := by
  rw [iterated_apply, Lg.hom_formula, Rg.functor.dgMap_dgId, dgComp_dgId, Lf.hom_formula]
  exact dgComp_assoc k _ _ _ rfl rfl rfl

-- Under the direct adjunction, precomposing with the comparison is iterated transposition.
private theorem precomp_mate (M : DGDerivedModules k (enveloping A A))
    {P : RightModule k (enveloping C C)} {p : ℤ}
    (b : DGHom k p (Lg.functor.obj (Lf.functor.obj M)).obj P) :
    (Lfg.homIso M P).hom.f p
      (dgComp k (moduleCycle (mate Lf Lg Lfg R M).val) b (zero_add p)) =
      iterated Lf Lg R M P p b := by
  rw [Lfg.target_naturality, (mate Lf Lg Lfg R M).property, ← iterated_id,
    iterated_apply, dgComp_assoc k _ _ _ rfl (zero_add p) (by omega : 0 + 0 + p = p),
    restrictionNatural, ← dgComp_assoc k _ _ _ (zero_add p) (add_zero p)
      (by omega : 0 + p + 0 = p), ← Lf.target_naturality, ← Lg.target_naturality,
    dgId_dgComp, iterated_apply]

private theorem mate_natural (M N : DGDerivedModules k (enveloping A A))
    (p : ℤ) (a : DGHom k p M N) :
    dgComp k (Lfg.functor.dgMap p a) (moduleCycle (mate Lf Lg Lfg R N).val) (add_zero p) =
      dgComp k (moduleCycle (mate Lf Lg Lfg R M).val)
        (Lg.functor.dgMap p (Lf.functor.dgMap p a)) (zero_add p) := by
  let P := (Lg.functor.obj (Lf.functor.obj N)).obj
  apply (atDegree (Lfg.homIso M P) p).injective
  change (Lfg.homIso M P).hom.f p _ = (Lfg.homIso M P).hom.f p _
  rw [DGFullSubcategory.dgComp_eq, precomp_mate, Lfg.source_naturality,
    (mate Lf Lg Lfg R N).property, ← iterated_id, iterated_apply,
    ← dgComp_assoc k _ _ _ (add_zero p) rfl
      (by omega : p + 0 + 0 = p), ← Lf.source_naturality M N _ p 0 p a,
    ← Lg.source_naturality (Lf.functor.obj M) (Lf.functor.obj N) _ p 0 p (Lf.functor.dgMap p a),
    dgComp_dgId, iterated_apply]

-- Invert the comparison strictly, so both homotopies can be zero.
private def strictEquivalence {D : DGCat k} {M N : RightModule k D} (m : M ⟶ N)
    (e : ∀ P : RightModule k D, DGHom k 0 N P ≃ DGHom k 0 M P)
    (he : ∀ (P : RightModule k D) (a : DGHom k 0 N P),
      dgComp k (moduleCycle m) a rfl = e P a) : ModuleHomotopyEquivalence m := by
  let b := (e M).symm (dgId k M)
  have hl : dgComp k (moduleCycle m) b rfl = dgId k M :=
    (he M b).trans ((e M).apply_symm_apply _)
  have hr : dgComp k b (moduleCycle m) rfl = dgId k N := by
    apply (e N).injective
    rw [← he, ← he, ← dgComp_assoc k _ _ _ rfl rfl rfl, hl, dgId_dgComp, dgComp_dgId]
  have hb := dgDifferential_eq_zero_of_dgComp_eq_dgId k
    ((mem_dgCycles k).mp (DGFunctor.homEquivDGCycles k _ _ m).property) rfl hl hr
  let c : dgCycles k N M := ⟨b, (mem_dgCycles k).mpr hb⟩
  let inv := (DGFunctor.homEquivDGCycles k _ _).symm c
  have hi : moduleCycle inv = b :=
    congrArg Subtype.val ((DGFunctor.homEquivDGCycles k _ _).apply_symm_apply c)
  rw [← hi] at hl hr
  refine ⟨inv, 0, 0, ?_, ?_⟩ <;>
    simp only [moduleCycle, DGFunctor.homEquivDGCycles_comp, dgCompZero_def, map_zero]
  · exact (sub_eq_zero.mpr hl).symm
  · exact (sub_eq_zero.mpr hr).symm

/-- Induction composition is the native adjunction transpose of the actual composite units. -/
public def dg_induction_composition (k : Type u) [Field k] (A B C : DGCat k)
    (f : A ⟶ B) (g : B ⟶ C) (Tf : EnvelopingMap f) (Tg : EnvelopingMap g)
    (Tfg : EnvelopingMap (f ≫ g)) (Rf : RestrictionModel Tf.functor)
    (Rg : RestrictionModel Tg.functor) (Rfg : RestrictionModel Tfg.functor)
    (Lf : ExtensionModel Tf.functor Rf) (Lg : ExtensionModel Tg.functor Rg)
    (Lfg : ExtensionModel Tfg.functor Rfg)
    (R : RestrictionCompositionModel f g Tf Tg Tfg Rf Rg Rfg) :
    InductionCompositionModel Lf Lg Lfg R where
  map M := (mate Lf Lg Lfg R M).val
  mate_eq M := (mate Lf Lg Lfg R M).property
  equivalence M := strictEquivalence _ (fun P =>
    (iterated Lf Lg R M P 0).trans (atDegree (Lfg.homIso M P) 0).symm) (by
      intro P a
      exact (atDegree (Lfg.homIso M P) 0).eq_symm_apply.mpr
        (precomp_mate Lf Lg Lfg R M a))
  naturality := mate_natural Lf Lg Lfg R

end WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted
