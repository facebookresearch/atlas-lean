/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence.Layers
public import MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels

/-!
# Cohomology bounds from a perfect DG module

Suppose a DG functor from right modules to cochain complexes sends objectwise
quasi-isomorphisms to quasi-isomorphisms and has cohomology bounded above on each
representable. Its values on finite cells and their retracts in the module localization
then have cohomology bounded above.
-/

@[expose] public noncomputable section

namespace MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence

open _root_.CategoryTheory Limits Opposite CochainComplex.HomComplex
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels

set_option backward.isDefEq.respectTransparency false

universe u

variable {k : Type u} [CommRing k] {E : DGCat k}

private abbrev twistedModule (A : TwistedCells E) : RightModule k E :=
  ⟨(rawCellEmbedding E).op.comp (Cochains k) (dgRepresentable k A)⟩

private def twistedMap {A B : TwistedCells E} (n : ℤ) :
    DGHom k n A B →ₗ[k] DGHom k n (twistedModule A) (twistedModule B) :=
  (DGFunctor.dgHomEquiv k _ _ n).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict (DGFunctor.natTransSubmodule (twistedModule A) (twistedModule B) n)
      (LinearMap.pi fun x : Eᵒᵖ ↦ dgPostcomp k ((rawCellEmbedding E).op.obj x) n)
      (by
        intro f
        rw [DGFunctor.mem_natTransSubmodule, DGFunctor.isNatural_def]
        intro x y p m g h₁ h₂
        simp only [twistedModule, EnrichedFunctor.comp_dgMap]
        exact dgComp_dgMap_dgPostcomp k ((rawCellEmbedding E).op.dgMap p g) f h₁ h₂)

private lemma twistedMap_app {A B : TwistedCells E} {n : ℤ} (f : DGHom k n A B) (x : Eᵒᵖ) :
    DGFunctor.dgApp k n x (twistedMap n f) = dgPostcomp k ((rawCellEmbedding E).op.obj x) n f :=
  DGFunctor.dgApp_dgHomEquiv_symm_apply k _ x

private def twistedYoneda (E : DGCat k) :
    EnrichedFunctor (Cochains k) (TwistedCells E) (RightModule k E) :=
  EnrichedFunctor.ofDGMap twistedModule (fun n ↦ twistedMap n)
    (fun n f ↦ DGFunctor.dgHom_ext k fun x ↦ by
      rw [DGFunctor.dgApp_dgDifferential, twistedMap_app, twistedMap_app,
        dgPostcomp_dgDifferential]
      rfl)
    (fun A ↦ DGFunctor.dgHom_ext k fun x ↦ by
      rw [DGFunctor.dgApp_dgId, twistedMap_app, dgPostcomp_dgId]
      rfl)
    (fun f g h ↦ DGFunctor.dgHom_ext k fun x ↦ by
      rw [DGFunctor.dgApp_dgComp, twistedMap_app, twistedMap_app, twistedMap_app,
        dgPostcomp_dgComp])

private lemma twistedModule_eq (P : FiniteCellDG E) :
    twistedModule P.obj = cellModule P := by
  apply congrArg DGFunctor.mk
  refine EnrichedFunctor.ext (Cochains k) (fun _ ↦ rfl) ?_
  intro x y
  simp only [eqToHom_refl, Category.comp_id]
  ext n a
  change ((twistedModule P.obj).toEnrichedFunctor.map x y).f n a =
    ((cellModule P).toEnrichedFunctor.map x y).f n a
  rw [← EnrichedFunctor.dgMap_apply, ← EnrichedFunctor.dgMap_apply]
  cases x
  cases y
  simp only [twistedModule, cellModule, EnrichedFunctor.comp_dgMap,
    EnrichedFunctor.op_dgMap]
  erw [dgRepresentable_dgMap k P.obj ((rawCellEmbedding E).dgMap n a),
    dgRepresentable_dgMap k P ((cellEmbedding E).dgMap n a)]
  apply Cochain.ext
  intro i j h
  ext z
  erw [dgPrecomp_v, dgPrecomp_v, DGFullSubcategory.dgComp_eq]
  erw [EnrichedFunctor.dgMap_apply (cellEmbedding E),
    EnrichedFunctor.dgMap_apply (rawCellEmbedding E)]
  rfl

private lemma raw_isIso (x y : E) : IsIso ((rawCellEmbedding E).map x y) := by
  unfold rawCellEmbedding
  simp only [EnrichedFunctor.comp_map]
  infer_instance

private def representableMap (x : E) :
    (⟨dgRepresentable k x⟩ : RightModule k E) ⟶
      twistedModule ((rawCellEmbedding E).obj x) :=
  (dgYonedaEquiv x _).symm
    ⟨dgId k ((rawCellEmbedding E).obj x), dgDifferential_dgId k _⟩

private lemma representableMap_component (x y : E) :
    moduleComponent (representableMap x) (op y) = (rawCellEmbedding E).map y x := by
  ext n a
  unfold moduleComponent representableMap
  erw [dgApp_dgYonedaEquiv_symm_v x _ _ (show DGHom k n y x from a)]
  simp only [twistedModule, EnrichedFunctor.comp_dgMap, EnrichedFunctor.op_dgMap]
  erw [dgRepresentable_dgMap k _ ((rawCellEmbedding E).dgMap n a), dgPrecomp_v,
    dgComp_dgId, EnrichedFunctor.dgMap_apply]
  rfl

private lemma representableMap_weak (x : E) :
    moduleWeakEquivalences (fun y ↦ canonicalEvaluation y) (representableMap x) := by
  rintro ⟨y⟩
  change QuasiIso (moduleComponent (representableMap x) (op y))
  rw [representableMap_component]
  have := raw_isIso y x
  infer_instance

variable (T : EnrichedFunctor (Cochains k) (RightModule k E) (Cochains k))

/-- Apply a DG functor on right modules to a closed, degree-zero module map. -/
def onClosed {V W : RightModule k E} (f : V ⟶ W) : T.obj V ⟶ T.obj W := by
  let z := DGFunctor.homEquivDGCycles k V W f
  refine Cocycle.homOf (Cocycle.mk (T.dgMap 0 z.val) 1 rfl ?_)
  have h := T.dgDifferential_dgMap_eq_zero ((mem_dgCycles k).mp z.property)
  rw [dgDifferential_linearHomComplex] at h
  exact h

/-- The ordinary functor on right modules obtained by using closed morphisms
of degree zero. -/
def onModules : RightModule k E ⥤ Cochains k where
  obj := T.obj
  map := onClosed T
  map_id V := by
    ext1 n
    change (T.dgMap 0 (DGFunctor.homEquivDGCycles k V V (𝟙 V)).val :
      Cochain _ _ 0).v n n _ = _
    rw [DGFunctor.homEquivDGCycles_id, T.dgMap_dgId, dgId_linearHomComplex]
    rfl
  map_comp {V W Z} f g := by
    ext1 n
    change (T.dgMap 0 (DGFunctor.homEquivDGCycles k V Z (f ≫ g)).val :
      Cochain _ _ 0).v n n _ = _
    rw [DGFunctor.homEquivDGCycles_comp, dgCompZero_def, T.dgMap_dgComp,
      dgComp_linearHomComplex]
    simp only [mul_zero, Int.negOnePow_zero, one_smul]
    exact Cochain.comp_v _ _ _ n n n _ _

/-- Suppose a DG functor on right modules sends objectwise quasi-isomorphisms
to quasi-isomorphisms and has cohomology bounded above on each representable.
Its value on any perfect module then has cohomology bounded above. -/
lemma bounded_perfect
    (hT : ∀ {V W : RightModule k E} (f : V ⟶ W),
      moduleWeakEquivalences (fun x ↦ canonicalEvaluation x) f → QuasiIso (onClosed T f))
    (base : ∀ x : E, ∃ b : ℤ, ∀ n : ℤ, b < n →
      IsZero ((T.obj ⟨dgRepresentable k x⟩).homology n))
    (V : RightModule k E) (hv : IsPerfectModule E V) :
    ∃ b : ℤ, ∀ n : ℤ, b < n → IsZero ((T.obj V).homology n) := by
  obtain ⟨P, i, r, hir⟩ := hv
  let F := (twistedYoneda E).comp (Cochains k) T
  let H (n : ℤ) := HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (.up ℤ) n
  have generators (x : E) :
      ∃ b : ℤ, ∀ n : ℤ, b < n → IsZero ((F.obj ((rawCellEmbedding E).obj x)).homology n) := by
    obtain ⟨b, hb⟩ := base x
    refine ⟨b, fun n hn ↦ ?_⟩
    have := hT _ (representableMap_weak x)
    exact (hb n hn).of_iso
      (asIso (HomologicalComplex.homologyMap (onClosed T (representableMap x)) n)).symm
  have hc := bounded_twisted F generators P.obj P.property
  change ∃ b : ℤ, ∀ n : ℤ, b < n → IsZero ((T.obj (twistedModule P.obj)).homology n) at hc
  rw [twistedModule_eq] at hc
  obtain ⟨b, hb⟩ := hc
  refine ⟨b, fun n hn ↦ ?_⟩
  let W := moduleWeakEquivalences (k := k) (C := E) (fun x ↦ canonicalEvaluation x)
  let G := onModules T ⋙ H n
  have hG : W.IsInvertedBy G := by
    intro A B f hf
    have := hT f hf
    change IsIso (HomologicalComplex.homologyMap (onClosed T f) n)
    infer_instance
  let L := Localization.lift G hG W.Q
  let e : W.Q ⋙ L ≅ G := Localization.fac G hG W.Q
  have hP : IsZero (L.obj (W.Q.obj (cellModule P))) :=
    (hb n hn).of_iso (e.app (cellModule P))
  suffices h : IsZero (L.obj (W.Q.obj V)) from h.of_iso (e.app V).symm
  apply (IsZero.iff_id_eq_zero _).mpr
  rw [← L.map_id, ← hir, L.map_comp, hP.eq_of_tgt (L.map i) 0, zero_comp]

end MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence
