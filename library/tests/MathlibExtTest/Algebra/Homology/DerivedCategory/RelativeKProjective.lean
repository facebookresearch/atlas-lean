/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import MathlibExt.Algebra.Homology.DerivedCategory.RelativeKProjective

/-!
# Tests for relatively K-projective complexes

For the empty family of objects, every complex is relatively acyclic, and the relatively
K-projective complexes are the contractible ones. For the free module of rank one, every acyclic
complex of modules is relatively acyclic, and the existence criterion shows that every additive
functor defined on a category of modules has a total left derived functor on unbounded complexes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace MathlibExtTest.Algebra.Homology.DerivedCategory.RelativeKProjective

section Empty

variable {C : Type*} [Category* C] [Preadditive C]

example (K : CochainComplex C ℤ) : CochainComplex.IsHomAcyclic (Empty.elim : Empty → C) K :=
  fun i ↦ i.elim

lemma isRelativelyKProjective_empty_iff (P : CochainComplex C ℤ) :
    CochainComplex.IsRelativelyKProjective (Empty.elim : Empty → C) P ↔
      Nonempty (Homotopy (𝟙 P) 0) := by
  constructor
  · exact fun h ↦ h (𝟙 P) fun i ↦ i.elim
  · rintro ⟨h⟩ K f -
    exact ⟨(Homotopy.ofEq (Category.id_comp f).symm).trans
      ((h.compRight f).trans (.ofEq zero_comp))⟩

/-- In a contractible complex, a morphism from `P.X n` that is killed by the differential into
`P.X n` factors through the differential out of `P.X n`. -/
example (P : CochainComplex C ℤ) (h : Homotopy (𝟙 P) 0) (n : ℤ) {X : C} (v : P.X n ⟶ X)
    (hv : P.d (n - 1) n ≫ v = 0) : ∃ w, P.d n (n + 1) ≫ w = v :=
  ((isRelativelyKProjective_empty_iff P).2 ⟨h⟩).exists_d_comp_eq (.id (C := C))
    (fun i ↦ i.elim) (by lia) rfl v hv

end Empty

section ModuleCat

variable (R : Type u) [Ring R]

/-- The family that consists of a free module of rank one. -/
noncomputable abbrev freeModule : PUnit.{u + 1} → ModuleCat.{u} R := fun _ ↦ ModuleCat.of R (Shrink.{u} R)

lemma isSeparating_freeModule : (ObjectProperty.ofObj (freeModule R)).IsSeparating :=
  fun _ _ f g h ↦ ModuleCat.isSeparator R f g fun _ hG ↦ h _ (by
    obtain ⟨_⟩ := hG
    exact ⟨PUnit.unit⟩)

lemma isHomAcyclic_freeModule {K : CochainComplex (ModuleCat.{u} R) ℤ} (hK : K.Acyclic) :
    CochainComplex.IsHomAcyclic (freeModule R) K := by
  have : Module.Free R (Shrink.{u} R) := .of_equiv (Shrink.linearEquiv R R).symm
  have : Projective (ModuleCat.of R (Shrink.{u} R)) := ModuleCat.projective_of_free
    (Module.Free.chooseBasis R (Shrink.{u} R))
  refine (CochainComplex.isHomAcyclic_iff _ _).2 fun _ n z hz ↦ ?_
  have h := (K.exactAt_iff' n (n + 1) (n + 1 + 1) (by simp) (by simp)).1 (hK (n + 1))
  exact ⟨h.liftFromProjective z hz, h.liftFromProjective_comp z hz⟩

/-- Every additive functor defined on a category of modules has a total left derived functor on
unbounded complexes. -/
example {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory D] (T : ModuleCat.{u} R ⥤ D)
    [T.Additive] :
    (T.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q).HasLeftDerivedFunctor
      (HomologicalComplex.quasiIso (ModuleCat.{u} R) (.up ℤ)) := by
  refine CochainComplex.hasLeftDerivedFunctor_of_isRelativelyKProjective
    (isSeparating_freeModule R) T fun P hP hP' n ↦ ?_
  obtain ⟨h⟩ := hP (𝟙 P) (isHomAcyclic_freeModule R hP')
  rw [HomologicalComplex.exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero,
    ← HomologicalComplex.homologyMap_id, ← CategoryTheory.Functor.map_id,
    (T.mapHomotopy h).homologyMap_eq n, Functor.map_zero, HomologicalComplex.homologyMap_zero]

end ModuleCat

end MathlibExtTest.Algebra.Homology.DerivedCategory.RelativeKProjective
