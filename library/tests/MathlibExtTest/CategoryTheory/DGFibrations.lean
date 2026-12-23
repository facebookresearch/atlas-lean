/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.DGFrameMappingKan

/-!
# Tests for fibrations of DG categories and mapping spaces from DG frames

Check when the zero endomorphism is a homotopy equivalence, the Koszul signs in the mapping path
category, the projections of the strict pullback, and that DG frames exist: the constant diagram at
the empty DG category is one.
-/

open CategoryTheory Limits HomologicalComplex
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.CategoryTheory.DGFibrations
open scoped Simplicial

noncomputable section

universe u

variable {k : Type u} [CommRing k]

section HomotopyEquivalences

variable {C : Type u} [DGCategory k C]

/- The zero endomorphism is a homotopy equivalence exactly for a contractible object. -/
example (x : C) : IsHomotopyEquiv (0 : DGHom k 0 x x) ↔ dgId k x ∈ dgBoundaries k x x := by
  rw [isHomotopyEquiv_iff, mem_dgBoundaries]
  simp only [map_zero, zero_dgComp, dgComp_zero, true_and]
  constructor
  · rintro ⟨-, -, ⟨g, hg⟩, -⟩
    exact ⟨-g, (map_neg _ _).trans (neg_eq_of_add_eq_zero_left hg.symm)⟩
  · rintro ⟨g, hg⟩
    have : 0 = dgId k x + ((dgHomComplex k x x).d (-1) 0).hom (-g) := by
      rw [map_neg, eq_comm, add_neg_eq_zero]
      exact hg.symm
    exact ⟨0, map_zero _, ⟨-g, this⟩, ⟨-g, this⟩⟩

example {C D E : DGCat k} (f : C ⟶ D) (g : D ⟶ E) (hf : quasiEquivalences k f)
    (hfg : quasiEquivalences k (f ≫ g)) : quasiEquivalences k g :=
  (quasiEquivalences k).of_precomp f g hf hfg

end HomotopyEquivalences

section MappingPath

variable {A B : Type u} [DGCategory k A] [DGCategory k B] (F : EnrichedFunctor (Cochains k) A B)

/- In odd degree the last component of a composite takes a sign. -/
example (X Y Z : MappingPath F) (a : MappingPath.Hom X Y 1) (b : MappingPath.Hom Y Z 0) :
    (dgComp k (X := X) (Y := Y) (Z := Z) a b (add_zero 1) : MappingPath.Hom X Z 1).2.2 =
      -dgComp k (F.dgMap 1 a.1) b.2.2 (by omega) + dgComp k a.2.2 b.2.1 (by omega) := by
  rw [MappingPath.dgComp_eq]
  change (1 : ℤ).negOnePow • _ + _ = _
  simp

/- The last component of a morphism enters the differential with a minus sign. -/
example (X Y : MappingPath F) (h : DGHom k (0 - 1) (F.obj X.src) Y.tgt) :
    (((dgHomComplex k X Y).d 0 1).hom ((0, 0, h) : MappingPath.Hom X Y 0) :
      MappingPath.Hom X Y 1).2.2 =
        -((dgHomComplex k (F.obj X.src) Y.tgt).d (0 - 1) (1 - 1)).hom h := by
  rw [MappingPath.d_eq (zero_add 1)]
  simp [MappingPath.homD]

example : (MappingPath.incl F).comp (Cochains k) (MappingPath.snd F) = F :=
  MappingPath.incl_comp_snd F

example : (MappingPath.fst F).IsQuasiEquivalence := MappingPath.isQuasiEquivalence_fst F

end MappingPath

section StrictPullback

variable {A B C : Type u} [DGCategory k A] [DGCategory k B] [DGCategory k C]
  (P : EnrichedFunctor (Cochains k) A C) (G : EnrichedFunctor (Cochains k) B C)

/- A pair of morphisms with the same image composes componentwise. -/
example (X Y Z : StrictPullback P G) (a : StrictPullback.Hom X Y 0)
    (b : StrictPullback.Hom Y Z 0) :
    (StrictPullback.pr₂ P G).dgMap 0
        (dgComp k (X := X) (Y := Y) (Z := Z) a b (add_zero 0)) =
      dgComp k (X := X.snd) (Y := Y.snd) (Z := Z.snd) a.1.2 b.1.2 (add_zero 0) :=
  ((StrictPullback.pr₂ P G).dgMap_dgComp (X := X) (Y := Y) (Z := Z) a b _).trans
    (congrArg₂ (dgComp k · · _) (StrictPullback.pr₂_dgMap a) (StrictPullback.pr₂_dgMap b))

/- The diagonal of a DG functor into its strict pullback along itself. -/
example : (StrictPullback.lift (EnrichedFunctor.id (Cochains k) A)
    (EnrichedFunctor.id (Cochains k) A) rfl).comp (Cochains k) (StrictPullback.pr₁ P P) =
      EnrichedFunctor.id (Cochains k) A :=
  StrictPullback.lift_comp_pr₁ _ _ _

example {E E' B : DGCat k} (p : E ⟶ E') (g : B ⟶ E') (hp : IsFibration p) : HasPullback p g := by
  obtain ⟨Q, fst, snd, h, -⟩ := exists_isPullback p g hp
  exact h.hasPullback

end StrictPullback

section Frames

/- The empty DG category. -/
private def emptyDGCat (k : Type u) [CommRing k] : DGCat k where
  carrier := PEmpty.{u + 1}
  dg := DGCategoryData.toDGCategory
    { hom x _ := x.elim
      comp {x _ _} _ _ _ _ := x.elim
      id x := x.elim
      d_comp {x} := x.elim
      comp_assoc {x} := x.elim
      id_comp {x} := x.elim
      comp_id {x} := x.elim }

private def fromEmpty (E : DGCat k) : emptyDGCat k ⟶ E :=
  EnrichedFunctor.ofDGMap (R := k) (C := emptyDGCat k) (D := E) (fun x ↦ PEmpty.elim x)
    (fun {x} _ ↦ PEmpty.elim x) (fun {x} ↦ PEmpty.elim x) (fun x ↦ PEmpty.elim x)
    (fun {x} ↦ PEmpty.elim x)

private theorem fromEmpty_eq {E : DGCat k} (f g : emptyDGCat k ⟶ E) : f = g :=
  dgFunctor_ext (fun x ↦ PEmpty.elim x) (fun x ↦ PEmpty.elim x)

/- The constant diagram at the empty DG category is a DG frame. -/
private def emptyFrame (k : Type u) [CommRing k] : DGFrame k (emptyDGCat k) where
  diagram := (Functor.const SimplexCategory).obj (emptyDGCat k)
  augmentation := 𝟙 _
  augmentation_weak _ := EnrichedFunctor.isQuasiEquivalence_id
  latching n :=
    { cocone :=
        { pt := emptyDGCat k
          ι := { app := fun _ ↦ 𝟙 _ } }
      isColimit :=
        { desc := fun s ↦ fromEmpty s.pt
          fac := fun _ _ ↦ fromEmpty_eq _ _
          uniq := fun _ _ _ ↦ fromEmpty_eq _ _ } }
  reedy_cofibrant _ E _ _ _ _ _ _ := ⟨fromEmpty E, fromEmpty_eq _ _, fromEmpty_eq _ _⟩

example (E : DGCat k) : SSet.KanComplex ((SSet.cosimplicialHom (emptyFrame k).diagram).obj E) :=
  kanComplex_cosimplicialHom_diagram_obj (emptyFrame k) E

/- Every vertex of a mapping space is the first vertex of a path over a path in the target of a
fibration. -/
open SSet SSet.modelCategoryQuillen in
example {T : DGCat k} (R : DGFrame k T) {E E' : DGCat k} (p : E ⟶ E') (hp : IsFibration p)
    (x : (Λ[1, 1] : SSet) ⟶ (cosimplicialHom R.diagram).obj E)
    (γ : Δ[1] ⟶ (cosimplicialHom R.diagram).obj E')
    (h : x ≫ (cosimplicialHom R.diagram).map p = Λ[1, 1].ι ≫ γ) :
    ∃ δ : Δ[1] ⟶ (cosimplicialHom R.diagram).obj E,
      Λ[1, 1].ι ≫ δ = x ∧ δ ≫ (cosimplicialHom R.diagram).map p = γ := by
  have := fibration_cosimplicialHom_diagram_map R p hp
  have sq : CommSq x Λ[1, 1].ι ((cosimplicialHom R.diagram).map p) γ := ⟨h⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

end Frames

end
