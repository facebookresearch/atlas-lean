/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Subobject.Limits

/-!
# The limit of a monic tower in a fixed object

The intersection of the stages of a monic inverse sequence is a limit of
that sequence. The limit projections are the original factorizations of
the intersection's inclusion into the common ambient object.
-/

public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits Opposite

namespace CategoryTheory.Subobject

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable [LocallySmall.{v} C] [WellPowered.{v} C] [HasWidePullbacks.{v} C]

/-- The subobject represented by the entry of a monic tower at one stage. -/
def monicTowerStage {X : C} {A : ℕᵒᵖ ⥤ C}
    (entry : A ⟶ (Functor.const ℕᵒᵖ).obj X)
    (hm : ∀ j, Mono (entry.app j)) (j : ℕᵒᵖ) : Subobject X :=
  letI := hm j
  Subobject.mk (entry.app j)

/-- The intersection of all stages of a monic tower in its fixed target. -/
def monicTowerIntersection {X : C} {A : ℕᵒᵖ ⥤ C}
    (entry : A ⟶ (Functor.const ℕᵒᵖ).obj X)
    (hm : ∀ j, Mono (entry.app j)) : Subobject X :=
  Subobject.sInf (Set.range (monicTowerStage entry hm))

/-- The projection from a chosen representative of the intersection to a stage. -/
def monicTowerProjection {X : C} {A : ℕᵒᵖ ⥤ C}
    (entry : A ⟶ (Functor.const ℕᵒᵖ).obj X) (hm : ∀ j, Mono (entry.app j))
    (S : Subobject X) (h : S = monicTowerIntersection entry hm) (j : ℕᵒᵖ) :
    (S : C) ⟶ A.obj j := by
  letI := hm j
  have hj : S ≤ Subobject.mk (entry.app j) :=
    h.le.trans (Subobject.sInf_le _ (monicTowerStage entry hm j) ⟨j, rfl⟩)
  exact Subobject.ofLEMk S (entry.app j) hj

omit [Abelian C] in
/-- Composing the projection with the entry gives the intersection inclusion. -/
theorem monicTowerProjection_entry {X : C} {A : ℕᵒᵖ ⥤ C}
    (entry : A ⟶ (Functor.const ℕᵒᵖ).obj X) (hm : ∀ j, Mono (entry.app j))
    (S : Subobject X) (h : S = monicTowerIntersection entry hm) (j : ℕᵒᵖ) :
    monicTowerProjection entry hm S h j ≫ entry.app j = S.arrow := by
  let _ : Mono (entry.app j) := hm j
  exact Subobject.ofLEMk_comp _

/-- The cone on the tower with point its chosen intersection. -/
@[expose]
def monicTowerCone {X : C} {A : ℕᵒᵖ ⥤ C}
    (entry : A ⟶ (Functor.const ℕᵒᵖ).obj X) (hm : ∀ j, Mono (entry.app j))
    (S : Subobject X) (h : S = monicTowerIntersection entry hm) : Cone A :=
  Cone.mk (S : C)
    { app := monicTowerProjection entry hm S h
      naturality := by
        intro i j f
        let _ : Mono (entry.app j) := hm j
        let p := monicTowerProjection entry hm S h
        have hf : A.map f ≫ entry.app j = entry.app i :=
          (entry.naturality f).trans (Category.comp_id _)
        have hi : p i ≫ entry.app i = S.arrow := monicTowerProjection_entry entry hm S h i
        have hj : p j ≫ entry.app j = S.arrow := monicTowerProjection_entry entry hm S h j
        have hp : p i ≫ A.map f = p j := (cancel_mono (entry.app j)).1 (by
          rw [Category.assoc, hf, hi, hj])
        change 𝟙 (S : C) ≫ p j = p i ≫ A.map f
        exact (Category.id_comp (p j)).trans hp.symm }

/-- The intersection cone is limiting, with its original stage projections. -/
def monicTowerCone_isLimit {X : C} {A : ℕᵒᵖ ⥤ C}
    (entry : A ⟶ (Functor.const ℕᵒᵖ).obj X) (hm : ∀ j, Mono (entry.app j))
    (S : Subobject X) (h : S = monicTowerIntersection entry hm) :
    IsLimit (monicTowerCone entry hm S h) := by
  let k : ℕᵒᵖ := op 0
  let c := monicTowerCone entry hm S h
  let g (s : Cone A) := s.π.app k ≫ entry.app k
  have hg (s : Cone A) (j : ℕᵒᵖ) : s.π.app j ≫ entry.app j = g s := by
    let f : j ⟶ k := (homOfLE (Nat.zero_le j.unop)).op
    have ht : A.map f ≫ entry.app k = entry.app j :=
      (entry.naturality f).trans (Category.comp_id _)
    calc
      _ = s.π.app j ≫ A.map f ≫ entry.app k := congrArg (fun t => s.π.app j ≫ t) ht.symm
      _ = (s.π.app j ≫ A.map f) ≫ entry.app k := (Category.assoc _ _ _).symm
      _ = _ := congrArg (fun t => t ≫ entry.app k) (s.w f)
  have hS (s : Cone A) : imageSubobject (g s) ≤ S := by
    rw [h]
    refine Subobject.le_sInf _ _ ?_
    rintro _ ⟨j, rfl⟩
    let _ : Mono (entry.app j) := hm j
    exact imageSubobject_le_mk (entry.app j) (g s) (s.π.app j) (hg s j)
  let lift (s : Cone A) :=
    factorThruImageSubobject (g s) ≫ Subobject.ofLE (imageSubobject (g s)) S (hS s)
  have hl (s : Cone A) : lift s ≫ S.arrow = g s := by
    dsimp only [lift]
    rw [Category.assoc, Subobject.ofLE_arrow, imageSubobject_arrow_comp]
  have hc (j : ℕᵒᵖ) : c.π.app j ≫ entry.app j = S.arrow :=
    monicTowerProjection_entry entry hm S h j
  have fac (s : Cone A) (j : ℕᵒᵖ) : lift s ≫ c.π.app j = s.π.app j := by
    let u : s.pt ⟶ (S : C) := lift s
    let p : (S : C) ⟶ A.obj j := monicTowerProjection entry hm S h j
    let v : s.pt ⟶ A.obj j := s.π.app j
    let a : A.obj j ⟶ X := entry.app j
    let _ : Mono a := hm j
    have hp : p ≫ a = S.arrow := monicTowerProjection_entry entry hm S h j
    have hu : u ≫ S.arrow = g s := hl s
    have hv : v ≫ a = g s := hg s j
    change u ≫ p = v
    exact (cancel_mono a).1 ((Category.assoc u p a).trans
      ((congrArg (fun t : (S : C) ⟶ X => u ≫ t) hp).trans (hu.trans hv.symm)))
  exact
    { lift := lift
      fac := fac
      uniq := fun s f hf => (cancel_mono S.arrow).1 (by
        calc
          f ≫ S.arrow = (f ≫ c.π.app k) ≫ entry.app k := by rw [Category.assoc, hc]
          _ = g s := congrArg (fun t => t ≫ entry.app k) (hf k)
          _ = _ := (hl s).symm) }

/-- The cone projection followed by the stage entry is the original inclusion. -/
theorem monicTowerCone_π_entry {X : C} {A : ℕᵒᵖ ⥤ C}
    (entry : A ⟶ (Functor.const ℕᵒᵖ).obj X) (hm : ∀ j, Mono (entry.app j))
    (S : Subobject X) (h : S = monicTowerIntersection entry hm) (j : ℕᵒᵖ) :
    (monicTowerCone entry hm S h).π.app j ≫ entry.app j = S.arrow :=
  monicTowerProjection_entry entry hm S h j

/-- The canonical comparison with a chosen limit identifies the same intersection cone. -/
def monicTowerIntersectionIsoLimit {X : C} {A : ℕᵒᵖ ⥤ C} [HasLimit A]
    (entry : A ⟶ (Functor.const ℕᵒᵖ).obj X) (hm : ∀ j, Mono (entry.app j))
    (S : Subobject X) (h : S = monicTowerIntersection entry hm) : (S : C) ≅ limit A :=
  (monicTowerCone_isLimit entry hm S h).conePointUniqueUpToIso (limit.isLimit A)

/-- The comparison with the chosen limit uses the same stage projections. -/
theorem monicTowerIntersectionIsoLimit_hom_π {X : C} {A : ℕᵒᵖ ⥤ C} [HasLimit A]
    (entry : A ⟶ (Functor.const ℕᵒᵖ).obj X) (hm : ∀ j, Mono (entry.app j))
    (S : Subobject X) (h : S = monicTowerIntersection entry hm) (j : ℕᵒᵖ) :
    (monicTowerIntersectionIsoLimit entry hm S h).hom ≫ limit.π A j =
      (monicTowerCone entry hm S h).π.app j :=
  (monicTowerCone_isLimit entry hm S h).conePointUniqueUpToIso_hom_comp (limit.isLimit A) j

end CategoryTheory.Subobject
