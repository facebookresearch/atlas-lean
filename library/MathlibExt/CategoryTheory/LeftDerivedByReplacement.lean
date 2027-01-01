/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.CategoryTheory.Localization.Predicate

/-!
# Computing a total left derived functor by replacement

A functorial replacement need not be idempotent. It suffices that the comparison after
applying the original functor be invertible on objects in the image of the replacement.
-/

public section

namespace CategoryTheory.Functor

open Limits

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  {Q : C ⥤ D} (W : MorphismProperty C) [Q.IsLocalization W]
  {T : C ⥤ E} {P : C ⥤ C} (ε : P ⟶ 𝟭 C) {F : D ⥤ E} (d : Q ⋙ F ≅ P ⋙ T)

/-- Let `Q` localize `W` and `ε : P ⟶ 𝟭 C` have components in `W`. If `Q ⋙ F ≅ P ⋙ T`
via `d` and `T` inverts the components of `ε` at every `P.obj X`, then `F` is a left derived
functor of `T`. Its comparison is `d.hom` followed by `T` applied to `ε`. -/
theorem isLeftDerivedFunctor_of_replacement (hε : ∀ X, W (ε.app X))
    (hT : ∀ X, IsIso (T.map (ε.app (P.obj X)))) :
    F.IsLeftDerivedFunctor (d.hom ≫ whiskerRight ε T) W := by
  let α := d.hom ≫ whiskerRight ε T
  let I := Localization.whiskeringLeftFunctor' Q W E
  have exists_lift (A : RightExtension Q T) :
      ∃ l : A.left ⟶ F, whiskerLeft Q l ≫ α = A.hom := by
    let η := whiskerRight ε (Q ⋙ A.left)
    have (X : C) : IsIso (η.app X) := by
      have := Localization.inverts Q W _ (hε X)
      exact A.left.map_isIso (Q.map (ε.app X))
    have : IsIso η := NatIso.isIso_of_isIso_app η
    let b : Q ⋙ A.left ⟶ Q ⋙ F := CategoryTheory.inv η ≫ whiskerLeft P A.hom ≫ d.inv
    refine ⟨I.preimage b, ?_⟩
    rw [show whiskerLeft Q (I.preimage b) = b from I.map_preimage b]
    dsimp only [b, α]
    rw [Category.assoc, Category.assoc, d.inv_hom_id_assoc, IsIso.inv_comp_eq]
    ext X
    exact (A.hom.naturality (ε.app X)).symm
  choose l hl using exists_lift
  have unique_lift (A : RightExtension Q T) (g : A.left ⟶ F)
      (hg : whiskerLeft Q g ≫ α = A.hom) : g = l A := by
    apply Localization.natTrans_ext Q W
    intro X
    have := Localization.inverts Q W _ (hε X)
    have : IsIso (α.app (P.obj X)) := by
      have := hT X
      change IsIso (d.hom.app (P.obj X) ≫ T.map (ε.app (P.obj X)))
      infer_instance
    have h : g.app (Q.obj (P.obj X)) = (l A).app (Q.obj (P.obj X)) := by
      rw [← cancel_mono (α.app (P.obj X))]
      exact congr_app (hg.trans (hl A).symm) (P.obj X)
    rw [← cancel_epi (A.left.map (Q.map (ε.app X)))]
    refine (g.naturality (Q.map (ε.app X))).trans (Eq.trans ?_
      ((l A).naturality (Q.map (ε.app X))).symm)
    exact congrArg (· ≫ F.map (Q.map (ε.app X))) h
  refine ⟨⟨⟨IsTerminal.ofUniqueHom (fun A => CostructuredArrow.homMk (l A) (hl A)) ?_⟩⟩⟩
  intro A g
  exact CostructuredArrow.hom_ext _ _ (unique_lift A g.left (CostructuredArrow.w g))

end CategoryTheory.Functor
