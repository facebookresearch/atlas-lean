/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.ChosenReplacementCoherence
public import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma

/-!
# Original representatives of the chosen derived Hom equivalence

Every derived Hom morphism has a representative with the chosen Q source
and R target. The full forward and inverse Hom functions act by the
original adjunct functions on these representatives, retaining the original
q and r inverses. No fibrancy or cofibrancy of the original objects is needed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

universe uC uD vC vD

open CategoryTheory

namespace HomotopicalAlgebra.ChosenReplacementHomComparison

open ChosenReplacementDerivedAdjunction ChosenReplacementCoherence

variable {C : Type uC} [Category.{vC} C] [ModelCategory C]
  {D : Type uD} [Category.{vD} D] [ModelCategory D]
  {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) [adj.IsQuillenAdjunction]
  (q : CofibrantReplacementData (C := C)) (r : FibrantReplacementData (C := D))

/-- After the inverse original replacement, the right comparison identifies the original target
with the corresponding opaque localization object. -/
theorem right_comparison_inverse_cancel (Y : D) :
    (rightComparison adj r).app (r.R.obj Y) ≫
        (right adj r).map ((targetReplacementIso r Y).inv) =
      eqToHom (Functor.congr_obj (right_projection adj r) Y).symm := by
  apply (cancel_epi (eqToHom (Functor.congr_obj (right_projection adj r) Y))).1
  rw [← Category.assoc, ← right_map_r, ← targetReplacementIso_hom r Y,
    ← Functor.map_comp, Iso.hom_inv_id, (right adj r).map_id, eqToHom_trans, eqToHom_refl]
  simp only [Functor.comp_obj, Functor.id_obj]

/-- The chosen derived adjunct of an original representative is the original adjunct with the
same inverse replacement and the exact projected endpoint identifications. -/
theorem homEquiv_replacement_map (X : C) (Y : D)
    (f : L.obj (q.Q.obj X) ⟶ r.R.obj Y) :
    (chosenAdjunction adj q r).homEquiv ((projection C).obj X) ((projection D).obj Y)
        (eqToHom (Functor.congr_obj (left_projection adj q) X) ≫
          (projection D).map f ≫ (targetReplacementIso r Y).inv) =
      (sourceReplacementIso q X).inv ≫
        (projection C).map (adj.homEquiv (q.Q.obj X) (r.R.obj Y) f) ≫
          eqToHom (Functor.congr_obj (right_projection adj r) Y).symm := by
  let e := chosenAdjunction adj q r
  let i := sourceReplacementIso q X
  let j := targetReplacementIso r Y
  let k : (left adj q).obj ((projection C).obj X) ⟶ (projection D).obj Y :=
    eqToHom (Functor.congr_obj (left_projection adj q) X) ≫ (projection D).map f ≫ j.inv
  let a : (left adj q).obj ((projection C).obj (q.Q.obj X)) ⟶
      (projection D).obj (r.R.obj Y) :=
    (leftComparison adj q).app (q.Q.obj X) ≫ (projection D).map f
  have hInput : (left adj q).map i.hom ≫ k = a ≫ j.inv := by
    simp only [i, sourceReplacementIso_hom, left_map_q, k, a, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have ha : e.homEquiv ((projection C).obj (q.Q.obj X)) ((projection D).obj (r.R.obj Y)) a =
      (projection C).map (adj.homEquiv (q.Q.obj X) (r.R.obj Y) f) ≫
        (rightComparison adj r).app (r.R.obj Y) :=
    homEquiv_source_map adj q r (q.Q.obj X) (r.R.obj Y) f
  apply (cancel_epi i.hom).1
  change i.hom ≫ e.homEquiv ((projection C).obj X) ((projection D).obj Y) k =
    i.hom ≫ i.inv ≫ (projection C).map (adj.homEquiv (q.Q.obj X) (r.R.obj Y) f) ≫
      eqToHom (Functor.congr_obj (right_projection adj r) Y).symm
  rw [← e.homEquiv_naturality_left, hInput, e.homEquiv_naturality_right, ha]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, j, right_comparison_inverse_cancel]

/-- The inverse chosen derived adjunct of an original representative, on the same endpoints. -/
theorem homEquiv_replacement_map_symm (X : C) (Y : D)
    (g : q.Q.obj X ⟶ R.obj (r.R.obj Y)) :
    ((chosenAdjunction adj q r).homEquiv ((projection C).obj X) ((projection D).obj Y)).symm
        ((sourceReplacementIso q X).inv ≫ (projection C).map g ≫
          eqToHom (Functor.congr_obj (right_projection adj r) Y).symm) =
      eqToHom (Functor.congr_obj (left_projection adj q) X) ≫
        (projection D).map ((adj.homEquiv (q.Q.obj X) (r.R.obj Y)).symm g) ≫
          (targetReplacementIso r Y).inv := by
  let e := (chosenAdjunction adj q r).homEquiv ((projection C).obj X) ((projection D).obj Y)
  apply e.injective
  have h := homEquiv_replacement_map adj q r X Y
    ((adj.homEquiv (q.Q.obj X) (r.R.obj Y)).symm g)
  have hg := congrArg (fun z => (sourceReplacementIso q X).inv ≫ (projection C).map z ≫
      eqToHom (Functor.congr_obj (right_projection adj r) Y).symm)
    ((adj.homEquiv (q.Q.obj X) (r.R.obj Y)).apply_symm_apply g)
  exact (e.apply_symm_apply _).trans (h.trans hg).symm

/-- A left derived Hom arrow has an original representative at the chosen replacement objects. -/
theorem left_morphism_represented (X : C) (Y : D)
    (k : (left adj q).obj ((projection C).obj X) ⟶ (projection D).obj Y) :
    ∃ f : L.obj (q.Q.obj X) ⟶ r.R.obj Y,
      k = eqToHom (Functor.congr_obj (left_projection adj q) X) ≫
        (projection D).map f ≫ (targetReplacementIso r Y).inv := by
  let : IsCofibrant (q.Q.obj X) := q.q_cofibrant X
  let : IsCofibrant (L.obj (q.Q.obj X)) :=
    Adjunction.IsQuillenAdjunction.preservesCofibrantObjects (adj := adj) inferInstance
  let : IsFibrant (r.R.obj Y) := r.r_fibrant Y
  let i := targetReplacementIso r Y
  obtain ⟨f, hf⟩ := map_surjective_of_isLocalization (projection D)
    (L.obj (q.Q.obj X)) (r.R.obj Y)
    (eqToHom (Functor.congr_obj (left_projection adj q) X).symm ≫ k ≫ i.hom)
  refine ⟨f, ?_⟩
  rw [hf]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    i, Iso.hom_inv_id, Category.comp_id]

/-- A right derived Hom arrow has an original representative at the chosen replacement objects. -/
theorem right_morphism_represented (X : C) (Y : D)
    (k : (projection C).obj X ⟶ (right adj r).obj ((projection D).obj Y)) :
    ∃ g : q.Q.obj X ⟶ R.obj (r.R.obj Y),
      k = (sourceReplacementIso q X).inv ≫ (projection C).map g ≫
        eqToHom (Functor.congr_obj (right_projection adj r) Y).symm := by
  let : IsCofibrant (q.Q.obj X) := q.q_cofibrant X
  let : IsFibrant (r.R.obj Y) := r.r_fibrant Y
  let : IsFibrant (R.obj (r.R.obj Y)) :=
    Adjunction.IsQuillenAdjunction.preservesFibrantObjects (adj := adj) inferInstance
  let i := sourceReplacementIso q X
  obtain ⟨g, hg⟩ := map_surjective_of_isLocalization (projection C)
    (q.Q.obj X) (R.obj (r.R.obj Y))
    (i.hom ≫ k ≫ eqToHom (Functor.congr_obj (right_projection adj r) Y))
  refine ⟨g, ?_⟩
  rw [hg]
  simp only [Category.assoc, i, Iso.inv_hom_id_assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id]

/-- Every left derived Hom arrow has an original representative and the original chosen
adjunct on those exact projected endpoints. -/
theorem homEquiv_all_left (X : C) (Y : D)
    (k : (left adj q).obj ((projection C).obj X) ⟶ (projection D).obj Y) :
    ∃ f : L.obj (q.Q.obj X) ⟶ r.R.obj Y,
      k = eqToHom (Functor.congr_obj (left_projection adj q) X) ≫
          (projection D).map f ≫ (targetReplacementIso r Y).inv ∧
        (chosenAdjunction adj q r).homEquiv ((projection C).obj X) ((projection D).obj Y) k =
          (sourceReplacementIso q X).inv ≫
            (projection C).map (adj.homEquiv (q.Q.obj X) (r.R.obj Y) f) ≫
              eqToHom (Functor.congr_obj (right_projection adj r) Y).symm := by
  obtain ⟨f, hf⟩ := left_morphism_represented adj q r X Y k
  exact ⟨f, hf, (congrArg ((chosenAdjunction adj q r).homEquiv
      ((projection C).obj X) ((projection D).obj Y))
    hf).trans (homEquiv_replacement_map adj q r X Y f)⟩

/-- Every right derived Hom arrow has an original representative and the original inverse
chosen adjunct on those exact projected endpoints. -/
theorem homEquiv_all_right (X : C) (Y : D)
    (k : (projection C).obj X ⟶ (right adj r).obj ((projection D).obj Y)) :
    ∃ g : q.Q.obj X ⟶ R.obj (r.R.obj Y),
      k = (sourceReplacementIso q X).inv ≫ (projection C).map g ≫
          eqToHom (Functor.congr_obj (right_projection adj r) Y).symm ∧
        ((chosenAdjunction adj q r).homEquiv
            ((projection C).obj X) ((projection D).obj Y)).symm k =
          eqToHom (Functor.congr_obj (left_projection adj q) X) ≫
            (projection D).map ((adj.homEquiv (q.Q.obj X) (r.R.obj Y)).symm g) ≫
              (targetReplacementIso r Y).inv := by
  obtain ⟨g, hg⟩ := right_morphism_represented adj q r X Y k
  exact ⟨g, hg, (congrArg ((chosenAdjunction adj q r).homEquiv
      ((projection C).obj X) ((projection D).obj Y)).symm
    hg).trans (homEquiv_replacement_map_symm adj q r X Y g)⟩

end HomotopicalAlgebra.ChosenReplacementHomComparison
