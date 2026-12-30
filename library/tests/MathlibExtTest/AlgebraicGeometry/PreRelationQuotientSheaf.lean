/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.PreRelationQuotientSheaf

/-!
# Tests for the quotient sheaf of a pre-relation

* The quotient map `h_U → U/R` coequalizes the maps induced by `s` and `t`.
* For a group action, `t` is the action and `s` the projection to `U`.
* The diagonal pre-relation `U → U ×_S U` has quotient sheaf `h_U`.
* The trivial group acts on `U` with quotient sheaf `h_U`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.PreRelationQuotientSheaf

universe u

namespace PreRelationQuotientSheafTest

variable {S : Scheme.{u}} (U : Over S)

-- The represented sheaves `h_X` on `(Sch/S)_fppf`: Mathlib's `uliftYoneda` of the site.
private noncomputable abbrev h (S : Scheme.{u}) :=
  (Scheme.fppfTopology.{u}.over S).uliftYoneda.{u + 1}

-- The quotient map `h_U → U/R` coequalizes the maps induced by `s` and `t`.
example (P : PreRelation U) :
    (h S).map P.s ≫
        (coequalizer.π _ _ : (h S).obj U ⟶ (quotientSheafOfPreRelation U).1 P) =
      (h S).map P.t ≫ coequalizer.π _ _ :=
  coequalizer.condition _ _

-- For a group action, `t` is the action and `s` the projection to `U`.
example (G : Over S) [GrpObj G] [ModObj G U] :
    ((quotientSheafOfPreRelation U).2 G).t.left = (ModObj.smul (M := G) (X := U)).left ∧
      ((quotientSheafOfPreRelation U).2 G).s.left = (snd G U).left := by
  constructor
  · change (lift (ModObj.smul (M := G) (X := U)) (snd G U)).left ≫ (fst U U).left = _
    rw [← Over.comp_left, lift_fst]
  · change (lift (ModObj.smul (M := G) (X := U)) (snd G U)).left ≫ (snd U U).left = _
    rw [← Over.comp_left, lift_snd]

-- The diagonal pre-relation `U → U ×_S U`.
private noncomputable def diagonal : PreRelation U := ⟨U.left, (lift (𝟙 U) (𝟙 U)).left⟩

private theorem diagonal_s_eq_t : (diagonal U).s = (diagonal U).t := by
  ext
  change (lift (𝟙 U) (𝟙 U)).left ≫ (snd U U).left = (lift (𝟙 U) (𝟙 U)).left ≫ (fst U U).left
  rw [← Over.comp_left, ← Over.comp_left, lift_fst, lift_snd]

-- The quotient sheaf of the diagonal pre-relation is `h_U`.
example : Nonempty ((quotientSheafOfPreRelation U).1 (diagonal U) ≅ (h S).obj U) := by
  have := coequalizer.π_of_eq (congrArg (h S).map (diagonal_s_eq_t U))
  exact ⟨(asIso (coequalizer.π _ _)).symm⟩

-- The trivial group acts on `U` by the left unitor, with `s = t`, so `U/1 = h_U`.
example : Nonempty ((quotientSheafOfPreRelation U).1 ((quotientSheafOfPreRelation U).2 (𝟙_ _)) ≅
    (h S).obj U) := by
  have hst : ((quotientSheafOfPreRelation U).2 (𝟙_ (Over S))).s =
      ((quotientSheafOfPreRelation U).2 (𝟙_ (Over S))).t := by
    ext
    change (lift (ModObj.smul (M := 𝟙_ (Over S)) (X := U)) (snd (𝟙_ (Over S)) U)).left ≫
        (snd U U).left =
      (lift (ModObj.smul (M := 𝟙_ (Over S)) (X := U)) (snd (𝟙_ (Over S)) U)).left ≫
        (fst U U).left
    rw [← Over.comp_left, ← Over.comp_left, lift_fst, lift_snd]
    change (snd (𝟙_ (Over S)) U).left = ((λ_ U).hom).left
    rw [leftUnitor_hom]
  have := coequalizer.π_of_eq (congrArg (h S).map hst)
  exact ⟨(asIso (coequalizer.π _ _)).symm⟩

end PreRelationQuotientSheafTest
