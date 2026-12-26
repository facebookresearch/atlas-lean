/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes

/-!
# Maps to the Hilbert scheme and base change

For a Hilbert scheme of points, equality of classifying maps after a change of
parameters can be checked on the total spaces. One needs a cartesian square
over the parameter schemes and compatibility of the maps to the ambient scheme.
This applies in particular to the reduction of families over local Artin rings.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry

universe u

variable {k : Type u} [Field k] {X S T : Over (Spec (.of k))} {n : ℕ}

/-- The map from the total space of a family to its parameter scheme. -/
abbrev PointSubscheme.projection (F : PointSubscheme X S n) : F.Z ⟶ S.left :=
  F.i ≫ (prod.snd : X ⨯ S ⟶ S).left

/-- The map from the total space of a family to the ambient scheme. -/
abbrev PointSubscheme.ambient (F : PointSubscheme X S n) : F.Z ⟶ X.left :=
  F.i ≫ (prod.fst : X ⨯ S ⟶ X).left

/-- Changing the second factor gives a pullback, by `IsPullback.of_right`. -/
private lemma changeSquare (X : Over (Spec (.of k))) (g : S ⟶ T) :
    IsPullback (prod.map (𝟙 X) g).left (prod.snd : X ⨯ S ⟶ S).left
      (prod.snd : X ⨯ T ⟶ T).left g.left := by
  refine IsPullback.of_right ?_ ?_
    (Over.isPullback_of_binaryFan_isLimit (BinaryFan.mk prod.fst prod.snd) (prodIsProd X T))
  · dsimp only [BinaryFan.fst, BinaryFan.mk]
    rw [← Over.comp_left, prod.map_fst, Category.comp_id, Over.w]
    exact Over.isPullback_of_binaryFan_isLimit (BinaryFan.mk prod.fst prod.snd) (prodIsProd X S)
  · rw [← Over.comp_left, prod.map_snd, Over.comp_left]

/-- The cartesian square for the closed immersions is equivalent to base change for
the projections together with compatibility with the ambient maps. -/
lemma PointSubscheme.cartesian_iff (F : PointSubscheme X S n) (G : PointSubscheme X T n)
    (g : S ⟶ T) (a : F.Z ⟶ G.Z) :
    IsPullback a F.i G.i (prod.map (𝟙 X) g).left ↔
      IsPullback a F.projection G.projection g.left ∧ a ≫ G.ambient = F.ambient := by
  constructor
  · intro h
    refine ⟨h.paste_vert (changeSquare X g), ?_⟩
    unfold ambient
    rw [← Category.assoc, h.w, Category.assoc, ← Over.comp_left, prod.map_fst,
      Category.comp_id]
  · rintro ⟨h, e⟩
    refine IsPullback.of_bot h ?_ (changeSquare X g)
    apply (Over.isPullback_of_binaryFan_isLimit (BinaryFan.mk prod.fst prod.snd)
      (prodIsProd X T)).hom_ext
    · dsimp only [BinaryFan.fst, BinaryFan.mk]
      rw [Category.assoc, Category.assoc, ← Over.comp_left, prod.map_fst, Category.comp_id]
      exact e
    · dsimp only [BinaryFan.snd, BinaryFan.mk]
      rw [Category.assoc, Category.assoc, ← Over.comp_left, prod.map_snd, Over.comp_left,
        ← Category.assoc F.i]
      exact h.w

namespace HilbertPointsModel

variable (M : HilbertPointsModel X n)

/-- The unique map classifying a given family of length `n`. -/
def classify (F : PointSubscheme X S n) : S ⟶ M.H :=
  (M.universal S F).choose

/-- A map equals the classifying map precisely when the family is its pullback
of the universal family, by `HilbertPointsModel.universal`. -/
lemma classify_eq_iff (F : PointSubscheme X S n) (f : S ⟶ M.H) :
    M.classify F = f ↔ ∃ a : F.Z ⟶ M.universalFamily.Z,
      IsPullback a F.i M.universalFamily.i (prod.map (𝟙 X) f).left := by
  constructor
  · rintro rfl
    exact (M.universal S F).choose_spec.1
  · exact fun h ↦ ((M.universal S F).choose_spec.2 f h).symm

/-- Each parameter map comes from a length-`n` family. The rank follows from
`Scheme.Hom.finrank_of_isPullback` applied to the projections. -/
lemma classify_surjective (S : Over (Spec (.of k))) :
    Function.Surjective (M.classify (S := S)) := by
  intro f
  let G := M.universalFamily
  let g := (prod.map (𝟙 X) f).left
  have h := IsPullback.of_hasPullback G.i g
  have hp := h.paste_vert (changeSquare X f)
  let F : PointSubscheme X S n :=
    { Z := pullback G.i g
      i := pullback.snd G.i g
      finite := MorphismProperty.of_isPullback hp G.finite
      flat := MorphismProperty.of_isPullback hp G.flat
      finitePresentation := MorphismProperty.of_isPullback hp G.finitePresentation
      length := fun s ↦ (Scheme.Hom.finrank_of_isPullback _ _ _ _ hp s).trans (G.length _) }
  exact ⟨F, (M.classify_eq_iff F f).mpr ⟨_, h⟩⟩

/-- A family is classified by the composite with `g` exactly when its projection
is a pullback along `g` by a map of total spaces compatible with the maps to `X`. -/
lemma classify_eq_comp_iff (F : PointSubscheme X S n) (G : PointSubscheme X T n)
    (g : S ⟶ T) :
    M.classify F = g ≫ M.classify G ↔ ∃ a : F.Z ⟶ G.Z,
      IsPullback a F.projection G.projection g.left ∧ a ≫ G.ambient = F.ambient := by
  obtain ⟨b, hb⟩ := (M.classify_eq_iff G _).mp rfl
  rw [M.classify_eq_iff]
  have e : (prod.map (𝟙 X) g).left ≫ (prod.map (𝟙 X) (M.classify G)).left =
      (prod.map (𝟙 X) (g ≫ M.classify G)).left := by
    rw [← Over.comp_left, prod.map_map, Category.id_comp]
  rw [← e]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨_, (F.cartesian_iff G g _).mp (IsPullback.of_right' hc hb)⟩
  · rintro ⟨a, ha⟩
    exact ⟨_, ((F.cartesian_iff G g a).mpr ha).paste_horiz hb⟩

end HilbertPointsModel

end MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes
