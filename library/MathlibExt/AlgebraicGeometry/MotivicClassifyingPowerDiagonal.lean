/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicPowerCartanModels
import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# The shared classifying-space coordinate in the Cartan diagonal

On representatives the map sends `((x, y), b)` to `((x, b), (y, b))`. If any one
coordinate is the basepoint, the image is the basepoint. This gives descent through
both smash quotients, which are pushouts evaluated on each scheme and simplex.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open MathlibExt.AlgebraicGeometry
open FiniteTransferCycleModels PointedMotivicModels PointedMotivicQuotients
open MotivicCohomologyProducts GeneralMotivicBundleThom MotivicPowerCartanModels
open MotivicFinitePermutationModels MotivicGeometricClassifyingSpaces

namespace WantedExt.AlgebraicGeometry.MotivicReducedPowerWanted

variable {k : Type} [Field k]

private abbrev ev (U : (SmoothScheme k)ᵒᵖ) (n : SimplexCategoryᵒᵖ) : Spaces (k := k) ⥤ Type 1 :=
  (evaluation _ _).obj U ⋙ (evaluation _ _).obj n

variable {U : (SmoothScheme k)ᵒᵖ} {n : SimplexCategoryᵒᵖ}

private abbrev pt (X : PointedSpaces (k := k)) := (ev U n).map X.hom PUnit.unit

private lemma pair_ext {X Y : PointedSpaces (k := k)} {a b : (ev U n).obj (X.right ⨯ Y.right)}
    (h₁ : (ev U n).map prod.fst a = (ev U n).map prod.fst b)
    (h₂ : (ev U n).map prod.snd a = (ev U n).map prod.snd b) : a = b := by
  let l := isLimitOfHasBinaryProductOfPreservesLimit (ev U n) X.right Y.right
  have h : (↾fun _ : PUnit.{2} => a) = (↾fun _ : PUnit.{2} => b) :=
    BinaryFan.IsLimit.hom_ext l (by ext; exact h₁) (by ext; exact h₂)
  exact ConcreteCategory.congr_hom h PUnit.unit

private lemma pair_fst (X Y : PointedSpaces (k := k)) (x : (ev U n).obj X.right)
    (y : (ev U n).obj Y.right) :
    (ev U n).map prod.fst (productSimplex X Y n U x y) = x := by
  let F := (evaluation (SmoothScheme k)ᵒᵖ SSet.{1}).obj U
  change (F.map (prod.fst : X.right ⨯ Y.right ⟶ X.right)).app n _ = x
  rw [productSimplex, ← SSet.yonedaEquiv_comp, Category.assoc]
  change SSet.yonedaEquiv (prod.lift _ _ ≫ inv (prodComparison F X.right Y.right) ≫
    F.map prod.fst) = x
  rw [inv_prodComparison_map_fst, prod.lift_fst, Equiv.apply_symm_apply]

private lemma pair_snd (X Y : PointedSpaces (k := k)) (x : (ev U n).obj X.right)
    (y : (ev U n).obj Y.right) :
    (ev U n).map prod.snd (productSimplex X Y n U x y) = y := by
  let F := (evaluation (SmoothScheme k)ᵒᵖ SSet.{1}).obj U
  change (F.map (prod.snd : X.right ⨯ Y.right ⟶ Y.right)).app n _ = y
  rw [productSimplex, ← SSet.yonedaEquiv_comp, Category.assoc]
  change SSet.yonedaEquiv (prod.lift _ _ ≫ inv (prodComparison F X.right Y.right) ≫
    F.map prod.snd) = y
  rw [inv_prodComparison_map_snd, prod.lift_snd, Equiv.apply_symm_apply]

private lemma lift_at (X Y : PointedSpaces (k := k)) {W : Spaces (k := k)}
    (f : W ⟶ X.right) (g : W ⟶ Y.right) (w : (ev U n).obj W) :
    (ev U n).map (prod.lift f g) w =
      productSimplex X Y n U ((ev U n).map f w) ((ev U n).map g w) := by
  apply pair_ext (X := X) (Y := Y)
  · rw [pair_fst]
    exact congrArg (fun h : W ⟶ X.right => (ev U n).map h w) (prod.lift_fst f g)
  · rw [pair_snd]
    exact congrArg (fun h : W ⟶ Y.right => (ev U n).map h w) (prod.lift_snd f g)

private abbrev leftLeg (X Y : PointedSpaces (k := k)) : X.right ⟶ wedge X Y :=
  pushout.inl X.hom Y.hom

private abbrev rightLeg (X Y : PointedSpaces (k := k)) : Y.right ⟶ wedge X Y :=
  pushout.inr X.hom Y.hom

private lemma left_axis (X Y : PointedSpaces (k := k)) (x : (ev U n).obj X.right) :
    (ev U n).map (wedgeToProduct X Y) ((ev U n).map (leftLeg X Y) x) =
      productSimplex X Y n U x (pt Y) := by
  let g := CartesianMonoidalCategory.isTerminalTensorUnit.from X.right ≫ Y.hom
  have h : leftLeg X Y ≫ wedgeToProduct X Y = prod.lift (𝟙 X.right) g := pushout.inl_desc ..
  exact (congrArg (fun f => (ev U n).map f x) h).trans (lift_at X Y (𝟙 _) g x)

private lemma right_axis (X Y : PointedSpaces (k := k)) (y : (ev U n).obj Y.right) :
    (ev U n).map (wedgeToProduct X Y) ((ev U n).map (rightLeg X Y) y) =
      productSimplex X Y n U (pt X) y := by
  let f := CartesianMonoidalCategory.isTerminalTensorUnit.from Y.right ≫ X.hom
  have h : rightLeg X Y ≫ wedgeToProduct X Y = prod.lift f (𝟙 Y.right) := pushout.inr_desc ..
  exact (congrArg (fun g => (ev U n).map g y) h).trans (lift_at X Y f (𝟙 _) y)

private lemma wedge_collapsed (X Y : PointedSpaces (k := k)) (w : (ev U n).obj (wedge X Y)) :
    (ev U n).map (smashQuotient X Y) ((ev U n).map (wedgeToProduct X Y) w) =
      pt (smash X Y) :=
  congrArg (fun f : wedge X Y ⟶ (smash X Y).right => (ev U n).map f w)
    (pushout.condition (f := wedgeToProduct X Y)
      (g := CartesianMonoidalCategory.isTerminalTensorUnit.from (wedge X Y)))

private lemma smash_pt_right (X Y : PointedSpaces (k := k)) (x : (ev U n).obj X.right) :
    smashSection X Y n U x (pt Y) = pt (smash X Y) := by
  unfold smashSection
  rw [← left_axis]
  exact wedge_collapsed ..

private lemma smash_pt_left (X Y : PointedSpaces (k := k)) (y : (ev U n).obj Y.right) :
    smashSection X Y n U (pt X) y = pt (smash X Y) := by
  unfold smashSection
  rw [← right_axis]
  exact wedge_collapsed ..

private lemma smash_square (X Y : PointedSpaces (k := k)) :
    IsPushout ((ev U n).map (wedgeToProduct X Y))
      ((ev U n).map (CartesianMonoidalCategory.isTerminalTensorUnit.from (wedge X Y)))
      ((ev U n).map (smashQuotient X Y)) ((ev U n).map (smash X Y).hom) :=
  (IsPushout.of_hasPushout _ _).map (ev U n)

private lemma representatives (X Y : PointedSpaces (k := k)) (s : (ev U n).obj (smash X Y).right) :
    ∃ x y, smashSection X Y n U x y = s := by
  rcases Types.eq_or_eq_of_isPushout (smash_square X Y) s with ⟨p, rfl⟩ | ⟨t, rfl⟩
  · refine ⟨(ev U n).map prod.fst p, (ev U n).map prod.snd p, ?_⟩
    apply congrArg ((ev U n).map (smashQuotient X Y))
    exact pair_ext (pair_fst ..) (pair_snd ..)
  · exact ⟨pt X, pt Y, smash_pt_left ..⟩

-- Descend a function of two simplex coordinates through the evaluated smash pushout.
private def descend (X Y : PointedSpaces (k := k)) {T : Type 1} (t : T)
    (f : (ev U n).obj X.right → (ev U n).obj Y.right → T)
    (hl : ∀ y, f (pt X) y = t) (hr : ∀ x, f x (pt Y) = t) :
    (ev U n).obj (smash X Y).right ⟶ T :=
  let g (p : (ev U n).obj (X.right ⨯ Y.right)) :=
    f ((ev U n).map prod.fst p) ((ev U n).map prod.snd p)
  (smash_square X Y).desc (↾g) (↾fun _ => t) (by
    ext w
    rcases Types.eq_or_eq_of_isPushout ((IsPushout.of_hasPushout X.hom Y.hom).map (ev U n)) w
      with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · refine (congrArg g (left_axis X Y x)).trans ?_
      dsimp only [g]
      rw [pair_fst, pair_snd]
      exact hr x
    · refine (congrArg g (right_axis X Y y)).trans ?_
      dsimp only [g]
      rw [pair_fst, pair_snd]
      exact hl y)

private lemma descend_pair (X Y : PointedSpaces (k := k)) {T : Type 1} (t : T)
    (f : (ev U n).obj X.right → (ev U n).obj Y.right → T) (hl hr)
    (x : (ev U n).obj X.right) (y : (ev U n).obj Y.right) :
    descend X Y t f hl hr (smashSection X Y n U x y) = f x y := by
  let g : (ev U n).obj (X.right ⨯ Y.right) ⟶ T :=
    ↾fun p => f ((ev U n).map prod.fst p) ((ev U n).map prod.snd p)
  change ((ev U n).map (smashQuotient X Y) ≫ (smash_square X Y).desc g _ _)
    (productSimplex X Y n U x y) = _
  rw [IsPushout.inl_desc]
  change f _ _ = f x y
  rw [pair_fst, pair_snd]

private abbrev target (X Y B : PointedSpaces (k := k)) := smash (smash X B) (smash Y B)

private def inner (X Y B : PointedSpaces (k := k)) (b : (ev U n).obj B.right) :=
  descend X Y (pt (target X Y B))
    (fun x y => smashSection (smash X B) (smash Y B) n U
      (smashSection X B n U x b) (smashSection Y B n U y b))
    (fun y => by rw [smash_pt_left, smash_pt_left])
    (fun x => by rw [smash_pt_left, smash_pt_right])

private def diagonalAt (X Y B : PointedSpaces (k := k)) :=
  descend (smash X Y) B (pt (U := U) (n := n) (target X Y B)) (fun s b => inner X Y B b s)
    (fun b => by
      rw [← smash_pt_left X Y (pt Y), inner, descend_pair, smash_pt_left, smash_pt_left])
    (fun s => by
      obtain ⟨x, y, rfl⟩ := representatives X Y s
      rw [inner, descend_pair, smash_pt_right, smash_pt_left])

private lemma diagonalAt_pair (X Y B : PointedSpaces (k := k))
    (x : (ev U n).obj X.right) (y : (ev U n).obj Y.right) (b : (ev U n).obj B.right) :
    diagonalAt X Y B (smashSection (smash X Y) B n U (smashSection X Y n U x y) b) =
      smashSection (smash X B) (smash Y B) n U (smashSection X B n U x b)
        (smashSection Y B n U y b) := by
  rw [diagonalAt, descend_pair, inner, descend_pair]

private lemma restrict_pair {V : (SmoothScheme k)ᵒᵖ} {m : SimplexCategoryᵒᵖ}
    (a : ev U n ⟶ ev V m) (X Y : PointedSpaces (k := k))
    (x : (ev U n).obj X.right) (y : (ev U n).obj Y.right) :
    a.app (smash X Y).right (smashSection X Y n U x y) =
      smashSection X Y m V (a.app X.right x) (a.app Y.right y) := by
  have nat {A C : Spaces (k := k)} (f : A ⟶ C) (z : (ev U n).obj A) :
      a.app C ((ev U n).map f z) = (ev V m).map f (a.app A z) :=
    ConcreteCategory.congr_hom (a.naturality f) z
  refine (nat (smashQuotient X Y) (productSimplex X Y n U x y)).trans ?_
  apply congrArg ((ev V m).map (smashQuotient X Y))
  apply pair_ext (X := X) (Y := Y)
  · rw [← nat, pair_fst, pair_fst]
  · rw [← nat, pair_snd, pair_snd]

private lemma restrict_diagonal {V : (SmoothScheme k)ᵒᵖ} {m : SimplexCategoryᵒᵖ}
    (a : ev U n ⟶ ev V m) (X Y B : PointedSpaces (k := k))
    (s : (ev U n).obj (smash (smash X Y) B).right) :
    diagonalAt X Y B (a.app _ s) = a.app _ (diagonalAt X Y B s) := by
  obtain ⟨xy, b, rfl⟩ := representatives _ _ s
  obtain ⟨x, y, rfl⟩ := representatives X Y xy
  simp only [restrict_pair, diagonalAt_pair]

private def diagonal (X Y B : PointedSpaces (k := k)) : ClassifyingPowerDiagonal B X Y where
  map := Under.homMk
    { app U :=
        { app n := diagonalAt X Y B
          naturality n m f := by
            ext s
            exact restrict_diagonal (Functor.whiskerLeft ((evaluation _ _).obj U)
              ((evaluation _ _).map f)) X Y B s }
      naturality U V f := by
        ext n s
        exact restrict_diagonal (Functor.whiskerRight ((evaluation _ _).map f)
          ((evaluation _ _).obj n)) X Y B s } (by
      ext U n t
      change diagonalAt X Y B (pt (smash (smash X Y) B)) = pt (target X Y B)
      rw [← smash_pt_left (smash X Y) B (pt B), ← smash_pt_left X Y (pt Y),
        diagonalAt_pair, smash_pt_left, smash_pt_left])
  normalization U n x y b := diagonalAt_pair X Y B x y b

/-- The product diagonal is fixed on every original simplex and classifying-space coordinate. -/
public def classifyingPowerDiagonal {ell : ℕ}
    [Gprime : ConstantGroupGeometry (k := k) (H := Equiv.Perm (Fin ell))]
    {G : GeometricApproximation (k := k) (H := Equiv.Perm (Fin ell))}
    (X Y : PointedSpaces (k := k)) : ClassifyingPowerDiagonal (geometricClassifyingSpace G) X Y :=
  diagonal X Y (geometricClassifyingSpace G)

end WantedExt.AlgebraicGeometry.MotivicReducedPowerWanted
