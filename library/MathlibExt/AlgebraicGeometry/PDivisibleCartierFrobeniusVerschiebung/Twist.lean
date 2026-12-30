/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PDivisibleBaseChangeModels
public import MathlibExt.AlgebraicGeometry.PDivisibleGroupMaps

/-!
# Base change and relative Frobenius for a p-divisible group

For a prime `p`, pullback of a `p`-divisible group along an arbitrary scheme morphism pulls
back its finite levels, divisions and kernel squares; the height is composed with the base
morphism. If the base is a scheme over `𝔽_p`, pullback along its absolute Frobenius gives
the Frobenius twist, and the relative Frobenius maps of the levels form a tower morphism.
-/

public section

namespace MathlibExt.AlgebraicGeometry.PDivisibleCartierFrobeniusVerschiebung

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MonObj
open PDivisibleGroupSchemes PDivisibleBaseChangeModels
open scoped CategoryTheory.Obj

attribute [local instance] pullbackMonoidal

variable {p : ℕ} [Fact p.Prime] {S T : Scheme.{0}} (G : PDivisibleGroup S p) (f : T ⟶ S)

/-- Slice pullback of a commutative group object carries multiplication by `n`
to multiplication by `n` on the pulled-back group. -/
theorem map_multiply {X : Over S} [GrpObj X] [IsCommMonObj X] (n : ℕ) :
    (Over.pullback f).map (multiply S X n) = (𝟙 ((Over.pullback f).obj X)) ^ n := by
  let P := Over.pullback f
  exact (map_pow (P.homMonoidHom (X := X) (M := X)) (𝟙 X) n).trans
    (congrArg (· ^ n) (P.map_id X))

private theorem pulled_kernel (n m : ℕ) :
    let P := Over.pullback f
    IsPullback (P.map (G.levels.map (homOfLE (Nat.le_add_right n m))))
      (toUnit (P.obj (G.levels.obj n))) (P.map (multiply S (G.levels.obj (n+m)) (p^n)))
      η[P.obj (G.levels.obj (n+m))] := by
  let P := Over.pullback f
  let e := (Functor.Monoidal.εIso P).symm
  apply ((G.kernel n m).map P).of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _)
  · simp [P]
  · exact toUnit_unique _ _
  · simp [P]
  · simp [e, P]

/-- Pull back all levels, transition maps and divisions of a p-divisible group. -/
@[expose] noncomputable def baseChange : BaseChange p G f := by
  let P := Over.pullback f
  let H : PDivisibleGroup T p := {
    levels := G.levels ⋙ P
    group := fun n => P.grpObjObj (G := G.levels.obj n)
    commutative := fun n => inferInstanceAs (IsCommMonObj (P.obj (G.levels.obj n)))
    finite := fun n => inferInstanceAs (IsFinite (pullback.snd (G.levels.obj n).hom f))
    flat := fun n => inferInstanceAs (Flat (pullback.snd (G.levels.obj n).hom f))
    presentation := fun n => inferInstanceAs
      (LocallyOfFinitePresentation (pullback.snd (G.levels.obj n).hom f))
    height := LocallyConstant.comap ⟨f, f.continuous⟩ G.height
    rank := fun n t => (Scheme.Hom.finrank_pullback_snd _ f t).trans (G.rank n (f t))
    zero := ⟨P.mapIso (G.zero.some) ≪≫ (Functor.Monoidal.εIso P).symm⟩
    transition_group := fun {n m} h => inferInstanceAs (IsMonHom (P.map (G.levels.map (homOfLE h))))
    closed := fun h => MorphismProperty.overPullbackMap (P := @IsClosedImmersion) f _ (G.closed h)
    kernel := fun n m => by
      have h := pulled_kernel G f n m
      dsimp only at h
      rw [map_multiply] at h
      exact h
    divide := fun n m => P.map (G.divide n m)
    divide_group := fun n m => inferInstanceAs (IsMonHom (P.map (G.divide n m)))
    factor := fun n m => by
      change P.map _ ≫ P.map _ = _
      rw [← P.map_comp, G.factor]
      exact map_multiply f _
    divide_finite := fun n m =>
      MorphismProperty.overPullbackMap (P := @IsFinite) f _ (G.divide_finite n m)
    divide_flat := fun n m => MorphismProperty.overPullbackMap (P := @Flat) f _ (G.divide_flat n m)
    divide_presentation := fun n m => MorphismProperty.overPullbackMap
      (P := @LocallyOfFinitePresentation) f _ (G.divide_presentation n m)
    divide_surjective := fun n m => (MorphismProperty.overPullbackMap (P := @Surjective) f _
      ⟨G.divide_surjective n m⟩).1 }
  exact { group := H
          levels := Iso.refl _
          groups := fun n => inferInstanceAs (IsMonHom (𝟙 (P.obj (G.levels.obj n))))
          divisions := fun n m => (Category.comp_id _).trans (Category.id_comp _).symm
          height := fun _ => rfl }

open FrobeniusGeometry

variable (p) (U : Over (Spec (.of (ZMod p))))

private theorem relativeSquare (X : Over U.left) :
    absoluteFrobenius X.left p (isInCharacteristic_of_over ((Over.map U.hom).obj X)) ≫ X.hom =
      X.hom ≫ frobeniusBase p U :=
  absoluteFrobenius_naturality p _ (isInCharacteristic_of_over U) X.hom

/-- Relative Frobenius as a natural transformation on all schemes over the base. -/
@[expose] noncomputable def relativeNat : 𝟭 (Over U.left) ⟶ Over.pullback (frobeniusBase p U) where
  app X := Over.homMk (pullback.lift (f := X.hom) (g := frobeniusBase p U)
    (absoluteFrobenius X.left p (isInCharacteristic_of_over ((Over.map U.hom).obj X))) X.hom
    (by exact relativeSquare p U X))
    (pullback.lift_snd _ _ _)
  naturality X Y g := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · simp only [Over.comp_left, Over.homMk_left, Functor.id_map, Category.assoc,
        pullback.lift_fst, Over.pullback_map_left, pullback.lift_fst_assoc]
      exact (absoluteFrobenius_naturality p _ _ g.left).symm
    · simp only [Over.comp_left, Over.homMk_left, Functor.id_map, Category.assoc,
        pullback.lift_snd, Over.pullback_map_left]
      exact Over.w g

/-- Relative Frobenius preserves the internal monoid law. -/
theorem relativeNat_group (X : Over U.left) [MonObj X] :
    IsMonHom ((relativeNat p U).app X) := by
  let e := Functor.mapMonIdIso (C := Over U.left)
  let a := Functor.mapMonNatTrans (relativeNat p U)
  let g := (e.inv ≫ a).app (Mon.mk X)
  have h : g.hom = (relativeNat p U).app X := Category.id_comp _
  rw [← h]
  exact inferInstanceAs (IsMonHom g.hom)

/-- The first pullback projection of relative Frobenius is absolute Frobenius. -/
theorem relativeNat_fst (X : Over U.left) :
    ((relativeNat p U).app X).left ≫ pullback.fst X.hom (frobeniusBase p U) =
      absoluteFrobenius X.left p (isInCharacteristic_of_over ((Over.map U.hom).obj X)) :=
  pullback.lift_fst _ _ _

variable (G₀ : PDivisibleGroup U.left p)

/-- The natural transformation recovers the specified Frobenius pullback lift at each level. -/
theorem relativeNat_level (n : ℕ) :
    (relativeNat p U).app (G₀.levels.obj n) = relativeFrobenius p U G₀ n := rfl

/-- Relative Frobenius from a p-divisible group to its Frobenius base change. -/
noncomputable def towerFrobenius : PDivisibleGroupMaps.Hom p G₀
    (baseChange G₀ (frobeniusBase p U)).group where
  levels := {
    app := fun n => (relativeNat p U).app (G₀.levels.obj n)
    naturality := fun _ _ j => (relativeNat p U).naturality (G₀.levels.map j) }
  group n := relativeNat_group p U (G₀.levels.obj n)

/-- Each component of the tower map is the relative Frobenius of its level. -/
theorem towerFrobenius_source (n : ℕ) : (towerFrobenius p U G₀).levels.app n ≫
    (baseChange G₀ (frobeniusBase p U)).levels.hom.app n = relativeFrobenius p U G₀ n :=
  Category.comp_id _

end MathlibExt.AlgebraicGeometry.PDivisibleCartierFrobeniusVerschiebung
