/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GroupTorsorGeometry.Points
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-!
# Descent of maps from scheme torsors

Invariant morphisms descend along the fppf projection. An equivariant morphism
between torsors over a map of bases identifies the source with the pullback: a lift
exists fppf locally by transitivity and descends by freeness.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.GroupTorsorGeometry

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonObj
open _root_.AlgebraicGeometry

universe u
variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {T V : Over S}

private theorem effectiveEpiOver {X Y : Over S} (p : X ⟶ Y) [EffectiveEpi p.left] :
    EffectiveEpi p := by
  have sq : IsPullback (pullback.fst p p).left (pullback.snd p p).left p.left p.left :=
    (IsPullback.of_hasPullback p p).map (Over.forget S)
  have compat {W : Over S} (e : X ⟶ W)
      (h : ∀ {D : Over S} (a b : D ⟶ X), a ≫ p = b ≫ p → a ≫ e = b ≫ e)
      {Z : Scheme} (a b : Z ⟶ X.left) (w : a ≫ p.left = b ≫ p.left) :
      a ≫ e.left = b ≫ e.left := by
    have hk := congrArg Over.Hom.left (h (pullback.fst p p) (pullback.snd p p) pullback.condition)
    have eqn := congrArg (sq.lift a b w ≫ ·) hk
    simpa only [Over.comp_left, ← Category.assoc, sq.lift_fst, sq.lift_snd] using eqn
  exact ⟨⟨{
    desc := fun e h ↦ Over.homMk (EffectiveEpi.desc p.left e.left (compat e h)) (by
      apply (cancel_epi p.left).1
      simp [← Category.assoc])
    fac := fun e h ↦ Over.OverMorphism.ext (EffectiveEpi.fac p.left e.left (compat e h))
    uniq := fun e h m hm ↦ Over.OverMorphism.ext
      (EffectiveEpi.uniq p.left e.left (compat e h) m.left (congrArg Over.Hom.left hm)) }⟩⟩

private theorem invariant_smul {X Y Z : Over S} [ModObj G X] (e : X ⟶ Y)
    (h : γ[G,X] ≫ e = snd G X ≫ e) (k : Z ⟶ G) (x : Z ⟶ X) :
    (k • x) ≫ e = x ≫ e := by simp [Hom.smul_def, h]

/-- An invariant morphism out of a torsor factors uniquely through its base. -/
theorem Torsor.existsUnique_desc (P : Torsor G T) {Z : Over S} (e : P.total ⟶ Z)
    (h : γ[G,P.total] ≫ e = snd G P.total ≫ e) : ∃! d : T ⟶ Z, P.projection ≫ d = e := by
  have cover := effectiveEpiOver P.projection
  have compat {D : Over S} (x y : D ⟶ P.total) (w : x ≫ P.projection = y ≫ P.projection) :
      x ≫ e = y ≫ e := by
    obtain ⟨k, rfl, _⟩ := P.existsUnique_smul_eq x y w
    exact (invariant_smul e h k x).symm
  exact ⟨EffectiveEpi.desc P.projection e compat, EffectiveEpi.fac ..,
    fun m hm ↦ EffectiveEpi.uniq _ _ _ m hm⟩

/-- An equivariant map of torsors is Cartesian over its map of bases. -/
theorem Torsor.isPullback_of_equivariant (P : Torsor G T) (Q : Torsor G V)
    (e : P.total ⟶ Q.total) [IsModHom G e] (f : T ⟶ V)
    (w : e ≫ Q.projection = P.projection ≫ f) : IsPullback e P.projection Q.projection f := by
  have unique {Z : Over S} {x y : Z ⟶ P.total} (he : x ≫ e = y ≫ e)
      (hp : x ≫ P.projection = y ≫ P.projection) : x = y := by
    obtain ⟨k, hk, _⟩ := P.existsUnique_smul_eq x y hp
    have free := Q.existsUnique_smul_eq (x ≫ e) (x ≫ e) rfl
    have hke : k • (x ≫ e) = x ≫ e := by rw [← IsModHom.map_smul, hk, he]
    have hk1 : k = 1 := free.unique hke (one_smul _ _)
    simpa only [hk1, one_smul] using hk
  refine IsPullback.mk' w (fun {_ _ _} he hp ↦ unique he hp) ?_
  intro Z y t ht
  let r := pullback.snd P.projection t
  let x := pullback.fst P.projection t
  have sq : IsPullback x r P.projection t := .of_hasPullback _ _
  have sr := sq.map (Over.forget S)
  have flat : Flat r.left := MorphismProperty.of_isPullback sr P.flat
  have pres : LocallyOfFinitePresentation r.left := MorphismProperty.of_isPullback sr P.presentation
  have surj : Surjective r.left := MorphismProperty.of_isPullback sr P.surjective
  have cover := effectiveEpiOver r
  have hw : (x ≫ e) ≫ Q.projection = (r ≫ y) ≫ Q.projection := by
    simp only [Category.assoc, w, ht, reassoc_of% sq.w]
  obtain ⟨k, hk, _⟩ := Q.existsUnique_smul_eq (x ≫ e) (r ≫ y) hw
  let z := k • x
  have ze : z ≫ e = r ≫ y := (IsModHom.map_smul e k x).trans hk
  have zp : z ≫ P.projection = r ≫ t := (invariant_smul _ P.invariant k x).trans sq.w
  have compat {D : Over S} (a b : D ⟶ _) (hab : a ≫ r = b ≫ r) : a ≫ z = b ≫ z := by
    apply unique
    · simpa only [Category.assoc, ze] using hab =≫ y
    · simpa only [Category.assoc, zp] using hab =≫ t
  let d := EffectiveEpi.desc r z compat
  have hd : r ≫ d = z := EffectiveEpi.fac ..
  exact ⟨d, (cancel_epi r).1 (by rw [← Category.assoc, hd, ze]),
    (cancel_epi r).1 (by rw [← Category.assoc, hd, zp])⟩

end MathlibExt.AlgebraicGeometry.GroupTorsorGeometry
