/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GroupTorsorGeometry
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

/-!
# Generalized points of a scheme torsor

For a `G`-invariant projection `p : P ⟶ T`, the action-to-relation map is invertible if and
only if, for every test scheme `Z` over the ground scheme, two `Z`-points of `P` with the
same image in `T` differ by a unique `Z`-point of `G`.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.GroupTorsorGeometry

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonObj
open _root_.AlgebraicGeometry

universe u
variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {P T : Over S} [ModObj G P]

private theorem relation_square_iff {p : P ⟶ T} (h : γ[G,P] ≫ p = snd G P ≫ p) :
    IsIso (relation G γ[G,P] p h) ↔ IsPullback (snd G P) γ[G,P] p p := by
  constructor
  · intro hi
    apply IsPullback.of_map (Over.forget S) h.symm
    exact IsPullback.of_iso_pullback ⟨congrArg Over.Hom.left h.symm⟩
      (asIso (relation G γ[G,P] p h)) (pullback.lift_fst ..) (pullback.lift_snd ..)
  · intro sq
    let s := sq.map (Over.forget S)
    have he : relation G γ[G,P] p h = s.isoPullback.hom := by
      apply pullback.hom_ext
      · exact (pullback.lift_fst ..).trans s.isoPullback_hom_fst.symm
      · exact (pullback.lift_snd ..).trans s.isoPullback_hom_snd.symm
    rw [he]
    infer_instance

/-- A torsor relation is invertible if and only if its action is simply transitive
on the fibers of generalized points. -/
theorem isIso_relation_iff {p : P ⟶ T} (h : γ[G,P] ≫ p = snd G P ≫ p) :
    IsIso (relation G γ[G,P] p h) ↔ ∀ {Z : Over S} (x y : Z ⟶ P),
      x ≫ p = y ≫ p → ∃! k : Z ⟶ G, k • x = y := by
  rw [relation_square_iff]
  constructor
  · intro sq Z x y w
    let l := sq.lift x y w
    have hx : l ≫ snd G P = x := sq.lift_fst ..
    have hy : l ≫ γ[G,P] = y := sq.lift_snd ..
    have hl : lift (l ≫ fst G P) x = l := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [hx]
    refine ⟨l ≫ fst G P, ?_, ?_⟩
    · simpa only [Hom.smul_def, hl] using hy
    · intro k hk
      have e : lift k x = l := sq.hom_ext (by simpa using hx.symm) (hk.trans hy.symm)
      rw [← e, lift_fst]
  · intro H
    apply IsPullback.mk' h.symm
    · intro Z a b hx hy
      have eqn (c : Z ⟶ G ⊗ P) : (c ≫ fst G P) • (c ≫ snd G P) = c ≫ γ[G,P] := by
        simp [Hom.smul_def, ← comp_lift]
      have hw : (a ≫ snd G P) ≫ p = (a ≫ γ[G,P]) ≫ p := by simp [h]
      apply CartesianMonoidalCategory.hom_ext _ _ _ hx
      exact (H _ _ hw).unique (eqn a) (by rw [hx, hy]; exact eqn b)
    · intro Z x y w
      obtain ⟨k, hk, _⟩ := H x y w
      exact ⟨lift k x, lift_snd .., hk⟩

/-- Two generalized points above the same base point differ by a unique group element. -/
theorem Torsor.existsUnique_smul_eq (A : Torsor G T) {Z : Over S} (x y : Z ⟶ A.total)
    (w : x ≫ A.projection = y ≫ A.projection) : ∃! k : Z ⟶ G, k • x = y :=
  (isIso_relation_iff A.invariant).mp A.relation_isIso x y w

end MathlibExt.AlgebraicGeometry.GroupTorsorGeometry
