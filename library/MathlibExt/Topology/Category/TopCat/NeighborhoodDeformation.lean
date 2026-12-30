/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Category.TopCat.PushoutOpenComplement
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.UnitInterval
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-!
# Neighborhood deformations

A neighborhood deformation of a map `i : K ⟶ L` of topological spaces consists of a height function
on `L`, whose zero set is the image of `i`, and of a deformation of `L`, which fixes the image of
`i`, preserves the points of height less than one and moves them into the image of `i`. If `i` is an
embedding, then `(L, K)` is a neighborhood deformation retract pair. Neighborhood deformations are
inherited by coproducts of maps and by cobase change along arbitrary maps.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Topology
open scoped unitInterval

universe w u

namespace TopCat

/-- A neighborhood deformation of a continuous map `i : K ⟶ L`: a height function whose zero set is
the image of `i` and a deformation of `L`, given by the path of each point, which fixes the image of
`i`, preserves the points of height less than one and moves them into the image of `i`. -/
structure NeighborhoodDeformation {K L : TopCat.{u}} (i : K ⟶ L) where
  /-- The height function. -/
  height : C(L, ℝ)
  /-- The path of each point under the deformation. -/
  path : C(L, C(I, L))
  height_eq_zero_iff : ∀ x, height x = 0 ↔ x ∈ Set.range i
  path_zero : ∀ x, path x 0 = x
  path_base : ∀ y t, path (i y) t = i y
  height_path : ∀ x t, height x < 1 → height (path x t) < 1
  path_one : ∀ x, height x < 1 → path x 1 ∈ Set.range i

namespace NeighborhoodDeformation

variable {K L A Y : TopCat.{u}} {a : K ⟶ A} {i : K ⟶ L} {r : A ⟶ Y} {b : L ⟶ Y}

/-- The points of height less than one. -/
def nbhd (c : NeighborhoodDeformation i) : Set L := {x | c.height x < 1}

theorem isOpen_nbhd (c : NeighborhoodDeformation i) : IsOpen c.nbhd :=
  isOpen_Iio.preimage c.height.continuous

theorem height_base (c : NeighborhoodDeformation i) (y : K) : c.height (i y) = 0 :=
  (c.height_eq_zero_iff _).2 ⟨y, rfl⟩

/-- The map from `K` to the points of height less than one. -/
def toNbhd (c : NeighborhoodDeformation i) : K ⟶ TopCat.of c.nbhd :=
  TopCat.ofHom ⟨fun x => ⟨i x, by change c.height _ < 1; rw [c.height_base]; exact one_pos⟩,
    by fun_prop⟩

/-- The height function of a neighborhood deformation as a morphism of topological spaces. -/
def heightHom (c : NeighborhoodDeformation i) : L ⟶ TopCat.of (ULift.{u} ℝ) :=
  TopCat.ofHom ⟨fun x => ULift.up (c.height x), by fun_prop⟩

theorem comp_heightHom (c : NeighborhoodDeformation i) (a : K ⟶ A) :
    a ≫ TopCat.const (ULift.up 0) = i ≫ c.heightHom := by
  ext y; exact (c.height_base y).symm

/-- A neighborhood deformation of `i` gives one of its cobase change along any map. -/
def pushout (sq : IsPushout a i r b) (c : NeighborhoodDeformation i) :
    NeighborhoodDeformation r := by
  let h : Y ⟶ TopCat.of (ULift.{u} ℝ) :=
    sq.desc (TopCat.const (ULift.up 0)) c.heightHom (c.comp_heightHom a)
  let p₁ : A ⟶ TopCat.of C(I, Y) :=
    TopCat.ofHom ⟨fun x => ContinuousMap.const I (r x), by fun_prop⟩
  let p₂ : L ⟶ TopCat.of C(I, Y) := TopCat.ofHom ⟨fun x => b.hom.comp (c.path x), by fun_prop⟩
  have hp : a ≫ p₁ = i ≫ p₂ := by
    ext y t
    change r (a y) = b (c.path (i y) t)
    rw [c.path_base]
    exact ConcreteCategory.congr_hom sq.w y
  let p : Y ⟶ TopCat.of C(I, Y) := sq.desc p₁ p₂ hp
  have h₁ (x : A) : (h (r x)).down = 0 :=
    congrArg ULift.down (ConcreteCategory.congr_hom (sq.inl_desc ..) x)
  have h₂ (x : L) : (h (b x)).down = c.height x :=
    congrArg ULift.down (ConcreteCategory.congr_hom (sq.inr_desc ..) x)
  have h₃ (x : A) (t : I) : (p (r x) : C(I, Y)) t = r x :=
    congrArg (fun g : C(I, Y) => g t) (ConcreteCategory.congr_hom (sq.inl_desc p₁ p₂ hp) x)
  have h₄ (x : L) (t : I) : (p (b x) : C(I, Y)) t = b (c.path x t) :=
    congrArg (fun g : C(I, Y) => g t) (ConcreteCategory.congr_hom (sq.inr_desc p₁ p₂ hp) x)
  have hw (y : K) : b (i y) = r (a y) := (ConcreteCategory.congr_hom sq.w y).symm
  have cov (y : Y) : (∃ x, r x = y) ∨ ∃ x, b x = y :=
    Types.eq_or_eq_of_isPushout (sq.map (forget TopCat)) y
  exact
    { height := ⟨fun y => (h y).down, by fun_prop⟩
      path := p.hom
      height_eq_zero_iff := by
        intro y
        change (h y).down = 0 ↔ _
        refine ⟨fun e => ?_, ?_⟩
        · obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := cov y
          · exact ⟨x, rfl⟩
          · obtain ⟨z, rfl⟩ := (c.height_eq_zero_iff x).1 ((h₂ x).symm.trans e)
            exact ⟨a z, (hw z).symm⟩
        · rintro ⟨x, rfl⟩
          exact h₁ x
      path_zero := by
        intro y
        obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := cov y
        · exact h₃ x 0
        · exact (h₄ x 0).trans (congrArg b (c.path_zero x))
      path_base := h₃
      height_path := by
        intro y t e
        change (h ((p y : C(I, Y)) t)).down < 1
        obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := cov y
        · rw [h₃, h₁]; exact one_pos
        · rw [h₄, h₂]; exact c.height_path x t ((h₂ x).symm.trans_lt e)
      path_one := by
        intro y e
        obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := cov y
        · exact ⟨x, (h₃ x 1).symm⟩
        · obtain ⟨z, hz⟩ := c.path_one x ((h₂ x).symm.trans_lt e)
          exact ⟨a z, (hw z).symm.trans ((congrArg b hz).trans (h₄ x 1).symm)⟩ }

theorem height_pushout (sq : IsPushout a i r b) (c : NeighborhoodDeformation i) (x : L) :
    (c.pushout sq).height (b x) = c.height x := by
  have h := ConcreteCategory.congr_hom
    (sq.inr_desc (TopCat.const (ULift.up 0)) c.heightHom (c.comp_heightHom a)) x
  exact congrArg ULift.down h

section Coproduct

variable {J : Type w} {K L : J → TopCat.{u}} {i : ∀ j, K j ⟶ L j}

private theorem exists_inj_eq {F : J → TopCat.{u}} {c : Cofan F} (hc : IsColimit c) (x : c.pt) :
    ∃ j y, c.inj j y = x :=
  Cofan.inj_jointly_surjective_of_isColimit
    (isColimitCofanMkObjOfIsColimit (forget TopCat) _ _
      (hc.ofIsoColimit (Cofan.ext (Iso.refl _)))) x

/-- Neighborhood deformations of the maps `i j` give one of their coproduct. -/
def coproduct (c : ∀ j, NeighborhoodDeformation (i j)) {c₁ : Cofan K} {c₂ : Cofan L}
    (h₁ : IsColimit c₁) (h₂ : IsColimit c₂) (m : c₁.pt ⟶ c₂.pt)
    (hm : ∀ j, c₁.inj j ≫ m = i j ≫ c₂.inj j) : NeighborhoodDeformation m := by
  let h : c₂.pt ⟶ TopCat.of (ULift.{u} ℝ) := Cofan.IsColimit.desc h₂ fun j =>
    TopCat.ofHom ⟨fun x => ULift.up ((c j).height x), by fun_prop⟩
  let q (j : J) : L j ⟶ TopCat.of C(I, c₂.pt) :=
    TopCat.ofHom ⟨fun x => (c₂.inj j).hom.comp ((c j).path x), by fun_prop⟩
  let p : c₂.pt ⟶ TopCat.of C(I, c₂.pt) := Cofan.IsColimit.desc h₂ q
  have hh (j : J) (x : L j) : (h (c₂.inj j x)).down = (c j).height x :=
    congrArg ULift.down (ConcreteCategory.congr_hom (Cofan.IsColimit.fac h₂ _ j) x)
  have hp (j : J) (x : L j) (t : I) :
      (p (c₂.inj j x) : C(I, c₂.pt)) t = c₂.inj j ((c j).path x t) :=
    congrArg (fun g : C(I, c₂.pt) => g t)
      (ConcreteCategory.congr_hom (Cofan.IsColimit.fac h₂ q j) x)
  have hw (j : J) (y : K j) : m (c₁.inj j y) = c₂.inj j (i j y) :=
    ConcreteCategory.congr_hom (hm j) y
  exact
    { height := ⟨fun y => (h y).down, by fun_prop⟩
      path := p.hom
      height_eq_zero_iff := by
        intro y
        change (h y).down = 0 ↔ _
        refine ⟨fun e => ?_, ?_⟩
        · obtain ⟨j, x, rfl⟩ := exists_inj_eq h₂ y
          obtain ⟨z, rfl⟩ := ((c j).height_eq_zero_iff x).1 ((hh j x).symm.trans e)
          exact ⟨c₁.inj j z, hw j z⟩
        · rintro ⟨x, rfl⟩
          obtain ⟨j, x, rfl⟩ := exists_inj_eq h₁ x
          rw [hw, hh, (c j).height_base]
      path_zero := by
        intro y
        obtain ⟨j, x, rfl⟩ := exists_inj_eq h₂ y
        exact (hp j x 0).trans (congrArg _ ((c j).path_zero x))
      path_base := by
        intro y t
        obtain ⟨j, x, rfl⟩ := exists_inj_eq h₁ y
        rw [hw]
        exact (hp j _ t).trans (congrArg _ ((c j).path_base x t))
      height_path := by
        intro y t e
        change (h ((p y : C(I, c₂.pt)) t)).down < 1
        obtain ⟨j, x, rfl⟩ := exists_inj_eq h₂ y
        rw [hp, hh]
        exact (c j).height_path x t ((hh j x).symm.trans_lt e)
      path_one := by
        intro y e
        obtain ⟨j, x, rfl⟩ := exists_inj_eq h₂ y
        obtain ⟨z, hz⟩ := (c j).path_one x ((hh j x).symm.trans_lt e)
        exact ⟨c₁.inj j z, (hw j z).trans ((congrArg _ hz).trans (hp j x 1).symm)⟩ }

end Coproduct

end NeighborhoodDeformation

end TopCat
