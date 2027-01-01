/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.AlgebraicGeometry.Correspondence.SupportGraphPullback.Geometry

/-!
# Ambient lift of a support-product map

A map between support products over the base lifts to the graph ambient schemes.
The lift is compatible with both product projections and is a Cartesian base
change of the product map. If the product map preserves the left target, the
square it forms with its lift and the two left graphs commutes and is Cartesian.

## Main declarations

* `AlgebraicGeometry.supportGraphProductMapAmbientLift`
* `AlgebraicGeometry.supportGraphProductMapAmbientLift_fst`
* `AlgebraicGeometry.supportGraphProductMapAmbientLift_snd`
* `AlgebraicGeometry.supportGraphProductMapAmbientLift_isPullback`
* `AlgebraicGeometry.supportGraphProductMapAmbientLift_leftGraph_comm`
* `AlgebraicGeometry.supportGraphProductMapAmbientLift_leftGraph_isPullback`
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The lift of a map of support products over the base to the graph ambient schemes. -/
def supportGraphProductMapAmbientLift
    {S V W₁ W₀ Y : Scheme.{u}} (a : V ⟶ Y) (b₁ : W₁ ⟶ Y) (b₀ : W₀ ⟶ Y) (p : Y ⟶ S)
    (h : supportProductScheme a b₁ p ⟶ supportProductScheme a b₀ p)
    (hb : h ≫ supportProductBase a b₀ p = supportProductBase a b₁ p) :
    supportGraphAmbientScheme a b₁ p ⟶ supportGraphAmbientScheme a b₀ p :=
  pullback.lift (pullback.fst (supportProductBase a b₁ p) p ≫ h)
    (pullback.snd (supportProductBase a b₁ p) p) (by
      rw [Category.assoc, hb]
      exact pullback.condition)

/-- The ambient lift followed by the first projection is the first projection followed by the
support-product map. -/
theorem supportGraphProductMapAmbientLift_fst
    {S V W₁ W₀ Y : Scheme.{u}} (a : V ⟶ Y) (b₁ : W₁ ⟶ Y) (b₀ : W₀ ⟶ Y) (p : Y ⟶ S)
    (h : supportProductScheme a b₁ p ⟶ supportProductScheme a b₀ p)
    (hb : h ≫ supportProductBase a b₀ p = supportProductBase a b₁ p) :
    supportGraphProductMapAmbientLift a b₁ b₀ p h hb ≫ pullback.fst (supportProductBase a b₀ p) p =
      pullback.fst (supportProductBase a b₁ p) p ≫ h := pullback.lift_fst _ _ _

/-- The ambient lift commutes with the projections to `Y`. -/
theorem supportGraphProductMapAmbientLift_snd
    {S V W₁ W₀ Y : Scheme.{u}} (a : V ⟶ Y) (b₁ : W₁ ⟶ Y) (b₀ : W₀ ⟶ Y) (p : Y ⟶ S)
    (h : supportProductScheme a b₁ p ⟶ supportProductScheme a b₀ p)
    (hb : h ≫ supportProductBase a b₀ p = supportProductBase a b₁ p) :
    supportGraphProductMapAmbientLift a b₁ b₀ p h hb ≫ pullback.snd (supportProductBase a b₀ p) p =
      pullback.snd (supportProductBase a b₁ p) p := pullback.lift_snd _ _ _

/-- The square of the ambient lift, the support-product map and the first projections is
Cartesian. -/
theorem supportGraphProductMapAmbientLift_isPullback
    {S V W₁ W₀ Y : Scheme.{u}} (a : V ⟶ Y) (b₁ : W₁ ⟶ Y) (b₀ : W₀ ⟶ Y) (p : Y ⟶ S)
    (h : supportProductScheme a b₁ p ⟶ supportProductScheme a b₀ p)
    (hb : h ≫ supportProductBase a b₀ p = supportProductBase a b₁ p) :
    IsPullback (pullback.fst (supportProductBase a b₁ p) p)
      (supportGraphProductMapAmbientLift a b₁ b₀ p h hb) h
      (pullback.fst (supportProductBase a b₀ p) p) := by
  let g := supportGraphProductMapAmbientLift a b₁ b₀ p h hb
  have hg1 := supportGraphProductMapAmbientLift_fst a b₁ b₀ p h hb
  have hg2 := supportGraphProductMapAmbientLift_snd a b₁ b₀ p h hb
  have hbig : IsPullback (g ≫ pullback.snd (supportProductBase a b₀ p) p)
      (pullback.fst (supportProductBase a b₁ p) p) p (h ≫ supportProductBase a b₀ p) := by
    rw [hg2, hb]
    exact (IsPullback.of_hasPullback (supportProductBase a b₁ p) p).flip
  exact (hbig.of_right hg1 (IsPullback.of_hasPullback (supportProductBase a b₀ p) p).flip).flip

/-- The left graphs commute with the ambient lift of a product map that preserves the left
target. -/
theorem supportGraphProductMapAmbientLift_leftGraph_comm
    {S V W₁ W₀ Y : Scheme.{u}} (a : V ⟶ Y) (b₁ : W₁ ⟶ Y) (b₀ : W₀ ⟶ Y) (p : Y ⟶ S)
    (h : supportProductScheme a b₁ p ⟶ supportProductScheme a b₀ p)
    (hb : h ≫ supportProductBase a b₀ p = supportProductBase a b₁ p)
    (hl : h ≫ supportProductLeftTarget a b₀ p = supportProductLeftTarget a b₁ p) :
    supportProductLeftGraph a b₁ p ≫ supportGraphProductMapAmbientLift a b₁ b₀ p h hb =
      h ≫ supportProductLeftGraph a b₀ p := by
  apply pullback.hom_ext
  · simp only [Category.assoc, supportGraphProductMapAmbientLift_fst,
      supportProductLeftGraph_fst_assoc, supportProductLeftGraph_fst, Category.comp_id]
  · simp only [Category.assoc, supportGraphProductMapAmbientLift_snd, supportProductLeftGraph_snd]
    exact hl.symm

/-- The square of the left graphs, the support-product map and its ambient lift is Cartesian. -/
theorem supportGraphProductMapAmbientLift_leftGraph_isPullback
    {S V W₁ W₀ Y : Scheme.{u}} (a : V ⟶ Y) (b₁ : W₁ ⟶ Y) (b₀ : W₀ ⟶ Y) (p : Y ⟶ S)
    (h : supportProductScheme a b₁ p ⟶ supportProductScheme a b₀ p)
    (hb : h ≫ supportProductBase a b₀ p = supportProductBase a b₁ p)
    (hl : h ≫ supportProductLeftTarget a b₀ p = supportProductLeftTarget a b₁ p) :
    IsPullback (supportProductLeftGraph a b₁ p) h
      (supportGraphProductMapAmbientLift a b₁ b₀ p h hb) (supportProductLeftGraph a b₀ p) := by
  let r₁ := supportProductLeftGraph a b₁ p
  let r₀ := supportProductLeftGraph a b₀ p
  let f₁ := pullback.fst (supportProductBase a b₁ p) p
  let f₀ := pullback.fst (supportProductBase a b₀ p) p
  let g := supportGraphProductMapAmbientLift a b₁ b₀ p h hb
  have hw : r₁ ≫ g = h ≫ r₀ := supportGraphProductMapAmbientLift_leftGraph_comm a b₁ b₀ p h hb hl
  apply IsPullback.of_isLimit' (⟨hw⟩ : CommSq r₁ h g r₀)
  refine PullbackCone.IsLimit.mk _ (fun c => c.fst ≫ f₁) ?_ ?_ ?_
  · intro c
    apply pullback.hom_ext
    · simp only [r₁, f₁, Category.assoc, supportProductLeftGraph_fst, Category.comp_id]
    · have hc1 : (c.fst ≫ f₁) ≫ h = c.snd := by
        have hc := congrArg (fun m => m ≫ f₀) c.condition
        simpa only [g, f₁, f₀, r₀, Category.assoc, supportGraphProductMapAmbientLift_fst,
          supportProductLeftGraph_fst, Category.comp_id] using hc
      have hc2 : c.fst ≫ pullback.snd (supportProductBase a b₁ p) p =
          c.snd ≫ supportProductLeftTarget a b₀ p := by
        have hc := congrArg (fun m => m ≫ pullback.snd (supportProductBase a b₀ p) p) c.condition
        simpa only [g, r₀, Category.assoc, supportGraphProductMapAmbientLift_snd,
          supportProductLeftGraph_snd] using hc
      simp only [r₁, Category.assoc, supportProductLeftGraph_snd]
      calc
        _ = (c.fst ≫ f₁) ≫ h ≫ supportProductLeftTarget a b₀ p := by rw [Category.assoc, hl]
        _ = c.snd ≫ supportProductLeftTarget a b₀ p := by rw [← Category.assoc, hc1]
        _ = _ := hc2.symm
  · intro c
    have hc := congrArg (fun m => m ≫ f₀) c.condition
    simpa only [g, f₁, f₀, r₀, Category.assoc, supportGraphProductMapAmbientLift_fst,
      supportProductLeftGraph_fst, Category.comp_id] using hc
  · intro c m hm₁ hm₂
    have he := congrArg (fun k => k ≫ f₁) hm₁
    simpa only [f₁, r₁, Category.assoc, supportProductLeftGraph_fst, Category.comp_id] using he

end AlgebraicGeometry
