/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:
Mathlib/AlgebraicGeometry/Sites/EtalePoint.lean
https://github.com/leanprover-community/mathlib4
Revision: fc4f59e577feb1a4956671bc04ac18aaaf8cd842
Copyright (c) 2026 Joël Riou. Authors: Christian Merten, Joël Riou.
Released under Apache 2.0 license as described in that repository's LICENSE.
Modifications: the geometric-fiber correspondence and conservativity proof
for arbitrary covering families use `Scheme.DerivedSections.smallEtaleGeometricPointCommon`
with fiber values lifted to `Type (max u w)`. Representatives are read
through `ULift.down`.
-/
module

public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleGeometricPointsCommonUniverse

/-!
# Geometric fibers and covering families in a common universe

For a geometric point `s` of a scheme in universe `u`, the point
`DerivedSections.smallEtaleGeometricPointCommon s` has fiber values in
`Type (max u w)`. Its fiber is the universe lift of the geometric étale fiber.
A lifted fiber element determines a scheme point above the image of `s`, and
every point of that geometric fiber arises this way.

An arbitrary family of geometric points whose images cover the scheme forms a
conservative family of these common-universe points.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Scheme

/-- For `S : Scheme.{u}`, a geometric point `s : Spec Ω ⟶ S` over a separably
closed field `Ω : Type u`, and `V : S.Etale`, the fiber
`(DerivedSections.smallEtaleGeometricPointCommon.{u, w} s).fiber.obj V` is
`ULift.{w} ((pointSmallEtale s).fiber.obj V)`. -/
theorem coefficientPointSmallEtale_fiber_obj.{w} {S : Scheme.{u}} {Ω : Type u}
    [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S) (V : S.Etale) :
    (DerivedSections.smallEtaleGeometricPointCommon.{u, w} s).fiber.obj V =
      ULift.{w} ((pointSmallEtale s).fiber.obj V) := rfl

/-- A lifted fiber element `t` at `V` maps to a point of `V` above `s₀`,
by applying `pointSmallEtaleFiberObjToPreimage` to `t.down`. -/
def coefficientPointSmallEtaleFiberToPreimage.{w} {S : Scheme.{u}} {Ω : Type u}
    [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)
    {s₀ : S} (hs₀ : s default = s₀) {V : S.Etale}
    (t : (DerivedSections.smallEtaleGeometricPointCommon.{u, w} s).fiber.obj V) :
    V.hom ⁻¹' {s₀} :=
  pointSmallEtaleFiberObjToPreimage s hs₀ t.down

/-- Every point in a geometric fiber has a representative in the lifted
étale fiber functor. -/
theorem coefficientPointSmallEtaleFiberToPreimage_surjective.{w}
    {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ S) {s₀ : S} (hs₀ : s default = s₀) (V : S.Etale) :
    Function.Surjective (coefficientPointSmallEtaleFiberToPreimage.{u, w} s hs₀ (V := V)) := by
  intro x
  obtain ⟨t, ht⟩ := pointSmallEtaleFiberObjToPreimage_surjective s hs₀ V x
  exact ⟨ULift.up t, ht⟩

/-- A family of geometric points covering the scheme remains conservative
when its fiber values are lifted to the coefficient universe. -/
theorem isConservative_coefficientPointSmallEtale.{w}
    {ι : Type*} {S : Scheme.{u}} {Ω : ι → Type u}
    [∀ i, Field (Ω i)] [∀ i, IsSepClosed (Ω i)]
    (s : ∀ i, Spec (.of (Ω i)) ⟶ S) (hs : ⋃ i, Set.range (s i) = .univ) :
    ObjectProperty.IsConservativeFamilyOfPoints
      (ObjectProperty.ofObj (fun i ↦
        DerivedSections.smallEtaleGeometricPointCommon.{u, w} (s i))) := by
  apply ObjectProperty.IsConservativeFamilyOfPoints.mk'
  intro X R hR
  obtain ⟨α, T, f, rfl⟩ := R.exists_eq_ofArrows
  rw [ofArrows_mem_smallEtaleTopology_iff]
  ext x
  simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
  obtain ⟨i, hi⟩ : ∃ i, s i default = X.hom x := by
    have h := Set.mem_univ (X.hom x)
    simp only [← hs, Functor.id_obj, Set.mem_iUnion, Set.mem_range] at h
    obtain ⟨i, y, hy⟩ := h
    obtain rfl := Subsingleton.elim y default
    exact ⟨i, hy⟩
  obtain ⟨x', hx'⟩ :=
    coefficientPointSmallEtaleFiberToPreimage_surjective.{u, w} (s i) hi X ⟨x, by simp⟩
  rw [Subtype.ext_iff] at hx'
  dsimp only [coefficientPointSmallEtaleFiberToPreimage] at hx'
  simp only [Functor.id_obj, pointSmallEtaleFiberObjToPreimage_coe,
    Etale.forget_obj_left] at hx'
  subst hx'
  obtain ⟨W, g, ⟨Z, p, _, ⟨a⟩, rfl⟩, y, rfl⟩ := hR ⟨_, ⟨i⟩⟩ x'
  exact ⟨a, (pointSmallEtaleFiberObjToPreimage (s i) hi (y.down ≫ p.hom)).1, rfl⟩

end AlgebraicGeometry.Scheme
