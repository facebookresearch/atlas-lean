/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.KTheory.CStar.K00.Basic
public import MathlibExt.KTheory.CStar.Projection.Functoriality

/-!
# Functoriality of the projection Grothendieck group

A nonunital complex star-algebra homomorphism induces an additive map between
the Grothendieck groups of finite projection classes. On a finite projection
generator, the map is entrywise application of the coefficient homomorphism.

The maps respect identity, composition, addition and subtraction. A zero
coefficient map induces the zero group map. Input and target coefficient
universes are independent.

## References

M. Rørdam, F. Larsen and N. Laustsen,
*An Introduction to K-Theory for C\*-Algebras*, Chapter 3.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CStarKTheory

noncomputable section

universe u v w

namespace ProjectionK00

/-- **The additive map on projection Grothendieck group induced by a nonunital complex star-algebra
homomorphism.**
-/
noncomputable def map
    {A : Type u} {B : Type v}
    [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [NonUnitalRing B] [StarRing B] [Module ℂ B]
    (phi : A →⋆ₙₐ[ℂ] B) : ProjectionK00 A →+ ProjectionK00 B :=
  Algebra.GrothendieckAddGroup.map (ProjectionV.map phi)

/-- **The induced map sends a positive Grothendieck generator to the generator of its image
projection class.**
-/
@[simp]
theorem map_of
    {A : Type u} {B : Type v}
    [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [NonUnitalRing B] [StarRing B] [Module ℂ B]
    (phi : A →⋆ₙₐ[ℂ] B) (x : ProjectionV A) :
    map phi (of x) = of (ProjectionV.map phi x) :=
  Algebra.GrothendieckAddGroup.map_of (ProjectionV.map phi) x

/-- **The induced map acts entrywise on finite matrix-projection generators.** -/
@[simp]
theorem map_mk
    {A : Type u} {B : Type v}
    [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [NonUnitalRing B] [StarRing B] [Module ℂ B]
    (phi : A →⋆ₙₐ[ℂ] B) (p : MatrixProjection A) :
    map phi (mk p) = mk (MatrixProjection.map phi p) := by
  change map phi (of (ProjectionV.mk p)) =
    of (ProjectionV.mk (MatrixProjection.map phi p))
  rw [map_of, ProjectionV.map_mk]

/-- **Zero under the projection-group map.** Every induced additive map on projection Grothendieck
groups preserves zero.
-/
@[simp]
theorem map_zero
    {A : Type u} {B : Type v}
    [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [NonUnitalRing B] [StarRing B] [Module ℂ B]
    (phi : A →⋆ₙₐ[ℂ] B) :
    map phi (0 : ProjectionK00 A) = 0 :=
  (map phi).map_zero

/-- **Addition under the projection-group map.** The induced map preserves addition of
Grothendieck-group classes.
-/
@[simp]
theorem map_add
    {A : Type u} {B : Type v}
    [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [NonUnitalRing B] [StarRing B] [Module ℂ B]
    (phi : A →⋆ₙₐ[ℂ] B) (x y : ProjectionK00 A) :
    map phi (x + y) = map phi x + map phi y :=
  (map phi).map_add x y

/-- **Subtraction under the projection-group map.** The induced additive group map preserves
differences of classes.
-/
@[simp]
theorem map_sub
    {A : Type u} {B : Type v}
    [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [NonUnitalRing B] [StarRing B] [Module ℂ B]
    (phi : A →⋆ₙₐ[ℂ] B) (x y : ProjectionK00 A) :
    map phi (x - y) = map phi x - map phi y :=
  _root_.map_sub (map phi) x y

/-- **The zero coefficient homomorphism induces the zero map on projection Grothendieck group.** -/
@[simp]
theorem map_zeroHom
    (A : Type u) (B : Type v)
    [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [NonUnitalRing B] [StarRing B] [Module ℂ B] :
    map (0 : A →⋆ₙₐ[ℂ] B) = (0 : ProjectionK00 A →+ ProjectionK00 B) := by
  apply hom_ext
  intro p
  change map (0 : A →⋆ₙₐ[ℂ] B) (mk p) = 0
  rw [map_mk, MatrixProjection.map_zeroHom, mk_zero]

/-- **Identity on the projection group.** The identity coefficient homomorphism induces the identity
additive map on the Grothendieck group.
-/
@[simp]
theorem map_id (A : Type u) [NonUnitalRing A] [StarRing A] [Module ℂ A] :
    map (NonUnitalStarAlgHom.id ℂ A) = AddMonoidHom.id (ProjectionK00 A) := by
  change Algebra.GrothendieckAddGroup.map
      (ProjectionV.map (NonUnitalStarAlgHom.id ℂ A)) = _
  rw [ProjectionV.map_id, Algebra.GrothendieckAddGroup.map_id]

/-- **Projection Grothendieck-group maps respect forward composition, across three independent
universes.**
-/
theorem map_comp
    {A : Type u} {B : Type v} {C : Type w}
    [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [NonUnitalRing B] [StarRing B] [Module ℂ B]
    [NonUnitalRing C] [StarRing C] [Module ℂ C]
    (phi : A →⋆ₙₐ[ℂ] B) (psi : B →⋆ₙₐ[ℂ] C) :
    map (psi.comp phi) = (map psi).comp (map phi) := by
  change Algebra.GrothendieckAddGroup.map
      (ProjectionV.map (psi.comp phi)) =
    (Algebra.GrothendieckAddGroup.map (ProjectionV.map psi)).comp
      (Algebra.GrothendieckAddGroup.map (ProjectionV.map phi))
  rw [ProjectionV.map_comp, Algebra.GrothendieckAddGroup.map_comp]

/-- **If two composable coefficient homomorphisms have zero composite, their induced maps on
projection Grothendieck group have zero composite.**
-/
theorem map_comp_eq_zero_of_comp_eq_zero
    {A : Type u} {B : Type v} {C : Type w}
    [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [NonUnitalRing B] [StarRing B] [Module ℂ B]
    [NonUnitalRing C] [StarRing C] [Module ℂ C]
    (phi : A →⋆ₙₐ[ℂ] B) (psi : B →⋆ₙₐ[ℂ] C)
    (h : psi.comp phi = 0) :
    (map psi).comp (map phi) = 0 := by
  rw [← map_comp, h, map_zeroHom]

end ProjectionK00

end

end CStarKTheory
