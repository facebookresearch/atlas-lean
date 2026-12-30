/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Abelian schemes, abelian varieties and isogenies

An abelian scheme over a scheme $S$ is a group scheme $\pi \colon A \to S$, that is, a group
object in the category of schemes over $S$, such that $\pi$ is smooth and proper and has
geometrically connected fibres. Commutativity of the group law is not part of the definition here;
`MathlibExt.AlgebraicGeometry.AbelianSchemes.AbelianScheme` is a bundled variant that also
requires it.

This file defines the property `abelianSchemeProperty S` of group schemes over $S$, the category
`AbelianSchemeCat S` of abelian schemes over $S$ and their homomorphisms, the category
`AbelianVarietyCat k` of abelian varieties over a field $k$, and isogenies
(`AbelianSchemeCat.IsIsogeny`).

## References

* D. Mumford, *Geometric Invariant Theory*, Ergebnisse der Mathematik 34, Springer, 1965,
  Definition 6.1.
* D. Robert, *Theory of abelian varieties and their moduli spaces*, draft book (version of
  7 March 2023), Proposition 2.2.3 and Definition 2.3.1.
* C.-L. Chai and F. Oort, *Moduli of abelian varieties and p-divisible groups: Density of Hecke
  orbits, and a conjecture by Grothendieck*, arXiv:math/0701479v1, (10.12).
-/

@[expose] public section

namespace MathlibExt

open CategoryTheory AlgebraicGeometry

universe u

/-- The abelian schemes among the group schemes over a scheme $S$. A group scheme over $S$ is a
group object $A$ in the category of schemes over $S$, with structure morphism $\pi \colon A \to S$
and with multiplication $A \times_S A \to A$, inverse $A \to A$ and zero section $S \to A$ over
$S$. It is an abelian scheme when $\pi$ is smooth and proper and has geometrically connected
fibres: for every field $K$ and every morphism $\operatorname{Spec} K \to S$, the fibre product
$A \times_S \operatorname{Spec} K$ is connected (Mathlib's `GeometricallyConnected`). The group law
is not required to be commutative.

Sources: D. Mumford, *Geometric Invariant Theory*, 1965, Definition 6.1; D. Robert, *Theory of
abelian varieties and their moduli spaces*, draft of 7 March 2023, Definition 2.3.1. -/
def abelianSchemeProperty (S : Scheme.{u}) : ObjectProperty (Grp (Over S)) :=
  fun A => Smooth A.X.hom ∧ IsProper A.X.hom ∧ GeometricallyConnected A.X.hom

@[simp]
theorem abelianSchemeProperty_iff {S : Scheme.{u}} (A : Grp (Over S)) :
    abelianSchemeProperty S A ↔
      Smooth A.X.hom ∧ IsProper A.X.hom ∧ GeometricallyConnected A.X.hom :=
  Iff.rfl

/-- Being an abelian scheme is invariant under isomorphism of group schemes over $S$: an
isomorphism of group schemes gives an isomorphism of the underlying schemes over $S$, and
smoothness, properness and geometric connectedness transfer along it. -/
instance (S : Scheme.{u}) : (abelianSchemeProperty S).IsClosedUnderIsomorphisms where
  of_iso {A B} e hA := by
    obtain ⟨hs, hp, hc⟩ := hA
    let f := ((Grp.forget (Over S) ⋙ Over.forget S).mapIso e).inv
    have hw : f ≫ A.X.hom = B.X.hom := Over.w e.inv.hom.hom
    refine ⟨?_, ?_, ?_⟩ <;> rw [← hw]
    · exact (MorphismProperty.cancel_left_of_respectsIso
        (hP := MorphismProperty.IsStableUnderBaseChange.respectsIso) @Smooth f _).mpr hs
    · exact (MorphismProperty.cancel_left_of_respectsIso @IsProper f _).mpr hp
    · exact (MorphismProperty.cancel_left_of_respectsIso
        (hP := MorphismProperty.IsStableUnderBaseChange.respectsIso)
        @GeometricallyConnected f _).mpr hc

/-- The category of abelian schemes over a scheme $S$: the full subcategory of group schemes over
$S$ that are abelian schemes (`abelianSchemeProperty`), that is, whose structure morphism
$\pi \colon A \to S$ is smooth and proper and has geometrically connected fibres, with no
commutativity required of the group law. A morphism $A \to B$ in it, a homomorphism of abelian
schemes over $S$, is a morphism of group schemes over $S$: a morphism $A \to B$ of schemes over
$S$ that is compatible with the zero sections and with the multiplications.

Sources: D. Mumford, *Geometric Invariant Theory*, 1965, Definition 6.1; D. Robert, *Theory of
abelian varieties and their moduli spaces*, draft of 7 March 2023, Definition 2.3.1. -/
abbrev AbelianSchemeCat (S : Scheme.{u}) : Type _ :=
  (abelianSchemeProperty S).FullSubcategory

/-- The category of abelian varieties over a field $k$: the abelian schemes over
$\operatorname{Spec} k$ and their homomorphisms (`AbelianSchemeCat (Spec k)`). An abelian variety
over $k$ is thus a group scheme over $\operatorname{Spec} k$ that is smooth, proper and
geometrically connected over $k$; commutativity of the group law is not required.

Source: D. Robert, *Theory of abelian varieties and their moduli spaces*, draft of 7 March 2023,
Proposition 2.2.3, which states that the abelian varieties over $k$ are the proper smooth
geometrically connected group schemes over $k$. -/
abbrev AbelianVarietyCat (k : Type u) [Field k] : Type _ :=
  AbelianSchemeCat (Spec (CommRingCat.of k))

namespace AbelianSchemeCat

variable {S : Scheme.{u}}

instance (A : AbelianSchemeCat S) : Smooth A.obj.X.hom := A.property.1

instance (A : AbelianSchemeCat S) : IsProper A.obj.X.hom := A.property.2.1

instance (A : AbelianSchemeCat S) : GeometricallyConnected A.obj.X.hom := A.property.2.2

/-- An isogeny $\varphi \colon A \to B$ of abelian schemes over a scheme $S$: a homomorphism of
abelian schemes over $S$ whose underlying morphism of schemes $A \to B$ is finite and surjective.

Source: C.-L. Chai and F. Oort, *Moduli of abelian varieties and p-divisible groups*,
arXiv:math/0701479v1, (10.12). -/
def IsIsogeny {A B : AbelianSchemeCat S} (φ : A ⟶ B) : Prop :=
  IsFinite φ.hom.hom.hom.left ∧ Surjective φ.hom.hom.hom.left

end AbelianSchemeCat

end MathlibExt
