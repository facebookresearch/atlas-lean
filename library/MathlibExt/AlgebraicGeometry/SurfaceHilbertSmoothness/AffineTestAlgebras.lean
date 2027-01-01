/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.HilbertArtinLifting
import Mathlib.RingTheory.KrullDimension.Zero

/-!
# Local affine tests on the Hilbert scheme

The spectrum of a finite local algebra over a field has one point. Thus
if its restriction along a nonempty test lands in a chart, so does the
whole map. This carries the lifting theorem over to maps from the affine
coordinate ring.
-/

public section

namespace MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes

open CategoryTheory _root_.AlgebraicGeometry

universe u

variable {k : Type u} [Field k] {A R S : Type u} [CommRing A] [Algebra k A]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    {H : Over (Spec (.of k))} (j : testSpec k A ⟶ H) [IsOpenImmersion j.left]

/-- A map from a test scheme into an affine open determines the algebra
homomorphism uniquely, by `Spec.homEquivAlgHom`. -/
lemma testMap_comp_injective :
    Function.Injective (fun f : A →ₐ[k] R ↦ testMap f ≫ j) := by
  intro f g he
  apply (Spec.homEquivAlgHom (R := k) (A := A) (B := R)).symm.injective
  exact Subtype.ext ((cancel_mono j.left).mp (congrArg Over.Hom.left he))

/-- A map from a finite local test whose restriction to a nonempty test
lands in the given affine open comes from an algebra homomorphism, by
`IsOpenImmersion.lift` and `Spec.homEquivAlgHom`. -/
lemma exists_testMap_of_comp [Module.Finite k R] [IsLocalRing R] [Nontrivial S]
    (r : R →ₐ[k] S) (f : testSpec k R ⟶ H) (a : A →ₐ[k] S)
    (he : testMap r ≫ f = testMap a ≫ j) :
    ∃ b : A →ₐ[k] R, testMap b ≫ j = f ∧ r.comp b = a := by
  have : IsArtinianRing R := isArtinian_of_tower k inferInstance
  have : Subsingleton (testSpec k R).left := inferInstanceAs (Subsingleton (PrimeSpectrum R))
  let z : (testSpec k S).left := Classical.arbitrary (PrimeSpectrum S)
  have hr : Set.range f.left ⊆ Set.range j.left := by
    rintro _ ⟨x, rfl⟩
    exact ⟨(testMap a).left z, (congrArg (fun t ↦ t.left z) he.symm).trans
      (congrArg f.left (Subsingleton.elim _ x))⟩
  let l := IsOpenImmersion.lift j.left f.left hr
  have hu : l ≫ j.left = f.left := IsOpenImmersion.lift_fac _ _ _
  have hw : l ≫ (testSpec k A).hom = (testSpec k R).hom := by
    rw [← Over.w j, ← Category.assoc, hu, Over.w]
  obtain ⟨b, hb⟩ := (Spec.homEquivAlgHom (R := k) (A := A) (B := R)).symm.surjective ⟨l, hw⟩
  have hb : testMap b ≫ j = f := by
    apply Over.OverMorphism.ext
    have heq : (testMap b).left = l := congrArg Subtype.val hb
    rw [Over.comp_left, heq, hu]
  exact ⟨b, hb, testMap_comp_injective j (by
    dsimp only
    rw [testMap_comp, Category.assoc, hb, he])⟩

/-- For an affine open in the Hilbert representative of a projective
separated smooth surface in characteristic zero over an algebraically closed
field, maps to finite local test algebras lift across nilpotent surjections
of such algebras, by `HilbertPointsModel.lift_artin`. -/
lemma lift_on_chart [IsAlgClosed k] [CharZero k] {X : Over (Spec (.of k))}
    [IsSeparated X.hom] [SmoothOfRelativeDimension 2 X.hom] {n : ℕ}
    (M : HilbertPointsModel X n) (proj : IsProjective X)
    (j : testSpec k A ⟶ M.H) [IsOpenImmersion j.left]
    [Module.Finite k R] [IsLocalRing R] [IsLocalRing S]
    (r : R →ₐ[k] S) (hr : Function.Surjective r) (hn : ∀ z, r z = 0 → IsNilpotent z)
    (a : A →ₐ[k] S) : ∃ b : A →ₐ[k] R, r.comp b = a := by
  obtain ⟨f, hf⟩ := M.lift_artin proj r hr hn (testMap a ≫ j)
  obtain ⟨b, _, hb⟩ := exists_testMap_of_comp j r f a hf
  exact ⟨b, hb⟩

end MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes
