/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedSelfIntersections.ConormalMap
public import MathlibExt.AlgebraicGeometry.Modules.FreeStalk
public import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Regular generators at points of a smooth closed subscheme

For a smooth closed subscheme of a smooth scheme over a field of
characteristic zero, both local rings are formally smooth over that field.
Apply the lifting criterion to the map from the free stalk on the first
neighborhood onto the reduction ideal.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.DerivedSelfIntersections

open CategoryTheory _root_.AlgebraicGeometry Scheme.Modules

universe u

variable {k : Type u} [Field k] {X S Y : Scheme.{u}}

/-- For a smooth map to the spectrum of a field, each stalk map
is formally smooth, also after identifying the base stalk with
the field via any isomorphism. Use `Scheme.Hom.smoothLocus_eq_top`
and `RingHom.FormallySmooth.respectsIso`. -/
theorem smooth_at_field (p : Y ⟶ Spec (.of k)) [Smooth p] (y : Y)
    (a : CommRingCat.of k ≅ (Spec (.of k)).presheaf.stalk (p y)) :
    ((p.stalkMap y).hom.comp a.hom.hom).FormallySmooth := by
  rw [RingHom.FormallySmooth.respectsIso.cancel_left_isIso, ← Scheme.Hom.mem_smoothLocus,
    p.smoothLocus_eq_top]
  trivial

/-- In a factorization of a map between formally smooth algebras over
a characteristic-zero field by two surjections, suppose the first
kernel is the square of the composite kernel. Assume Noetherian local
source and nontrivial target. For a finite free module on the
intermediate ring mapping onto the second kernel with kernel contained
in its multiples, the basis images lift to weakly regular generators
of the composite kernel. This applies `Derivation.regular_lifts` with
the algebra structures induced by the ring maps. -/
theorem exists_regular_lifts [CharZero k] {A D B L ι : Type*}
    [CommRing A] [CommRing D] [CommRing B] [IsLocalRing A] [IsNoetherianRing A]
    [Nontrivial B] [AddCommGroup L] [Module D L] [Finite ι]
    (a : k →+* A) (p : A →+* D) (q : D →+* B)
    (ha : a.FormallySmooth) (hb : ((q.comp p).comp a).FormallySmooth)
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hs : RingHom.ker p = RingHom.ker (q.comp p) ^ 2)
    (l : L →ₗ[D] RingHom.ker q) (b : Module.Basis ι D L)
    (hl : Function.Surjective l) (hk : LinearMap.ker l ≤ RingHom.ker q • (⊤ : Submodule D L)) :
    ∃ v : ι → A, (∀ i, p (v i) = l (b i)) ∧ Ideal.span (Set.range v) = RingHom.ker (q.comp p) ∧
      ∀ {n : ℕ} (e : Fin n → ι), Function.Injective e →
        RingTheory.Sequence.IsWeaklyRegular A (List.ofFn fun j => v (e j)) := by
  let := a.toAlgebra
  let := (p.comp a).toAlgebra
  let := ((q.comp p).comp a).toAlgebra
  have : Algebra.FormallySmooth k A := ha
  have : Algebra.FormallySmooth k B := hb
  let f : A →ₐ[k] D := { p with commutes' := by intro; rfl }
  let g : D →ₐ[k] B := { q with commutes' := by intro; rfl }
  choose v hv using fun i => hp (l (b i))
  exact ⟨v, hv, Derivation.regular_lifts f g hp hq hs l b hl hk v hv⟩

/-- On the first neighborhood of a smooth closed subscheme of a
smooth scheme over a characteristic-zero field, suppose a finite
free module at a point maps onto the reduction ideal with kernel
contained in its multiples. The basis images lift to weakly regular
generators of the ambient kernel. Only the stalk kernel condition
at this point is required. -/
theorem exists_stalk_generators [CharZero k] (p : Y ⟶ Spec (.of k))
    (r : X ⟶ S) (j : S ⟶ Y) [IsClosedImmersion r] [IsClosedImmersion j]
    [Smooth p] [Smooth ((r ≫ j) ≫ p)] (x : X)
    (hs : RingHom.ker (j.stalkMap (r x)).hom = RingHom.ker ((r ≫ j).stalkMap x).hom ^ 2)
    {L ι : Type u} [AddCommGroup L] [Module (S.presheaf.stalk (r x)) L] [Finite ι]
    (l : L →ₗ[S.presheaf.stalk (r x)] RingHom.ker (r.stalkMap x).hom)
    (b : Module.Basis ι (S.presheaf.stalk (r x)) L)
    (hl : Function.Surjective l)
    (hk : LinearMap.ker l ≤ RingHom.ker (r.stalkMap x).hom • (⊤ : Submodule _ L)) :
    ∃ v : ι → Y.presheaf.stalk (j (r x)), (∀ i, j.stalkMap (r x) (v i) = l (b i)) ∧
      Ideal.span (Set.range v) = RingHom.ker ((r ≫ j).stalkMap x).hom ∧
      ∀ {n : ℕ} (e : Fin n → ι), Function.Injective e →
        RingTheory.Sequence.IsWeaklyRegular (Y.presheaf.stalk (j (r x)))
          (List.ofFn fun t => v (e t)) := by
  have h (z : Spec (.of k)) : Nonempty (CommRingCat.of k ≅ (Spec (.of k)).presheaf.stalk z) := by
    have e : z = IsLocalRing.closedPoint k := Subsingleton.elim _ _
    subst z
    exact ⟨(stalkClosedPointIso (.of k)).symm⟩
  obtain ⟨u⟩ := h (p (j (r x)))
  have hy := smooth_at_field p _ u
  have hx := smooth_at_field ((r ≫ j) ≫ p) x u
  have := LocallyOfFiniteType.isLocallyNoetherian p
  rw [Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp] at hx
  rw [Scheme.Hom.stalkMap_comp] at hs ⊢
  exact exists_regular_lifts ((p.stalkMap (j (r x))).hom.comp u.hom.hom)
    (j.stalkMap (r x)).hom (r.stalkMap x).hom hy hx (j.stalkMap_surjective (r x))
    (r.stalkMap_surjective x) hs l b hl hk

end MathlibExt.AlgebraicGeometry.DerivedSelfIntersections
