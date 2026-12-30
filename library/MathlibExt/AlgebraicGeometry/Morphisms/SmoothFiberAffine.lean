/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Mathlib/AlgebraicGeometry/Morphisms/Smooth.lean` (Mathlib):
Copyright (c) 2024 Christian Merten. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Christian Merten
-/
module

public import MathlibExt.AlgebraicGeometry.Morphisms.FiberAffine
public import MathlibExt.RingTheory.Smooth.FiberPointwise
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Smoothness at a point from flatness and the fibre: the affine case

Let `R → S` be a flat ring map of finite presentation and `x` a point of `Spec S`. If the fibre of
`Spec S ⟶ Spec R` through `x` is smooth at `x`, then `Spec S ⟶ Spec R` is smooth at `x`.

This is the ring-level criterion `Algebra.isSmoothAt_of_isSmoothAt_fiber`, transported to the
smooth loci of morphisms of affine schemes (Mathlib's `Scheme.Hom.smoothLocus`) through Mathlib's
identification `Spec.fiberToSpecResidueFieldIso` of the fibre with `Spec (κ(p) ⊗[R] S)`.

## Main results

* `AlgebraicGeometry.Spec.mem_smoothLocus_of_mem_smoothLocus_fiber`: the affine pointwise
  criterion.

## References

* [The Stacks project authors, *The Stacks Project* (Tag 01V9)][stacks-project], (2) ⇒ (1):
  smoothness at a point from flatness and smoothness of the fibre.
* [The Stacks project authors, *The Stacks Project* (Tag 00TF)][stacks-project]: the ring-level
  form.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

-- The smooth locus does not change under composition with an open immersion on the target (an
-- isomorphism, as in the caller below, being a special case); the stalk maps of an open immersion
-- are isomorphisms. The name records the isomorphism case.
private theorem smoothLocus_comp_isIso {X Y Z : Scheme.{u}} (g : X ⟶ Y) (h : Y ⟶ Z)
    [IsOpenImmersion h]
    [LocallyOfFinitePresentation g] (x : X) :
    x ∈ (g ≫ h).smoothLocus ↔ x ∈ g.smoothLocus := by
  rw [Scheme.Hom.mem_smoothLocus, Scheme.Hom.mem_smoothLocus, Scheme.Hom.stalkMap_comp]
  exact RingHom.FormallySmooth.respectsIso.cancel_left_isIso _ _

-- Membership in the smooth locus along an equality of morphisms.
private theorem mem_smoothLocus_of_eq {X Y : Scheme.{u}} {f g : X ⟶ Y}
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation g] (e : f = g) {x : X}
    (h : x ∈ f.smoothLocus) : x ∈ g.smoothLocus := by
  subst e
  exact h

-- A point of `Spec B` is in the smooth locus of `Spec B ⟶ Spec A` if and only if `B` is smooth
-- over `A` at the corresponding prime. The proof follows Mathlib's
-- `AlgebraicGeometry.formallySmooth_stalkMap_iff`.
private theorem mem_smoothLocus_specMap_iff (A B : Type u) [CommRing A] [CommRing B]
    [Algebra A B] [Algebra.FinitePresentation A B] (P : PrimeSpectrum B) :
    (P : Spec (CommRingCat.of B)) ∈ (Spec.map (CommRingCat.ofHom (algebraMap A B))).smoothLocus ↔
      Algebra.IsSmoothAt A P.asIdeal := by
  refine (RingHom.FormallySmooth.respectsIso.arrow_mk_iso_iff
    (Scheme.arrowStalkMapSpecIso (CommRingCat.ofHom (algebraMap A B)) P)).trans ?_
  let p : Ideal A := (PrimeSpectrum.comap (algebraMap A B) P).asIdeal
  have : P.asIdeal.LiesOver p := ⟨rfl⟩
  let := Localization.AtPrime.algebraOfLiesOver p P.asIdeal
  trans Algebra.FormallySmooth (Localization.AtPrime p) (Localization.AtPrime P.asIdeal)
  · exact RingHom.formallySmooth_algebraMap
  · exact Algebra.FormallySmooth.iff_restrictScalars.symm

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

/-- **Smoothness at a point from flatness and the fibre, affine case.** Let `R → S` be a flat ring
map of finite presentation and `x` a point of `Spec S`. If the fibre of `Spec S ⟶ Spec R` over the
image of `x` is smooth at `x`, then `Spec S ⟶ Spec R` is smooth at `x`.

Source: [The Stacks project authors, *The Stacks Project* (Tag 01V9)][stacks-project],
(2) ⇒ (1), for affine schemes and a flat ring map. -/
theorem Spec.mem_smoothLocus_of_mem_smoothLocus_fiber [Module.Flat R S]
    [Algebra.FinitePresentation R S] (x : Spec (CommRingCat.of S))
    (h : (Spec.map (CommRingCat.ofHom (algebraMap R S))).asFiber x ∈
        ((Spec.map (CommRingCat.ofHom (algebraMap R S))).fiberToSpecResidueField
          (Spec.map (CommRingCat.ofHom (algebraMap R S)) x)).smoothLocus) :
    x ∈ (Spec.map (CommRingCat.ofHom (algebraMap R S))).smoothLocus := by
  -- This transports `Algebra.isSmoothAt_of_isSmoothAt_fiber` to `Scheme.Hom.smoothLocus`.
  set F := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let p : PrimeSpectrum R := F x
  let e := Spec.fiberToSpecResidueFieldIso R S p
  -- the point of `Spec (κ(p) ⊗[R] S)` attached to `x`
  set Q : PrimeSpectrum (p.asIdeal.Fiber S) := e.hom.left (F.asFiber x)
  have hQs : (Q : Spec (CommRingCat.of (p.asIdeal.Fiber S))) ∈ (Spec.map (CommRingCat.ofHom
      (algebraMap p.asIdeal.ResidueField (p.asIdeal.Fiber S)))).smoothLocus := by
    have : IsIso e.hom.left := inferInstanceAs (IsIso (Arrow.leftFunc.mapIso e).hom)
    have : IsIso e.hom.right := inferInstanceAs (IsIso (Arrow.rightFunc.mapIso e).hom)
    have h1 : F.asFiber x ∈ (F.fiberToSpecResidueField p ≫ e.hom.right).smoothLocus :=
      (smoothLocus_comp_isIso _ _ _).mpr h
    have h2 := @mem_smoothLocus_of_eq _ _ (F.fiberToSpecResidueField p ≫ e.hom.right)
      (e.hom.left ≫ Spec.map (CommRingCat.ofHom
        (algebraMap p.asIdeal.ResidueField (p.asIdeal.Fiber S)))) _ _ e.hom.w.symm _ h1
    rw [← Scheme.Hom.preimage_smoothLocus_eq] at h2
    exact h2
  have hQ' : Algebra.IsSmoothAt p.asIdeal.ResidueField Q.asIdeal :=
    (mem_smoothLocus_specMap_iff _ _ Q).mp hQs
  let xs : PrimeSpectrum S := x
  have hcomap : Q.asIdeal.comap
      (Algebra.TensorProduct.includeRight : S →ₐ[R] p.asIdeal.Fiber S).toRingHom = xs.asIdeal :=
    (Spec.comap_includeRight_fiberToSpecResidueFieldIso R S p (F.asFiber x)).trans
      (congrArg PrimeSpectrum.asIdeal (Scheme.Hom.fiberι_asFiber F x))
  have : xs.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
  exact (mem_smoothLocus_specMap_iff R S xs).mpr
    (Algebra.isSmoothAt_of_isSmoothAt_fiber p.asIdeal xs.asIdeal Q.asIdeal hcomap)

end AlgebraicGeometry
