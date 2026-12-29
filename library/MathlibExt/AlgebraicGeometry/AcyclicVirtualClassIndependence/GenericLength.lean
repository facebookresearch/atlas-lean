/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.RingHom.Flat
import MathlibExt.RingTheory.Length.Exact

/-!
# Stalk lengths on a polynomial cylinder

At the extension of a prime, the localized polynomial map is flat and the
maximal ideal is extended. Thus base change preserves regular-module length,
even before taking the natural-number multiplicity of a generic point.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace MathlibExt.AlgebraicGeometry.POTCylinder

variable {X Y : Scheme.{0}}

/-- Length of the local ring at a scheme point as a module over itself. -/
@[expose] public def weight (X : Scheme.{0}) (x : X) : ℕ∞ :=
  Module.length (X.presheaf.stalk x) (X.presheaf.stalk x)

/-- An isomorphism of schemes preserves local-ring length at corresponding points,
by `Module.length_self_eq_of_ringEquiv` on the stalks. -/
public theorem weight_iso (e : X ≅ Y) (x : X) : weight Y (e.hom x) = weight X x :=
  Module.length_self_eq_of_ringEquiv _ (asIso (e.hom.stalkMap x)).commRingCatIsoToRingEquiv

private theorem length_eq {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Flat A B]
    (e : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B) :
    Module.length B B = Module.length A A := by
  have h := IsLocalRing.length_baseChange A B A
  have one : Module.length B (B ⧸ maximalIdeal B) = 1 := by
    apply Module.length_eq_one_iff.mpr
    exact isSimpleModule_iff_quot_maximal.mpr ⟨maximalIdeal B, inferInstance,
      ⟨LinearEquiv.refl _ _⟩⟩
  rw [e, one, mul_one] at h
  exact (TensorProduct.AlgebraTensorModule.rid A B B).length_eq.symm.trans h

private theorem local_length {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (hf : f.Flat)
    (p : Ideal A) (q : Ideal B) [p.IsPrime] [q.IsPrime] (h : p = q.comap f) (e : p.map f = q) :
    Module.length (Localization.AtPrime q) (Localization.AtPrime q) =
      Module.length (Localization.AtPrime p) (Localization.AtPrime p) := by
  let g := Localization.localRingHom p q f h
  let := g.toAlgebra
  have : IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)) :=
    Localization.isLocalHom_localRingHom p q f h
  have : Module.Flat (Localization.AtPrime p) (Localization.AtPrime q) := hf.localRingHom q p h
  have eg : g.comp (algebraMap A (Localization.AtPrime p)) =
      (algebraMap B (Localization.AtPrime q)).comp f :=
    RingHom.ext (Localization.localRingHom_to_map p q f h)
  apply length_eq
  change (maximalIdeal (Localization.AtPrime p)).map g = _
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p, Ideal.map_map, eg, ← Ideal.map_map, e,
    IsLocalization.AtPrime.map_eq_maximalIdeal]

variable (c : ℕ) (R : CommRingCat.{0})

/-- The projection of the spectrum of the polynomial ring in `c` variables onto `Spec R`. -/
@[expose] public def projection : Spec (.of (MvPolynomial (Fin c) R)) ⟶ Spec R :=
  Spec.map (CommRingCat.ofHom MvPolynomial.C)

/-- The point of the polynomial cylinder given by extension of the prime for `x`. -/
@[expose] public def extend (x : Spec R) : Spec (.of (MvPolynomial (Fin c) R)) :=
  ⟨x.asIdeal.map MvPolynomial.C, by
    have : x.asIdeal.IsPrime := x.isPrime
    let e := MvPolynomial.quotientEquivQuotientMvPolynomial (σ := Fin c) x.asIdeal
    rw [← Ideal.Quotient.isDomain_iff_prime]
    exact Function.Injective.isDomain e.symm.toRingEquiv e.symm.injective⟩

/-- The extended point lies over the original point by
`Ideal.comap_map_eq_self_of_faithfullyFlat`. -/
public theorem projection_extend (x : Spec R) : projection c R (extend c R x) = x := by
  have : Nontrivial R := PrimeSpectrum.nontrivial x
  exact PrimeSpectrum.ext
    (x.asIdeal.comap_map_eq_self_of_faithfullyFlat (B := MvPolynomial (Fin c) R))

/-- Extension of a prime under the polynomial projection preserves stalk length. -/
public theorem weight_extend (x : Spec R) : weight _ (extend c R x) = weight _ x := by
  unfold weight
  rw [Module.length_self_eq_of_ringEquiv _
    (Spec.stalkIso _ (extend c R x)).commRingCatIsoToRingEquiv,
    Module.length_self_eq_of_ringEquiv _ (Spec.stalkIso R x).commRingCatIsoToRingEquiv]
  have hf : (MvPolynomial.C : R →+* MvPolynomial (Fin c) R).Flat := by
    rw [← MvPolynomial.algebraMap_eq, RingHom.flat_algebraMap_iff]
    infer_instance
  have : x.asIdeal.IsPrime := x.isPrime
  have : (extend c R x).asIdeal.IsPrime := (extend c R x).isPrime
  exact local_length _ hf x.asIdeal (extend c R x).asIdeal
    (congrArg PrimeSpectrum.asIdeal (projection_extend c R x).symm) rfl

end MathlibExt.AlgebraicGeometry.POTCylinder
