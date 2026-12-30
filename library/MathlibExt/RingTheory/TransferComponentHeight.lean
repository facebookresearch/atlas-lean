/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.RingTheory.Ideal.GoingDown
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
import MathlibExt.Algebra.Smooth.Localization

/-!
# Going down after a finite type base change

To detect components of a pullback it suffices to lift generalizations. We factor
the base change into a polynomial extension and a quotient. Going down over a
normal domain applies to the polynomial extension, and the quotient preserves
the lift because its kernel is contained in the lower prime.
-/

open CategoryTheory

namespace CommRingCat

variable {R S T D : CommRingCat.{0}} {f : R ⟶ S} {g : R ⟶ T} {i : S ⟶ D} {j : T ⟶ D}

private theorem generalizingMap_pushout_surjective (H : IsPushout f g i j)
    (hg : Function.Surjective g.hom) (hd : GeneralizingMap (PrimeSpectrum.comap f.hom)) :
    GeneralizingMap (PrimeSpectrum.comap j.hom) := by
  have hi : Function.Surjective i.hom := by
    have h : Subring.closure (Set.range i.hom ∪ Set.range j.hom) ≤ i.hom.range := by
      apply Subring.closure_le.mpr
      rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
      · exact ⟨x, rfl⟩
      obtain ⟨y, rfl⟩ := hg x
      exact ⟨f.hom y, congrArg (fun m : R ⟶ D ↦ m.hom y) H.w⟩
    rw [closure_range_union_range_eq_top_of_isPushout H] at h
    exact fun x ↦ h (show x ∈ (⊤ : Subring D) from trivial)
  intro Q p hp
  rw [← PrimeSpectrum.le_iff_specializes] at hp
  have hm : PrimeSpectrum.comap g.hom p ≤
      PrimeSpectrum.comap f.hom (PrimeSpectrum.comap i.hom Q) := by
    intro x hx
    change i.hom (f.hom x) ∈ Q.asIdeal
    rw [show i.hom (f.hom x) = j.hom (g.hom x) from
      congrArg (fun m : R ⟶ D ↦ m.hom x) H.w]
    exact hp hx
  obtain ⟨P, hPQ, hP⟩ := hd ((PrimeSpectrum.le_iff_specializes _ _).mp hm)
  rw [← PrimeSpectrum.le_iff_specializes] at hPQ
  have mem (x : R) : f.hom x ∈ P.asIdeal ↔ g.hom x ∈ p.asIdeal := by
    change x ∈ (PrimeSpectrum.comap f.hom P).asIdeal ↔ _
    rw [hP]
    rfl
  let a := Ideal.Quotient.mk P.asIdeal
  have hk : RingHom.ker g.hom ≤ RingHom.ker (a.comp f.hom) := by
    intro x hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((mem x).mpr (by
      rw [RingHom.mem_ker.mp hx]
      exact Ideal.zero_mem _))
  let b := RingHom.liftOfSurjective g.hom hg ⟨a.comp f.hom, hk⟩
  have hw : f ≫ ofHom a = g ≫ ofHom b :=
    hom_ext (RingHom.liftOfSurjective_comp g.hom hg ⟨a.comp f.hom, hk⟩).symm
  let d := H.desc (ofHom a) (ofHom b) hw
  have hd' (x : S) : d.hom (i.hom x) = a x :=
    congrArg (fun m : S ⟶ of (S ⧸ P.asIdeal) ↦ m.hom x) (H.inl_desc _ _ hw)
  refine ⟨⟨RingHom.ker d.hom, RingHom.ker_isPrime d.hom⟩,
    (PrimeSpectrum.le_iff_specializes _ _).mp ?_, ?_⟩
  · intro x hx
    obtain ⟨y, rfl⟩ := hi x
    exact hPQ (Ideal.Quotient.eq_zero_iff_mem.mp ((hd' y).symm.trans (RingHom.mem_ker.mp hx)))
  · ext x
    obtain ⟨y, rfl⟩ := hg x
    change d.hom (j.hom (g.hom y)) = 0 ↔ _
    rw [← show i.hom (f.hom y) = j.hom (g.hom y) from
      congrArg (fun m : R ⟶ D ↦ m.hom y) H.w, hd']
    exact Ideal.Quotient.eq_zero_iff_mem.trans (mem y)

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- In a pushout of commutative rings in `Type`, an injective integral map of domains with
integrally closed source lifts generalizations on prime spectra after any finite type
base change. This applies going down over the polynomial ring in a presentation. -/
public theorem generalizingMap_pushout_of_integral (H : IsPushout f g i j)
    [IsDomain R] [IsDomain S] [IsIntegrallyClosed R]
    (hf : Function.Injective f.hom) (hi : f.hom.IsIntegral) (hg : g.hom.FiniteType) :
    GeneralizingMap (PrimeSpectrum.comap j.hom) := by
  let := f.hom.toAlgebra
  let := g.hom.toAlgebra
  have : Algebra.IsIntegral R S := ⟨hi⟩
  have : Algebra.FiniteType R T := hg
  obtain ⟨n, e, he⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := R) (S := T)).mp this
  let A := MvPolynomial (Fin n) R
  let B := MvPolynomial (Fin n) S
  have : Algebra.Smooth R A := {}
  have : IsIntegrallyClosed A := IsIntegrallyClosed.of_localization_maximal fun p _ _ ↦
    (Algebra.Smooth.isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed_of_isLocalization_atPrime
      R A p (Localization.AtPrime p)).2
  have : FaithfulSMul A B :=
    (faithfulSMul_iff_algebraMap_injective A B).mpr (MvPolynomial.map_injective f.hom hf)
  have H₀ := isPushout_of_isPushout R S A B
  let π := ofHom e.toRingHom
  have heq : ofHom (algebraMap R A) ≫ π = g := hom_ext e.comp_algebraMap
  have hw : ofHom (algebraMap R S) ≫ i = ofHom (algebraMap R A) ≫ (π ≫ j) := by
    rw [← Category.assoc, heq]
    exact H.w
  let a := H₀.desc i (π ≫ j) hw
  have H' : IsPushout (ofHom (algebraMap R S)) (ofHom (algebraMap R A) ≫ π)
      (ofHom (algebraMap S B) ≫ a) j := by
    rw [heq, show ofHom (algebraMap S B) ≫ a = i from H₀.inl_desc _ _ hw]
    exact H
  exact generalizingMap_pushout_surjective (H'.of_top (H₀.inr_desc _ _ hw) H₀) he
    (Algebra.HasGoingDown.iff_generalizingMap_primeSpectrumComap.mp inferInstance)

end CommRingCat
