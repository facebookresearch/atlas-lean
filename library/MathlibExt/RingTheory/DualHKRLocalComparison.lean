/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.DualHKRBarHomology
public import MathlibExt.Algebra.Homology.Hochschild.SmoothLocalForms
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Dual HKR from local bar homology and derived tensor products

Let `A` be a smooth commutative algebra over a field of characteristic zero, and fix a degree
`n`. For each maximal ideal `p` of `A`, write `B = Aₚ` and let `S` be the enveloping ring
localized at the inverse image of `p` under multiplication. If the localized bar homology in
degree `n` is `S`-linearly isomorphic to $\operatorname{Tor}^S_n(B,B)$ at every such `p`, then the
normalized dual HKR map is bijective in degree `n`.
-/

@[expose] public noncomputable section

open CategoryTheory
open ModuleCat.Algebra.Hochschild.WeakRegularLocalDiagonal
open scoped TensorProduct

namespace MathlibExt.RingTheory.DualHochschildForms

universe u
variable (k A : Type u) [Field k] [CommRing A] [Algebra k A]

/-- The enveloping algebra localized at the inverse image of a point of the diagonal. -/
abbrev DiagonalStalk (p : Ideal A) [p.IsPrime] := Localization.AtPrime
  (p.comap (Algebra.TensorProduct.lmul' (S := A) k : A ⊗[k] A →ₐ[k] A).toRingHom)

attribute [local instance] localDiagonalAlgebra

/-- The localized enveloping ring acts through the localized multiplication map. -/
local instance localizedBarAmbient (p : Ideal A) [p.IsPrime] (n : ℕ) :
    Module (DiagonalStalk k A p) (LocalizedModule p.primeCompl (BarHomology k A n)) :=
  Module.compHom _ (localDiagonalHom k A p)

/-- On localized homology the ambient scalar action factors through the support local ring. -/
local instance localizedBarTower (p : Ideal A) [p.IsPrime] (n : ℕ) :
    IsScalarTower (DiagonalStalk k A p) (Localization.AtPrime p)
      (LocalizedModule p.primeCompl (BarHomology k A n)) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- A comparison of the localized bar module with the local derived self-tensor, without any
condition on representatives or on the form-coordinate map, implies dual HKR. -/
theorem hkrOnCohomology_bijective_of_local_barTor [CharZero k] [Algebra.Smooth k A] (n : ℕ)
    (h : ∀ (p : Ideal A) [p.IsMaximal], Nonempty
      (ModuleCat.of (DiagonalStalk k A p) (LocalizedModule p.primeCompl (BarHomology k A n)) ≅
        ((KoszulComplex.coefficientTensorFunctor (DiagonalStalk k A p)
          (ModuleCat.of (DiagonalStalk k A p) (Localization.AtPrime p))).leftDerived n).obj
            (ModuleCat.of (DiagonalStalk k A p) (Localization.AtPrime p)))) :
    Function.Bijective (hkrOnCohomology k A n (hkrCochain_mem_cocycles k A n)) := by
  apply hkrOnCohomology_bijective_of_local_equiv
  intro p hp
  let B := Localization.AtPrime p
  obtain ⟨e⟩ := h p
  obtain ⟨q⟩ := nonempty_smoothLocalDerivedFormsIso k A p n
  have hs : Function.Surjective (algebraMap (DiagonalStalk k A p) B) :=
    localDiagonalHom_surjective k A p
  let t := (e ≪≫ q).toLinearEquiv.extendScalarsOfSurjective hs
  let et : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_isLocalization p.primeCompl
  exact ⟨t.trans ((TensorProduct.lid B _).trans
    ((KaehlerDifferential.DeRham.tensorFormsEquivOfFormallyEtale k A B n).symm.trans
      (LocalizedModule.equivTensorProduct p.primeCompl (Forms k A n)).symm))⟩

end MathlibExt.RingTheory.DualHochschildForms
