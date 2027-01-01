/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.KoszulComplexCoefficientAnnihilation
public import MathlibExt.Algebra.Homology.KoszulComplexCoefficientEulerAdditive

/-!
# Finite-length Euler characteristics for Koszul tensor complexes

For a Noetherian coefficient module, finite length of the module-annihilator
quotient gives finite homology lengths of its Koszul tensor complex; a finite
module over a Noetherian ring is the special case. The finite exterior rank
gives eventual vanishing. These data define the alternating sum of homology
lengths.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace KoszulComplex

variable (R : Type u) [CommRing R] {n : ℕ}

/-- Genuine finite-length homology data for an original Koszul coefficient tensor complex,
for a Noetherian coefficient module; a finite module over a Noetherian ring is the
special case. -/
def familyTensorCoefficientFiniteLength
    (a : Fin n → R) (M : ModuleCat.{v} R) [IsNoetherian R M]
    (hquot : Module.length R
      (R ⧸ (Ideal.span (Set.range a) ⊔ Module.annihilator R M)) ≠ ⊤) :
    HomologicalComplex.FiniteLengthHomologyData R (familyTensorCoefficientComplex R a M) where
  cutoff := n + 1
  length_ne_top j _ := by
    classical
    let X := (familyComplex R a).X j
    have : Module.Free R X := familyComplex_free R a j
    have : Module.Finite R X := familyComplex_finite R a j
    let b := Module.Free.chooseBasis R X
    let e : TensorProduct R M X ≃ₗ[R] (Module.Free.ChooseBasisIndex R X → M) :=
      ((TensorProduct.congr (LinearEquiv.refl R M) b.repr).trans
        (TensorProduct.finsuppScalarRight R R M _)).trans
          (Finsupp.linearEquivFunOnFinite R M _)
    let K := familyTensorCoefficientComplex R a M
    have : IsNoetherian R (K.X j) := isNoetherian_of_linearEquiv e.symm
    have : Module.Finite R (K.cycles j) :=
      Module.Finite.of_injective (K.iCycles j).hom
        ((ModuleCat.mono_iff_injective _).mp inferInstance)
    have : Module.Finite R (K.homology j) :=
      Module.Finite.of_surjective (K.homologyπ j).hom
        ((ModuleCat.epi_iff_surjective _).mp inferInstance)
    exact Module.length_ne_top_of_finite_of_ideal_le_annihilator R _ _
      (sup_le (familyTensorCoefficient_ideal_le_annihilator R a M j)
        (familyTensorCoefficient_module_le_annihilator R a M j)) hquot
  vanishes j hj :=
    (HomologicalComplex.ExactAt.of_isZero
      (familyTensorCoefficientComplex_isZero_above R a M j (Nat.lt_of_succ_le hj))).isZero_homology

/-- The original Koszul coefficient Euler invariant of a Noetherian coefficient module
(a finite module over a Noetherian ring is the special case). -/
def familyTensorCoefficientEuler
    (a : Fin n → R) (M : ModuleCat.{v} R) [IsNoetherian R M]
    (hquot : Module.length R
      (R ⧸ (Ideal.span (Set.range a) ⊔ Module.annihilator R M)) ≠ ⊤) : ℤ :=
  HomologicalComplex.finiteLengthEulerCharacteristic R
    (familyTensorCoefficientFiniteLength R a M hquot)

/-- The actual bounded alternating homology sum includes every original degree, for a
Noetherian coefficient module (a finite module over a Noetherian ring is the special
case). -/
theorem familyTensorCoefficientEuler_eq
    (a : Fin n → R) (M : ModuleCat.{v} R) [IsNoetherian R M]
    (hquot : Module.length R
      (R ⧸ (Ideal.span (Set.range a) ⊔ Module.annihilator R M)) ≠ ⊤) :
    familyTensorCoefficientEuler R a M hquot =
      ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ j *
        (Module.length R ((familyTensorCoefficientComplex R a M).homology j)).toNat := rfl

end KoszulComplex
