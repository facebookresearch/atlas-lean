/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.OrdinaryRightDerivedAmplitude.DimensionRetraction
public import MathlibExt.Algebra.Homology.OrdinaryRightDerivedAmplitude.RightDerivedAdditivity

/-!
# Ordinary dimension bounds from original natural decompositions

An identity expressed through two original pairs of coefficient transformations
retains that expression after ordinary right derivation. Vanishing of the two factor
functors therefore bounds the actual right-derived values of the receiving functor.
-/

@[expose] public noncomputable section

open CategoryTheory Limits

namespace CategoryTheory.Functor

universe u₁ u₂ v₁ v₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {F G H : C ⥤ D} [F.Additive] [G.Additive] [H.Additive]

/-- An original two-summand identity transports a common ordinary dimension bound
from its factor functors to the receiving functor. -/
lemma hasOrdinaryRightDerivedDimensionLE_of_originalSumIdentity
    (α₁ : F ⟶ H) (β₁ : H ⟶ F) (α₂ : G ⟶ H) (β₂ : H ⟶ G)
    (h : β₁ ≫ α₁ + β₂ ≫ α₂ = 𝟙 H) {d : ℕ}
    (hF : F.HasOrdinaryRightDerivedDimensionLE d)
    (hG : G.HasOrdinaryRightDerivedDimensionLE d) :
    H.HasOrdinaryRightDerivedDimensionLE d := by
  intro X p hp
  have hderived :
      NatTrans.rightDerived β₁ p ≫ NatTrans.rightDerived α₁ p +
        NatTrans.rightDerived β₂ p ≫ NatTrans.rightDerived α₂ p =
      𝟙 (H.rightDerived p) := by
    calc
      NatTrans.rightDerived β₁ p ≫ NatTrans.rightDerived α₁ p +
          NatTrans.rightDerived β₂ p ≫ NatTrans.rightDerived α₂ p =
          NatTrans.rightDerived (β₁ ≫ α₁) p + NatTrans.rightDerived (β₂ ≫ α₂) p := by
        rw [NatTrans.rightDerived_comp, NatTrans.rightDerived_comp]
      _ = NatTrans.rightDerived (β₁ ≫ α₁ + β₂ ≫ α₂) p :=
        (NatTrans.rightDerived_add (β₁ ≫ α₁) (β₂ ≫ α₂) p).symm
      _ = NatTrans.rightDerived (𝟙 H) p :=
        congrArg (fun τ : H ⟶ H => NatTrans.rightDerived τ p) h
      _ = 𝟙 (H.rightDerived p) := NatTrans.rightDerived_id H p
  have happ := congrArg (fun τ : H.rightDerived p ⟶ H.rightDerived p => τ.app X) hderived
  change (NatTrans.rightDerived β₁ p).app X ≫ (NatTrans.rightDerived α₁ p).app X +
      (NatTrans.rightDerived β₂ p).app X ≫ (NatTrans.rightDerived α₂ p).app X =
    𝟙 ((H.rightDerived p).obj X) at happ
  have hα₁ : (NatTrans.rightDerived α₁ p).app X = 0 :=
    (hF X p hp).eq_zero_of_src _
  have hα₂ : (NatTrans.rightDerived α₂ p).app X = 0 :=
    (hG X p hp).eq_zero_of_src _
  apply (IsZero.iff_id_eq_zero _).mpr
  calc
    𝟙 ((H.rightDerived p).obj X) =
        (NatTrans.rightDerived β₁ p).app X ≫ (NatTrans.rightDerived α₁ p).app X +
          (NatTrans.rightDerived β₂ p).app X ≫ (NatTrans.rightDerived α₂ p).app X := happ.symm
    _ = 0 := by rw [hα₁, hα₂, Limits.comp_zero, Limits.comp_zero, add_zero]

/-- Different bounds on the two original factor functors give their maximum as a
bound on the receiving functor. -/
lemma hasOrdinaryRightDerivedDimensionLE_max_of_originalSumIdentity
    (α₁ : F ⟶ H) (β₁ : H ⟶ F) (α₂ : G ⟶ H) (β₂ : H ⟶ G)
    (h : β₁ ≫ α₁ + β₂ ≫ α₂ = 𝟙 H) {d e : ℕ}
    (hF : F.HasOrdinaryRightDerivedDimensionLE d)
    (hG : G.HasOrdinaryRightDerivedDimensionLE e) :
    H.HasOrdinaryRightDerivedDimensionLE (max d e) := by
  apply hasOrdinaryRightDerivedDimensionLE_of_originalSumIdentity α₁ β₁ α₂ β₂ h
  · intro X p hp
    exact hF X p (lt_of_le_of_lt (le_max_left d e) hp)
  · intro X p hp
    exact hG X p (lt_of_le_of_lt (le_max_right d e) hp)

/-- The same original two-summand identity transports an injective upper-amplitude
bound through the existing ordinary dimension criterion. -/
lemma hasInjectiveUpperAmplitudeLE_of_originalSumIdentity
    (α₁ : F ⟶ H) (β₁ : H ⟶ F) (α₂ : G ⟶ H) (β₂ : H ⟶ G)
    (h : β₁ ≫ α₁ + β₂ ≫ α₂ = 𝟙 H) {d : ℕ}
    (hF : F.HasInjectiveUpperAmplitudeLE d)
    (hG : G.HasInjectiveUpperAmplitudeLE d) :
    H.HasInjectiveUpperAmplitudeLE d := by
  apply (hasOrdinaryRightDerivedDimensionLE_iff_injectiveUpperAmplitude H d).mp
  exact hasOrdinaryRightDerivedDimensionLE_of_originalSumIdentity α₁ β₁ α₂ β₂ h
    ((hasOrdinaryRightDerivedDimensionLE_iff_injectiveUpperAmplitude F d).mpr hF)
    ((hasOrdinaryRightDerivedDimensionLE_iff_injectiveUpperAmplitude G d).mpr hG)

end CategoryTheory.Functor
