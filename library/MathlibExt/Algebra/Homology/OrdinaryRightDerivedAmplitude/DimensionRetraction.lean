/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.OrdinaryRightDerivedAmplitude.OriginalRetraction
public import MathlibExt.Algebra.Homology.OrdinaryRightDerivedAmplitude.DimensionCriterion

/-!
# Ordinary dimension bounds under original natural retractions

An original natural retraction remains a retraction in each ordinary right-derived
degree. Vanishing of the larger functor in that degree therefore makes the identity
of the smaller functor's value zero. This transports the existing ordinary dimension
predicate and its obstructions without introducing a new comparison predicate.
-/

@[expose] public noncomputable section

open CategoryTheory Limits

namespace CategoryTheory.Functor

universe u₁ u₂ v₁ v₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {F G H : C ⥤ D} [F.Additive] [G.Additive] [H.Additive]

/-- An ordinary dimension bound on the larger functor passes to an original
natural retract. -/
lemma hasOrdinaryRightDerivedDimensionLE_of_originalRetraction
    (α : F ⟶ G) (β : G ⟶ F) (h : α ≫ β = 𝟙 F) {d : ℕ}
    (hG : G.HasOrdinaryRightDerivedDimensionLE d) :
    F.HasOrdinaryRightDerivedDimensionLE d := by
  intro X p hp
  have hβ : (NatTrans.rightDerived β p).app X = 0 :=
    (hG X p hp).eq_zero_of_src _
  apply (IsZero.iff_id_eq_zero _).mpr
  calc
    𝟙 ((F.rightDerived p).obj X) =
        (NatTrans.rightDerived α p).app X ≫ (NatTrans.rightDerived β p).app X :=
      (NatTrans.rightDerived_app_comp_eq_id_of_comp_eq_id α β h p X).symm
    _ = 0 := by rw [hβ, Limits.comp_zero]

/-- A failure of an ordinary dimension bound on an original retract also obstructs
that bound on the larger functor. -/
lemma not_hasOrdinaryRightDerivedDimensionLE_of_originalRetraction
    (α : F ⟶ G) (β : G ⟶ F) (h : α ≫ β = 𝟙 F) {d : ℕ}
    (hF : ¬F.HasOrdinaryRightDerivedDimensionLE d) :
    ¬G.HasOrdinaryRightDerivedDimensionLE d := by
  intro hG
  exact hF (hasOrdinaryRightDerivedDimensionLE_of_originalRetraction α β h hG)

/-- Two successive original natural retractions transport an ordinary dimension
bound to the first functor. -/
lemma hasOrdinaryRightDerivedDimensionLE_of_two_originalRetractions
    (α : F ⟶ G) (β : G ⟶ F) (γ : G ⟶ H) (δ : H ⟶ G)
    (hFG : α ≫ β = 𝟙 F) (hGH : γ ≫ δ = 𝟙 G) {d : ℕ}
    (hH : H.HasOrdinaryRightDerivedDimensionLE d) :
    F.HasOrdinaryRightDerivedDimensionLE d :=
  hasOrdinaryRightDerivedDimensionLE_of_originalRetraction α β hFG
    (hasOrdinaryRightDerivedDimensionLE_of_originalRetraction γ δ hGH hH)

/-- An original natural retraction also carries a larger numerical dimension bound
when the given bound is smaller. -/
lemma hasOrdinaryRightDerivedDimensionLE_of_originalRetraction_of_le
    (α : F ⟶ G) (β : G ⟶ F) (h : α ≫ β = 𝟙 F) {d e : ℕ}
    (hG : G.HasOrdinaryRightDerivedDimensionLE d) (hde : d ≤ e) :
    F.HasOrdinaryRightDerivedDimensionLE e := by
  have hF := hasOrdinaryRightDerivedDimensionLE_of_originalRetraction α β h hG
  intro X p hp
  exact hF X p (lt_of_le_of_lt hde hp)

end CategoryTheory.Functor
