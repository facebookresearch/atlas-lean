/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.IdealPowerCochainCoefficientNaturality

/-!
# Associated-graded maps of the ideal-power cochain filtration

Ideal-degree restrictions induce maps of the quotient coefficients and their
cochain complexes. The maps are zero for a strict increase in ideal degree:
each representative then lies in the next-power denominator of the target.
The quotient projections form a natural transformation from the
filtered cochain functor to this associated-graded cochain functor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

namespace groupCohomology.IdealPowerFiltration

open CategoryTheory
open Representation.StableIdealPowerProducts

variable (k : Type u) [CommRing k] {R : Type u} [CommRing R] [Algebra k R]
  (G : Type u) [Group G] (α : G →* (R ≃ₐ[k] R)) (I : Ideal R)
  (hI : ∀ g : G, ∀ ⦃x : R⦄, x ∈ I → α g x ∈ I)

/-- The ideal-degree restriction descends to the successive-power quotient. -/
def gradedRestriction {a b : ℕ} (h : a ≤ b) : gradedPiece k I b →ₗ[k] gradedPiece k I a :=
  (nextSubmodule k I b).mapQ (nextSubmodule k I a)
    (Submodule.inclusion
      (show powerSubmodule k I b ≤ powerSubmodule k I a from Ideal.pow_le_pow_right h))
    (by
      intro x hx
      change (x : R) ∈ I ^ (a + 1)
      change (x : R) ∈ I ^ (b + 1) at hx
      exact Ideal.pow_le_pow_right (Nat.succ_le_succ h) hx)

/-- A reflexive restriction of the quotient coefficients is the identity. -/
@[simp] theorem gradedRestriction_refl (a : ℕ) :
    gradedRestriction k I (le_refl a) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  refine Submodule.Quotient.induction_on x ?_
  intro x
  rfl

/-- Quotient-coefficient restrictions compose in the order of the ideal inclusions. -/
theorem gradedRestriction_comp {a b c : ℕ} (h : a ≤ b) (h' : b ≤ c) :
    (gradedRestriction k I h).comp (gradedRestriction k I h') =
      gradedRestriction k I (h.trans h') := by
  apply LinearMap.ext
  intro x
  refine Submodule.Quotient.induction_on x ?_
  intro x
  rfl

/-- Every strict ideal-degree restriction is zero on the associated-graded coefficient. -/
theorem gradedRestriction_zero {a b : ℕ} (h : a < b) : gradedRestriction k I h.le = 0 := by
  apply LinearMap.ext
  intro x
  refine Submodule.Quotient.induction_on x ?_
  intro x
  apply Submodule.Quotient.mk_eq_zero.mpr
  change (x : R) ∈ I ^ (a + 1)
  exact Ideal.pow_le_pow_right (Nat.succ_le_of_lt h) x.property

/-- The quotient-coefficient restriction intertwines the induced algebra actions. -/
def coefficientGradedRestriction {a b : ℕ} (h : a ≤ b) :
    gradedCoefficient k α I hI b ⟶ gradedCoefficient k α I hI a :=
  Rep.ofHom
    { toLinearMap := gradedRestriction k I h
      isIntertwining' g := by
        apply LinearMap.ext
        intro x
        refine Submodule.Quotient.induction_on x ?_
        intro x
        rfl }

/-- The quotient projections commute with the ideal-degree restriction. -/
theorem coefficientProjection_restriction {a b : ℕ} (h : a ≤ b) :
    coefficientRestriction k G α I hI h ≫ coefficientProjection k G α I hI a =
      coefficientProjection k G α I hI b ≫ coefficientGradedRestriction k G α I hI h := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  rfl

/-- The associated-graded restriction as a map of coefficient cochain complexes. -/
def cochainGradedRestriction {a b : ℕ} (h : a ≤ b) :
    gradedCochains k G α I hI b ⟶ gradedCochains k G α I hI a :=
  (cochainsFunctor k G).map (coefficientGradedRestriction k G α I hI h)

/-- The cochain quotient projections commute with ideal-degree restriction. -/
theorem cochainProjection_restriction {a b : ℕ} (h : a ≤ b) :
    cochainRestriction k G α I hI h ≫ cochainProjection k G α I hI a =
      cochainProjection k G α I hI b ≫ cochainGradedRestriction k G α I hI h := by
  rw [cochainRestriction, cochainProjection, cochainGradedRestriction,
    ← (cochainsFunctor k G).map_comp, ← (cochainsFunctor k G).map_comp,
    coefficientProjection_restriction]

/-- Reflexive quotient-coefficient restrictions are identity morphisms of representations. -/
@[simp] theorem coefficientGradedRestriction_refl (a : ℕ) :
    coefficientGradedRestriction k G α I hI (le_refl a) = 𝟙 _ := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  exact gradedRestriction_refl k I a

/-- The quotient-coefficient representation maps compose in the order of restriction. -/
theorem coefficientGradedRestriction_comp {a b c : ℕ} (h : a ≤ b) (h' : b ≤ c) :
    coefficientGradedRestriction k G α I hI h' ≫ coefficientGradedRestriction k G α I hI h =
      coefficientGradedRestriction k G α I hI (h.trans h') := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  exact gradedRestriction_comp k I h h'

/-- Strict ideal-degree restriction is zero as a cochain map of quotient coefficients. -/
theorem cochainGradedRestriction_zero {a b : ℕ} (h : a < b) :
    cochainGradedRestriction k G α I hI h.le = 0 := by
  have hc : coefficientGradedRestriction k G α I hI h.le = 0 := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    exact gradedRestriction_zero k I h
  rw [cochainGradedRestriction, hc, Functor.map_zero]

/-- The associated-graded coefficient cochains as a functor of ideal degree. -/
def associatedGradedFunctor : OrderDual ℕ ⥤ CochainComplex (ModuleCat k) ℕ where
  obj a := gradedCochains k G α I hI a
  map h := cochainGradedRestriction k G α I hI h.le
  map_id a := by
    simp only [cochainGradedRestriction, coefficientGradedRestriction_refl, Functor.map_id]
  map_comp h h' := by
    rw [cochainGradedRestriction, cochainGradedRestriction,
      ← (cochainsFunctor k G).map_comp, coefficientGradedRestriction_comp]

/-- The quotient projections form the associated-graded natural transformation. -/
def filtrationProjection : filtrationFunctor k G α I hI ⟶ associatedGradedFunctor k G α I hI where
  app a := cochainProjection k G α I hI a
  naturality a b h := cochainProjection_restriction k G α I hI h.le

end groupCohomology.IdealPowerFiltration
