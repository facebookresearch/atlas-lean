/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.IdealPowerCochainQuotientRows
public import MathlibExt.RepresentationTheory.StableIdealPowerConnectingNaturality
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Connecting maps of the cochain filtration

The adjacent filtration row defines a connecting map from the homology of the
graded coefficient cochains to the homology of the next-power cochains. Transport
through the quotient-row isomorphism identifies it with the original
group-cohomology connecting map. Equivariant algebra coefficient maps preserve
this comparison and the connecting map.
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

/-- The connecting map of the adjacent ideal-power cochain filtration row. -/
abbrev cochainBoundary (a p : ℕ) :
    (gradedCochains k G α I hI a).homology p ⟶
      (powerCochains k G α I hI (a + 1)).homology (p + 1) :=
  (restrictionRow_shortExact k G α I hI a).δ p (p + 1) rfl

/-- The filtration connecting map agrees with the coefficient connecting map
 through the next-power source chart. -/
theorem cochainBoundary_eq_gradedBoundary (a p : ℕ) :
    cochainBoundary k G α I hI a p = gradedBoundary k G α I hI a p := by
  let e := nextCochainsIso k G α I hI a
  let δQ := (cochainQuotientRow_shortExact k G α I hI a).δ p (p + 1) rfl
  have hn := HomologicalComplex.HomologySequence.δ_naturality
    (restrictionRowIso k G α I hI a).hom (restrictionRow_shortExact k G α I hI a)
    (cochainQuotientRow_shortExact k G α I hI a) p (p + 1) rfl
  change cochainBoundary k G α I hI a p ≫ HomologicalComplex.homologyMap e.inv (p + 1) =
    HomologicalComplex.homologyMap (𝟙 (gradedCochains k G α I hI a)) p ≫ δQ at hn
  have hi : HomologicalComplex.homologyMap e.inv (p + 1) ≫
      HomologicalComplex.homologyMap e.hom (p + 1) = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp, e.inv_hom_id,
      HomologicalComplex.homologyMap_id]
  have hp := congrArg (fun z => z ≫ HomologicalComplex.homologyMap e.hom (p + 1)) hn
  change cochainBoundary k G α I hI a p = δQ ≫
    HomologicalComplex.homologyMap e.hom (p + 1)
  simpa only [HomologicalComplex.homologyMap_id, Category.id_comp, Category.assoc,
    hi, Category.comp_id] using hp

variable {S : Type u} [CommRing S] [Algebra k S]
  (β : G →* (S ≃ₐ[k] S)) (J : Ideal S)
  (hJ : ∀ g : G, ∀ ⦃x : S⦄, x ∈ J → β g x ∈ J)
  (f : R →ₐ[k] S) (hIJ : Ideal.map f.toRingHom I ≤ J)
  (hf : ∀ g : G, ∀ x : R, f (α g x) = β g (f x))

/-- Equivariant algebra maps preserve the connecting map of the filtration row. -/
theorem cochainBoundary_naturality (a p : ℕ) :
    cochainBoundary k G α I hI a p ≫
        HomologicalComplex.homologyMap
          (cochainCoefficientMap k G α I hI β J hJ f hIJ hf (a + 1)) (p + 1) =
      HomologicalComplex.homologyMap (cochainGradedMap k G α I hI β J hJ f hIJ hf a) p ≫
        cochainBoundary k G β J hJ a p := by
  rw [cochainBoundary_eq_gradedBoundary, cochainBoundary_eq_gradedBoundary]
  exact gradedBoundary_naturality k G α I hI β J hJ f hIJ hf a p

/-- The graded projection map is annihilated by the filtration connecting map. -/
theorem cochainProjection_comp_boundary (a p : ℕ) :
    HomologicalComplex.homologyMap (cochainProjection k G α I hI a) p ≫
      cochainBoundary k G α I hI a p = 0 :=
  (restrictionRow_shortExact k G α I hI a).comp_δ p (p + 1) rfl

/-- The filtration connecting map is annihilated by the adjacent inclusion on homology. -/
theorem cochainBoundary_comp_inclusion (a p : ℕ) :
    cochainBoundary k G α I hI a p ≫
      HomologicalComplex.homologyMap
        (cochainRestriction k G α I hI (Nat.le_succ a)) (p + 1) = 0 :=
  (restrictionRow_shortExact k G α I hI a).δ_comp p (p + 1) rfl

end groupCohomology.IdealPowerFiltration
