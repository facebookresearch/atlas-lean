/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RepresentationTheory.Continuous.FiniteDiscreteHomogeneous
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Group-map naturality of the finite-discrete cohomology comparison

For discrete groups and discretely realized coefficients, the all-degree
ordinary/continuous cohomology comparison is natural simultaneously in a
group homomorphism and an equivariant coefficient map.

The finite-discrete comparison currently has an honest `Type 0` boundary.
This file adds no map-congruence, zero, vanishing, inflation--restriction,
edge, residue, or spectral-sequence result.

## Main declaration

* `groupCohomology.finiteDiscreteCohomologyLinearEquiv_naturality_group`
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open CategoryTheory Representation ContRepresentation

namespace groupCohomology

variable {k G H : Type} [CommRing k] [TopologicalSpace k]
  [DiscreteTopology k]
variable [Group G] [TopologicalSpace G] [DiscreteTopology G]
variable [Group H] [TopologicalSpace H] [DiscreteTopology H]

private theorem finiteDiscreteResolutionUncurry_map_group
    {A : Rep k H} {B : Rep k G}
    (f : G →* H) (phi : Rep.res f A ⟶ B) :
    ∀ (n : ℕ) (c : ↥(TopRep.resolutionX A.discreteTopRep n))
      (x : Fin n → G),
      finiteDiscreteResolutionUncurry B n
          ((ContinuousCohomology.resolutionMap
            (discreteContinuousMonoidHom f)
            (discreteTopRepHom f phi) n).hom c) x =
        phi.hom (finiteDiscreteResolutionUncurry A n c (f ∘ x))
  | 0, c, x => rfl
  | n + 1, c, x => by
      change finiteDiscreteResolutionUncurry B n
          ((ContinuousCohomology.resolutionMap
            (discreteContinuousMonoidHom f)
            (discreteTopRepHom f phi) n).hom (c (f (x 0)))) (Fin.tail x) = _
      rw [finiteDiscreteResolutionUncurry_map_group]
      rfl

private theorem cochainsMap_homogenize_group
    {A : Rep k H} {B : Rep k G}
    (f : G →* H) (phi : Rep.res f A ⟶ B)
    (n : ℕ) (c : (Fin n → H) → A) :
    ((ContinuousCohomology.cochainsMap
      (discreteContinuousMonoidHom f)
      (discreteTopRepHom f phi)).f n).hom
        (homogenize A n c) =
      homogenize B n
        (((groupCohomology.cochainsMap f phi).f n).hom c) := by
  apply Subtype.ext
  apply (finiteDiscreteResolutionLinearEquiv B (n + 1)).symm.injective
  funext x
  change finiteDiscreteResolutionUncurry B (n + 1)
      ((ContinuousCohomology.resolutionMap
        (discreteContinuousMonoidHom f)
        (discreteTopRepHom f phi) (n + 1)).hom
          (homogenize A n c).val) x =
    finiteDiscreteResolutionUncurry B (n + 1)
      (homogenize B n
        (((groupCohomology.cochainsMap f phi).f n).hom c)).val x
  rw [finiteDiscreteResolutionUncurry_map_group,
    finiteDiscreteResolutionUncurry_homogenize,
    finiteDiscreteResolutionUncurry_homogenize]
  change phi.hom (A.ρ (f (x 0))
      (c (homogeneousDifferences (f ∘ x)))) =
    B.ρ (x 0) (phi.hom (c (f ∘ homogeneousDifferences x)))
  calc
    _ = B.ρ (x 0)
        (phi.hom (c (homogeneousDifferences (f ∘ x)))) :=
      Rep.hom_comm_apply phi (x 0) _
    _ = _ := by
      congr 2
      apply congrArg c
      funext i
      simp [homogeneousDifferences]

/-- Homogenizing an ordinary cycle commutes with simultaneous change of the
discrete group and coefficient representation. -/
private theorem finiteDiscreteMappedCycle_eq
    {A : Rep k H} {B : Rep k G}
    (f : G →* H) (phi : Rep.res f A ⟶ B)
    (n : ℕ) (c : groupCohomology.cocycles A n) :
    ContinuousCohomology.cocyclesMap
        (discreteContinuousMonoidHom f) (discreteTopRepHom f phi) n
        (homogenizeCycles A n c) =
      homogenizeCycles B n (groupCohomology.cocyclesMap f phi n c) := by
  let K := TopRep.homogeneousCochains B.discreteTopRep
  apply (ModuleCat.mono_iff_injective
    ((forget₂ (TopModuleCat k) (ModuleCat k)).map (K.iCycles n))).mp
      inferInstance
  change (K.iCycles n).hom
      (ContinuousCohomology.cocyclesMap
        (discreteContinuousMonoidHom f) (discreteTopRepHom f phi) n
        (homogenizeCycles A n c)) =
    (K.iCycles n).hom
      (homogenizeCycles B n (groupCohomology.cocyclesMap f phi n c))
  rw [← ConcreteCategory.comp_apply,
    HomologicalComplex.cyclesMap_i, ConcreteCategory.comp_apply,
    iCycles_homogenizeCycles, iCycles_homogenizeCycles]
  rw [← ConcreteCategory.comp_apply,
    HomologicalComplex.cyclesMap_i, ConcreteCategory.comp_apply]
  exact cochainsMap_homogenize_group f phi n
    ((groupCohomology.inhomogeneousCochains A).iCycles n c)

/-- The all-degree ordinary/continuous comparison is natural simultaneously
in a homomorphism of discrete groups and an equivariant coefficient map. -/
theorem finiteDiscreteCohomologyLinearEquiv_naturality_group
    {A : Rep k H} {B : Rep k G}
    (f : G →* H) (phi : Rep.res f A ⟶ B)
    (n : ℕ) (x : groupCohomology A n) :
    finiteDiscreteCohomologyLinearEquiv B n
        (groupCohomology.map f phi n x) =
      ContinuousCohomology.map
        (discreteContinuousMonoidHom f) (discreteTopRepHom f phi) n
        (finiteDiscreteCohomologyLinearEquiv A n x) := by
  let P := fun y : groupCohomology A n =>
    finiteDiscreteCohomologyLinearEquiv B n
        (groupCohomology.map f phi n y) =
      ContinuousCohomology.map
        (discreteContinuousMonoidHom f) (discreteTopRepHom f phi) n
        (finiteDiscreteCohomologyLinearEquiv A n y)
  change P x
  refine groupCohomology_induction_on (C := P) x ?_
  intro c
  dsimp only [P]
  rw [← ConcreteCategory.comp_apply, groupCohomology.π_map,
    ConcreteCategory.comp_apply]
  rw [finiteDiscreteCohomologyLinearEquiv_π]
  change _ = ContinuousCohomology.map
      (discreteContinuousMonoidHom f) (discreteTopRepHom f phi) n
      (finiteDiscreteCohomologyLinearEquiv A n
        (groupCohomology.π A n c))
  rw [finiteDiscreteCohomologyLinearEquiv_π]
  have hpi := ConcreteCategory.congr_hom
    (ContinuousCohomology.π_map
      (discreteContinuousMonoidHom f) (discreteTopRepHom f phi) n)
    (homogenizeCycles A n c)
  change ContinuousCohomology.map
      (discreteContinuousMonoidHom f) (discreteTopRepHom f phi) n
        (ContinuousCohomology.π A.discreteTopRep n
          (homogenizeCycles A n c)) =
    ContinuousCohomology.π B.discreteTopRep n
      (ContinuousCohomology.cocyclesMap
        (discreteContinuousMonoidHom f) (discreteTopRepHom f phi) n
        (homogenizeCycles A n c)) at hpi
  rw [finiteDiscreteMappedCycle_eq] at hpi
  exact hpi.symm

end groupCohomology
