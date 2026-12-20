/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.HomologyCokernelComparison

/-!
# Right exact comparison at a zero outgoing differential

When the actual outgoing differential vanishes, the cycle inclusions are
isomorphisms before and after applying an additive functor. The original
cycle comparison is therefore invertible. Descent from the target homology
cokernel constructs the inverse homology comparison using only preservation
of the original homology cokernel. The incoming boundary may be nonzero.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

universe uC vC uD vD

namespace CategoryTheory.ShortComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (S : ShortComplex C) (F : C ⥤ D) [F.Additive] (hg : S.g = 0)

include hg in
/-- The actual zero outgoing differential gives an invertible mapped cycle comparison. -/
lemma homologyCyclesComparison_isIso_of_zero_g : IsIso (homologyCyclesComparison S F) := by
  letI := S.isIso_iCycles hg
  have hFg : (S.map F).g = 0 := by
    change F.map S.g = 0
    rw [hg, Functor.map_zero]
  letI := (S.map F).isIso_iCycles hFg
  have h : homologyCyclesComparison S F =
      F.map S.iCycles ≫ inv (S.map F).iCycles := by
    apply (cancel_mono (S.map F).iCycles).mp
    rw [homologyCyclesComparison_i, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [h]
  infer_instance

/-- The inverse cycle comparison transports the actual mapped boundary without changing it. -/
@[reassoc]
lemma toCycles_homologyCyclesComparison_inv_of_zero_g :
    letI := homologyCyclesComparison_isIso_of_zero_g S F hg
    (S.map F).toCycles ≫ inv (homologyCyclesComparison S F) = F.map S.toCycles := by
  letI := homologyCyclesComparison_isIso_of_zero_g S F hg
  rw [← map_toCycles_homologyCyclesComparison S F, Category.assoc,
    IsIso.hom_inv_id, Category.comp_id]

variable [PreservesColimit (parallelPair S.toCycles 0) F]

/-- The actual target homology cokernel constructs the inverse comparison at zero outgoing map. -/
def homologyCokernelComparisonInverseOfZeroG : (S.map F).homology ⟶ F.obj S.homology := by
  letI := homologyCyclesComparison_isIso_of_zero_g S F hg
  exact (S.map F).homologyIsCokernel.desc
    (CokernelCofork.ofπ (inv (homologyCyclesComparison S F) ≫ F.map S.homologyπ)
      (by
        rw [← Category.assoc, toCycles_homologyCyclesComparison_inv_of_zero_g S F hg,
          ← Functor.map_comp, S.toCycles_comp_homologyπ, Functor.map_zero]))

/-- The constructed inverse retains its actual target cycle-projection characteristic. -/
@[reassoc (attr := simp)]
lemma homologyπ_homologyCokernelComparisonInverseOfZeroG :
    letI := homologyCyclesComparison_isIso_of_zero_g S F hg
    (S.map F).homologyπ ≫ homologyCokernelComparisonInverseOfZeroG S F hg =
      inv (homologyCyclesComparison S F) ≫ F.map S.homologyπ :=
  (S.map F).homologyIsCokernel.fac _ WalkingParallelPair.one

/-- The original mapped cycle projection proves cancellation on the source homology object. -/
@[reassoc (attr := simp)]
lemma homologyCokernelComparison_inverseOfZeroG :
    homologyCokernelComparison S F ≫ homologyCokernelComparisonInverseOfZeroG S F hg =
      𝟙 (F.obj S.homology) := by
  letI := homologyCyclesComparison_isIso_of_zero_g S F hg
  letI := map_homologyπ_epi S F
  apply (cancel_epi (F.map S.homologyπ)).mp
  rw [← Category.assoc, map_homologyπ_homologyCokernelComparison S F,
    Category.assoc, homologyπ_homologyCokernelComparisonInverseOfZeroG S F hg,
    IsIso.hom_inv_id_assoc, Category.comp_id]

/-- The target native cycle projection proves cancellation on target homology. -/
@[reassoc (attr := simp)]
lemma inverseOfZeroG_homologyCokernelComparison :
    homologyCokernelComparisonInverseOfZeroG S F hg ≫ homologyCokernelComparison S F =
      𝟙 (S.map F).homology := by
  letI := homologyCyclesComparison_isIso_of_zero_g S F hg
  apply (cancel_epi (S.map F).homologyπ).mp
  rw [← Category.assoc, homologyπ_homologyCokernelComparisonInverseOfZeroG S F hg,
    Category.assoc, map_homologyπ_homologyCokernelComparison S F,
    IsIso.inv_hom_id_assoc, Category.comp_id]

/-- A zero outgoing differential earns an actual homology isomorphism from the two descents. -/
def homologyCokernelComparisonIsoOfZeroG : F.obj S.homology ≅ (S.map F).homology where
  hom := homologyCokernelComparison S F
  inv := homologyCokernelComparisonInverseOfZeroG S F hg
  hom_inv_id := homologyCokernelComparison_inverseOfZeroG S F hg
  inv_hom_id := inverseOfZeroG_homologyCokernelComparison S F hg

/-- The constructed isomorphism has the general local comparison as its original homomorphism. -/
@[simp]
lemma homologyCokernelComparisonIsoOfZeroG_hom :
    (homologyCokernelComparisonIsoOfZeroG S F hg).hom = homologyCokernelComparison S F := rfl

include hg in
/-- Local cokernel preservation earns comparison invertibility at an actual zero outgoing map. -/
lemma homologyCokernelComparison_isIso_of_zero_g : IsIso (homologyCokernelComparison S F) := by
  change IsIso (homologyCokernelComparisonIsoOfZeroG S F hg).hom
  infer_instance

/-- The general comparison inverse agrees with the actual target-cokernel construction. -/
lemma inv_homologyCokernelComparison_of_zero_g :
    letI := homologyCokernelComparison_isIso_of_zero_g S F hg
    inv (homologyCokernelComparison S F) = homologyCokernelComparisonInverseOfZeroG S F hg := by
  letI := homologyCokernelComparison_isIso_of_zero_g S F hg
  apply (cancel_mono (homologyCokernelComparison S F)).mp
  rw [IsIso.inv_hom_id, inverseOfZeroG_homologyCokernelComparison S F hg]

end CategoryTheory.ShortComplex
