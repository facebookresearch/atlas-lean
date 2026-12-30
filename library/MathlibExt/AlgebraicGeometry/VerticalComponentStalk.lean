/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GenericModelOpen
public import MathlibExt.AlgebraicGeometry.FlatDimensionFormula
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE

import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.Tactic

/-!
# The vertical local ring at a special component

The chosen generic point has no strict generalization over the same base
point. Flatness over the base DVR then gives dimension one. Normality of
the ambient stalk gives the DVR without a smoothness assumption.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace MathlibExt.AlgebraicGeometry.DivisorialModels

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open ValuedLineFibres ModelLineMetrics NonarchimedeanChernModels SchemeComponentIntersectionModels

variable {K : Type} [NormedField K] {X : Over (Spec (.of K))}
  {h : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖} {d : ℕ} {L : Fin d → X.left.Modules}
  (M : ModelTuple K X h d L)
  (V : ValuationResidue K h)

/-- The projection from the actual special fibre is a closed immersion,
by base change of `IsClosedImmersion.spec_of_surjective` for the residue quotient. -/
public theorem special_closed : IsClosedImmersion (specialProjection M V) := by
  have hi : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk V.ideal))) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  unfold specialProjection
  infer_instance

private lemma frame_generic {Z : Scheme.{0}} {C : Component Z} (T : ReducedComponent Z C) :
    ∀ w, w ⤳ T.inclusion T.genericPoint → w = T.inclusion T.genericPoint := by
  have h : IsGenericPoint T.genericPoint Set.univ := T.generic
  have hi := h.image T.inclusion.continuous
  rw [Set.image_univ, T.image, (isClosed_of_mem_irreducibleComponents _ C.property).closure_eq]
    at hi
  intro w hw
  have hs := hw.closure_subset
  rw [show _root_.closure {T.inclusion T.genericPoint} = C.val from hi] at hs
  exact IsGenericPoint.eq (show IsGenericPoint w C.val from
    le_antisymm (C.property.2 isIrreducible_singleton.closure hs) hs) hi

/-- `Scheme.Pullback.range_fst` for the projection from the actual special fibre. -/
private lemma special_range :
    Set.range (specialProjection M V) = M.structureMap ⁻¹'
      Set.range (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk V.ideal))) :=
  Scheme.Pullback.range_fst M.structureMap
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk V.ideal)))

private lemma fibre_generic {C : Component (specialFibre M V).left}
    (T : ReducedComponent (specialFibre M V).left C)
    (y : M.scheme) (hy : y ⤳ specialProjection M V (T.inclusion T.genericPoint))
    (he : M.structureMap y =
      M.structureMap (specialProjection M V (T.inclusion T.genericPoint))) :
    y = specialProjection M V (T.inclusion T.genericPoint) := by
  have hmem : y ∈ Set.range (specialProjection M V) := by
    have hy' : specialProjection M V (T.inclusion T.genericPoint) ∈
        Set.range (specialProjection M V) := Set.mem_range_self _
    rw [special_range, Set.mem_preimage] at hy' ⊢
    exact he.symm ▸ hy'
  obtain ⟨w, rfl⟩ := hmem
  have := special_closed M V
  exact congrArg _ (frame_generic T w
    ((specialProjection M V).isClosedEmbedding.isInducing.specializes_iff.mp hy))

private lemma base_nonzero (v : DiscreteValuation K) (z : (specialFibre M V).left) :
    (M.structureMap (specialProjection M V z)).asIdeal ≠ ⊥ := by
  have hmem : specialProjection M V z ∈ Set.range (specialProjection M V) :=
    Set.mem_range_self _
  rw [special_range] at hmem
  obtain ⟨p, he⟩ := hmem
  rw [← he]
  intro h0
  apply baseParameter_ne_zero h v
  apply Ideal.mem_bot.mp
  rw [← h0]
  change Ideal.Quotient.mk V.ideal (baseParameter h v) ∈ p.asIdeal
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr ((V.normalized _).mpr v.small)]
  exact Ideal.zero_mem _

/-- At the image of the given special component's generic point the model stalk
has dimension one for a discrete norm, by
`ringKrullDim_stalk_eq_one_iff_of_isDedekindDomain`. -/
public theorem vertical_dimension (v : DiscreteValuation K)
    {C : Component (specialFibre M V).left} (T : ReducedComponent (specialFibre M V).left C) :
    ringKrullDim (M.scheme.presheaf.stalk
      (specialProjection M V (T.inclusion T.genericPoint))) = 1 := by
  have := integer_dvr h V v
  exact (ringKrullDim_stalk_eq_one_iff_of_isDedekindDomain M.structureMap _
    (base_nonzero M V v _)).mpr (fibre_generic M V T)

/-- For a discrete norm and integrally closed domain stalks on the model,
the ambient local ring at the given special component is a DVR, by
`IsDiscreteValuationRing.TFAE` and `vertical_dimension`. -/
public theorem vertical_dvr (v : DiscreteValuation K)
    (normal : ∀ y : M.scheme, IsDomain (M.scheme.presheaf.stalk y) ∧
      IsIntegrallyClosed (M.scheme.presheaf.stalk y))
    {C : Component (specialFibre M V).left} (T : ReducedComponent (specialFibre M V).left C) :
    let y := specialProjection M V (T.inclusion T.genericPoint)
    haveI := (normal y).1
    IsDiscreteValuationRing (M.scheme.presheaf.stalk y) := by
  let y := specialProjection M V (T.inclusion T.genericPoint)
  have := model_noetherian M V v
  have := (normal y).1
  have hd : ringKrullDim (M.scheme.presheaf.stalk y) = 1 := vertical_dimension M V v T
  have hnf : ¬ IsField (M.scheme.presheaf.stalk y) :=
    fun hf ↦ one_ne_zero (hd.symm.trans (ringKrullDim_eq_zero_of_isField hf))
  have : Ring.KrullDimLE 1 (M.scheme.presheaf.stalk y) :=
    Ring.krullDimLE_iff.mpr (by rw [hd]; simp)
  apply ((IsDiscreteValuationRing.TFAE _ hnf).out 4 1).mp
  refine ⟨(normal y).2, IsLocalRing.maximalIdeal _, ⟨?_, inferInstance⟩, ?_⟩
  · exact IsLocalRing.isField_iff_maximalIdeal_eq.not.mp hnf
  · intro I hI
    exact IsLocalRing.eq_maximalIdeal
      (Ring.krullDimLE_one_iff_of_noZeroDivisors.mp inferInstance I hI.1 hI.2)

end MathlibExt.AlgebraicGeometry.DivisorialModels
