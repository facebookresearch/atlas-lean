/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ModelIntegerDVR
public import Mathlib.AlgebraicGeometry.Noetherian

import MathlibExt.AlgebraicGeometry.FlatGenericFibreDense
import Mathlib.Tactic

/-!
# The open generic fibre of a discrete model

The generic map is the base change of an open immersion. Its range contains
the dense fibre over the generic point of the integer ring.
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

private lemma field_open (v : DiscreteValuation K) (h : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (integerRing K h).subtype)) := by
  have := integer_away h v
  exact IsOpenImmersion.of_isLocalization (S := K) (baseParameter h v)

/-- For a model over a discretely normed field, the given generic map is an
open immersion by base change of `IsOpenImmersion.of_isLocalization`. -/
public theorem generic_open (v : DiscreteValuation K) : IsOpenImmersion M.genericMap :=
  MorphismProperty.of_isPullback M.genericSquare.flip (field_open v h)

/-- For a model over a discretely normed field, the generic map has dense range
by `dense_preimage_genericPoint_of_flat` for the structure map. -/
public theorem generic_dense (v : DiscreteValuation K) : DenseRange M.genericMap := by
  let i := Spec.map (CommRingCat.ofHom (integerRing K h).subtype)
  have hi : IsOpenImmersion i := field_open v h
  apply (dense_preimage_genericPoint_of_flat M.structureMap).mono
  intro y hy
  let x := genericPoint (Spec (.of K))
  have hx : i x = M.structureMap y :=
    (genericPoint_eq_of_isOpenImmersion i).trans (Set.mem_singleton_iff.mp hy).symm
  obtain ⟨z, hz, _⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := M.structureMap) (g := i) y x hx.symm
  refine ⟨M.genericSquare.isoPullback.inv z, ?_⟩
  rw [← Scheme.Hom.comp_apply, M.genericSquare.isoPullback_inv_fst]
  exact hz

/-- A model of an integral scheme over a discretely normed field with domain
stalks is integral, by `isIntegral_of_irreducibleSpace_of_isReduced`. -/
public theorem model_integral [IsIntegral X.left] (v : DiscreteValuation K)
    (hd : ∀ y : M.scheme, IsDomain (M.scheme.presheaf.stalk y)) : IsIntegral M.scheme := by
  have hr : ∀ y : M.scheme, _root_.IsReduced (M.scheme.presheaf.stalk y) := by
    intro y
    have := hd y
    infer_instance
  have := isReduced_of_isReduced_stalk M.scheme
  have hi : IrreducibleSpace M.scheme := by
    have him := ((IrreducibleSpace.isIrreducible_univ X.left).image
      M.genericMap M.genericMap.continuous.continuousOn).closure
    rw [Set.image_univ, (generic_dense M v).closure_range] at him
    exact (irreducibleSpace_def _).mpr him
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- Local finite type over the discrete integer ring given by V and v makes
the model locally Noetherian, by `LocallyOfFiniteType.isLocallyNoetherian`. -/
public theorem model_noetherian (V : ValuationResidue K h) (v : DiscreteValuation K) :
    IsLocallyNoetherian M.scheme := by
  have := integer_dvr h V v
  exact LocallyOfFiniteType.isLocallyNoetherian M.structureMap

end MathlibExt.AlgebraicGeometry.DivisorialModels
