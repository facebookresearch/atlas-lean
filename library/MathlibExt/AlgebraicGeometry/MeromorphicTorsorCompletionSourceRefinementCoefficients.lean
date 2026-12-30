/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MeromorphicCompletionRefinements

/-!
# Coefficients of a pole-chart refinement

Every pole-chart refinement induces compatible maps on the finite quotients, and the
source parameter becomes a unit in the generic ring of the refined chart.
The statement retains the prime assumption of the analytic setting, although these
coefficient identities do not require primality.
-/

set_option autoImplicit false

namespace WantedExt.AlgebraicGeometry.MeromorphicTorsorCompletion

open CategoryTheory Opposite MathlibExt.AlgebraicGeometry
open AnalyticGroupTorsorSites AnalyticBundleModifications AnalyticMeromorphicCoordinates
open MeromorphicHeckeModels MeromorphicCompletionRefinements MeromorphicCoefficientCompletion

/-- Coefficient maps of a pole-chart refinement: for a prime $p$, a field $E$, a map $d : D \to X$
of $E$-spaces with a puncture `U` and a refinement $r$ of a pole chart `Q` by a pole chart `Q'` at
`U`, the coefficient map of $r$ sends each power of the divisor ideal of `Q` into the same power of
that of `Q'`, the induced maps of finite quotients are compatible, and the image of the formal
parameter of `Q` in the localized completed ring of `Q'` is a unit (`CoefficientRefinement`). -/
@[nolint unusedArguments]
public theorem sourceRefinementCoefficients (p : ℕ) [Fact p.Prime]
    (E : Type) [Field E] {X D : ESpace p E}
    (d : D ⟶ X) (U : Puncture p E d) (Q Q' : PoleChart p E d U)
    (r : PoleRefinement p E d U Q Q') : CoefficientRefinement p E d U Q Q' r := by
  have powers : PreservesPowers p E d U Q Q' r := by
    intro n
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    apply Ideal.pow_right_mono
    rw [chartIdeal, chartIdeal, Q.ideal, Q'.ideal, Ideal.map_span, Set.image_singleton]
    simp only [homOfLE_refl, op_id]
    rw [Q.space.left.obj.space.presheaf.map_id (op ⊤),
      Q'.space.left.obj.space.presheaf.map_id (op ⊤)]
    exact le_of_eq ((congrArg (fun x ↦ Ideal.span {x}) r.parameter).trans
      (Ideal.span_singleton_mul_left_unit r.parameterUnit.isUnit _))
  have finite : FiniteCoherence p E d U Q Q' r powers := by
    intro m n h
    apply RingHom.ext
    intro a
    obtain ⟨x, rfl⟩ := AdicCompletion.mk_surjective _ _ a
    simp only [finiteMap, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      AdicCompletion.evalₐ_mk]
    exact congrArg (Ideal.quotientMap (chartIdeal p E d U Q' ^ m) (sectionMap p E r.map) (powers m))
      (AdicCompletion.Ideal.mk_eq_mk _ h x)
  refine ⟨powers, finite, ?_⟩
  change IsUnit (algebraMap _ (GenericRing p E d U Q')
    (positiveMap p E d U Q Q' r powers finite (completionMap p E d U Q Q.parameter)))
  rw [positiveMap_coefficients, r.parameter]
  change IsUnit (completedCoefficientMap p E d U Q' (r.parameterUnit.val * Q'.parameter))
  rw [map_mul]
  exact (r.parameterUnit.isUnit.map _).mul
    (IsLocalization.Away.algebraMap_isUnit
      (S := MeromorphicHeckeModels.GenericRing p E d U Q')
      (MeromorphicHeckeModels.formalParameter p E d U Q'))

end WantedExt.AlgebraicGeometry.MeromorphicTorsorCompletion
