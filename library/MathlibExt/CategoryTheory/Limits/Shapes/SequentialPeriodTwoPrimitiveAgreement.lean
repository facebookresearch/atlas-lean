/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPeriodTwoPolynomialModel
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPolynomialCoherentLift
public import Mathlib.Algebra.Category.ModuleCat.Projective

/-!
# The actual polynomial limit model has the published primitive map

The regular-module middle-limit model has the same actual signed components
as the existing periodic coherent lift. Hence its forward map is exactly that
primitive-based map, which is now proved isomorphic.

The inverse is negative first-coordinate evaluation on the original chosen
middle limit. Both inverse laws and the original quotient multiplication by
\(1-X^2\) are retained, over every commutative coefficient ring.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Limits.SequentialSplitPolynomial

universe uR

namespace CategoryTheory.Limits.PeriodTwo.PolynomialModel

variable (R : Type uR) [CommRing R]

/-- **Agreement with the actual periodic primitive map.** The forward
regular-module model of the original negative tower is exactly the existing
periodic coherent-lift map, as equality of maps to the actual chosen limit.

Source: derived here. -/
theorem regularOriginalLimitIso_hom_periodic :
    (regularOriginalLimitIso R).hom = (periodicCoherentLift R).val := by
  apply limit.hom_ext
  intro j
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro q
  change ((regularOriginalLimitIso R).hom ≫
    limit.π (middleTower R) (op j.unop)).hom q =
      ((periodicCoherentLift R).val ≫ limit.π (middleTower R) (op j.unop)).hom q
  rw [regularOriginalLimitIso_apply, periodicCoherentLift_apply]
  by_cases hn : j.unop % 2 = 0 <;> simp [SequentialPolynomial.periodic, hn]

/-- **The actual periodic coherent lift is isomorphic.** Over arbitrary
commutative \(R\), its original native map from the regular \(R[X]\)-module
to the original middle limit is an isomorphism, by the earned limit model.

Source: derived here. -/
theorem periodicCoherentLift_isIso : IsIso (periodicCoherentLift R).val := by
  rw [← regularOriginalLimitIso_hom_periodic]
  infer_instance

/-- **The explicit inverse on the original middle limit.** Evaluate its
actual index-zero limit leg, take the original first projection, and negate.
This is an \(R[X]\)-linear map to the original regular module.

Source: derived here. -/
def originalLimitToRegular : limit (middleTower R) ⟶ SequentialPolynomial.regular R :=
  -(limit.π (middleTower R) (op 0) ≫ retraction R)

/-- **Forward followed by the explicit inverse.** The actual periodic
coherent lift followed by negative first-coordinate evaluation is the identity
of the regular polynomial module, over every commutative \(R\).

Source: derived here. -/
theorem periodicCoherentLift_originalInverse :
    (periodicCoherentLift R).val ≫ originalLimitToRegular R =
      𝟙 (SequentialPolynomial.regular R) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro q
  change -(((periodicCoherentLift R).val ≫ limit.π (middleTower R) (op 0)).hom q).1 = q
  rw [periodicCoherentLift_apply]
  simp [SequentialPolynomial.periodic]

/-- **The native model inverse is the explicit original map.** The
inverse of the earned regular-module limit isomorphism equals negative
first-coordinate evaluation, so both actual map directions are fixed.

Source: derived here. -/
theorem regularOriginalLimitIso_inv_explicit :
    (regularOriginalLimitIso R).inv = originalLimitToRegular R := by
  apply (cancel_epi (regularOriginalLimitIso R).hom).mp
  rw [Iso.hom_inv_id, regularOriginalLimitIso_hom_periodic,
    periodicCoherentLift_originalInverse]

/-- **The explicit inverse followed by the periodic lift.** These
actual maps compose to the identity of the original chosen middle limit.
This uses the earned native isomorphism, not an outcome premise.

Source: derived here. -/
theorem originalInverse_periodicCoherentLift :
    originalLimitToRegular R ≫ (periodicCoherentLift R).val = 𝟙 (limit (middleTower R)) := by
  rw [← regularOriginalLimitIso_inv_explicit, ← regularOriginalLimitIso_hom_periodic,
    Iso.inv_hom_id]

/-- **Original quotient map under the actual regular limit model.** The
forward native middle-limit model followed by the original quotient-limit map
is multiplication by \(1-X^2\) followed by the original coherent unit.

Source: derived here. -/
@[reassoc]
theorem regularOriginalLimitIso_quotient :
    (regularOriginalLimitIso R).hom ≫ limMap (sequence R).g =
      polynomialQuotientInput R (SequentialPolynomial.annihilatorPolynomial R) := by
  rw [regularOriginalLimitIso_hom_periodic]
  exact periodicCoherentLift_quotient R


/-- **The original quotient map is not epic.** Over nontrivial
commutative \(R\), an epic middle-to-quotient limit map would lift the
coherent unit from the projective regular module. The published nonzero
unit obstruction forbids that lift, despite the free middle-limit model.

Source: derived here. -/
theorem originalQuotient_not_epi [Nontrivial R] : ¬ Epi (limMap (sequence R).g) := by
  intro he
  letI : Epi (limMap (sequence R).g) := he
  letI : Projective (SequentialPolynomial.regular R) := inferInstance
  apply unitLimit_no_middle_lift R
  exact ⟨Projective.factorThru (unitLimit R) (limMap (sequence R).g),
    Projective.factorThru_comp _ _⟩

end CategoryTheory.Limits.PeriodTwo.PolynomialModel
