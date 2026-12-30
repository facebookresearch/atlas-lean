/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants
public import MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminantsTorsionIndependent
public import MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminantsEvaluationIndependent
public import MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminantsCanonicalEvaluation.Comparison

/-!
# Canonical evaluation of an acyclic Koszul determinant

Let a bounded complex of finite projective modules over a commutative ring have surjective
boundary maps onto the next cycles. Given determinant sources, projective determinant sources,
and a fixed termwise assembly from shifted bounded finite-projective subset complexes, its
determinant has a canonical torsion vector and a comparison with the signed subset pairing. Both
have their prescribed normalization after every scalar extension.

## References

* [F. Knudsen and D. Mumford, *The projectivity of the moduli space of stable curves. I:
  Preliminaries on “det” and “Div”* (§§1–2)][knudsenMumford1976det] (not read; unverified).
* [X. Yuan and S.-W. Zhang, *Adelic line bundles on quasi-projective varieties*
  (arXiv:2105.13587v9, §4.2.1, pp. 108–110)][yuanZhang2025adelicV9] (not read; unverified).
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.CanonicalKoszulDeterminants

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open BoundedProjectiveDeterminants GlobalBoundedDeterminantModels
open MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants

variable [FourierMukai.HasDerivedPullbacks.{0}]
  [AffineDerivedCoefficientModules.HasDerivedScalarExtensions.{0}]
  [∀ R : CommRingCat.{0}, PreservesFiniteLimits (tilde.functor R)]
  [∀ R : CommRingCat.{0}, BoundedProjectiveDeterminants.ProjectiveSources R]

-- The promoted statement retains the concrete instance binders of the wanted declaration.
set_option linter.concreteInstances false in
/-- Construct the canonical comparison, actual torsion and genuine localization cover. -/
public def canonicalEvaluation (R : CommRingCat.{0}) (I : DeterminantSources)
    (C : BoundedProjectiveDeterminants.Complex R) (m : ℕ)
    (Q : Finset (Fin m) → BoundedProjectiveDeterminants.Complex R)
    (T : TermAssembly R C Q)
    (acyclic : ∀ i : ℤ, Function.Surjective (boundaryMap R C i)) :
    CanonicalEvaluation I Q C T := by
  let cv := (Construction.finiteCover Q C inferInstance I acyclic).val
  have ht := Construction.exists_torsion inferInstance inferInstance I Q C acyclic cv
  have he := Construction.exists_comparison inferInstance inferInstance I Q C T cv
  exact
    { assembly := fun a ↦ Construction.localizedAssembly inferInstance I a Q C T
      exact := fun a ↦ Construction.exactSources _ (scalarFamily I a Q)
      freeCover := cv
      torsion := ht.choose
      torsion_normalized := ht.choose_spec
      comparison := he.choose
      comparison_normalized := he.choose_spec }

end WantedExt.AlgebraicGeometry.CanonicalKoszulDeterminants
