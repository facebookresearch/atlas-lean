/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.MeromorphicTorsorCompletionSourceRefinementCoefficients
import Batteries.Tactic.Lint

/-! The induced generic map agrees with restriction on all original chart coefficients. -/

open CategoryTheory MathlibExt.AlgebraicGeometry
open AnalyticGroupTorsorSites AnalyticBundleModifications AnalyticMeromorphicCoordinates
open MeromorphicCoefficientCompletion MeromorphicCompletionRefinements
open WantedExt.AlgebraicGeometry.MeromorphicTorsorCompletion

example (p : ℕ) [Fact p.Prime] (E : Type) [Field E] {X D : ESpace p E}
    (d : D ⟶ X) (U : Puncture p E d) (Q Q' : PoleChart p E d U)
    (r : PoleRefinement p E d U Q Q') (a : SectionRing p E Q.space) :
    genericMap p E d U Q Q' r (sourceRefinementCoefficients p E d U Q Q' r)
      (completedCoefficientMap p E d U Q a) =
        completedCoefficientMap p E d U Q' (sectionMap p E r.map a) := by
  simp only [completedCoefficientMap, RingHom.comp_apply, genericMap_coefficients,
    positiveMap_coefficients]

#print axioms sourceRefinementCoefficients
#lint only unusedArguments in
  MathlibExt.AlgebraicGeometry.MeromorphicTorsorCompletionSourceRefinementCoefficients
