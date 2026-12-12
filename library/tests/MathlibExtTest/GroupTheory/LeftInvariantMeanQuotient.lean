/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Group.Prod
import MathlibExt.GroupTheory.LeftInvariantMeanQuotient

/-! # Tests for invariant means on homomorphic images -/

open BoundedContinuousFunction MetaMathlibExt WithTopology

namespace MetaMathlibExtTest.LeftInvariantMeanQuotient

variable {G H : Type*} [Group G] [Group H]

private theorem surjective_fst : Function.Surjective (MonoidHom.fst G H) :=
  fun g ↦ ⟨(g, 1), rfl⟩

-- Applying the mean after projection evaluates f on the first coordinate, not the second
-- coordinate, and does not fix a value of the second coordinate before taking the mean.
example (m : LeftInvariantMean (G × H)) (f : WithDiscreteTopology G →ᵇ ℝ) :
    (m.mapOfSurjective (MonoidHom.fst G H) surjective_fst).toPositiveLinearMap f =
      m.toPositiveLinearMap (f.compContinuous
        ⟨fun x ↦ toTopology _ (ofTopology x).1, continuous_of_discreteTopology⟩) := by
  exact m.mapOfSurjective_apply (MonoidHom.fst G H) surjective_fst f

-- The existence theorem needs only an inhabited type of means; no chosen mean or finite group
-- hypothesis has to be supplied to descend from a product to its first factor.
example (hm : Nonempty (LeftInvariantMean (G × H))) : Nonempty (LeftInvariantMean G) :=
  nonempty_leftInvariantMean_of_surjective (MonoidHom.fst G H) surjective_fst hm

-- The bundled statement yields a mean on the first factor that evaluates every bounded function
-- through the projection.
example (m : LeftInvariantMean (G × H)) : ∃ M : LeftInvariantMean G,
    ∀ f : WithDiscreteTopology G →ᵇ ℝ, M.toPositiveLinearMap f =
      m.toPositiveLinearMap (f.compContinuous
        ⟨fun x ↦ toTopology _ (ofTopology x).1, continuous_of_discreteTopology⟩) :=
  exists_leftInvariantMean_of_surjective m (MonoidHom.fst G H) surjective_fst

end MetaMathlibExtTest.LeftInvariantMeanQuotient
