/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.AlgebraicGeometry.MotivicRelativePowerCycle
import Batteries.Tactic.Lint

/-! # Tests for the relative power cycle -/

open CategoryTheory AlgebraicGeometry MathlibExt.AlgebraicGeometry
open FiniteTransferCycleModels FiniteTransferProductModels MotivicStandardSchemes
open MotivicFinitePermutationModels MotivicPowerQuotientModels MotivicPowerDescentModels
open MotivicFinitePowerCycles WantedExt.AlgebraicGeometry.MotivicPowerCycleSourcesWanted

section

variable {k H : Type} [Field k] [Group H] [Fintype H]
  [C : ConstantGroupGeometry (k := k) (H := H)] (P : SmoothProductSystem k)
  (U : FreeQuotient (k := k) (H := H)) (n : ℕ) (r : H →* Equiv.Perm (Fin n))
  (X : SmoothScheme k) [IsAffine X.scheme.left] (Q : PowerQuotient P U r X)
  (D : CompositionSystem k) (G : GraphSystem k) (R : Type 1) [CommRing R]
  (A : StandardSchemes P) (i : ℕ) (V : VectorQuotient P U r A i)
  (hV : V.IsNormalized P U r)
  (z : CoefficientCycles X (A.affine i) R) (E : ExternalSystem P)
  (B : CycleDescent P U r Q D G R A i V z E) (d : DiagonalDescent P U r Q)
  (W : PullbackPowerBundle P U r A i V (X := X))

local notation "L" => relativePowerCycle k H P U n r X Q D G R A i V hV z E B d W

-- Compare on the original targets, forgetting only the relative-support constraint.
example : composeCoefficient D R (Finsupp.mapDomain Subtype.val (L).value)
    (coefficientGraph G R (W.map P U r A i V)) =
    composeCoefficient D R (coefficientGraph G R d.map) B.value :=
  (L).normalization

-- If the diagonal cycle vanishes, the lift has no summands, even over a ring with zero divisors.
example (ha : diagonalCycle P U r Q D G R A i V z B d = 0) : (L).value = 0 := by
  unfold relativePowerCycle liftCoefficients
  dsimp only
  apply Finset.sum_eq_zero
  intro b _
  exact (Finsupp.mem_support_iff.mp b.property (DFunLike.congr_fun ha b.val)).elim

end

#print axioms WantedExt.AlgebraicGeometry.MotivicPowerCycleSourcesWanted.relativePowerCycle
#lint only unusedArguments in MathlibExt.AlgebraicGeometry.MotivicRelativePowerCycle
