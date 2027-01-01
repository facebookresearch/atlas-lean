/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.RegularSingularSolutions

/-!
# Tests for the solution local system
-/

open MathlibExt.AlgebraicGeometry.RegularSingularConnections
open MathlibExt.AlgebraicGeometry.ConstructibleComplexes
open WantedExt.AlgebraicGeometry.RegularSingularRiemannHilbertWanted

/-- The empty system has zero-dimensional stalks, including on the unpunctured line. -/
example (A : Matrix (Fin 0) (Fin 0) RationalFunctions) (x : puncturedLine ∅) :
    Module.finrank ℂ ((solutionSheaf ∅ A (fun _ _ i ↦ Fin.elim0 i)).presheaf.stalk x) = 0 :=
  (solutions_local_system ∅ 0 A (fun _ _ i ↦ Fin.elim0 i)).2 x

/-- A scalar constant connection yields a local system even with extra punctures. -/
example (S : Finset ℂ) (c : ℂ) :
    IsFiniteRankLocalSystem ℂ (puncturedLine S)
      (solutionSheaf S (Matrix.of (fun _ _ : Fin 1 ↦ RatFunc.C c)) (by
        intro _ _ _ _
        simp)) :=
  (solutions_local_system S 1 _ _).1
