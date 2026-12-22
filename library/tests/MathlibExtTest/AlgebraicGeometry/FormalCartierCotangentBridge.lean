/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.AlgebraicGeometry.FormalCartierCotangentBridge
import Mathlib.Tactic.Linter.Lint

/-! Tests of the coordinate normalization and compatibility of the finite projections. -/

open AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open PDivisibleGroupSchemes PDivisibleCartierTowerModels PDivisibleLieModels
open PDivisibleFormalCartierCotangentModels PDivisibleTangentTests FiniteCartierCharacterModels
open WantedExt.AlgebraicGeometry.PDivisibleHodgeTateRealization

noncomputable section

variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [IsAdicComplete (Ideal.span {(p : R)}) R]
  (G : PDivisibleGroup (Spec (.of R)) p) (D : CartierDualTower p R G) (L : LieModel p R D.group)

example (n : ℕ) (T : Test p R) (f : DualFiniteCotangent p R G n →ₗ[R] T.module)
    (x : (dualAugmentedAlgebra R (Coordinate R (finiteLevel p R G n))).ideal R) :
    let B := formalCartierCotangentBridge p R G D L
    (tangentCoordinates p R G D n T ((B.finite n).hom.app T (ModuleCat.ofHom f)) x.val).snd =
      f (((dualAugmentedAlgebra R (Coordinate R (finiteLevel p R G n))).ideal R).toCotangent x) :=
  (formalCartierCotangentBridge p R G D L).finite_origin n T f x

example (n : ℕ) (x : L.cotangent) :
    let B := formalCartierCotangentBridge p R G D L
    finiteCotangentTransition p R G n (n + 1) (Nat.le_succ n) (B.projection (n + 1) x) =
      B.projection n x :=
  DFunLike.congr_fun ((formalCartierCotangentBridge p R G D L).transitions n (n + 1)
    (Nat.le_succ n)) x

#print axioms formalCartierCotangentBridge
#lint only unusedArguments in MathlibExt.AlgebraicGeometry.FormalCartierCotangentBridge
