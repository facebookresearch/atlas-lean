/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.AlgebraicGeometry.OrdinaryDeRhamCoefficientMap
import Mathlib.Tactic.Linter.Lint

/-! # Tests for coefficient change on ordinary de Rham generators -/

open MathlibExt.Algebra.Homology.DGCyclicBarModels
open MathlibExt.RingTheory.OrdinaryDeRhamAlgebraModels
open WantedExt.AlgebraicGeometry.OrdinaryDeRhamAlgebraModelsWanted

universe u

variable {R S B C : Type u} [CommRing R] [CommRing S] [CommRing B] [CommRing C]
  [Algebra R S] [Algebra R B] [Algebra S C] [Algebra R C] [IsScalarTower R S C]
  {D : DGAlgebra R} {E : DGAlgebra S}
  (M : DeRhamAlgebraModel R B D) (N : DeRhamAlgebraModel S C E) (f : B →ₐ[R] C)

-- In degree zero, including for nonsurjective coefficient maps, constants go to their images.
example (b : B) : (ordinary_deRham_coefficient_map R S B C D E M N f).map.f 0
    (generator M 0 (fun _ ↦ b)) = generator N 0 (fun _ ↦ f b) :=
  (ordinary_deRham_coefficient_map R S B C D E M N f).generator 0 _

-- An identity coefficient map fixes every generator, in every nonnegative degree.
example (n : ℕ) (b : Fin (n + 1) → B) :
    (ordinary_deRham_coefficient_map R R B B D D M M (AlgHom.id R B)).map.f (n : ℤ)
      (generator M n b) = generator M n b :=
  (ordinary_deRham_coefficient_map R R B B D D M M (AlgHom.id R B)).generator n b

-- Extension by zero contributes no component below degree zero.
example (n : ℕ) (x : D.X.X (.negSucc n)) :
    (ordinary_deRham_coefficient_map R S B C D E M N f).map.f (.negSucc n) x = 0 := rfl

#print axioms ordinary_deRham_coefficient_map

#lint only unusedArguments in MathlibExt.AlgebraicGeometry.OrdinaryDeRhamCoefficientMap
