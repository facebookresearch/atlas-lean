/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.AlgebraicGeometry.OrdinaryConstantModuleSource
import MathlibExt.AlgebraicGeometry.OrdinaryConstantRingNormalization
import MathlibExt.AlgebraicGeometry.OrdinaryConstantCoefficient
import Mathlib.Tactic.Linter.Lint

open MathlibExt.AlgebraicGeometry.OrdinaryConstantCoefficientModels
open MathlibExt.AlgebraicGeometry.OrdinarySchemeModuleFamilies
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle

-- The constant-ring normalization and the module comparison together remove both witness inputs.
example (A : OrdinaryAlgebras) (N : ShuffleAlgebraFunctor ℤ) :
    letI := moduleDG A
    (ordinary_constant_module_source A N
      (ordinary_constant_ring_source A N)).functor.IsQuasiEquivalence :=
  ordinary_constant_module_quasi_equivalence A N _ (ordinary_constant_module_source A N _)

#print axioms ordinary_constant_module_source

#lint only unusedArguments in MathlibExt.AlgebraicGeometry.OrdinaryConstantModuleSource
