/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FivePrimitiveGaussianPythagoreanTriplesAndTheirUnitFibers

open MetaMathlibExt

example : (⟨1,1⟩ : GaussianInt) ^ 4 ∣ (⟨16,4⟩ : GaussianInt) :=
  (five_primitive_gaussian_pythagorean_triples_and_their_unit_fibers 4).2.2.2.2.1.1
