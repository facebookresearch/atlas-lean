/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.BrauerFiniteFieldPair

/-!
# Unit transport for a finite extension

The finite field pair transports base units along the given embedding and intertwines the
Galois actions on the coefficient groups used for corestriction.
-/

open AlgebraicGeometry.BrauerCoefficients AlgebraicGeometry.BrauerCorestriction
open WantedExt.AlgebraicGeometry.BrauerInteroperabilityWanted

namespace MathlibExtTest.BrauerFiniteFieldPair

variable (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  (σ : L →ₐ[K] SeparableClosure K)

local notation "P" => source_finite_field_pair K L σ

example (a : Lˣ) :
    transportUnits K L σ P (Additive.ofMul (Units.map (algebraMap L (SeparableClosure L)) a)) =
      Additive.ofMul (Units.map σ a) := by
  apply Additive.toMul.injective
  exact Units.ext ((P).closure_base a)

example (g : Field.absoluteGaloisGroup L) (u : SepUnits L) :
    transportUnits K L σ P (unitAction L g u) =
      unitAction K ((P).galois g).val (transportUnits K L σ P u) := by
  apply Additive.toMul.injective
  exact Units.ext ((P).equivariant g u.toMul.val)

end MathlibExtTest.BrauerFiniteFieldPair
