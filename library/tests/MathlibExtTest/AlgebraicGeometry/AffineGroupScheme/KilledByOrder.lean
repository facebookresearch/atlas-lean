/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.AffineGroupScheme.KilledByOrder

/-! Tests for `A finite commutative group scheme over a field is killed by its order`.

The identity point of `G` is killed by the order, which is the form the proof goes through, and so
is every point of the group scheme over any scheme over `Spec k`, including points of `G` itself.
-/

open CategoryTheory AlgebraicGeometry Opposite MathlibExt
open scoped CategoryTheory.MonObj

universe u

namespace MathlibExtTest.AlgebraicGeometry.AffineGroupScheme.KilledByOrder

open FiniteLocallyFreeCommAffineGroupSchemeCat

variable {k : Type u} [Field k] (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of k))

-- The identity point of `G`, its universal point, is killed by the order of `G`.
example : (𝟙 G.obj.obj.X) ^ Module.finrank k (coordinateHopfAlgebra k G) = 1 :=
  pow_order_eq_one k G (𝟙 G.obj.obj.X)

-- So is the point of `G` through its identity section, the unit of the group of points.
example : (1 : G.obj.obj.X ⟶ G.obj.obj.X) ^ Module.finrank k (coordinateHopfAlgebra k G) = 1 :=
  pow_order_eq_one k G 1

-- Multiplying by the order twice still gives the unit: the order kills every power of a point.
example {T : Over (Spec ↧(CommRingCat.of k))} (x : T ⟶ G.obj.obj.X) (m : ℕ) :
    (x ^ m) ^ Module.finrank k (coordinateHopfAlgebra k G) = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, pow_order_eq_one k G x, one_pow]

end MathlibExtTest.AlgebraicGeometry.AffineGroupScheme.KilledByOrder
