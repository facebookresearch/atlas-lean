/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.OrbitSeries.GradedMatrixInvariants

open MathlibExt.OrbitSeries MvPolynomial
open MathlibExt.GroupTheory.InvariantRingPoincareSeriesKourovka12Problem36Wanted

variable {p n : ℕ} {G : Subgroup (GL (Fin n) (ZMod p))}

-- No hypothesis on the characteristic is needed for the right action.
example (g : G) (f : MvPolynomial (Fin n) (ZMod p)) : substBy g (substBy g⁻¹ f) = f := by
  rw [← substBy_mul, inv_mul_cancel, substBy_one]

-- The fixed-point construction works over ZMod p without a primality assumption.
example (G : Subgroup (GL (Fin n) (ZMod p))) :
    fixedRing G = FixedPoints.subalgebra (ZMod p) (MvPolynomial (Fin n) (ZMod p)) Gᵐᵒᵖ := rfl

-- Every homogeneous polynomial is invariant under the trivial subgroup.
example (m : ℕ) : invariantComponent (⊥ : Subgroup (GL (Fin n) (ZMod p))) m =
    homogeneousSubmodule (Fin n) (ZMod p) m := by
  ext f
  rw [mem_invariantComponent, mem_homogeneousSubmodule, mem_fixedRing]
  refine and_iff_left_of_imp fun _ g => ?_
  have e : g = 1 := Subtype.ext g.property
  rw [e, substBy_one]

-- The modular case requires no hypothesis about the order of the group.
example (G : Subgroup (GL (Fin 2) (ZMod 2))) : PoleBound (poincareSeries G) 2 :=
  invariant_poleBound G
