/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
import MathlibExt.Algebra.Homology.CyclicModuleHomology

/-!
# Explicit boundaries represent zero in group cohomology

Let k be a commutative ring, G any group, and A a k-linear representation in universe u. In the
nonnegative inhomogeneous cochain complex K, a cocycle z in degree n+1 with included cochain
equal to K.d_{n,n+1}(b) has zero cohomology class.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory

namespace groupCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G]

/-- Let k be a commutative ring, G a group, A a k-linear representation in universe u, and K its
inhomogeneous cochain complex. For n≥0, z∈Z^{n+1}(G,A), and b∈K^n, if the cocycle inclusion
satisfies i_{n+1}(z)=K.d_{n,n+1}(b), then its class π_{n+1}(z) in H^{n+1}(G,A) equals zero.
This is a corollary of `HomologicalComplex.moduleCat_homologyπ_eq_iff`, for z and the zero
cocycle. -/
theorem π_eq_zero_of_boundary_succ
    (A : Rep k G) (n : ℕ) (z : cocycles A (n + 1))
    (b : (inhomogeneousCochains A).X n)
    (hboundary : ((inhomogeneousCochains A).iCycles (n + 1)).hom z =
      ((inhomogeneousCochains A).d n (n + 1)).hom b) :
    π A (n + 1) z = 0 := by
  let K := inhomogeneousCochains A
  have h : K.homologyπ (n + 1) z = K.homologyπ (n + 1) 0 :=
    (K.moduleCat_homologyπ_eq_iff (CochainComplex.prev_nat_succ n) z 0).2
      ⟨b, by rw [map_zero, sub_zero]; exact hboundary.symm⟩
  exact h.trans (map_zero _)

end groupCohomology
