/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Origin-symmetric sets
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic

@[expose] public section

/-!
A set is origin-symmetric (centrally symmetric about the origin) when it is invariant
under negation. This is the symmetry hypothesis of the symmetric Mahler conjecture and of
related problems on polar bodies of convex bodies.

The predicate is stated pointwise, `∀ x, x ∈ K ↔ -x ∈ K`;
`MetaMathlibExt.isOriginSymmetric_iff_neg_eq` relates it to Mathlib's pointwise
negation `-K = K`.
-/

open scoped Pointwise

namespace MetaMathlibExt

variable {E : Type*}

/-- A set `K` is origin-symmetric when `x ∈ K ↔ -x ∈ K` for every `x`. -/
def IsOriginSymmetric [Neg E] (K : Set E) : Prop :=
  ∀ x, x ∈ K ↔ -x ∈ K

theorem isOriginSymmetric_iff [Neg E] {K : Set E} :
    IsOriginSymmetric K ↔ ∀ x, x ∈ K ↔ -x ∈ K :=
  Iff.rfl

theorem IsOriginSymmetric.neg_mem_iff [Neg E] {K : Set E} (h : IsOriginSymmetric K)
    {x : E} : -x ∈ K ↔ x ∈ K :=
  (h x).symm

/-- In a type with a negation, origin symmetry is invariance under pointwise negation. -/
theorem isOriginSymmetric_iff_neg_eq [Neg E] {K : Set E} :
    IsOriginSymmetric K ↔ -K = K := by
  simp only [IsOriginSymmetric, Set.ext_iff, Set.mem_neg]
  exact forall_congr' fun _ => Iff.comm

end MetaMathlibExt
