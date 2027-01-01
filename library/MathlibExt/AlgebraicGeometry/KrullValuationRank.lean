/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# The subgroup of the value group attached to an ideal of a valuation ring

Let `v` be an additive valuation of a field `K` with values in `Γ ∪ {∞}`, for a totally ordered
abelian group `Γ`, and let `p` be an ideal of a valuation subring `A` of `K`.

* `idealValues v p` is the set `v(p \ {0}) ⊆ Γ` of the values of the nonzero elements of `p`.
* `convexSubgroupOfPrime v p` is the set of the `γ ∈ Γ` for which neither `γ` nor `-γ` is such a
  value. If `v` takes every value in `Γ`, `A` is the valuation ring of `v` and `p` is prime, it is
  the convex subgroup `Δ_p` of the value group that corresponds to `p`.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.KrullValuationRank

variable {K : Type*} [Field K] {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- The set `v(p \ {0}) ⊆ Γ` of the values of the nonzero elements of an ideal `p` of a valuation
subring `A` of `K`. -/
def idealValues (v : AddValuation K (WithTop Γ)) {A : ValuationSubring K} (p : Ideal A) : Set Γ :=
  {γ : Γ | ∃ x : A, x ∈ p ∧ (x : K) ≠ 0 ∧ v (x : K) = (γ : WithTop Γ)}

/-- The set of the `γ ∈ Γ` for which neither `γ` nor `-γ` is the value of a nonzero element of the
ideal `p`. If `v` takes every value in `Γ`, `A` is the valuation ring of `v` and `p` is prime, this
is the convex subgroup `Δ_p` of `Γ` that corresponds to `p`. -/
def convexSubgroupOfPrime (v : AddValuation K (WithTop Γ)) {A : ValuationSubring K}
    (p : Ideal A) : Set Γ :=
  {γ : Γ | γ ∉ idealValues v p ∧ -γ ∉ idealValues v p}

end MathlibExt.AlgebraicGeometry.KrullValuationRank
