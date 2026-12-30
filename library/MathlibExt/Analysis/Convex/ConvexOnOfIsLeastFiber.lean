/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic

/-!
# Convexity of lower envelopes of convex sets

Let `K ⊆ E × ℝ × ℝ`, `p ∈ E` and `D ⊆ ℝ` convex, and suppose the slice
`{(x, η) | (p, x, η) ∈ K}` of `K` over `p` is convex. If for every `x ∈ D` the fibre
`{η | (p, x, η) ∈ K}` has a least element `F x`, then `F` is convex on `D`: the lower boundary of a
convex set is the graph of a convex function. No structure on `E` is needed. The case where `E` is
a real vector space and `K` itself is convex is a special case, since every slice of a convex set
is convex.

## Main results

* `Convex.convexOn_of_isLeast`
-/

@[expose] public section

open Set

namespace Convex

/-- If `D` is convex, the slice `{(x, η) | (p, x, η) ∈ K}` of `K` over `p` is convex, and `F x` is
the least `η` with `(p, x, η) ∈ K` for every `x ∈ D`, then `F` is convex on `D`. The case where `K`
itself is convex (in a real vector space `E`) is a special case, since every slice of a convex set
is convex. -/
theorem convexOn_of_isLeast
    {E : Type*}
    (K : Set (E × ℝ × ℝ)) (p : E) (D : Set ℝ) (F : ℝ → ℝ)
    (hK : Convex ℝ {q : ℝ × ℝ | (p, q.1, q.2) ∈ K})
    (hD : Convex ℝ D)
    (hF : ∀ x ∈ D, IsLeast {η : ℝ | (p, x, η) ∈ K} (F x)) :
    ConvexOn ℝ D F := by
  refine ⟨hD, ?_⟩
  intro x hx y hy a b ha hb hab
  have hxK : (x, F x) ∈ {q : ℝ × ℝ | (p, q.1, q.2) ∈ K} := (hF x hx).1
  have hyK : (y, F y) ∈ {q : ℝ × ℝ | (p, q.1, q.2) ∈ K} := (hF y hy).1
  exact (hF (a • x + b • y) (hD hx hy ha hb hab)).2 (hK hxK hyK ha hb hab)

end Convex
