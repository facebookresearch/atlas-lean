/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Independent
public import Mathlib.Basic.Real.Basic

/-!
# Gluing caps in convex position

If the protecting set for each cap contains every other cap, their union is in convex position.
-/

namespace MathlibExt.Combinatorics.ConvexPosition3D

open Set

/-- **Union of mutually protected caps.** In a real vector space let $K_i$ and $P_i$ be sets
such that each point $x$ of $K_i$ is outside the convex hull of $P_i\cup(K_i\setminus\{x\})$.
If $K_j\subseteq P_i$ whenever $j\ne i$, then the union of the sets $K_i$ is in convex position.
-/
public theorem convexIndependent_iUnion_of_caps {I E : Type*} [AddCommGroup E] [Module ℝ E]
    (K P : I → Set E) (hcaps : ∀ i, ∀ x ∈ K i, x ∉ convexHull ℝ (P i ∪ (K i \ {x})))
    (hsub : ∀ i j, i ≠ j → K j ⊆ P i) : ConvexIndependent ℝ ((↑) : (⋃ i, K i) → E) := by
  apply convexIndependent_set_iff_notMem_convexHull_sdiff.mpr
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  intro h
  apply hcaps i x hi
  refine convexHull_mono ?_ h
  rintro y ⟨hy, hyx⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp hy
  by_cases he : i = j
  · exact Or.inr ⟨he.symm ▸ hj, hyx⟩
  · exact Or.inl (hsub i j he hj)

end MathlibExt.Combinatorics.ConvexPosition3D
