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
# Convex subsets and protected caps

Cap witnesses survive enlarging the ambient set and shrinking the protecting set.
-/

namespace MathlibExt.Combinatorics.ConvexPosition3D

open Set

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Protected cap of a given size.** The set $U$ contains a cap of size $n$ relative to $P$
if it contains an $n$-element set $S$ such that every $z\in S$ is outside the convex hull of
$P\cup(S\setminus\{z\})$. -/
@[expose] public def HasCap (U P : Set E) (n : ℕ) : Prop :=
  ∃ S : Finset E, (S : Set E) ⊆ U ∧ S.card = n ∧
    ∀ z ∈ S, z ∉ convexHull ℝ (P ∪ ((S : Set E) \ {z}))

/-- **Convex subset of a given size.** The set $U$ contains $n$ points in convex position if
it contains an $n$-element subset whose inclusion into the real vector space is convex independent.
-/
@[expose] public def HasConvex (U : Set E) (n : ℕ) : Prop :=
  ∃ S : Finset E, (S : Set E) ⊆ U ∧ S.card = n ∧ ConvexIndependent ℝ ((↑) : S → E)

/-- **Monotonicity of a protected cap.** Enlarging its ambient set and shrinking its protecting
set preserve the existence of a protected cap of a fixed size. -/
public theorem HasCap.mono {U U' P P' : Set E} {n : ℕ} (h : HasCap U P n) (hU : U ⊆ U')
    (hP : P' ⊆ P) : HasCap U' P' n := by
  obtain ⟨S, hs, hn, hc⟩ := h
  exact ⟨S, hs.trans hU, hn, fun z hz hbad ↦ hc z hz
    (convexHull_mono (union_subset_union_left _ hP) hbad)⟩

/-- **Monotonicity of convex subset existence.** If $U$ contains $n$ points in convex position,
so does any set containing $U$. -/
public theorem HasConvex.mono {U U' : Set E} {n : ℕ} (h : HasConvex U n) (hU : U ⊆ U') :
    HasConvex U' n := by
  obtain ⟨S, hs, hn, hc⟩ := h
  exact ⟨S, hs.trans hU, hn, hc⟩

end MathlibExt.Combinatorics.ConvexPosition3D
