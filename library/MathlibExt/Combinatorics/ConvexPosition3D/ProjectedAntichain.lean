/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Between
public import Mathlib.Basic.Real.Basic
import MathlibExt.Combinatorics.ConvexPosition3D.SecantOrder
import MathlibExt.Combinatorics.ConvexPosition3D.SeparatedHullOrder
import MathlibExt.Combinatorics.ConvexPosition3D.SeparatingOrders

/-!
# A large set with all projected secants missing one convex set

An injective projection separated from its convex obstacle gives a partial order. Dilworth's
bound for a family of orders makes one projection work simultaneously for many points.
-/

namespace MathlibExt.Combinatorics.ConvexPosition3D

open Set
open scoped Affine

/-- **One projection avoids all secants of a large subset.** Let $I,A$ be finite sets and
$p_i:A\to E$ injections into a real vector space. For each $i$, suppose $K_i\subseteq E$ is
convex and an affine functional is strictly below $b_i$ on $K_i$ and at least $b_i$ on $p_i(A)$.
Suppose every pair of distinct elements of $A$ has a projected line missing $K_i$ for some $i$.
If $|A|>k^{|I|}$, there is a subset of more than $k$ elements all of whose pairwise lines miss
$K_i$ in the same projection. -/
public theorem exists_large_secant_free_projection {A I E : Type*} [Fintype A] [Fintype I]
    [AddCommGroup E] [Module ℝ E] (p : I → A → E) (hi : ∀ i, Function.Injective (p i))
    (K : I → Set E) (hK : ∀ i, Convex ℝ (K i)) (f : I → E →ᵃ[ℝ] ℝ) (b : I → ℝ)
    (hlo : ∀ i z, z ∈ K i → f i z < b i) (hhi : ∀ i x, b i ≤ f i (p i x)) (k : ℕ)
    (hcard : k ^ Fintype.card I < Fintype.card A)
    (hpair : ∀ x y : A, x ≠ y → ∃ i, Disjoint (line[ℝ, p i x, p i y] : Set E) (K i)) :
    ∃ i, ∃ S : Finset A, k < S.card ∧ (S : Set A).Pairwise fun x y ↦
      Disjoint (line[ℝ, p i x, p i y] : Set E) (K i) := by
  let o (i : I) := separatedHullOrder (p i) (K i) (hi i) (f i) (b i) (hlo i) (hhi i)
  have avoid (i : I) {x y : A} (hne : x ≠ y) :
      Disjoint (line[ℝ, p i x, p i y] : Set E) (K i) ↔ ¬ ((o i).le x y ∨ (o i).le y x) := by
    have hseg : Disjoint (segment ℝ (p i x) (p i y)) (K i) := by
      apply Set.disjoint_left.mpr
      intro z hz hzk
      exact (hlo i z hzk).not_ge (((convex_Ici (𝕜 := ℝ) (b i)).affine_preimage (f i)).segment_subset
        (hhi i x) (hhi i y) hz)
    have eqv := line_meets_iff_comparable (hK i) ((hi i).ne hne) hseg
    constructor
    · intro hd hcomp
      obtain ⟨z, hz, hl⟩ := eqv.mpr hcomp
      exact Set.disjoint_left.mp hd hl hz
    · intro hcomp
      exact Set.disjoint_left.mpr fun z hl hz ↦ hcomp (eqv.mp ⟨z, hz, hl⟩)
  obtain ⟨i, S, hanti, hsize⟩ := exists_large_antichain_of_separating_orders o k hcard (by
    intro x y hne
    obtain ⟨i, hi⟩ := hpair x y hne
    exact ⟨i, not_or.mp ((avoid i hne).mp hi)⟩)
  refine ⟨i, S, hsize, ?_⟩
  intro x hx y hy hne
  exact (avoid i hne).mpr (not_or.mpr ⟨hanti hx hy hne, hanti hy hx hne.symm⟩)

end MathlibExt.Combinatorics.ConvexPosition3D
