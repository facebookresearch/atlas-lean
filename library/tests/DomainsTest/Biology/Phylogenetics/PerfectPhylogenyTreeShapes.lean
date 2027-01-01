/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.PerfectPhylogenyTreeShapes
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

@[expose] public section

open Biology.Phylogenetics.PerfectPhylogeny

-- Splitting four leaves as 1+3 or 2+2 yields two unranked shapes.
example : (allShapes false 3).card = 2 := by
  have h₀ : (allShapes false 0).card = 1 := by rw [allShapes, Finset.card_singleton]
  have h₁ : (allShapes false 1).card = 1 := by decide +kernel
  have h₂ : (allShapes false 2).card = 1 := by decide +kernel
  rw [show 3 = 2 + 1 by decide, wedderburnEtherington, Fin.sum_univ_two]
  norm_num [h₀, h₁, h₂]

-- The interleavings for two size-three subtrees give three ranked root shapes, not six.
example : (compatibleShapes true (.fork (.leaf 3) (.leaf 3))).card = 3 := by
  have h := ranked_fork (.leaf 3) (.leaf 3) (le_refl _)
  have h₃ : (compatibleShapes true (.leaf 3)).card = 1 := by decide +kernel
  simpa [Phylogeny.weight, h₃] using h

-- Unequal-size root children may be presented in the opposite order.
example : compatibleShapes false (.fork (.leaf 2) (.leaf 1)) =
    compatibleShapes false (.fork (.leaf 1) (.leaf 2)) := rfl

-- Distinct cherry splits of four have disjoint sets of compatible shapes.
example : Disjoint (compatibleShapes false (.fork (.leaf 1) (.leaf 3)))
    (compatibleShapes false (.fork (.leaf 2) (.leaf 2))) := by
  change Disjoint (rootShapes false 0 2 _ _) (rootShapes false 1 1 _ _)
  exact disjoint_rootShapes (by decide)

-- Rank erasure detects a proper cherry collapse, as well as a mismatched sample size.
example : let t := Shape.root 0 ∅ .tip .tip
    t ∈ compatibleShapes true (.leaf 2) ∧ t ∉ compatibleShapes true (.leaf 3) := by
  intro t
  have ht : t ∈ allShapes true 1 := by
    rw [show 1 = 0 + 1 by decide, allShapes]
    apply Finset.mem_biUnion.mpr
    refine ⟨0, Finset.mem_univ _, ?_⟩
    change t ∈ (({∅} : Finset (Finset ℕ)) ×ˢ
      sortedPairs (allShapes true 0) (allShapes true 0)).map (pack 0)
    apply Finset.mem_map.mpr
    refine ⟨(∅, Shape.tip, Shape.tip), Finset.mem_product.mpr ⟨by simp, ?_⟩, rfl⟩
    have htip : Shape.tip ∈ allShapes true 0 := by rw [allShapes]; simp
    exact Finset.mem_union_left _ <| Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨htip, htip⟩, le_rfl⟩
  rw [mem_compatibleShapes_iff_refines ht, mem_compatibleShapes_iff_refines ht]
  change Phylogeny.leaf 2 ∈ (Phylogeny.fork (.leaf 1) (.leaf 1)).coarsenings ∧
    Phylogeny.leaf 3 ∉ (Phylogeny.fork (.leaf 1) (.leaf 1)).coarsenings
  decide

-- Regardless of the ranking, a balanced four-tip topology cannot collapse to a 1+3 split.
example {r t} (ht : t ∈ allShapes r 3)
    (he : t.eraseRanks = .fork (.fork (.leaf 1) (.leaf 1)) (.fork (.leaf 1) (.leaf 1))) :
    t ∈ compatibleShapes r (.fork (.leaf 2) (.leaf 2)) ∧
    t ∉ compatibleShapes r (.fork (.leaf 1) (.leaf 3)) := by
  rw [mem_compatibleShapes_iff_refines ht, mem_compatibleShapes_iff_refines ht, he]
  change _ ∈ Phylogeny.coarsenings _ ∧ _ ∉ Phylogeny.coarsenings _
  decide

-- The nine ordered cross-pairs lose exactly one pair when only two elements overlap.
example : (sortedPairs ({0, 1, 2} : Finset ℕ) {0, 1, 3}).card = 8 := by decide

-- Whole cherry collapse, sibling exchange, and an incompatible split.
example : let p := Phylogeny.fork (.fork (.leaf 1) (.leaf 2)) (.leaf 2)
    Phylogeny.fork (.leaf 2) (.leaf 3) ∈ p.coarsenings ∧
    Phylogeny.fork (.leaf 1) (.leaf 4) ∉ p.coarsenings := by decide
