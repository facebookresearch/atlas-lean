/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.FairProportionExtinction

/-! # Tests for Fair Proportion rankings under extinctions

The three theorems on small trees. On the cherry (a root with two leaves), a strict ranking
is never reversed when no taxon dies out (`mem_or_mem_of_rank_reversed`), and every positive
vector is a vector of Fair Proportion indices (`exists_fairProportion_eq`). On the
caterpillars with two and three leaves, the extinction of the taxon with the smallest index
reverses the ranking of the others for some positive edge lengths
(`exists_caterpillar_rank_reversed`); with three leaves, that taxon has an index strictly below
every other.
-/

namespace DomainsTest.Biology.Phylogenetics.FairProportionExtinction

open WantedExt.Biology.PhylogeneticShapleyWanted
open Domains.Biology.Phylogenetics.FairProportionExtinction

/-- The cherry: the root `0` with the two leaves `1` and `2`. -/
private def cherry : Digraph (Fin 3) where
  Adj u v := u = 0 ∧ v ≠ 0

private instance : DecidableRel cherry.Adj := fun u v => by
  simp only [cherry]
  infer_instance

private theorem cherry_isRootedTree : cherry.IsRootedTree 0 := by
  rw [Digraph.isRootedTree_iff]
  refine ⟨fun u h => h.2 rfl, fun v hv => ⟨0, ⟨rfl, hv⟩, fun u hu => hu.1⟩, fun v => ?_⟩
  by_cases hv : v = 0
  · rw [hv]
  · exact Relation.ReflTransGen.single ⟨rfl, hv⟩

private theorem mem_leaves_cherry {v : Fin 3} : v ∈ cherry.leaves ↔ v ≠ 0 := by
  rw [Digraph.mem_leaves]
  constructor
  · intro h hv
    exact h 1 ⟨hv, by decide⟩
  · intro hv w hw
    exact hv hw.1

/-- The taxa: the leaves of the cherry. -/
private abbrev Taxon := ↥cherry.leaves

private def leaf1 : Taxon := ⟨1, mem_leaves_cherry.2 (by decide)⟩

private def leaf2 : Taxon := ⟨2, mem_leaves_cherry.2 (by decide)⟩

/-- On the cherry, a strict ranking is not reversed when no taxon dies out. -/
example (length : Fin 3 → Fin 3 → ℝ)
    (hstrict : Function.Injective (fairProportion cherry (fun x : Taxon => x.val) length)) :
    ¬ ∀ y z : {x : Taxon // x ∉ (∅ : Finset Taxon)},
      fairProportion cherry (fun x : Taxon => x.val) length y.1 <
          fairProportion cherry (fun x : Taxon => x.val) length z.1 ↔
        fairProportion cherry (fun x : {x : Taxon // x ∉ (∅ : Finset Taxon)} => x.1.val)
            length z <
          fairProportion cherry (fun x : {x : Taxon // x ∉ (∅ : Finset Taxon)} => x.1.val)
            length y := by
  intro hrev
  have h := mem_or_mem_of_rank_reversed cherry 0 cherry_isRootedTree (Equiv.refl Taxon) length
    (a := leaf1) (b := leaf2) (by decide) (p := 0) ⟨rfl, by decide⟩ ⟨rfl, by decide⟩ ∅
    hstrict hrev
  simp at h

/-- On the cherry, every positive vector is a vector of Fair Proportion indices. -/
example (θ : Taxon → ℝ) (hθ : ∀ x, 0 < θ x) :
    ∃ length : Fin 3 → Fin 3 → ℝ, (∀ u w, cherry.Adj u w → 0 < length u w) ∧
      ∀ x, fairProportion cherry (fun x : Taxon => x.val) length x = θ x :=
  exists_fairProportion_eq cherry 0 cherry_isRootedTree
    (fun h => mem_leaves_cherry.1 h rfl) (Equiv.refl Taxon) θ hθ

/-- The caterpillar with two leaves (the cherry on `Fin 3`, rooted at `0`). -/
example : ∃ length : Fin (2 * 2 - 1) → Fin (2 * 2 - 1) → ℝ,
    (∀ u w, (Digraph.caterpillar 2).Adj u w → 0 < length u w) ∧
    Function.Injective (fairProportion (Digraph.caterpillar 2)
      (fun x : ↥(Digraph.caterpillar 2).leaves => x.val) length) ∧
    ∃ x₀ : ↥(Digraph.caterpillar 2).leaves,
      (∀ x, fairProportion (Digraph.caterpillar 2)
          (fun x : ↥(Digraph.caterpillar 2).leaves => x.val) length x₀ ≤
        fairProportion (Digraph.caterpillar 2)
          (fun x : ↥(Digraph.caterpillar 2).leaves => x.val) length x) ∧
      ∀ y z : {x // x ≠ x₀},
        fairProportion (Digraph.caterpillar 2)
            (fun x : ↥(Digraph.caterpillar 2).leaves => x.val) length y.1 <
          fairProportion (Digraph.caterpillar 2)
            (fun x : ↥(Digraph.caterpillar 2).leaves => x.val) length z.1 ↔
        fairProportion (Digraph.caterpillar 2)
            (fun x : {x // x ≠ x₀} => x.1.val) length z <
          fairProportion (Digraph.caterpillar 2)
            (fun x : {x // x ≠ x₀} => x.1.val) length y :=
  exists_caterpillar_rank_reversed 2 le_rfl (Equiv.refl _)

/-- On the caterpillar with three leaves, the lengths of `exists_caterpillar_rank_reversed`
give the taxon that dies out an index strictly below every other. -/
example : ∃ length : Fin (2 * 3 - 1) → Fin (2 * 3 - 1) → ℝ,
    (∀ u w, (Digraph.caterpillar 3).Adj u w → 0 < length u w) ∧
    ∃ x₀ : ↥(Digraph.caterpillar 3).leaves, ∀ x, x ≠ x₀ →
      fairProportion (Digraph.caterpillar 3)
          (fun x : ↥(Digraph.caterpillar 3).leaves => x.val) length x₀ <
        fairProportion (Digraph.caterpillar 3)
          (fun x : ↥(Digraph.caterpillar 3).leaves => x.val) length x := by
  obtain ⟨length, hpos, hinj, x₀, hmin, -⟩ :=
    exists_caterpillar_rank_reversed 3 (by norm_num) (Equiv.refl _)
  exact ⟨length, hpos, x₀, fun x hx => lt_of_le_of_ne (hmin x) fun h => hx (hinj h).symm⟩

end DomainsTest.Biology.Phylogenetics.FairProportionExtinction
