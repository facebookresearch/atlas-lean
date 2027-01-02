/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.DenseFractionalGrid
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
public import MathlibExt.Combinatorics.UniversalCycles.BlockPacking

/-!
# Paired link tiles in the spread fractional decomposition
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Applying a grid tiling rule in product coordinates.** For any $r,a$, a tiling
rule for $r$ distinct colors with classes of size $a$ holds on the entire family of
transversals of the coordinate alphabet $[r]\times[a]$.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: grid partitions;
coordinate transport)][glockJoosKuhnOsthus2020]. -/
public theorem coordinate_grid_rule (r a : ℕ) (P : Finset (Finset (Fin r × Fin a)) → Prop)
    (rule : GridPackingRule (Fin r) r a P) :
    P (Finset.univ.image (gridPoint (Function.Embedding.refl (Fin r × Fin a)))) := by
  classical
  let W := Fin r × Fin a
  let A := (Finset.univ : Finset W).powersetCard r
  let G := A.filter fun e ↦ e.image Prod.fst = Finset.univ
  have part : P G := rule.2.2 Prod.fst
    Finset.univ (by simp) (fun i _ ↦ by
      have eq : (Finset.univ.filter fun v : W ↦ v.1 = i) =
          ({i} : Finset (Fin r)) ×ˢ Finset.univ := by
        ext v; exact ⟨fun h ↦ Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr
          (Finset.mem_filter.mp h).2,Finset.mem_univ _⟩, fun h ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _,Finset.mem_singleton.mp (Finset.mem_product.mp h).1⟩⟩
      rw [eq, Finset.card_product]; simp)
  let trans := gridPoint (Function.Embedding.refl W)
  have chart : G = Finset.univ.image trans := by
    ext e; constructor
    · intro he; obtain ⟨inside, full⟩ := Finset.mem_filter.mp he
      have rank := (Finset.mem_powersetCard.mp inside).2
      have available (i : Fin r) : ∃ z : Fin a, (i,z) ∈ e := by
        obtain ⟨⟨j,z⟩,h,eq⟩ := Finset.mem_image.mp (full.symm ▸ Finset.mem_univ i)
        exact ⟨z, (show j = i from eq) ▸ h⟩
      choose u good using available
      refine Finset.mem_image.mpr ⟨u, Finset.mem_univ _, ?_⟩
      apply Finset.eq_of_subset_of_card_le
      · intro v hv; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv; exact good i
      · dsimp only [trans, gridPoint]; rw [rank, Finset.card_image_of_injective _ (fun i j eq ↦ by
          have h := congrArg Prod.fst eq; exact h)]; simp
    · intro he; obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp he
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,?_⟩,?_⟩
      · dsimp only [trans, gridPoint]; rw [Finset.card_image_of_injective _ (fun i j eq ↦ by
          have h := congrArg Prod.fst eq; exact h)]; simp
      · dsimp only [trans, gridPoint]; rw [Finset.image_image]; exact Finset.image_id
  exact chart ▸ part

/-- **Mapping a coordinate grid.** For any embedding of $r$ classes of width $a$,
mapping the base transversal family edge by edge gives exactly the grid on its image.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: grid partitions; transport
of coordinates)][glockJoosKuhnOsthus2020]. -/
public theorem embedded_grid_image {V : Type*} [DecidableEq V] {r a : ℕ} (g : Fin r × Fin a ↪ V) :
    (Finset.univ.image (gridPoint (Function.Embedding.refl (Fin r × Fin a)))).image
      (Finset.image g) = Finset.univ.image (gridPoint g) := by
  rw [Finset.image_image]; apply Finset.image_congr; intro u _
  change (gridPoint (Function.Embedding.refl _) u).image g = gridPoint g u
  dsimp only [gridPoint]; rw [Finset.image_image]; rfl

/-- **A labeled grid supports the paired tiling rule.** For $r>0$ inject $r$ labeled
classes of size $r+1$ into any alphabet. Their transversal edges have a paired tight-path
partition, with no extra edges contributed by unused letters of the ambient alphabet.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: link paths; labeled grid
transport)][glockJoosKuhnOsthus2020]. -/
public theorem paired_on_embedded_grid {V : Type*} [DecidableEq V] {r : ℕ} (hr : 0 < r)
    (g : Fin r × Fin (r + 1) ↪ V) : HasPairedPathPartition r (Finset.univ.image (gridPoint g)) := by
  let inst : NeZero r := ⟨hr.ne'⟩
  exact embedded_grid_image g ▸ paired_partition_image
    (coordinate_grid_rule r (r+1) _ (paired_path_grid_rule (Fin r) r)) g

end MathlibExt.Combinatorics.UniversalCycles
