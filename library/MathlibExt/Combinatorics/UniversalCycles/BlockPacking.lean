/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.PairedPacking
import MathlibExt.Combinatorics.UniversalCycles.LinkCapacity
import Mathlib.Data.Fintype.EquivFin

/-!
# Applying paired path packing on a block at its own scale
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Injective transport of a paired path partition.** An injection on vertices sends
both orientations of a paired partition of $H$ to a paired partition of its image. It
preserves the common row indexing and the exchange of halves.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: tight paths as links;
injective transport)][glockJoosKuhnOsthus2020]. -/
public theorem paired_partition_image {V W : Type*} [DecidableEq V] [DecidableEq W] {r : ℕ}
    {H : Finset (Finset V)} (hp : HasPairedPathPartition r H) (g : V ↪ W) :
    HasPairedPathPartition r (H.image (Finset.image g)) := by
  classical
  obtain ⟨C, swap, part⟩ := hp
  let push (w : Bool → (Fin (r + (r + 1) - 1) ↪ V)) (z : Bool) := (w z).trans g
  refine ⟨C.image push, ?_, fun z ↦ ⟨?_, ?_⟩⟩
  · intro w hw j
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    exact congrArg g (swap v hv j)
  · intro f hf w hw ne
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
    change Disjoint (pathCopy r (r + 1) ((i z).trans g)) (pathCopy r (r + 1) ((j z).trans g))
    rw [path_copy_image, path_copy_image]
    apply Finset.disjoint_left.mpr
    intro e he hh
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨t, ht, eq⟩ := Finset.mem_image.mp hh
    exact Finset.disjoint_left.mp ((part z).1 hi hj (fun h ↦ ne (congrArg push h))) hs
      (Finset.image_injective g.injective eq ▸ ht)
  · rw [Finset.image_biUnion, ← (part z).2, Finset.biUnion_image]
    exact Finset.biUnion_congr rfl (fun w _ ↦ path_copy_image (w z) g)

end MathlibExt.Combinatorics.UniversalCycles
