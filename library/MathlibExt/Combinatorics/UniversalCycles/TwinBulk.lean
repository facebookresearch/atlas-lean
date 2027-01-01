/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.TwinLift
public import MathlibExt.Combinatorics.UniversalCycles.BlockPacking
import MathlibExt.Combinatorics.UniversalCycles.LinkCapacity
import Mathlib.Data.Fintype.EquivFin

/-!
# Approximately exhausting the common links of disjoint exterior pairs
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Pairing a finite exterior set.** A finite exterior vertex set $X$ admits an injection
of $\lfloor|X|/2\rfloor$ pairs into $X$ with all $2\lfloor|X|/2\rfloor$ labels distinct.
Exactly $|X|\bmod 2$ vertices are missed, so none are missed when the size is even.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: link decompositions;
pairing indices)][glockJoosKuhnOsthus2020]. -/
public theorem pair_exterior_vertices {V : Type*} [DecidableEq V] (X : Finset V) :
    ∃ x : Fin (X.card / 2) × Bool ↪ V, Finset.univ.image x ⊆ X ∧
      (X \ Finset.univ.image x).card = X.card % 2 := by
  classical
  obtain ⟨S, sub, size⟩ := Finset.exists_subset_card_eq (s := X) (Nat.div_mul_le_self X.card 2)
  let eq : Fin (X.card / 2) × Bool ≃ ↥S := Fintype.equivOfCardEq (by simp [size])
  let x := eq.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))
  have image : Finset.univ.image x = S := by
    ext v
    exact ⟨fun h ↦ by obtain ⟨i, _, he⟩ := Finset.mem_image.mp h; exact he ▸ (eq i).property,
      fun h ↦ Finset.mem_image.mpr ⟨eq.symm ⟨v, h⟩, Finset.mem_univ _,
        congrArg Subtype.val (eq.apply_symm_apply _)⟩⟩
  refine ⟨x, image.symm ▸ sub, ?_⟩; rw [image, Finset.card_sdiff_of_subset sub, size]; omega

end MathlibExt.Combinatorics.UniversalCycles
