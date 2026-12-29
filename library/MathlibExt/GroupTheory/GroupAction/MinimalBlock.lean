/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.GroupTheory.GroupAction.SubMulAction.OfStabilizer
import Mathlib.Data.Set.Functor
import Mathlib.GroupTheory.GroupAction.Pointwise
import Mathlib.GroupTheory.GroupAction.Transitive

/-!
# Minimal blocks and their stabilizers

In a transitive group action, a block with at least two points is minimal among such blocks
under inclusion if and only if its setwise stabilizer acts primitively on it.
-/

open scoped Pointwise

namespace MulAction

/-- **Primitivity on a minimal block.** Let a group $G$ act transitively on a set $X$.
A block is a subset whose distinct translates are disjoint. Let $B$ be a block with at least
two points, possibly $B = X$, and let $H = \{g \in G : gB = B\}$ be its setwise stabilizer.

The action of $H$ on $B$ is primitive if and only if every $G$-block properly contained in $B$
has at most one point. Here primitive means that $H$ acts transitively on $B$ and its only
blocks in $B$ are the empty set, singletons and $B$ itself.

Source: J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163,
Springer, 1996, ISBN 978-0-387-94599-6. -/
public theorem IsBlock.isPreprimitive_stabilizer_iff_minimal
    {G X : Type*} [Group G] [MulAction G X] [IsPretransitive G X]
    {B : Set X} (hB : IsBlock G B) (hnt : B.Nontrivial) :
    IsPreprimitive (stabilizer G B) B ↔ ∀ C : Set X, IsBlock G C → C ⊂ B → C.Subsingleton := by
  let ι : B →ₑ[(stabilizer G B).subtype] X := ⟨Subtype.val, fun _ _ ↦ rfl⟩
  constructor
  · intro hprim C hC hCB
    have hr : Set.range ι = B := Subtype.range_val
    have hproper : ι ⁻¹' C ≠ Set.univ := by
      rw [Ne, Set.preimage_eq_univ_iff, hr]
      exact hCB.2
    have hs := ((hC.preimage ι).subsingleton_or_eq_univ.resolve_right hproper).image ι
    rwa [Set.image_preimage_eq_of_subset (by rw [hr]; exact hCB.1)] at hs
  · intro hmin
    have ht : IsPretransitive (stabilizer G B) B := by
      obtain ⟨x, hx⟩ := hnt.nonempty
      rw [isPretransitive_iff_base (⟨x, hx⟩ : B)]
      intro y
      have hy : y.val ∈ orbit (stabilizer G B) x := (hB.orbit_stabilizer_eq hx).symm ▸ y.property
      obtain ⟨g, hg⟩ := hy
      exact ⟨g, Subtype.ext hg⟩
    refine { ht with isTrivialBlock_of_isBlock := ?_ }
    intro C hC
    have him : IsBlock G (Subtype.val '' C : Set X) := by
      rw [isBlock_iff_smul_eq_of_mem]
      rintro g _ ⟨x, hx, rfl⟩ hg
      -- A translate meeting the image of C must preserve the enclosing block B.
      let k : stabilizer G B := ⟨g, hB.smul_eq_of_mem x.property (Set.image_val_subset hg)⟩
      have hk : k • x ∈ C := Set.mem_of_mem_image_val hg
      exact (image_smul_setₛₗ ι k C).symm.trans (congrArg (Set.image ι) (hC.smul_eq_of_mem hx hk))
    by_cases he : Subtype.val '' C = B
    · exact Or.inr (Set.eq_univ_of_image_val_eq he)
    · have hsub := Set.ssubset_iff_subset_ne.mpr ⟨Set.image_val_subset, he⟩
      exact Or.inl (Set.subsingleton_of_image Subtype.val_injective C (hmin _ him hsub))

end MulAction
