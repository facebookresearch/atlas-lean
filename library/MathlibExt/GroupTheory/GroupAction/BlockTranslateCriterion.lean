/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.GroupAction.Blocks

/-!
# Translate criterion for a block of imprimitivity

Let a group `G` act transitively on a set `X` and let `B ⊆ X` be nonempty. Then `B` is a part of
some `G`-invariant partition of `X` if and only if every `g ∈ G` satisfies `g B = B` or
`g B ∩ B = ∅`.

A part `B` of an invariant partition has `g B` again a part, so `g B` equals `B` or is disjoint
from it. Conversely, under the translate condition `B` is a block in Mathlib's sense
(`MulAction.isBlock_iff_smul_eq_or_disjoint`) and its translates form a partition
(`MulAction.IsBlock.isBlockSystem`), which is invariant and contains `B`.

## Main results

* `MulAction.exists_invariant_partition_mem_iff`

## References

* P. J. Cameron, *Notes on finite group theory*, October 2013, §2.1.2, Proposition 2.1.2 and its
  proof, p. 43, https://webspace.maths.qmul.ac.uk/p.j.cameron/notes/gt.pdf.
-/

@[expose] public section

open scoped Pointwise

namespace MulAction

/-- **Translate criterion for a block of imprimitivity.** Let a group `G` act transitively on a
set `X`, and let `B` be a nonempty subset of `X`. Then `B` is a part of some `G`-invariant
partition `P` of `X` (a partition such that `A ∈ P ↔ g • A ∈ P` for all `g` and `A`) if and only
if each `g ∈ G` satisfies `g • B = B` or `g • B ∩ B = ∅`.

Source: P. J. Cameron, *Notes on finite group theory*, October 2013, §2.1.2, Proposition 2.1.2 and
its proof, p. 43, https://webspace.maths.qmul.ac.uk/p.j.cameron/notes/gt.pdf; the proof is derived
here from Mathlib's block systems. -/
theorem exists_invariant_partition_mem_iff {G X : Type*} [Group G] [MulAction G X]
    [IsPretransitive G X] {B : Set X} (hB : B.Nonempty) :
    (∃ P : Set (Set X), Setoid.IsPartition P ∧ (∀ (g : G) (A : Set X), A ∈ P ↔ g • A ∈ P) ∧
        B ∈ P) ↔
      ∀ g : G, g • B = B ∨ Disjoint (g • B) B := by
  constructor
  · rintro ⟨P, hP, hinv, hBP⟩ g
    have hgB : g • B ∈ P := (hinv g B).mp hBP
    by_cases h : g • B = B
    · exact Or.inl h
    · exact Or.inr (hP.pairwiseDisjoint hgB hBP h)
  · intro h
    have hblock : IsBlock G B := isBlock_iff_smul_eq_or_disjoint.mpr h
    refine ⟨Set.range fun g : G => g • B, (hblock.isBlockSystem hB).1, fun g A => ?_,
      ⟨1, one_smul G B⟩⟩
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨g * k, (smul_smul g k B).symm⟩
    · rintro ⟨k, hk⟩
      refine ⟨g⁻¹ * k, ?_⟩
      have hk' : k • B = g • A := hk
      change (g⁻¹ * k) • B = A
      rw [← smul_smul, hk', inv_smul_smul]

end MulAction
