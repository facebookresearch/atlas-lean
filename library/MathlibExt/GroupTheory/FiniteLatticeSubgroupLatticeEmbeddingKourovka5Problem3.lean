/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Order.Hom.Lattice
import Mathlib.Data.Finite.Perm
import MathlibExt.GroupTheory.Perm.SetoidLatticeHom
import MathlibExt.Order.PartitionLatticeEmbedding

/-!
# Every finite lattice embeds in the subgroup lattice of a finite group (Kourovka Problem 5.3)

This module proves `finiteLatticeEmbedsInSubgroupLattice_holds`: every finite lattice is
isomorphic to a sublattice of the subgroup lattice of a finite group, which settles Problem 5.3 of
the Kourovka Notebook (G. M. Bergman) positively.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 5.3 (G. M.
Bergman) (not read; unverified).
UnsolvedMath record UM-00700287 (`KOU-5.3`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

An embedding is an injective lattice homomorphism (preserving `⊔` and `⊓`, not necessarily the
bounds) into `Subgroup G`; this is the sublattice question, not the open Pálfy-Pudlák question about
intervals.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FiniteLatticeSubgroupLatticeEmbeddingKourovka5Problem3Wanted

/-- **Kourovka Problem 5.3 (G. M. Bergman).** The proposition that the subgroup lattices of finite
groups contain every finite lattice as a sublattice: for each finite lattice `L` there are a finite
group `G` and an injective map from `L` to the subgroups of `G` that preserves binary joins and
meets. The bottom and the top of `L` need not go to the trivial subgroup and to `G`.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 5.3 (G. M.
Bergman) (not read; unverified). -/
def finiteLatticeEmbedsInSubgroupLattice : Prop :=
  ∀ (L : Type) [Lattice L] [Finite L], ∃ (G : Type) (_ : Group G) (_ : Finite G)
    (f : LatticeHom L (Subgroup G)), Function.Injective f

/-- **Every finite lattice embeds in the subgroup lattice of a finite group.** For every finite
lattice `L` there are a finite group `G` and an injective map from `L` to the subgroups of `G` that
preserves binary joins and meets. This settles Problem 5.3 of the Kourovka Notebook (G. M. Bergman)
positively. It follows from the theorem of Pudlák and Tůma that every finite lattice embeds in the
partition lattice of a finite set.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 5.3 (G. M.
Bergman) (not read; unverified); resolution: P. Pudlák and J. Tůma, Every finite lattice can be
embedded in a finite partition lattice, Algebra Universalis 10 (1980), 74-95; the paper's title and
main theorem: every finite lattice embeds in the partition lattice of a finite set,
https://doi.org/10.1007/BF02482893. The proof is derived here. -/
theorem finiteLatticeEmbedsInSubgroupLattice_holds :
    finiteLatticeEmbedsInSubgroupLattice := by
  intro L _ _
  obtain ⟨X, _, f, hf⟩ :=
    MathlibExt.Order.PartitionLatticeEmbedding.exists_injective_latticeHom_setoid L
  exact ⟨Equiv.Perm X, inferInstance, inferInstance, (Equiv.Perm.setoidLatticeHom X).comp f,
    (Equiv.Perm.setoidLatticeHom_injective X).comp hf⟩

end MathlibExt.GroupTheory.FiniteLatticeSubgroupLatticeEmbeddingKourovka5Problem3Wanted
