/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.PhylogeneticTreeSpaceDefs
public import Mathlib.GroupTheory.Perm.Basic

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.BHVIsometryGroupWanted

open PhylogeneticTreeSpaceWanted

/-- **The isometry group of BHV tree space is the symmetric group.** For `n ≥ 4`, the
internal-edge BHV space `TreeSpace n` on the `n + 1` labels `0, …, n` has a faithful action
of the full permutation group on those labels. The action, given by a group homomorphism
into the permutations of `TreeSpace n`, preserves `bhvDist`; every distance-preserving
bijection is the image of a unique leaf permutation. Thus this homomorphism identifies the
symmetric group with the group of all BHV isometries.

A thick split is indexed by its side `C` not containing `0`. The action carries the length
of that split to the coordinate indexed by the image of `C`, or by its complement if the
image contains `0`. The label `0` is a choice of split representative in this model, not a
label fixed by the action. Pendant edge lengths are not coordinates of `TreeSpace n`.

Source: G. Grindstaff, “The isometry group of phylogenetic tree space is Sₙ”,
*Proceedings of the American Mathematical Society* 148 (2020), 4225–4233,
https://doi.org/10.1090/proc/15154; arXiv:1901.02982v2, §1 (including footnote 1) and
Theorem 2.1. The statement here is restricted to at least five leaves, as in the roadmap
page. The coordinate rule is the leaf action written in the convention of `TreeSpace`. -/
public theorem_wanted bhv_isometry_group (n : ℕ) (hn : 4 ≤ n) :
    let relabelSplit := fun (σ : Equiv.Perm (Fin (n + 1))) (C : Finset (Fin (n + 1))) =>
      let D := C.map σ.toEmbedding
      if 0 ∈ D then Dᶜ else D
    ∃ ρ : Equiv.Perm (Fin (n + 1)) →* Equiv.Perm (TreeSpace n),
      (∀ σ (x : TreeSpace n) C, IsThick n C → (ρ σ x).val (relabelSplit σ C) = x.val C) ∧
      (∀ σ x y, bhvDist (ρ σ x) (ρ σ y) = bhvDist x y) ∧
      Function.Injective ρ ∧
      ∀ f : Equiv.Perm (TreeSpace n), (∀ x y, bhvDist (f x) (f y) = bhvDist x y) →
        ∃! σ, ρ σ = f

end WantedExt.Biology.ComputationalBiology.BHVIsometryGroupWanted
