/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.Solvable
public import MathlibExt.GroupTheory.MonodGroups

/-!
# Monod's piecewise projective groups contain no non-abelian free subgroup

Any two elements of Monod's group `H` of piecewise projective homeomorphisms of the real line
generate a subgroup that is metabelian or contains a copy of `ℤ²`. Hence `H` contains no free
group of rank two, and no group `H(A)` contains a non-abelian free subgroup.
-/

namespace WantedExt.GroupTheory.MonodGroupsNoFreeSubgroup

open MathlibExt.GroupTheory.MonodGroupsWanted

/-- **Monod's piecewise projective groups contain no non-abelian free subgroup.** Let
$H = H(\mathbb{R})$ be Monod's group of piecewise projective homeomorphisms of $\mathbb{R}$.

1. For all $f, g \in H$, the subgroup $\langle f, g \rangle$ is metabelian or contains a subgroup
   isomorphic to $\mathbb{Z}^2$.
2. $H$ contains no subgroup isomorphic to the non-abelian free group $F_2$; hence, for every
   subring $A$ of $\mathbb{R}$, the group $H(A)$ contains no non-abelian free subgroup.

Here `monodGroups.H A` is the group $H(A)$, so $H$ is `monodGroups.H ⊤`; a group is metabelian
when its second derived subgroup `Subgroup.derivedSeries _ 2` is trivial; $\mathbb{Z}^2$ is
`Multiplicative (ℤ × ℤ)` and $F_2$ is `FreeGroup (Fin 2)`.

Source: as stated on the repository page
`graph/roadmap/Geometry/geometric-group-theory/amenable-groups/piecewise-projective-examples/`
`monod-piecewise-projective-groups-have-no-free-subgroups.md`, which credits [Nicolas Monod,
*Groups of piecewise projective homeomorphisms* (Theorem 2, Lemma 13, and
Theorem 14)][monod2013piecewise] (not read; unverified). -/
public theorem_wanted pair_metabelian_or_int_sq_and_no_nonabelian_free_subgroup :
    (∀ f ∈ monodGroups.H ⊤, ∀ g ∈ monodGroups.H ⊤,
      Subgroup.derivedSeries (Subgroup.closure ({f, g} : Set (ℝ ≃ₜ ℝ))) 2 = ⊥ ∨
        ∃ S : Subgroup (ℝ ≃ₜ ℝ), S ≤ Subgroup.closure {f, g} ∧
          Nonempty (S ≃* Multiplicative (ℤ × ℤ))) ∧
    (¬ ∃ S : Subgroup (ℝ ≃ₜ ℝ), S ≤ monodGroups.H ⊤ ∧ Nonempty (S ≃* FreeGroup (Fin 2))) ∧
    ∀ A : Subring ℝ, ¬ ∃ S : Subgroup (ℝ ≃ₜ ℝ), S ≤ monodGroups.H A ∧ IsFreeGroup S ∧
      ∃ a b : S, a * b ≠ b * a

end WantedExt.GroupTheory.MonodGroupsNoFreeSubgroup
