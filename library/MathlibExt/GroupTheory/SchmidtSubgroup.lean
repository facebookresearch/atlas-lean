/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Nilpotent

/-!
# Schmidt subgroups

A Schmidt subgroup is a subgroup that is not nilpotent but all of whose proper subgroups are
nilpotent.

## References

* E. I. Khukhro and V. D. Mazurov (eds.), *Unsolved Problems in Group Theory: The Kourovka
  Notebook*, 21st issue, [arXiv:1401.0300v48](https://arxiv.org/html/1401.0300v48) (official HTML),
  Archive of Solved Problems, §18.30 (the problem) and
  §9.74 (the finiteness convention) (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.SchmidtSubgroupsPrimeSubnormalKourovka18Problem30Wanted

/-- **Schmidt subgroup.** A subgroup $H$ of a group $G$ is a Schmidt subgroup when $H$ is not
nilpotent but every proper subgroup of $H$ is nilpotent.

Finiteness of $H$ is not part of this definition. -/
def IsSchmidtSubgroup {G : Type} [Group G] (H : Subgroup G) : Prop :=
  ¬ Group.IsNilpotent H ∧ ∀ K : Subgroup G, K < H → Group.IsNilpotent K

end MathlibExt.GroupTheory.SchmidtSubgroupsPrimeSubnormalKourovka18Problem30Wanted
