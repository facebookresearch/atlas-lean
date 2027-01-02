/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.IsPerfect
import MathlibExt.GroupTheory.WiegoldNormalRank.CyclicReduction
import MathlibExt.GroupTheory.WiegoldNormalRank.PerfectLineAction

/-!
# An infinite finitely generated perfect group of normal rank greater than one

Take two copies of a nontrivial finitely generated perfect group acting faithfully on the line.
Their free product is again finitely generated and perfect. No element normally generates it:
a shortest proposed normal generator has an alternating spelling, and the cut-diagram count
for its primitive syllable period shows that a nonidentity factor letter survives.

Problem statement: UnsolvedMath record `UM-00700333` (`KOU-5.52`), dataset ulamai/UnsolvedMath
v1.8.0, CC BY 4.0. The original declaration docstrings are preserved below.

## References

* [L. Chen and Y. Lodha, *The Wiegold problem and free products of left-orderable groups*
  (2025, §§4–5)][chenlodha2025wiegold] (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.PerfectGroupNormalClosureSingleElementKourovka5Problem52Wanted

/-- Kourovka 5.52 (J. Wiegold): every infinite finitely generated perfect group (`[G, G] = G`,
Mathlib's `Group.IsPerfect`) is the normal closure of a single element. -/
def finitelyGeneratedPerfectNormallyMonogenic : Prop :=
  ∀ (G : Type) [Group G] [Group.FG G] [Infinite G] [Group.IsPerfect G],
    ∃ g : G, Subgroup.normalClosure {g} = ⊤

/--
Resolved false: Chen and Lodha (arXiv:2510.26073, abstract) prove that a free product of non-trivial
left-orderable groups is not the normal closure of a single element, so a free product of finitely
generated perfect left-orderable groups is an infinite finitely generated perfect group of weight
greater than one; the Kourovka Notebook (21st issue) marks 5.52 solved. Source: E. I. Khukhro and V.
D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue,
arXiv:1401.0300v49 (2026), Problem 5.52 (J. Wiegold); resolution: L. Chen and Y. Lodha, The Wiegold
problem and free products of left-orderable groups, preprint, 2025, arXiv:2510.26073, abstract: any
free product of non-trivial left-orderable groups has normal rank greater than one, which solves the
Wiegold problem by taking free products of finitely generated perfect left-orderable groups; the
Kourovka Notebook (21st issue) marks 5.52 solved: there exist finitely presented perfect groups that
are not normal closures of a single element, https://arxiv.org/abs/2510.26073.
-/
public theorem finitelyGeneratedPerfectNormallyMonogenic_refuted :
    ¬ finitelyGeneratedPerfectNormallyMonogenic := by
  intro allGroups
  obtain ⟨A, groupA, nontrivialA, infiniteA, fgA, perfectA, ρ, faithful⟩ :=
    WiegoldNormalRank.perfect_factor_with_line_action
  have infiniteProduct : Infinite (Monoid.Coprod A A) :=
    Infinite.of_injective _ Monoid.Coprod.inl_injective
  obtain ⟨g, generates⟩ := allGroups (Monoid.Coprod A A)
  exact WiegoldNormalRank.line_free_product_ne_top ρ faithful g generates

end MathlibExt.GroupTheory.PerfectGroupNormalClosureSingleElementKourovka5Problem52Wanted
