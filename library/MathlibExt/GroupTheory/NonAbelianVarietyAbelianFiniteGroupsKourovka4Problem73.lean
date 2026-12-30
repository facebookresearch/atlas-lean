/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FormationVarietyPGroupsKourovka11Problem21
import MathlibExt.GroupTheory.PeriodicAbelianVariety.Main

/-!
# A nonabelian variety with only abelian finite members

There is a set of group laws satisfied by some nonabelian group such that every finite group
satisfying the laws is abelian. This is a corollary of
`existsNonAbelianVarietyPeriodicGroupsAbelian_holds`, which says the same of periodic groups.
The theorem gives a set of laws; it does not show that one law in two variables suffices.

Kourovka Notebook, 21st edition, Problem 4.73(a) (A. L. Shmel'kin); solved by A. Yu. Ol'shanskii,
*Varieties in which all finite groups are abelian*, Math. USSR-Sb. 54 (1986), 57–80,
https://doi.org/10.1070/SM1986v054n01ABEH002960.
Problem statement: UnsolvedMath record UM-00700280 (`KOU-4.73`), ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.NonAbelianVarietyAbelianFiniteGroupsKourovka4Problem73Wanted

open MathlibExt.GroupTheory.FormationVarietyPGroupsKourovka11Problem21Wanted (SatisfiesLaws)

/-- Kourovka 4.73(a) (A. L. Shmel'kin): there is a non-abelian variety of groups all of whose
finite groups are abelian. -/
def existsNonAbelianVarietyFiniteGroupsAbelian : Prop :=
  ∃ W : Set (FreeGroup ℕ),
    (∃ (G : Type) (_ : Group G), SatisfiesLaws W G ∧ ∃ a b : G, a * b ≠ b * a) ∧
      ∀ (G : Type) [Group G] [Finite G], SatisfiesLaws W G → ∀ a b : G, a * b = b * a

/--
Resolved true: the Kourovka Archive answers 4.73(a) "Yes, there does", citing Ol'shanskii, Varieties
in which all finite groups are abelian (Math. USSR-Sb. 54 (1986), 57-80,
https://doi.org/10.1070/SM1986v054n01ABEH002960). Source: E. I. Khukhro and V. D. Mazurov (eds.),
Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026),
Archive of Solved Problems, Problem 4.73 (A. L. Shmel'kin); resolution: (a) A. Yu. Ol'shanskii,
Varieties in which all finite groups are abelian, Math. USSR-Sb. 54 (1986), 57-80; (b) S. V. Ivanov
and A. M. Storozhev, On varieties of groups in which all periodic groups are abelian, Contemp. Math.
360 (2004), 55-62, and P. A. Kozhevnikov, On varieties of groups of large odd exponent, Dep.
1612-V00, VINITI, Moscow, 2000, Kourovka Archive, Problem 4.73: a) Yes, there does (Ol'shanskii); b)
Yes, there does (Kozhevnikov; Ivanov-Storozhev); Ol'shanskii's abstract: the problem of the
existence of a variety that contains non-abelian groups but in which all finite groups are abelian
is solved affirmatively, the variety being given by a single two-variable identity; part (b) is the
title of Ivanov and Storozhev's paper, https://doi.org/10.1090/conm/360/06570.
-/
public theorem existsNonAbelianVarietyFiniteGroupsAbelian_holds :
    existsNonAbelianVarietyFiniteGroupsAbelian := by
  obtain ⟨W, hW, hab⟩ := existsNonAbelianVarietyPeriodicGroupsAbelian_holds
  exact ⟨W, hW, fun G _ _ hG ↦ hab G isMulTorsion_of_finite hG⟩

end MathlibExt.GroupTheory.NonAbelianVarietyAbelianFiniteGroupsKourovka4Problem73Wanted
