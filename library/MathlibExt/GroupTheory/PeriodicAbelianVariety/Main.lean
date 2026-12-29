/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Torsion
public import MathlibExt.GroupTheory.FormationVarietyPGroupsKourovka11Problem21
import MathlibExt.GroupTheory.PeriodicAbelianVariety.Span

/-!
# A nonabelian variety with only abelian periodic members

There is a set of group laws satisfied by some nonabelian group such that every periodic
group satisfying the laws is abelian. Here periodic means that each element has finite order.

The Kourovka Notebook (Archive of Solved Problems, Problem 4.73(b), A. L. Shmel'kin) credits
the result formalized here to P. A. Kozhevnikov (VINITI, Dep. 1612-V00, 2000) and to
S. V. Ivanov and A. M. Storozhev (Contemp. Math. 360, 2004, 55–62).
Problem statement: UnsolvedMath record UM-00700280 (`KOU-4.73`), ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.
-/

namespace MathlibExt.GroupTheory.NonAbelianVarietyAbelianFiniteGroupsKourovka4Problem73Wanted

open MathlibExt.GroupTheory.FormationVarietyPGroupsKourovka11Problem21Wanted (SatisfiesLaws)
open MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal

@[expose] public section

/-- Kourovka 4.73(b) (A. L. Shmel'kin): there is a non-abelian variety of groups all of whose
periodic groups are abelian. -/
def existsNonAbelianVarietyPeriodicGroupsAbelian : Prop :=
  ∃ W : Set (FreeGroup ℕ),
    (∃ (G : Type) (_ : Group G), SatisfiesLaws W G ∧ ∃ a b : G, a * b ≠ b * a) ∧
      ∀ (G : Type) [Group G], IsMulTorsion G → SatisfiesLaws W G → ∀ a b : G, a * b = b * a

/--
Resolved true: the Kourovka Archive answers 4.73(b) "Yes, there does", citing Kozhevnikov (VINITI
deposit, 2000) and Ivanov and Storozhev, On varieties of groups in which all periodic groups are
abelian (Contemp. Math. 360 (2004), 55-62). Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved
Problems in Group Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of
Solved Problems, Problem 4.73 (A. L. Shmel'kin); resolution: (a) A. Yu. Ol'shanskii, Varieties in
which all finite groups are abelian, Math. USSR-Sb. 54 (1986), 57-80; (b) S. V. Ivanov and A. M.
Storozhev, On varieties of groups in which all periodic groups are abelian, Contemp. Math. 360
(2004), 55-62, and P. A. Kozhevnikov, On varieties of groups of large odd exponent, Dep. 1612-V00,
VINITI, Moscow, 2000, Kourovka Archive, Problem 4.73: a) Yes, there does (Ol'shanskii); b) Yes,
there does (Kozhevnikov; Ivanov-Storozhev); Ol'shanskii's abstract: the problem of the existence of
a variety that contains non-abelian groups but in which all finite groups are abelian is solved
affirmatively, the variety being given by a single two-variable identity; part (b) is the title of
Ivanov and Storozhev's paper, https://doi.org/10.1090/conm/360/06570.
-/
public theorem existsNonAbelianVarietyPeriodicGroupsAbelian_holds :
    existsNonAbelianVarietyPeriodicGroupsAbelian :=
  laws_of_supply (supply_of_fills (fills_of_uniform Mesh.uniform))

end

end MathlibExt.GroupTheory.NonAbelianVarietyAbelianFiniteGroupsKourovka4Problem73Wanted
