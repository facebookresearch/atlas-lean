/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Subgroup.Simple
public import MathlibExt.GroupTheory.AmenableGroup
import MathlibExt.GroupTheory.JuschenkoMonod.Amenability
import MathlibExt.GroupTheory.JuschenkoMonod.FiniteGeneration
import MathlibExt.GroupTheory.JuschenkoMonod.TowerSimplicity

@[expose] public section

namespace MathlibExt.GroupTheory.InfiniteSimpleAmenableGroupKourovka15Problem5Wanted

/-! # An infinite finitely generated simple amenable group

The witness is the alternating group of the two-sided Thue–Morse shift. Amenability is
proved by lifting finite Følner sets from an action on finite subsets of the integers.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 15.5 (P. de la
Harpe). UnsolvedMath record UM-00701093 (`KOU-15.5`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Amenability is MathlibExt's Følner-condition `IsAmenable`, equivalent for discrete groups to the
existence of an invariant mean; simplicity is Mathlib's `IsSimpleGroup`.
-/

/-- **Kourovka Problem 15.5 (statement): infinite finitely generated simple amenable groups.**
The statement that there exists a group $G$ that is infinite, finitely generated, simple and
amenable, where amenable means that $G$ satisfies the Følner condition. -/
def infiniteFGSimpleAmenableGroup : Prop :=
  ∃ (G : Type) (_ : Group G), Infinite G ∧ Group.FG G ∧ IsSimpleGroup G ∧ IsAmenable G

/--
**Juschenko–Monod theorem (Kourovka Problem 15.5).** There exists a group $G$ that is infinite,
finitely generated, simple and amenable, where amenable means that $G$ satisfies the Følner
condition.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 15.5 (P. de la
Harpe); resolution: K. Juschenko and N. Monod, Cantor systems, piecewise translations and simple
amenable groups, Ann. of Math. (2) 178 (2013), no. 2, 775-787, arXiv:1204.2132, abstract (the first
examples of finitely generated simple groups that are amenable and infinite); Kourovka Archive,
Problem 15.5 (answer: Yes, it does; another example in V. Nekrashevych, Ann. of Math. 187 (2018),
667-719), https://arxiv.org/abs/1204.2132.
-/
public theorem infiniteFGSimpleAmenableGroup_holds : infiniteFGSimpleAmenableGroup :=
  ⟨JuschenkoMonod.ThueMorseAlternatingGroup, inferInstance,
    JuschenkoMonod.thueMorseAlternatingGroup_infinite, JuschenkoMonod.thueMorseAlternatingGroup_fg,
    JuschenkoMonod.thueMorseAlternatingGroup_simple,
    JuschenkoMonod.thueMorseAlternatingGroup_amenable⟩

end MathlibExt.GroupTheory.InfiniteSimpleAmenableGroupKourovka15Problem5Wanted
