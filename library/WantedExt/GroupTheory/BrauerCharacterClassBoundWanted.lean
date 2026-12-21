/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
KOU-21.92: The number of irreducible p-Brauer characters is bounded by the
maximum number of conjugacy classes in p'-subgroups.
-/
module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.GroupTheory.BrauerCharacterClassBoundWanted

/-! Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`KOU-21.92`), CC BY 4.0. By Brauer's theorem, the number of
irreducible `p`-Brauer characters of a finite group `G` equals the
number of `p`-regular conjugacy classes of `G` (classes of elements
whose order is not divisible by `p`); the counts below are the
resulting concrete finite cardinalities. -/

/-- The number of `p`-regular conjugacy classes of `G`: conjugacy
classes containing an element whose order is prime to `p`. By
Brauer's theorem this is the number of irreducible `p`-Brauer
characters of `G`. -/
@[nolint unusedArguments]
noncomputable def pRegularClassCount (G : Type) [Group G] [Finite G] (p : Nat) : Nat :=
  Nat.card {c : ConjClasses G //
    ∃ x : G, ConjClasses.mk x = c ∧ ¬ p ∣ orderOf x}

/-- The maximum number of conjugacy classes in a `p'`-subgroup of
`G` (a subgroup all of whose elements have order prime to `p`). -/
@[nolint unusedArguments]
noncomputable def maxPPrimeSubgroupClassCount (G : Type) [Group G] [Finite G]
    (p : Nat) : Nat :=
  sSup {k : Nat | ∃ H : Subgroup G,
    (∀ x : H, ¬ p ∣ orderOf x) ∧ k = Nat.card (ConjClasses H)}

/-- [KOU-21.92] The number of irreducible `p`-Brauer characters is
bounded by the maximum number of conjugacy classes in `p'`-subgroups. -/
def conjecture : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p : Nat), Nat.Prime p →
    pRegularClassCount G p ≤ maxPPrimeSubgroupClassCount G p

/--
Claimed not to hold (unrefereed): The registered target is reported, unrefereed. The only literature source is a
letter recorded by the Notebook editors; the finite computation independently confirms the
counterexample. A Lean disproof could decide both counts for an explicit permutation model of
the group. This records external mathematics; no external Lean proof was replayed or imported by
this migration. Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group
Theory: The Kourovka Notebook, arXiv:1401.0300v50 (2 Nov 2026), Problem 21.92: refuted for
PSL3(4).6 and p = 5 or 7 (H. P. Tong-Viet, letter of 28 October 2026),
https://arxiv.org/abs/1401.0300v50. Moved from
`OpenConjectures/GroupTheory/BrauerCharacterClassBound`.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.GroupTheory.BrauerCharacterClassBoundWanted
