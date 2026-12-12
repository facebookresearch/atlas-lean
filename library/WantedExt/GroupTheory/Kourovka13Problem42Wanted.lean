/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`KOU-13.42`), CC BY 4.0.
# Non-nilpotent tensor completions of free nilpotent groups

Kourovka Notebook (Khukhro–Mazurov eds.), Problem 13.42 (A. G. Myasnikov, V. N. Remeslennikov).

`A`-groups and tensor `A`-completions are as in `Kourovka13Problem39b`: groups with an
exponentiation by an associative ring `A` with unity satisfying the Lyndon / Myasnikov–Remeslennikov
axioms, and the `A`-group `F^A` with a homomorphism `F → F^A` universal among homomorphisms from
`F` to `A`-groups (Myasnikov, Remeslennikov 1994). The source places no restriction on `A` beyond
associativity and a unit; the statement is not degenerate (e.g. in characteristic `p` the completion
of a free nilpotent group is nilpotent). The free nilpotent group of rank `r` and class `c` is
`F_r / γ_{c+1}(F_r)`, the quotient by Mathlib's `(⊤ : Subgroup F_r).lowerCentralSeries c`.
-/
module

public import MathlibExt.GroupTheory.ExponentialGroup
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Nilpotent
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem42Wanted

open ExponentialGroup (AAction IsTensorCompletion)

/-- Kourovka 13.42: for some associative ring `A` with unity, the tensor `A`-completion of some
free nilpotent group `F_r / γ_{c+1}(F_r)` is not nilpotent. -/
def conjecture : Prop :=
  ∃ (A : Type) (_ : Ring A) (r c : ℕ) (H : Type) (_ : Group H) (s : AAction A H)
    (emb : FreeGroup (Fin r) ⧸ (⊤ : Subgroup (FreeGroup (Fin r))).lowerCentralSeries c →* H),
    IsTensorCompletion s emb ∧ ¬ Group.IsNilpotent H

-- Carried source audit `KOU-13.42` (see the Moved/ record).

/--
Claimed to hold (unrefereed): Example produced (confirmed by A. G. Myasnikov); target is existential. Kourovka
Notebook v50 (2 Nov 2026), Problem 13.42 marked solved: see note; entry status dated 2026-10-20
cites the v48 (6 Oct) revision. This records external mathematics; no external Lean proof was
replayed or imported by this migration. Source: The Kourovka Notebook, 21st edition,
arXiv:1401.0300v50 (2 November 2026), https://arxiv.org/abs/1401.0300v50. Moved from
`OpenConjectures/GroupTheory/Kourovka13Problem42`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.GroupTheory.Kourovka13Problem42Wanted
