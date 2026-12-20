/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic

/-!
# Sorting by prefix reversals: definitions

These are the instances, the flips and the feasibility predicate of SORTING BY PREFIX REVERSALS
(PANCAKE FLIPPING) that `WantedExt.Complexity.NPComplete.PancakeFlippingWanted` states its
problem with, moved here unchanged so that proofs can import them from `MathlibExt`.

INSTANCE: a permutation `π` of `{1, …, n}` and an integer `K`.
QUESTION: can `π` be sorted (turned into the identity `1, 2, …, n`) by at most `K` prefix
reversals, where the prefix reversal (flip) of length `r`, `1 ≤ r ≤ n`, reverses the first `r`
elements of the sequence?

The permutation is the list `x₁, …, xₙ` of its values. The flip of length `r` transforms
`x₁, …, x_r, x_{r+1}, …, xₙ` into `x_r, …, x₁, x_{r+1}, …, xₙ`; a sequence of flips is
applied from the first to the last.

Source:
L. Bulteau, G. Fertin and I. Rusu, "Pancake flipping is hard", Journal of Computer and System
Sciences 81(8) (2015), 1556-1574, doi:10.1016/j.jcss.2015.02.003, Section 1 (the problem
Sorting By Prefix Reversals); preprint arXiv:1111.0434.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PancakeFlipping

/-- An instance: the permutation `π = x₁, …, xₙ` (as a list) and the bound `K`. -/
abbrev PancakeFlippingInstance := List ℕ × ℕ

/-- The flip (prefix reversal) of length `r`: reverse the first `r` elements. -/
def flip (r : ℕ) (s : List ℕ) : List ℕ := (s.take r).reverse ++ s.drop r

/-- Some sequence of at most `K` flips, each of a length `r` with `1 ≤ r ≤ n`, applied in order,
turns `π` into the identity `1, 2, …, n`. -/
def PancakeFlippingFeasible (i : PancakeFlippingInstance) : Prop :=
  ∃ rs : List ℕ, rs.length ≤ i.2 ∧ (∀ r ∈ rs, 1 ≤ r ∧ r ≤ i.1.length) ∧
    rs.foldl (fun s r => flip r s) i.1 = List.range' 1 i.1.length

end MetaMathlibExt.Complexity.NPComplete.PancakeFlipping
