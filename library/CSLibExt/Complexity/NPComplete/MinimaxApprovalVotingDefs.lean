/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.Hamming
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

/-!
# MINIMAX APPROVAL VOTING definitions

INSTANCE: a multiset `S = {s₁, …, sₙ}` of `0`-`1` strings of length `m` (votes; the `j`-th
coordinate of a vote is `1` when the voter approves candidate `j`), and two integers `k` and `d`.
QUESTION: is there a string `s ∈ {0, 1}ᵐ` with exactly `k` ones (a committee of `k` candidates)
such that the Hamming distance `H(s, sᵢ) ≤ d` for every `i = 1, …, n`?

When there are no votes the question only asks whether `k ≤ m`. Otherwise `m` is at most
the length of the input, so the string `s` is a certificate of polynomial size.

A string of length `m` is a function `Fin m → Bool` (`true` for `1`), and the Hamming distance is
Mathlib's `hammingDist`. The instance lists `m`, the votes (each a `List Bool` of length `m`, read
as the function `j ↦ sᵢ[j]`), `k` and `d`; two voters may cast the same vote. `m`, `k` and `d`
use the canonical binary encoding.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Source: the definitions are moved unchanged from `MinimaxApprovalVotingWanted`. Its source
credits for the decision problem and hardness results are:

* [M. Cygan, Ł. Kowalik, A. Socała and K. Sornat, *Approximation and parameterized complexity of
  minimax approval voting* (AAAI 2017, definition of the decision problem)][cygan2017minimax]
  (not read; unverified).
* [R. LeGrand, *Analysis of the minimax procedure* (WUCSE-2004-67, reduction from
  VERTEX COVER)][legrand2004minimax] (not read; unverified).
* [R. LeGrand, E. Markakis and A. Mehta, *Some results on approximating the minimax solution in
  approval voting* (AAMAS 2007, problem FSM(k), NP-hardness)][legrand2007minimax]
  (not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimaxApprovalVoting

/-- An instance: the number `m` of candidates, the votes (`0`-`1` strings of length `m`), the
committee size `k` and the distance bound `d`. -/
abbrev MinimaxApprovalVotingInstance := ℕ × List (List Bool) × ℕ × ℕ

/-- Well-formedness of an instance: every vote has length `m`. -/
def WellFormed (i : MinimaxApprovalVotingInstance) : Prop :=
  ∀ v ∈ i.2.1, v.length = i.1

/-- Some string `s ∈ {0, 1}ᵐ` with exactly `k` ones is within Hamming distance `d` of every
vote. -/
def MinimaxApprovalVotingFeasible (i : MinimaxApprovalVotingInstance) : Prop :=
  ∃ s : Fin i.1 → Bool, (Finset.univ.filter fun j => s j = true).card = i.2.2.1 ∧
    ∀ v ∈ i.2.1, hammingDist s (fun j : Fin i.1 => v.getD j false) ≤ i.2.2.2

open Classical in
/-- MINIMAX APPROVAL VOTING as a decision problem over bitstrings. -/
noncomputable def minimaxApprovalVotingDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := MinimaxApprovalVotingInstance) x with
  | some i => decide (WellFormed i ∧ MinimaxApprovalVotingFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.MinimaxApprovalVoting
