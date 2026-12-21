/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ShortestCommonSupersequence

/-!
# Binary shortest common supersequence

A list of binary strings and a bound `K`. The question is whether the strings have a common
supersequence of length at most `K`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings are no-instances.
-/

/-- **Shortest common supersequence instances.** An instance of SHORTEST COMMON SUPERSEQUENCE is a
pair $(R, K)$ of a list $R$ of binary strings (lists of booleans) and a natural number $K$, the
length bound. -/
abbrev ShortestCommonSupersequenceInstance := List (List Bool) × ℕ

/-- **Feasible shortest common supersequence instances.** An instance $(R, K)$ of SHORTEST COMMON
SUPERSEQUENCE, a list $R$ of lists of booleans together with a natural number $K$, is feasible
when there is a list $w$ of booleans of length at most $K$ such that every list in $R$ is a
subsequence of $w$ (its entries occur in $w$ in the same order, not necessarily consecutively). -/
def ShortestCommonSupersequenceFeasible
    (i : ShortestCommonSupersequenceInstance) : Prop :=
  ∃ super : List Bool, super.length ≤ i.2 ∧ ∀ s ∈ i.1, s.Sublist super

open Classical in
/-- **The SHORTEST COMMON SUPERSEQUENCE decision problem.** SHORTEST COMMON SUPERSEQUENCE is the
decision problem that accepts a bitstring $x$ exactly when $x$ decodes, under the canonical
bitstring encoding, to a pair $(R, K)$ of a list $R$ of lists of booleans and a natural number
$K$ for which some list of booleans of length at most $K$ has every list in $R$ as a subsequence.
Bitstrings that do not decode to such a pair are rejected. -/
noncomputable def shortestCommonSupersequenceDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ShortestCommonSupersequenceInstance) x with
  | some i => decide (ShortestCommonSupersequenceFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.ShortestCommonSupersequence
