/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# TOURNAMENT FIXING (balanced knockout tournaments) is NP-complete

Source:
H. Aziz, S. Gaspers, S. Mackenzie, N. Mattei, P. Stursberg and T. Walsh, "Fixing a balanced
knockout tournament", Proceedings of the Twenty-Eighth AAAI Conference on Artificial
Intelligence (AAAI 2014), 552-558, doi:10.1609/aaai.v28i1.8805, Theorem 1.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BalancedKnockoutTournamentFixingDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BalancedKnockoutTournamentFixing

/-!
# TOURNAMENT FIXING (balanced knockout tournaments) is NP-complete

The TOURNAMENT FIXING PROBLEM (TFP). INSTANCE: a player set `N = [n]` with `n = 2^c` for some
integer `c`, a deterministic pairwise comparison matrix `P` (for distinct players `j` and `k`,
exactly one of them beats the other), and a distinguished player `i*`. QUESTION: does there
exist a draw for `N` for which `i*` is the winner of the balanced knockout tournament?

A balanced knockout tournament is a balanced binary tree with `n` leaves labelled by the
players. Players at sibling leaves play a match against each other, the winner proceeds up the
tree to the next round, and the winner of the tournament is the player who reaches the root.
The question is equivalent to asking for a seeding (a labelling of the leaves) under which `i*`
wins, which is how it is stated here: a seeding is the list of the players in leaf order, a
permutation of `0, ..., n - 1`; the first round pairs the leaves `(0, 1), (2, 3), ...`, and the
tournament on `2^(r + 1)` leaves is the final between the winners of the tournaments on its two
halves of `2^r` leaves.

The instance gives `c`, the comparison matrix as the list of the pairs `(j, k)` such that `j`
beats `k`, and `i*`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **TOURNAMENT FIXING (balanced knockout tournaments) belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted balancedKnockoutTournamentFixing_mem_NP :
    balancedKnockoutTournamentFixingDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to TOURNAMENT FIXING (balanced knockout tournaments).** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Aziz, Gaspers, Mackenzie, Mattei, Stursberg and Walsh
(2014), Theorem 1. -/
public theorem_wanted satDec_polyManyOneRed_balancedKnockoutTournamentFixing :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec balancedKnockoutTournamentFixingDec

end MetaMathlibExt.Complexity.NPComplete.BalancedKnockoutTournamentFixing
