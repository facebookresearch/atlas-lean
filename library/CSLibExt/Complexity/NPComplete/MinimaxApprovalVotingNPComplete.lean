/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimaxApprovalVotingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MinimaxApprovalVotingMemNP
import CSLibExt.Complexity.NPComplete.MinimaxApprovalVotingVertexCoverDecPolyManyOneRedMinimaxApprovalVoting
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.CliqueComplete

/-!
# MINIMAX APPROVAL VOTING is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimaxApprovalVoting

/-- **MINIMAX APPROVAL VOTING is NP-complete.** This decision problem over bitstrings belongs to NP,
and every decision problem in NP has a polynomial-time many-one reduction to it. An instance is a
number `m` of candidates, a list of votes, each a `0`-`1` string of length `m`, a committee size `k`
and a distance bound `d`, and the question is whether some `0`-`1` string of length `m` with exactly
`k` ones is within Hamming distance `d` of every vote; bitstrings that encode no such instance are
rejected.

Source: [R. LeGrand, *Analysis of the minimax procedure* (WUCSE-2004-67, reduction from VERTEX
COVER)][legrand2004minimax]; [R. LeGrand, E. Markakis and A. Mehta, *Some results on approximating
the minimax solution in approval voting* (AAMAS 2007, problem FSM(k),
NP-hardness)][legrand2007minimax]; problem as defined by [M. Cygan, Ł. Kowalik, A. Socała and
K. Sornat, *Approximation and parameterized complexity of minimax approval voting* (AAAI 2017,
definition of the decision problem)][cygan2017minimax]. -/
public theorem minimaxApprovalVoting_npComplete :
    Cslib.Complexity.NPComplete minimaxApprovalVotingDec :=
  Cslib.Complexity.NPComplete.mk minimaxApprovalVoting_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed Cslib.Complexity.Karp.vertexCoverDec_npComplete.2
      vertexCoverDec_polyManyOneRed_minimaxApprovalVoting)

end MetaMathlibExt.Complexity.NPComplete.MinimaxApprovalVoting
