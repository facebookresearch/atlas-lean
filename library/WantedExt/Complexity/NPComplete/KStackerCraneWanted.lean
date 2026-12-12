/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# K-STACKER CRANE PROBLEM is NP-complete

Source:
P. Crescenzi and V. Kann, *A compendium of NP optimization problems*, problem
MINIMUM K-STACKER CRANE PROBLEM;
G. N. Frederickson, M. S. Hecht, and C. E. Kim, "Approximation algorithms for some routing
problems", SIAM Journal on Computing 7 (1978), 178-193, doi:10.1137/0207017;
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [ND26] STACKER-CRANE.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.KStackerCraneDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.KStackerCrane

open StackerCrane (StackerCraneInstance moves)

/-!
# K-STACKER CRANE PROBLEM is NP-complete

INSTANCE: a mixed graph `G = (V, A, E)` (`A` directed edges, `E` undirected edges), an initial
vertex `s ∈ V`, a length `l(e) ∈ ℕ` for each `e ∈ A ∪ E`, a positive integer `k`, and a positive
integer `K`.
QUESTION: is there a collection of `k` cycles, each containing the initial vertex `s`, that
collectively traverse each directed edge in `A` at least once, such that the maximum length of
the `k` cycles is at most `K`?

This is the decision version of MINIMUM K-STACKER CRANE PROBLEM from the Crescenzi-Kann
compendium, the `k`-person variant of STACKER-CRANE with a minimax objective treated
by Frederickson, Hecht and Kim. For `k = 1` it is STACKER-CRANE ([ND26], NP-complete by
Frederickson, Hecht and Kim) with the cycle required to pass through `s`; when `A` is nonempty
and `s` is the tail of a directed edge, every cycle that traverses all of `A` contains `s`.

The mixed graph, the lengths and the bound `K` are a STACKER-CRANE instance
(`CSLibExt.Complexity.NPComplete.StackerCraneDefs`), reused with its `WellFormed` (simple
directed and undirected edge lists on `0, ..., n - 1`, `0 < K`) and its list of moves (each
directed edge from its tail to its head, each undirected edge in both directions); the instance
adds `s < n` and `0 < k` (`k` persons). A cycle is, as there, a closed walk given by a list of
indices of moves in which consecutive moves (cyclically) share an endpoint, so edges may repeat;
it contains `s` when its first move starts at `s` (every cycle through `s` can be rotated to
start there). The empty list is the trivial cycle at `s` (a person who stays at `s`). A
collection of `k` cycles is a list of `k` such lists, repetitions allowed. Numbers use the
binary encoding.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- **K-STACKER CRANE PROBLEM belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted kStackerCrane_mem_NP :
    kStackerCraneDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to K-STACKER CRANE PROBLEM.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Frederickson, Hecht and Kim (1978) (abstract), which lists
the minimax $k$-person stacker-crane problem among the NP-complete routing problems it treats; the
problem is MINIMUM K-STACKER CRANE PROBLEM of Crescenzi and Kann's compendium. -/
public theorem_wanted satDec_polyManyOneRed_kStackerCrane :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec kStackerCraneDec

end MetaMathlibExt.Complexity.NPComplete.KStackerCrane
