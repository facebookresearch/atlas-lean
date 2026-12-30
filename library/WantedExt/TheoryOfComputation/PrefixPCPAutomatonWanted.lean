/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Universality of the two-tape automaton of a prefix Post correspondence instance
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.TheoryOfComputation.PrefixPCPAutomaton

public section

namespace Cslib.MultiTapeInfiniteWordsWanted

open Cslib.Decidability.Post

/-- **Universality of the two-tape automaton of a prefix Post correspondence instance.** Let $P$
be a list of dominoes $(u_1, v_1), \dots, (u_n, v_n)$ with nonempty words over a finite alphabet
$B$, and let $\mathcal M$ be its three-state, two-tape automaton (`prefixPCPAutomaton P hP`).
Then the state $X$ is universal in $\mathcal M$, that is, every configuration is $X$-accepted, if
and only if $P$ has no solution of the prefix Post correspondence problem.

Source: T. Jolivet and J. Kari, *Undecidable properties of self-affine sets and multi-tape
automata*, in *Mathematical Foundations of Computer Science 2014*, Lecture Notes in Computer
Science 8634, pp. 352–364, Springer, 2014 (not read; unverified), read in arXiv:1401.0705v2,
whose numbering is used: §2.3, p. 4 (universal states), and Theorem 2.5 with its proof,
pp. 4–5. -/
public theorem_wanted isUniversal_prefixPCPAutomaton_iff {B : Type} [Finite B]
    (P : List (Domino B)) (hP : NonemptyWords P) :
    IsUniversal (prefixPCPAutomaton P hP) PrefixPCPState.X ↔ ¬PrefixPCP P

end Cslib.MultiTapeInfiniteWordsWanted
