/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Computability.NFA

@[expose] public section

namespace WantedExt.TheoryOfComputation.ConcatPreimageWanted

/-- **Pre-images under concatenation are recognisable.** Let $\Sigma$ be a finite alphabet and
$A$ a nondeterministic finite automaton over $\Sigma$ with finite state set $Q$, initial state
$q_0$ and accepting states $F$. The pre-image of the language $L(A)$ under concatenation,
$\mathrm{Pre}_{\circ}(L(A)) = \{(u, v) : uv \in L(A)\}$, is the union over all states $q$ of the
products $L(A(q_0, \{q\})) \times L(A(q, F))$, where $A(p, P)$ is $A$ with initial state $p$ and
accepting states $P$. Each factor is a regular language, so the pre-image is a finite union of
products of two regular languages, represented by the pairs of automata
$(A(q_0, \{q\}), A(q, F))$ computed from $A$. The finiteness of the alphabet $\Sigma$ is the
source's setting; the specification does not use it.

Source: T. Chen, M. Hague, A. W. Lin, P. Rümmer and Z. Wu, "Decision procedures for path
feasibility of string-manipulating programs with complex operations", Proceedings of the ACM on
Programming Languages 3 (POPL), Article 49, 2019, doi:10.1145/3290362; full version
arXiv:1811.03167v1, https://arxiv.org/abs/1811.03167v1: Section 2 (the automata $A(q, P)$),
Definition 3.1 (recognisable relations and their representations), Example 3.6 and
Section 6.2.1 (the general construction, credited there to P. A. Abdulla, M. F. Atig, Y.-F. Chen,
L. Holík, A. Rezine, P. Rümmer and J. Stenman, "String constraints for verification", CAV 2014). -/
public theorem_wanted concat_preimage_recognisable {α σ : Type*} [_hfinα : Finite α] [Fintype σ]
    (M : NFA α σ) (q0 : σ) (hstart : M.start = {q0}) :
    {p : List α × List α | p.1 ++ p.2 ∈ M.accepts}
        = ⋃ q, Set.prod ({M with accept := {q}}.acceptsFrom {q0}) (M.acceptsFrom {q})
      ∧ ∀ q, ({M with accept := {q}}.acceptsFrom {q0}).IsRegular
        ∧ (M.acceptsFrom {q}).IsRegular

end WantedExt.TheoryOfComputation.ConcatPreimageWanted
