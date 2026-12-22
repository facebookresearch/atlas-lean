/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Order.Filter.Extr

/-!
# The greedy EASE ordering rule

Extremal ancestral search (EASE) orders $p$ vertices using a real matrix of scores, one for each
ordered pair of vertices. While at least two vertices remain, it places next a remaining vertex
whose largest score received from the other remaining vertices is as small as possible, and the
last vertex takes the last place. Any minimizer may be placed, so the rule may output several
orders. This module defines, as a predicate on permutations, the orders it may output.

Vertices and positions are both numbered `0, …, p - 1`, so an order is a permutation of `Fin p`
that sends each vertex to the position at which it is placed. The condition at a position ranges
over the vertices not placed before it and applies only while at least two of them remain, so no
maximum over an empty set is ever taken. The rule is meant for `p ≥ 2`, which the predicate
includes as a conjunct.

## Main definitions

* `MathlibExt.Probability.Causality.IsEaseOrder`: the permutations that the greedy EASE ordering
  rule may output for a real score matrix.

## References

* [N. Gnecco, N. Meinshausen, J. Peters and S. Engelke, *Causal discovery in heavy-tailed models*
  (arXiv:1908.05097v3, §3.1 and Appendix B.4)][gnecco2020causal]
-/

@[expose] public section

namespace MathlibExt.Probability.Causality

/-- **The greedy EASE ordering rule.** Let $p$ be a natural number, let
$V = \{0, \ldots, p - 1\}$, and let $C = (C_{ji})_{j, i \in V}$ be a real matrix with rows and
columns indexed by $V$, whose entry $C_{ji}$ is read from $j$ into $i$. For a set $U \subseteq V$
with at least two elements and a vertex $i \in U$, write

$$M_i(U) = \max_{j \in U \setminus \{i\}} C_{ji}.$$

Let $\pi$ be a permutation of $V$, read as sending each vertex to the position at which it is
chosen. For each position $k \in \{0, \ldots, p - 1\}$, let $U_k = \{v \in V : \pi(v) \ge k\}$ be
the set of vertices not chosen before position $k$. Then $\pi$ is an output of the greedy ordering
rule of extremal ancestral search (EASE) for $C$ when $p \ge 2$ and, at every position $k$ at
which $U_k$ has at least two elements, the vertex $\pi^{-1}(k)$ chosen at that position minimizes
$M_i(U_k)$ over $i \in U_k$. A position at which a single vertex remains carries no condition.

Source: derived here, after [N. Gnecco, N. Meinshausen, J. Peters and S. Engelke, *Causal
discovery in heavy-tailed models* (arXiv:1908.05097v3, §3.1, EASE algorithm, p. 8, and
Appendix B.4, p. 30)][gnecco2020causal]. -/
def IsEaseOrder {p : ℕ} (C : Matrix (Fin p) (Fin p) ℝ) (π : Equiv.Perm (Fin p)) : Prop :=
  2 ≤ p ∧ ∀ k : Fin p,
    let U : Finset (Fin p) := {v | k ≤ π v}
    ∀ hU : U.Nontrivial,
      IsMinOn (fun i => (U.erase i).sup' hU.erase_nonempty fun j => C j i) U (π.symm k)

end MathlibExt.Probability.Causality
