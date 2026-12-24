/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Machines.RealExpRAM
public import Domains.Biology.Phylogenetics.WeightedSCJParsimony
public import Domains.Biology.Phylogenetics.WeightedSCJParsimonyCost
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# NP-hardness and running times of weighted SCJ small parsimony

The hardness result and two running times of N. Luhmann, M. Lafond, A. Thévenin, A. Ouangraoua,
R. Wittler and C. Chauve, *The SCJ small parsimony problem for weighted gene adjacencies
(Extended version)*, arXiv:1603.08819v2 (2016), for the weighted SCJ labeling problem of
`Domains.Biology.Phylogenetics.WeightedSCJParsimony`.

* `weightedSCJDec_npHard`: for every real `α` with `33/34 < α < 1`, `weightedSCJDec α` is NP-hard
  (`Cslib.Complexity.NPHard`; Theorem 1 and the appendix).
* `singleEdge_unit_cost`: one program of the unit-cost real RAM `Cslib.Computability.RealExpRAM`
  leaves the least objective and an optimal labeling in memory for every instance whose
  adjacencies lie in one adjacency, within `C n` steps for `n` leaves (§3.3).
* `unit_cost`: one program does so for every instance within `C n (N + 1) (1 + D)^(2M)` steps,
  for `n` leaves, `N` markers, the maximum degree `D` of the global adjacency graph and the
  largest number `M` of extremities of a component of that graph with at least three extremities
  (Theorem 3).

The two running times are stated for clean, well-formed finite data without unary nodes, in the
memory layout and with the outputs of `Domains.Biology.Phylogenetics.WeightedSCJParsimonyCost`.

## References

* [N. Luhmann, M. Lafond, A. Thévenin, A. Ouangraoua, R. Wittler and C. Chauve,
  *The SCJ small parsimony problem for weighted gene adjacencies
  (Extended version)*][luhmann2016scj]
-/

public section

namespace WantedExt.Biology.Phylogenetics.WeightedSCJParsimonyWanted

open Domains.Biology.Phylogenetics.WeightedSCJParsimony

/-- **Hardness of weighted SCJ labeling when $33/34 < \alpha < 1$.** For every real number
$\alpha$ with $33/34 < \alpha < 1$, the decision version of the weighted SCJ labeling problem
over the canonical bitstring encoding is NP-hard: every decision problem in NP has a
polynomial-time many-one reduction to it.

The decision version accepts a bitstring exactly when it decodes to finite data $(N, L)$ and a
budget $((a_1, b_1), (a_2, b_2))$ of natural numbers such that the data are well formed and some
labeling $\lambda$ of their instance has
$D(\lambda) \le (1 - \alpha) a_1 / b_1 + \alpha a_2 / b_2$, with $a / 0 = 0$. The data have
$N$ markers, marker $i$ having the extremities $(i, \mathrm{false})$ and $(i, \mathrm{true})$,
and the nodes $0, \dots, |L| - 1$, node $k$ being a pair $(q_k, E_k)$ of a parent index and a list
of entries $((x, y), (a, b))$ of two extremities and two natural numbers. They are well formed
when there is a node, every node $k > 0$ has $q_k < k$ (a tree rooted at $0$, node $k > 0$ having
the parent $q_k$), every entry has $a \le b$, and every leaf has a consistent genome.
In their instance, node $k$ carries the set $\mathrm{adj}(k)$ of the adjacencies $\{x, y\}$ of the
entries of $E_k$ that join extremities of two distinct markers below $N$ (entries naming no such
adjacency are ignored): the genome of $k$ if $k$ is a leaf (no node has the parent $k$), and its
candidate adjacencies otherwise. The weight $w_{k,e}$ of an adjacency $e$ at $k$ is $a / b$ for
the first entry of $E_k$ naming $e$, and $0$ if there is none (a weight in $[0, 1]$). A set of
adjacencies is consistent when no extremity lies in two of them, and a labeling $\lambda$ keeps
the genome at every leaf and takes a consistent set $\lambda(k) \subseteq \mathrm{adj}(k)$ at
every other node. Finally

$$D(\lambda) = \sum_{k} \sum_{e \in A}
  \bigl(\alpha (1 - p_{k,e}) w_{k,e} + (1 - \alpha) c_{k,e}\bigr),$$

where $A = \bigcup_k \mathrm{adj}(k)$, $p_{k,e}$ is $1$ if $e \in \lambda(k)$ and $0$ otherwise,
and $c_{k,e}$ is $1$ if $k$ has a parent $u$ and exactly one of $\lambda(u)$ and $\lambda(k)$
contains $e$, and $0$ otherwise.

Source: [N. Luhmann, M. Lafond, A. Thévenin, A. Ouangraoua, R. Wittler and C. Chauve,
*The SCJ small parsimony problem for weighted gene adjacencies (Extended version)*
(Theorem 1, p. 3; appendix, pp. 12–14)][luhmann2016scj], which states it for every
$\alpha > 33/34$ in Theorem 1 and for every $\alpha$ with $33/34 < \alpha < 1$ in the appendix
(p. 12). The source fixes no encoding of instances. -/
public theorem_wanted weightedSCJDec_npHard (α : ℝ) (hα₁ : 33 / 34 < α) (hα₂ : α < 1) :
    Cslib.Complexity.NPHard (weightedSCJDec α)

/-! ### Running times on the unit-cost real RAM -/

open Cslib.Computability Domains.Biology.Phylogenetics.WeightedSCJParsimony.Cost

/-- **Single-edge components in linear time.** There are a program of the unit-cost real RAM and
a natural number $C$ with the following property. Let $\alpha \in [0, 1]$, let $(N, L)$ be finite
data, node $k$ of $L$ being a pair $(q_k, E_k)$ of a parent index and a list $E_k$ of entries
$((x, y), (a, b))$ of two extremities and two natural numbers, and let $e$ be an adjacency.
Assume that the data are well formed (there is a node, $q_k < k$ for every node $k > 0$,
$a \le b$ in every entry and every leaf's genome is consistent), clean (every entry names an
adjacency of two distinct markers below $N$ and no two entries of a node name the same one) and
without unary nodes (every node that is the parent of some node is the parent of at least two),
and that the adjacencies of every node lie in $\{e\}$. Then the program, started at instruction
$0$ on the memory `Cost.input` of $\alpha$ and the data, halts within $C n$ steps, $n$ the number
of leaves, and its final memory is an output for $\alpha$ and the data (`Cost.Outputs`): word $0$
holds the least weighted SCJ objective and the following words an optimal labeling.

The unit-cost real RAM `Cslib.Computability.RealExpRAM` runs a finite list of instructions on
memory words holding real numbers (load a natural number, read and write through an address
word, add, subtract, multiply, divide, exponentiate, branch on a comparison, halt), one step
per instruction. The hypotheses beyond the source's: clean data, since repeated or ignored
entries are not part of the source's instances; no unary nodes, since the source's bound counts
leaves; weights $a / b$, the data's encoding of the source's real weights.

Source: [N. Luhmann, M. Lafond, A. Thévenin, A. Ouangraoua, R. Wittler and C. Chauve,
*The SCJ small parsimony problem for weighted gene adjacencies (Extended version)*
(§3.3, p. 4)][luhmann2016scj], which states that a conflict-free component of the global
adjacency graph, two vertices joined by one edge, is solved in time $O(n)$ for a tree with $n$
leaves, counting operations on real costs, and fixes no machine model. -/
public theorem_wanted singleEdge_unit_cost : ∃ (code : List RealExpRAM.Instruction) (C : ℕ),
    ∀ (α : ℝ), 0 ≤ α → α ≤ 1 → ∀ (r : RawInstance) (e : Sym2 (Fin r.1 × Bool)),
      r.WellFormed → Clean r → NoUnary r.toInstance → (∀ k, r.toInstance.adj k ⊆ {e}) →
        ∃ mem, RealExpRAM.run code (C * leafCount r.toInstance) 0 (input α r) = some mem ∧
          Outputs α r mem

open Classical in
/-- **Weighted SCJ labeling in fixed-parameter time.** There are a program of the unit-cost real
RAM and a natural number $C$ with the following property. Let $\alpha \in [0, 1]$ and let
$(N, L)$ be finite data, node $k$ of $L$ being a pair $(q_k, E_k)$ of a parent index and a list
$E_k$ of entries $((x, y), (a, b))$ of two extremities and two natural numbers. Assume that the
data are well formed (there is a node, $q_k < k$ for every node $k > 0$, $a \le b$ in every
entry and every leaf's genome is consistent), clean (every entry names an adjacency of two
distinct markers below $N$ and no two entries of a node name the same one) and without unary
nodes (every node that is the parent of some node is the parent of at least two). Then the
program, started at instruction $0$ on the memory `Cost.input` of $\alpha$ and the data, halts
within

$$C \, n \, (N + 1) \, (1 + D)^{2M}$$

steps and its final memory is an output for $\alpha$ and the data (`Cost.Outputs`): word $0$
holds the least weighted SCJ objective and the following words an optimal labeling. Here $n$ is
the number of leaves, $D$ the maximum degree of the global adjacency graph of the instance of
the data (two distinct extremities adjacent when they form a candidate adjacency of a node that
is not a leaf) and $M$ the largest number of extremities of a connected component of that graph
with at least three extremities, $0$ if there is none (`Cost.conflictSize`).

The unit-cost real RAM `Cslib.Computability.RealExpRAM` runs a finite list of instructions on
memory words holding real numbers (load a natural number, read and write through an address
word, add, subtract, multiply, divide, exponentiate, branch on a comparison, halt), one step
per instruction. The hypotheses beyond the source's: clean data, since repeated or ignored
entries are not part of the source's instances; no unary nodes, since the source's bound counts
leaves; weights $a / b$, the data's encoding of the source's real weights. The factor $N + 1$ in
place of $N$ keeps the bound positive for data without markers.

Source: [N. Luhmann, M. Lafond, A. Thévenin, A. Ouangraoua, R. Wittler and C. Chauve,
*The SCJ small parsimony problem for weighted gene adjacencies (Extended version)*
(§3.3, §3.4 and Theorem 3, p. 4)][luhmann2016scj], which states the time bound
$O(n N (1 + D)^{2M})$ for its adaptation of the Sankoff–Rousseau dynamic program, with $D$ the
largest vertex degree and $M$ the largest number of vertices of a conflicting component,
counting operations on real costs, and fixes no machine model. -/
public theorem_wanted unit_cost : ∃ (code : List RealExpRAM.Instruction) (C : ℕ),
    ∀ (α : ℝ), 0 ≤ α → α ≤ 1 → ∀ r : RawInstance,
      r.WellFormed → Clean r → NoUnary r.toInstance →
        ∃ mem, RealExpRAM.run code (C * leafCount r.toInstance * (r.1 + 1) *
            (1 + r.toInstance.adjacencyGraph.maxDegree) ^ (2 * conflictSize r.toInstance)) 0
            (input α r) = some mem ∧ Outputs α r mem

end WantedExt.Biology.Phylogenetics.WeightedSCJParsimonyWanted
