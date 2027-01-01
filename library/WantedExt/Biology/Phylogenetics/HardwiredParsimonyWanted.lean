/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Phylogenetics.HardwiredParsimonyDecision
public import CSLibExt.Computability.Complexity.Defs
public import WantedExt.Complexity.KeyTheorems.ParameterizedWanted

public section

/-!
# Complexity of the hardwired parsimony score

Fischer, van Iersel, Kelk and Scornavacca derive from the equality of the hardwired parsimony
score with a minimum multiterminal cut (proved in
`CSLibExt.Bioinformatics.Phylogenetics.HardwiredParsimony`) the complexity of computing the score.
This module states, for rooted and for unrooted phylogenetic networks given by network codes
(`CSLibExt.Bioinformatics.Phylogenetics.HardwiredParsimonyDecision`):

* for characters with two states, the score is computable in polynomial time (their
  Corollary 3.2: `exists_polyTime_rootedHardwiredScore_two`,
  `exists_polyTime_unrootedHardwiredScore_two`);
* for characters with `p ≥ 3` states, deciding whether the score is at most a given bound is
  NP-hard (their Corollary 3.3: `rootedHardwiredParsimonyDec_npHard`,
  `unrootedHardwiredParsimonyDec_npHard`);
* for characters with `p ≥ 3` states, the problem is APX-hard (their Corollary 3.3), stated as a
  cost-preserving reduction from minimum multiterminal cut with three terminals, on instances in
  which every vertex is a terminal or meets an edge: polynomial-time maps of instances and of
  solutions under which the score is at most the cost of every terminal labelling and every
  solution maps to a terminal labelling of at most its cost (`rootedHardwiredScore_apxHard`,
  `unrootedHardwiredScore_apxHard`);
* for characters with `p ≥ 3` states, if P ≠ NP, there is a ratio `1 + ε` with `ε > 0` that no
  polynomial-time algorithm returning extensions achieves (their Corollary 3.3:
  `rootedHardwiredScore_not_approximable`, `unrootedHardwiredScore_not_approximable`);
* deciding whether the score is at most `k`, with the number `p` of states part of the input, is
  fixed-parameter tractable in `k` alone, by one algorithm for every `p` (their Corollary 3.4:
  `fpt_rootedHardwiredParsimonyParam`, `fpt_unrootedHardwiredParsimonyParam`), with
  fixed-parameter tractability in the padded-input form of
  `MetaMathlibExt.Complexity.KeyTheorems.Parameterized.FPT`;
* polynomial-time algorithms return extensions with at most `1.3438` times the score, with the
  number `p` of states part of the input, and at most `12/11` times the score for `p = 3` (their
  Corollary 3.4: `exists_polyTime_rootedHardwiredScore_approx`,
  `exists_polyTime_unrootedHardwiredScore_approx`,
  `exists_polyTime_rootedHardwiredScore_three_approx`,
  `exists_polyTime_unrootedHardwiredScore_three_approx`).

An algorithm returns a list of states for the nodes that are not leaves, read with the states of
the leaves as an assignment to all nodes (`NetworkCode.assignment`). The ratios compare its number
of changed edges with that of every extension. A terminal labelling of a multiway cut instance and
its cost are `IsMultiwayLabelling` and `multiwayCutCost`. The classes
`Cslib.Complexity.Classes.APX` and `Cslib.Complexity.Classes.PTAS` are classes of maximization
problems, so APX-hardness is stated through the reduction above rather than through these classes.

## References

* [M. Fischer, L. van Iersel, S. Kelk and C. Scornavacca, *On computing the maximum parsimony
  score of a phylogenetic network*][fischer2014parsimony]
-/

namespace WantedExt.Biology.Phylogenetics.HardwiredParsimonyWanted

open Cslib.Bioinformatics.Phylogenetics.HardwiredParsimony
open MetaMathlibExt.Complexity.KeyTheorems.Parameterized
open MetaMathlibExt.ComplexityTheory (IsPolyTime P NP)
open MetaMathlibExt.Complexity.NPComplete.MultiwayCut (MultiwayCutInstance)

/-- **Binary hardwired parsimony on rooted networks in polynomial time.** There is a function $f$
from network codes to natural numbers, computable in polynomial time for the canonical bitstring
encodings, with the following property. For every network code $(m, n, A, c)$ such that every
entry $(a, b)$ of $A$ satisfies $a, b < m + n$ and $a \neq b$, the arcs from $a$ to $b$ for the
entries $(a, b)$ of $A$ form a rooted phylogenetic network whose leaves are the nodes
$m, \dots, m + n - 1$, and the list $c$ has $n$ entries, each $0$ or $1$, the value
$f(m, n, A, c)$ is the hardwired parsimony score of this network for the character that gives the
leaf $m + j$ the state $c_j$: the least number of arcs whose two ends receive different states,
over the state assignments to all nodes that agree with the character on the leaves.

Source: [M. Fischer, L. van Iersel, S. Kelk and C. Scornavacca, *On computing the maximum
parsimony score of a phylogenetic network* (Corollary 3.2, p. 7)][fischer2014parsimony], which
shows, by reading the score as a minimum $s$-$t$ cut, that for two-state characters the hardwired
score of a rooted or unrooted phylogenetic network is computable in polynomial time. -/
public theorem_wanted exists_polyTime_rootedHardwiredScore_two :
    ∃ f : NetworkCode → ℕ, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
      ∀ (c : NetworkCode) (h : c.EdgesValid) (hs : c.StatesValid 2),
        IsRootedPhylogeneticNetwork (c.src h) (c.tgt h) →
          (f c : WithTop ℕ) = hardwiredScore (c.multigraph h) (c.character hs)

/-- **Binary hardwired parsimony on unrooted networks in polynomial time.** There is a function
$f$ from network codes to natural numbers, computable in polynomial time for the canonical
bitstring encodings, with the following property. For every network code $(m, n, A, c)$ such that
every entry $(a, b)$ of $A$ satisfies $a, b < m + n$ and $a \neq b$, the edges joining $a$ and $b$
for the entries $(a, b)$ of $A$ form an unrooted phylogenetic network whose leaves are the nodes
$m, \dots, m + n - 1$, and the list $c$ has $n$ entries, each $0$ or $1$, the value
$f(m, n, A, c)$ is the hardwired parsimony score of this network for the character that gives the
leaf $m + j$ the state $c_j$: the least number of edges whose two ends receive different states,
over the state assignments to all nodes that agree with the character on the leaves.

Source: [M. Fischer, L. van Iersel, S. Kelk and C. Scornavacca, *On computing the maximum
parsimony score of a phylogenetic network* (Corollary 3.2, p. 7)][fischer2014parsimony], which
shows, by reading the score as a minimum $s$-$t$ cut, that for two-state characters the hardwired
score of a rooted or unrooted phylogenetic network is computable in polynomial time. -/
public theorem_wanted exists_polyTime_unrootedHardwiredScore_two :
    ∃ f : NetworkCode → ℕ, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
      ∀ (c : NetworkCode) (h : c.EdgesValid) (hs : c.StatesValid 2),
        IsUnrootedPhylogeneticNetwork (c.multigraph h) →
          (f c : WithTop ℕ) = hardwiredScore (c.multigraph h) (c.character hs)

/-- **Hardwired parsimony on rooted networks is NP-hard for three or more states.** For every
natural number $p \ge 3$, every decision problem in NP has a polynomial-time many-one reduction to
the following decision problem: accept a bitstring exactly when it decodes, under the canonical
bitstring encoding, to a pair $((m, n, A, c), K)$ of a network code and a natural number such that
every entry $(a, b)$ of $A$ satisfies $a, b < m + n$ and $a \neq b$, the arcs from $a$ to $b$ for
the entries $(a, b)$ of $A$ form a rooted phylogenetic network whose leaves are the nodes
$m, \dots, m + n - 1$, the list $c$ has $n$ entries, each less than $p$, and the hardwired
parsimony score of this network for the character that gives the leaf $m + j$ the state $c_j$ is
at most $K$.

Source: [M. Fischer, L. van Iersel, S. Kelk and C. Scornavacca, *On computing the maximum
parsimony score of a phylogenetic network* (Corollary 3.3, pp. 7–8)][fischer2014parsimony], which
shows, by a reduction from Multiterminal Cut, that finding the hardwired score of a rooted or an
unrooted phylogenetic network is NP-hard once characters may take three or more states; the source
does not say whether its reduction is many-one. -/
public theorem_wanted rootedHardwiredParsimonyDec_npHard (p : ℕ) (hp : 3 ≤ p) :
    Cslib.Complexity.NPHard (rootedHardwiredParsimonyDec p)

/-- **Hardwired parsimony on unrooted networks is NP-hard for three or more states.** For every
natural number $p \ge 3$, every decision problem in NP has a polynomial-time many-one reduction to
the following decision problem: accept a bitstring exactly when it decodes, under the canonical
bitstring encoding, to a pair $((m, n, A, c), K)$ of a network code and a natural number such that
every entry $(a, b)$ of $A$ satisfies $a, b < m + n$ and $a \neq b$, the edges joining $a$ and $b$
for the entries $(a, b)$ of $A$ form an unrooted phylogenetic network whose leaves are the nodes
$m, \dots, m + n - 1$, the list $c$ has $n$ entries, each less than $p$, and the hardwired
parsimony score of this network for the character that gives the leaf $m + j$ the state $c_j$ is
at most $K$.

Source: [M. Fischer, L. van Iersel, S. Kelk and C. Scornavacca, *On computing the maximum
parsimony score of a phylogenetic network* (Corollary 3.3, pp. 7–8)][fischer2014parsimony], which
shows, by a reduction from Multiterminal Cut, that finding the hardwired score of a rooted or an
unrooted phylogenetic network is NP-hard once characters may take three or more states; the source
does not say whether its reduction is many-one. -/
public theorem_wanted unrootedHardwiredParsimonyDec_npHard (p : ℕ) (hp : 3 ≤ p) :
    Cslib.Complexity.NPHard (unrootedHardwiredParsimonyDec p)

/-- **APX-hardness of hardwired parsimony on rooted networks.** For every natural number
$p \ge 3$ there are a function $f$ from multiway cut instances to network codes and a function $g$
from pairs of a multiway cut instance and a list of natural numbers to lists of natural numbers,
both computable in polynomial time for the canonical bitstring encodings, with the following
property. Let $i = (n, E, T, K)$ be a well-formed multiway cut instance, in which $E$ lists each
edge of a simple undirected graph on the vertices $0, \dots, n - 1$ once and $T$ is a list of
distinct vertices, with exactly three terminals $t_0, t_1, t_2$ and in which every vertex is a
terminal or an end of an entry of $E$, and let $f(i) = (m, n', A, c)$.
Then every entry $(a, b)$ of $A$ satisfies $a, b < m + n'$ and $a \neq b$, the list $c$ has $n'$
entries, each less than $p$, and the arcs from $a$ to $b$ for the entries $(a, b)$ of $A$ form
a rooted phylogenetic network whose leaves are the nodes $m, \dots, m + n' - 1$. For every terminal
labelling $\ell$ of $i$, a list of $n$ labels, each less than $3$, that gives the terminal $t_r$ the
label $r$, the hardwired parsimony score of this network for the character that gives the leaf
$m + j$ the state $c_j$ is at most the number of entries of $E$ whose ends get different labels
under $\ell$. For every list $L$ of $m$ natural numbers, each less than $p$, the list $g(i, L)$ is
a terminal labelling of $i$, and the number of entries of $E$ whose ends get different labels under
it is at most the number of arcs whose two ends receive different states under the assignment
that gives the node $q < m$ the state $L_q$ and the leaf $m + j$ the state $c_j$.
Here no vertex other than a terminal is isolated: a terminal labelling lists every vertex, and
isolated vertices that are not terminals change no cost.

Source: [M. Fischer, L. van Iersel, S. Kelk and C. Scornavacca, *On computing the maximum
parsimony score of a phylogenetic network* (Corollary 3.3, pp. 7–8)][fischer2014parsimony], which
shows that the problem is APX-hard once characters may take three or more states, for rooted and
for unrooted networks, through a reduction from Multiterminal Cut, a problem that it notes is
APX-hard as soon as there are at least three terminals. -/
public theorem_wanted rootedHardwiredScore_apxHard (p : ℕ) (hp : 3 ≤ p) :
    ∃ (f : MultiwayCutInstance → NetworkCode) (g : MultiwayCutInstance × List ℕ → List ℕ),
      IsPolyTime f ∧ IsPolyTime g ∧
        ∀ i : MultiwayCutInstance,
          MetaMathlibExt.Complexity.NPComplete.MultiwayCut.WellFormed i → i.2.2.1.length = 3 →
            (∀ v < i.1, v ∈ i.2.2.1 ∨ ∃ e ∈ i.2.1, e.1 = v ∨ e.2 = v) →
            ∃ (h : (f i).EdgesValid) (hs : (f i).StatesValid p),
              IsRootedPhylogeneticNetwork ((f i).src h) ((f i).tgt h) ∧
              (∀ ℓ : List ℕ, IsMultiwayLabelling i ℓ →
                hardwiredScore ((f i).multigraph h) ((f i).character hs) ≤
                  (multiwayCutCost i ℓ : WithTop ℕ)) ∧
              ∀ L : List ℕ, L.length = (f i).1 → (∀ s ∈ L, s < p) →
                IsMultiwayLabelling i (g (i, L)) ∧
                  multiwayCutCost i (g (i, L)) ≤
                    changeCount ((f i).multigraph h) ((f i).assignment L)

/-- **APX-hardness of hardwired parsimony on unrooted networks.** For every natural number
$p \ge 3$ there are a function $f$ from multiway cut instances to network codes and a function $g$
from pairs of a multiway cut instance and a list of natural numbers to lists of natural numbers,
both computable in polynomial time for the canonical bitstring encodings, with the following
property. Let $i = (n, E, T, K)$ be a well-formed multiway cut instance, in which $E$ lists each
edge of a simple undirected graph on the vertices $0, \dots, n - 1$ once and $T$ is a list of
distinct vertices, with exactly three terminals $t_0, t_1, t_2$ and in which every vertex is a
terminal or an end of an entry of $E$, and let $f(i) = (m, n', A, c)$.
Then every entry $(a, b)$ of $A$ satisfies $a, b < m + n'$ and $a \neq b$, the list $c$ has $n'$
entries, each less than $p$, and the edges joining $a$ and $b$ for the entries $(a, b)$ of $A$ form
an unrooted phylogenetic network whose leaves are the nodes $m, \dots, m + n' - 1$. For every
terminal labelling $\ell$ of $i$, a list of $n$ labels, each less than $3$, that gives the terminal
$t_r$ the label $r$, the hardwired parsimony score of this network for the character that gives
the leaf $m + j$ the state $c_j$ is at most the number of entries of $E$ whose ends get different
labels under $\ell$. For every list $L$ of $m$ natural numbers, each less than $p$, the list
$g(i, L)$ is a terminal labelling of $i$, and the number of entries of $E$ whose ends get different
labels under it is at most the number of edges whose two ends receive different states under the
assignment that gives the node $q < m$ the state $L_q$ and the leaf $m + j$ the state $c_j$.
Here no vertex other than a terminal is isolated: a terminal labelling lists every vertex, and
isolated vertices that are not terminals change no cost.

Source: [M. Fischer, L. van Iersel, S. Kelk and C. Scornavacca, *On computing the maximum
parsimony score of a phylogenetic network* (Corollary 3.3, pp. 7–8)][fischer2014parsimony], which
shows that the problem is APX-hard once characters may take three or more states, for rooted and
for unrooted networks, through a reduction from Multiterminal Cut, a problem that it notes is
APX-hard as soon as there are at least three terminals. -/
public theorem_wanted unrootedHardwiredScore_apxHard (p : ℕ) (hp : 3 ≤ p) :
    ∃ (f : MultiwayCutInstance → NetworkCode) (g : MultiwayCutInstance × List ℕ → List ℕ),
      IsPolyTime f ∧ IsPolyTime g ∧
        ∀ i : MultiwayCutInstance,
          MetaMathlibExt.Complexity.NPComplete.MultiwayCut.WellFormed i → i.2.2.1.length = 3 →
            (∀ v < i.1, v ∈ i.2.2.1 ∨ ∃ e ∈ i.2.1, e.1 = v ∨ e.2 = v) →
            ∃ (h : (f i).EdgesValid) (hs : (f i).StatesValid p),
              IsUnrootedPhylogeneticNetwork ((f i).multigraph h) ∧
              (∀ ℓ : List ℕ, IsMultiwayLabelling i ℓ →
                hardwiredScore ((f i).multigraph h) ((f i).character hs) ≤
                  (multiwayCutCost i ℓ : WithTop ℕ)) ∧
              ∀ L : List ℕ, L.length = (f i).1 → (∀ s ∈ L, s < p) →
                IsMultiwayLabelling i (g (i, L)) ∧
                  multiwayCutCost i (g (i, L)) ≤
                    changeCount ((f i).multigraph h) ((f i).assignment L)

/-- **Inapproximability of hardwired parsimony on rooted networks.** For every natural
number $p \ge 3$, if $\mathrm{P} \neq \mathrm{NP}$, then there is a rational number
$\varepsilon > 0$ such that no function $f$ from network codes to lists of natural numbers,
computable in polynomial time for the canonical bitstring encodings, has the following
property. For every network code $(m, n, A, c)$ such that every entry $(a, b)$ of $A$ satisfies
$a, b < m + n$ and $a \neq b$, the arcs from $a$ to $b$ for the entries $(a, b)$ of $A$ form
a rooted phylogenetic network whose leaves are the nodes $m, \dots, m + n - 1$, and the list $c$
has $n$ entries, each less than $p$, the list $L = f(m, n, A, c)$ has $m$ entries, each less than
$p$, and the assignment giving the node $i < m$ the state $L_i$ and the leaf $m + j$ the state
$c_j$ has at most $1 + \varepsilon$ times as many arcs whose two ends receive different states
as every extension of the character, a state assignment to all nodes with states less than $p$
that gives the leaf $m + j$ the state $c_j$.

Source: [M. Fischer, L. van Iersel, S. Kelk and C. Scornavacca, *On computing the maximum
parsimony score of a phylogenetic network* (Corollary 3.3, pp. 7–8)][fischer2014parsimony], which
shows, by a reduction from Multiterminal Cut, that the problem is APX-hard once characters may
take three or more states, for rooted and for unrooted networks. -/
public theorem_wanted rootedHardwiredScore_not_approximable (p : ℕ) (hp : 3 ≤ p) :
    P ≠ NP → ∃ ε : ℚ, 0 < ε ∧
      ¬ ∃ f : NetworkCode → List ℕ, IsPolyTime f ∧
        ∀ (c : NetworkCode) (h : c.EdgesValid) (hs : c.StatesValid p),
          IsRootedPhylogeneticNetwork (c.src h) (c.tgt h) →
            (f c).length = c.1 ∧ (∀ a ∈ f c, a < p) ∧
              ∀ τ : Fin c.1 ⊕ Fin c.2.1 → Fin p, IsExtension (c.character hs) τ →
                (changeCount (c.multigraph h) (c.assignment (f c)) : ℚ) ≤
                  (1 + ε) * changeCount (c.multigraph h) τ

/-- **Inapproximability of hardwired parsimony on unrooted networks.** For every natural
number $p \ge 3$, if $\mathrm{P} \neq \mathrm{NP}$, then there is a rational number
$\varepsilon > 0$ such that no function $f$ from network codes to lists of natural numbers,
computable in polynomial time for the canonical bitstring encodings, has the following
property. For every network code $(m, n, A, c)$ such that every entry $(a, b)$ of $A$ satisfies
$a, b < m + n$ and $a \neq b$, the edges joining $a$ and $b$ for the entries $(a, b)$ of $A$ form
an unrooted phylogenetic network whose leaves are the nodes $m, \dots, m + n - 1$, and the list $c$
has $n$ entries, each less than $p$, the list $L = f(m, n, A, c)$ has $m$ entries, each less than
$p$, and the assignment giving the node $i < m$ the state $L_i$ and the leaf $m + j$ the state
$c_j$ has at most $1 + \varepsilon$ times as many edges whose two ends receive different states
as every extension of the character, a state assignment to all nodes with states less than $p$
that gives the leaf $m + j$ the state $c_j$.

Source: [M. Fischer, L. van Iersel, S. Kelk and C. Scornavacca, *On computing the maximum
parsimony score of a phylogenetic network* (Corollary 3.3, pp. 7–8)][fischer2014parsimony], which
shows, by a reduction from Multiterminal Cut, that the problem is APX-hard once characters may
take three or more states, for rooted and for unrooted networks. -/
public theorem_wanted unrootedHardwiredScore_not_approximable (p : ℕ) (hp : 3 ≤ p) :
    P ≠ NP → ∃ ε : ℚ, 0 < ε ∧
      ¬ ∃ f : NetworkCode → List ℕ, IsPolyTime f ∧
        ∀ (c : NetworkCode) (h : c.EdgesValid) (hs : c.StatesValid p),
          IsUnrootedPhylogeneticNetwork (c.multigraph h) →
            (f c).length = c.1 ∧ (∀ a ∈ f c, a < p) ∧
              ∀ τ : Fin c.1 ⊕ Fin c.2.1 → Fin p, IsExtension (c.character hs) τ →
                (changeCount (c.multigraph h) (c.assignment (f c)) : ℚ) ≤
                  (1 + ε) * changeCount (c.multigraph h) τ

/-- **Fixed-parameter tractability of hardwired parsimony on rooted networks.** Consider the
problem that answers, for a bitstring $x$ and a natural number $k$, whether $x$ decodes, under the
canonical bitstring encoding, to a pair $(p, (m, n, A, c))$ of a natural number $p$ and a network
code such that every entry $(a, b)$ of $A$ satisfies $a, b < m + n$ and $a \neq b$, the arcs from
$a$ to $b$ for the entries $(a, b)$ of $A$ form a rooted phylogenetic network whose leaves are the
nodes $m, \dots, m + n - 1$, the list $c$ has $n$ entries, each less than $p$, and the hardwired
parsimony score of this network for the character that gives the leaf $m + j$ the state $c_j$ is
at most $k$. This problem is fixed-parameter tractable in $k$ alone, the number $p$ of states
being part of the input: there are a computable function $g : \mathbb{N} \to \mathbb{N}$ and a
function $D$ from pairs of bitstrings to booleans, computable in polynomial time, both the same for
every $p$, such that its answer on $(x, k)$ is $D(x, 1^{g(k)})$ for every bitstring $x$ and every
natural number $k$, where $1^{g(k)}$ is the list of $g(k)$ booleans all equal to true.

Source: [M. Fischer, L. van Iersel, S. Kelk and C. Scornavacca, *On computing the maximum
parsimony score of a phylogenetic network* (Corollary 3.4, p. 8)][fischer2014parsimony], which
shows, through the fixed-parameter algorithms for Multicut, that for characters with any number
$p$ of states the hardwired score of a phylogenetic network can be found in fixed-parameter time
when the score itself is the parameter. -/
public theorem_wanted fpt_rootedHardwiredParsimonyParam :
    FPT rootedHardwiredParsimonyParam

/-- **Fixed-parameter tractability of hardwired parsimony on unrooted networks.** Consider the
problem that answers, for a bitstring $x$ and a natural number $k$, whether $x$ decodes, under the
canonical bitstring encoding, to a pair $(p, (m, n, A, c))$ of a natural number $p$ and a network
code such that every entry $(a, b)$ of $A$ satisfies $a, b < m + n$ and $a \neq b$, the edges
joining $a$ and $b$ for the entries $(a, b)$ of $A$ form an unrooted phylogenetic network whose
leaves are the nodes $m, \dots, m + n - 1$, the list $c$ has $n$ entries, each less than $p$, and
the hardwired parsimony score of this network for the character that gives the leaf $m + j$ the
state $c_j$ is at most $k$. This problem is fixed-parameter tractable in $k$ alone, the number $p$
of states being part of the input: there are a computable function $g : \mathbb{N} \to \mathbb{N}$
and a function $D$ from pairs of bitstrings to booleans, computable in polynomial time, both the
same for every $p$, such that its answer on $(x, k)$ is $D(x, 1^{g(k)})$ for every bitstring $x$
and every natural number $k$, where $1^{g(k)}$ is the list of $g(k)$ booleans all equal to true.

Source: [M. Fischer, L. van Iersel, S. Kelk and C. Scornavacca, *On computing the maximum
parsimony score of a phylogenetic network* (Corollary 3.4, p. 8)][fischer2014parsimony], which
shows, through the fixed-parameter algorithms for Multicut, that for characters with any number
$p$ of states the hardwired score of a phylogenetic network can be found in fixed-parameter time
when the score itself is the parameter. -/
public theorem_wanted fpt_unrootedHardwiredParsimonyParam :
    FPT unrootedHardwiredParsimonyParam

/-- **Approximation of hardwired parsimony on rooted networks within $1.3438$.** There is a
function $f$, computable in polynomial time for the canonical bitstring encodings, from pairs
$(p, (m, n, A, c))$ of a natural number and a network code to lists of natural numbers, with the
following property. For every natural number $p \ge 1$ and every network code $(m, n, A, c)$ such
that every entry $(a, b)$ of $A$ satisfies $a, b < m + n$ and $a \neq b$, the arcs from $a$ to $b$
for the entries $(a, b)$ of $A$ form a rooted phylogenetic network whose leaves are the nodes
$m, \dots, m + n - 1$, and the list $c$ has $n$ entries, each less than $p$, the list
$L = f(p, (m, n, A, c))$ has $m$ entries, each less than $p$, and the assignment giving the node
$i < m$ the state $L_i$ and the leaf $m + j$ the state $c_j$ has at most $1.3438$ times as many
arcs whose two ends receive different states as every extension of the character, a state
assignment to all nodes with states less than $p$ that gives the leaf $m + j$ the state $c_j$.
Here $p \ge 1$: with no state at all, a network with a node that is not a leaf has no extension.

Source: [M. Fischer, L. van Iersel, S. Kelk and C. Scornavacca, *On computing the maximum
parsimony score of a phylogenetic network* (Corollary 3.4, p. 8; Table 7.1,
p. 26)][fischer2014parsimony], which obtains, through Theorem 3.1, from approximation
algorithms for multiterminal cut, polynomial-time algorithms that approximate the hardwired score
of a phylogenetic network within the ratio $1.3438$ for every number of states and within $12/11$
for three states. -/
public theorem_wanted exists_polyTime_rootedHardwiredScore_approx :
    ∃ f : ℕ × NetworkCode → List ℕ, IsPolyTime f ∧
      ∀ (p : ℕ), 0 < p → ∀ (c : NetworkCode) (h : c.EdgesValid) (hs : c.StatesValid p),
        IsRootedPhylogeneticNetwork (c.src h) (c.tgt h) →
          (f (p, c)).length = c.1 ∧ (∀ a ∈ f (p, c), a < p) ∧
            ∀ τ : Fin c.1 ⊕ Fin c.2.1 → Fin p, IsExtension (c.character hs) τ →
              10000 * changeCount (c.multigraph h) (c.assignment (f (p, c))) ≤
                13438 * changeCount (c.multigraph h) τ

/-- **Approximation of hardwired parsimony on rooted networks within $12/11$ for three states.**
There is a function $f$, computable in polynomial time for the canonical bitstring encodings, from
network codes to lists of natural numbers, with the following property. For every network code
$(m, n, A, c)$ such that every entry $(a, b)$ of $A$ satisfies $a, b < m + n$ and $a \neq b$, the
arcs from $a$ to $b$ for the entries $(a, b)$ of $A$ form a rooted phylogenetic network
whose leaves are the nodes $m, \dots, m + n - 1$, and the list $c$ has $n$ entries, each less than
$3$, the list $L = f(m, n, A, c)$ has $m$ entries, each less than $3$, and the assignment giving
the node $i < m$ the state $L_i$ and the leaf $m + j$ the state $c_j$ has at most $12/11$ times as
many arcs whose two ends receive different states as every extension of the character, a
state assignment to all nodes with states less than $3$ that gives the leaf $m + j$ the state
$c_j$.

Source: [M. Fischer, L. van Iersel, S. Kelk and C. Scornavacca, *On computing the maximum
parsimony score of a phylogenetic network* (Corollary 3.4, p. 8; Table 7.1,
p. 26)][fischer2014parsimony], which obtains, through Theorem 3.1, from approximation
algorithms for multiterminal cut, polynomial-time algorithms that approximate the hardwired score
of a phylogenetic network within the ratio $1.3438$ for every number of states and within $12/11$
for three states. -/
public theorem_wanted exists_polyTime_rootedHardwiredScore_three_approx :
    ∃ f : NetworkCode → List ℕ, IsPolyTime f ∧
      ∀ (c : NetworkCode) (h : c.EdgesValid) (hs : c.StatesValid 3),
        IsRootedPhylogeneticNetwork (c.src h) (c.tgt h) →
          (f c).length = c.1 ∧ (∀ a ∈ f c, a < 3) ∧
            ∀ τ : Fin c.1 ⊕ Fin c.2.1 → Fin 3, IsExtension (c.character hs) τ →
              11 * changeCount (c.multigraph h) (c.assignment (f c)) ≤
                12 * changeCount (c.multigraph h) τ

/-- **Approximation of hardwired parsimony on unrooted networks within $1.3438$.** There is a
function $f$, computable in polynomial time for the canonical bitstring encodings, from pairs
$(p, (m, n, A, c))$ of a natural number and a network code to lists of natural numbers, with the
following property. For every natural number $p \ge 1$ and every network code $(m, n, A, c)$ such
that every entry $(a, b)$ of $A$ satisfies $a, b < m + n$ and $a \neq b$, the edges joining $a$
and $b$ for the entries $(a, b)$ of $A$ form an unrooted phylogenetic network whose leaves are the
nodes $m, \dots, m + n - 1$, and the list $c$ has $n$ entries, each less than $p$, the list
$L = f(p, (m, n, A, c))$ has $m$ entries, each less than $p$, and the assignment giving the node
$i < m$ the state $L_i$ and the leaf $m + j$ the state $c_j$ has at most $1.3438$ times as many
edges whose two ends receive different states as every extension of the character, a state
assignment to all nodes with states less than $p$ that gives the leaf $m + j$ the state $c_j$.
Here $p \ge 1$: with no state at all, a network with a node that is not a leaf has no extension.

Source: [M. Fischer, L. van Iersel, S. Kelk and C. Scornavacca, *On computing the maximum
parsimony score of a phylogenetic network* (Corollary 3.4, p. 8; Table 7.1,
p. 26)][fischer2014parsimony], which obtains, through Theorem 3.1, from approximation
algorithms for multiterminal cut, polynomial-time algorithms that approximate the hardwired score
of a phylogenetic network within the ratio $1.3438$ for every number of states and within $12/11$
for three states. -/
public theorem_wanted exists_polyTime_unrootedHardwiredScore_approx :
    ∃ f : ℕ × NetworkCode → List ℕ, IsPolyTime f ∧
      ∀ (p : ℕ), 0 < p → ∀ (c : NetworkCode) (h : c.EdgesValid) (hs : c.StatesValid p),
        IsUnrootedPhylogeneticNetwork (c.multigraph h) →
          (f (p, c)).length = c.1 ∧ (∀ a ∈ f (p, c), a < p) ∧
            ∀ τ : Fin c.1 ⊕ Fin c.2.1 → Fin p, IsExtension (c.character hs) τ →
              10000 * changeCount (c.multigraph h) (c.assignment (f (p, c))) ≤
                13438 * changeCount (c.multigraph h) τ

/-- **Approximation of hardwired parsimony on unrooted networks within $12/11$ for three states.**
There is a function $f$, computable in polynomial time for the canonical bitstring encodings, from
network codes to lists of natural numbers, with the following property. For every network code
$(m, n, A, c)$ such that every entry $(a, b)$ of $A$ satisfies $a, b < m + n$ and $a \neq b$, the
edges joining $a$ and $b$ for the entries $(a, b)$ of $A$ form an unrooted phylogenetic network
whose leaves are the nodes $m, \dots, m + n - 1$, and the list $c$ has $n$ entries, each less than
$3$, the list $L = f(m, n, A, c)$ has $m$ entries, each less than $3$, and the assignment giving
the node $i < m$ the state $L_i$ and the leaf $m + j$ the state $c_j$ has at most $12/11$ times as
many edges whose two ends receive different states as every extension of the character, a
state assignment to all nodes with states less than $3$ that gives the leaf $m + j$ the state
$c_j$.

Source: [M. Fischer, L. van Iersel, S. Kelk and C. Scornavacca, *On computing the maximum
parsimony score of a phylogenetic network* (Corollary 3.4, p. 8; Table 7.1,
p. 26)][fischer2014parsimony], which obtains, through Theorem 3.1, from approximation
algorithms for multiterminal cut, polynomial-time algorithms that approximate the hardwired score
of a phylogenetic network within the ratio $1.3438$ for every number of states and within $12/11$
for three states. -/
public theorem_wanted exists_polyTime_unrootedHardwiredScore_three_approx :
    ∃ f : NetworkCode → List ℕ, IsPolyTime f ∧
      ∀ (c : NetworkCode) (h : c.EdgesValid) (hs : c.StatesValid 3),
        IsUnrootedPhylogeneticNetwork (c.multigraph h) →
          (f c).length = c.1 ∧ (∀ a ∈ f c, a < 3) ∧
            ∀ τ : Fin c.1 ⊕ Fin c.2.1 → Fin 3, IsExtension (c.character hs) τ →
              11 * changeCount (c.multigraph h) (c.assignment (f c)) ≤
                12 * changeCount (c.multigraph h) τ

end WantedExt.Biology.Phylogenetics.HardwiredParsimonyWanted
