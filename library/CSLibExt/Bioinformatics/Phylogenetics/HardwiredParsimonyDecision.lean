/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.HardwiredParsimony
public import CSLibExt.Complexity.NPComplete.MultiwayCutDefs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Hardwired parsimony on encoded networks

Encoded inputs for the complexity statements about the hardwired parsimony score. A network code
`(m, n, A, c) : NetworkCode` lists `m` nodes that are not leaves, numbered `0, …, m - 1`, `n`
leaves, numbered `m, …, m + n - 1` (the leaf `m + j` carries the label `j`), the edges `A` as
pairs of node numbers, and the states `c` of the leaves. When the edges join distinct listed nodes
(`NetworkCode.EdgesValid`), the code gives arcs, from the first to the second entry of each pair
(`NetworkCode.src`, `NetworkCode.tgt`), and the multigraph of these edges
(`NetworkCode.multigraph`); when `c` lists `n` states below `p` (`NetworkCode.StatesValid`), it
gives a character with the states `0, …, p - 1` (`NetworkCode.character`).

The decision problems accept the bitstrings that decode, under the canonical bitstring encoding,
to a code of a rooted (`rootedHardwiredParsimonyDec`) or unrooted
(`unrootedHardwiredParsimonyDec`) phylogenetic network, with a `p`-state character, together with
a bound `K` at least the hardwired parsimony score. The parameterized problems
(`rootedHardwiredParsimonyParam`, `unrootedHardwiredParsimonyParam`) read the number `p` of states
as part of the input, together with the code, and take the bound as the parameter. A list of
states for the nodes that are not leaves gives, with the states of the leaves, an assignment of
natural numbers to all nodes (`NetworkCode.assignment`), the form in which approximation
algorithms return their solutions.

For multiway cut instances `(n, E, T, K)`, a terminal labelling gives each terminal its own index
and every vertex the index of some terminal, or `0` when there are no terminals
(`IsMultiwayLabelling`); its cost is the number of edges whose ends get different labels
(`multiwayCutCost`). These are the solutions and costs of the
minimum multiterminal cut problem, from which the hardness of hardwired parsimony is stated.

## References

* [M. Fischer, L. van Iersel, S. Kelk and C. Scornavacca, *On computing the maximum parsimony
  score of a phylogenetic network*][fischer2014parsimony]
-/

public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.Phylogenetics.HardwiredParsimony

open MetaMathlibExt
open MetaMathlibExt.Complexity.NPComplete.MultiwayCut (MultiwayCutInstance)

/-- **Network codes.** A network code is a tuple $(m, n, A, c)$ of natural numbers $m$ and $n$, a
list $A$ of pairs of natural numbers and a list $c$ of natural numbers. It is read as a network
with the $m + n$ nodes $0, \dots, m + n - 1$, of which $0, \dots, m - 1$ are the nodes that are
not leaves and $m + j$, for $j < n$, is the leaf with label $j$; with one edge for each entry
$(a, b)$ of $A$, from the node $a$ to the node $b$; and with the state $c_j$ at the leaf with label
$j$.

Source: introduced here, to encode the phylogenetic networks and characters of [M. Fischer,
L. van Iersel, S. Kelk and C. Scornavacca, *On computing the maximum parsimony score of a
phylogenetic network* (§2, pp. 3–4)][fischer2014parsimony]. -/
abbrev NetworkCode := ℕ × ℕ × List (ℕ × ℕ) × List ℕ

namespace NetworkCode

/-- **Valid edges of a network code.** The edges of a network code $(m, n, A, c)$ are valid when
every entry $(a, b)$ of $A$ satisfies $a < m + n$, $b < m + n$ and $a \neq b$.

Source: introduced here. -/
def EdgesValid (c : NetworkCode) : Prop :=
  ∀ e ∈ c.2.2.1, e.1 < c.1 + c.2.1 ∧ e.2 < c.1 + c.2.1 ∧ e.1 ≠ e.2

-- Unfolding valid edges.
theorem edgesValid_iff {c : NetworkCode} :
    c.EdgesValid ↔ ∀ e ∈ c.2.2.1, e.1 < c.1 + c.2.1 ∧ e.2 < c.1 + c.2.1 ∧ e.1 ≠ e.2 :=
  Iff.rfl

/-- **Valid states of a network code.** For a natural number $p$, the states of a network code
$(m, n, A, c)$ are valid when the list $c$ has $n$ entries, each less than $p$.

Source: introduced here. -/
def StatesValid (p : ℕ) (c : NetworkCode) : Prop :=
  c.2.2.2.length = c.2.1 ∧ ∀ s ∈ c.2.2.2, s < p

-- Unfolding valid states.
theorem statesValid_iff {p : ℕ} {c : NetworkCode} :
    c.StatesValid p ↔ c.2.2.2.length = c.2.1 ∧ ∀ s ∈ c.2.2.2, s < p :=
  Iff.rfl

/-- **Tails of the edges of a network code.** For a network code $(m, n, A, c)$ with valid edges,
the tail of the edge with index $i < |A|$ is the node $a$ of the entry $A_i = (a, b)$, as an
element of $\{0, \dots, m - 1\} \sqcup \{0, \dots, n - 1\}$: the node $a$ itself when $a < m$, and
the leaf label $a - m$ otherwise.

Source: introduced here. -/
def src (c : NetworkCode) (h : c.EdgesValid) (i : Fin c.2.2.1.length) : Fin c.1 ⊕ Fin c.2.1 :=
  finSumFinEquiv.symm ⟨(c.2.2.1.get i).1, (h _ (List.get_mem _ _)).1⟩

-- Unfolding the tails of the edges of a network code.
theorem src_def (c : NetworkCode) (h : c.EdgesValid) (i : Fin c.2.2.1.length) :
    c.src h i =
      finSumFinEquiv.symm ⟨(c.2.2.1.get i).1, (edgesValid_iff.1 h _ (List.get_mem _ _)).1⟩ := by
  simp only [src]

/-- **Heads of the edges of a network code.** For a network code $(m, n, A, c)$ with valid edges,
the head of the edge with index $i < |A|$ is the node $b$ of the entry $A_i = (a, b)$, as an
element of $\{0, \dots, m - 1\} \sqcup \{0, \dots, n - 1\}$: the node $b$ itself when $b < m$, and
the leaf label $b - m$ otherwise.

Source: introduced here. -/
def tgt (c : NetworkCode) (h : c.EdgesValid) (i : Fin c.2.2.1.length) : Fin c.1 ⊕ Fin c.2.1 :=
  finSumFinEquiv.symm ⟨(c.2.2.1.get i).2, (h _ (List.get_mem _ _)).2.1⟩

-- Unfolding the heads of the edges of a network code.
theorem tgt_def (c : NetworkCode) (h : c.EdgesValid) (i : Fin c.2.2.1.length) :
    c.tgt h i =
      finSumFinEquiv.symm ⟨(c.2.2.1.get i).2, (edgesValid_iff.1 h _ (List.get_mem _ _)).2.1⟩ := by
  simp only [tgt]

/-- **Multigraph of a network code.** For a network code $(m, n, A, c)$ with valid edges, the
edge-indexed multigraph with node set $\{0, \dots, m - 1\} \sqcup \{0, \dots, n - 1\}$, whose
second part holds the leaf labels, and with one edge for each index $i < |A|$, joining the tail
and the head of the entry $A_i$ (two distinct nodes, by validity).

Source: introduced here. -/
def multigraph (c : NetworkCode) (h : c.EdgesValid) :
    SimpleGraph.EdgeIndexedMultigraph (Fin c.1 ⊕ Fin c.2.1) (Fin c.2.2.1.length) where
  ends i := s(c.src h i, c.tgt h i)
  loopless i v hv := by
    obtain ⟨-, -, hne⟩ := h _ (List.get_mem c.2.2.1 i)
    have hst : c.src h i = c.tgt h i := by
      rcases Sym2.eq_iff.1 hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exact hne (congrArg Fin.val (finSumFinEquiv.symm.injective hst))

-- Ends of the edges of the multigraph of a network code.
@[simp]
theorem multigraph_ends (c : NetworkCode) (h : c.EdgesValid) (i : Fin c.2.2.1.length) :
    (c.multigraph h).ends i = s(c.src h i, c.tgt h i) := by
  simp only [multigraph]

/-- **Character of a network code.** For a natural number $p$ and a network code $(m, n, A, c)$
with valid states, the character that gives the leaf with label $j < n$ the state $c_j$, an element
of $\{0, \dots, p - 1\}$.

Source: introduced here. -/
def character {p : ℕ} (c : NetworkCode) (h : c.StatesValid p) (j : Fin c.2.1) : Fin p :=
  ⟨c.2.2.2.get ⟨j, by rw [h.1]; exact j.2⟩, h.2 _ (List.get_mem _ _)⟩

-- Unfolding the character of a network code.
theorem character_def {p : ℕ} (c : NetworkCode) (h : c.StatesValid p) (j : Fin c.2.1) :
    c.character h j = ⟨c.2.2.2.get ⟨j, by rw [(statesValid_iff.1 h).1]; exact j.2⟩,
      (statesValid_iff.1 h).2 _ (List.get_mem _ _)⟩ := by
  simp only [character]

/-- **State assignment given by a list of states.** For a network code $(m, n, A, c)$ and a list
$L$ of natural numbers, the assignment of natural numbers to the nodes
$\{0, \dots, m - 1\} \sqcup \{0, \dots, n - 1\}$ that gives the node $i < m$ the entry $L_i$ of $L$
and the leaf with label $j < n$ the entry $c_j$ of $c$, an entry missing from a list counting as
$0$.

Source: introduced here. -/
def assignment (c : NetworkCode) (L : List ℕ) : Fin c.1 ⊕ Fin c.2.1 → ℕ :=
  Sum.elim (fun i => L.getD i 0) (fun j => c.2.2.2.getD j 0)

-- Unfolding the state assignment given by a list.
theorem assignment_def (c : NetworkCode) (L : List ℕ) :
    c.assignment L =
      Sum.elim (fun i : Fin c.1 => L.getD i 0) (fun j : Fin c.2.1 => c.2.2.2.getD j 0) := by
  simp only [assignment]

-- State of a node that is not a leaf.
@[simp]
theorem assignment_inl (c : NetworkCode) (L : List ℕ) (i : Fin c.1) :
    c.assignment L (Sum.inl i) = L.getD i 0 := by
  simp only [assignment, Sum.elim_inl]

-- State of a leaf.
@[simp]
theorem assignment_inr (c : NetworkCode) (L : List ℕ) (j : Fin c.2.1) :
    c.assignment L (Sum.inr j) = c.2.2.2.getD j 0 := by
  simp only [assignment, Sum.elim_inr]

end NetworkCode

/-- **Hardwired parsimony at most a bound on a rooted network.** For natural numbers $p$ and $K$,
a network code $(m, n, A, c)$ satisfies this predicate when every entry $(a, b)$ of $A$ satisfies
$a, b < m + n$ and $a \neq b$; the list $c$ has $n$ entries, each less than $p$; the arcs from $a$
to $b$, for the entries $(a, b)$ of $A$, form a rooted phylogenetic network whose leaves are the
nodes $m, \dots, m + n - 1$ (no directed cycle, no two arcs with the same tail and the same head,
exactly one node entered by no arc, no node entered by exactly one arc and left by exactly one
arc, and the nodes left by no arc exactly the leaves); and the hardwired parsimony score of this
network for the character with the states $0, \dots, p - 1$ that gives the leaf $m + j$ the state
$c_j$ is at most $K$. The score is the least number of arcs whose two ends receive different
states, over the state assignments to all nodes that agree with the character on the leaves.

Source: introduced here, for the hardwired parsimony score of rooted phylogenetic networks of
[M. Fischer, L. van Iersel, S. Kelk and C. Scornavacca, *On computing the maximum parsimony score
of a phylogenetic network* (§2, pp. 3–4)][fischer2014parsimony]. -/
def RootedScoreAtMost (p : ℕ) (c : NetworkCode) (K : ℕ) : Prop :=
  ∃ (h : c.EdgesValid) (hs : c.StatesValid p),
    IsRootedPhylogeneticNetwork (c.src h) (c.tgt h) ∧
      hardwiredScore (c.multigraph h) (c.character hs) ≤ K

-- Unfolding hardwired parsimony at most a bound on a rooted network.
theorem rootedScoreAtMost_iff {p : ℕ} {c : NetworkCode} {K : ℕ} :
    RootedScoreAtMost p c K ↔ ∃ (h : c.EdgesValid) (hs : c.StatesValid p),
      IsRootedPhylogeneticNetwork (c.src h) (c.tgt h) ∧
        hardwiredScore (c.multigraph h) (c.character hs) ≤ K :=
  Iff.rfl

/-- **Hardwired parsimony at most a bound on an unrooted network.** For natural numbers $p$ and
$K$, a network code $(m, n, A, c)$ satisfies this predicate when every entry $(a, b)$ of $A$
satisfies $a, b < m + n$ and $a \neq b$; the list $c$ has $n$ entries, each less than $p$; the
edges joining $a$ and $b$, for the entries $(a, b)$ of $A$, form an unrooted phylogenetic network
whose leaves are the nodes $m, \dots, m + n - 1$ (connected, no two edges joining the same two
nodes, no node of degree $2$, and the nodes of degree $1$ exactly the leaves); and the hardwired
parsimony score of this network for the character with the states $0, \dots, p - 1$ that gives
the leaf $m + j$ the state $c_j$ is at most $K$. The score is the least number of edges whose two
ends receive different states, over the state assignments to all nodes that agree with the
character on the leaves.

Source: introduced here, for the hardwired parsimony score of unrooted phylogenetic networks of
[M. Fischer, L. van Iersel, S. Kelk and C. Scornavacca, *On computing the maximum parsimony score
of a phylogenetic network* (§2, pp. 3–4)][fischer2014parsimony]. -/
def UnrootedScoreAtMost (p : ℕ) (c : NetworkCode) (K : ℕ) : Prop :=
  ∃ (h : c.EdgesValid) (hs : c.StatesValid p),
    IsUnrootedPhylogeneticNetwork (c.multigraph h) ∧
      hardwiredScore (c.multigraph h) (c.character hs) ≤ K

-- Unfolding hardwired parsimony at most a bound on an unrooted network.
theorem unrootedScoreAtMost_iff {p : ℕ} {c : NetworkCode} {K : ℕ} :
    UnrootedScoreAtMost p c K ↔ ∃ (h : c.EdgesValid) (hs : c.StatesValid p),
      IsUnrootedPhylogeneticNetwork (c.multigraph h) ∧
        hardwiredScore (c.multigraph h) (c.character hs) ≤ K :=
  Iff.rfl

open Classical in
/-- **Hardwired parsimony on rooted networks, as a decision problem.** For a natural number $p$,
the decision problem that accepts a bitstring $x$ exactly when $x$ decodes, under the canonical
bitstring encoding, to a pair $((m, n, A, c), K)$ of a network code and a natural number $K$ such
that every entry $(a, b)$ of $A$ satisfies $a, b < m + n$ and $a \neq b$, the arcs from $a$ to $b$
for the entries $(a, b)$ of $A$ form a rooted phylogenetic network whose leaves are the nodes
$m, \dots, m + n - 1$, the list $c$ has $n$ entries, each less than $p$, and the hardwired
parsimony score of this network for the character that gives the leaf $m + j$ the state $c_j$ is
at most $K$. Every other bitstring is rejected.

Source: introduced here, as a decision version of the computation of the hardwired parsimony
score studied in [M. Fischer, L. van Iersel, S. Kelk and C. Scornavacca, *On computing the
maximum parsimony score of a phylogenetic network* (§3, Corollaries 3.2–3.4,
pp. 7–8)][fischer2014parsimony]. -/
noncomputable def rootedHardwiredParsimonyDec (p : ℕ) : ComplexityTheory.DecisionProblem :=
  fun x =>
    match BitstringEncoding.bitDecode (α := NetworkCode × ℕ) x with
    | some (c, K) => decide (RootedScoreAtMost p c K)
    | none => false

-- Acceptance by the rooted decision problem.
theorem rootedHardwiredParsimonyDec_eq_true_iff {p : ℕ} {x : List Bool} :
    rootedHardwiredParsimonyDec p x = true ↔
      ∃ c K, BitstringEncoding.bitDecode (α := NetworkCode × ℕ) x = some (c, K) ∧
        RootedScoreAtMost p c K := by
  simp only [rootedHardwiredParsimonyDec]
  cases BitstringEncoding.bitDecode (α := NetworkCode × ℕ) x with
  | none => simp
  | some y =>
    obtain ⟨c, K⟩ := y
    simp only [decide_eq_true_eq, Option.some.injEq, Prod.mk.injEq]
    constructor
    · exact fun hs => ⟨c, K, ⟨rfl, rfl⟩, hs⟩
    · rintro ⟨_, _, ⟨rfl, rfl⟩, hs⟩
      exact hs

open Classical in
/-- **Hardwired parsimony on unrooted networks, as a decision problem.** For a natural number
$p$, the decision problem that accepts a bitstring $x$ exactly when $x$ decodes, under the
canonical bitstring encoding, to a pair $((m, n, A, c), K)$ of a network code and a natural number
$K$ such that every entry $(a, b)$ of $A$ satisfies $a, b < m + n$ and $a \neq b$, the edges
joining $a$ and $b$ for the entries $(a, b)$ of $A$ form an unrooted phylogenetic network whose
leaves are the nodes $m, \dots, m + n - 1$, the list $c$ has $n$ entries, each less than $p$, and
the hardwired parsimony score of this network for the character that gives the leaf $m + j$ the
state $c_j$ is at most $K$. Every other bitstring is rejected.

Source: introduced here, as a decision version of the computation of the hardwired parsimony
score studied in [M. Fischer, L. van Iersel, S. Kelk and C. Scornavacca, *On computing the
maximum parsimony score of a phylogenetic network* (§3, Corollaries 3.2–3.4,
pp. 7–8)][fischer2014parsimony]. -/
noncomputable def unrootedHardwiredParsimonyDec (p : ℕ) : ComplexityTheory.DecisionProblem :=
  fun x =>
    match BitstringEncoding.bitDecode (α := NetworkCode × ℕ) x with
    | some (c, K) => decide (UnrootedScoreAtMost p c K)
    | none => false

-- Acceptance by the unrooted decision problem.
theorem unrootedHardwiredParsimonyDec_eq_true_iff {p : ℕ} {x : List Bool} :
    unrootedHardwiredParsimonyDec p x = true ↔
      ∃ c K, BitstringEncoding.bitDecode (α := NetworkCode × ℕ) x = some (c, K) ∧
        UnrootedScoreAtMost p c K := by
  simp only [unrootedHardwiredParsimonyDec]
  cases BitstringEncoding.bitDecode (α := NetworkCode × ℕ) x with
  | none => simp
  | some y =>
    obtain ⟨c, K⟩ := y
    simp only [decide_eq_true_eq, Option.some.injEq, Prod.mk.injEq]
    constructor
    · exact fun hs => ⟨c, K, ⟨rfl, rfl⟩, hs⟩
    · rintro ⟨_, _, ⟨rfl, rfl⟩, hs⟩
      exact hs

/-- **Terminal labellings of a multiway cut instance.** Let $(n, E, T, K)$ be a multiway cut
instance, with $n$ vertices $0, \dots, n - 1$, a list $E$ of pairs of vertices as edges, a list
$T = (t_0, \dots, t_{k-1})$ of terminals and a bound $K$. A list $\ell$ of natural numbers is a
terminal labelling of it when $\ell$ has $n$ entries, each less than $\max(k, 1)$, and its entry at
$t_r$ is $r$ for every $r < k$. Here the entry of $\ell$ at a number with no entry is read as $0$.

Source: introduced here, for the multiterminal cuts of [M. Fischer, L. van Iersel, S. Kelk and
C. Scornavacca, *On computing the maximum parsimony score of a phylogenetic network* (§3,
pp. 6–7)][fischer2014parsimony], which are defined there as sets of edges; a labelling stands for
the set of edges whose ends get different labels. -/
def IsMultiwayLabelling (i : MultiwayCutInstance) (ℓ : List ℕ) : Prop :=
  ℓ.length = i.1 ∧ (∀ v < i.1, ℓ.getD v 0 < max i.2.2.1.length 1) ∧
    ∀ r < i.2.2.1.length, ℓ.getD (i.2.2.1.getD r 0) 0 = r

-- Unfolding terminal labellings.
theorem isMultiwayLabelling_iff {i : MultiwayCutInstance} {ℓ : List ℕ} :
    IsMultiwayLabelling i ℓ ↔ ℓ.length = i.1 ∧ (∀ v < i.1, ℓ.getD v 0 < max i.2.2.1.length 1) ∧
      ∀ r < i.2.2.1.length, ℓ.getD (i.2.2.1.getD r 0) 0 = r :=
  Iff.rfl

/-- **Cost of a labelling of a multiway cut instance.** For a multiway cut instance
$(n, E, T, K)$ and a list $\ell$ of natural numbers, the number of entries $(u, v)$ of $E$,
counted with repetition, whose ends get different entries of $\ell$, the entry of $\ell$ at a
number with no entry being read as $0$.

Source: introduced here, for the size of a multiterminal cut in [M. Fischer, L. van Iersel,
S. Kelk and C. Scornavacca, *On computing the maximum parsimony score of a phylogenetic network*
(§3, pp. 6–7)][fischer2014parsimony]. -/
def multiwayCutCost (i : MultiwayCutInstance) (ℓ : List ℕ) : ℕ :=
  i.2.1.countP fun e => ℓ.getD e.1 0 != ℓ.getD e.2 0

-- Unfolding the cost of a labelling.
theorem multiwayCutCost_def (i : MultiwayCutInstance) (ℓ : List ℕ) :
    multiwayCutCost i ℓ = i.2.1.countP fun e => ℓ.getD e.1 0 != ℓ.getD e.2 0 := by
  simp only [multiwayCutCost]

/- Successive threshold queries recover the score. Take an input that decodes to a pair
`(p, (m, n, A, c))` meeting every condition of the two problems below except the bound. When its
character has an extension, the score is at most the number `|A|` of edges
(`hardwiredScore_le_card`), so it is the least `k ≤ |A|` with answer true, and asking for
`k = 0, 1, 2, …` in turn finds it after at most `|A| + 1` queries. When there is no extension, the
score is `⊤` and every answer is false. -/

open Classical in
/-- **Hardwired parsimony on rooted networks, parameterized by the score.** The problem that, for
a bitstring $x$ and a natural number $k$, answers true exactly when $x$ decodes, under the
canonical bitstring encoding, to a pair $(p, (m, n, A, c))$ of a natural number $p$ and a network
code such that every entry $(a, b)$ of $A$ satisfies $a, b < m + n$ and $a \neq b$, the arcs from
$a$ to $b$ for the entries $(a, b)$ of $A$ form a rooted phylogenetic network whose leaves are the
nodes $m, \dots, m + n - 1$, the list $c$ has $n$ entries, each less than $p$, and the hardwired
parsimony score of this network for the character that gives the leaf $m + j$ the state $c_j$ is
at most $k$, and false otherwise. The number $p$ of states is part of the input, not a parameter.

Source: introduced here, as the version, parameterized by the score, of the computation of the
hardwired parsimony score in [M. Fischer, L. van Iersel, S. Kelk and C. Scornavacca, *On computing
the maximum parsimony score of a phylogenetic network* (Corollary 3.4,
p. 8)][fischer2014parsimony]. -/
noncomputable def rootedHardwiredParsimonyParam : List Bool → ℕ → Bool := fun x k =>
  match BitstringEncoding.bitDecode (α := ℕ × NetworkCode) x with
  | some (p, c) => decide (RootedScoreAtMost p c k)
  | none => false

-- Answers of the rooted parameterized problem.
theorem rootedHardwiredParsimonyParam_eq_true_iff {x : List Bool} {k : ℕ} :
    rootedHardwiredParsimonyParam x k = true ↔
      ∃ p c, BitstringEncoding.bitDecode (α := ℕ × NetworkCode) x = some (p, c) ∧
        RootedScoreAtMost p c k := by
  simp only [rootedHardwiredParsimonyParam]
  cases BitstringEncoding.bitDecode (α := ℕ × NetworkCode) x with
  | none => simp
  | some y =>
    obtain ⟨p, c⟩ := y
    simp only [decide_eq_true_eq, Option.some.injEq, Prod.mk.injEq]
    constructor
    · exact fun hs => ⟨p, c, ⟨rfl, rfl⟩, hs⟩
    · rintro ⟨_, _, ⟨rfl, rfl⟩, hs⟩
      exact hs

open Classical in
/-- **Hardwired parsimony on unrooted networks, parameterized by the score.** The problem that,
for a bitstring $x$ and a natural number $k$, answers true exactly when $x$ decodes, under the
canonical bitstring encoding, to a pair $(p, (m, n, A, c))$ of a natural number $p$ and a network
code such that every entry $(a, b)$ of $A$ satisfies $a, b < m + n$ and $a \neq b$, the edges
joining $a$ and $b$ for the entries $(a, b)$ of $A$ form an unrooted phylogenetic network whose
leaves are the nodes $m, \dots, m + n - 1$, the list $c$ has $n$ entries, each less than $p$, and
the hardwired parsimony score of this network for the character that gives the leaf $m + j$ the
state $c_j$ is at most $k$, and false otherwise. The number $p$ of states is part of the input, not
a parameter.

Source: introduced here, as the version, parameterized by the score, of the computation of the
hardwired parsimony score in [M. Fischer, L. van Iersel, S. Kelk and C. Scornavacca, *On computing
the maximum parsimony score of a phylogenetic network* (Corollary 3.4,
p. 8)][fischer2014parsimony]. -/
noncomputable def unrootedHardwiredParsimonyParam : List Bool → ℕ → Bool := fun x k =>
  match BitstringEncoding.bitDecode (α := ℕ × NetworkCode) x with
  | some (p, c) => decide (UnrootedScoreAtMost p c k)
  | none => false

-- Answers of the unrooted parameterized problem.
theorem unrootedHardwiredParsimonyParam_eq_true_iff {x : List Bool} {k : ℕ} :
    unrootedHardwiredParsimonyParam x k = true ↔
      ∃ p c, BitstringEncoding.bitDecode (α := ℕ × NetworkCode) x = some (p, c) ∧
        UnrootedScoreAtMost p c k := by
  simp only [unrootedHardwiredParsimonyParam]
  cases BitstringEncoding.bitDecode (α := ℕ × NetworkCode) x with
  | none => simp
  | some y =>
    obtain ⟨p, c⟩ := y
    simp only [decide_eq_true_eq, Option.some.injEq, Prod.mk.injEq]
    constructor
    · exact fun hs => ⟨p, c, ⟨rfl, rfl⟩, hs⟩
    · rintro ⟨_, _, ⟨rfl, rfl⟩, hs⟩
      exact hs

end Cslib.Bioinformatics.Phylogenetics.HardwiredParsimony
