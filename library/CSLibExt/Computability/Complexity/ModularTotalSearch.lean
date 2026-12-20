/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CircuitSatDefs
public import CSLibExt.Computability.Complexity.SearchProblems
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Log
public import Mathlib.Logic.Equiv.Fin.Rotate
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition

/-!
# The modular classes `PPA_q`, the class `PPA` and the Buss–Johnson operator `&`

For a search relation `S`, `syntacticClass S` is the class of total search problems
(`Cslib.SearchProblemsWanted.TFNP`) with a search reduction
(`Cslib.SearchProblemsWanted.SearchRed`) to `S`. This module defines the search problems
BIPARTITE_q (`bipartiteMod q`), LONELY_q (`lonelyMod q`), LEAF_q (`leafMod q`) and LEAF (`leaf`),
the classes `PPA_q` (`PPAMod q`) and `PPA` (`PPA`) that BIPARTITE_q and LEAF define, and the
Buss–Johnson operator `&` on two search problems (`andProblem`) and on finitely many
(`bigAndProblem`), with the classes they define (`andClass`, `bigAndClass`). It also proves that,
for any search relations `S₀` and `S₁` and any bit `b`, the class of `S_b` lies in the class of
`S₀ & S₁` (`syntacticClass_subset_andClass`), since a search reduction `(A, B)` to `S_b` gives the
search reduction `(x ↦ (A(x), b), B)` to `S₀ & S₁`; and, from it, the inclusion
`M₀ ∪ M₁ ⊆ M₀ & M₁` for search relations `S₀` and `S₁` that belong to the classes `M₀` and `M₁`
they define (`syntacticClass_union_subset_andClass`).

Conventions. An input is decoded with the canonical `MetaMathlibExt.BitstringEncoding`; an input
that does not decode, or that decodes to an instance that is not valid, has exactly the empty
bitstring as a solution. A circuit is a list of CIRCUIT SAT gates, evaluated by
`MetaMathlibExt.Complexity.NPComplete.CircuitSat.EvalCircuit`, and the nodes it lists at a node
are read from its last gate values (`listedNodes`). A node of `{0,1}ⁿ` is a function
`v : Fin n → Bool`, written as the bitstring `List.ofFn v`, and the dimension `n` of an instance
is the length of one of its bitstrings.

Each declaration's docstring cites the locations in these works that it follows.

## References

* Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of
  Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2.
* Alexandros Hollender, "The Classes PPA-k: Existence from Arguments Modulo k", WINE (2019),
  arXiv:1912.03729v2.
* Samuel R. Buss and Alan S. Johnson, "Propositional Proofs and Reductions between NP Search
  Problems", Annals of Pure and Applied Logic 163(9) (2012), authors' manuscript of 6 July 2011.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.ModularTotalSearch

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CircuitSat
open Cslib.SearchProblemsWanted

/-- **The class of total search problems reducible to a problem.** For a search relation $S$ on
bitstrings, this is the class of the search relations $R$ in TFNP (polynomially balanced, decidable
in polynomial time, and total: every input has a solution) that have a search reduction to $S$. For
a total $R$, such a reduction is a pair of maps $A$ and $B$ computable in polynomial time such that,
for every input $x$ of $R$, the input $A(x)$ of $S$ has a solution, and $B(x, y')$ is a solution of
$x$ for every solution $y'$ of $A(x)$.

Sources:
- Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of
  Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2: §2, p. 10
  (many-one reductions, and the class of the search problems that reduce to a complete problem);
- Alexandros Hollender, "The Classes PPA-k: Existence from Arguments Modulo k", WINE (2019),
  arXiv:1912.03729v2: §2, pp. 4–5 (many-one reductions, and PPA as the class of the problems in TFNP
  that reduce to LEAF). -/
def syntacticClass (S : SearchRel) : Set SearchRel :=
  { R | R ∈ TFNP ∧ SearchRed R S }

/-- **Nodes listed by a circuit.** Let $C$ be a circuit, a list of gates $g_1, \dots, g_m$ as in
circuit satisfiability, let $k \in \mathbb{N}$, and let $v$ be a bitstring of length $n$. Evaluating
$C$ on input $v$ gives the list of the values of its gates; let $w = (w_0, w_1, \dots)$ be the list
of the last $k n$ of these values, or of all of them when $m < k n$. The nodes listed by $C$ at $v$
are the $k$ bitstrings $b_0, \dots, b_{k-1}$, where $b_i$ is the block
$(w_{i n}, \dots, w_{i n + n - 1})$ of $n$ consecutive entries of $w$, cut short where $w$ ends.

Source: Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of
Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2:
Definition 2.1, where the circuit of an instance outputs $k$ nodes of $\{0,1\}^n$; reading them from
the last gate values is the convention here. -/
def listedNodes (C : List (ℕ × ℕ × ℕ)) (k : ℕ) (v : List Bool) : List (List Bool) :=
  let vals := EvalCircuit v C
  let outs := vals.drop (vals.length - k * v.length)
  (List.range k).map fun i => (outs.drop (i * v.length)).take v.length

/-! ### BIPARTITE_q and the classes PPA_q -/

/-- **BIPARTITE_q instances.** An instance of BIPARTITE$_q$ is a triple $(s, k, C)$ of a bitstring
$s$, the designated node $v^*$, whose length is the dimension $n$; a natural number $k$, the number
of nodes that the circuit lists; and a circuit $C$, a list of gates as in circuit satisfiability.

Source: Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of
Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2: §1, p. 1, and
Definition 2.1 (a circuit that lists $k$ nodes at each node, and a designated node $v^*$). -/
abbrev BipartiteInstance := List Bool × ℕ × List (ℕ × ℕ × ℕ)

/-- **The graph of a BIPARTITE_q instance.** For a circuit $C$ and $k, n \in \mathbb{N}$, the simple
graph $G = (V \cup U, E)$ on $\{0,1\}^n$, where $U$ is the set of the nodes whose first bit is $1$,
$V$ is the set of the other nodes (for $n = 0$, the only node), and $\{v, u\} \in E$ exactly when
$v \in V$, $u \in U$, $v$ is among the nodes listed by $C$ at $u$, and $u$ is among the nodes listed
by $C$ at $v$. Here the nodes listed by $C$ at a node $v$ are the $k$ consecutive blocks of $n$
entries, cut short where the list ends, of the last $k n$ gate values of $C$ on input $v$, or of all
of them if $C$ has fewer than $k n$ gates.

Source: Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of
Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2:
Definition 2.1 (the two sides, told apart by the first bit, and the edges between nodes that list
each other). -/
def bipartiteGraph (C : List (ℕ × ℕ × ℕ)) (k n : ℕ) : SimpleGraph (Fin n → Bool) :=
  SimpleGraph.fromRel fun v u =>
    (List.ofFn v).headD false = false ∧ (List.ofFn u).headD false = true ∧
      List.ofFn v ∈ listedNodes C k (List.ofFn u) ∧ List.ofFn u ∈ listedNodes C k (List.ofFn v)

open Classical in
/-- **BIPARTITE_q.** For $q \in \mathbb{N}$ (BIPARTITE$_q$ is considered for $q \ge 2$), the search
relation in which a bitstring $y$ is a solution of an input bitstring $x$ as follows. Suppose that
$x$ decodes, under the canonical bitstring encoding, to an instance $(s, k, C)$, with dimension
$n = |s|$ and designated node $v^* = s$, which may lie on either side of the graph $G$ of the
instance. Then $y$ is a solution exactly when $y$ is a node $v$ of $\{0,1\}^n$ such that either
$v = v^*$ and $\deg_G v^* \equiv 0 \pmod q$ (the trivial solution), or $v \ne v^*$ and
$\deg_G v \not\equiv 0 \pmod q$. If $x$ does not decode, its only solution is the empty bitstring.

Here $G$ is the simple graph on $\{0,1\}^n$ with the sides $V$, the nodes whose first bit is $0$
(for $n = 0$, the only node), and $U$, the nodes whose first bit is $1$, and with an edge between
$v \in V$ and $u \in U$ when each of them is among the $k$ nodes that $C$ lists at the other. The
nodes that $C$ lists at a node $v$ are the $k$ consecutive blocks of $n$ entries, cut short where
the list ends, of the last $k n$ gate values of $C$ on input $v$, or of all of them if $C$ has fewer
than $k n$ gates.

Source: Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of
Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2: §1, p. 1,
where the designated node may lie on either side, as here, and Definition 2.1, which puts it on the
side $V$. -/
noncomputable def bipartiteMod (q : ℕ) : SearchRel := fun x y =>
  match bitDecode (α := BipartiteInstance) x with
  | none => decide (y = [])
  | some (s, k, C) =>
    decide (∃ v : Fin s.length → Bool, List.ofFn v = y ∧
      ((y = s ∧ (bipartiteGraph C k s.length).degree v ≡ 0 [MOD q]) ∨
        (y ≠ s ∧ ¬(bipartiteGraph C k s.length).degree v ≡ 0 [MOD q])))

/-- **The class PPA_q.** For $q \in \mathbb{N}$ ($\mathsf{PPA}_q$ is considered for $q \ge 2$),
$\mathsf{PPA}_q$, also written PPA-$q$, is the class of the total search problems that reduce to
BIPARTITE$_q$: the search relations $R$ in TFNP (polynomially balanced, decidable in polynomial
time, and total: every input has a solution) with a search reduction to BIPARTITE$_q$, that is, a
pair of maps $A$ and $B$ computable in polynomial time such that, for every input $x$ of $R$, the
input $A(x)$ of BIPARTITE$_q$ has a solution, and $B(x, y')$ is a solution of $x$ for every solution
$y'$ of $A(x)$.

Sources:
- Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of
  Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2: §1, p. 1,
  and §2, p. 10;
- Alexandros Hollender, "The Classes PPA-k: Existence from Arguments Modulo k", WINE (2019),
  arXiv:1912.03729v2: Definition 2, which defines PPA-$k$ by reductions to a variant of
  BIPARTITE$_k$ (its Definition 1). -/
noncomputable def PPAMod (q : ℕ) : Set SearchRel :=
  syntacticClass (bipartiteMod q)

/-! ### The variant LONELY_q -/

/-- **LONELY_q instances.** An instance of LONELY$_q$ is a triple $(d, C, S)$ of a bitstring $d$,
whose length is the dimension $n$; a circuit $C$, a list of gates as in circuit satisfiability; and
a list $S$ of bitstrings, those of the designated vertices.

Source: Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of
Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2:
Definition 2.2 (a circuit and a set $V^*$ of designated vertices). -/
abbrev LonelyInstance := List Bool × List (ℕ × ℕ × ℕ) × List (List Bool)

/-- **The bitstring of a LONELY_q vertex.** Let $q \in \mathbb{N}$, and let
$b = \lceil \log_2 q \rceil$ if $q \ge 1$ and $b = 0$ if $q = 0$. The bitstring of a vertex
$v = (v_0, \dots, v_{n-1})$ of $[q]^n = \{0, \dots, q - 1\}^n$ has length $n b$ and concatenates,
for $i = 0, \dots, n - 1$, the $b$-bit binary expansion of $v_i$, least significant bit first: its
entry $i b + t$, for $t < b$, is the coefficient of $2^t$ in the binary expansion of $v_i$.

Source: Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of
Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2: §2, p. 10,
which writes each coordinate of a vertex of $[q]^n$ with $\lceil \log_2 q \rceil$ bits; the order of
the bits is the convention here. -/
def lonelyBits (q : ℕ) {n : ℕ} (v : Fin n → Fin q) : List Bool :=
  (List.ofFn v).flatMap fun a => (List.range (Nat.clog 2 q)).map fun t => a.val.testBit t

open Classical in
/-- **Hyperedges of a LONELY_q instance.** Let $q, n \in \mathbb{N}$ and let $C$ be a circuit. The
bitstring of a vertex of $[q]^n = \{0, \dots, q - 1\}^n$ concatenates the $b$-bit binary expansions
of its coordinates, least significant bit first, where $b = \lceil \log_2 q \rceil$ ($b = 0$ if
$q = 0$). Read $C$ as a partial map on $[q]^n$: $C(v) = u$ when the last $n b$ gate values of $C$ on
input the bitstring of $v$ (all of them if $C$ has fewer than $n b$ gates) form the bitstring of
$u$, and $C(v)$ is undefined when they form the bitstring of no vertex. The hyperedges are the sets
$\{w_0, \dots, w_{q-1}\}$ of $q$ pairwise distinct vertices with $C(w_i) = w_{i+1}$ for $i < q - 1$
and $C(w_{q-1}) = w_0$.

Source: Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of
Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2:
Definition 2.2, where the circuit is a map from $[q]^n$ to itself; reading it as a partial map
through bitstrings is the convention here. -/
noncomputable def lonelyEdges (q : ℕ) (C : List (ℕ × ℕ × ℕ)) (n : ℕ) :
    Finset (Finset (Fin n → Fin q)) :=
  Finset.univ.filter fun e => ∃ w : Fin q → Fin n → Fin q, Function.Injective w ∧
    Finset.univ.image w = e ∧
      ∀ i, lonelyBits q (w (finRotate q i)) ∈ listedNodes C 1 (lonelyBits q (w i))

/-- **Degrees in a LONELY_q instance.** Let $q, n \in \mathbb{N}$ and let $C$ be a circuit. The
degree of a vertex $v$ of $[q]^n$ is the number of hyperedges that contain $v$: the sets
$\{w_0, \dots, w_{q-1}\}$ of $q$ pairwise distinct vertices with $C(w_i) = w_{i+1}$ for $i < q - 1$
and $C(w_{q-1}) = w_0$, where the circuit $C$ is read as a partial map on $[q]^n$: $C(v) = u$ when
the last $n b$ gate values of $C$ on input the bitstring of $v$ (all of them if $C$ has fewer than
$n b$ gates) form the bitstring of $u$, and the bitstring of a vertex of
$[q]^n = \{0, \dots, q - 1\}^n$ concatenates the $b$-bit binary expansions of its coordinates, least
significant bit first, where $b = \lceil \log_2 q \rceil$ ($b = 0$ if $q = 0$).

Source: Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of
Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2:
Definition 2.2. -/
noncomputable def lonelyDegree (q : ℕ) (C : List (ℕ × ℕ × ℕ)) {n : ℕ} (v : Fin n → Fin q) : ℕ :=
  ((lonelyEdges q C n).filter (v ∈ ·)).card

/-- **Valid LONELY_q instances.** An instance $(d, C, S)$ of LONELY$_q$, with dimension $n = |d|$,
is valid when $n \ge 1$, every entry of $S$ is the bitstring of a vertex of $[q]^n$ (the
concatenation of the $\lceil \log_2 q \rceil$-bit binary expansions of its coordinates, least
significant bit first), and the set $V^*$ of the entries of $S$ has $1 \le |V^*| \le q - 1$
elements.

Source: Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of
Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2:
Definition 2.2, which asks only $|V^*| \le q - 1$. The conditions $n \ge 1$ and $|V^*| \ge 1$ are
added here; in the proof of the source's Theorem 5, in its Appendix A, the reduction (3a) builds
instances with $1 \le |V^*| \le q - 1$, and the reduction (3b) assumes $n \ge q - 1$. -/
def LonelyValid (q : ℕ) (I : LonelyInstance) : Prop :=
  1 ≤ I.1.length ∧ (∀ s ∈ I.2.2, ∃ v : Fin I.1.length → Fin q, lonelyBits q v = s) ∧
    1 ≤ I.2.2.toFinset.card ∧ I.2.2.toFinset.card ≤ q - 1

open Classical in
/-- **LONELY_q.** For $q \in \mathbb{N}$ (LONELY$_q$ is considered for $q \ge 2$), the search
relation in which a bitstring $y$ is a solution of an input bitstring $x$ as follows. Suppose that
$x$ decodes, under the canonical bitstring encoding, to a valid instance $(d, C, S)$: its dimension
$n = |d|$ is at least $1$, every entry of $S$ is the bitstring of a vertex of $[q]^n$, and the set
$V^*$ of these vertices, the designated ones, has $1 \le |V^*| \le q - 1$ elements. Then $y$ is a
solution exactly when $y$ is the bitstring of a vertex $v$ of $[q]^n$ such that either $v \in V^*$
and $\deg v = 1$, or $v \notin V^*$ and $\deg v = 0$, where $\deg v$ is the number of hyperedges of
the instance that contain $v$. If $x$ does not decode, or decodes to an instance that is not valid,
its only solution is the empty bitstring.

Here the bitstring of a vertex of $[q]^n = \{0, \dots, q - 1\}^n$ concatenates the $b$-bit binary
expansions of its coordinates, least significant bit first, where $b = \lceil \log_2 q \rceil$
($b = 0$ if $q = 0$); and the hyperedges are the sets $\{w_0, \dots, w_{q-1}\}$ of $q$ pairwise
distinct vertices with $C(w_i) = w_{i+1}$ for $i < q - 1$ and $C(w_{q-1}) = w_0$, where the circuit
$C$ is read as a partial map on $[q]^n$: $C(v) = u$ when the last $n b$ gate values of $C$ on input
the bitstring of $v$ (all of them if $C$ has fewer than $n b$ gates) form the bitstring of $u$.

Source: Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of
Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2:
Definition 2.2, which asks only $|V^*| \le q - 1$; the conditions $n \ge 1$ and $|V^*| \ge 1$ on
valid instances are added here. -/
noncomputable def lonelyMod (q : ℕ) : SearchRel := fun x y =>
  match bitDecode (α := LonelyInstance) x with
  | none => decide (y = [])
  | some I =>
    if LonelyValid q I then
      decide (∃ v : Fin I.1.length → Fin q, lonelyBits q v = y ∧
        ((y ∈ I.2.2 ∧ lonelyDegree q I.2.1 v = 1) ∨ (y ∉ I.2.2 ∧ lonelyDegree q I.2.1 v = 0)))
    else decide (y = [])

/-! ### The variant LEAF_q -/

/-- **LEAF_q instances.** An instance of LEAF$_q$ is a pair $(s, C)$ of a bitstring $s$, the
designated vertex $v^*$, whose length is the dimension $n$, and a circuit $C$, a list of gates as in
circuit satisfiability.

Source: Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of
Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2:
Definition 2.3 (a circuit and a designated vertex $v^*$). -/
abbrev LeafInstance := List Bool × List (ℕ × ℕ × ℕ)

/-- **Sets listed by a circuit.** Let $C$ be a circuit, let $q \in \mathbb{N}$, and let $v$ be a
bitstring of length $n$. Let $b_0, \dots, b_{q^2 - 1}$ be the $q^2$ nodes listed by $C$ at $v$: the
consecutive blocks of $n$ entries, cut short where the list ends, of the last $q^2 n$ gate values of
$C$ on input $v$, or of all of them if $C$ has fewer than $q^2 n$ gates. For $i < q$, the $i$-th set
listed by $C$ at $v$ is the set $\{b_{i q}, \dots, b_{i q + q - 1}\}$ of the entries of the $i$-th
group of $q$ consecutive listed nodes.

Source: Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of
Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2:
Definition 2.3, where the circuit of an instance outputs $q$ sets of $q$ nodes; reading them from
the last gate values is the convention here. -/
def listedSets (C : List (ℕ × ℕ × ℕ)) (q : ℕ) (v : List Bool) : List (Finset (List Bool)) :=
  (List.range q).map fun i => (((listedNodes C (q * q) v).drop (i * q)).take q).toFinset

open Classical in
/-- **Hyperedges of a LEAF_q instance.** For $q, n \in \mathbb{N}$ and a circuit $C$, the hyperedges
are the sets $e$ of exactly $q$ nodes of $\{0,1\}^n$ such that, for every node $v \in e$, the set
$e$ is one of the $q$ sets that $C$ lists at $v$, where the $i$-th of these sets, for $i < q$, is
$\{b_{i q}, \dots, b_{i q + q - 1}\}$ for the consecutive blocks $b_0, \dots, b_{q^2 - 1}$ of $n$
entries, cut short where the list ends, of the last $q^2 n$ gate values of $C$ on input $v$, or of
all of them if $C$ has fewer than $q^2 n$ gates.

Source: Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of
Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2:
Definition 2.3. -/
noncomputable def leafModEdges (q : ℕ) (C : List (ℕ × ℕ × ℕ)) (n : ℕ) :
    Finset (Finset (Fin n → Bool)) :=
  Finset.univ.filter fun e =>
    e.card = q ∧ ∀ v ∈ e, e.image List.ofFn ∈ listedSets C q (List.ofFn v)

/-- **Degrees in a LEAF_q instance.** For $q, n \in \mathbb{N}$ and a circuit $C$, the degree of a
node $v$ of $\{0,1\}^n$ is the number of hyperedges that contain $v$: the sets $e$ of exactly $q$
nodes of $\{0,1\}^n$ such that $e$ is one of the $q$ sets that $C$ lists at each node of $e$, where
the $i$-th of these sets, for $i < q$, is $\{b_{i q}, \dots, b_{i q + q - 1}\}$ for the consecutive
blocks $b_0, \dots, b_{q^2 - 1}$ of $n$ entries, cut short where the list ends, of the last $q^2 n$
gate values of $C$ on input that node, or of all of them if $C$ has fewer than $q^2 n$ gates.

Source: Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of
Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2:
Definition 2.3. -/
noncomputable def leafModDegree (q : ℕ) (C : List (ℕ × ℕ × ℕ)) {n : ℕ} (v : Fin n → Bool) : ℕ :=
  ((leafModEdges q C n).filter (v ∈ ·)).card

open Classical in
/-- **LEAF_q.** For $q \in \mathbb{N}$ (LEAF$_q$ is considered for $q \ge 2$), the search relation
in which a bitstring $y$ is a solution of an input bitstring $x$ as follows. If $x$ decodes, under
the canonical bitstring encoding, to an instance $(s, C)$, with dimension $n = |s|$ and designated
vertex $v^* = s$, then $y$ is a solution exactly when $y$ is a node $v$ of $\{0,1\}^n$ such that
either $v = v^*$ and $\deg v^* \equiv 0 \pmod q$, or $v \ne v^*$ and $\deg v \not\equiv 0 \pmod q$,
where $\deg v$ is the number of hyperedges that contain $v$. If $x$ does not decode, its only
solution is the empty bitstring.

Here the hyperedges are the sets $e$ of exactly $q$ nodes of $\{0,1\}^n$ such that $e$ is one of the
$q$ sets that $C$ lists at each node of $e$, where the $i$-th of these sets, for $i < q$, is
$\{b_{i q}, \dots, b_{i q + q - 1}\}$ for the consecutive blocks $b_0, \dots, b_{q^2 - 1}$ of $n$
entries, cut short where the list ends, of the last $q^2 n$ gate values of $C$ on input that node,
or of all of them if $C$ has fewer than $q^2 n$ gates.

Source: Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of
Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2:
Definition 2.3, which writes the condition for the trivial solution with $\deg(v)$; it is read here
as $\deg(v^*)$. -/
noncomputable def leafMod (q : ℕ) : SearchRel := fun x y =>
  match bitDecode (α := LeafInstance) x with
  | none => decide (y = [])
  | some (s, C) =>
    decide (∃ v : Fin s.length → Bool, List.ofFn v = y ∧
      ((y = s ∧ leafModDegree q C v ≡ 0 [MOD q]) ∨ (y ≠ s ∧ ¬leafModDegree q C v ≡ 0 [MOD q])))

/-! ### LEAF and the class PPA -/

/-- **Potential neighbours in a LEAF instance.** For a circuit $C$ and a node $v$ of $\{0,1\}^n$,
the set $C(v)$ of the potential neighbours of $v$: the nodes $u \ne v$ among the two consecutive
blocks of $n$ entries, cut short where the list ends, of the last $2 n$ gate values of $C$ on input
$v$, or of all of them if $C$ has fewer than $2 n$ gates.

Source: Alexandros Hollender, "The Classes PPA-k: Existence from Arguments Modulo k", WINE (2019),
arXiv:1912.03729v2: §2, p. 5, where the circuit gives each node a set of at most two potential
neighbours, never the node itself; the source encodes these sets otherwise (§2, p. 4). -/
def leafNeighbors (C : List (ℕ × ℕ × ℕ)) {n : ℕ} (v : Fin n → Bool) :
    Finset (Fin n → Bool) :=
  Finset.univ.filter fun u => u ≠ v ∧ List.ofFn u ∈ listedNodes C 2 (List.ofFn v)

open Classical in
/-- **LEAF.** The search relation in which a bitstring $y$ is a solution of an input bitstring $x$
as follows. Suppose that $x$ decodes, under the canonical bitstring encoding, to a pair $(d, C)$ of
a bitstring $d$, whose length is the dimension $n$, and a circuit $C$, a list of gates as in circuit
satisfiability. For a node $v$ of $\{0,1\}^n$, let $C(v)$ be its set of potential neighbours: the
nodes $u \ne v$ among the two consecutive blocks of $n$ entries, cut short where the list ends, of
the last $2 n$ gate values of $C$ on input $v$, or of all of them if $C$ has fewer than $2 n$ gates.
If $|C(0^n)| = 1$, then $y$ is a solution exactly when either $y$ is a node $v \ne 0^n$ with
$|C(v)| = 1$ (another leaf), or $y$ is the concatenation $u v$ of two nodes $u$ and $v$ with
$u \in C(v)$ and $v \notin C(u)$ (an inconsistent edge). If $|C(0^n)| \ne 1$, or $x$ does not
decode, its only solution is the empty bitstring.

Source: Alexandros Hollender, "The Classes PPA-k: Existence from Arguments Modulo k", WINE (2019),
arXiv:1912.03729v2: §2, p. 5. -/
noncomputable def leaf : SearchRel := fun x y =>
  match bitDecode (α := List Bool × List (ℕ × ℕ × ℕ)) x with
  | none => decide (y = [])
  | some (d, C) =>
    if (leafNeighbors C (fun _ : Fin d.length => false)).card = 1 then
      decide ((∃ v : Fin d.length → Bool, List.ofFn v = y ∧ v ≠ (fun _ => false) ∧
          (leafNeighbors C v).card = 1) ∨
        ∃ u v : Fin d.length → Bool, List.ofFn u ++ List.ofFn v = y ∧
          u ∈ leafNeighbors C v ∧ v ∉ leafNeighbors C u)
    else decide (y = [])

/-- **The class PPA.** PPA is the class of the total search problems that reduce to LEAF: the search
relations $R$ in TFNP (polynomially balanced, decidable in polynomial time, and total: every input
has a solution) with a search reduction to LEAF, that is, a pair of maps $A$ and $B$ computable in
polynomial time such that, for every input $x$ of $R$, the input $A(x)$ of LEAF has a solution, and
$B(x, y')$ is a solution of $x$ for every solution $y'$ of $A(x)$.

Source: Alexandros Hollender, "The Classes PPA-k: Existence from Arguments Modulo k", WINE (2019),
arXiv:1912.03729v2: §2, p. 5. -/
noncomputable def PPA : Set SearchRel :=
  syntacticClass leaf

/-! ### The Buss–Johnson operator & -/

/-- **The Buss–Johnson operator on two search problems.** For search relations $S_0$ and $S_1$, the
search relation $S_0 \,\&\, S_1$ on inputs $(x, b) \in \{0,1\}^* \times \{0,1\}$: an input that
decodes, under the canonical bitstring encoding, to a pair $(x, b)$ of a bitstring $x$ and a bit $b$
has as solutions the solutions of $x$ as an input of $S_b$, that is, of $S_0$ when $b = 0$ and of
$S_1$ when $b = 1$. An input that does not decode has exactly the empty bitstring as a solution.

Sources:
- Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of
  Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2: §1.1, p. 2,
  which gives the operator in this form, on an instance and a bit;
- Alexandros Hollender, "The Classes PPA-k: Existence from Arguments Modulo k", WINE (2019),
  arXiv:1912.03729v2: §3.2, Definition 5, which gives it on an instance of each problem and a bit;
- Samuel R. Buss and Alan S. Johnson, "Propositional Proofs and Reductions between NP Search
  Problems", Annals of Pure and Applied Logic 163(9) (2012), authors' manuscript of 6 July 2011: §6,
  which gives it on an instance of each problem and a bit. -/
def andProblem (S₀ S₁ : SearchRel) : SearchRel := fun x y =>
  match bitDecode (α := List Bool × Bool) x with
  | none => decide (y = [])
  | some (x', b) => if b then S₁ x' y else S₀ x' y

/-- **The class M₀ & M₁.** For search relations $S_0$ and $S_1$, the class of the total search
problems that reduce to $S_0 \,\&\, S_1$, the search relation whose inputs are pairs $(x, b)$ of a
bitstring $x$ and a bit $b$, with the solutions of $x$ as an input of $S_b$ (an input that does not
decode as such a pair has only the empty bitstring as a solution). These are the search relations
$R$ in TFNP (polynomially balanced, decidable in polynomial time, and total: every input has a
solution) with a search reduction to $S_0 \,\&\, S_1$: a pair of maps $A$ and $B$ computable in
polynomial time such that, for every input $x$ of $R$, the input $A(x)$ of $S_0 \,\&\, S_1$ has a
solution, and $B(x, y')$ is a solution of $x$ for every solution $y'$ of $A(x)$. For classes
$\mathsf M_0$ and $\mathsf M_1$ with complete problems $S_0$ and $S_1$, this is the class
$\mathsf M_0 \,\&\, \mathsf M_1$.

Sources:
- Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of
  Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2: §1.1, p. 2;
- Alexandros Hollender, "The Classes PPA-k: Existence from Arguments Modulo k", WINE (2019),
  arXiv:1912.03729v2: §3.2, p. 8, from the operator on an instance of each problem and a bit (its
  Definition 5);
- Samuel R. Buss and Alan S. Johnson, "Propositional Proofs and Reductions between NP Search
  Problems", Annals of Pure and Applied Logic 163(9) (2012), authors' manuscript of 6 July 2011: §6
  (the operator on problems). -/
def andClass (S₀ S₁ : SearchRel) : Set SearchRel :=
  syntacticClass (andProblem S₀ S₁)

/-- **The classes of S₀ and S₁ lie in the class of S₀ & S₁.** For all search relations $S_0$ and
$S_1$ and every bit $b \in \{0, 1\}$, every total search problem that reduces to $S_b$ also reduces
to $S_0 \,\&\, S_1$, the search relation whose inputs are pairs $(x, c)$ of a bitstring $x$ and a
bit $c$, with the solutions of $x$ as an input of $S_c$ (an input that does not decode as such a
pair has only the empty bitstring as a solution): the class of the total search problems that
reduce to $S_b$ is contained in the class of those that reduce to $S_0 \,\&\, S_1$. Here a total
search problem is a search relation in TFNP (polynomially balanced, decidable in polynomial time,
and total: every input has a solution), and it reduces to a search relation $S$ when it has a
search reduction to $S$: a pair of maps $A$ and $B$ computable in polynomial time such that, for
every input $x$, the input $A(x)$ of $S$ has a solution, and $B(x, y')$ is a solution of $x$ for
every solution $y'$ of $A(x)$.

Source: derived here; [M. Göös, P. Kamath, K. Sotiraki and M. Zampetakis, *On the Complexity of
Modulo-q Arguments and the Chevalley–Warning Theorem* (§1.1, p. 2)][goos2020chevalleywarning] notes
the inclusion $\mathsf M_0 \cup \mathsf M_1 \subseteq \mathsf M_0 \,\&\, \mathsf M_1$ for classes
$\mathsf M_0$ and $\mathsf M_1$ with complete problems $S_0$ and $S_1$. -/
theorem syntacticClass_subset_andClass (S₀ S₁ : SearchRel) (b : Bool) :
    syntacticClass (bif b then S₁ else S₀) ⊆ andClass S₀ S₁ := by
  -- A search reduction `(A, B)` to `S_b` gives the search reduction `(x ↦ (A(x), b), B)` to
  -- `S₀ & S₁`: the input `(A(x), b)` of `S₀ & S₁` has the solutions of `A(x)` in `S_b`.
  rintro R ⟨hR, A, B, hA, hB, hAB⟩
  -- Writing out the encoding `delimit (bitEncode y) ++ [b]` of the pair `(y, b)` is
  -- polynomial-time.
  have hpair : IsPolyTime (fun y : List Bool => bitEncode (y, b)) := by
    open Cslib.Complexity.PolynomialEncoding.StreamScan
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse in
    exact polyAppend (polyEncode.comp polyDelimit) (polyConst [b])
  refine ⟨hR, fun x => bitEncode (A x, b), B, hA.comp hpair, hB, fun x => ?_⟩
  have he (y : List Bool) :
      andProblem S₀ S₁ (bitEncode (A x, b)) y = (bif b then S₁ else S₀) (A x) y := by
    cases b <;> simp [andProblem]
  simpa only [he] using hAB x

-- The inclusion is `syntacticClass_subset_andClass`, which needs no hypothesis.
/-- **M₀ ∪ M₁ ⊆ M₀ & M₁.** Let $S_0$ and $S_1$ be search relations that are complete problems of the
classes $\mathsf M_0$ and $\mathsf M_1$ they define, where the class defined by a search relation is
the class of the total search problems that reduce to it: that is, $S_0 \in \mathsf M_0$ and
$S_1 \in \mathsf M_1$. Then $\mathsf M_0 \cup \mathsf M_1 \subseteq \mathsf M_0 \,\&\, \mathsf M_1$,
where $\mathsf M_0 \,\&\, \mathsf M_1$ is the class of the total search problems that reduce to
$S_0 \,\&\, S_1$, the search relation whose inputs are pairs $(x, b)$ of a bitstring $x$ and a bit
$b$, with the solutions of $x$ as an input of $S_b$ (an input that does not decode as such a pair
has only the empty bitstring as a solution). Here a total search problem is a search relation in
TFNP (polynomially balanced, decidable in polynomial time, and total: every input has a solution),
and it reduces to a search relation $S$ when it has a search reduction to $S$: a pair of maps $A$
and $B$ computable in polynomial time such that, for every input $x$, the input $A(x)$ of $S$ has a
solution, and $B(x, y')$ is a solution of $x$ for every solution $y'$ of $A(x)$. The hypotheses
$S_0 \in \mathsf M_0$ and $S_1 \in \mathsf M_1$ are the setting of the source's statement.

Sources:
- Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of
  Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2: §1.1, p. 2,
  which notes this inclusion for classes with complete problems, with the operator in the form used
  here;
- Samuel R. Buss and Alan S. Johnson, "Propositional Proofs and Reductions between NP Search
  Problems", Annals of Pure and Applied Logic 163(9) (2012), authors' manuscript of 6 July 2011: §6,
  which defines the operator, on an instance of each problem and a bit. -/
theorem syntacticClass_union_subset_andClass (S₀ S₁ : SearchRel)
    (_h₀ : S₀ ∈ syntacticClass S₀) (_h₁ : S₁ ∈ syntacticClass S₁) :
    syntacticClass S₀ ∪ syntacticClass S₁ ⊆ andClass S₀ S₁ :=
  Set.union_subset (syntacticClass_subset_andClass S₀ S₁ false)
    (syntacticClass_subset_andClass S₀ S₁ true)

/-- **The Buss–Johnson operator on finitely many search problems.** For a finite set
$I \subseteq \mathbb{N}$ of indices and search relations $S_i$ ($i \in \mathbb{N}$), the search
relation $\&_{i \in I} S_i$ on inputs $(x, i) \in \{0,1\}^* \times \mathbb{N}$: an input that
decodes, under the canonical bitstring encoding, to a pair $(x, i)$ of a bitstring $x$ and an index
$i \in I$ has as solutions the solutions of $x$ as an input of $S_i$. An input that does not decode,
or that decodes to a pair $(x, i)$ with $i \notin I$, has exactly the empty bitstring as a solution.

Sources:
- Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of
  Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2: §1.1, p. 2,
  which gives the operator on two problems on an instance and a bit, the form that the one here
  extends, and combines finitely many classes with it in its Theorem 1;
- Alexandros Hollender, "The Classes PPA-k: Existence from Arguments Modulo k", WINE (2019),
  arXiv:1912.03729v2: §3.2, p. 7, after Definition 5, which gives the operator on finitely many
  problems on an instance of each problem and an index;
- Samuel R. Buss and Alan S. Johnson, "Propositional Proofs and Reductions between NP Search
  Problems", Annals of Pure and Applied Logic 163(9) (2012), authors' manuscript of 6 July 2011: §6,
  which combines several problems with it (Theorem 6.5). -/
def bigAndProblem (I : Finset ℕ) (S : ℕ → SearchRel) : SearchRel := fun x y =>
  match bitDecode (α := List Bool × ℕ) x with
  | none => decide (y = [])
  | some (x', i) => if i ∈ I then S i x' y else decide (y = [])

/-- **The class of the operator & on finitely many classes.** For a finite set
$I \subseteq \mathbb{N}$ of indices and search relations $S_i$ ($i \in \mathbb{N}$), the class of
the total search problems that reduce to $\&_{i \in I} S_i$, the search relation whose inputs are
pairs $(x, i)$ of a bitstring $x$ and an index $i \in I$, with the solutions of $x$ as an input of
$S_i$ (any other input has only the empty bitstring as a solution). These are the search relations
$R$ in TFNP (polynomially balanced, decidable in polynomial time, and total: every input has a
solution) with a search reduction to $\&_{i \in I} S_i$: a pair of maps $A$ and $B$ computable in
polynomial time such that, for every input $x$ of $R$, the input $A(x)$ of $\&_{i \in I} S_i$ has a
solution, and $B(x, y')$ is a solution of $x$ for every solution $y'$ of $A(x)$. For classes
$\mathsf M_i$ ($i \in I$) with complete problems $S_i$, this is the class
$\&_{i \in I} \mathsf M_i$.

Sources:
- Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of
  Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2: §1.1, p. 2
  (its Theorem 1 combines finitely many classes with the operator);
- Alexandros Hollender, "The Classes PPA-k: Existence from Arguments Modulo k", WINE (2019),
  arXiv:1912.03729v2: §3.2, pp. 7–8 (the operator on finitely many problems, after Definition 5, and
  the class it gives). -/
def bigAndClass (I : Finset ℕ) (S : ℕ → SearchRel) : Set SearchRel :=
  syntacticClass (bigAndProblem I S)

end Cslib.Complexity.ModularTotalSearch
