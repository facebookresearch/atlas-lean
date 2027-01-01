/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.IterativeCompression
public import MathlibExt.Combinatorics.Graph.MengerVertex
public import Mathlib.Data.Fintype.BigOperators

/-!
# Odd cycle transversal compression via minimum vertex separators

The objects of the compression step for odd cycle transversal: three-way guesses on a
transversal `Z`, the vertices that must change or keep their colour, separation in `G - Z`,
compressed transversals, and the vertex-split flow network with its residual separator.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OddCycleTransversal.Compression

open Finset
open MathlibExt.Combinatorics.SimpleGraph.MengerVertexWanted

noncomputable section

/-- **Vertices outside a vertex set.** For an instance whose graph $G$ has vertices
$\{0, \dots, n-1\}$, and a set $Z$ of vertices, the vertices of $G$ not in $Z$. -/
abbrev Outside (i : OddCycleTransversalInstance) (Z : Finset (Fin i.1)) :=
  {v : Fin i.1 // v ∉ Z}

/-- **The graph with a vertex set deleted.** The graph $G - Z$, the subgraph of $G$ induced on
the vertices not in $Z$. -/
abbrev Remaining (i : OddCycleTransversalInstance) (Z : Finset (Fin i.1)) :=
  (Graph i).induce {v | v ∉ Z}

/-- **Three-way guesses on a vertex set.** The functions $g$ from $Z$ to $\{0, 1, 2\}$. Label $0$
marks the vertices kept in the transversal, and labels $1$ and $2$ mark the two coloured
parts. -/
abbrev Guess (i : OddCycleTransversalInstance) (Z : Finset (Fin i.1)) :=
  {v : Fin i.1 // v ∈ Z} → Fin 3

open Classical in
/-- **The parts of a guess.** For a guess $g$ and a label $c \in \{0, 1, 2\}$, the set
$\{v \in Z : g(v) = c\}$. Label $0$ gives the kept part $Z_0$, and labels $1$ and $2$ give the
coloured parts $Z_1$ and $Z_2$. -/
def part {i : OddCycleTransversalInstance} {Z : Finset (Fin i.1)}
    (g : Guess i Z) (c : Fin 3) : Finset (Fin i.1) :=
  Z.filter fun v => ∃ h : v ∈ Z, g ⟨v, h⟩ = c

/-- **Valid guesses.** A guess is valid when its coloured parts $Z_1$ and $Z_2$ are both
independent sets of $G$. -/
def IsValidGuess {i : OddCycleTransversalInstance} {Z : Finset (Fin i.1)}
    (g : Guess i Z) : Prop :=
  (Graph i).IsIndepSet (↑(part g 1) : Set (Fin i.1)) ∧
    (Graph i).IsIndepSet (↑(part g 2) : Set (Fin i.1))

open Classical in
/-- **Outside neighbours of a part.** For a guess and a label $c$, the set $N(Z_c)$ of the
vertices outside $Z$ that are adjacent in $G$ to some vertex of $Z_c$. -/
def neighbours {i : OddCycleTransversalInstance} {Z : Finset (Fin i.1)}
    (g : Guess i Z) (c : Fin 3) : Finset (Outside i Z) :=
  univ.filter fun v => ∃ z ∈ part g c, v.val ∈ (Graph i).neighborSet z

open Classical in
/-- **Vertices that must change colour.** For a guess and a proper colouring $f$ of $G - Z$ with
colours $0$ and $1$, the set $(N(Z_2) \cap f^{-1}(1)) \cup (N(Z_1) \cap f^{-1}(0))$. Here
$N(Z_c)$ is the set of vertices outside $Z$ adjacent in $G$ to a vertex of $Z_c$. -/
def change {i : OddCycleTransversalInstance} {Z : Finset (Fin i.1)}
    (g : Guess i Z) (f : (Remaining i Z).Coloring (Fin 2)) :
    Finset (Outside i Z) :=
  (neighbours g 2 ∩ (f.colorClass 1).toFinset) ∪
    (neighbours g 1 ∩ (f.colorClass 0).toFinset)

open Classical in
/-- **Vertices that must keep their colour.** For a guess and a proper colouring $f$ of $G - Z$
with colours $0$ and $1$, the set $(N(Z_2) \cap f^{-1}(0)) \cup (N(Z_1) \cap f^{-1}(1))$. Here
$N(Z_c)$ is the set of vertices outside $Z$ adjacent in $G$ to a vertex of $Z_c$. -/
def retain {i : OddCycleTransversalInstance} {Z : Finset (Fin i.1)}
    (g : Guess i Z) (f : (Remaining i Z).Coloring (Fin 2)) :
    Finset (Outside i Z) :=
  (neighbours g 2 ∩ (f.colorClass 0).toFinset) ∪
    (neighbours g 1 ∩ (f.colorClass 1).toFinset)

open Classical in
/-- **Separating two vertex sets.** For sets $C$, $R$ and $X$ of vertices outside $Z$, $X$
separates $C$ from $R$ in $G - Z$ when, for every $c \in C \setminus X$ and every
$r \in R \setminus X$, no path joins $c$ to $r$ in $G - Z - X$. In particular, every vertex in
both $C$ and $R$ lies in $X$. -/
def Separates {i : OddCycleTransversalInstance} {Z : Finset (Fin i.1)}
    (C R X : Finset (Outside i Z)) : Prop :=
  ∀ c ∈ C \ X, ∀ r ∈ R \ X, IsSTVertexCut (Remaining i Z) c r X

/-- **Compressed transversals for a guess.** For a guess with parts $Z_0$, $Z_1$, $Z_2$, and $k$
the instance's budget: a set $X'$ of vertices of $G$ with $|X'| \le k$ and $X' \cap Z = Z_0$,
such that $G - X'$ has a proper colouring with colours $0$ and $1$ that gives colour $0$ to
every vertex of $Z_1$ and colour $1$ to every vertex of $Z_2$. Colours $0$ and $1$ stand for
the colours $1$ and $2$ of the theorem's page. -/
def IsCompression {i : OddCycleTransversalInstance} {Z : Finset (Fin i.1)}
    (g : Guess i Z) (X' : Finset (Fin i.1)) : Prop :=
  X'.card ≤ i.2.2 ∧ X' ∩ Z = part g 0 ∧
    ∃ f : ((Graph i).induce {v | v ∉ X'}).Coloring (Fin 2),
      ∀ v : {v : Fin i.1 // v ∉ X'},
        (v.val ∈ part g 1 → f v = 0) ∧ (v.val ∈ part g 2 → f v = 1)

/-- **Vertices of the split network.** An entry copy and an exit copy of each vertex outside
$Z$, together with a source and a sink. -/
abbrev SplitVertex (i : OddCycleTransversalInstance) (Z : Finset (Fin i.1)) :=
  (Outside i Z × Bool) ⊕ Bool

open Classical in
/-- **Capacities of the split network.** For sets $C$ and $R$ of vertices outside $Z$, with $n$
the number of vertices of $G$:
- capacity $1$ from the entry to the exit of each vertex outside $Z$;
- capacity $n + 1$ from the exit of $u$ to the entry of $v$ when $u$ and $v$ are adjacent in
  $G - Z$, from the source to the entry of each vertex of $C$, and from the exit of each vertex
  of $R$ to the sink;
- capacity $0$ for every other ordered pair. -/
def splitCapacity (i : OddCycleTransversalInstance) (Z : Finset (Fin i.1))
    (C R : Finset (Outside i Z)) : SplitVertex i Z → SplitVertex i Z → ℕ
  | .inl (u, false), .inl (v, true) => if u = v then 1 else 0
  | .inl (u, true), .inl (v, false) => if (Remaining i Z).Adj u v then i.1 + 1 else 0
  | .inr false, .inl (v, false) => if v ∈ C then i.1 + 1 else 0
  | .inl (v, true), .inr true => if v ∈ R then i.1 + 1 else 0
  | _, _ => 0

/-- **Integral flows of the split network.** An assignment of a natural number to each ordered
pair of network vertices, at most its capacity, such that the total inflow equals the total
outflow at every entry and exit vertex, nothing flows into the source, and nothing flows out of
the sink. -/
def IsFlow {i : OddCycleTransversalInstance} {Z : Finset (Fin i.1)}
    (C R : Finset (Outside i Z)) (f : SplitVertex i Z → SplitVertex i Z → ℕ) : Prop :=
  (∀ a b, f a b ≤ splitCapacity i Z C R a b) ∧
    (∀ v : Outside i Z × Bool,
      ∑ a, f a (.inl v) = ∑ b, f (.inl v) b) ∧
    (∀ a, f a (.inr false) = 0) ∧ (∀ b, f (.inr true) b = 0)

/-- **The value of a flow.** The total flow out of the source. -/
def flowValue {i : OddCycleTransversalInstance} {Z : Finset (Fin i.1)}
    (f : SplitVertex i Z → SplitVertex i Z → ℕ) : ℕ :=
  ∑ b, f (.inr false) b

/-- **Maximum integral flows.** An integral flow of the split network whose value is at least the
value of every integral flow of that network. -/
def IsMaximumFlow {i : OddCycleTransversalInstance} {Z : Finset (Fin i.1)}
    (C R : Finset (Outside i Z)) (f : SplitVertex i Z → SplitVertex i Z → ℕ) : Prop :=
  IsFlow C R f ∧ ∀ f', IsFlow C R f' → flowValue f' ≤ flowValue f

/-- **Residual reachability.** For a flow $f$, a network vertex $v$ is residual-reachable when $v$
is the source, or a sequence of network vertices leads from the source to $v$ in which each step
from $a$ to $b$ has $f(a, b)$ below the capacity of $(a, b)$ or $f(b, a) > 0$. -/
def ResidualReachable {i : OddCycleTransversalInstance} {Z : Finset (Fin i.1)}
    (C R : Finset (Outside i Z)) (f : SplitVertex i Z → SplitVertex i Z → ℕ)
    (v : SplitVertex i Z) : Prop :=
  Relation.ReflTransGen
    (fun a b => f a b < splitCapacity i Z C R a b ∨ 0 < f b a) (.inr false) v

open Classical in
/-- **The separator read off a flow.** For a flow, the set of vertices outside $Z$ whose entry is
residual-reachable and whose exit is not. -/
def flowSeparator {i : OddCycleTransversalInstance} {Z : Finset (Fin i.1)}
    (C R : Finset (Outside i Z)) (f : SplitVertex i Z → SplitVertex i Z → ℕ) :
    Finset (Outside i Z) :=
  univ.filter fun v =>
    ResidualReachable C R f (.inl (v, false)) ∧
      ¬ ResidualReachable C R f (.inl (v, true))

end

end MetaMathlibExt.Complexity.NPComplete.OddCycleTransversal.Compression
