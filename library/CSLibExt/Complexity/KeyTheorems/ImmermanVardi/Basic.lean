/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.ImmermanVardi.Defs

/-!
# Immerman-Vardi: definable queries and graph encodings

Shared vocabulary for the two directions of the Immerman-Vardi theorem.

* `IsDef k P`: the `k`-ary query `P` on nonempty ordered graphs is expressed by a well-formed
  FO + LFP formula with positive fixed points, read with its first `k` variables as arguments.
* `IsDefR m k B`: the same for a body `B` that also reads an `m`-ary relation, positively.
* `canonTable`, `encodedGraph`, `inputWord`: the edge table cut or padded to `n * n` entries,
  the canonical bitstring of the graph, and the word a Turing machine deciding a property of
  graphs sees on its input stack.
* `tupleVal`: the number with base-`n` digits given by a tuple of vertices.
* `layout n t`: the bitstring `1^n 0 t`, a convenient input format for an evaluator.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi

open MetaMathlibExt.BitstringEncoding

/-- **Queries on ordered graphs.** A $k$-ary query assigns to each ordered graph $G$ with vertex
set $V = \{0, \dots, n - 1\}$ a predicate on $k$-tuples $(v_0, \dots, v_{k-1}) \in V^k$. -/
abbrev Query (k : ℕ) : Type := ∀ G : OrderedGraph, (Fin k → Fin G.1) → Prop

/-- **Queries relative to a relation.** An $m$-ary relation and $k$-ary query assigns to each
ordered graph $G$ with vertex set $V$, each relation $X \subseteq V^m$ and each tuple
$v \in V^k$ a truth value. -/
abbrev RQuery (m k : ℕ) : Type :=
  ∀ G : OrderedGraph, ((Fin m → Fin G.1) → Prop) → (Fin k → Fin G.1) → Prop

/-- **Queries definable in FO + LFP.** A $k$-ary query $P$ is definable when some formula
$\psi$ of first-order logic with least fixed points is well-formed in the empty environment, has
only positive fixed points, and satisfies $G, \rho \models \psi \iff P_G(\rho(0), \dots,
\rho(k-1))$ for every ordered graph $G$ with at least one vertex and every assignment $\rho$ of
vertices to variables, where relation symbol $0$ is read as the order, symbol $1$ as the edge
relation and every other symbol as the empty relation. -/
def IsDef (k : ℕ) (P : Query k) : Prop :=
  ∃ ψ : OGFO, OGWellFormed (fun _ => none) ψ ∧ AllLFPPositive ψ ∧
    ∀ (G : OrderedGraph) (_h : 0 < G.1) (ρ : ℕ → Fin G.1),
      (ogEval G ρ (ogBase G (fun _ _ => False)) ψ ↔ P G (fun i => ρ i))

/-- **Positive FO + LFP bodies.** A relative query $B$ reading an $m$-ary relation $X$ is
definable when for every sufficiently large relation symbol $R$ there is a formula $\psi$,
well-formed once $R$ has arity $m$, with only positive fixed points and with $R$ occurring only
positively, such that $G, \rho \models \psi$ with $R$ read as $X$ holds exactly when
$B_G(X)(\rho(0), \dots, \rho(k-1))$ holds, for every ordered graph $G$ with at least one vertex,
every assignment $\rho$ and every relation $X$ on lists of vertices (read on $m$-tuples
$w$ as $X(w_0, \dots, w_{m-1})$). -/
def IsDefR (m k : ℕ) (B : RQuery m k) : Prop :=
  ∃ N : ℕ, ∀ R : ℕ, N ≤ R → ∃ ψ : OGFO,
    OGWellFormed (Function.update (fun _ => none) R (some m)) ψ ∧ AllLFPPositive ψ ∧
      PositiveIn R ψ ∧
      ∀ (G : OrderedGraph) (_h : 0 < G.1) (ρ : ℕ → Fin G.1) (X : List (Fin G.1) → Prop),
        (ogEval G ρ (Function.update (ogBase G (fun _ _ => False)) R X) ψ ↔
          B G (fun w => X (List.ofFn w)) (fun i => ρ i))

/-- **Canonical edge table.** The canonical edge table of an ordered graph with $n$ vertices
and edge table $t$ is the list of length $n^2$ whose entry at position $m$ is the entry of $t$
at position $m$, or false when $t$ has no such entry. -/
def canonTable (G : OrderedGraph) : List Bool :=
  (List.range (G.1 * G.1)).map fun m => G.2.getD m false

/-- **Canonical encoding of an ordered graph.** The canonical encoding of an ordered graph with
$n$ vertices is the bitstring encoding of the pair $(n, T)$, where $T$ is its canonical edge
table. -/
def encodedGraph (G : OrderedGraph) : List Bool :=
  bitEncode ((G.1, canonTable G) : ℕ × List Bool)

/-- **Machine input of an ordered graph.** The machine input of an ordered graph is the
bitstring encoding, as a list of booleans, of its canonical encoding: each bit $b$ becomes the
three bits $(1, b, 0)$. -/
def inputWord (G : OrderedGraph) : List Bool :=
  bitEncode (encodedGraph G)

/-- **Value of a tuple of vertices.** For a tuple $w = (w_0, \dots, w_{d-1})$ of numbers
below $n$, its value is $\sum_{i < d} w_i n^i$, the number with base-$n$ digits $w$, least
significant first. -/
def tupleVal {n d : ℕ} (w : Fin d → Fin n) : ℕ :=
  ∑ i : Fin d, (w i : ℕ) * n ^ (i : ℕ)

/-- **Unary layout of an ordered graph.** The unary layout of a number $n$ and a list of
booleans $t$ is the bitstring $1^n\,0\,t$. -/
def layout (n : ℕ) (t : List Bool) : List Bool :=
  List.replicate n true ++ false :: t

theorem IsDef.lfpSat {P : Query 0} (hP : IsDef 0 P) :
    ∃ φ : OGFO, ∀ (G : OrderedGraph) (h : 0 < G.1), ogLFPSat G h φ ↔ P G Fin.elim0 := by
  obtain ⟨ψ, hwf, hpos, hsem⟩ := hP
  refine ⟨ψ, fun G h => ?_⟩
  unfold ogLFPSat
  rw [hsem G h]
  have : (fun i : Fin 0 => (fun _ : ℕ => (⟨0, h⟩ : Fin G.1)) i) = Fin.elim0 :=
    funext fun i => i.elim0
  rw [this]
  exact ⟨fun h' => h'.2.2, fun h' => ⟨hwf, hpos, h'⟩⟩

theorem canonTable_eq {G : OrderedGraph} (h : G.2.length = G.1 * G.1) : canonTable G = G.2 := by
  apply List.ext_getElem
  · simp [canonTable, h]
  · intro m h₁ h₂
    simp [canonTable, List.getElem?_eq_getElem h₂]

theorem encodedGraph_eq {G : OrderedGraph} (h : G.2.length = G.1 * G.1) :
    encodedGraph G = bitEncode G := by
  rw [encodedGraph, canonTable_eq h]

end MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi
