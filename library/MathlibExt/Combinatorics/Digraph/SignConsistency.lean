/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Order.Units
public import MathlibExt.Combinatorics.Digraph.LabeledDigraph

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Sign consistency, balance and the degree of monotonicity of signed digraphs

A signed digraph is a labeled directed graph `G` whose edges carry labels in `ℤˣ = {1, -1}`
(the sign of the influence of the source of an edge on its target). Loops and parallel edges
are allowed.

* `LabeledDigraph.Chain`: undirected chains, which follow edges in either direction and
  record the edge used at each step; `LabeledDigraph.Chain.parity`: the product of the signs of
  the edges of a chain, counted with multiplicity.
* `LabeledDigraph.IsBalanced`: every closed undirected chain has parity `1`.
* `LabeledDigraph.IsSignConsistent`: some vertex labeling `L : V → ℤˣ` satisfies
  `w(e) = L(u) L(v)` on every edge `e` from `u` to `v`.
* `LabeledDigraph.consistentEdges`, `LabeledDigraph.maxConsistentEdges` and
  `LabeledDigraph.degreeOfMonotonicity`: the sign consistency problem and the degree of
  monotonicity `M = |F| / |E|` of a finite signed digraph.

Main results:

* `LabeledDigraph.isBalanced_iff_isSignConsistent`: a signed digraph is balanced exactly when it
  is sign consistent.
* `LabeledDigraph.degreeOfMonotonicity_le_one`, `LabeledDigraph.degreeOfMonotonicity_pos`:
  whenever `M` is defined, that is, whenever there is an edge, `M ≤ 1`, and `0 < M` when no edge
  is a loop.
* `LabeledDigraph.degreeOfMonotonicity_eq_one_iff`: when there is an edge, `M = 1` exactly
  when the signed digraph is balanced.
* `LabeledDigraph.IsBalanced.parity_eq`: in a balanced signed digraph, two undirected chains
  with the same ends have the same parity, and no closed directed chain (a feedback loop) has
  parity `-1` (`LabeledDigraph.IsBalanced.not_exists_isDirected_parity_eq_neg_one`).
* `LabeledDigraph.noIncoherentFeedForward_noNegativeLoop_not_isBalanced`: a signed digraph on
  four vertices, without loops, in which any two directed chains with the same ends have the same
  parity and every closed directed chain has parity `1`, but which is not balanced.

## Implementation notes

The source works with a directed graph `G = (V, E, w)` with an edge set `E ⊆ V × V` and signs
`w : E → {-1, 1}` (§III.A, p. 3); its closed undirected chains are lists of vertices with equal
first and last entries, any two consecutive entries being joined by an edge in either direction
(§V, p. 9). Here the edges form a type of their own, as in `LabeledDigraph`, and a chain records
the edge used at each step, so that two edges between the same vertices (for example `u → v` and
`v → u` with different signs) give different chains. The degree of monotonicity takes values in
`Option ℚ`: it is `none` when there is no edge, where the quotient `|F| / |E|` would be `0 / 0`.

The lemmas `LabeledDigraph.Chain.isDirected_nil`, `LabeledDigraph.Chain.isDirected_forward`,
`LabeledDigraph.Chain.not_isDirected_backward`, `LabeledDigraph.Chain.parity_nil`,
`LabeledDigraph.Chain.parity_forward`, `LabeledDigraph.Chain.parity_backward`,
`LabeledDigraph.isBalanced_iff`, `LabeledDigraph.isSignConsistent_iff`,
`LabeledDigraph.mem_consistentEdges`, `LabeledDigraph.maxConsistentEdges_def`,
`LabeledDigraph.degreeOfMonotonicity_eq_some` and `LabeledDigraph.degreeOfMonotonicity_eq_none_iff`
unfold the definitions for other modules.

## References

* R. Albert, B. DasGupta, R. Hegde, G. S. Sivanathan, A. Gitter, G. Gürsoy, P. Paul and
  E. Sontag, *A new computationally efficient measure of topological redundancy of biological
  and social networks*, arXiv:1108.6113v2 (2011), §III.A, p. 3; §V, pp. 8–9
-/

public section

namespace MetaMathlibExt

namespace LabeledDigraph

variable {V E L : Type*}

/-- **Undirected chain of a directed graph.** In a labeled directed graph $G$, an undirected chain
from a vertex $u$ to a vertex $w$ follows edges of $G$ in either direction and records the edge used
at each step. Undirected chains are defined inductively: for every vertex $v$ there is the empty
chain from $v$ to $v$; if $e$ is an edge from $u$ to $v$ and $p$ is an undirected chain from $v$ to
$w$, then traversing $e$ forwards and then following $p$ is an undirected chain from $u$ to $w$; and
if $e$ is an edge from $v$ to $u$ and $p$ is an undirected chain from $v$ to $w$, then traversing
$e$ backwards and then following $p$ is an undirected chain from $u$ to $w$. An undirected chain
from a vertex to itself is closed.

Source: introduced here, for the closed undirected chains of R. Albert, B. DasGupta, R. Hegde,
G. S. Sivanathan, A. Gitter, G. Gürsoy, P. Paul and E. Sontag, *A new computationally efficient
measure of topological redundancy of biological and social networks*, arXiv:1108.6113v2 (2011),
§V, p. 9, which are defined there as sequences of vertices with equal first and last entries whose
consecutive entries are joined by an edge in either direction. -/
inductive Chain (G : LabeledDigraph V E L) : V → V → Type _
  | nil (v : V) : Chain G v v
  | forward {u w : V} (e : E) (hu : G.src e = u) (p : Chain G (G.tgt e) w) : Chain G u w
  | backward {u w : V} (e : E) (hu : G.tgt e = u) (p : Chain G (G.src e) w) : Chain G u w

namespace Chain

variable {G : LabeledDigraph V E L}

/-- **Directed chain.** An undirected chain of a labeled directed graph is directed when it
traverses every one of its edges forwards, from the source of the edge to its target. A closed
directed chain is a feedback loop.

Source: introduced here. -/
def IsDirected : {u w : V} → G.Chain u w → Prop
  | _, _, .nil _ => True
  | _, _, .forward _ _ p => p.IsDirected
  | _, _, .backward _ _ _ => False

-- Unfolds `Chain.IsDirected` on the empty chain.
@[simp]
theorem isDirected_nil (v : V) : (Chain.nil v : G.Chain v v).IsDirected := trivial

-- Unfolds `Chain.IsDirected` on a chain that starts with a forward step.
@[simp]
theorem isDirected_forward {u w : V} (e : E) (hu : G.src e = u) (p : G.Chain (G.tgt e) w) :
    (Chain.forward e hu p).IsDirected ↔ p.IsDirected := Iff.rfl

-- Unfolds `Chain.IsDirected` on a chain that starts with a backward step.
@[simp]
theorem not_isDirected_backward {u w : V} (e : E) (hu : G.tgt e = u) (p : G.Chain (G.src e) w) :
    ¬ (Chain.backward e hu p).IsDirected := id

/-- The concatenation of a chain from `u` to `v` and a chain from `v` to `w`. -/
private def append : {u v w : V} → G.Chain u v → G.Chain v w → G.Chain u w
  | _, _, _, .nil _, q => q
  | _, _, _, .forward e hu p, q => .forward e hu (p.append q)
  | _, _, _, .backward e hu p, q => .backward e hu (p.append q)

/-- The chain from `v` to `u` that traverses the edges of a chain from `u` to `v` in the
opposite order and in the opposite directions. -/
private def reverse : {u v : V} → G.Chain u v → G.Chain v u
  | _, _, .nil v => .nil v
  | _, _, .forward e hu p => p.reverse.append (.backward e rfl (hu ▸ .nil _))
  | _, _, .backward e hu p => p.reverse.append (.forward e rfl (hu ▸ .nil _))

end Chain

section Parity

variable {G : LabeledDigraph V E ℤˣ}

/-- **Parity of an undirected chain.** In a signed directed graph $G$, whose edges $e$ carry signs
$w(e) \in \{1, -1\}$, the parity of an undirected chain is the product of the signs $w(e)$ of
the edges it traverses, in either direction, counted with multiplicity. The empty chain has
parity $1$.

Source: introduced here, following R. Albert, B. DasGupta, R. Hegde, G. S. Sivanathan,
A. Gitter, G. Gürsoy, P. Paul and E. Sontag, *A new computationally efficient measure of
topological redundancy of biological and social networks*, arXiv:1108.6113v2 (2011), §III.A, p. 3,
where the parity of a path is the product of the signs of its edges. -/
def Chain.parity : {u w : V} → G.Chain u w → ℤˣ
  | _, _, .nil _ => 1
  | _, _, .forward e _ p => G.label e * p.parity
  | _, _, .backward e _ p => G.label e * p.parity

namespace Chain

-- Unfolds `Chain.parity` on the empty chain.
@[simp]
theorem parity_nil (v : V) : (Chain.nil v : G.Chain v v).parity = 1 := by
  simp [Chain.parity]

-- Unfolds `Chain.parity` on a chain that starts with a forward step.
@[simp]
theorem parity_forward {u w : V} (e : E) (hu : G.src e = u) (p : G.Chain (G.tgt e) w) :
    (Chain.forward e hu p).parity = G.label e * p.parity := by
  simp [Chain.parity]

-- Unfolds `Chain.parity` on a chain that starts with a backward step.
@[simp]
theorem parity_backward {u w : V} (e : E) (hu : G.tgt e = u) (p : G.Chain (G.src e) w) :
    (Chain.backward e hu p).parity = G.label e * p.parity := by
  simp [Chain.parity]

private theorem parity_append {u v w : V} (p : G.Chain u v) (q : G.Chain v w) :
    (p.append q).parity = p.parity * q.parity := by
  induction p with
  | nil => simp [append]
  | forward e hu p ih => simp [append, ih, mul_assoc]
  | backward e hu p ih => simp [append, ih, mul_assoc]

private theorem parity_cast_right {a b c : V} (h : b = c) (p : G.Chain a b) :
    (h ▸ p : G.Chain a c).parity = p.parity := by
  subst h
  rfl

private theorem parity_reverse {u v : V} (p : G.Chain u v) : p.reverse.parity = p.parity := by
  induction p with
  | nil => rfl
  | forward e hu p ih =>
    simp only [reverse, parity_append, ih, parity_backward, parity_forward]
    rw [parity_cast_right, parity_nil, mul_one, mul_comm]
  | backward e hu p ih =>
    simp only [reverse, parity_append, ih, parity_backward, parity_forward]
    rw [parity_cast_right, parity_nil, mul_one, mul_comm]

-- If a vertex labeling `s` makes every edge consistent, the parity of every chain from `u` to
-- `w` is `s u * s w`.
theorem parity_eq_mul_of_forall {s : V → ℤˣ}
    (hs : ∀ e, G.label e = s (G.src e) * s (G.tgt e)) {u w : V} (p : G.Chain u w) :
    p.parity = s u * s w := by
  induction p with
  | nil v => simp [Int.units_mul_self]
  | forward e hu p ih =>
    subst hu
    rw [parity_forward, ih, hs, mul_assoc, ← mul_assoc (s (G.tgt e)), Int.units_mul_self,
      one_mul]
  | backward e hu p ih =>
    subst hu
    rw [parity_backward, ih, hs, mul_comm (s (G.src e)), mul_assoc, ← mul_assoc (s (G.src e)),
      Int.units_mul_self, one_mul]

end Chain

end Parity

section Balance

variable (G : LabeledDigraph V E ℤˣ)

/-- **Balanced signed directed graph.** A signed directed graph $G$, whose edges $e$ carry signs
$w(e) \in \{1, -1\}$, is balanced when every closed undirected chain of $G$ has parity $1$: for
every vertex $v$ and every undirected chain from $v$ to $v$, which follows edges in either
direction and may repeat vertices and edges, the product of the signs of the edges it
traverses, counted with multiplicity, is $1$.

Source: introduced here, for the condition on closed undirected chains in Lemma 2 of
R. Albert, B. DasGupta, R. Hegde, G. S. Sivanathan, A. Gitter, G. Gürsoy, P. Paul and
E. Sontag, *A new computationally efficient measure of topological redundancy of biological and
social networks*, arXiv:1108.6113v2 (2011), §V, p. 9, which is stated there for a directed graph
whose edges form a set of ordered pairs of vertices. -/
def IsBalanced : Prop :=
  ∀ (v : V) (c : G.Chain v v), c.parity = 1

/-- **Sign consistent signed directed graph.** A signed directed graph $G$ with vertex set $V$,
whose edges $e$ from $u$ to $v$ carry signs $w(e) \in \{1, -1\}$, is sign consistent when some
vertex labeling $L : V \to \{1, -1\}$ satisfies $w(e) = L(u) L(v)$ for every edge $e$, where $u$ is
the source and $v$ the target of $e$.

Source: introduced here, following the consistent edges of R. Albert, B. DasGupta, R. Hegde,
G. S. Sivanathan, A. Gitter, G. Gürsoy, P. Paul and E. Sontag, *A new computationally efficient
measure of topological redundancy of biological and social networks*, arXiv:1108.6113v2 (2011),
§V, p. 9, which are defined there for a directed graph whose edges form a set of ordered pairs of
vertices. -/
def IsSignConsistent : Prop :=
  ∃ s : V → ℤˣ, ∀ e, G.label e = s (G.src e) * s (G.tgt e)

variable {G}

-- Unfolds `IsBalanced`.
theorem isBalanced_iff : G.IsBalanced ↔ ∀ (v : V) (c : G.Chain v v), c.parity = 1 := Iff.rfl

-- Unfolds `IsSignConsistent`.
theorem isSignConsistent_iff :
    G.IsSignConsistent ↔ ∃ s : V → ℤˣ, ∀ e, G.label e = s (G.src e) * s (G.tgt e) := Iff.rfl

/-- Connectedness by undirected chains, as a setoid on the vertices. -/
private def chainSetoid (G : LabeledDigraph V E ℤˣ) : Setoid V where
  r u v := Nonempty (G.Chain u v)
  iseqv :=
    { refl := fun v => ⟨.nil v⟩
      symm := fun ⟨p⟩ => ⟨p.reverse⟩
      trans := fun ⟨p⟩ ⟨q⟩ => ⟨p.append q⟩ }

/-- **Balance is sign consistency.** A signed directed graph $G$ with vertex set $V$, whose edges
$e$ from $u$ to $v$ carry signs $w(e) \in \{1, -1\}$, is balanced, that is, every closed
undirected chain of $G$, which follows edges in either direction from a vertex back to itself,
has parity $1$ (the product of the signs of the edges it traverses, counted with multiplicity,
is $1$), if and only if some vertex labeling $L : V \to \{1, -1\}$ satisfies $w(e) = L(u) L(v)$
for every edge $e$. Loops and parallel edges are allowed.

Source: derived here. -/
theorem isBalanced_iff_isSignConsistent : G.IsBalanced ↔ G.IsSignConsistent := by
  constructor
  · intro hb
    let S := chainSetoid G
    -- a root in the class of each vertex, and a chain from the root to the vertex
    have hroot : ∀ v, Nonempty (G.Chain (Quotient.mk S v).out v) := fun v =>
      Quotient.mk_out (s := S) v
    let path : ∀ v, G.Chain (Quotient.mk S v).out v := fun v => (hroot v).some
    refine ⟨fun v => (path v).parity, fun e => ?_⟩
    have hq : Quotient.mk S (G.src e) = Quotient.mk S (G.tgt e) :=
      Quotient.sound ⟨.forward e rfl (.nil _)⟩
    have hr : (Quotient.mk S (G.src e)).out = (Quotient.mk S (G.tgt e)).out := by rw [hq]
    -- the closed chain: from the root to the source, along `e`, and back from the target
    have key : ∀ (r₁ r₂ : V), r₁ = r₂ → ∀ (p₁ : G.Chain r₁ (G.src e))
        (p₂ : G.Chain r₂ (G.tgt e)), G.label e = p₁.parity * p₂.parity := by
      rintro r₁ r₂ rfl p₁ p₂
      have hc := hb _ (p₁.append (Chain.forward e rfl p₂.reverse))
      rw [Chain.parity_append, Chain.parity_forward, Chain.parity_reverse] at hc
      calc G.label e = p₁.parity * p₁.parity * G.label e * (p₂.parity * p₂.parity) := by
            rw [Int.units_mul_self, Int.units_mul_self, one_mul, mul_one]
        _ = p₁.parity * (p₁.parity * (G.label e * p₂.parity)) * p₂.parity := by ac_rfl
        _ = p₁.parity * p₂.parity := by rw [hc, mul_one]
    exact key _ _ hr (path (G.src e)) (path (G.tgt e))
  · rintro ⟨s, hs⟩ v c
    rw [Chain.parity_eq_mul_of_forall hs c, Int.units_mul_self]

end Balance

section DegreeOfMonotonicity

variable (G : LabeledDigraph V E ℤˣ)

/-- **Consistent edges of a vertex labeling.** For a signed directed graph $G$ with vertex set $V$
and finitely many edges, whose edges $e$ from $u$ to $v$ carry signs $w(e) \in \{1, -1\}$, and a
vertex labeling $L : V \to \{1, -1\}$, the consistent edges of $L$ form the set
$F_L = \{e : w(e) = L(u) L(v)\}$ of the edges $e$ whose sign is the product of the labels of their
source $u$ and target $v$.

Source: introduced here, for the consistent edges of R. Albert, B. DasGupta, R. Hegde,
G. S. Sivanathan, A. Gitter, G. Gürsoy, P. Paul and E. Sontag, *A new computationally efficient
measure of topological redundancy of biological and social networks*, arXiv:1108.6113v2 (2011),
§V, p. 9, which are defined there for a directed graph whose edges form a set of ordered pairs of
vertices. -/
def consistentEdges [Fintype E] (s : V → ℤˣ) : Finset E :=
  Finset.univ.filter fun e => G.label e = s (G.src e) * s (G.tgt e)

/-- **Optimum of the sign consistency problem.** For a signed directed graph $G$ with a finite
vertex set $V$ and finitely many edges, whose edges $e$ from $u$ to $v$ carry signs
$w(e) \in \{1, -1\}$, the sign consistency problem asks for a vertex labeling $L : V \to \{1, -1\}$
with the largest number of consistent edges, the edges $e$ with $w(e) = L(u) L(v)$. This is that
largest number, $\max_L |F_L|$, the maximum over all labelings $L$ of the number of consistent edges
of $L$.

Source: introduced here, for the sign consistency problem of R. Albert, B. DasGupta, R. Hegde,
G. S. Sivanathan, A. Gitter, G. Gürsoy, P. Paul and E. Sontag, *A new computationally efficient
measure of topological redundancy of biological and social networks*, arXiv:1108.6113v2 (2011),
§V, p. 9, which is posed there for a directed graph whose edges form a set of ordered pairs of
vertices. -/
def maxConsistentEdges [Fintype V] [DecidableEq V] [Fintype E] : ℕ :=
  Finset.univ.sup fun s : V → ℤˣ => (G.consistentEdges s).card

/-- **Degree of monotonicity.** For a signed directed graph $G = (V, E, w)$ with a finite vertex set
$V$ and a finite, nonempty edge set $E$, whose edges $e$ from $u$ to $v$ carry signs
$w(e) \in \{1, -1\}$, the degree of monotonicity is

$$\mathsf{M} = \frac{|F|}{|E|},$$

where $|E|$ is the number of edges and $|F|$ is the largest number of consistent edges of a vertex
labeling $L : V \to \{1, -1\}$, the edges $e$ with $w(e) = L(u) L(v)$: the number of edges that a
best labeling makes consistent. When $G$ has no edge, the degree of monotonicity is undefined.

Source: introduced here, for the degree of monotonicity of R. Albert, B. DasGupta, R. Hegde,
G. S. Sivanathan, A. Gitter, G. Gürsoy, P. Paul and E. Sontag, *A new computationally efficient
measure of topological redundancy of biological and social networks*, arXiv:1108.6113v2 (2011),
§V, p. 9, (6), which is defined there for a directed graph whose edges form a set of ordered pairs
of vertices; that it is undefined for a graph without edges follows the ATLAS roadmap page *Degree
of monotonicity of a signed network via sign consistency*. -/
def degreeOfMonotonicity [Fintype V] [DecidableEq V] [Fintype E] : Option ℚ :=
  if Fintype.card E = 0 then none else some ((G.maxConsistentEdges : ℚ) / Fintype.card E)

variable {G}

-- Unfolds membership in `consistentEdges`.
@[simp]
theorem mem_consistentEdges [Fintype E] {s : V → ℤˣ} {e : E} :
    e ∈ G.consistentEdges s ↔ G.label e = s (G.src e) * s (G.tgt e) := by
  simp [consistentEdges]

-- Unfolds `maxConsistentEdges`.
theorem maxConsistentEdges_def [Fintype V] [DecidableEq V] [Fintype E] :
    G.maxConsistentEdges = Finset.univ.sup fun s : V → ℤˣ => (G.consistentEdges s).card := by
  rw [maxConsistentEdges]

theorem consistentEdges_card_le [Fintype E] (s : V → ℤˣ) :
    (G.consistentEdges s).card ≤ Fintype.card E :=
  Finset.card_filter_le _ _

theorem card_consistentEdges_le_max [Fintype V] [DecidableEq V] [Fintype E] (s : V → ℤˣ) :
    (G.consistentEdges s).card ≤ G.maxConsistentEdges :=
  Finset.le_sup (f := fun s : V → ℤˣ => (G.consistentEdges s).card) (Finset.mem_univ s)

theorem exists_card_consistentEdges_eq_max [Fintype V] [DecidableEq V] [Fintype E] :
    ∃ s : V → ℤˣ, (G.consistentEdges s).card = G.maxConsistentEdges := by
  obtain ⟨s, -, hs⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (V → ℤˣ))
    Finset.univ_nonempty fun s : V → ℤˣ => (G.consistentEdges s).card
  exact ⟨s, hs.symm⟩

theorem maxConsistentEdges_le_card [Fintype V] [DecidableEq V] [Fintype E] :
    G.maxConsistentEdges ≤ Fintype.card E :=
  Finset.sup_le fun s _ => consistentEdges_card_le s

-- Unfolds `degreeOfMonotonicity`: it is `none` exactly when there is no edge.
theorem degreeOfMonotonicity_eq_none_iff [Fintype V] [DecidableEq V] [Fintype E] :
    G.degreeOfMonotonicity = none ↔ IsEmpty E := by
  rw [degreeOfMonotonicity, ← Fintype.card_eq_zero_iff]
  split_ifs with h <;> simp [h]

-- Unfolds `degreeOfMonotonicity` when there is an edge.
theorem degreeOfMonotonicity_eq_some [Fintype V] [DecidableEq V] [Fintype E] [Nonempty E] :
    G.degreeOfMonotonicity = some ((G.maxConsistentEdges : ℚ) / Fintype.card E) := by
  rw [degreeOfMonotonicity]
  simp [Fintype.card_ne_zero]

theorem nonempty_of_degreeOfMonotonicity_eq_some [Fintype V] [DecidableEq V] [Fintype E]
    {q : ℚ} (hq : G.degreeOfMonotonicity = some q) : Nonempty E := by
  by_contra h
  rw [not_nonempty_iff, ← degreeOfMonotonicity_eq_none_iff (G := G), hq] at h
  exact Option.some_ne_none q h

/-- **The degree of monotonicity is at most one.** Let $G$ be a signed directed graph with a
finite vertex set $V$ and finitely many edges, whose edges $e$ from $u$ to $v$ carry signs
$w(e) \in \{1, -1\}$. Whenever its degree of monotonicity $\mathsf{M} = |F| / |E|$ is defined,
that is, whenever $G$ has an edge, $\mathsf{M} \le 1$; here $|E|$ is the number of edges and $|F|$
the largest number of edges $e$ with $w(e) = L(u) L(v)$ for a vertex labeling
$L : V \to \{1, -1\}$.

Source: the ATLAS roadmap page *Degree of monotonicity of a signed network via sign consistency*. -/
theorem degreeOfMonotonicity_le_one [Fintype V] [DecidableEq V] [Fintype E] {q : ℚ}
    (hq : G.degreeOfMonotonicity = some q) : q ≤ 1 := by
  have := nonempty_of_degreeOfMonotonicity_eq_some hq
  rw [degreeOfMonotonicity_eq_some, Option.some_inj] at hq
  subst hq
  have h : (G.maxConsistentEdges : ℚ) ≤ Fintype.card E := by
    exact_mod_cast maxConsistentEdges_le_card (G := G)
  exact div_le_one_of_le₀ h (Nat.cast_nonneg _)

/-- **The degree of monotonicity is positive.** Let $G$ be a signed directed graph with a finite
vertex set $V$ and finitely many edges, none of which is a loop (an edge from a vertex to
itself), whose edges $e$ from $u$ to $v$ carry signs $w(e) \in \{1, -1\}$. Whenever its degree of
monotonicity $\mathsf{M} = |F| / |E|$ is defined, that is, whenever $G$ has an edge,
$0 < \mathsf{M}$; here $|E|$ is the number of edges and $|F|$ the largest number of edges $e$ with
$w(e) = L(u) L(v)$ for a vertex labeling $L : V \to \{1, -1\}$. Loops are excluded as in the
graphs of dynamical systems of the page cited below, where diagonal terms give no edge.

Source: the ATLAS roadmap page *Degree of monotonicity of a signed network via sign consistency*. -/
theorem degreeOfMonotonicity_pos [Fintype V] [DecidableEq V] [Fintype E]
    (hG : ∀ e, G.src e ≠ G.tgt e) {q : ℚ} (hq : G.degreeOfMonotonicity = some q) : 0 < q := by
  have hne := nonempty_of_degreeOfMonotonicity_eq_some hq
  obtain ⟨e₀⟩ := id hne
  rw [degreeOfMonotonicity_eq_some, Option.some_inj] at hq
  subst hq
  let s : V → ℤˣ := fun v => if v = G.tgt e₀ then G.label e₀ else 1
  have he₀ : e₀ ∈ G.consistentEdges s := by
    simp [consistentEdges, s, hG e₀]
  have h1 : 0 < G.maxConsistentEdges :=
    lt_of_lt_of_le (Finset.card_pos.2 ⟨e₀, he₀⟩) (card_consistentEdges_le_max s)
  have h2 : (0 : ℚ) < G.maxConsistentEdges := by exact_mod_cast h1
  have h3 : (0 : ℚ) < Fintype.card E := by exact_mod_cast Fintype.card_pos (α := E)
  exact div_pos h2 h3

-- The optimum of the sign consistency problem counts every edge exactly when the signed digraph
-- is sign consistent.
theorem maxConsistentEdges_eq_card_iff [Fintype V] [DecidableEq V] [Fintype E] :
    G.maxConsistentEdges = Fintype.card E ↔ G.IsSignConsistent := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := exists_card_consistentEdges_eq_max (G := G)
    refine ⟨s, fun e => ?_⟩
    have hall : G.consistentEdges s = Finset.univ :=
      Finset.eq_univ_of_card _ (hs.trans h)
    have : e ∈ G.consistentEdges s := hall ▸ Finset.mem_univ e
    simpa [consistentEdges] using this
  · rintro ⟨s, hs⟩
    refine le_antisymm maxConsistentEdges_le_card ?_
    have hall : G.consistentEdges s = Finset.univ :=
      Finset.eq_univ_iff_forall.2 fun e => by simp [consistentEdges, hs e]
    calc Fintype.card E = (G.consistentEdges s).card := by rw [hall, Finset.card_univ]
      _ ≤ G.maxConsistentEdges := card_consistentEdges_le_max s

/-- **Degree of monotonicity one is balance.** Let $G$ be a signed directed graph with a finite
vertex set $V$ and at least one edge, finitely many, whose edges $e$ from $u$ to $v$ carry signs
$w(e) \in \{1, -1\}$. Its degree of monotonicity $\mathsf{M} = |F| / |E|$, where $|E|$ is the
number of edges and $|F|$ the largest number of edges $e$ with $w(e) = L(u) L(v)$ for a vertex
labeling $L : V \to \{1, -1\}$, equals $1$ if and only if every closed undirected chain of $G$,
which follows edges in either direction from a vertex back to itself, has parity $1$: the
product of the signs of the edges it traverses, counted with multiplicity, is $1$.

Source: the ATLAS roadmap page *Degree of monotonicity of a signed network via sign consistency*. -/
theorem degreeOfMonotonicity_eq_one_iff [Fintype V] [DecidableEq V] [Fintype E] [Nonempty E] :
    G.degreeOfMonotonicity = some 1 ↔ G.IsBalanced := by
  rw [degreeOfMonotonicity_eq_some, Option.some_inj, isBalanced_iff_isSignConsistent,
    ← maxConsistentEdges_eq_card_iff,
    div_eq_one_iff_eq (show ((Fintype.card E : ℕ) : ℚ) ≠ 0 by
      exact_mod_cast Fintype.card_ne_zero), Nat.cast_inj]

end DegreeOfMonotonicity

section Consequences

variable {G : LabeledDigraph V E ℤˣ}

/-- **Chains with the same ends in a balanced signed digraph.** Let $G$ be a balanced signed
directed graph: every closed undirected chain of $G$, which follows edges in either direction from a
vertex back to itself, has parity $1$, the parity of a chain being the product of the signs
$w(e) \in \{1, -1\}$ of the edges it traverses, counted with multiplicity. Then every two undirected
chains from a vertex $u$ to a vertex $v$ have the same parity. In particular, two directed chains
from $u$ to $v$ (chains that traverse each of their edges from its source to its target), such as
the two branches of a feed-forward loop, have the same parity.

Source: derived here, for the consequence of Lemma 2 in R. Albert, B. DasGupta, R. Hegde,
G. S. Sivanathan, A. Gitter, G. Gürsoy, P. Paul and E. Sontag, *A new computationally efficient
measure of topological redundancy of biological and social networks*, arXiv:1108.6113v2 (2011),
§V, p. 9, that a monotone system has no incoherent feed-forward loop. -/
theorem IsBalanced.parity_eq (hG : G.IsBalanced) {u v : V} (p q : G.Chain u v) :
    p.parity = q.parity := by
  have h := hG u (p.append q.reverse)
  rw [Chain.parity_append, Chain.parity_reverse] at h
  calc p.parity = p.parity * q.parity * q.parity := by
        rw [mul_assoc, Int.units_mul_self, mul_one]
    _ = q.parity := by rw [h, one_mul]

/-- **No negative feedback loop in a balanced signed digraph.** Let $G$ be a balanced signed
directed graph: every closed undirected chain of $G$, which follows edges in either direction from a
vertex back to itself, has parity $1$, the parity of a chain being the product of the signs
$w(e) \in \{1, -1\}$ of the edges it traverses, counted with multiplicity. Then no closed directed
chain, which traverses each of its edges from its source to its target and returns to its starting
vertex, has parity $-1$: $G$ has no negative feedback loop.

Source: derived here, for the consequence of Lemma 2 in R. Albert, B. DasGupta, R. Hegde,
G. S. Sivanathan, A. Gitter, G. Gürsoy, P. Paul and E. Sontag, *A new computationally efficient
measure of topological redundancy of biological and social networks*, arXiv:1108.6113v2 (2011),
§V, p. 9, that a monotone system has no negative feedback loop. -/
theorem IsBalanced.not_exists_isDirected_parity_eq_neg_one (hG : G.IsBalanced) (v : V) :
    ¬ ∃ c : G.Chain v v, c.IsDirected ∧ c.parity = -1 := by
  rintro ⟨c, -, hc⟩
  rw [hG v c] at hc
  exact absurd hc (by decide)

end Consequences

section Example

/-- The signed digraph on the vertices `0, 1, 2, 3` with the edges `0 → 1` and `2 → 1` of sign
`1`, `0 → 3` of sign `-1` and `2 → 3` of sign `1`. -/
private def fourCycleExample : LabeledDigraph (Fin 4) (Fin 4) ℤˣ where
  src := ![0, 2, 0, 2]
  tgt := ![1, 1, 3, 3]
  label := ![1, 1, -1, 1]

/-- In `fourCycleExample`, a directed chain from a vertex without outgoing edge is empty. -/
private theorem fourCycleExample_directed_of_sink {u w : Fin 4}
    (p : fourCycleExample.Chain u w) (hp : p.IsDirected) (hu : u = 1 ∨ u = 3) :
    u = w ∧ p.parity = 1 := by
  cases p with
  | nil => exact ⟨rfl, rfl⟩
  | forward e he p =>
    subst he
    fin_cases e <;> simp [fourCycleExample] at hu
  | backward e he p => exact absurd hp id

/-- In `fourCycleExample`, a directed chain is empty or a single edge. -/
private theorem fourCycleExample_directed {u w : Fin 4} (p : fourCycleExample.Chain u w)
    (hp : p.IsDirected) :
    (u = w ∧ p.parity = 1) ∨ ∃ e, fourCycleExample.src e = u ∧ fourCycleExample.tgt e = w ∧
      p.parity = fourCycleExample.label e := by
  cases p with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | forward e he p =>
    have hsink : fourCycleExample.tgt e = 1 ∨ fourCycleExample.tgt e = 3 := by
      fin_cases e <;> simp [fourCycleExample]
    obtain ⟨hw, hpar⟩ := fourCycleExample_directed_of_sink p hp hsink
    exact Or.inr ⟨e, he, hw, by rw [Chain.parity_forward, hpar, mul_one]⟩
  | backward e he p => exact absurd hp id

/-- **Feedback loops and feed-forward loops do not decide balance.** There is a signed directed
graph $G$ with four vertices and four edges, none of which is a loop, in which every closed
directed chain (a feedback loop) has parity $1$ and every two directed chains with the same
ends (the two branches of a feed-forward loop) have the same parity, but which is not balanced:
some closed undirected chain of $G$, following edges in either direction, has parity $-1$.
Here a chain is directed when it traverses each of its edges from source to target, and the
parity of a chain is the product of the signs of the edges it traverses.

Source: R. Albert, B. DasGupta, R. Hegde, G. S. Sivanathan, A. Gitter, G. Gürsoy, P. Paul and
E. Sontag, *A new computationally efficient measure of topological redundancy of biological and
social networks*, arXiv:1108.6113v2 (2011), §V, p. 9, Fig. 7, for the network; the statement is
derived here. -/
theorem noIncoherentFeedForward_noNegativeLoop_not_isBalanced :
    ∃ G : LabeledDigraph (Fin 4) (Fin 4) ℤˣ, (∀ e, G.src e ≠ G.tgt e) ∧
      (∀ (v : Fin 4) (c : G.Chain v v), c.IsDirected → c.parity = 1) ∧
      (∀ (u v : Fin 4) (p q : G.Chain u v), p.IsDirected → q.IsDirected →
        p.parity = q.parity) ∧ ¬ G.IsBalanced := by
  have hloop : ∀ e, fourCycleExample.src e ≠ fourCycleExample.tgt e := by
    decide
  have huniq : ∀ e e', fourCycleExample.src e = fourCycleExample.src e' →
      fourCycleExample.tgt e = fourCycleExample.tgt e' → e = e' := by
    decide
  refine ⟨fourCycleExample, hloop, fun v c hc => ?_, fun u v p q hp hq => ?_, fun hb => ?_⟩
  · rcases fourCycleExample_directed c hc with ⟨-, h⟩ | ⟨e, h1, h2, -⟩
    · exact h
    · exact absurd (h1.trans h2.symm) (hloop e)
  · rcases fourCycleExample_directed p hp with ⟨huv, h⟩ | ⟨e, h1, h2, h⟩ <;>
      rcases fourCycleExample_directed q hq with ⟨huv', h'⟩ | ⟨e', h1', h2', h'⟩
    · rw [h, h']
    · exact absurd (h1'.trans (huv.trans h2'.symm)) (hloop e')
    · exact absurd (h1.trans (huv'.trans h2.symm)) (hloop e)
    · rw [h, h', huniq e e' (h1.trans h1'.symm) (h2.trans h2'.symm)]
  · have h := hb 0 (.forward 0 rfl (.backward 1 rfl (.forward 3 rfl (.backward 2 rfl
      (.nil 0)))))
    exact absurd h (by decide)

end Example

end LabeledDigraph

end MetaMathlibExt
