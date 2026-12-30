/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.ShortestPath.Distance
public import Mathlib.Combinatorics.Quiver.Path.Decomposition
public import Mathlib.Data.Fin.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# When may two-sided shortest-path search stop?

Two-sided search runs a forward search from $s$ and a backward search to $t$ in a directed graph
with real edge costs, each settling vertices by increasing distance. When the two searches meet, may
they stop with the path through the first vertex that both have settled? No: that vertex need not
lie on a shortest path. What may be returned is the cheapest path seen across the two settled sets,
once the two radii add up to at least its cost.

**Setting.** $G$ is a directed graph on a finite set of vertices with real edge costs $c(u, v)$ and
$d(u, v)$ its distance, $+\infty$ when there is no path. $F$ and $B$ are sets of vertices and $a$,
$b$ real numbers with $s \in F$, $t \in B$, every $v$ with $d(s, v) < a$ in $F$ and every $v$ with
$d(v, t) < b$ in $B$. In two-sided search, $F$ and $B$ are the sets settled by the two runs of
Dijkstra's algorithm and $a$ and $b$ their next keys; the statements are about any sets with these
properties. $\mu$ is the least of $d(s, u) + c(u, v) + d(v, t)$ over the edges $u \to v$ with
$u \in F$ and $v \in B$ and of $d(s, v) + d(v, t)$ over $v \in F \cap B$.

* `triangleGraph`: three vertices $0, 1, 2$ with the edges $0 \to 1$, $1 \to 2$ and $0 \to 2$ of
  costs $x$, $y$ and $z$.
* `triangleGraph_meet`: with the costs $2$, $2$ and $3$, $s = 0$, $t = 2$, $F = \{0, 1\}$,
  $B = \{1, 2\}$ and $a = b = 2$, the properties above hold, the vertex $1$ lies in $F \cap B$ and
  $d(0, 1) + d(1, 2) = 4$, while $d(0, 2) = \mu = 3$.
* `meetingCost`: the cost $\mu$.
* `meetingCost_le_pathCost`: for all real costs and $F$, $B$, $a$, $b$ with the properties above,
  if $\mu \le a + b$ then $\mu$ is at most the cost of every path from $s$ to $t$.
* `meetingCost_eq_shortestPathDistance`: if every two vertices joined by a path are joined by a
  shortest path, then for $F$, $B$, $a$, $b$ with the properties above $d(s, t) \le \mu$; if
  $\mu \le a + b$ then $\mu = d(s, t)$; and if some $v \in F \cap B$ has $d(s, v) \le a$ and
  $d(v, t) \le b$ then $\mu = d(s, t)$.
* `triangleGraph_sharp`: for every $\varepsilon > 0$, with the costs $1$, $1$ and
  $2 + \varepsilon$, $s = 0$, $t = 2$, $F = \{0\}$, $B = \{2\}$ and $a = b = 1$, the properties
  above hold and $\mu = a + b + \varepsilon$, while $d(0, 2) = 2$.

**Reading.** In the triangle with the costs $2$, $2$ and $3$, the middle vertex lies in both sets
at the radii $2$, but the path through it costs $4$; the shortest path, of cost $3$, is the edge
$0 \to 2$ from $F$ to $B$. When shortest paths exist, $\mu$ equals the distance once
$\mu \le a + b$, and the last theorem shows that this condition cannot be weakened to
$\mu \le a + b + \varepsilon$.

## References

* A. V. Goldberg and C. Harrelson, *Computing the shortest path: A\* search meets graph theory*,
  SODA 2005.
* T. A. J. Nicholson, *Finding the shortest route between two points in a network*, The Computer
  Journal 9 (1966).
* I. Pohl, *Bi-directional search*, Machine Intelligence 6 (1971).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.BidirectionalStopping

open CostDigraph

variable {V : Type*} [Finite V]

/-! ### Distances and paths -/

-- The distance is at most the cost of every path.
private theorem shortestPathDistance_le_pathCost (G : CostDigraph V) {u v : V}
    (p : G.Path u v) : G.shortestPathDistance u v ≤ (G.pathCost p : EReal) := by
  classical
  have hr : @Quiver.Reachable V G.quiver u v := ⟨p⟩
  by_cases hm : ∃ q : G.Path u v, G.IsShortestPath q
  · simp only [CostDigraph.shortestPathDistance, hr, hm, ↓reduceIte, ↓reduceDIte]
    exact EReal.coe_le_coe_iff.2 (isMinOn_univ_iff.mp hm.choose_spec p)
  · simp only [CostDigraph.shortestPathDistance, hr, hm, ↓reduceIte, ↓reduceDIte]
    exact bot_le

-- The distance is the cost of a shortest path.
private theorem shortestPathDistance_eq_of_isShortestPath (G : CostDigraph V) {u v : V}
    (p : G.Path u v) (hp : G.IsShortestPath p) :
    G.shortestPathDistance u v = (G.pathCost p : EReal) := by
  classical
  have hr : @Quiver.Reachable V G.quiver u v := ⟨p⟩
  have hm : ∃ q : G.Path u v, G.IsShortestPath q := ⟨p, hp⟩
  simp only [CostDigraph.shortestPathDistance, hr, hm, ↓reduceIte, ↓reduceDIte]
  exact congrArg (fun x : ℝ => (x : EReal))
    (le_antisymm (isMinOn_univ_iff.mp hm.choose_spec p) (isMinOn_univ_iff.mp hp hm.choose))

-- Without a path the distance is `⊤`.
private theorem shortestPathDistance_of_isEmpty (G : CostDigraph V) {u v : V}
    (h : IsEmpty (G.Path u v)) : G.shortestPathDistance u v = ⊤ := by
  classical
  have hr : ¬ @Quiver.Reachable V G.quiver u v := fun ⟨p⟩ => h.false p
  simp [CostDigraph.shortestPathDistance, hr]

-- When shortest paths exist, the distance is not `⊥`.
private theorem shortestPathDistance_ne_bot (G : CostDigraph V)
    (hmin : ∀ (u v : V) (_ : G.Path u v), ∃ q : G.Path u v, G.IsShortestPath q) (u v : V) :
    G.shortestPathDistance u v ≠ ⊥ := by
  by_cases h : Nonempty (G.Path u v)
  · obtain ⟨p⟩ := h
    obtain ⟨q, hq⟩ := hmin u v p
    rw [shortestPathDistance_eq_of_isShortestPath G q hq]
    exact EReal.coe_ne_bot _
  · rw [shortestPathDistance_of_isEmpty G (not_nonempty_iff.1 h)]
    exact top_ne_bot

-- The cost of the path along one edge.
private theorem pathCost_toPath (G : CostDigraph V) {u v : V} (e : @Quiver.Hom V G.quiver u v) :
    G.pathCost (@Quiver.Hom.toPath V G.quiver u v e) = G.cost ⟨(u, v), e.down⟩ := by
  let _ : Quiver V := G.quiver
  simp only [CostDigraph.pathCost, Quiver.Hom.toPath, Quiver.Path.addWeight_cons,
    Quiver.Path.addWeight_nil, zero_add]

-- The cost of the composition of two paths.
private theorem pathCost_comp (G : CostDigraph V) {s v t : V} (p₁ : G.Path s v)
    (p₂ : G.Path v t) :
    G.pathCost (@Quiver.Path.comp V G.quiver s v t p₁ p₂) = G.pathCost p₁ + G.pathCost p₂ := by
  let _ : Quiver V := G.quiver
  simp only [CostDigraph.pathCost, Quiver.Path.addWeight_comp]

-- The cost of the path with no edge.
private theorem pathCost_nil (G : CostDigraph V) (v : V) :
    G.pathCost (@Quiver.Path.nil V G.quiver v) = 0 := by
  let _ : Quiver V := G.quiver
  rw [CostDigraph.pathCost, Quiver.Path.addWeight_nil]

-- Triangle inequality through a vertex, when shortest paths exist.
private theorem shortestPathDistance_le_add (G : CostDigraph V)
    (hmin : ∀ (u v : V) (_ : G.Path u v), ∃ q : G.Path u v, G.IsShortestPath q) (s v t : V) :
    G.shortestPathDistance s t ≤ G.shortestPathDistance s v + G.shortestPathDistance v t := by
  let _ : Quiver V := G.quiver
  by_cases h₁ : Nonempty (G.Path s v)
  · by_cases h₂ : Nonempty (G.Path v t)
    · obtain ⟨p₁⟩ := h₁
      obtain ⟨p₂⟩ := h₂
      obtain ⟨q₁, hq₁⟩ := hmin s v p₁
      obtain ⟨q₂, hq₂⟩ := hmin v t p₂
      rw [shortestPathDistance_eq_of_isShortestPath G q₁ hq₁,
        shortestPathDistance_eq_of_isShortestPath G q₂ hq₂, ← EReal.coe_add,
        ← pathCost_comp G q₁ q₂]
      exact shortestPathDistance_le_pathCost G _
    · rw [shortestPathDistance_of_isEmpty G (not_nonempty_iff.1 h₂),
        EReal.add_top_of_ne_bot (shortestPathDistance_ne_bot G hmin s v)]
      exact le_top
  · rw [shortestPathDistance_of_isEmpty G (not_nonempty_iff.1 h₁),
      EReal.top_add_of_ne_bot (shortestPathDistance_ne_bot G hmin v t)]
    exact le_top

-- Triangle inequality through an edge, when shortest paths exist.
private theorem shortestPathDistance_le_add_edge (G : CostDigraph V)
    (hmin : ∀ (u v : V) (_ : G.Path u v), ∃ q : G.Path u v, G.IsShortestPath q) {s u v t : V}
    (e : G.Adj u v) :
    G.shortestPathDistance s t ≤
      G.shortestPathDistance s u + (G.cost ⟨(u, v), e⟩ : EReal) + G.shortestPathDistance v t := by
  let _ : Quiver V := G.quiver
  have hd : G.shortestPathDistance u v ≤ (G.cost ⟨(u, v), e⟩ : EReal) := by
    have h := shortestPathDistance_le_pathCost G (Quiver.Hom.toPath (⟨e⟩ : u ⟶ v))
    rwa [pathCost_toPath] at h
  calc G.shortestPathDistance s t
      ≤ G.shortestPathDistance s u + G.shortestPathDistance u t :=
        shortestPathDistance_le_add G hmin s u t
    _ ≤ G.shortestPathDistance s u + (G.shortestPathDistance u v + G.shortestPathDistance v t) :=
        add_le_add le_rfl (shortestPathDistance_le_add G hmin u v t)
    _ ≤ G.shortestPathDistance s u + ((G.cost ⟨(u, v), e⟩ : EReal) + G.shortestPathDistance v t) :=
        add_le_add le_rfl (add_le_add hd le_rfl)
    _ = _ := (add_assoc _ _ _).symm

/-! ### The cost of the best path seen -/

/-- **The cost of the best path seen across a forward and a backward set of vertices.** Let $G$ be a
directed graph on a finite set of vertices with real edge costs $c(u, v)$, and let $d(u, v)$ be its
distance: $+\infty$ when there is no path from $u$ to $v$, $-\infty$ when there are paths but none
of least cost, and otherwise the least cost of a path. For vertices $s$, $t$ and sets $F$, $B$ of
vertices, the cost is the least, in the extended reals, of $d(s, u) + c(u, v) + d(v, t)$ over the
edges $u \to v$ with $u \in F$ and $v \in B$ and of $d(s, v) + d(v, t)$ over the vertices
$v \in F \cap B$; it is $+\infty$ when there is no such edge and no such vertex. In two-sided
search, $F$ and $B$ are the vertices settled from $s$ and to $t$.

Source: in substance, the cost of the best path seen that two-sided search keeps in A. V. Goldberg
and C. Harrelson, *Computing the shortest path: A\* search meets graph theory*, SODA 2005; written
here for any two sets of vertices. -/
noncomputable def meetingCost (G : CostDigraph V) (s t : V) (F B : Set V) : EReal :=
  min (⨅ (u : V) (v : V) (h : u ∈ F ∧ v ∈ B ∧ G.Adj u v),
      G.shortestPathDistance s u + (G.cost ⟨(u, v), h.2.2⟩ : EReal) + G.shortestPathDistance v t)
    (⨅ (v : V) (_ : v ∈ F ∧ v ∈ B), G.shortestPathDistance s v + G.shortestPathDistance v t)

private theorem meetingCost_le_edge (G : CostDigraph V) {s t : V} {F B : Set V} {u v : V}
    (hu : u ∈ F) (hv : v ∈ B) (e : G.Adj u v) :
    meetingCost G s t F B ≤
      G.shortestPathDistance s u + (G.cost ⟨(u, v), e⟩ : EReal) + G.shortestPathDistance v t :=
  min_le_of_left_le (iInf_le_of_le u (iInf_le_of_le v (iInf_le_of_le ⟨hu, hv, e⟩ le_rfl)))

private theorem meetingCost_le_vertex (G : CostDigraph V) {s t : V} {F B : Set V} {v : V}
    (hF : v ∈ F) (hB : v ∈ B) :
    meetingCost G s t F B ≤ G.shortestPathDistance s v + G.shortestPathDistance v t :=
  min_le_of_right_le (iInf_le_of_le v (iInf_le_of_le ⟨hF, hB⟩ le_rfl))

/-- **When the forward and backward radii $a$ and $b$ add up to at least the cost $\mu$ of the best
path seen, $\mu$ is at most the cost of every path from $s$ to $t$, for all real edge costs.** Let
$G$ be a directed graph on a finite set of vertices with real edge costs $c(u, v)$ and distance
$d(u, v)$ ($+\infty$ without a path, $-\infty$ when no path has least cost). Let $s$, $t$ be
vertices, $a$, $b$ real numbers and $F$, $B$ any sets of vertices with $s \in F$, $t \in B$, every
$v$ with $d(s, v) < a$ in $F$ and every $v$ with $d(v, t) < b$ in $B$. Let $\mu$ be the least of
$d(s, u) + c(u, v) + d(v, t)$ over the edges $u \to v$ with $u \in F$, $v \in B$ and of
$d(s, v) + d(v, t)$ over $v \in F \cap B$. If $\mu \le a + b$, then $\mu$ is at most the cost of
every path from $s$ to $t$.

Source: in substance, the stopping criterion of two-sided search in A. V. Goldberg and C. Harrelson,
*Computing the shortest path: A\* search meets graph theory*, SODA 2005; written here for any sets
with these properties and all real costs; the proof is derived here. -/
theorem meetingCost_le_pathCost (G : CostDigraph V) {s t : V} {F B : Set V} {a b : ℝ}
    (hs : s ∈ F) (ht : t ∈ B) (hF : ∀ v, G.shortestPathDistance s v < a → v ∈ F)
    (hB : ∀ v, G.shortestPathDistance v t < b → v ∈ B)
    (hμ : meetingCost G s t F B ≤ ((a + b : ℝ) : EReal)) (p : G.Path s t) :
    meetingCost G s t F B ≤ (G.pathCost p : EReal) := by
  let _ : Quiver V := G.quiver
  by_cases htF : t ∈ F
  · calc meetingCost G s t F B
        ≤ G.shortestPathDistance s t + G.shortestPathDistance t t := meetingCost_le_vertex G htF ht
      _ ≤ (G.pathCost p : EReal) + ((0 : ℝ) : EReal) := by
          refine add_le_add (shortestPathDistance_le_pathCost G p) ?_
          have h := shortestPathDistance_le_pathCost G (@Quiver.Path.nil V G.quiver t)
          rwa [pathCost_nil] at h
      _ = (G.pathCost p : EReal) := by rw [EReal.coe_zero, add_zero]
  · obtain ⟨u, hu, v, hv, e, p₁, p₂, hp⟩ :=
      Quiver.Path.exists_mem_notMem_hom_path_path_of_notMem_mem p F hs htF
    have hcost : G.pathCost p = G.pathCost p₁ + G.cost ⟨(u, v), e.down⟩ + G.pathCost p₂ := by
      rw [hp, pathCost_comp, pathCost_comp, pathCost_toPath, add_assoc]
    by_contra hlt
    rw [not_le] at hlt
    -- the vertex `v` lies at distance at least `a` from `s`
    have hav : (a : EReal) ≤ G.shortestPathDistance s v := by
      by_contra h
      exact hv (hF v (not_le.1 h))
    have h1 : G.shortestPathDistance s v ≤
        ((G.pathCost p₁ + G.cost ⟨(u, v), e.down⟩ : ℝ) : EReal) := by
      have h := shortestPathDistance_le_pathCost G (p₁.comp e.toPath)
      rwa [pathCost_comp, pathCost_toPath] at h
    have ha : a ≤ G.pathCost p₁ + G.cost ⟨(u, v), e.down⟩ :=
      EReal.coe_le_coe_iff.1 (hav.trans h1)
    have hpab : G.pathCost p < a + b := EReal.coe_lt_coe_iff.1 (hlt.trans_le hμ)
    -- so the vertex `v` lies at distance less than `b` from `t`, and is in `B`
    have h2 : G.shortestPathDistance v t < b := by
      refine (shortestPathDistance_le_pathCost G p₂).trans_lt (EReal.coe_lt_coe_iff.2 ?_)
      linarith
    have hvB := hB v h2
    have h3 := meetingCost_le_edge G (s := s) (t := t) hu hvB e.down
    have h4 : G.shortestPathDistance s u + (G.cost ⟨(u, v), e.down⟩ : EReal) +
        G.shortestPathDistance v t ≤ (G.pathCost p : EReal) := by
      rw [hcost, EReal.coe_add, EReal.coe_add]
      exact add_le_add (add_le_add (shortestPathDistance_le_pathCost G p₁) le_rfl)
        (shortestPathDistance_le_pathCost G p₂)
    exact absurd (h3.trans h4) (not_le.2 hlt)

/-- **If every two vertices joined by a path are joined by a shortest path, the cost $\mu$ of the
best path seen across a forward and a backward set is at least the distance $d(s, t)$, and equal to
it once the radii $a$ and $b$ add up to at least $\mu$, also when the two sets share a vertex $v$
with $d(s, v) \le a$ and $d(v, t) \le b$.** Let $G$ be a directed graph on a finite set of vertices
with real edge costs $c(u, v)$ and distance $d(u, v)$ ($+\infty$ without a path), and assume that
whenever there is a path from $u$ to $v$ there is one of least cost. Let $s$, $t$ be vertices, $a$,
$b$ real numbers and $F$, $B$ any sets of vertices with $s \in F$, $t \in B$, every $v$ with
$d(s, v) < a$ in $F$ and every $v$ with $d(v, t) < b$ in $B$. Let $\mu$ be the least of
$d(s, u) + c(u, v) + d(v, t)$ over the edges $u \to v$ with $u \in F$, $v \in B$ and of
$d(s, v) + d(v, t)$ over $v \in F \cap B$. Then:

1. $d(s, t) \le \mu$;
2. if $\mu \le a + b$, then $\mu = d(s, t)$;
3. if some $v \in F \cap B$ has $d(s, v) \le a$ and $d(v, t) \le b$, then $\mu = d(s, t)$.

Source: in substance, the stopping criterion of item 2 is that of two-sided search in A. V. Goldberg
and C. Harrelson, *Computing the shortest path: A\* search meets graph theory*, SODA 2005, and the
rule of item 3, to stop once a vertex is settled from both sides and to return the best path seen,
is that of T. A. J. Nicholson, *Finding the shortest route between two points in a network*, The
Computer Journal 9 (1966), and I. Pohl, *Bi-directional search*, Machine Intelligence 6 (1971);
written here for any sets with these properties; the proof is derived here. -/
theorem meetingCost_eq_shortestPathDistance (G : CostDigraph V)
    (hmin : ∀ (u v : V) (_ : G.Path u v), ∃ q : G.Path u v, G.IsShortestPath q) {s t : V}
    {F B : Set V} {a b : ℝ} (hs : s ∈ F) (ht : t ∈ B)
    (hF : ∀ v, G.shortestPathDistance s v < a → v ∈ F)
    (hB : ∀ v, G.shortestPathDistance v t < b → v ∈ B) :
    G.shortestPathDistance s t ≤ meetingCost G s t F B ∧
      (meetingCost G s t F B ≤ ((a + b : ℝ) : EReal) →
        meetingCost G s t F B = G.shortestPathDistance s t) ∧
      (∀ v ∈ F, v ∈ B → G.shortestPathDistance s v ≤ a → G.shortestPathDistance v t ≤ b →
        meetingCost G s t F B = G.shortestPathDistance s t) := by
  have h1 : G.shortestPathDistance s t ≤ meetingCost G s t F B := by
    refine le_min (le_iInf fun u => le_iInf fun v => le_iInf fun h => ?_)
      (le_iInf fun v => le_iInf fun _ => shortestPathDistance_le_add G hmin s v t)
    exact shortestPathDistance_le_add_edge G hmin h.2.2
  have h2 : meetingCost G s t F B ≤ ((a + b : ℝ) : EReal) →
      meetingCost G s t F B = G.shortestPathDistance s t := by
    intro hμ
    refine le_antisymm ?_ h1
    by_cases hne : Nonempty (G.Path s t)
    · obtain ⟨p⟩ := hne
      obtain ⟨q, hq⟩ := hmin s t p
      rw [shortestPathDistance_eq_of_isShortestPath G q hq]
      exact meetingCost_le_pathCost G hs ht hF hB hμ q
    · rw [shortestPathDistance_of_isEmpty G (not_nonempty_iff.1 hne)]
      exact le_top
  refine ⟨h1, h2, fun v hvF hvB hva hvb => h2 ?_⟩
  calc meetingCost G s t F B
      ≤ G.shortestPathDistance s v + G.shortestPathDistance v t := meetingCost_le_vertex G hvF hvB
    _ ≤ (a : EReal) + (b : EReal) := add_le_add hva hvb
    _ = ((a + b : ℝ) : EReal) := (EReal.coe_add a b).symm

/-! ### A triangle -/

/-- **A triangle with three edges.** For real numbers $x$, $y$ and $z$, the directed graph on the
vertices $0, 1, 2$ with the edges $0 \to 1$ of cost $x$, $1 \to 2$ of cost $y$ and $0 \to 2$ of cost
$z$, and no other edge.

Source: introduced here. -/
noncomputable def triangleGraph (x y z : ℝ) : CostDigraph (Fin 3) where
  Adj m n := m < n
  loopless v := lt_irrefl v
  cost e := if e.1 = (0, 1) then x else if e.1 = (1, 2) then y else z

-- A path of the triangle goes from a smaller vertex to a larger one, or is empty.
private theorem le_of_path {x y z : ℝ} {m n : Fin 3} (p : (triangleGraph x y z).Path m n) :
    m ≤ n := by
  let _ : Quiver (Fin 3) := (triangleGraph x y z).quiver
  induction p with
  | nil => exact le_rfl
  | cons _ e ih => exact ih.trans (le_of_lt e.down)

-- The cost of a path is at least the difference of the values of a potential at its ends.
private theorem potential_le_pathCost (G : CostDigraph V) (D : V → ℝ)
    (hD : ∀ (u v : V) (h : G.Adj u v), D v ≤ D u + G.cost ⟨(u, v), h⟩) {u v : V}
    (p : G.Path u v) : D v - D u ≤ G.pathCost p := by
  let _ : Quiver V := G.quiver
  induction p with
  | nil => simp [pathCost_nil]
  | @cons w x q e ih =>
    have hc : G.pathCost (q.cons e) = G.pathCost q + G.cost ⟨(w, x), e.down⟩ := by
      simp only [CostDigraph.pathCost, Quiver.Path.addWeight_cons]
    rw [hc]
    linarith [hD w x e.down]

-- The distances of the triangle.
private theorem triangle_distances (x y z : ℝ) :
    (triangleGraph x y z).shortestPathDistance 0 0 = ((0 : ℝ) : EReal) ∧
      (triangleGraph x y z).shortestPathDistance 0 1 = (x : EReal) ∧
      (triangleGraph x y z).shortestPathDistance 0 2 = ((min z (x + y) : ℝ) : EReal) ∧
      (triangleGraph x y z).shortestPathDistance 1 1 = ((0 : ℝ) : EReal) ∧
      (triangleGraph x y z).shortestPathDistance 1 2 = (y : EReal) ∧
      (triangleGraph x y z).shortestPathDistance 2 2 = ((0 : ℝ) : EReal) ∧
      (triangleGraph x y z).shortestPathDistance 1 0 = ⊤ ∧
      (triangleGraph x y z).shortestPathDistance 2 0 = ⊤ ∧
      (triangleGraph x y z).shortestPathDistance 2 1 = ⊤ := by
  set G := triangleGraph x y z with hG
  let _ : Quiver (Fin 3) := G.quiver
  have e01 : G.Adj 0 1 := show (0 : Fin 3) < 1 by decide
  have e12 : G.Adj 1 2 := show (1 : Fin 3) < 2 by decide
  have e02 : G.Adj 0 2 := show (0 : Fin 3) < 2 by decide
  have c01 : G.cost ⟨(0, 1), e01⟩ = x := rfl
  have c12 : G.cost ⟨(1, 2), e12⟩ = y := rfl
  have c02 : G.cost ⟨(0, 2), e02⟩ = z := rfl
  -- two potentials
  set D : Fin 3 → ℝ := ![0, x, min z (x + y)] with hDdef
  set D' : Fin 3 → ℝ := ![max (-x) (y - z), 0, y] with hD'def
  have hcases : ∀ u v : Fin 3, u < v → (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2) := by
    decide
  have hD : ∀ (u v : Fin 3) (h : G.Adj u v), D v ≤ D u + G.cost ⟨(u, v), h⟩ := by
    intro u v h
    rcases hcases u v h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · change D 1 ≤ D 0 + x
      simp [D]
    · change D 2 ≤ D 1 + y
      simp [D]
    · change D 2 ≤ D 0 + z
      simp [D]
  have hD' : ∀ (u v : Fin 3) (h : G.Adj u v), D' v ≤ D' u + G.cost ⟨(u, v), h⟩ := by
    intro u v h
    rcases hcases u v h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · change D' 1 ≤ D' 0 + x
      simp only [D', Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith [le_max_left (-x) (y - z)]
    · change D' 2 ≤ D' 1 + y
      simp [D']
    · change D' 2 ≤ D' 0 + z
      simp only [D', Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
      linarith [le_max_right (-x) (y - z)]
  -- the paths
  have hcost1 : G.pathCost (Quiver.Hom.toPath (⟨e01⟩ : (0 : Fin 3) ⟶ 1)) = x := by
    rw [pathCost_toPath]
    exact c01
  have hcost2 : G.pathCost (Quiver.Hom.toPath (⟨e12⟩ : (1 : Fin 3) ⟶ 2)) = y := by
    rw [pathCost_toPath]
    exact c12
  have hcost3 : G.pathCost (Quiver.Hom.toPath (⟨e02⟩ : (0 : Fin 3) ⟶ 2)) = z := by
    rw [pathCost_toPath]
    exact c02
  have hcost4 : G.pathCost ((Quiver.Hom.toPath (⟨e01⟩ : (0 : Fin 3) ⟶ 1)).comp
      (Quiver.Hom.toPath (⟨e12⟩ : (1 : Fin 3) ⟶ 2))) = x + y := by
    rw [pathCost_comp, hcost1, hcost2]
  have hloop : ∀ v : Fin 3, G.shortestPathDistance v v = ((0 : ℝ) : EReal) := by
    intro v
    rw [shortestPathDistance_eq_of_isShortestPath G (@Quiver.Path.nil _ G.quiver v)
      (isMinOn_univ_iff.mpr fun q => ?_), pathCost_nil]
    rw [pathCost_nil]
    have := potential_le_pathCost G D hD q
    simpa using this
  have hnone : ∀ m n : Fin 3, n < m → G.shortestPathDistance m n = ⊤ := by
    intro m n hnm
    exact shortestPathDistance_of_isEmpty G ⟨fun p => absurd (le_of_path p) (not_le.2 hnm)⟩
  refine ⟨hloop 0, ?_, ?_, hloop 1, ?_, hloop 2, hnone 1 0 (by decide), hnone 2 0 (by decide),
    hnone 2 1 (by decide)⟩
  · rw [shortestPathDistance_eq_of_isShortestPath G _ (isMinOn_univ_iff.mpr fun q => ?_), hcost1]
    rw [hcost1]
    have := potential_le_pathCost G D hD q
    simpa [D] using this
  · rcases le_total z (x + y) with hzy | hzy
    · rw [shortestPathDistance_eq_of_isShortestPath G _ (isMinOn_univ_iff.mpr fun q => ?_),
        hcost3, min_eq_left hzy]
      rw [hcost3]
      have := potential_le_pathCost G D hD q
      simpa [D, min_eq_left hzy] using this
    · rw [shortestPathDistance_eq_of_isShortestPath G _ (isMinOn_univ_iff.mpr fun q => ?_),
        hcost4, min_eq_right hzy]
      rw [hcost4]
      have := potential_le_pathCost G D hD q
      simpa [D, min_eq_right hzy] using this
  · rw [shortestPathDistance_eq_of_isShortestPath G _ (isMinOn_univ_iff.mpr fun q => ?_), hcost2]
    rw [hcost2]
    have := potential_le_pathCost G D' hD' q
    simpa [D'] using this

/-- **In the triangle with the costs $2$, $2$ and $3$, the vertex shared by the forward set
$\{0, 1\}$ and the backward set $\{1, 2\}$ at the radii $2$ does not lie on a shortest path, while
the cost of the best path seen is the distance $3$.** In the directed graph on the vertices $0$,
$1$, $2$ with the edges $0 \to 1$ and $1 \to 2$ of cost $2$ and $0 \to 2$ of cost $3$, with distance
$d$, let $F = \{0, 1\}$, $B = \{1, 2\}$ and $a = b = 2$. Then every $v$ with $d(0, v) < 2$ lies in
$F$, every $v$ with $d(v, 2) < 2$ lies in $B$, the vertex $1$ lies in $F \cap B$, and
$d(0, 1) + d(1, 2) = 4$, while $d(0, 2) = 3$ and the least $\mu$ of $d(0, u) + c(u, v) + d(v, 2)$
over the edges $u \to v$ with $u \in F$, $v \in B$ and of $d(0, v) + d(v, 2)$ over $v \in F \cap B$
is $3 \le a + b$.

Source: derived here. -/
theorem triangleGraph_meet :
    (∀ v, (triangleGraph 2 2 3).shortestPathDistance 0 v < ((2 : ℝ) : EReal) →
        v ∈ ({0, 1} : Set (Fin 3))) ∧
      (∀ v, (triangleGraph 2 2 3).shortestPathDistance v 2 < ((2 : ℝ) : EReal) →
        v ∈ ({1, 2} : Set (Fin 3))) ∧
      (1 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) ∩ {1, 2} ∧
      (triangleGraph 2 2 3).shortestPathDistance 0 1 +
          (triangleGraph 2 2 3).shortestPathDistance 1 2 = ((4 : ℝ) : EReal) ∧
      (triangleGraph 2 2 3).shortestPathDistance 0 2 = ((3 : ℝ) : EReal) ∧
      meetingCost (triangleGraph 2 2 3) 0 2 {0, 1} {1, 2} = ((3 : ℝ) : EReal) := by
  obtain ⟨d00, d01, d02, d11, d12, d22, d10, d20, d21⟩ := triangle_distances 2 2 3
  have hm : min (3 : ℝ) (2 + 2) = 3 := by norm_num
  rw [hm] at d02
  refine ⟨fun v hv => ?_, fun v hv => ?_, by simp, ?_, d02, ?_⟩
  · fin_cases v
    · simp
    · simp
    · simp only [Fin.reduceFinMk, Fin.isValue] at hv
      rw [d02, EReal.coe_lt_coe_iff] at hv
      norm_num at hv
  · fin_cases v
    · simp only [Fin.zero_eta, Fin.isValue] at hv
      rw [d02, EReal.coe_lt_coe_iff] at hv
      norm_num at hv
    · simp
    · simp
  · rw [d01, d12, ← EReal.coe_add]
    norm_num
  · apply le_antisymm
    · have e02 : (triangleGraph 2 2 3).Adj 0 2 := show (0 : Fin 3) < 2 by decide
      have h := meetingCost_le_edge (triangleGraph 2 2 3) (s := 0) (t := 2) (F := {0, 1})
        (B := {1, 2}) (u := 0) (v := 2) (by simp) (by simp) e02
      have hc : (triangleGraph 2 2 3).cost ⟨(0, 2), e02⟩ = 3 := rfl
      rw [d00, d22, hc, ← EReal.coe_add, ← EReal.coe_add] at h
      simpa using h
    · refine le_min (le_iInf fun u => le_iInf fun v => le_iInf fun h => ?_)
        (le_iInf fun v => le_iInf fun h => ?_)
      · obtain ⟨hu, hv, he⟩ := h
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · have hc : (triangleGraph 2 2 3).cost ⟨(0, 1), he⟩ = 2 := rfl
          rw [d00, d12, hc, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
          norm_num
        · have hc : (triangleGraph 2 2 3).cost ⟨(0, 2), he⟩ = 3 := rfl
          rw [d00, d22, hc, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
          norm_num
        · exact absurd he (lt_irrefl _)
        · have hc : (triangleGraph 2 2 3).cost ⟨(1, 2), he⟩ = 2 := rfl
          rw [d01, d22, hc, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
          norm_num
      · obtain ⟨hu, hv⟩ := h
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with h' | h'
        · exact absurd h' (by decide)
        · exact absurd h' (by decide)
        · rw [d01, d12, ← EReal.coe_add, EReal.coe_le_coe_iff]
          norm_num
        · exact absurd h' (by decide)

/-- **For every $\varepsilon > 0$, the condition $\mu \le a + b$ cannot be weakened to
$\mu \le a + b + \varepsilon$: in the triangle with the costs $1$, $1$ and $2 + \varepsilon$, the
forward set $\{0\}$ and the backward set $\{2\}$ at the radii $a = b = 1$ give
$\mu = a + b + \varepsilon$ and the distance $2$.** In the directed graph on the vertices $0$, $1$,
$2$ with the edges $0 \to 1$ and $1 \to 2$ of cost $1$ and $0 \to 2$ of cost $2 + \varepsilon$, with
distance $d$, let $F = \{0\}$, $B = \{2\}$ and $a = b = 1$. Then every $v$ with $d(0, v) < 1$ lies
in $F$, every $v$ with $d(v, 2) < 1$ lies in $B$, the least $\mu$ of $d(0, u) + c(u, v) + d(v, 2)$
over the edges $u \to v$ with $u \in F$, $v \in B$ and of $d(0, v) + d(v, 2)$ over $v \in F \cap B$
is $2 + \varepsilon$, and $d(0, 2) = 2$.

Source: derived here. -/
theorem triangleGraph_sharp {ε : ℝ} (hε : 0 < ε) :
    (∀ v, (triangleGraph 1 1 (2 + ε)).shortestPathDistance 0 v < ((1 : ℝ) : EReal) →
        v ∈ ({0} : Set (Fin 3))) ∧
      (∀ v, (triangleGraph 1 1 (2 + ε)).shortestPathDistance v 2 < ((1 : ℝ) : EReal) →
        v ∈ ({2} : Set (Fin 3))) ∧
      meetingCost (triangleGraph 1 1 (2 + ε)) 0 2 {0} {2} = ((1 + 1 + ε : ℝ) : EReal) ∧
      (triangleGraph 1 1 (2 + ε)).shortestPathDistance 0 2 = ((2 : ℝ) : EReal) := by
  obtain ⟨d00, d01, d02, d11, d12, d22, d10, d20, d21⟩ := triangle_distances 1 1 (2 + ε)
  have hm : min (2 + ε) (1 + 1) = 2 := by
    rw [min_eq_right (by linarith)]
    norm_num
  rw [hm] at d02
  refine ⟨fun v hv => ?_, fun v hv => ?_, ?_, d02⟩
  · fin_cases v
    · simp
    · simp only [Fin.mk_one, Fin.isValue] at hv
      rw [d01, EReal.coe_lt_coe_iff] at hv
      norm_num at hv
    · simp only [Fin.reduceFinMk, Fin.isValue] at hv
      rw [d02, EReal.coe_lt_coe_iff] at hv
      norm_num at hv
  · fin_cases v
    · simp only [Fin.zero_eta, Fin.isValue] at hv
      rw [d02, EReal.coe_lt_coe_iff] at hv
      norm_num at hv
    · simp only [Fin.mk_one, Fin.isValue] at hv
      rw [d12, EReal.coe_lt_coe_iff] at hv
      norm_num at hv
    · simp
  · have e02 : (triangleGraph 1 1 (2 + ε)).Adj 0 2 := show (0 : Fin 3) < 2 by decide
    have hc : (triangleGraph 1 1 (2 + ε)).cost ⟨(0, 2), e02⟩ = 2 + ε := rfl
    apply le_antisymm
    · have h := meetingCost_le_edge (triangleGraph 1 1 (2 + ε)) (s := 0) (t := 2) (F := {0})
        (B := {2}) (u := 0) (v := 2) (by simp) (by simp) e02
      rw [d00, d22, hc, ← EReal.coe_add, ← EReal.coe_add] at h
      refine h.trans (le_of_eq ?_)
      congr 1
      ring
    · refine le_min (le_iInf fun u => le_iInf fun v => le_iInf fun h => ?_)
        (le_iInf fun v => le_iInf fun h => ?_)
      · obtain ⟨hu, hv, he⟩ := h
        simp only [Set.mem_singleton_iff] at hu hv
        subst hu
        subst hv
        rw [d00, d22, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
        have hc' : (triangleGraph 1 1 (2 + ε)).cost ⟨(0, 2), he⟩ = 2 + ε := rfl
        rw [hc']
        linarith
      · obtain ⟨hu, hv⟩ := h
        simp only [Set.mem_singleton_iff] at hu hv
        exact absurd (hu.symm.trans hv) (by decide)

end Cslib.Algorithms.Lean.BidirectionalStopping
