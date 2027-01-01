/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.DirectedAdjacency
public import Cslib.Algorithms.Lean.TimeM
import Batteries.Data.Vector.Lemmas

/-!
# Dense Dijkstra shortest paths

This module implements the dense-array form of Dijkstra's algorithm for an ordered finite
directed graph. It follows Cormen, Leiserson, Rivest, and Stein, *Introduction to Algorithms*,
fourth edition, Section 22.3, pages 620--624.

`none` represents an infinite distance. Minimum selection scans the full vertex list on every
round, and relaxation scans every outgoing adjacency entry, including duplicates and self-loops.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.DirectedAdjacency

universe u

variable {V : Type u}

/-- **Endpoint-weight sum along a vertex list.** Given a weight $w(u, v) \in \mathbb{N}$ for each
ordered pair of vertices, the weight of a list of vertices $v_0, v_1, \dots, v_k$ is
$w(v_0, v_1) + w(v_1, v_2) + \dots + w(v_{k-1}, v_k)$. In particular the empty list and every
one-vertex list have weight $0$. -/
@[expose] public def pathWeight (weight : V → V → Nat) : List V → Nat
  | [] | [_] => 0
  | source :: target :: rest =>
      weight source target + pathWeight weight (target :: rest)

/-- **Walks of a given weight.** Let $G$ be a directed graph given by adjacency lists, let
$w(u, v) \in \mathbb{N}$ be a weight for each ordered pair of vertices, let $s$ and $t$ be
vertices and let $d$ be a natural number. Then $s$ reaches $t$ with weight $d$ when there is a
nonempty list of vertices $v_0, v_1, \dots, v_k$ with $v_0 = s$, $v_k = t$ and each $v_{i+1}$ in
the adjacency list of $v_i$, such that $w(v_0, v_1) + \dots + w(v_{k-1}, v_k) = d$. -/
@[expose] public def HasPathWeight (graph : DirectedAdjacency V) (weight : V → V → Nat)
    (source target : V) (distance : Nat) : Prop :=
  ∃ path, path.IsChainFromTo graph.Edge source target ∧
    pathWeight weight path = distance

/-- **Reachability via weighted walks.** Let $G$ be a directed graph given by adjacency lists and
let $w(u, v) \in \mathbb{N}$ be a weight for each ordered pair of vertices. For vertices $s$ and
$t$, $t$ is reachable from $s$ in $G$ if and only if there is a natural number $d$ such that $s$
reaches $t$ with weight $d$ with respect to $w$. -/
public theorem reachable_iff_exists_hasPathWeight (graph : DirectedAdjacency V)
    (weight : V → V → Nat) (source target : V) :
    graph.Reachable source target ↔
      ∃ distance, HasPathWeight graph weight source target distance := by
  constructor
  · intro reachable
    obtain ⟨length, walk⟩ := reachable_iff_exists_walk.mp reachable
    obtain ⟨path, chain, -⟩ := walk.exists_isChainFromTo
    exact ⟨pathWeight weight path, path, chain, rfl⟩
  · rintro ⟨_, path, chain, -⟩
    exact chain.reflTransGen

private lemma pathWeight_cons_of_ne_nil (weight : V → V → Nat) (source : V)
    {path : List V} (hne : path ≠ []) :
    pathWeight weight (source :: path) =
      weight source (path.head hne) + pathWeight weight path := by
  cases path with
  | nil => contradiction
  | cons target rest => rfl

private lemma pathWeight_append_singleton (weight : V → V → Nat) {path : List V}
    (hne : path ≠ []) (target : V) :
    pathWeight weight (path ++ [target]) =
      pathWeight weight path + weight (path.getLast hne) target := by
  induction path with
  | nil => contradiction
  | cons source rest induction =>
      cases rest with
      | nil => simp [pathWeight]
      | cons next rest =>
          simpa [pathWeight, Nat.add_assoc] using
            congrArg (weight source next + ·) (induction (by simp))

-- A walk of weight `d` to `previous`, extended by an edge to `target`, is a walk of weight
-- `d + weight previous target` to `target`.
public lemma HasPathWeight.snoc {graph : DirectedAdjacency V} {weight : V → V → Nat}
    {source previous target : V} {distance : Nat}
    (path : HasPathWeight graph weight source previous distance)
    (edge : graph.Edge previous target) :
    HasPathWeight graph weight source target (distance + weight previous target) := by
  obtain ⟨vertices, chain, hweight⟩ := path
  refine ⟨vertices ++ [target], chain.snoc edge, ?_⟩
  rw [pathWeight_append_singleton weight chain.ne_nil, chain.getLast_eq, hweight]

/-- **Cost of dense Dijkstra.** A Dijkstra cost is a pair of natural numbers that counts two
kinds of events separately: the number of vertex entries inspected during minimum selection,
and the number of adjacency-list entries inspected during relaxation. -/
public structure DijkstraCost where
  /-- Vertex entries inspected by minimum selection. -/
  minScans : Nat
  /-- Adjacency entries inspected by relaxation. -/
  edgeRelaxations : Nat
  deriving DecidableEq

public instance : Zero DijkstraCost where
  zero := ⟨0, 0⟩

public instance : Add DijkstraCost where
  add left right :=
    ⟨left.minScans + right.minScans,
      left.edgeRelaxations + right.edgeRelaxations⟩

public instance : AddMonoid DijkstraCost where
  add_assoc left middle right := by
    rcases left with ⟨leftScan, leftRelax⟩
    rcases middle with ⟨middleScan, middleRelax⟩
    rcases right with ⟨rightScan, rightRelax⟩
    change DijkstraCost.mk (leftScan + middleScan + rightScan)
      (leftRelax + middleRelax + rightRelax) =
      DijkstraCost.mk (leftScan + (middleScan + rightScan))
        (leftRelax + (middleRelax + rightRelax))
    rw [Nat.add_assoc, Nat.add_assoc]
  zero_add cost := by
    rcases cost with ⟨scan, relax⟩
    change DijkstraCost.mk (0 + scan) (0 + relax) = DijkstraCost.mk scan relax
    simp
  add_zero cost := by
    rcases cost with ⟨scan, relax⟩
    change DijkstraCost.mk (scan + 0) (relax + 0) = DijkstraCost.mk scan relax
    simp
  nsmul count cost :=
    ⟨count * cost.minScans, count * cost.edgeRelaxations⟩
  nsmul_zero cost := by
    rcases cost with ⟨scan, relax⟩
    change DijkstraCost.mk (0 * scan) (0 * relax) = DijkstraCost.mk 0 0
    simp
  nsmul_succ count cost := by
    rcases cost with ⟨scan, relax⟩
    change DijkstraCost.mk ((count + 1) * scan) ((count + 1) * relax) =
      DijkstraCost.mk (count * scan + scan) (count * relax + relax)
    rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul]

/-- **Total Dijkstra cost.** The total of a Dijkstra cost record is its number of vertex entries
inspected by minimum selection plus its number of adjacency entries inspected by relaxation. -/
@[expose] public def DijkstraCost.total (cost : DijkstraCost) : Nat :=
  cost.minScans + cost.edgeRelaxations

/-- **Output of Dijkstra's algorithm.** For vertices $0, \dots, n-1$, a Dijkstra result consists
of a source vertex $s$, a distance entry $d(v)$ for each vertex $v$ that is either a natural
number or $\infty$, and a predecessor entry $p(v)$ for each vertex $v$ that is either a vertex or
undefined. The entries are stored as arrays of length $n$; $d(v)$ is meant as the computed
distance from $s$ to $v$ and $p(v)$ as the vertex before $v$ on a shortest path from $s$. -/
public structure DijkstraResult (n : Nat) where
  /-- The starting vertex. -/
  source : Fin n
  /-- Final distance estimates, with `none` denoting infinity. -/
  distance : Vector (Option Nat) n
  /-- Shortest-path predecessor pointers. -/
  predecessor : Vector (Option (Fin n)) n

/-- **Path recovery from Dijkstra predecessors.** Let a Dijkstra result on $n$ vertices have
source $s$ and predecessor entries $p$. The path to a vertex $t$ follows predecessors backwards:
starting from $u_0 = t$, as long as $u_i \ne s$ it sets $u_{i+1} = p(u_i)$. If $u_k = s$ for
some $k \le n$, the result is the list $u_k, u_{k-1}, \dots, u_0$ from $s$ to $t$. If some
$p(u_i)$ is undefined before $s$ is reached, or $s$ is not reached within $n$ steps, there is no
result. -/
public def DijkstraResult.pathTo? {n : Nat} (result : DijkstraResult n) (target : Fin n) :
    Option (List (Fin n)) :=
  let rec @[reducible] go (current : Fin n) : Nat → Option (List (Fin n))
    | 0 => if current = result.source then some [result.source] else none
    | fuel + 1 =>
        if current = result.source then
          some [result.source]
        else
          match result.predecessor.get current with
          | none => none
          | some previous => (go previous fuel).map fun path => path ++ [current]
  go target n

/-- **Dense Dijkstra's algorithm.** Let $G$ be a directed graph on the vertices $0, \dots, n-1$
given by a fixed enumeration of its vertices and adjacency lists, let $w(u, v) \in \mathbb{N}$ be
a weight for each ordered pair of vertices, and let $s$ be a source vertex. The algorithm starts
with $d(s) = 0$, $d(v) = \infty$ for $v \ne s$, no predecessors and no settled vertices, and runs
$n$ rounds. In each round it scans all vertices in the order of the enumeration of $G$ and
selects the first unsettled vertex $u$ in that order whose value $d(u)$ is minimal among
unsettled vertices; if every vertex is settled the round does nothing. Otherwise it marks $u$
settled and, for each entry $v$ of the adjacency list of $u$ in order, if $v$ is unsettled,
$d(u)$ is finite and $d(u) + w(u, v) < d(v)$, it sets $d(v) := d(u) + w(u, v)$ and makes $u$ the
predecessor of $v$. The result is $s$ together with the final distances and predecessors. The
cost charges one minimum-selection step for each vertex inspected during selection and one
relaxation step for each adjacency entry inspected during relaxation. -/
public def dijkstra {n : Nat} (graph : DirectedAdjacency (Fin n))
    (weight : Fin n → Fin n → Nat) (source : Fin n) :
    TimeM DijkstraCost (DijkstraResult n) :=
  let State := Vector (Option Nat) n × Vector (Option (Fin n)) n ×
    Vector Bool n × Vector (Option Nat) n × List (Fin n)
  let update {α : Type} (values : Vector α n) (index : Fin n) (value : α) :
      Vector α n :=
    values.set index.val value index.isLt
  let distanceLess (left right : Option Nat) : Bool :=
    match left, right with
    | some leftDistance, some rightDistance => leftDistance < rightDistance
    | some _, none => true
    | none, _ => false
  let consider (state : State) (best : Option (Fin n))
      (candidate : Fin n) : Option (Fin n) :=
    if state.2.2.1.get candidate then
      best
    else
      match best with
      | none => some candidate
      | some current =>
          if distanceLess (state.1.get candidate) (state.1.get current) then
            some candidate
          else
            best
  let rec @[reducible] selectLoop (state : State) :
      List (Fin n) → Option (Fin n) → TimeM DijkstraCost (Option (Fin n))
    | [], best => pure best
    | candidate :: rest, best => do
        TimeM.tick { minScans := 1, edgeRelaxations := 0 }
        selectLoop state rest (consider state best candidate)
  let relaxOne (previous target : Fin n) (state : State) : State :=
    if state.2.2.1.get target then
      state
    else
      match state.1.get previous with
      | none => state
      | some previousDistance =>
          let candidate := previousDistance + weight previous target
          match state.1.get target with
          | none =>
              (update state.1 target (some candidate),
                update state.2.1 target (some previous), state.2.2.1,
                state.2.2.2.1, state.2.2.2.2)
          | some targetDistance =>
              if candidate < targetDistance then
                (update state.1 target (some candidate),
                  update state.2.1 target (some previous), state.2.2.1,
                  state.2.2.2.1, state.2.2.2.2)
              else
                state
  let rec @[reducible] relaxLoop (previous : Fin n) :
      List (Fin n) → State → TimeM DijkstraCost State
    | [], state => pure state
    | target :: rest, state => do
        TimeM.tick { minScans := 0, edgeRelaxations := 1 }
        relaxLoop previous rest (relaxOne previous target state)
  let rec @[reducible] runRounds : Nat → Nat → State → TimeM DijkstraCost State
    | 0, _, state => pure state
    | remaining + 1, nextRank, state => do
        let selected ← selectLoop state graph.vertices none
        match selected with
        | none => runRounds remaining nextRank state
        | some vertex =>
            let state : State :=
              (state.1, state.2.1, update state.2.2.1 vertex true,
                update state.2.2.2.1 vertex (some nextRank),
                state.2.2.2.2 ++ [vertex])
            let state ← relaxLoop vertex (graph.adjacency vertex) state
            runRounds remaining (nextRank + 1) state
  let initial : State :=
    (Vector.ofFn fun vertex => if vertex = source then some 0 else none,
      Vector.ofFn fun _ => none, Vector.ofFn fun _ => false,
      Vector.ofFn fun _ => none, [])
  let run := runRounds n 0 initial
  { ret :=
      { source := source
        distance := run.ret.1
        predecessor := run.ret.2.1 }
    time := run.time }

end Cslib.Algorithms.Lean.DirectedAdjacency

@[expose] public section

namespace Cslib.Algorithms.Lean.DirectedAdjacency

universe u

variable {V : Type u}

private abbrev DijkstraState (n : Nat) :=
  Vector (Option Nat) n × Vector (Option (Fin n)) n ×
    Vector Bool n × Vector (Option Nat) n × List (Fin n)

@[simp]
private lemma zero_minScans : (0 : DijkstraCost).minScans = 0 := rfl

@[simp]
private lemma zero_edgeRelaxations : (0 : DijkstraCost).edgeRelaxations = 0 := rfl

@[simp]
private lemma add_minScans (left right : DijkstraCost) :
    (left + right).minScans = left.minScans + right.minScans := rfl

@[simp]
private lemma add_edgeRelaxations (left right : DijkstraCost) :
    (left + right).edgeRelaxations = left.edgeRelaxations + right.edgeRelaxations := rfl

private def updateVector {α : Type*} {n : Nat} (values : Vector α n)
    (index : Fin n) (value : α) : Vector α n :=
  values.set index.val value index.isLt

private lemma get_updateVector {α : Type*} {n : Nat} (values : Vector α n)
    (updated index : Fin n) (value : α) :
    (updateVector values updated value).get index =
      if updated = index then value else values.get index := by
  simp only [Fin.ext_iff]
  exact Vector.getElem_set updated.isLt index.isLt

private lemma vertices_length {n : Nat} (graph : DirectedAdjacency (Fin n)) :
    graph.vertices.length = n := by
  rw [← List.toFinset_card_of_nodup graph.vertices_nodup,
    Finset.eq_univ_of_forall fun v => List.mem_toFinset.mpr (graph.vertices_complete v),
    Finset.card_fin]

/-- The distance `left` is at most `right`, where `none` stands for infinity. -/
private def DistanceLE (left right : Option Nat) : Prop :=
  ∀ bound, right = some bound → ∃ distance, left = some distance ∧ distance ≤ bound

private def distanceLessCore (left right : Option Nat) : Bool :=
  match left, right with
  | some leftDistance, some rightDistance => leftDistance < rightDistance
  | some _, none => true
  | none, _ => false

private def considerCore {n : Nat} (state : DijkstraState n)
    (best : Option (Fin n)) (candidate : Fin n) : Option (Fin n) :=
  if state.2.2.1.get candidate then
    best
  else
    match best with
    | none => some candidate
    | some current =>
        if distanceLessCore (state.1.get candidate) (state.1.get current) then
          some candidate
        else
          best

/-- One step of minimum selection does one of two things. It keeps `best`; then `candidate` is
settled, or `best` is a vertex whose distance is at most that of `candidate`. Or it switches to
`candidate`; then `candidate` is unsettled, and its distance is at most that of `best`, if `best` is
a vertex. -/
private lemma considerCore_spec {n : Nat} (state : DijkstraState n)
    (best : Option (Fin n)) (candidate : Fin n) :
    (considerCore state best candidate = best ∧ (state.2.2.1.get candidate = true ∨
      ∃ b, best = some b ∧ DistanceLE (state.1.get b) (state.1.get candidate))) ∨
    (considerCore state best candidate = some candidate ∧ state.2.2.1.get candidate = false ∧
      ∀ b, best = some b → DistanceLE (state.1.get candidate) (state.1.get b)) := by
  unfold considerCore distanceLessCore DistanceLE
  split <;> (try split) <;> (try split) <;> (try split) <;> grind

/-- Minimum selection over `vertices`, started with a `best` that is `none` or an unsettled vertex.
If it returns no vertex, then `best` is `none` and every vertex in `vertices` is settled. If it
returns `u`, then `u` is unsettled, and its distance is at most that of `best`, if `best` is a
vertex, and at most that of every unsettled vertex in `vertices`. -/
private lemma selectLoop_spec {n : Nat} (state : DijkstraState n) (vertices : List (Fin n))
    (best : Option (Fin n)) (hbest : ∀ b, best = some b → state.2.2.1.get b = false) :
    match (dijkstra.selectLoop considerCore state vertices best).ret with
    | none => best = none ∧ ∀ v ∈ vertices, state.2.2.1.get v = true
    | some u => state.2.2.1.get u = false ∧
        (∀ b, best = some b → DistanceLE (state.1.get u) (state.1.get b)) ∧
        ∀ v ∈ vertices, state.2.2.1.get v = false → DistanceLE (state.1.get u) (state.1.get v) := by
  induction vertices generalizing best with
  | nil => cases best <;> simp_all [dijkstra.selectLoop, DistanceLE]
  | cons candidate vertices ih =>
      have hc := considerCore_spec state best candidate
      have := ih (considerCore state best candidate) (by grind)
      simp only [dijkstra.selectLoop, TimeM.ret_bind]
      split <;> simp_all only <;> grind [DistanceLE]

/-- The loop invariant of Dijkstra's algorithm from `source`, on a state `s` with `k` settled
vertices. The components of `s` are the distances, the predecessors, the settled flags, the ranks
and the list of settled vertices in the order in which they were settled. While the algorithm
relaxes the edges out of the vertex `u` that it settled last, `todo` lists the out-neighbours of `u`
still to come; between rounds `todo` is empty and `u` plays no role. -/
private structure LoopInvariant {n : Nat} (graph : DirectedAdjacency (Fin n))
    (weight : Fin n → Fin n → Nat) (source : Fin n) (k : Nat) (u : Fin n) (todo : List (Fin n))
    (s : DijkstraState n) : Prop where
  nodup : s.2.2.2.2.Nodup
  length : s.2.2.2.2.length = k
  mem : ∀ v, s.2.2.1.get v = true ↔ v ∈ s.2.2.2.2
  sourceDistance : s.1.get source = some 0
  sourcePredecessor : s.2.1.get source = none
  /-- Every vertex at finite distance, other than the source, has a predecessor. -/
  finite : ∀ t d, s.1.get t = some d → t ≠ source → ∃ p, s.2.1.get t = some p
  /-- Only settled vertices have a rank, and ranks are less than `k`. -/
  rank : ∀ v r, s.2.2.2.1.get v = some r → s.2.2.1.get v = true ∧ r < k
  /-- Every settled vertex has a rank. -/
  ranked : ∀ v, s.2.2.1.get v = true → ∃ r, s.2.2.2.1.get v = some r
  /-- A predecessor `p` of `t` has an edge to `t` that realizes the distance of `t`, and `p` has a
  rank, which is less than the rank of `t` if `t` has one. -/
  predecessor : ∀ t p, s.2.1.get t = some p → graph.Edge p t ∧
    (∃ d, s.1.get p = some d ∧ s.1.get t = some (d + weight p t)) ∧
    ∃ r, s.2.2.2.1.get p = some r ∧ ∀ r', s.2.2.2.1.get t = some r' → r < r'
  /-- No settled vertex is farther away than an unsettled one. -/
  sorted : ∀ a b, s.2.2.1.get a = true → s.2.2.1.get b = false →
    DistanceLE (s.1.get a) (s.1.get b)
  /-- An edge from a settled vertex `p` to `t` leads from `u` into `todo`, or the distance of `t` is
  at most that of `p` plus the weight of the edge. -/
  closed : ∀ p t, s.2.2.1.get p = true → graph.Edge p t → (p = u ∧ t ∈ todo) ∨
    DistanceLE (s.1.get t) ((s.1.get p).map (· + weight p t))
  /-- If `todo` is nonempty, it lists out-neighbours of `u`, which is settled, and no settled vertex
  is farther away than `u`. -/
  last : ∀ t ∈ todo, graph.Edge u t ∧ s.2.2.1.get u = true ∧
    ∀ a, s.2.2.1.get a = true → DistanceLE (s.1.get a) (s.1.get u)

section Invariant

variable {n : Nat} {graph : DirectedAdjacency (Fin n)} {weight : Fin n → Fin n → Nat}
  {source u : Fin n} {k : Nat}

private def initialCore (source : Fin n) : DijkstraState n :=
  (Vector.ofFn fun vertex => if vertex = source then some 0 else none,
    Vector.ofFn fun _ => none, Vector.ofFn fun _ => false,
    Vector.ofFn fun _ => none, [])

private lemma initialCore_inv : LoopInvariant graph weight source 0 u [] (initialCore source) := by
  constructor <;> simp [initialCore]

private def settleCore (state : DijkstraState n) (vertex : Fin n)
    (nextRank : Nat) : DijkstraState n :=
  (state.1, state.2.1, updateVector state.2.2.1 vertex true,
    updateVector state.2.2.2.1 vertex (some nextRank), state.2.2.2.2 ++ [vertex])

/-- Settling an unsettled vertex `selected` whose distance is at most that of every unsettled vertex
turns the invariant between rounds, with `k` settled vertices, into the invariant with `k + 1`
settled vertices and all edges out of `selected` still to be relaxed. -/
private lemma LoopInvariant.settle {s : DijkstraState n} {selected : Fin n}
    (h : LoopInvariant graph weight source k u [] s)
    (hselected : s.2.2.1.get selected = false)
    (hminimal : ∀ v, s.2.2.1.get v = false →
      DistanceLE (s.1.get selected) (s.1.get v)) :
    LoopInvariant graph weight source (k + 1) selected (graph.adjacency selected)
      (settleCore s selected k) := by
  constructor <;> simp only [settleCore, get_updateVector]
  · exact List.nodup_append.mpr ⟨h.nodup, by simp, by have := h.mem selected; grind⟩
  · simp [h.length]
  · exact fun v => by have := h.mem v; grind
  · exact h.sourceDistance
  · exact h.sourcePredecessor
  · exact h.finite
  · exact fun v r => by have := h.rank v r; grind
  · exact fun v => by have := h.ranked v; split <;> simp_all
  · intro t p hp
    obtain ⟨hedge, hd, r, hr, hlt⟩ := h.predecessor t p hp
    have := h.rank p r hr
    exact ⟨hedge, hd, r, by grind, by grind⟩
  · exact fun a b => by have := h.sorted a b; have := hminimal b; grind
  · exact fun p t => by have := h.closed p t; grind [Edge]
  · exact fun t ht => ⟨ht, by simp, fun a => by have := h.sorted a selected; grind [DistanceLE]⟩

private def relaxOneCore (weight : Fin n → Fin n → Nat)
    (previous target : Fin n) (state : DijkstraState n) : DijkstraState n :=
  if state.2.2.1.get target then
    state
  else
    match state.1.get previous with
    | none => state
    | some previousDistance =>
        let candidate := previousDistance + weight previous target
        match state.1.get target with
        | none =>
            (updateVector state.1 target (some candidate),
              updateVector state.2.1 target (some previous), state.2.2.1,
              state.2.2.2.1, state.2.2.2.2)
        | some targetDistance =>
            if candidate < targetDistance then
              (updateVector state.1 target (some candidate),
                updateVector state.2.1 target (some previous), state.2.2.1,
                state.2.2.2.1, state.2.2.2.2)
            else
              state

/-- Relaxing the edge from `u` to the first vertex `t` of `todo = t :: ts` keeps the invariant, with
`ts` in place of `todo`. -/
private lemma LoopInvariant.relaxOne {s : DijkstraState n} {t : Fin n} {ts : List (Fin n)}
    (h : LoopInvariant graph weight source k u (t :: ts) s) :
    LoopInvariant graph weight source k u ts (relaxOneCore weight u t s) := by
  have hu := h.last t (by simp)
  have keep (hle : DistanceLE (s.1.get t) ((s.1.get u).map (· + weight u t))) :
      LoopInvariant graph weight source k u ts s :=
    { h with
      closed := fun a b ha hab => by have := h.closed a b ha hab; grind
      last := fun a ha => h.last a (by simp [ha]) }
  have improve (d : Nat) (hd : s.1.get u = some d) (ht : s.2.2.1.get t = false)
      (hlt : ∀ d', s.1.get t = some d' → d + weight u t < d') :
      LoopInvariant graph weight source k u ts (updateVector s.1 t (some (d + weight u t)),
        updateVector s.2.1 t (some u), s.2.2.1, s.2.2.2.1, s.2.2.2.2) := by
    have hs := h.sourceDistance
    refine ⟨h.nodup, h.length, h.mem, ?_, ?_, ?_, h.rank, h.ranked, ?_, ?_, ?_, ?_⟩ <;>
      simp only [get_updateVector]
    · grind
    · have := h.sourcePredecessor; grind
    · exact fun v e => by have := h.finite v e; split <;> simp_all
    · intro v p
      have := h.predecessor v p; have := h.rank p; have := h.ranked u hu.2.1; have := h.rank t
      grind
    · intro a b ha hb
      have := h.sorted a b ha hb; have := hu.2.2 a ha
      grind [DistanceLE]
    · intro p v hp hpv
      have := h.closed p v hp hpv
      grind [DistanceLE]
    · intro v hv
      have := h.last v (by simp [hv])
      exact ⟨this.1, this.2.1, fun a ha => by have := this.2.2 a ha; grind⟩
  unfold relaxOneCore
  split
  · have := hu.2.2 t ‹_›
    cases hd : s.1.get u <;> exact keep (by grind [DistanceLE])
  split
  · exact keep (by grind [DistanceLE])
  split
  · exact improve _ ‹_› (by simp_all) (by simp_all)
  dsimp only
  split
  · exact improve _ ‹_› (by simp_all) (by simp_all)
  · exact keep (by grind [DistanceLE])

/-- Relaxing the edges from `u` to all vertices still to come leads to the invariant between
rounds. -/
private lemma LoopInvariant.relaxLoop {s : DijkstraState n} {ts : List (Fin n)}
    (h : LoopInvariant graph weight source k u ts s) :
    LoopInvariant graph weight source k u []
      (dijkstra.relaxLoop (relaxOneCore weight) u ts s).ret := by
  induction ts generalizing s with
  | nil => exact h
  | cons t ts ih => simpa only [dijkstra.relaxLoop, TimeM.ret_bind] using ih h.relaxOne

private lemma relaxLoop_order_eq {s : DijkstraState n} (ts : List (Fin n)) :
    (dijkstra.relaxLoop (relaxOneCore weight) u ts s).ret.2.2.2.2 = s.2.2.2.2 := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
      simp only [dijkstra.relaxLoop, TimeM.ret_bind, ih]
      grind [relaxOneCore]

private lemma selectLoop_time {s : DijkstraState n} (vertices : List (Fin n))
    (best : Option (Fin n)) :
    (dijkstra.selectLoop considerCore s vertices best).time = ⟨vertices.length, 0⟩ := by
  induction vertices generalizing best with
  | nil => rfl
  | cons v vertices ih =>
      simp only [dijkstra.selectLoop, TimeM.time_bind, TimeM.time_tick, ih]
      exact congrArg (DijkstraCost.mk · 0) (Nat.add_comm 1 _)

private lemma relaxLoop_time {s : DijkstraState n} (ts : List (Fin n)) :
    (dijkstra.relaxLoop (relaxOneCore weight) u ts s).time = ⟨0, ts.length⟩ := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
      simp only [dijkstra.relaxLoop, TimeM.time_bind, TimeM.time_tick, ih]
      exact congrArg (DijkstraCost.mk 0 ·) (Nat.add_comm 1 _)

/-- Run `remaining` rounds from a state that satisfies the invariant between rounds with `k` settled
vertices, where `k + remaining ≤ n`. The final state satisfies it with `k + remaining` settled
vertices. The rounds inspect `remaining * n` vertex entries. The number of adjacency entries that
they relax, added to the total length of the adjacency lists of the vertices settled at the start,
gives the total length of the adjacency lists of the vertices settled at the end. -/
private lemma LoopInvariant.runRounds {s : DijkstraState n} (remaining : Nat)
    (h : LoopInvariant graph weight source k u [] s) (hk : k + remaining ≤ n) :
    let run := dijkstra.runRounds graph updateVector considerCore (relaxOneCore weight)
      remaining k s
    (∃ u, LoopInvariant graph weight source (k + remaining) u [] run.ret) ∧
      run.time.minScans = remaining * n ∧
      (s.2.2.2.2.map fun v => (graph.adjacency v).length).sum + run.time.edgeRelaxations =
        (run.ret.2.2.2.2.map fun v => (graph.adjacency v).length).sum := by
  induction remaining generalizing k u s with
  | zero => exact ⟨⟨u, h⟩, by simp [dijkstra.runRounds]⟩
  | succ remaining ih =>
      have hs := selectLoop_spec s graph.vertices none (by simp)
      simp only [dijkstra.runRounds, TimeM.ret_bind, TimeM.time_bind, selectLoop_time]
      split at hs
      · have := (List.subperm_of_subset graph.vertices_nodup fun v hv =>
          (h.mem v).mp (hs.2 v hv)).length_le
        rw [vertices_length, h.length] at this
        omega
      · rename_i selected hselected
        obtain ⟨hinv, hscan, hedge⟩ := ih (h.settle hs.1 fun v hv =>
          hs.2.2 v (graph.vertices_complete v) hv).relaxLoop (by omega)
        rw [relaxLoop_order_eq] at hedge
        simp only [TimeM.ret_bind, TimeM.time_bind, relaxLoop_time, add_minScans,
          add_edgeRelaxations, vertices_length]
        refine ⟨by rwa [Nat.add_right_comm] at hinv, ?_, ?_⟩
        · rw [Nat.succ_mul, Nat.zero_add, Nat.add_comm]
          exact congrArg (· + n) hscan
        · refine Eq.trans ?_ hedge
          simp only [settleCore, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton]
          omega

private lemma LoopInvariant.order_perm {s : DijkstraState n}
    (h : LoopInvariant graph weight source n u [] s) :
    s.2.2.2.2.Perm graph.vertices :=
  (List.subperm_of_subset h.nodup fun v _ => graph.vertices_complete v).perm_of_length_le
    (by rw [vertices_length, h.length])

private lemma LoopInvariant.settled {s : DijkstraState n}
    (h : LoopInvariant graph weight source n u [] s) (v : Fin n) :
    s.2.2.1.get v = true :=
  (h.mem v).mpr (h.order_perm.mem_iff.mpr (graph.vertices_complete v))

/-- Between rounds with `n` settled vertices, if `v` has finite distance `d`, then the distance of
`t` is at most `d` plus the weight of any walk from `v` to `t`. -/
private lemma LoopInvariant.minimal {s : DijkstraState n}
    (h : LoopInvariant graph weight source n u [] s)
    {v t : Fin n} {path : List (Fin n)} (chain : path.IsChainFromTo graph.Edge v t) {d : Nat}
    (hd : s.1.get v = some d) :
    DistanceLE (s.1.get t) (some (d + pathWeight weight path)) := by
  induction chain using List.IsChainFromTo.head_induction_on generalizing d with
  | h_refl => simp [DistanceLE, hd, pathWeight]
  | @h_head first second last tail edge chainTail ih =>
      have hstep := (h.closed first second (h.settled first) edge).resolve_left (by simp)
      obtain ⟨d', hd', hle⟩ := hstep _ (by rw [hd]; rfl)
      obtain ⟨d'', hd'', hle'⟩ := ih hd' _ rfl
      rw [pathWeight_cons_of_ne_nil weight first chainTail.ne_nil, chainTail.head_eq]
      simp only [DistanceLE, Option.some.injEq, forall_eq']
      exact ⟨d'', hd'', by dsimp only at hle; omega⟩

/-- Between rounds, following the predecessors of a vertex `t` with finite distance `d` and rank
`r < fuel` for at most `fuel` steps recovers a path from the source to `t`. It repeats no vertex,
has weight `d`, and all its vertices have rank at most `r`. -/
private lemma LoopInvariant.path {s : DijkstraState n}
    (h : LoopInvariant graph weight source k u [] s)
    {fuel r d : Nat} {t : Fin n} (hr : s.2.2.2.1.get t = some r) (hfuel : r < fuel)
    (hd : s.1.get t = some d) :
    ∃ path, DijkstraResult.pathTo?.go ⟨source, s.1, s.2.1⟩ t fuel = some path ∧
      path.IsChainFromTo graph.Edge source t ∧ path.Nodup ∧ pathWeight weight path = d ∧
      ∀ v ∈ path, ∃ r' ≤ r, s.2.2.2.1.get v = some r' := by
  induction fuel generalizing r d t with
  | zero => omega
  | succ fuel ih =>
      by_cases ht : t = source
      · subst ht
        have hzero := h.sourceDistance
        exact ⟨[t], by simp [DijkstraResult.pathTo?.go], List.isChainFromTo_singleton, by simp,
          by simp_all [pathWeight], by simpa using ⟨r, le_rfl, hr⟩⟩
      · obtain ⟨p, hp⟩ := h.finite t d hd ht
        obtain ⟨hedge, ⟨dp, hdp, hdt⟩, rp, hrp, hlt⟩ := h.predecessor t p hp
        have hlt := hlt r hr
        obtain ⟨path, hgo, chain, hnodup, hweight, hranks⟩ := ih hrp (by omega) hdp
        refine ⟨path ++ [t], by simp [DijkstraResult.pathTo?.go, ht, hp, hgo], chain.snoc hedge,
          ?_, ?_, ?_⟩
        · refine List.nodup_append.mpr ⟨hnodup, by simp, ?_⟩
          grind
        · rw [pathWeight_append_singleton weight chain.ne_nil, chain.getLast_eq, hweight]
          simp_all
        · grind

end Invariant

private def finalCore {n : Nat} (graph : DirectedAdjacency (Fin n))
    (weight : Fin n → Fin n → Nat) (source : Fin n) : DijkstraState n :=
  (dijkstra.runRounds graph updateVector considerCore (relaxOneCore weight)
    n 0 (initialCore source)).ret

/-- The final state satisfies the invariant between rounds with `n` settled vertices. The algorithm
inspects `n * n` vertex entries, and the number of adjacency entries that it relaxes is the total
length of the adjacency lists of the settled vertices. -/
private lemma finalCore_spec {n : Nat} (graph : DirectedAdjacency (Fin n))
    (weight : Fin n → Fin n → Nat) (source : Fin n) :
    (∃ u, LoopInvariant graph weight source n u [] (finalCore graph weight source)) ∧
      (dijkstra graph weight source).time.minScans = n * n ∧
      (dijkstra graph weight source).time.edgeRelaxations =
        ((finalCore graph weight source).2.2.2.2.map fun v => (graph.adjacency v).length).sum := by
  have h : LoopInvariant graph weight source 0 source [] (initialCore source) := initialCore_inv
  obtain ⟨hinv, hscan, hedge⟩ := h.runRounds n (by simp)
  rw [Nat.zero_add] at hinv
  exact ⟨hinv, hscan, (Nat.zero_add _).symm.trans hedge⟩

/-- If the algorithm returns a finite distance for `target`, then path recovery succeeds: it returns
a path from `source` to `target` that repeats no vertex and has that distance as its weight. -/
private lemma final_path_exists {n : Nat} (graph : DirectedAdjacency (Fin n))
    (weight : Fin n → Fin n → Nat) (source target : Fin n) (distance : Nat)
    (hdistance : (dijkstra graph weight source).ret.distance.get target = some distance) :
    ∃ path, (dijkstra graph weight source).ret.pathTo? target = some path ∧
      path.IsChainFromTo graph.Edge source target ∧ path.Nodup ∧
      pathWeight weight path = distance := by
  obtain ⟨⟨u, h⟩, -⟩ := finalCore_spec graph weight source
  obtain ⟨r, hr⟩ := h.ranked target (h.settled target)
  obtain ⟨path, hgo, chain, hnodup, hweight, -⟩ := h.path hr (h.rank target r hr).2 hdistance
  exact ⟨path, hgo, chain, hnodup, hweight⟩

/-- **Dijkstra's finite distances are realized by walks.** Let $G$ be a directed graph on the
vertices $0, \dots, n-1$, let $w(u, v)$ be a natural-number weight for every ordered pair of
vertices, and let $s$ and $t$ be vertices. If Dijkstra's algorithm on $G$ with weights $w$ from
source $s$ outputs a finite distance $d$ for $t$, then $G$ has a walk
$s = v_0, v_1, \dots, v_k = t$, with an edge from each $v_{i-1}$ to $v_i$, of weight
$\sum_{i=1}^{k} w(v_{i-1}, v_i) = d$. -/
theorem dijkstra_distance_realized {n : Nat} (graph : DirectedAdjacency (Fin n))
    (weight : Fin n → Fin n → Nat) (source target : Fin n) (distance : Nat)
    (h : (dijkstra graph weight source).ret.distance.get target = some distance) :
    HasPathWeight graph weight source target distance := by
  obtain ⟨path, -, chain, -, hweight⟩ := final_path_exists graph weight source target distance h
  exact ⟨path, chain, hweight⟩

/-- **Dijkstra's finite distances are lower bounds on walk weights.** Let $G$ be a directed graph
on the vertices $0, \dots, n-1$, let $w(u, v)$ be a natural-number weight for every ordered pair
of vertices, and let $s$ and $t$ be vertices. If Dijkstra's algorithm on $G$ with weights $w$
from source $s$ outputs a finite distance $d$ for $t$, then $d \le d'$ for every walk
$s = v_0, v_1, \dots, v_k = t$ in $G$ (with an edge from each $v_{i-1}$ to $v_i$) of weight
$d' = \sum_{i=1}^{k} w(v_{i-1}, v_i)$. -/
theorem dijkstra_distance_minimal {n : Nat} (graph : DirectedAdjacency (Fin n))
    (weight : Fin n → Fin n → Nat) (source target : Fin n)
    (distance otherDistance : Nat)
    (h : (dijkstra graph weight source).ret.distance.get target = some distance)
    (path : HasPathWeight graph weight source target otherDistance) :
    distance ≤ otherDistance := by
  obtain ⟨⟨u, hinv⟩, -⟩ := finalCore_spec graph weight source
  obtain ⟨vertices, chain, rfl⟩ := path
  obtain ⟨d, hd, hle⟩ := hinv.minimal chain hinv.sourceDistance _ rfl
  cases h.symm.trans hd
  omega

/-- **Dijkstra's distance is infinite exactly at unreachable vertices.** Let $G$ be a directed
graph on the vertices $0, \dots, n-1$, let $w(u, v)$ be a natural-number weight for every
ordered pair of vertices, and let $s$ and $t$ be vertices. The distance to $t$ output by
Dijkstra's algorithm on $G$ with weights $w$ from source $s$ is infinite if and only if $t$ is
not reachable from $s$ in $G$. -/
theorem dijkstra_distance_eq_none_iff {n : Nat} (graph : DirectedAdjacency (Fin n))
    (weight : Fin n → Fin n → Nat) (source target : Fin n) :
    (dijkstra graph weight source).ret.distance.get target = none ↔
      ¬graph.Reachable source target := by
  rw [reachable_iff_exists_hasPathWeight graph weight, ← not_iff_not, not_not,
    ← ne_eq, Option.ne_none_iff_exists']
  constructor
  · exact fun ⟨d, hd⟩ => ⟨d, dijkstra_distance_realized graph weight source target d hd⟩
  · rintro ⟨_, vertices, chain, -⟩
    obtain ⟨⟨u, hinv⟩, -⟩ := finalCore_spec graph weight source
    exact (hinv.minimal chain hinv.sourceDistance _ rfl).imp fun _ => And.left

/-- **Dijkstra's predecessor pointers satisfy the distance equation.** Let $G$ be a directed
graph on the vertices $0, \dots, n-1$, let $w(u, v)$ be a natural-number weight for every
ordered pair of vertices, and let $s$, $t$ and $p$ be vertices. If Dijkstra's algorithm on $G$
with weights $w$ from source $s$ outputs $p$ as the predecessor of $t$, then $G$ has an edge
from $p$ to $t$, the distances $d(p)$ and $d(t)$ output for $p$ and $t$ are both finite, and
$d(t) = d(p) + w(p, t)$. -/
theorem dijkstra_predecessor_spec {n : Nat} (graph : DirectedAdjacency (Fin n))
    (weight : Fin n → Fin n → Nat) (source target previous : Fin n)
    (h : (dijkstra graph weight source).ret.predecessor.get target = some previous) :
    graph.Edge previous target ∧
      ∃ previousDistance targetDistance,
        (dijkstra graph weight source).ret.distance.get previous = some previousDistance ∧
        (dijkstra graph weight source).ret.distance.get target = some targetDistance ∧
        targetDistance = previousDistance + weight previous target := by
  obtain ⟨⟨u, hinv⟩, -⟩ := finalCore_spec graph weight source
  obtain ⟨hedge, ⟨d, hd, hd'⟩, -⟩ := hinv.predecessor target previous h
  exact ⟨hedge, d, _, hd, hd', rfl⟩

/-- **Dijkstra's path reconstruction fails exactly at infinite distance.** Let $G$ be a directed
graph on the vertices $0, \dots, n-1$, let $w(u, v)$ be a natural-number weight for every
ordered pair of vertices, and let $s$ and $t$ be vertices. Reconstructing a path from $s$ to
$t$ by following, for at most $n$ steps, the predecessor pointers output by Dijkstra's
algorithm on $G$ with weights $w$ from source $s$ fails if and only if the distance output
for $t$ is infinite. -/
theorem dijkstra_pathTo?_eq_none_iff {n : Nat} (graph : DirectedAdjacency (Fin n))
    (weight : Fin n → Fin n → Nat) (source target : Fin n) :
    (dijkstra graph weight source).ret.pathTo? target = none ↔
      (dijkstra graph weight source).ret.distance.get target = none := by
  constructor
  · intro hnone
    by_contra hd
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp hd
    obtain ⟨path, hpath, -⟩ := final_path_exists graph weight source target d hd
    simp [hnone] at hpath
  · intro hd
    obtain ⟨⟨u, hinv⟩, -⟩ := finalCore_spec graph weight source
    change (finalCore graph weight source).1.get target = none at hd
    have hsource : target ≠ source := by
      rintro rfl
      simp [hinv.sourceDistance] at hd
    have hp : (finalCore graph weight source).2.1.get target = none := by
      by_contra hp
      obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hp
      obtain ⟨-, ⟨_, -, hd'⟩, -⟩ := hinv.predecessor target p hp
      simp [hd] at hd'
    change DijkstraResult.pathTo?.go ⟨source, _, (finalCore graph weight source).2.1⟩ target n =
      none
    cases n with
    | zero => exact source.elim0
    | succ n => simp [DijkstraResult.pathTo?.go, hsource, hp]

/-- **Reconstructed Dijkstra paths are simple and have the output weight.** Let $G$ be a directed
graph on the vertices $0, \dots, n-1$, let $w(u, v)$ be a natural-number weight for every
ordered pair of vertices, and let $s$ and $t$ be vertices. Suppose that following the
predecessor pointers output by Dijkstra's algorithm on $G$ with weights $w$ from source $s$
reconstructs a list of vertices $P$ for $t$. Then $P$ is nonempty, say $P = v_0, \dots, v_k$,
with $v_0 = s$ and $v_k = t$; there is an edge from each $v_{i-1}$ to $v_i$; the $v_i$ are
pairwise distinct; and the distance $d$ output for $t$ is finite with
$d = \sum_{i=1}^{k} w(v_{i-1}, v_i)$. -/
theorem dijkstra_pathTo?_spec {n : Nat} (graph : DirectedAdjacency (Fin n))
    (weight : Fin n → Fin n → Nat) (source target : Fin n) (path : List (Fin n))
    (h : (dijkstra graph weight source).ret.pathTo? target = some path) :
    ∃ distance,
      (dijkstra graph weight source).ret.distance.get target = some distance ∧
      path.head? = some source ∧ path.getLast? = some target ∧
      path.IsChain graph.Edge ∧ path.Nodup ∧ pathWeight weight path = distance := by
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp fun hnone =>
    Option.some_ne_none path (h.symm.trans
      ((dijkstra_pathTo?_eq_none_iff graph weight source target).mpr hnone))
  obtain ⟨_, hpath, chain, hnodup, hweight⟩ := final_path_exists graph weight source target d hd
  cases h.symm.trans hpath
  refine ⟨d, hd, ?_, ?_, chain.isChain, hnodup, hweight⟩
  · rw [List.head?_eq_some_head chain.ne_nil, chain.head_eq]
  · rw [List.getLast?_eq_some_getLast chain.ne_nil, chain.getLast_eq]

/-- **Relaxation count of dense Dijkstra.** Let $G$ be a directed graph on the vertices
$0, \dots, n-1$, let $w(u, v)$ be a natural-number weight for every ordered pair of vertices,
and let $s$ be a vertex. The number of adjacency-list entries that Dijkstra's algorithm on $G$
with weights $w$ from source $s$ inspects during relaxation equals the adjacency entry count
of $G$, the total length of all out-neighbour lists. -/
theorem dijkstra_edgeRelaxations {n : Nat} (graph : DirectedAdjacency (Fin n))
    (weight : Fin n → Fin n → Nat) (source : Fin n) :
    (dijkstra graph weight source).time.edgeRelaxations = adjacencyEntryCount graph := by
  obtain ⟨⟨u, hinv⟩, -, hedge⟩ := finalCore_spec graph weight source
  exact hedge.trans (hinv.order_perm.map fun vertex => (graph.adjacency vertex).length).sum_nat

/-- **Minimum-selection count of dense Dijkstra.** Let $G$ be a directed graph on the vertices
$0, \dots, n-1$, let $w(u, v)$ be a natural-number weight for every ordered pair of vertices,
and let $s$ be a vertex. Dijkstra's algorithm on $G$ with weights $w$ from source $s$ inspects
exactly $n^2$ vertex entries during minimum selection. -/
theorem dijkstra_minScans {n : Nat} (graph : DirectedAdjacency (Fin n))
    (weight : Fin n → Fin n → Nat) (source : Fin n) :
    (dijkstra graph weight source).time.minScans = n * n :=
  (finalCore_spec graph weight source).2.1

/-- **Running time of dense Dijkstra.** Let $G$ be a directed graph on the vertices
$0, \dots, n-1$ given by adjacency lists, let $w(u, v) \in \mathbb{N}$ be a weight for each
ordered pair of vertices, and let $s$ be a vertex. For dense Dijkstra from $s$, the number of
vertex entries inspected by minimum selection plus the number of adjacency entries inspected by
relaxation is exactly $n^2 + m$, where $m$ is the number of adjacency-list entries of $G$,
counting duplicates and self-loops. -/
theorem dijkstra_time {n : Nat} (graph : DirectedAdjacency (Fin n))
    (weight : Fin n → Fin n → Nat) (source : Fin n) :
    (dijkstra graph weight source).time.total = n * n + adjacencyEntryCount graph := by
  unfold DijkstraCost.total
  rw [dijkstra_minScans, dijkstra_edgeRelaxations]

end Cslib.Algorithms.Lean.DirectedAdjacency
