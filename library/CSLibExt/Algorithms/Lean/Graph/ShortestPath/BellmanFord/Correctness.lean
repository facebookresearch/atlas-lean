/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.ShortestPath.BellmanFord.Basic

import all CSLibExt.Algorithms.Lean.Graph.ShortestPath.BellmanFord.Relaxation
import all CSLibExt.Algorithms.Lean.Graph.ShortestPath.BellmanFord.Extraction

/-! # Bellman-Ford implementation and semantic correctness -/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.BellmanFord

namespace Internal

def beforeFinal {n : Nat} (edges : List (Edge n)) (source : Fin n) : State n :=
  { (runPasses edges (n - 1) (initialState source)).ret with lastUpdated := none }

def afterFinal {n : Nat} (edges : List (Edge n)) (source : Fin n) : State n :=
  (relaxEdges edges (beforeFinal edges source)).ret

theorem beforeFinal_boundsPaths {n : Nat} (edges : List (Edge n))
    (source : Fin n) :
    (beforeFinal edges source).BoundsPaths edges source (n - 1) := by
  simpa [beforeFinal, State.BoundsPaths] using
    runPasses_initial_boundsPaths edges source (n - 1)

theorem afterFinal_currentSnapshotsValid {n : Nat} (edges : List (Edge n))
    (source : Fin n) :
    (afterFinal edges source).CurrentSnapshotsValid := by
  apply relaxEdges_currentSnapshotsValid edges
  · simpa [beforeFinal, State.CurrentSnapshotsValid] using
      runPasses_currentSnapshotsValid edges (n - 1)
        (initialState_currentSnapshotsValid source) (initialState_ordinalsBound source)
  · simpa [beforeFinal, State.OrdinalsBound] using
      runPasses_ordinalsBound edges (n - 1) (initialState_ordinalsBound source)

theorem afterFinal_rooted {n : Nat} (edges : List (Edge n))
    (source : Fin n) :
    (afterFinal edges source).Rooted source := by
  apply relaxEdges_rooted edges
  simpa [beforeFinal, State.Rooted] using
    runPasses_rooted edges (n - 1) (initialState_rooted source)

theorem afterFinal_predecessorsFrom {n : Nat} (edges : List (Edge n))
    (source : Fin n) :
    (afterFinal edges source).PredecessorsFrom edges := by
  apply relaxEdges_predecessorsFrom edges
  · simpa [beforeFinal, State.PredecessorsFrom] using
      runPasses_predecessorsFrom edges (n - 1)
        (initialState_predecessorsFrom edges source)
  · exact fun _ => id

theorem afterFinal_discoveryValid {n : Nat} (edges : List (Edge n))
    (source : Fin n) :
    (afterFinal edges source).DiscoveryValid edges source := by
  apply relaxEdges_discoveryValid edges
  · exact (runPasses_discoveryValid edges source (n - 1)
      (initialState_discoveryValid edges source)).resetLastUpdated
  · exact fun _ => id

theorem afterFinal_lastUpdatedImproved {n : Nat} (edges : List (Edge n))
    (source : Fin n) :
    (afterFinal edges source).LastUpdatedImprovedFrom (beforeFinal edges source) := by
  exact relaxEdges_lastUpdated_improves_initial edges (beforeFinal edges source) rfl

theorem afterFinal_localizeCycle_some {n : Nat} (edges : List (Edge n))
    (source updated : Fin n)
    (final_updated : (afterFinal edges source).lastUpdated = some updated) :
    ∃ base,
      (localizeCycle (afterFinal edges source).predecessor n updated).ret = some base := by
  obtain ⟨finalDistance, final_distance, improved⟩ :=
    afterFinal_lastUpdatedImproved edges source updated final_updated
  cases localize_eq :
      (localizeCycle (afterFinal edges source).predecessor n updated).ret with
  | some base => exact ⟨base, rfl⟩
  | none =>
      obtain ⟨root, path, rootDistance, root_none, root_distance,
          path_valid, path_length, path_le⟩ :=
        localizeCycle_none_path (afterFinal_currentSnapshotsValid edges source)
          (afterFinal_predecessorsFrom edges source) n updated finalDistance
          final_distance localize_eq
      obtain ⟨root_source, root_zero⟩ :=
        afterFinal_rooted edges source root rootDistance root_distance root_none
      subst root
      subst rootDistance
      have length_le : path.length ≤ n - 1 := by omega
      obtain ⟨beforeDistance, before_distance, before_le⟩ :=
        beforeFinal_boundsPaths edges source updated path path_valid length_le
      rcases improved with before_none | ⟨oldDistance, before_old, final_lt⟩
      · rw [before_none] at before_distance
        contradiction
      · have old_eq : oldDistance = beforeDistance :=
          Option.some.inj (before_old.symm.trans before_distance)
        subst oldDistance
        have path_final_le : pathWeight path ≤ finalDistance := by
          simpa only [Int.sub_zero] using path_le
        omega

theorem afterFinal_finish_negativeCycle_of_updated {n : Nat}
    (edges : List (Edge n)) (source updated : Fin n)
    (final_updated : (afterFinal edges source).lastUpdated = some updated) :
    ∃ witness,
      (finish edges source (afterFinal edges source)).ret =
        Result.negativeCycle witness := by
  have snapshots := afterFinal_currentSnapshotsValid edges source
  have from_edges := afterFinal_predecessorsFrom edges source
  have discovery := afterFinal_discoveryValid edges source
  obtain ⟨base, localizes⟩ :=
    afterFinal_localizeCycle_some edges source updated final_updated
  obtain ⟨period, period_pos, period_le, periodic, reads⟩ :=
    localizeCycle_periodic_of_ret_some _ updated base localizes
  obtain ⟨cycle, cycle_eq⟩ :=
    collectCycle_some_of_reaches _ base base period n [] period_pos period_le periodic reads
  obtain ⟨cycle_valid, cycle_nonempty, cycle_predecessors⟩ :=
    collectCycle_spec snapshots from_edges base n base [] cycle
      (by simp [IsWeightedPath]) (by simp) cycle_eq
  obtain ⟨updatedDistance, updated_distance, _⟩ :=
    afterFinal_lastUpdatedImproved edges source updated final_updated
  obtain ⟨baseDistance, base_distance⟩ := localizeCycle_finite_of_ret_some snapshots from_edges
    n updated base updatedDistance updated_distance localizes
  obtain ⟨path, path_eq⟩ := collectPrefix_some_of_finite discovery base baseDistance base_distance
  obtain ⟨path_valid, path_predecessors⟩ :=
    collectPrefix_spec (target := base) discovery (n - 1) base [] path
      (by simp [IsWeightedPath]) (by simp) path_eq
  obtain ⟨witness, witness_eq⟩ :=
    makeWitness_some_of_spec edges source base path cycle path_valid
      (discovery_path_nodup discovery path_valid path_predecessors) cycle_valid cycle_nonempty
      (collectCycle_sources_nodup _ base n cycle cycle_eq)
      (predecessor_cycle_negative snapshots from_edges cycle_valid cycle_nonempty
        cycle_predecessors)
  exact ⟨witness, by
    simp [finish, final_updated, localizes, cycle_eq, path_eq, witness_eq]⟩

theorem afterFinal_realizes {n : Nat} (edges : List (Edge n)) (source : Fin n) :
    (afterFinal edges source).Realizes edges source := by
  apply relaxEdges_realizes edges (beforeFinal edges source)
  · exact runPasses_realizes edges source (n - 1) (initialState source)
      (initialState_realizes edges source)
  · exact fun _ => id

theorem afterFinal_sourceNonpositive {n : Nat} (edges : List (Edge n))
    (source : Fin n) :
    (afterFinal edges source).SourceNonpositive source := by
  apply relaxEdges_sourceNonpositive edges (beforeFinal edges source)
  exact runPasses_sourceNonpositive edges source (n - 1) (initialState source)
    (initialState_sourceNonpositive source)

theorem afterFinal_stable_of_none {n : Nat} (edges : List (Edge n))
    (source : Fin n) (final_none : (afterFinal edges source).lastUpdated = none) :
    ∀ edge ∈ edges, (afterFinal edges source).EdgeStable edge := by
  obtain ⟨final_eq, stable⟩ :=
    relaxEdges_eq_self_and_stable_of_final_none edges (beforeFinal edges source) final_none
  change ∀ edge ∈ edges,
    ((relaxEdges edges (beforeFinal edges source)).ret).EdgeStable edge
  rw [final_eq]
  exact stable

theorem afterFinal_source_distance_zero_of_none {n : Nat} (edges : List (Edge n))
    (source : Fin n) (final_none : (afterFinal edges source).lastUpdated = none) :
    (afterFinal edges source).distance.get source = some 0 := by
  obtain ⟨sourceDistance, source_distance, source_le⟩ :=
    afterFinal_sourceNonpositive edges source
  obtain ⟨path, path_valid, path_weight⟩ :=
    afterFinal_realizes edges source source sourceDistance source_distance
  have path_nonnegative : 0 ≤ pathWeight path :=
    stable_closed_path_nonnegative (afterFinal_stable_of_none edges source final_none)
      path_valid source_distance
  have source_zero : sourceDistance = 0 := by omega
  simpa [source_zero] using source_distance

theorem afterFinal_minimal_of_none {n : Nat} {edges : List (Edge n)}
    {source target : Fin n} (final_none : (afterFinal edges source).lastUpdated = none)
    {distance : Int} (distance_eq : (afterFinal edges source).distance.get target = some distance)
    {path : List (Edge n)} (path_valid : IsWeightedPath edges source target path) :
    distance ≤ pathWeight path := by
  obtain ⟨targetDistance, target_distance, target_le⟩ :=
    stable_path_bound (afterFinal_stable_of_none edges source final_none) path_valid
      (afterFinal_source_distance_zero_of_none edges source final_none)
  have target_eq : targetDistance = distance :=
    Option.some.inj (target_distance.symm.trans distance_eq)
  subst targetDistance
  simpa using target_le

theorem afterFinal_distance_eq_none_iff_of_none {n : Nat}
    {edges : List (Edge n)} {source target : Fin n}
    (final_none : (afterFinal edges source).lastUpdated = none) :
    (afterFinal edges source).distance.get target = none ↔
      ¬(toDirectedAdjacency edges).Reachable source target := by
  constructor
  · intro distance_none reachable
    obtain ⟨path, path_valid⟩ := reachable_iff_exists_isWeightedPath.mp reachable
    obtain ⟨targetDistance, target_distance, _⟩ :=
      stable_path_bound (afterFinal_stable_of_none edges source final_none) path_valid
        (afterFinal_source_distance_zero_of_none edges source final_none)
    rw [distance_none] at target_distance
    contradiction
  · intro not_reachable
    cases distance_eq : (afterFinal edges source).distance.get target with
    | none => rfl
    | some distance =>
        exfalso
        apply not_reachable
        obtain ⟨path, path_valid, _⟩ :=
          afterFinal_realizes edges source target distance distance_eq
        exact reachable_iff_exists_isWeightedPath.mpr ⟨path, path_valid⟩

theorem afterFinal_no_negativeCycle_of_none {n : Nat}
    (edges : List (Edge n)) (source : Fin n)
    (final_none : (afterFinal edges source).lastUpdated = none) :
    ¬HasReachableNegativeCycle edges source := by
  rintro ⟨witness⟩
  obtain ⟨baseDistance, base_distance, _⟩ :=
    stable_path_bound (afterFinal_stable_of_none edges source final_none)
      witness.prefix_valid (afterFinal_source_distance_zero_of_none edges source final_none)
  have cycle_nonnegative :=
    stable_closed_path_nonnegative (afterFinal_stable_of_none edges source final_none)
      witness.cycle_valid base_distance
  exact (not_lt_of_ge cycle_nonnegative) witness.cycle_negative

/-- The rank of `vertex` in `state`: one more than its predecessor update ordinal, or `0` if it
has none. -/
private def ordinalRank {n : Nat} (state : State n) (vertex : Fin n) : Nat :=
  (state.predecessorUpdateOrdinal.get vertex).elim 0 (· + 1)

/-- If the final pass of Bellman-Ford changes no distance and the predecessor edge of `target`
is `edge`, then `edge` belongs to `edges`, ends at `target`, and `edge.source` and `target` both
have finite distances with `d(target) = d(edge.source) + edge.weight`, and `edge.source` has a
smaller `ordinalRank` than `target`. -/
private theorem afterFinal_predecessor_tight_of_none {n : Nat}
    {edges : List (Edge n)} {source target : Fin n} {edge : Edge n}
    (final_none : (afterFinal edges source).lastUpdated = none)
    (predecessor_eq : (afterFinal edges source).predecessor.get target = some edge) :
    edge ∈ edges ∧ edge.target = target ∧ ∃ sourceDistance,
      (afterFinal edges source).distance.get edge.source = some sourceDistance ∧
        (afterFinal edges source).distance.get target = some (sourceDistance + edge.weight) ∧
        ordinalRank (afterFinal edges source) edge.source <
          ordinalRank (afterFinal edges source) target := by
  obtain ⟨sourceDistance, _, ordinal, sourceOrdinal, _, _, ordinal_eq, _, edge_target, target_eq,
      rfl, ⟨current, source_eq, le⟩, same, ordinal_lt⟩ :=
    afterFinal_currentSnapshotsValid edges source target edge predecessor_eq
  have edge_mem := afterFinal_predecessorsFrom edges source target edge predecessor_eq
  obtain ⟨_, stable_eq, upper⟩ :=
    afterFinal_stable_of_none edges source final_none edge edge_mem current source_eq
  rw [edge_target, target_eq, Option.some.injEq] at stable_eq
  obtain rfl : current = sourceDistance := by omega
  refine ⟨edge_mem, edge_target, current, source_eq, target_eq, ?_⟩
  rw [ordinalRank, ordinalRank, ordinal_eq, same source_eq]
  cases sourceOrdinal with
  | none => exact Nat.succ_pos _
  | some value => exact Nat.succ_lt_succ (ordinal_lt value rfl)

theorem afterFinal_source_predecessor_none_of_none {n : Nat}
    (edges : List (Edge n)) (source : Fin n)
    (final_none : (afterFinal edges source).lastUpdated = none) :
    (afterFinal edges source).predecessor.get source = none := by
  by_contra source_predecessor
  -- Otherwise every vertex of finite distance has a predecessor edge from a vertex of finite
  -- distance and smaller rank, so no vertex has a finite distance; but `source` has one.
  have descent : ∀ rank vertex distance, ordinalRank (afterFinal edges source) vertex = rank →
      (afterFinal edges source).distance.get vertex = some distance → False := by
    intro rank
    induction rank using Nat.strong_induction_on with
    | _ rank induction =>
      rintro vertex distance rfl vertex_distance
      cases predecessor_eq : (afterFinal edges source).predecessor.get vertex with
      | none =>
          exact source_predecessor
            ((afterFinal_rooted edges source vertex distance vertex_distance predecessor_eq).1 ▸
              predecessor_eq)
      | some edge =>
          obtain ⟨_, _, _, source_eq, _, rank_lt⟩ :=
            afterFinal_predecessor_tight_of_none final_none predecessor_eq
          exact induction _ rank_lt _ _ rfl source_eq
  exact descent _ source 0 rfl (afterFinal_source_distance_zero_of_none edges source final_none)

theorem afterFinal_lastUpdated_none_iff {n : Nat}
    (edges : List (Edge n)) (source : Fin n) :
    (afterFinal edges source).lastUpdated = none ↔
      ¬HasReachableNegativeCycle edges source := by
  constructor
  · exact afterFinal_no_negativeCycle_of_none edges source
  · intro no_negative
    cases updated_eq : (afterFinal edges source).lastUpdated with
    | none => rfl
    | some updated =>
        exfalso
        apply no_negative
        obtain ⟨witness, _⟩ :=
          afterFinal_finish_negativeCycle_of_updated edges source updated updated_eq
        exact ⟨witness⟩

theorem bellmanFord_eq_finish_afterFinal {n : Nat}
    (edges : List (Edge n)) (source : Fin n) :
    (bellmanFord edges source).ret =
      (finish edges source (afterFinal edges source)).ret := by
  rfl

theorem afterFinal_none_of_bellmanFord_distances {n : Nat}
    {edges : List (Edge n)} {source : Fin n} {result : Distances n}
    (hRun : (bellmanFord edges source).ret = Result.distances result) :
    (afterFinal edges source).lastUpdated = none := by
  cases updated_eq : (afterFinal edges source).lastUpdated with
  | none => rfl
  | some updated =>
      obtain ⟨witness, finish_negative⟩ :=
        afterFinal_finish_negativeCycle_of_updated edges source updated updated_eq
      have run_negative :
          (bellmanFord edges source).ret = Result.negativeCycle witness := by
        rw [bellmanFord_eq_finish_afterFinal]
        exact finish_negative
      rw [hRun] at run_negative
      contradiction

theorem bellmanFord_distances_eq_afterFinal {n : Nat}
    {edges : List (Edge n)} {source : Fin n} {result : Distances n}
    (hRun : (bellmanFord edges source).ret = Result.distances result) :
    (afterFinal edges source).lastUpdated = none ∧
      result = (afterFinal edges source).toDistances source := by
  have final_none := afterFinal_none_of_bellmanFord_distances hRun
  refine ⟨final_none, Result.distances.inj (hRun.symm.trans ?_)⟩
  rw [bellmanFord_eq_finish_afterFinal]
  simp [finish, final_none]

attribute [simp] initialState State.install relaxOne relaxEdges runPasses localizeCycle
  collectCycle collectPrefix allMemDecidable isWeightedPathDecidable
  State.toDistances finish Internal.bellmanFord

/-- Let `rank` assign a natural number to each vertex, and let `d` be the distance in `result`.
Suppose that the source of `result` has distance `0`, that every other vertex of finite distance
has a predecessor edge, and that whenever `edge` is the predecessor edge of a vertex `v`, it
belongs to `edges`, ends at `v`, and starts at a vertex `u` of finite distance and smaller rank
than `v` with `d(v) = d(u) + edge.weight`. Then for every vertex `current` of finite distance
there is a path along `edges` from the source to `current` whose weight is `d(current)`, with at
most `rank current` edges and with pairwise distinct vertices of rank at most `rank current`, and
following predecessor edges back from `current` for at most `fuel` steps returns this path,
followed by `suffix`, whenever `fuel` is at least its number of edges. -/
private lemma ranked_finite_path {n : Nat} (result : Distances n)
    (edges : List (Edge n)) (rank : Fin n → Nat)
    (source_zero : result.distance.get result.source = some 0)
    (finite_predecessor : ∀ vertex distance, result.distance.get vertex = some distance →
      vertex ≠ result.source → ∃ edge, result.predecessor.get vertex = some edge)
    (predecessor_step : ∀ vertex edge, result.predecessor.get vertex = some edge →
      edge ∈ edges ∧ edge.target = vertex ∧ ∃ sourceDistance,
        result.distance.get edge.source = some sourceDistance ∧
        result.distance.get vertex = some (sourceDistance + edge.weight) ∧
        rank edge.source < rank vertex)
    (current : Fin n) (distance : Int)
    (current_distance : result.distance.get current = some distance) :
    ∃ path, (∀ fuel suffix, path.length ≤ fuel →
        Distances.pathTo?.follow result current fuel suffix = some (path ++ suffix)) ∧
      IsWeightedPath edges result.source current path ∧
      pathWeight path = distance ∧ path.length ≤ rank current ∧
      (pathVertices result.source path).Nodup ∧
      ∀ vertex ∈ pathVertices result.source path, rank vertex ≤ rank current := by
  induction rank_eq : rank current using Nat.strong_induction_on generalizing current distance with
  | _ _ induction =>
    subst rank_eq
    by_cases current_source : current = result.source
    · subst current
      refine ⟨[], fun fuel suffix _ => by cases fuel <;> simp [Distances.pathTo?.follow],
        by simp [IsWeightedPath], ?_, by simp, by simp [pathVertices], by simp [pathVertices]⟩
      simpa [pathWeight, source_zero] using current_distance
    · obtain ⟨edge, predecessor_eq⟩ :=
        finite_predecessor current distance current_distance current_source
      obtain ⟨edge_mem, edge_target, sourceDistance, source_eq, target_eq, rank_lt⟩ :=
        predecessor_step current edge predecessor_eq
      obtain ⟨tail, follows, valid, weight, length_le, nodup, bound⟩ :=
        induction _ rank_lt edge.source sourceDistance source_eq rfl
      have vertices : pathVertices result.source (tail ++ [edge]) =
          pathVertices result.source tail ++ [current] := by
        simp [pathVertices, edge_target]
      refine ⟨tail ++ [edge], ?_, isWeightedPath_append_edge valid edge_mem rfl edge_target,
        ?_, ?_, ?_, ?_⟩
      · intro fuel suffix le
        cases fuel with
        | zero => simp at le
        | succ fuel =>
          simp [Distances.pathTo?.follow, current_source, predecessor_eq,
            follows fuel _ (by simpa using le)]
      · rw [pathWeight_append_edge, weight]
        exact Option.some.inj (target_eq.symm.trans current_distance)
      · simp only [List.length_append, List.length_singleton]
        omega
      · rw [vertices, List.nodup_append]
        refine ⟨nodup, List.nodup_singleton _, fun vertex vertex_mem other other_mem equal => ?_⟩
        have := bound vertex vertex_mem
        rw [equal, List.mem_singleton.mp other_mem] at this
        omega
      · intro vertex vertex_mem
        rw [vertices] at vertex_mem
        rcases List.mem_append.mp vertex_mem with vertex_mem | vertex_mem
        · exact (bound vertex vertex_mem).trans rank_lt.le
        · rw [List.mem_singleton.mp vertex_mem]

/-- Let `rank` assign a natural number to each vertex, and let `d` be the distance in `result`.
Suppose that the source of `result` has distance `0`, that no vertex of infinite distance has a
predecessor edge, that every vertex of finite distance other than the source has one, and that
whenever `edge` is the predecessor edge of a vertex `v`, it belongs to `edges`, ends at `v`, and
starts at a vertex `u` of finite distance and smaller rank than `v` with
`d(v) = d(u) + edge.weight`. Then path reconstruction to `target` fails exactly when `d(target)`
is infinite, and every path it returns is a path along `edges` from the source to `target` whose
weight is `d(target)`, with pairwise distinct vertices, fewer than `n` edges and at most
`rank target` edges. -/
private lemma pathTo?_ranked {n : Nat} (result : Distances n)
    (edges : List (Edge n)) (rank : Fin n → Nat)
    (source_zero : result.distance.get result.source = some 0)
    (infinite_predecessor : ∀ vertex, result.distance.get vertex = none →
      result.predecessor.get vertex = none)
    (finite_predecessor : ∀ vertex distance, result.distance.get vertex = some distance →
      vertex ≠ result.source → ∃ edge, result.predecessor.get vertex = some edge)
    (predecessor_step : ∀ vertex edge, result.predecessor.get vertex = some edge →
      edge ∈ edges ∧ edge.target = vertex ∧ ∃ sourceDistance,
        result.distance.get edge.source = some sourceDistance ∧
        result.distance.get vertex = some (sourceDistance + edge.weight) ∧
        rank edge.source < rank vertex) (target : Fin n) :
    (result.pathTo? target = none ↔ result.distance.get target = none) ∧
      ∀ path, result.pathTo? target = some path →
        (IsWeightedPath edges result.source target path ∧
          result.distance.get target = some (pathWeight path) ∧
          (pathVertices result.source path).Nodup ∧ path.length < n) ∧
          path.length ≤ rank target := by
  cases target_distance : result.distance.get target with
  | none =>
      have target_ne_source : target ≠ result.source := by
        rintro rfl
        simp [source_zero] at target_distance
      have failed : result.pathTo? target = none := by
        cases n <;> simp [Distances.pathTo?, Distances.pathTo?.follow, target_ne_source,
          infinite_predecessor target target_distance]
      simp [failed]
  | some distance =>
      obtain ⟨path, follows, valid, weight, length_le, nodup, _⟩ := ranked_finite_path result
        edges rank source_zero finite_predecessor predecessor_step target distance target_distance
      have length_lt : path.length < n := by
        simpa [pathVertices, Nat.succ_le_iff] using nodup.length_le_card
      have returns : result.pathTo? target = some path :=
        (follows n [] length_lt.le).trans (by rw [List.append_nil])
      simp only [returns, reduceCtorEq, Option.some.injEq, true_and]
      rintro _ rfl
      exact ⟨⟨valid, weight.symm, nodup, length_lt⟩, length_le⟩

/-- If Bellman-Ford run on `edges` from `source` returns the distances `result`, then path
reconstruction to `target` fails exactly when `target` has infinite distance, and every path it
returns is a path along `edges` from `source` to `target` whose weight is the distance of
`target`, with pairwise distinct vertices and fewer than `n` edges. -/
private lemma bellmanFord_pathTo? {n : Nat} {edges : List (Edge n)} {source : Fin n}
    {result : Distances n} (hRun : (bellmanFord edges source).ret = Result.distances result)
    (target : Fin n) :
    (result.pathTo? target = none ↔ result.distance.get target = none) ∧
      ∀ path, result.pathTo? target = some path →
        IsWeightedPath edges source target path ∧
          result.distance.get target = some (pathWeight path) ∧
          (pathVertices source path).Nodup ∧ path.length < n := by
  obtain ⟨final_none, rfl⟩ := bellmanFord_distances_eq_afterFinal hRun
  have step {vertex : Fin n} {edge : Edge n} :=
    afterFinal_predecessor_tight_of_none (target := vertex) (edge := edge) final_none
  refine And.imp_right (fun returned path returns => (returned path returns).1)
    (pathTo?_ranked _ edges (ordinalRank (afterFinal edges source))
      (afterFinal_source_distance_zero_of_none edges source final_none) (fun vertex infinite => ?_)
      (fun vertex distance vertex_distance vertex_source => ?_) (fun _ _ => step) target)
  · refine Option.eq_none_iff_forall_ne_some.mpr fun edge predecessor_eq => ?_
    obtain ⟨_, _, _, _, target_eq, _⟩ := step predecessor_eq
    exact Option.some_ne_none _ (target_eq.symm.trans infinite)
  · exact Option.ne_none_iff_exists'.mp fun predecessor_none => vertex_source
      (afterFinal_rooted edges source vertex distance vertex_distance predecessor_none).1

end Internal

/-- **Bellman–Ford algorithm.** Let $E$ be a list of integer-weighted directed edges on the
vertices $\{0, \dots, n-1\}$ and let $s$ be a vertex. Bellman–Ford run on $E$ from $s$ starts
with distance $d(s) = 0$ and $d(v) = \infty$ for every other vertex $v$, and makes $n - 1$ passes
over $E$ followed by one final pass. A pass goes through the edges of $E$ in list order, charging
one relaxation check per edge occurrence; an edge from $u$ to $v$ of weight $w$ with $d(u)$ finite
sets $d(v)$ to $d(u) + w$ and records the edge as the predecessor edge of $v$ when $d(v) = \infty$
or $d(u) + w < d(v)$. If the final pass changes no distance, the result is the distances and
predecessor edges. Otherwise, starting from the vertex whose distance the final pass changed
last, the algorithm follows $n$ predecessor edges back to a vertex $b$; it then collects the
cycle of predecessor edges through $b$, following at most $n$ predecessor edges back from $b$
until it reaches an edge with source $b$, and collects a path from $s$ to $b$ of at most $n - 1$
edges by following back from $b$ the edges by which vertices first received a finite distance.
Each lookup of a recorded edge in these three steps is charged as one witness step, also when
no edge is recorded. If all three steps succeed and give a reachable negative cycle witness for
$E$ and $s$, that witness is the result; otherwise the result is the distances and predecessor
edges. -/
public def bellmanFord {n : Nat} (edges : List (Edge n)) (source : Fin n) :
    TimeM Cost (Result edges source) :=
  Internal.bellmanFord edges source

open Internal

/-- **Bellman-Ford succeeds exactly when no negative cycle is reachable.** Let $E$ be a list of
integer-weighted directed edges on the vertices $\{0, \dots, n-1\}$ and let $s$ be a vertex.
Bellman-Ford run on $E$ from $s$ returns distances if and only if there is no negative cycle
reachable from $s$, that is, no simple path from $s$ to a vertex $b$ together with a nonempty
cycle through $b$ along edges of $E$ whose edge sources are pairwise distinct and whose total
weight is negative. -/
public theorem bellmanFord_returns_distances_iff {n : Nat} (edges : List (Edge n))
    (source : Fin n) :
    (∃ result, (bellmanFord edges source).ret = Result.distances result) ↔
      ¬HasReachableNegativeCycle edges source := by
  constructor
  · rintro ⟨result, hRun⟩
    exact afterFinal_lastUpdated_none_iff edges source |>.mp
      (afterFinal_none_of_bellmanFord_distances hRun)
  · intro no_negative
    have final_none := (afterFinal_lastUpdated_none_iff edges source).mpr no_negative
    refine ⟨(afterFinal edges source).toDistances source, ?_⟩
    change (Internal.bellmanFord edges source).ret = _
    rw [bellmanFord_eq_finish_afterFinal]
    simp [finish, final_none]

/-- **Bellman-Ford reports a negative cycle exactly when one is reachable.** Let $E$ be a list of
integer-weighted directed edges on the vertices $\{0, \dots, n-1\}$ and let $s$ be a vertex.
Bellman-Ford run on $E$ from $s$ returns a reachable negative cycle witness if and only if a
negative cycle is reachable from $s$, that is, there are a simple path from $s$ to a vertex $b$
and a nonempty cycle through $b$ along edges of $E$ whose edge sources are pairwise distinct and
whose total weight is negative. -/
public theorem bellmanFord_returns_negativeCycle_iff {n : Nat} (edges : List (Edge n))
    (source : Fin n) :
    (∃ witness, (bellmanFord edges source).ret = Result.negativeCycle witness) ↔
      HasReachableNegativeCycle edges source := by
  constructor
  · rintro ⟨witness, _⟩
    exact ⟨witness⟩
  · intro has_negative
    cases updated_eq : (afterFinal edges source).lastUpdated with
    | none =>
        exact False.elim ((afterFinal_no_negativeCycle_of_none edges source updated_eq)
          has_negative)
    | some updated =>
        obtain ⟨witness, finish_eq⟩ :=
          afterFinal_finish_negativeCycle_of_updated edges source updated updated_eq
        exact ⟨witness, by
          change (Internal.bellmanFord edges source).ret = _
          rw [bellmanFord_eq_finish_afterFinal]
          exact finish_eq⟩

/-- **Bellman-Ford distances are realized by walks.** Let $E$ be a list of integer-weighted
directed edges on the vertices $\{0, \dots, n-1\}$ and let $s$ be a vertex. If Bellman-Ford run
on $E$ from $s$ returns distances $d$ and the distance $d(t)$ of a vertex $t$ is a finite integer
$\delta$, then there is a walk from $s$ to $t$ along edges of $E$ whose total weight is
$\delta$. -/
public theorem bellmanFord_distance_realized {n : Nat} {edges : List (Edge n)}
    {source target : Fin n}
    {result : Distances n} {distance : Int}
    (hRun : (bellmanFord edges source).ret = Result.distances result)
    (hDistance : result.distance.get target = some distance) :
    ∃ path, IsWeightedPath edges source target path ∧ pathWeight path = distance := by
  obtain ⟨-, rfl⟩ := bellmanFord_distances_eq_afterFinal hRun
  exact afterFinal_realizes edges source target distance hDistance

/-- **Bellman-Ford distances are lower bounds on walk weights.** Let $E$ be a list of
integer-weighted directed edges on the vertices $\{0, \dots, n-1\}$ and let $s$ be a vertex.
If Bellman-Ford run on $E$ from $s$ returns distances $d$, the distance $d(t)$ of a vertex $t$
is a finite integer $\delta$, and $P$ is a walk from $s$ to $t$ along edges of $E$ (vertices may
repeat), then $\delta$ is at most the total weight of $P$. -/
public theorem bellmanFord_distance_minimal {n : Nat} {edges : List (Edge n)}
    {source target : Fin n} {result : Distances n} {distance : Int}
    {path : List (Edge n)}
    (hRun : (bellmanFord edges source).ret = Result.distances result)
    (hDistance : result.distance.get target = some distance)
    (hPath : IsWeightedPath edges source target path) :
    distance ≤ pathWeight path := by
  obtain ⟨final_none, rfl⟩ := bellmanFord_distances_eq_afterFinal hRun
  exact afterFinal_minimal_of_none final_none hDistance hPath

/-- **Bellman-Ford leaves exactly the unreachable vertices at infinite distance.** Let $E$ be a
list of integer-weighted directed edges on the vertices $\{0, \dots, n-1\}$ and let $s$ be a
vertex. If Bellman-Ford run on $E$ from $s$ returns distances $d$, with $\infty$ marking a vertex
that has no finite distance, then for every vertex $t$, $d(t) = \infty$ if and only if $t$ is not
reachable from $s$ in the directed graph obtained from $E$ by forgetting the weights. -/
public theorem bellmanFord_distance_eq_none_iff {n : Nat} {edges : List (Edge n)}
    {source target : Fin n} {result : Distances n}
    (hRun : (bellmanFord edges source).ret = Result.distances result) :
    result.distance.get target = none ↔
      ¬(toDirectedAdjacency edges).Reachable source target := by
  obtain ⟨final_none, rfl⟩ := bellmanFord_distances_eq_afterFinal hRun
  exact afterFinal_distance_eq_none_iff_of_none final_none

/-- **Bellman-Ford predecessor edges are tight.** Let $E$ be a list of integer-weighted directed
edges on the vertices $\{0, \dots, n-1\}$ and let $s$ be a vertex. Suppose Bellman-Ford run on
$E$ from $s$ returns distances $d$ together with predecessor edges, and the predecessor edge of a
vertex $t$ is an edge $e$ from $u$ to $v$ of weight $w$. Then $e$ belongs to $E$, $v = t$, and
$d(u)$ and $d(t)$ are both finite with $d(t) = d(u) + w$. -/
public theorem bellmanFord_predecessor_spec {n : Nat} {edges : List (Edge n)}
    {source target : Fin n} {result : Distances n} {edge : Edge n}
    (hRun : (bellmanFord edges source).ret = Result.distances result)
    (hPredecessor : result.predecessor.get target = some edge) :
    edge ∈ edges ∧ edge.target = target ∧
      ∃ sourceDistance targetDistance,
        result.distance.get edge.source = some sourceDistance ∧
          result.distance.get target = some targetDistance ∧
          targetDistance = sourceDistance + edge.weight := by
  obtain ⟨final_none, rfl⟩ := bellmanFord_distances_eq_afterFinal hRun
  obtain ⟨edge_mem, edge_target, sourceDistance, source_eq, target_eq, _⟩ :=
    afterFinal_predecessor_tight_of_none final_none hPredecessor
  exact ⟨edge_mem, edge_target, sourceDistance, _, source_eq, target_eq, rfl⟩

/-- **Bellman-Ford gives the source no predecessor.** Let $E$ be a list of integer-weighted
directed edges on the vertices $\{0, \dots, n-1\}$ and let $s$ be a vertex. If Bellman-Ford run
on $E$ from $s$ returns distances together with predecessor edges, then $s$ has no predecessor
edge. -/
public theorem bellmanFord_source_predecessor_eq_none {n : Nat} {edges : List (Edge n)}
    {source : Fin n} {result : Distances n}
    (hRun : (bellmanFord edges source).ret = Result.distances result) :
    result.predecessor.get source = none := by
  obtain ⟨final_none, rfl⟩ := bellmanFord_distances_eq_afterFinal hRun
  exact afterFinal_source_predecessor_none_of_none edges source final_none

/-- **Bellman-Ford path reconstruction fails exactly at infinite distances.** Let $E$ be a list of
integer-weighted directed edges on the vertices $\{0, \dots, n-1\}$ and let $s$ be a vertex. If
Bellman-Ford run on $E$ from $s$ returns distances $d$, with $\infty$ marking a vertex that has
no finite distance, together with predecessor edges, then for every vertex $t$, reconstructing a
path to $t$ (following predecessor edges back from $t$ for at most $n$ steps until $s$ is
reached) fails if and only if $d(t) = \infty$. -/
public theorem bellmanFord_pathTo?_eq_none_iff {n : Nat} {edges : List (Edge n)}
    {source target : Fin n} {result : Distances n}
    (hRun : (bellmanFord edges source).ret = Result.distances result) :
    result.pathTo? target = none ↔ result.distance.get target = none :=
  (bellmanFord_pathTo? hRun target).1

/-- **Bellman-Ford reconstructed paths are simple and realize the distances.** Let $E$ be a list
of integer-weighted directed edges on the vertices $\{0, \dots, n-1\}$ and let $s$ be a vertex.
Suppose Bellman-Ford run on $E$ from $s$ returns distances $d$ together with predecessor edges,
and that reconstructing a path to a vertex $t$ (following predecessor edges back from $t$ for at
most $n$ steps until $s$ is reached) yields the edge sequence $P$. Then $P$ is a walk from $s$
to $t$ along edges of $E$, $d(t)$ is finite and equals the total weight of $P$, the vertex $s$
and the targets of the edges of $P$ are pairwise distinct, and $P$ has fewer than $n$ edges. -/
public theorem bellmanFord_pathTo?_spec {n : Nat} {edges : List (Edge n)}
    {source target : Fin n} {result : Distances n} {path : List (Edge n)}
    (hRun : (bellmanFord edges source).ret = Result.distances result)
    (hPath : result.pathTo? target = some path) :
    IsWeightedPath edges source target path ∧
      result.distance.get target = some (pathWeight path) ∧
      (pathVertices source path).Nodup ∧ path.length < n :=
  (bellmanFord_pathTo? hRun target).2 path hPath

/-- **Predecessor paths realize the distances under a decreasing rank.** Let $R$ be a
distances record on $n$ vertices with source $s$, distance table $d$ (each $d(v)$ is an integer
or infinite) and predecessor table $p$; let $E$ be a list of weighted edges; and let $r$ assign to
each vertex $v$ a natural number $r(v) < n$. Suppose that $d(s) = 0$, that every vertex $v$ with
$d(v)$ infinite has no predecessor, that every vertex $v \ne s$ with $d(v)$ finite has a
predecessor, and that whenever $p(v) = e$, the edge $e$ occurs in $E$, ends at $v$, and its start
$u$ has $d(u)$ finite, $d(v) = d(u) + w(e)$ where $w(e)$ is the weight of $e$, and $r(u) < r(v)$.
Then for every vertex $t$, following predecessors from $t$ back to $s$ for at most $n$ edges fails
exactly when $d(t)$ is infinite; and whenever it returns a path $P$ and $d(t)$ is finite, $P$ is a
path from $s$ to $t$ made of edges of $E$, its total weight is $d(t)$, and it has fewer than $n$
edges. -/
public theorem Distances.pathTo?_spec_of_rank {n : Nat} (result : Distances n)
    (edges : List (Edge n)) (rank : Fin n → Nat)
    (rank_bound : ∀ vertex, rank vertex < n)
    (source_zero : result.distance.get result.source = some 0)
    (infinite_predecessor : ∀ vertex, result.distance.get vertex = none →
      result.predecessor.get vertex = none)
    (finite_predecessor : ∀ vertex distance, result.distance.get vertex = some distance →
      vertex ≠ result.source → ∃ edge, result.predecessor.get vertex = some edge)
    (predecessor_step : ∀ vertex edge, result.predecessor.get vertex = some edge →
      edge ∈ edges ∧ edge.target = vertex ∧ ∃ sourceDistance,
        result.distance.get edge.source = some sourceDistance ∧
        result.distance.get vertex = some (sourceDistance + edge.weight) ∧
        rank edge.source < rank vertex) :
    ∀ target, (result.pathTo? target = none ↔ result.distance.get target = none) ∧
      ∀ path distance, result.pathTo? target = some path →
        result.distance.get target = some distance →
        IsWeightedPath edges result.source target path ∧
        pathWeight path = distance ∧ path.length < n := by
  intro target
  obtain ⟨failed, returned⟩ := pathTo?_ranked result edges rank source_zero infinite_predecessor
    finite_predecessor predecessor_step target
  refine ⟨failed, fun path distance returns saved => ?_⟩
  obtain ⟨⟨valid, weight, _⟩, length_le⟩ := returned path returns
  exact ⟨valid, Option.some.inj (weight.symm.trans saved), length_le.trans_lt (rank_bound target)⟩

end Cslib.Algorithms.Lean.BellmanFord
