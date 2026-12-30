/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.ShortestPath.BellmanFord.Correctness
import all CSLibExt.Algorithms.Lean.Graph.ShortestPath.BellmanFord.Correctness

/-! # Bellman-Ford exact cost accounting -/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.BellmanFord

namespace Internal

private theorem relaxEdges_time {n : Nat} (edges : List (Edge n)) (state : State n) :
    (relaxEdges edges state).time = ⟨edges.length, 0⟩ := by
  induction edges generalizing state with
  | nil => rfl
  | cons edge rest induction =>
      simp only [relaxEdges, TimeM.time_bind, TimeM.time_tick, induction]
      exact congrArg (Cost.mk · 0) (Nat.add_comm 1 rest.length)

private theorem runPasses_time {n : Nat} (edges : List (Edge n)) (passes : Nat)
    (state : State n) :
    (runPasses edges passes state).time = ⟨passes * edges.length, 0⟩ := by
  induction passes generalizing state with
  | zero => rw [Nat.zero_mul]; rfl
  | succ passes induction =>
      simp only [runPasses, TimeM.time_bind, relaxEdges_time, induction]
      exact congrArg (Cost.mk · 0) (by rw [Nat.succ_mul, Nat.add_comm])

private theorem localizeCycle_time {n : Nat} (predecessor : Vector (Option (Edge n)) n)
    (steps : Nat) (current : Fin n) :
    let run := localizeCycle predecessor steps current
    run.time.relaxationChecks = 0 ∧ run.time.cycleWitnessSteps ≤ steps ∧
      ∀ base, run.ret = some base → run.time.cycleWitnessSteps = steps := by
  induction steps generalizing current with
  | zero => simp [localizeCycle]
  | succ steps induction =>
      cases predecessor_eq : predecessor.get current with
      | none => simp [localizeCycle, predecessor_eq]
      | some edge =>
          obtain ⟨checks, le, eq⟩ := induction edge.source
          simp only [localizeCycle, predecessor_eq, TimeM.time_bind, TimeM.time_tick,
            TimeM.ret_bind, Cost.add_relaxationChecks, Cost.add_cycleWitnessSteps, checks]
          exact ⟨trivial, by omega, fun base returns => by rw [eq base returns, Nat.add_comm]⟩

private theorem collectCycle_time {n : Nat} (predecessor : Vector (Option (Edge n)) n)
    (base : Fin n) (fuel : Nat) (current : Fin n) (path : List (Edge n)) :
    let run := collectCycle predecessor base fuel current path
    run.time.relaxationChecks = 0 ∧ run.time.cycleWitnessSteps ≤ fuel ∧
      ∀ output, run.ret = some output →
        path.length + run.time.cycleWitnessSteps = output.length := by
  induction fuel generalizing current path with
  | zero => simp [collectCycle]
  | succ fuel induction =>
      cases predecessor_eq : predecessor.get current with
      | none => simp [collectCycle, predecessor_eq]
      | some edge =>
          by_cases closes : edge.source = base
          · simp [collectCycle, predecessor_eq, closes]
          · obtain ⟨checks, le, eq⟩ := induction edge.source (edge :: path)
            simp only [collectCycle, predecessor_eq, closes, ↓reduceIte, TimeM.time_bind,
              TimeM.time_tick, TimeM.ret_bind, Cost.add_relaxationChecks,
              Cost.add_cycleWitnessSteps, checks]
            refine ⟨trivial, by omega, fun output returns => ?_⟩
            rw [← eq output returns, List.length_cons]
            omega

private theorem collectPrefix_time {n : Nat} (predecessor : Vector (Option (Edge n)) n)
    (source : Fin n) (fuel : Nat) (current : Fin n) (path : List (Edge n)) :
    let run := collectPrefix predecessor source fuel current path
    run.time.relaxationChecks = 0 ∧ run.time.cycleWitnessSteps ≤ fuel ∧
      ∀ output, run.ret = some output →
        path.length + run.time.cycleWitnessSteps = output.length := by
  induction fuel generalizing current path with
  | zero => by_cases done : current = source <;> simp [collectPrefix, done]
  | succ fuel induction =>
      by_cases done : current = source
      · simp [collectPrefix, done]
      · cases predecessor_eq : predecessor.get current with
        | none => simp [collectPrefix, done, predecessor_eq]
        | some edge =>
            obtain ⟨checks, le, eq⟩ := induction edge.source (edge :: path)
            simp only [collectPrefix, predecessor_eq, done, ↓reduceIte, TimeM.time_bind,
              TimeM.time_tick, TimeM.ret_bind, Cost.add_relaxationChecks,
              Cost.add_cycleWitnessSteps, checks]
            refine ⟨trivial, by omega, fun output returns => ?_⟩
            rw [← eq output returns, List.length_cons]
            omega

private theorem finish_time {n : Nat} (edges : List (Edge n)) (source : Fin n) (state : State n) :
    let run := finish edges source state
    run.time.relaxationChecks = 0 ∧ run.time.cycleWitnessSteps ≤ 3 * n ∧
      ∀ witness, run.ret = Result.negativeCycle witness →
        run.time.cycleWitnessSteps = n + witness.cycle.length + witness.prefix.length := by
  cases updated_eq : state.lastUpdated with
  | none => simp [finish, updated_eq]
  | some updated =>
      obtain ⟨localize_checks, localize_le, localize_eq⟩ :=
        localizeCycle_time state.predecessor n updated
      cases base_eq : (localizeCycle state.predecessor n updated).ret with
      | none =>
          simp [finish, updated_eq, base_eq, localize_checks]
          omega
      | some base =>
          obtain ⟨cycle_checks, cycle_le, cycle_length⟩ :=
            collectCycle_time state.predecessor base n base []
          cases cycle_eq : (collectCycle state.predecessor base n base []).ret with
          | none =>
              simp [finish, updated_eq, base_eq, cycle_eq, localize_checks, cycle_checks]
              omega
          | some cycle =>
              obtain ⟨prefix_checks, prefix_le, prefix_length⟩ :=
                collectPrefix_time state.discoveryPredecessor source (n - 1) base []
              cases prefix_eq :
                  (collectPrefix state.discoveryPredecessor source (n - 1) base []).ret with
              | none =>
                  simp [finish, updated_eq, base_eq, cycle_eq, prefix_eq, localize_checks,
                    cycle_checks, prefix_checks]
                  omega
              | some «prefix» =>
                  have cycle_time := cycle_length cycle cycle_eq
                  have prefix_time := prefix_length «prefix» prefix_eq
                  have localize_time := localize_eq base base_eq
                  cases make_eq : makeWitness? edges source base «prefix» cycle with
                  | none =>
                      simp [finish, updated_eq, base_eq, cycle_eq, prefix_eq, make_eq,
                        localize_checks, cycle_checks, prefix_checks]
                      omega
                  | some witness =>
                      obtain ⟨_, prefix_field, cycle_field⟩ :=
                        makeWitness_fields edges source base «prefix» cycle witness make_eq
                      simp [finish, updated_eq, base_eq, cycle_eq, prefix_eq, make_eq,
                        localize_checks, cycle_checks, prefix_checks, prefix_field, cycle_field]
                      simp at cycle_time prefix_time
                      omega

private theorem bellmanFord_time {n : Nat} (edges : List (Edge n)) (source : Fin n) :
    (BellmanFord.bellmanFord edges source).time.relaxationChecks =
        (n - 1) * edges.length + edges.length ∧
      (BellmanFord.bellmanFord edges source).time.cycleWitnessSteps =
        (finish edges source (afterFinal edges source)).time.cycleWitnessSteps := by
  simp only [BellmanFord.bellmanFord, bellmanFord, TimeM.time_bind, Cost.add_relaxationChecks,
    Cost.add_cycleWitnessSteps, runPasses_time, relaxEdges_time, (finish_time edges source _).1,
    Nat.zero_add, Nat.add_zero, true_and]
  rfl

end Internal

open Internal

/-- **Relaxation checks of Bellman-Ford pass by pass.** For every list $E$ of weighted edges on
$n$ vertices and every source $s$, Bellman-Ford run on $E$ from $s$ charges exactly
$(n - 1) \cdot |E| + |E|$ relaxation checks, where $|E|$ is the length of $E$.

The two terms count one check per edge occurrence in each of the $n - 1$ ordinary passes and in
the final pass. -/
public theorem bellmanFord_relaxationChecks {n : Nat} (edges : List (Edge n)) (source : Fin n) :
    (bellmanFord edges source).time.relaxationChecks =
      (n - 1) * edges.length + edges.length :=
  (bellmanFord_time edges source).1

/-- **Bellman-Ford makes exactly $n \cdot |E|$ relaxation checks.** For every list $E$ of weighted
edges on $n$ vertices and every source $s$, Bellman-Ford run on $E$ from $s$ charges exactly
$n \cdot |E|$ relaxation checks, where $|E|$ is the length of $E$ counting repeated edges. -/
public theorem bellmanFord_relaxationChecks_eq_mul {n : Nat} (edges : List (Edge n))
    (source : Fin n) :
    (bellmanFord edges source).time.relaxationChecks = n * edges.length := by
  rw [bellmanFord_relaxationChecks, ← Nat.succ_mul, Nat.succ_eq_add_one,
    Nat.sub_add_cancel source.pos]

/-- **Bellman-Ford spends at most $3n$ witness steps.** For every list $E$ of weighted edges on
$n$ vertices and every source $s$, Bellman-Ford run on $E$ from $s$ charges at most $3n$
negative-cycle witness reconstruction steps. -/
public theorem bellmanFord_cycleWitnessSteps_le {n : Nat} (edges : List (Edge n))
    (source : Fin n) :
    (bellmanFord edges source).time.cycleWitnessSteps ≤ 3 * n :=
  (bellmanFord_time edges source).2.trans_le (finish_time edges source _).2.1

/-- **Bellman-Ford spends no witness steps when it returns distances.** For every list $E$ of
weighted edges on $n$ vertices and every source $s$, if Bellman-Ford run on $E$ from $s$ returns
distances rather than a negative cycle, then the run charges zero negative-cycle witness
reconstruction steps. -/
public theorem bellmanFord_cycleWitnessSteps_eq_zero {n : Nat} (edges : List (Edge n))
    (source : Fin n) (result : Distances n)
    (hRun : (bellmanFord edges source).ret = Result.distances result) :
    (bellmanFord edges source).time.cycleWitnessSteps = 0 := by
  rw [(bellmanFord_time edges source).2]
  simp [finish, afterFinal_none_of_bellmanFord_distances hRun]

/-- **Witness cost of a returned negative cycle.** For every list $E$ of weighted edges on $n$
vertices and every source $s$, if Bellman-Ford run on $E$ from $s$ returns a reachable negative
cycle whose cycle has $c$ edges and whose path from $s$ to the cycle has $q$ edges, then the run
charges exactly $n + c + q$ negative-cycle witness reconstruction steps. -/
public theorem bellmanFord_cycleWitnessSteps_eq {n : Nat} (edges : List (Edge n))
    (source : Fin n) (witness : ReachableNegativeCycle edges source)
    (hRun : (bellmanFord edges source).ret = Result.negativeCycle witness) :
    (bellmanFord edges source).time.cycleWitnessSteps =
      n + witness.cycle.length + witness.prefix.length :=
  (bellmanFord_time edges source).2.trans ((finish_time edges source _).2.2 witness hRun)

/-- **Bellman-Ford makes at most $4 n |E|$ counted steps.** For every list $E$ of weighted edges
on $n$ vertices and every source $s$, the total cost of Bellman-Ford run on $E$ from $s$ (its
relaxation checks plus its negative-cycle witness reconstruction steps) is at most
$4 \cdot n \cdot |E|$, where $|E|$ is the length of $E$. -/
public theorem bellmanFord_total_le {n : Nat} (edges : List (Edge n)) (source : Fin n) :
    (bellmanFord edges source).time.total ≤ 4 * n * edges.length := by
  rw [Cost.total, bellmanFord_relaxationChecks_eq_mul, Nat.mul_assoc]
  cases edges with
  | nil =>
      rw [(bellmanFord_time [] source).2]
      simp [finish, afterFinal, beforeFinal, relaxEdges]
  | cons head tail =>
      have witness_steps := bellmanFord_cycleWitnessSteps_le (head :: tail) source
      have vertex_le_product := Nat.mul_le_mul_left n (show 1 ≤ (head :: tail).length by simp)
      omega

end Cslib.Algorithms.Lean.BellmanFord
