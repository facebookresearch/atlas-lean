/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

namespace WantedExt.ComputerScience.LinearValuePlanningLowerBoundWanted

universe u

/-- **Ternary planning grid.** A state is a vector in $\{-1,0,1\}^d$;
the zero vector is the center of the grid. -/
abbrev Grid (d : ℕ) := Fin d → SignType

/-- **State-feature space.** The feature and parameter vectors for a grid of
dimension $d$ belong to $\mathbb R^{d+1}$ with its Euclidean inner product. -/
abbrev FeatureSpace (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))

/-- **Deterministic featurized planning instance.** On the ternary grid with
$k+1$ actions, an instance specifies a successor $T(s,a)$, a finite cost
$c(s,a)\ge 0$, and a state feature $\varphi(s)\in\mathbb R^{d+1}$.
The reward is $-c(s,a)$. -/
structure Instance (d k : ℕ) where
  /-- **Successor.** $T(s,a)$ is the state reached by taking $a$ at $s$. -/
  transition : Grid d → Fin (k + 1) → Grid d
  /-- **Step cost.** $c(s,a)$ is the nonnegative cost of taking $a$ at $s$. -/
  cost : Grid d → Fin (k + 1) → ℝ≥0
  /-- **State feature.** $\varphi(s)$ is the feature vector observed at $s$. -/
  feature : Grid d → FeatureSpace d

/-- **Planner transcript entry.** An entry is either an unused query slot or
a transition observation recording the action, cost, successor and successor
feature. For a simulation it also records the index used to select the query
state; for an executed action there is no such index. -/
inductive CallEvent (d k : ℕ) where
  /-- **Unused slot.** The planner made no simulator call in this slot. -/
  | idle
  /-- **Transition observation.** The observation records $(a,c,s',\varphi(s'))$
  and, for a simulated rather than executed transition, its query index. -/
  | reply (queryIndex : Option ℕ) (action : Fin (k + 1)) (cost : ℝ≥0)
      (successor : Grid d) (feature : FeatureSpace d)

/-- **Randomized local planner with memory.** Given a persistent random seed,
the initial state and feature, and the entire transcript in most-recent-first
order, the planner chooses either to skip a query slot or to query an indexed
state with an action. After the query slots it chooses a real action. An index
selects the successor in that transcript entry, or the initial state if there
is no such observation. For each fixed input history the decision fibers are
measurable in the seed. -/
structure LocalPlanner (Ω : Type u) [MeasurableSpace Ω] (d k : ℕ) where
  /-- **Query decision.** Choose no query or a pair $(i,a)$ specifying a
  previously observed state and an action. -/
  query : Ω → Grid d → FeatureSpace d → List (CallEvent d k) →
    Option (ℕ × Fin (k + 1))
  /-- **Execution decision.** Choose the action $a$ to execute at the current
  real state. -/
  play : Ω → Grid d → FeatureSpace d → List (CallEvent d k) → Fin (k + 1)
  /-- **Measurable query decisions.** For fixed inputs, the seeds producing
  any one query decision form a measurable set. -/
  query_measurable : ∀ s f h q, MeasurableSet {ω : Ω | query ω s f h = q}
  /-- **Measurable execution decisions.** For fixed inputs, the seeds
  producing any one execution action form a measurable set. -/
  play_measurable : ∀ s f h a, MeasurableSet {ω : Ω | play ω s f h = a}

/-- **Optimal undiscounted total cost.** From $s$, the optimal cost is the
infimum over infinite action sequences of $\sum_{t=0}^{\infty}c(s_t,a_t)$,
where $s_0=s$ and $s_{t+1}=T(s_t,a_t)$. In deterministic dynamics this is
the infimum of expected total cost over all policies. -/
noncomputable def optimalCost {d k : ℕ} (M : Instance d k) (s : Grid d) : ℝ≥0∞ :=
  ⨅ (a : ℕ → Fin (k + 1)), ∑' t : ℕ,
    (M.cost (Nat.rec (motive := fun _ => Grid d) s
      (fun j x => M.transition x (a j)) t) (a t) : ℝ≥0∞)

/-- **Expected cost of repeated local planning.** Starting at $s$ with seed
law $\mu$, give the planner $\beta$ optional query slots before each real
action. A query observes a transition without moving the real state or
incurring a real cost. An executed action moves the state and incurs its
cost. The seed and transcript persist across all calls. The cost is the
expectation of the supremum of the finite undiscounted cost sums, allowing
$+\infty$. -/
noncomputable def plannerCost {Ω : Type u} [MeasurableSpace Ω] {d k : ℕ}
    (μ : Measure Ω) (M : Instance d k) (P : LocalPlanner Ω d k)
    (β : ℕ) (s : Grid d) : ℝ≥0∞ :=
  let costThrough (ω : Ω) (T : ℕ) : ℝ≥0∞ :=
    let slot : List (CallEvent d k) → List (CallEvent d k) := fun h =>
      match P.query ω s (M.feature s) h with
      | none => .idle :: h
      | some (i, a) =>
        let x := match h[i]? with
          | some (.reply _ _ _ y _) => y
          | _ => s
        let y := M.transition x a
        .reply (some i) a (M.cost x a) y (M.feature y) :: h
    -- The real state, persistent transcript, and accumulated execution cost.
    let turn := fun (z : Grid d × List (CallEvent d k) × ℝ≥0∞) =>
      let h := Nat.rec (motive := fun _ => List (CallEvent d k))
        z.2.1 (fun _ hist => slot hist) β
      let a := P.play ω s (M.feature s) h
      let y := M.transition z.1 a
      let c := M.cost z.1 a
      let hist : List (CallEvent d k) := .reply none a c y (M.feature y) :: h
      (y, hist, z.2.2 + (c : ℝ≥0∞))
    let initial : Grid d × List (CallEvent d k) × ℝ≥0∞ := (s, [], 0)
    (Nat.rec (motive := fun _ => Grid d × List (CallEvent d k) × ℝ≥0∞)
      initial (fun _ z => turn z) T).2.2
  ∫⁻ ω, (⨆ T : ℕ, costThrough ω T) ∂μ

end WantedExt.ComputerScience.LinearValuePlanningLowerBoundWanted
