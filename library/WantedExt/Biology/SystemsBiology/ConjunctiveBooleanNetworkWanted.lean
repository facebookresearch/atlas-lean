/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.FinRange
public import MathlibExt.Computability.Complexity

/-!
# Observability of conjunctive Boolean networks

The dependency graph is given by its sets of incoming state neighbours. The roadmap
requires these sets to be nonempty even after removing control inputs.
-/

@[expose] public section

namespace WantedExt.Biology.ConjunctiveBooleanNetwork

open MetaMathlibExt.ComplexityTheory (IsPolyTime)

variable {n : ℕ}

/-- In one synchronous step, a vertex takes the conjunction of its incoming state bits. -/
def step (incoming : Fin n → Finset (Fin n)) (x : Fin n → Bool) (i : Fin n) : Bool :=
  decide (∀ j ∈ incoming i, x j = true)

/-- Each vertex also takes the conjunction with the control bits wired to it. -/
def controlledStep {m : ℕ} (incoming : Fin n → Finset (Fin n))
    (inputs : Fin n → Finset (Fin m)) (u : Fin m → Bool) (x : Fin n → Bool) (i : Fin n) : Bool :=
  step incoming x i && decide (∀ j ∈ inputs i, u j = true)

/-- The readings at the specified sensors and times distinguish all initial states. -/
def ObservableAt (f : (Fin n → Bool) → Fin n → Bool) (sensors : Finset (Fin n))
    (times : Set ℕ) : Prop :=
  ∀ x y, (∀ k ∈ times, ∀ i ∈ sensors, f^[k] x i = f^[k] y i) → x = y

/-- Every unmeasured vertex is copied by a different vertex, and each directed simple cycle
of unmeasured vertices has a vertex copied outside the cycle. A loop counts as a cycle. -/
def CopyConditions (incoming : Fin n → Finset (Fin n)) (sensors : Finset (Fin n)) : Prop :=
  (∀ i ∉ sensors, ∃ j, j ≠ i ∧ incoming j = {i}) ∧
  ∀ (a : Fin n) (tail : List (Fin n)),
    (a :: tail).Nodup → (a :: tail ++ [a]).IsChain (fun i j => i ∈ incoming j) →
    (∀ i ∈ a :: tail, i ∉ sensors) → ∃ i ∈ a :: tail, ∃ j ∉ a :: tail, incoming j = {i}

/-- A partition into paths, each ending in a sensor. Every nonterminal vertex is unmeasured
and is the only incoming neighbour of its successor. A sensor can form a path by itself. -/
def HasObservedPaths (incoming : Fin n → Finset (Fin n)) (sensors : Finset (Fin n)) : Prop :=
  ∃ paths : List (List (Fin n)), paths.flatten.Perm (List.finRange n) ∧
    ∀ p ∈ paths, (∃ l, ∃ s ∈ sensors, p = l ++ [s]) ∧
      p.IsChain (fun i j => i ∉ sensors ∧ incoming j = {i})

/-- The membership bits of a vertex set in increasing vertex order. -/
def mask (s : Finset (Fin n)) : List Bool := List.ofFn fun i : Fin n => decide (i ∈ s)

/-- **Graph characterization and minimal observability of conjunctive Boolean networks.**
For a finite (possibly empty) synchronous AND network with at least one state predecessor
per vertex and any sensor set, the infinite sequence of readings starting at time zero
determines the initial state exactly when both copy conditions hold: each unmeasured vertex is the
sole predecessor of another vertex, and each entirely unmeasured directed cycle has a
vertex that is the sole predecessor of a vertex outside it. Equivalently, the vertices
partition into paths of copies with just their last vertex measured.

One polynomial-time algorithm, given the incoming adjacency matrix (one row per target)
and the sensor mask, returns the mask of a disjoint set of additional sensors of least
cardinality making the network observable. Lists of bits and their pairs use the canonical
bitstring encodings. With any extra control wiring, fixing every control to one gives the
same update and hence the same observability on each inclusive interval from zero to $N$.
The graph tests and sensor algorithm thus use the network with those inputs removed.

Source: The ATLAS roadmap credits the result to [E. Weiss and M. Margaliot, *A Polynomial-Time
Algorithm for Solving the Minimal Observability Problem in Conjunctive Boolean Networks*
(IEEE Transactions on Automatic Control 64, 2019, pp. 2727–2736)][weiss2019observability]
(not read; unverified), citing the [2017 preprint (Definitions 1–3, Theorem 1, Proposition 1,
Corollary 1 and Theorem 2)][weiss2017observability] (not read; unverified). -/
public theorem_wanted graph_characterization_and_minimal_observability :
    ∃ algorithm : List (List Bool) × List Bool → List Bool, IsPolyTime algorithm ∧
      ∀ (n : ℕ) (incoming : Fin n → Finset (Fin n)) (sensors : Finset (Fin n)),
        (∀ i, (incoming i).Nonempty) →
        (ObservableAt (step incoming) sensors Set.univ ↔ CopyConditions incoming sensors) ∧
        (ObservableAt (step incoming) sensors Set.univ ↔ HasObservedPaths incoming sensors) ∧
        (∃ extra : Finset (Fin n),
          algorithm (List.ofFn (fun i => mask (incoming i)), mask sensors) = mask extra ∧
          Disjoint extra sensors ∧ ObservableAt (step incoming) (sensors ∪ extra) Set.univ ∧
          ∀ other : Finset (Fin n), Disjoint other sensors →
            ObservableAt (step incoming) (sensors ∪ other) Set.univ → extra.card ≤ other.card) ∧
        ∀ (m : ℕ) (inputs : Fin n → Finset (Fin m)),
          controlledStep incoming inputs (fun _ => true) = step incoming ∧
          ∀ N : ℕ,
            ObservableAt (controlledStep incoming inputs (fun _ => true)) sensors (Set.Iic N) ↔
              ObservableAt (step incoming) sensors (Set.Iic N)

-- No vertex needs a sensor in dimension zero. A singleton sensor needs no copy edge.
example : HasObservedPaths (n := 0) (fun _ => ∅) ∅ := ⟨[], List.Perm.refl _, by simp⟩

example : HasObservedPaths (fun _ : Fin 1 => {0}) {0} := by
  refine ⟨[[0]], List.Perm.refl _, ?_⟩
  intro p hp
  obtain rfl : p = [0] := by simpa using hp
  exact ⟨⟨[], 0, by simp, rfl⟩, by simp⟩

-- Dropping that sensor loses the initial bit, even over unbounded time.
example : ¬ ObservableAt (step (fun _ : Fin 1 => {0})) ∅ Set.univ := by
  intro h
  have heq := h (fun _ => true) (fun _ => false) (by simp)
  exact (by decide : true ≠ false) (congrFun heq 0)

-- Sensor bits are indexed by vertex, not by the order of insertion.
example : mask ({2, 0} : Finset (Fin 3)) = [true, false, true] := by decide

-- A closed unmeasured two-cycle has two distinct copy edges but no exit.
example : ¬ CopyConditions (fun i : Fin 2 => if i = 0 then {1} else {0}) ∅ := by
  intro h
  obtain ⟨_, _, j, hj, _⟩ := h.2 0 [1] (by decide) (by decide) (by simp)
  have hall : ∀ k : Fin 2, k ∈ [0, 1] := by decide
  exact hj (hall j)

-- With two state predecessors, a zero masks the other bit, even under all-one control.
example : controlledStep (fun _ : Fin 2 => {0, 1}) (fun _ => ({0} : Finset (Fin 1)))
    (fun _ => true) (fun i => decide (i = 0)) 1 = false := by decide

-- A single sensor sees itself at time zero and its sole predecessor one step later.
example : ObservableAt (step (fun _ : Fin 2 => {0})) {1} (Set.Iic 1) := by
  intro x y h
  funext i
  have hi : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
  rcases hi with rfl | rfl
  · simpa [step] using h 1 (by simp) 1 (by simp)
  · exact h 0 (by simp) 1 (by simp)

end WantedExt.Biology.ConjunctiveBooleanNetwork
