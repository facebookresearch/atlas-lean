/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Probability.ConditionalProbability
public import MathlibExt.Probability.Percolation.InfiniteClusterCount
public import MathlibExt.Probability.Percolation.Susceptibility

/-!
# Local navigation in a square-lattice percolation maze

The reference distance minimises over both borders of a logarithmic strip. The walker
starts at the origin and may travel outside the strip. Its observations are restricted
by a sup-norm radius, independently of the open graph's distances.

The model follows the setup of ATLAS page `af_ba7622d9f5a1e085c519dee0`.
-/

public section

open StatMech.Lattice
open scoped NNReal

namespace StatMech.Percolation.Maze

local notation "Ω" => ConfigSpace (Sym2 (Site 2))

/-- Configurations with a unique infinite open cluster containing both the origin and
`(d, 0)`, and with no infinite cluster of closed lattice bonds. -/
def mazeEvent (d : ℕ) : Set Ω :=
  {ω | infiniteClusters 2 ω = {cluster 2 ω (origin 2)} ∧
    ![(d : ℤ), 0] ∈ cluster 2 ω (origin 2) ∧ infiniteClusters 2 (fun e => !(ω e)) = ∅}

theorem mem_mazeEvent {ω : Ω} {d : ℕ} :
    ω ∈ mazeEvent d ↔ infiniteClusters 2 ω = {cluster 2 ω (origin 2)} ∧
      ![(d : ℤ), 0] ∈ cluster 2 ω (origin 2) ∧ infiniteClusters 2 (fun e => !(ω e)) = ∅ :=
  Iff.rfl

/-- Bernoulli bond measure of density `p` on the square lattice conditioned on `mazeEvent d`.
The measure is zero when the conditioning event has measure zero. -/
noncomputable def mazeLaw (d : ℕ) (p : ℝ≥0) (hp : p ≤ 1) : MeasureTheory.Measure Ω :=
  ProbabilityTheory.cond (bernoulliProductMeasure p hp) (mazeEvent d)

theorem mazeLaw_def (d : ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    mazeLaw d p hp = ProbabilityTheory.cond (bernoulliProductMeasure p hp) (mazeEvent d) := by
  rw [mazeLaw]

/-- Lattice sites in the closed strip from column `0` to column `d` with vertical
coordinate of absolute value at most `α log d / 2`. At `d = 0` we use `log 0 = 0`. -/
def strip (d : ℕ) (α : ℝ) : Set (Site 2) :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ d ∧ |(x 1 : ℝ)| ≤ α * Real.log d / 2}

@[simp] theorem mem_strip {x : Site 2} {d : ℕ} {α : ℝ} :
    x ∈ strip d α ↔ 0 ≤ x 0 ∧ x 0 ≤ d ∧ |(x 1 : ℝ)| ≤ α * Real.log d / 2 := Iff.rfl

/-- The part of the logarithmic strip in the union of all infinite open clusters. -/
def crossingRegion (d : ℕ) (α : ℝ) (ω : Ω) : Set (Site 2) :=
  strip d α ∩ ⋃₀ infiniteClusters 2 ω

theorem mem_crossingRegion {x : Site 2} {d : ℕ} {α : ℝ} {ω : Ω} :
    x ∈ crossingRegion d α ω ↔ x ∈ strip d α ∧ x ∈ ⋃₀ infiniteClusters 2 ω := Iff.rfl

theorem crossingRegion_of_mem_mazeEvent {d : ℕ} {ω : Ω} (h : ω ∈ mazeEvent d) (α : ℝ) :
    crossingRegion d α ω = strip d α ∩ cluster 2 ω (origin 2) := by
  rw [crossingRegion, h.1, Set.sUnion_singleton]

/-- The minimum number of open bonds needed to cross the region from column `0` to
column `d`, with arbitrary endpoints on those borders. The value is infinity if no
crossing exists, including when either border is empty. -/
noncomputable def crossingLength (d : ℕ) (α : ℝ) (ω : Ω) : ℕ∞ :=
  ⨅ (x : crossingRegion d α ω) (_ : x.val 0 = 0) (y : crossingRegion d α ω) (_ : y.val 0 = d),
    (openSubgraphInduce 2 ω (crossingRegion d α ω)).edist x y

theorem crossingLength_def (d : ℕ) (α : ℝ) (ω : Ω) :
    crossingLength d α ω =
      ⨅ (x : crossingRegion d α ω) (_ : x.val 0 = 0) (y : crossingRegion d α ω) (_ : y.val 0 = d),
        (openSubgraphInduce 2 ω (crossingRegion d α ω)).edist x y := by
  rw [crossingLength]

/-- The crossing length is finite exactly when two sites of the crossing region, one
on each border, are connected by an open path inside the region. -/
theorem crossingLength_lt_top_iff (d : ℕ) (α : ℝ) (ω : Ω) :
    crossingLength d α ω < ⊤ ↔
      ∃ x : crossingRegion d α ω, x.val 0 = 0 ∧ ∃ y : crossingRegion d α ω,
        y.val 0 = d ∧ ConnectedWithin 2 ω (crossingRegion d α ω) x y := by
  simp only [crossingLength, iInf_lt_iff, exists_prop]
  simp only [lt_top_iff_ne_top, SimpleGraph.edist_ne_top_iff_reachable, ConnectedWithin]

/-- The closed sup-norm ball of real radius `r` about a lattice site `u`. -/
def visionBall (u : Site 2) (r : ℝ) : Set (Site 2) :=
  {x | (supNorm (x - u) : ℝ) ≤ r}

@[simp] theorem mem_visionBall {u x : Site 2} {r : ℝ} :
    x ∈ visionBall u r ↔ (supNorm (x - u) : ℝ) ≤ r := Iff.rfl

/-- The open bonds visible at `u` with radius `r`. Both ends must lie in the vision ball;
all sites outside it are isolated in the view. -/
def view (r : ℝ) (ω : Ω) (u : Site 2) : SimpleGraph (Site 2) :=
  ((⊤ : (openSubgraph 2 ω).Subgraph).induce (visionBall u r)).spanningCoe

theorem view_adj {r : ℝ} {ω : Ω} {u x y : Site 2} :
    (view r ω u).Adj x y ↔ x ∈ visionBall u r ∧ y ∈ visionBall u r ∧ IsOpenEdge 2 ω x y :=
  Iff.rfl

/-- Agreement on lattice bonds inside the vision ball gives identical views, regardless
of the states of bonds leaving the ball or of non-lattice pairs. -/
theorem view_eq_of_agree {r : ℝ} {ω η : Ω} {u : Site 2}
    (h : ∀ x ∈ visionBall u r, ∀ y ∈ visionBall u r, (hypercubicLattice 2).Adj x y →
      ω s(x, y) = η s(x, y)) : view r ω u = view r η u := by
  ext x y
  simp only [view_adj, IsOpenEdge]
  exact and_congr_right fun hx => and_congr_right fun hy => and_congr_right fun hxy => by
    rw [h x hx y hy hxy]

/-- A deterministic walker with memory in `σ`. Its initial memory is fixed. At each step
it receives only its memory, current site and visible graph. It may halt or update its
memory and move to a neighbour in that graph. -/
structure Walker (σ : Type*) where
  /-- Memory before the first observation. -/
  initial : σ
  /-- Decision rule, with no bound on computation. -/
  choose : σ → (u : Site 2) → (G : SimpleGraph (Site 2)) → Option (σ × G.neighborSet u)

namespace Walker

variable {σ : Type*} (w : Walker σ) (r : ℝ) (ω : Ω)

/-- Memory and position after exactly `n` moves from the origin with vision radius `r`,
or `none` if the walker halted before making that many moves. -/
def run : ℕ → Option (σ × Site 2)
  | 0 => some (w.initial, origin 2)
  | n + 1 => (run n).bind fun p =>
      (w.choose p.1 p.2 (view r ω p.2)).map fun q => (q.1, q.2.val)

@[simp] theorem run_zero : w.run r ω 0 = some (w.initial, origin 2) := by rw [run]

theorem run_succ (n : ℕ) : w.run r ω (n + 1) = (w.run r ω n).bind fun p =>
    (w.choose p.1 p.2 (view r ω p.2)).map fun q => (q.1, q.2.val) := by rw [run]

/-- Each successful run of `n` moves ends at a site joined to the origin by an open
walk of length exactly `n`. -/
theorem exists_walk_of_run {n : ℕ} {a : σ} {u : Site 2} (h : w.run r ω n = some (a, u)) :
    ∃ p : (openSubgraph 2 ω).Walk (origin 2) u, p.length = n := by
  induction n generalizing a u with
  | zero =>
    rw [run_zero] at h
    cases h
    exact ⟨.nil, rfl⟩
  | succ n ih =>
    rw [run_succ, Option.bind_eq_some_iff] at h
    obtain ⟨⟨b, v⟩, hb, h⟩ := h
    obtain ⟨p, hp⟩ := ih hb
    obtain ⟨⟨c, z⟩, _, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    have hadj : (openSubgraph 2 ω).Adj v z.val := (view_adj.mp z.property).2.2
    exact ⟨p.concat hadj, by simp [hp]⟩

end Walker

end StatMech.Percolation.Maze
