/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.MotionPlanning.SamplingPlanners.Optimality

/-!
# Point-goal RRT* with the repaired radius

The Euclidean RRT* of Solovey, Janson, Schmerling, Frazzoli and Pavone, run in a free set
`F ⊆ [0, 1]^d` from a start `s`, with a steering limit `η > 0` and the repaired radius
`r(m) = γ (log m / m)^(1/(d+1))`; the neighbour search at a tree with `m` vertices uses
`min η (r m)`.

* `RepairedRRTStar.Setting` bundles the point-goal problem (a `PathProblem` on
  `EuclideanSpace ℝ (Fin d)`, `d ≥ 2`, with a measurable free set of positive volume in the
  closed unit cube), `η` and `γ`.
* `RepairedRRTStar.Tree` is a tree state: vertices are the insertion indices `0, …, size - 1`
  with positions and parent indices, the root `0`. Each accepted insertion is a new vertex,
  whatever its position. The cost `Tree.cost` of a vertex is the polygonal length
  (`polyLength`) of its tree path from the root.
* `RepairedRRTStar.Setting.Step` is one iteration for a sample `q`: a nearest vertex `u`,
  the steered point `w`, the collision test on `[u, w]`, the parent search seeded with `u`
  over the neighbours, and the rewiring of the neighbours through `w`. Nearest-vertex ties
  and the two scan orders are existential: the step is a relation, not a function.
* `RepairedRRTStar.Setting.IsRun` says that a tree is the output of `n` iterations on a
  sample stream, and `RepairedRRTStar.Setting.sampleLaw` is the law of independent uniform
  samples from `F` (the stream law of the free-set law `RegionProblem.freeLaw`).

The deterministic `rrtStar` of `SamplingPlanners` uses a rational cost oracle, no steering
limit and a rational radius schedule, so it cannot carry the Euclidean length or the
logarithmic radius; this file states the Euclidean run directly. No property of the run
(that it stays a tree, completeness, optimality) is proved here.

## References

* K. Solovey, L. Janson, E. Schmerling, E. Frazzoli and M. Pavone, *Revisiting the Asymptotic
  Optimality of RRT\**, ICRA 2020 (§II.A, Definition 1; §II.B, Algorithm 2 and Remark 1;
  §IV, equation (2); §IV.A, proof of Lemma 1).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Cslib.Planning.MotionPlanning.SamplingPlanners.RepairedRRTStar

/-- The repaired radius `r(m) = γ (log m / m)^(1/(d+1))`, with the natural logarithm. It is
`0` at `m = 1` (`repairedRadius_one`). -/
noncomputable def repairedRadius (d : ℕ) (γ : ℝ) (m : ℕ) : ℝ :=
  γ * (Real.log m / m) ^ ((1 : ℝ) / (d + 1))

/-- The repaired radius vanishes at a tree with one vertex. -/
@[simp] theorem repairedRadius_one (d : ℕ) (γ : ℝ) : repairedRadius d γ 1 = 0 := by
  have h : (1 : ℝ) / (d + 1) ≠ 0 := by positivity
  rw [repairedRadius, Nat.cast_one, Real.log_one, zero_div, Real.zero_rpow h, mul_zero]

/-- The setting of point-goal RRT* with the repaired radius: a point-goal problem in
`EuclideanSpace ℝ (Fin d)` with `d ≥ 2` whose free set `F` is measurable, has positive
Lebesgue measure and lies in the closed unit cube `[0, 1]^d`, a steering limit `η > 0`
and a radius coefficient `γ ≥ 0`. The start is `problem.qI` and the target `problem.qG`. -/
structure Setting (d : ℕ) where
  /-- The free set `F`, the start `s` and the target `t`, both in `F`. -/
  problem : PathProblem (EuclideanSpace ℝ (Fin d))
  /-- The dimension is at least two. -/
  two_le : 2 ≤ d
  /-- The free set is measurable. -/
  measurableSet_free : MeasurableSet problem.free
  /-- The free set has positive Lebesgue measure. -/
  volume_free_pos : 0 < volume problem.free
  /-- The free set lies in the closed unit cube. -/
  free_subset_cube : problem.free ⊆ WithLp.ofLp ⁻¹' Set.Icc (0 : Fin d → ℝ) 1
  /-- The steering limit. -/
  η : ℝ
  /-- The steering limit is positive. -/
  η_pos : 0 < η
  /-- The radius coefficient. -/
  γ : ℝ
  /-- The radius coefficient is nonnegative. -/
  γ_nonneg : 0 ≤ γ

namespace Setting

variable {d : ℕ}

/-- The search radius `ρ_m = min η (r m)` at a tree with `m` vertices. -/
noncomputable def searchRadius (S : Setting d) (m : ℕ) : ℝ :=
  min S.η (repairedRadius d S.γ m)

/-- The search radius is `0` at a tree with one vertex. -/
@[simp] theorem searchRadius_one (S : Setting d) : S.searchRadius 1 = 0 := by
  rw [searchRadius, repairedRadius_one, min_eq_right S.η_pos.le]

/-- The free set of the setting has finite volume, since it lies in the unit cube. -/
theorem volume_free_ne_top (S : Setting d) : volume S.problem.free ≠ ⊤ := by
  have hK : IsCompact ((WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ''
      Set.Icc 0 1) :=
    isCompact_Icc.image (PiLp.continuous_toLp 2 _)
  refine ne_top_of_le_ne_top hK.measure_lt_top.ne (measure_mono fun x hx => ?_)
  exact ⟨WithLp.ofLp x, S.free_subset_cube hx, WithLp.toLp_ofLp 2 x⟩

/-- The free-set law of the setting, Lebesgue measure on `F` normalized, is a probability
measure. -/
theorem isProbabilityMeasure_freeLaw (S : Setting d) :
    IsProbabilityMeasure S.problem.toRegion.freeLaw := by
  change IsProbabilityMeasure (ProbabilityTheory.cond volume S.problem.free)
  exact ProbabilityTheory.cond_isProbabilityMeasure_of_finite S.volume_free_pos.ne'
    S.volume_free_ne_top

/-- The law of the sample stream: independent samples, each uniform on the free set
(the stream law of `RegionProblem.freeLaw`). -/
noncomputable def sampleLaw (S : Setting d) : Measure (ℕ → EuclideanSpace ℝ (Fin d)) :=
  @streamLaw _ _ S.problem.toRegion.freeLaw S.isProbabilityMeasure_freeLaw

end Setting

/-- A tree state: the vertices are the indices `0, …, size - 1`, in order of insertion, with
the root `0`; `pos v` is the position of vertex `v` and `parent v` its parent. Values at the
root's parent and at indices `≥ size` are not used. -/
structure Tree (E : Type*) where
  /-- The number of vertices. -/
  size : ℕ
  /-- The position of each vertex. -/
  pos : ℕ → E
  /-- The parent of each non-root vertex. -/
  parent : ℕ → ℕ

namespace Tree

variable {E : Type*}

/-- The tree with the root alone, at `s`. -/
def root (s : E) : Tree E :=
  ⟨1, fun _ => s, fun _ => 0⟩

/-- The parent chain of `v`, from `v` up to the root `0`, following at most `k` parent
links (fuel). -/
def chain (T : Tree E) : ℕ → ℕ → List ℕ
  | 0, v => [v]
  | k + 1, v => if v = 0 then [0] else v :: T.chain k (T.parent v)

/-- The positions on the tree path from the root to `v`. The parent chain follows at most
`size` links; in a tree rooted at `0` with `size` vertices every path from the root has
fewer edges, so this is the whole tree path. -/
def pathTo (T : Tree E) (v : ℕ) : List E :=
  ((T.chain T.size v).map T.pos).reverse

/-- The cost `C(v)`: the sum of the edge lengths on the tree path from the root to `v`, the
polygonal length of `pathTo`. -/
noncomputable def cost [PseudoEMetricSpace E] (T : Tree E) (v : ℕ) : ℝ≥0∞ :=
  polyLength (T.pathTo v)

/-- The neighbour set `A` of a point `w` at radius `ρ`: the vertices of `T` at distance at
most `ρ` from `w`, and none at radius `ρ ≤ 0`. -/
def IsNeighbour [PseudoMetricSpace E] (T : Tree E) (ρ : ℝ) (w : E) (v : ℕ) : Prop :=
  v < T.size ∧ 0 < ρ ∧ dist (T.pos v) w ≤ ρ

/-- Insert a new vertex `T.size` at `w` with parent `p`. -/
def insert (T : Tree E) (w : E) (p : ℕ) : Tree E :=
  ⟨T.size + 1, Function.update T.pos T.size w, Function.update T.parent T.size p⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
/-- The parent search for a new point `w` in a free set `F`: start from the candidate `u`
and scan `scan` in order, replacing the candidate `c` by `v` only when `[v, w] ⊆ F` and
`C(v) + ‖v - w‖ < C(c) + ‖c - w‖`, the costs taken in `T`. -/
noncomputable def chooseParent (T : Tree E) (F : Set E) (w : E) (u : ℕ) (scan : List ℕ) : ℕ :=
  scan.foldl (fun c v =>
    if segment ℝ (T.pos v) w ⊆ F ∧
        T.cost v + edist (T.pos v) w < T.cost c + edist (T.pos c) w then v else c) u

open Classical in
/-- One rewiring visit of `v` through the vertex `x`: when `[x, v] ⊆ F` and
`C(x) + ‖x - v‖ < C(v)`, with the costs of the current tree, `x` becomes the parent of `v`
and the old incoming edge of `v` is removed; otherwise the tree is unchanged. -/
noncomputable def rewireOne (F : Set E) (x : ℕ) (T : Tree E) (v : ℕ) : Tree E :=
  if segment ℝ (T.pos x) (T.pos v) ⊆ F ∧ T.cost x + edist (T.pos x) (T.pos v) < T.cost v then
    { T with parent := Function.update T.parent v x }
  else T

/-- The rewiring of the vertices of `scan`, visited in order, through `x`; each comparison
uses the tree left by the previous visits. -/
noncomputable def rewire (F : Set E) (x : ℕ) (T : Tree E) (scan : List ℕ) : Tree E :=
  scan.foldl (rewireOne F x) T

end Tree

/-- Steering from `u` towards `q` with limit `η`: `q` itself when `‖q - u‖ ≤ η`, otherwise
the point of the segment `[u, q]` at distance `η` from `u`. -/
noncomputable def steer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (η : ℝ)
    (u q : E) : E :=
  if dist u q ≤ η then q else u + (η / dist u q) • (q - u)

namespace Setting

variable {d : ℕ}

/-- One iteration of point-goal RRT\* with the repaired radius. With the sample `q`, the
tree `T` with `m = T.size` vertices may become `T'` when, for some nearest vertex `u` of
`q` and the steered point `w = steer η (pos u) q`, either `[u, w]` fails the collision
test `[u, w] ⊆ F` and `T' = T`, or it passes and `T'` is obtained by

1. inserting the new vertex `m` at `w`, its parent found by `Tree.chooseParent` seeded
   with `u` and scanning, in some order without repetition, the neighbour set `A` of the
   old vertices within `ρ_m = min η (r m)` of `w` (empty when `ρ_m = 0`), and then
2. visiting the vertices of `A` again, in some order without repetition, and rewiring each
   through the new vertex by `Tree.rewireOne`, with the current costs.

Nearest-vertex ties and both scan orders are left to the run.

Source: K. Solovey, L. Janson, E. Schmerling, E. Frazzoli and M. Pavone, *Revisiting the
Asymptotic Optimality of RRT\**, ICRA 2020 (§II.B, Algorithm 2 and Remark 1; §IV,
equation (2); §IV.A, proof of Lemma 1). -/
def Step (S : Setting d) (q : EuclideanSpace ℝ (Fin d))
    (T T' : Tree (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ u < T.size, (∀ v < T.size, dist (T.pos u) q ≤ dist (T.pos v) q) ∧
    ((¬ segment ℝ (T.pos u) (steer S.η (T.pos u) q) ⊆ S.problem.free ∧ T' = T) ∨
      (segment ℝ (T.pos u) (steer S.η (T.pos u) q) ⊆ S.problem.free ∧
        ∃ scan₁ scan₂ : List ℕ, scan₁.Nodup ∧ scan₂.Nodup ∧
          (∀ v, v ∈ scan₁ ↔
            T.IsNeighbour (S.searchRadius T.size) (steer S.η (T.pos u) q) v) ∧
          (∀ v, v ∈ scan₂ ↔
            T.IsNeighbour (S.searchRadius T.size) (steer S.η (T.pos u) q) v) ∧
          T' = (T.insert (steer S.η (T.pos u) q)
              (T.chooseParent S.problem.free (steer S.η (T.pos u) q) u scan₁)).rewire
            S.problem.free T.size scan₂))

/-- **Point-goal RRT\* with the repaired radius.** The tree `T` is an output of `n`
iterations on the sample stream `ω`: starting from the root `s = problem.qI` alone,
iteration `i < n` takes the sample `ω i` (`Setting.Step`). Under `Setting.sampleLaw` the
samples are independent and uniform on the free set.

Source: K. Solovey, L. Janson, E. Schmerling, E. Frazzoli and M. Pavone, *Revisiting the
Asymptotic Optimality of RRT\**, ICRA 2020 (§II.A, Definition 1; §II.B, Algorithm 2 and
Remark 1; §IV, equation (2)). -/
def IsRun (S : Setting d) (ω : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (T : Tree (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ Ts : ℕ → Tree (EuclideanSpace ℝ (Fin d)), Ts 0 = Tree.root S.problem.qI ∧
    (∀ i < n, S.Step (ω i) (Ts i) (Ts (i + 1))) ∧ Ts n = T

end Setting

end Cslib.Planning.MotionPlanning.SamplingPlanners.RepairedRRTStar
