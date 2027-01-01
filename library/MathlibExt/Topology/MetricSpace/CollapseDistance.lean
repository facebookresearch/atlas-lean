/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Sets.Closeds
import Mathlib.Tactic

/-! # The metric obtained by collapsing one closed set -/
noncomputable section
open Function Metric TopologicalSpace Set
namespace MetricCollapse
variable {X : Type*} [MetricSpace X] (A : Closeds X)

public inductive Space (A : Closeds X) where
  | vertex
  | exterior (x : X) (hx : x ∉ A)

public def project (x : X) : Space A := by
  classical
  exact if h : x ∈ A then .vertex else .exterior x h

public theorem project_mem {x : X} (h : x ∈ A) : project A x = .vertex := by
  simp [project, h]

public theorem project_notMem {x : X} (h : x ∉ A) : project A x = .exterior x h := by
  simp [project, h]

public theorem project_eq (x y : X) : project A x = project A y ↔ x = y ∨ x ∈ A ∧ y ∈ A := by
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [project, hx, hy] <;> aesop

private def cut (x y : X) := min (dist x y) (infDist x A + infDist y A)

private lemma cut_comm (x y : X) : cut A x y = cut A y x := by rw [cut, cut, dist_comm, add_comm]

private lemma cut_mem {x : X} (hx : x ∈ A) (y : X) : cut A x y = infDist y A := by
  simp only [cut, infDist_zero_of_mem hx, zero_add]
  apply min_eq_right; rw [dist_comm]; exact infDist_le_dist_of_mem hx

private lemma cut_triangle (x y z : X) : cut A x z ≤ cut A x y + cut A y z := by
  unfold cut
  have dx : infDist x A ≤ infDist y A + dist x y := infDist_le_infDist_add_dist
  have dz : infDist z A ≤ infDist y A + dist y z := by
    rw [dist_comm]; exact infDist_le_infDist_add_dist
  have hy := infDist_nonneg (x := y) (s := (A : Set X))
  rcases le_total (dist x y) (infDist x A + infDist y A) with h | h <;>
    rcases le_total (dist y z) (infDist y A + infDist z A) with h' | h' <;>
    simp only [min_eq_left h, min_eq_right h, min_eq_left h', min_eq_right h'] <;>
    first
    | exact (min_le_left ..).trans (dist_triangle ..)
    | apply (min_le_right ..).trans; linarith

variable [Nonempty A]
private def rep : Space A → X
  | .vertex => (Classical.choice (inferInstance : Nonempty A)).val
  | .exterior x _ => x

private lemma rep_mem : rep A .vertex ∈ A :=
  (Classical.choice (inferInstance : Nonempty A)).property

private lemma project_rep (p : Space A) : project A (rep A p) = p := by
  cases p with
  | vertex => exact project_mem A (rep_mem A)
  | exterior x h => exact project_notMem A h

public theorem project_surjective : Surjective (project A) := fun p ↦ ⟨rep A p, project_rep A p⟩

@[no_expose]
public instance instMetricSpace : MetricSpace (Space A) := by
  let d (p q : Space A) := cut A (rep A p) (rep A q)
  exact {
    dist := d
    dist_self p := by simp [d, cut, add_nonneg infDist_nonneg infDist_nonneg]
    dist_comm p q := cut_comm A _ _
    dist_triangle p q r := cut_triangle A _ _ _
    eq_of_dist_eq_zero {p q} h := by
      change min (dist (rep A p) (rep A q)) (_ + _) = 0 at h
      rw [← project_rep A p, ← project_rep A q, project_eq]
      rcases le_total (dist (rep A p) (rep A q))
        (infDist (rep A p) A + infDist (rep A q) A) with e | e
      · exact Or.inl (dist_eq_zero.mp ((min_eq_left e).symm.trans h))
      · rw [min_eq_right e] at h
        have a := infDist_nonneg (s := (A : Set X)) (x := rep A p)
        have b := infDist_nonneg (s := (A : Set X)) (x := rep A q)
        have ne : (A : Set X).Nonempty := Set.nonempty_coe_sort.mp inferInstance
        have mem (v : X) (hv : infDist v A ≤ 0) : v ∈ A := by
          by_contra hn; exact not_lt_of_ge hv ((A.isClosed.notMem_iff_infDist_pos ne).mp hn)
        exact Or.inr ⟨mem _ (by linarith), mem _ (by linarith)⟩ }

private lemma repl (x y : X) : cut A (rep A (project A x)) y = cut A x y := by
  by_cases hx : x ∈ A
  · rw [project_mem A hx, cut_mem A (rep_mem A), cut_mem A hx]
  · rw [project_notMem A hx]; rfl

/-- **The distance formula for collapsing a closed set.**
For a nonempty closed set in a metric space, the distance between two projected points
is the smaller of their original distance and the sum of their distances to the set.

Source: Derived here for the one-set collapse in O. Viro, O. Ivanov, N. Netsvetaev and
V. Kharlamov, *Elementary Topology: Problem Textbook*, English author edition, §22′2,
p. 117 ([PDF](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf)). -/
public theorem dist_project (x y : X) : dist (project A x) (project A y) =
    min (dist x y) (infDist x A + infDist y A) := by
  change cut A (rep A (project A x)) (rep A (project A y)) = cut A x y
  rw [repl, cut_comm, repl, cut_comm]

/-- **Distance to the collapsed point.**
Let $A$ be a nonempty closed subset of a metric space $X$, and let $X/A$ be $X$ with $A$ collapsed
to one point, with distance $d_A([x],[y]) = \min\{d(x,y),\ d(x,A)+d(y,A)\}$.
For every $x \in X$, the distance in $X/A$ from $[x]$ to the point $[A]$ obtained by collapsing
$A$ equals $d(x,A)$, the infimum distance from $x$ to $A$.

Source: Derived here for the one-set collapse in O. Viro, O. Ivanov, N. Netsvetaev and
V. Kharlamov, *Elementary Topology: Problem Textbook*, English author edition, §22′2,
p. 117 ([PDF](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf)). -/
public theorem dist_vertex (x : X) : dist (project A x) (.vertex : Space A) = infDist x A := by
  change cut A (rep A (project A x)) (rep A .vertex) = _
  rw [repl, cut_comm, cut_mem A (rep_mem A)]

public theorem project_lipschitz : LipschitzWith 1 (project A) := by
  apply LipschitzWith.of_dist_le_mul; intro x y; simp [dist_project]

end MetricCollapse
end
