/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Centre
public import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.Linarith

/-! # Vertex metrics from step relations -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal

open SimpleGraph

variable {X Y : Type*}

/-- Metric from the distance in a preconnected graph. -/
@[expose, instance_reducible] public noncomputable def pathMetric (Q : SimpleGraph X)
    (h : Q.Preconnected) : MetricSpace X where
  dist x y := Q.dist x y
  dist_self x := by simp
  dist_comm x y := by rw [SimpleGraph.dist_comm]
  dist_triangle x y z := by exact_mod_cast (h x y).dist_triangle_left z
  eq_of_dist_eq_zero := by
    intro x y he
    exact (h x y).dist_eq_zero_iff.mp (by exact_mod_cast he)

private theorem cut_aux (Q : SimpleGraph X) (h : Q.Preconnected) (x y : X)
    (n : ℕ) (hn : n ≤ Q.dist x y) : ∃ z, Q.dist x z = n ∧ Q.dist x z + Q.dist z y = Q.dist x y := by
  induction n generalizing x with
  | zero => exact ⟨x, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := (h x y).exists_walk_length_eq_dist
    cases w with
    | nil => simp at hn
    | @cons x' z y' e t =>
      rw [SimpleGraph.Walk.length_cons] at hw
      have hz : Q.dist x z = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr e
      have hzy := SimpleGraph.dist_le t
      have ht := (h x z).dist_triangle_left y
      obtain ⟨p, hp, he⟩ := ih z (by omega)
      have H := (h x z).dist_triangle_left p
      have K := (h x p).dist_triangle_left y
      exact ⟨p, by omega, by omega⟩

/-- The integer cut property for the path metric of a preconnected graph. -/
public theorem pathMetric_vertex (Q : SimpleGraph X) (h : Q.Preconnected) :
    @VertexMetric X (pathMetric Q h).toPseudoMetricSpace := by
  let _ := pathMetric Q h
  refine ⟨fun x y => ⟨Q.dist x y, rfl⟩, fun x y n hn => ?_⟩
  change (n : ℝ) ≤ (Q.dist x y : ℝ) at hn
  obtain ⟨z, hz, he⟩ := cut_aux Q h x y n (by exact_mod_cast hn)
  exact ⟨z, congrArg Nat.cast hz, by
    change (Q.dist x z : ℝ) + Q.dist z y = Q.dist x y
    exact_mod_cast he⟩

/-- Unit-step induction along an integral shortest path. -/
public theorem VertexMetric.propagate [MetricSpace X] (v : VertexMetric X) (P : X → Prop)
    (x y : X) (hx : P x) (step : ∀ p q : X, dist p q ≤ 1 → P p → P q) : P y := by
  obtain ⟨n, hn⟩ := v.integer x y
  induction n generalizing y with
  | zero => rw [Nat.cast_zero, dist_eq_zero] at hn; rwa [← hn]
  | succ n ih =>
    obtain ⟨z, hz, he⟩ := v.cut x y n (by rw [hn]; exact_mod_cast Nat.le_succ n)
    rw [Nat.cast_succ] at hn
    exact step z y (by linarith) (ih z hz)

/-- For a vertex metric, an upper bound `C` on images of unit steps gives a bound of `C` times
the original distance. -/
public theorem VertexMetric.bound [MetricSpace X] [PseudoMetricSpace Y]
    (v : VertexMetric X) {f : X → Y} {C : ℝ}
    (step : ∀ x y : X, dist x y = 1 → dist (f x) (f y) ≤ C) (x y : X) :
    dist (f x) (f y) ≤ dist x y * C := by
  obtain ⟨n, hn⟩ := v.integer x y
  induction n generalizing y with
  | zero => rw [Nat.cast_zero, dist_eq_zero] at hn; subst y; simp
  | succ n ih =>
    obtain ⟨z, hz, he⟩ := v.cut x y n (by rw [hn]; exact_mod_cast Nat.le_succ n)
    rw [Nat.cast_succ] at hn
    have h₁ : dist z y = 1 := by linarith
    rw [← he, h₁, add_mul, one_mul]
    exact (dist_triangle _ _ _).trans (add_le_add (ih z hz) (step _ _ h₁))

/-- For a vertex metric, a real function increasing by at most one on unit steps increases by
at most the distance between any two points. -/
public theorem VertexMetric.real_bound [MetricSpace X] (v : VertexMetric X) {f : X → ℝ}
    (step : ∀ x y : X, dist x y = 1 → f y ≤ f x + 1) (x y : X) : f y ≤ f x + dist x y := by
  obtain ⟨n, hn⟩ := v.integer x y
  induction n generalizing y with
  | zero => rw [Nat.cast_zero, dist_eq_zero] at hn; subst y; simp
  | succ n ih =>
    obtain ⟨z, hz, he⟩ := v.cut x y n (by rw [hn]; exact_mod_cast Nat.le_succ n)
    rw [Nat.cast_succ] at hn
    linarith [ih z hz, step z y (by linarith)]

/-- For a vertex metric, finiteness of all closed unit balls implies finiteness of all closed
balls. -/
public theorem VertexMetric.finite_balls [MetricSpace X] (v : VertexMetric X)
    (h : ∀ x : X, {y | dist x y ≤ 1}.Finite) (x : X) (r : ℝ) : {y | dist x y ≤ r}.Finite := by
  have H (n : ℕ) : {y | dist x y ≤ n}.Finite := by
    induction n with
    | zero => simp
    | succ n ih =>
      apply (ih.biUnion (fun p _ => h p)).subset
      intro y hy
      change dist x y ≤ ((n+1 : ℕ) : ℝ) at hy
      rw [Nat.cast_succ] at hy
      by_cases he : dist x y ≤ n
      · exact Set.mem_biUnion he (show dist y y ≤ 1 by simp)
      obtain ⟨z, hz, he'⟩ := v.cut x y n (le_of_not_ge he)
      exact Set.mem_biUnion (show z ∈ {p | dist x p ≤ n} from hz.le)
        (show dist z y ≤ 1 by linarith)
  apply (H ⌈r⌉₊).subset
  intro y hy
  exact (show dist x y ≤ r from hy).trans (Nat.le_ceil r)

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal
