/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.GeometricSpanner
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.NormNum

/-!
# Geometric spanner tests

Three points on the real line test the diagonal, exact stretch one without a direct edge, and
stretch three when the middle and right points must detour through the left point. A graph with
no edges tests unreachable pairs. The empty vertex set isolates the requirement `1 ≤ t`.
-/

namespace Cslib.Algorithms.Lean.Geometry

open scoped ENNReal NNReal

private abbrev Line := EuclideanSpace ℝ (Fin 1)

private def site (a : ℝ) : Line := WithLp.toLp 2 (fun _ => a)

private noncomputable def sites : Finset Line := by
  classical
  exact {site 0, site 1, site 2}

private abbrev Vertex := {x // x ∈ sites}

private noncomputable def v0 : Vertex := ⟨site 0, by simp [sites]⟩
private noncomputable def v1 : Vertex := ⟨site 1, by simp [sites]⟩
private noncomputable def v2 : Vertex := ⟨site 2, by simp [sites]⟩

private lemma edist_site (a b : ℝ) : edist (site a) (site b) = ENNReal.ofReal |a - b| := by
  rw [edist_dist, EuclideanSpace.dist_eq, Fin.sum_univ_one]
  change ENNReal.ofReal (Real.sqrt (dist a b ^ 2)) = _
  rw [Real.sqrt_sq dist_nonneg, Real.dist_eq]

private lemma edist_v0_v1 : edist v0.val v1.val = 1 := by
  change edist (site 0) (site 1) = 1
  rw [edist_site]
  norm_num

private lemma edist_v1_v2 : edist v1.val v2.val = 1 := by
  change edist (site 1) (site 2) = 1
  rw [edist_site]
  norm_num

private lemma edist_v0_v2 : edist v0.val v2.val = 2 := by
  change edist (site 0) (site 2) = 2
  rw [edist_site]
  norm_num

private lemma edist_v1_v0 : edist v1.val v0.val = 1 := (edist_comm ..).trans edist_v0_v1
private lemma edist_v2_v1 : edist v2.val v1.val = 1 := (edist_comm ..).trans edist_v1_v2
private lemma edist_v2_v0 : edist v2.val v0.val = 2 := (edist_comm ..).trans edist_v0_v2

private lemma v0_ne_v1 : v0 ≠ v1 := by
  intro h
  simpa [h] using edist_v0_v1

private lemma v0_ne_v2 : v0 ≠ v2 := by
  intro h
  simpa [h] using edist_v0_v2

private lemma v1_ne_v2 : v1 ≠ v2 := by
  intro h
  simpa [h] using edist_v1_v2

private lemma eq_v0_or_v1_or_v2 (x : Vertex) : x = v0 ∨ x = v1 ∨ x = v2 := by
  have hx : x.val = v0.val ∨ x.val = v1.val ∨ x.val = v2.val := by
    simpa only [sites, Finset.mem_insert, Finset.mem_singleton, v0, v1, v2] using x.property
  simpa only [Subtype.val_inj] using hx

private def star (m : Vertex) : SimpleGraph Vertex where
  Adj x y := x ≠ y ∧ (x = m ∨ y = m)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private noncomputable abbrev walkLength {G : SimpleGraph Vertex} {x y : Vertex}
    (p : G.Walk x y) : ℝ≥0∞ :=
  (p.darts.map fun e => edist e.fst.val e.snd.val).sum

private lemma exists_walk_star (m x y : Vertex) (hxy : x ≠ y) :
    ∃ p : (star m).Walk x y, walkLength p = edist x.val m.val + edist m.val y.val := by
  by_cases hx : x = m
  · subst x
    have e : (star m).Adj m y := ⟨hxy, Or.inl rfl⟩
    exact ⟨e.toWalk, by simp [walkLength]⟩
  by_cases hy : y = m
  · subst y
    have e : (star m).Adj x m := ⟨hxy, Or.inr rfl⟩
    exact ⟨e.toWalk, by simp [walkLength]⟩
  have e₁ : (star m).Adj x m := ⟨hx, Or.inr rfl⟩
  have e₂ : (star m).Adj m y := ⟨Ne.symm hy, Or.inl rfl⟩
  exact ⟨.cons e₁ (.cons e₂ .nil), by simp [walkLength]⟩

-- The empty walk has length zero, including in the graph with no edges.
example : walkLength (SimpleGraph.Walk.nil : (⊥ : SimpleGraph Vertex).Walk v0 v0) = 0 := by
  simp [walkLength]

-- The endpoints of the line have no direct edge, but two unit edges span distance two.
example : ¬(star v1).Adj v0 v2 := fun h => h.2.elim v0_ne_v1 v1_ne_v2.symm

example : ∃ p : (star v1).Walk v0 v2, walkLength p = 2 := by
  obtain ⟨p, hp⟩ := exists_walk_star v1 v0 v2 v0_ne_v2
  exact ⟨p, by rw [hp, edist_v0_v1, edist_v1_v2]; norm_num⟩

-- With center zero, the route from one to two has length three but direct distance one.
example : ∃ p : (star v0).Walk v1 v2, walkLength p = 3 := by
  obtain ⟨p, hp⟩ := exists_walk_star v0 v1 v2 v1_ne_v2
  exact ⟨p, by rw [hp, edist_v1_v0, edist_v0_v2]; norm_num⟩

private lemma detour_length_ge_three (p : (star v0).Walk v1 v2) : 3 ≤ walkLength p := by
  obtain ⟨m, e, q, rfl⟩ := p.exists_eq_cons_of_ne v1_ne_v2
  have hm : m = v0 := e.2.resolve_left v0_ne_v1.symm
  subst m
  -- After the mandatory length-one first edge, the first entry into v2 costs two.
  obtain ⟨dart, hm, -, hsnd⟩ := q.exists_boundary_dart {v2}ᶜ v0_ne_v2 (by simp)
  have hv : dart.snd = v2 := by simpa using hsnd
  have hd : dart.fst = v0 := dart.adj.2.resolve_right (hv ▸ v0_ne_v2.symm)
  have hmem : (2 : ℝ≥0∞) ∈ q.darts.map (fun e => edist e.fst.val e.snd.val) :=
    List.mem_map.mpr ⟨dart, hm, by rw [hd, hv, edist_v0_v2]⟩
  have hq : (2 : ℝ≥0∞) ≤ walkLength q := List.le_sum_of_mem hmem
  calc
    (3 : ℝ≥0∞) = 1 + 2 := by norm_num
    _ ≤ 1 + walkLength q := add_le_add_right hq _
    _ = _ := by simp [walkLength, edist_v1_v0]

private lemma not_reachable_bot : ¬(⊥ : SimpleGraph Vertex).Reachable v0 v2 :=
  fun h => v0_ne_v2 (SimpleGraph.reachable_bot.mp h)

-- Clients use the public criterion; none reduces the spanner predicate.
private lemma isGeometricSpanner_star (m : Vertex) (t : ℝ≥0) (ht : 1 ≤ t)
    (h : ∀ x y : Vertex, x ≠ y →
      edist x.val m.val + edist m.val y.val ≤ (t : ℝ≥0∞) * edist x.val y.val) :
    IsGeometricSpanner (star m) t := by
  refine isGeometricSpanner_iff_exists_walk.mpr ⟨ht, fun x y => ?_⟩
  by_cases hxy : x = y
  · subst y
    exact ⟨.nil, by simp⟩
  obtain ⟨p, hp⟩ := exists_walk_star m x y hxy
  exact ⟨p, hp.le.trans (h x y hxy)⟩

example : IsGeometricSpanner (star v1) 1 := by
  apply isGeometricSpanner_star v1 1 le_rfl
  intro x y hxy
  rcases eq_v0_or_v1_or_v2 x with rfl | rfl | rfl <;>
    rcases eq_v0_or_v1_or_v2 y with rfl | rfl | rfl <;>
    first | exact (hxy rfl).elim
          | norm_num [edist_v0_v1, edist_v1_v2, edist_v0_v2, edist_v1_v0, edist_v2_v1, edist_v2_v0]

example : IsGeometricSpanner (star v0) 3 := by
  apply isGeometricSpanner_star v0 3 (by norm_num)
  intro x y hxy
  rcases eq_v0_or_v1_or_v2 x with rfl | rfl | rfl <;>
    rcases eq_v0_or_v1_or_v2 y with rfl | rfl | rfl <;>
    first | exact (hxy rfl).elim
          | norm_num [edist_v0_v1, edist_v1_v2, edist_v0_v2, edist_v1_v0, edist_v2_v1, edist_v2_v0]

example : ¬IsGeometricSpanner (star v0) 2 := by
  intro h
  obtain ⟨p, hp⟩ := (isGeometricSpanner_iff_exists_walk.mp h).2 v1 v2
  have hbound := (detour_length_ge_three p).trans hp
  norm_num [edist_v1_v2] at hbound

example (t : ℝ≥0) : ¬IsGeometricSpanner (⊥ : SimpleGraph Vertex) t := by
  intro h
  obtain ⟨p, -⟩ := (isGeometricSpanner_iff_exists_walk.mp h).2 v0 v2
  exact not_reachable_bot ⟨p⟩

example : IsGeometricSpanner (⊥ : SimpleGraph {x : Line // x ∈ (∅ : Finset Line)}) 1 := by
  refine isGeometricSpanner_iff_exists_walk.mpr ⟨le_rfl, fun x _ => ?_⟩
  exact (Finset.notMem_empty x.val x.property).elim

example : ¬IsGeometricSpanner (⊥ : SimpleGraph {x : Line // x ∈ (∅ : Finset Line)}) 0 := by
  intro h
  exact (by norm_num : ¬(1 : ℝ≥0) ≤ 0) (isGeometricSpanner_iff_exists_walk.mp h).1

end Cslib.Algorithms.Lean.Geometry
