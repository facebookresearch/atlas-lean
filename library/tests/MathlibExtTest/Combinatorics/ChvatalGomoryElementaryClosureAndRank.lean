/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ChvatalGomoryElementaryClosureAndRank
import Mathlib

/-!
# Tests for the Chvátal–Gomory elementary closure and rank

The empty set has rank `0`. The interval `0 ≤ x ≤ 1/2`, a rational H-polyhedron, has
elementary closure `{0}` and rank `1`, read off the construction for rational H-polyhedra. The
two-point set `{-1/2, 1/2}`, which is not convex and so not an H-polyhedron, has no point with
an integer coordinate, while all its iterated closures from the first on contain `0`: its rank
is `none`.
-/

namespace MathlibExtTest.Combinatorics.ChvatalGomoryElementaryClosureAndRank

open Matrix MathlibExt.Combinatorics.HPolyhedronRecessionConeWanted
  MathlibExt.Combinatorics.ChvatalGomoryElementaryClosureAndRankWanted

/-! ### The empty set -/

example : chvatalGomoryRank (∅ : Set (Fin 2 → ℝ)) = some 0 := by
  rw [chvatalGomoryRank_eq_some_iff]
  exact ⟨by simp, fun k _ => Nat.zero_le k⟩

/-! ### The rational interval `0 ≤ x ≤ 1/2` -/

private def segA : Matrix (Fin 2) (Fin 1) ℝ := !![1; -1]

private noncomputable def segB : Fin 2 → ℝ := ![1 / 2, 0]

private theorem seg_rational : IsRationalPolyhedron segA segB := by
  refine ⟨!![1; -1], ![1 / 2, 0], ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [segA]
  · ext i
    fin_cases i <;> simp [segB]

private theorem mem_seg {x : Fin 1 → ℝ} :
    x ∈ hPolyhedron segA segB ↔ x 0 ≤ 1 / 2 ∧ 0 ≤ x 0 := by
  simp [hPolyhedron, segA, segB, dotProduct, Pi.le_def, Fin.forall_fin_two]

-- The only point of the interval with an integer coordinate is `0`.
private theorem seg_hull :
    convexHull ℝ (hPolyhedron segA segB ∩
      Set.range (fun z : Fin 1 → ℤ => fun i => (z i : ℝ))) = {0} := by
  have hpts : hPolyhedron segA segB ∩
      Set.range (fun z : Fin 1 → ℤ => fun i => (z i : ℝ)) = {0} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_singleton_iff, mem_seg]
    constructor
    · rintro ⟨⟨h1, h0⟩, z, rfl⟩
      dsimp only at h1 h0
      have hlt : z 0 < 1 := by exact_mod_cast (show (z 0 : ℝ) < 1 by linarith)
      have hge : 0 ≤ z 0 := by exact_mod_cast h0
      have hz : z 0 = 0 := by omega
      funext i
      fin_cases i
      simp [hz]
    · rintro rfl
      refine ⟨⟨by norm_num, le_rfl⟩, 0, ?_⟩
      funext i
      simp
  rw [hpts, convexHull_singleton]

-- The cuts `x ≤ 1/2` and `-x ≤ 0` round to `x ≤ 0` and `-x ≤ 0`.
private theorem seg_closure : elementaryClosure (hPolyhedron segA segB) = {0} := by
  apply le_antisymm
  · intro x hx
    have hup := hx.2 ![1] (1 / 2) fun y hy => by
      simpa [dotProduct] using (mem_seg.1 hy).1
    have hlo := hx.2 ![-1] 0 fun y hy => by
      simpa [dotProduct] using (mem_seg.1 hy).2
    have hfl : ⌊(1 / 2 : ℝ)⌋ = 0 := by norm_num [Int.floor_eq_iff]
    simp only [dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero, Int.cast_one, one_mul,
      hfl, Int.cast_zero, Int.cast_neg, neg_mul, Int.floor_zero, neg_nonpos] at hup hlo
    simp only [Set.mem_singleton_iff]
    funext i
    fin_cases i
    simpa using le_antisymm hup hlo
  · rw [← seg_hull]
    exact convexHull_subset_elementaryClosure _

example :
    (chvatalGomoryElementaryClosureAndRank segA segB seg_rational).1.1 = {0} :=
  ((chvatalGomoryElementaryClosureAndRank segA segB seg_rational).2.1).trans seg_closure

example :
    (chvatalGomoryElementaryClosureAndRank segA segB seg_rational).1.2.2 = some 1 := by
  obtain ⟨_, h0, hsucc, hsome, _⟩ :=
    (chvatalGomoryElementaryClosureAndRank segA segB seg_rational).2
  refine (hsome 1).2 ⟨?_, fun k hk => ?_⟩
  · rw [hsucc 0, h0, seg_closure, seg_hull]
  · rcases Nat.eq_zero_or_pos k with rfl | hpos
    · rw [h0, seg_hull] at hk
      have hhalf : (fun _ => (1 / 2 : ℝ)) ∈ hPolyhedron segA segB := by
        rw [mem_seg]
        norm_num
      rw [hk, Set.mem_singleton_iff] at hhalf
      have := congrFun hhalf 0
      norm_num at this
    · exact hpos

/-! ### The two-point set `{-1/2, 1/2}` -/

private noncomputable def halves : Set (Fin 1 → ℝ) := {fun _ => -1 / 2, fun _ => 1 / 2}

-- Every cut of `{-1/2, 1/2}` has a nonnegative bound, so `0` satisfies its rounding.
private theorem zero_mem_closure_halves : (0 : Fin 1 → ℝ) ∈ elementaryClosure halves := by
  refine ⟨⟨fun _ => 1 / 2, by simp [halves]⟩, fun c δ hcut => ?_⟩
  have hneg := hcut (fun _ => -1 / 2) (by simp [halves])
  have hpos := hcut (fun _ => 1 / 2) (by simp [halves])
  simp only [dotProduct, Fin.sum_univ_one] at hneg hpos
  have hδ : 0 ≤ δ := by linarith
  simpa [dotProduct] using Int.floor_nonneg.2 hδ

-- From the first iterated closure on, every iterate contains `0`.
private theorem zero_mem_iterate_halves (k : ℕ) :
    (0 : Fin 1 → ℝ) ∈ elementaryClosure^[k + 1] halves := by
  induction k with
  | zero => exact zero_mem_closure_halves
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h0 : (0 : Fin 1 → ℝ) = fun i => ((0 : Fin 1 → ℤ) i : ℝ) := by
      funext i
      simp
    rw [h0] at ih ⊢
    exact intCast_mem_elementaryClosure ih

example : chvatalGomoryRank halves = none := by
  rw [chvatalGomoryRank_eq_none_iff]
  have hpts : halves ∩ Set.range (fun z : Fin 1 → ℤ => fun i => (z i : ℝ)) = ∅ := by
    ext x
    simp only [halves, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_range, Set.mem_empty_iff_false, iff_false, not_and]
    rintro (rfl | rfl) ⟨z, hz⟩
    · have h := congrFun hz 0
      have h2 : ((2 * z 0 : ℤ) : ℝ) = -1 := by push_cast; linarith
      have h3 : 2 * z 0 = -1 := by exact_mod_cast h2
      omega
    · have h := congrFun hz 0
      have h2 : ((2 * z 0 : ℤ) : ℝ) = 1 := by push_cast; linarith
      have h3 : 2 * z 0 = 1 := by exact_mod_cast h2
      omega
  rw [hpts, convexHull_empty]
  rintro ⟨k, hk⟩
  cases k with
  | zero =>
    have : (fun _ => (1 / 2 : ℝ)) ∈ (∅ : Set (Fin 1 → ℝ)) := by
      rw [← hk]
      simp [halves]
    exact this
  | succ k =>
    have := zero_mem_iterate_halves k
    rw [hk] at this
    exact this

end MathlibExtTest.Combinatorics.ChvatalGomoryElementaryClosureAndRank
