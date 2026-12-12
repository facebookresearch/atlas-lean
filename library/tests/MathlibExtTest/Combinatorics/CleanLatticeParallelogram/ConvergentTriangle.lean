/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Convex.Basic
import MathlibExt.Combinatorics.CleanLatticeParallelogram.ConvergentTriangle
import MathlibExt.Combinatorics.CleanLatticeParallelogram.ConvergentVectors

namespace MetaMathlibExt

open Set

private theorem two_terminates :
    IsLeast {k | (GenContFract.of ((2 : ℚ) / (1 : ℕ))).TerminatedAt k} 0 :=
  ⟨GenContFract.of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none.mpr
      (by simpa using GenContFract.IntFractPair.stream_succ_of_int (K := ℚ) 2 0),
    fun _ _ => Nat.zero_le _⟩

-- Recover integer coordinates using the parallelogram on the two initial vectors.
private theorem integer_coordinates {p : ℝ × ℝ} (hp : p ∈ latticePoints) :
    ∃ x y : ℤ, p = ((x : ℝ), (y : ℝ)) := by
  have h := (convergentVec_parallelogram_latticePoints (a := 1) (n := 2) (i := -2)
    (by decide) (by decide) two_terminates (by decide) (by decide)).2 p hp
  obtain ⟨x, y, h⟩ := h
  obtain ⟨h₂, h₁, _, _⟩ := convergentVec_initial (2 : ℚ)
  norm_num at h
  exact ⟨x, y, by simpa [h₂, h₁, Prod.smul_mk, Prod.mk_add_mk] using h⟩

private theorem three_lattice_points :
    ({(1, 0), (1, 1), (1, 2)} : Set (ℝ × ℝ)) ⊆ latticePoints := by
  obtain ⟨h₂, h₁, h₀, _⟩ := convergentVec_initial (2 : ℚ)
  have h₀' : convergentVec 2 0 = (1, 2) := by norm_num at h₀ ⊢; exact h₀
  have hbase := (convergentVec_parallelogram_latticePoints (a := 1) (n := 2) (i := -2)
    (by decide) (by decide) two_terminates (by decide) (by decide)).1
  have hnext := (convergentVec_parallelogram_latticePoints (a := 1) (n := 2) (i := -1)
    (by decide) (by decide) two_terminates (by decide) (by decide)).1
  norm_num at hbase hnext
  rw [h₂, h₁] at hbase
  rw [h₁, h₀'] at hnext
  intro p hp
  have h₁' : ((1, 0) : ℝ × ℝ) ∈ latticeParallelogram (1, 0) (0, 1) ∩ latticePoints := by
    rw [hbase]
    simp
  have hm' : ((1, 1) : ℝ × ℝ) ∈ latticeParallelogram (1, 0) (0, 1) ∩ latticePoints := by
    rw [hbase]
    norm_num [Prod.mk_add_mk]
  have hh' : ((1, 2) : ℝ × ℝ) ∈ latticeParallelogram (0, 1) (1, 2) ∩ latticePoints := by
    rw [hnext]
    simp
  rcases hp with rfl | rfl | rfl
  · exact h₁'.2
  · exact hm'.2
  · exact hh'.2

-- For the expansion [2], compute the entire opposite edge, including its nonvertex midpoint.
private theorem edge_points :
    segment ℝ (1, 0) (1, 2) ∩ latticePoints = {(1, 0), (1, 1), (1, 2)} := by
  have hrect : segment ℝ ((1, 0) : ℝ × ℝ) (1, 2) ⊆ {1} ×ˢ Icc 0 2 :=
    ((convex_singleton (1 : ℝ)).prod (convex_Icc (0 : ℝ) 2)).segment_subset
      (by norm_num [mem_prod, mem_Icc]) (by norm_num [mem_prod, mem_Icc])
  ext p
  constructor
  · rintro ⟨he, hp⟩
    obtain ⟨x, y, rfl⟩ := integer_coordinates hp
    have hb : (x : ℝ) = 1 ∧ 0 ≤ (y : ℝ) ∧ (y : ℝ) ≤ 2 := hrect he
    have hx' : x = 1 := by exact_mod_cast hb.1
    have hy₀ : 0 ≤ y := by exact_mod_cast hb.2.1
    have hy₂ : y ≤ 2 := by exact_mod_cast hb.2.2
    obtain rfl | rfl | rfl : y = 0 ∨ y = 1 ∨ y = 2 := by omega
    all_goals norm_num [hx']
  · intro hp
    refine ⟨?_, three_lattice_points hp⟩
    rcases hp with rfl | rfl | rfl
    · exact left_mem_segment ℝ _ _
    · refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      norm_num [Prod.smul_mk, Prod.mk_add_mk]
    · exact right_mem_segment ℝ _ _

example : (segment ℝ (1, 0) (1, 2) ∩ latticePoints).ncard = 3 := by
  rw [edge_points, ncard_insert_of_notMem (by norm_num : (1, 0) ∉ ({(1, 1), (1, 2)} : Set (ℝ × ℝ))),
    ncard_pair (by norm_num : ((1, 1) : ℝ × ℝ) ≠ (1, 2))]

-- The strip excludes interior lattice points; the two other half-spaces isolate (1,1).
example :
    let T := convexHull ℝ ({0, (1, 0), (1, 2)} : Set (ℝ × ℝ))
    interior T ∩ latticePoints = ∅ ∧ (T ∩ latticePoints) \ {0, (1, 0), (1, 2)} = {(1, 1)} := by
  intro T
  have hs : T ⊆ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
    apply convexHull_min _ ((convex_Icc 0 1).prod convex_univ)
    rintro p (rfl | rfl | rfl) <;> norm_num [mem_prod, mem_Icc]
  constructor
  · rw [eq_empty_iff_forall_notMem]
    rintro p ⟨hp, hl⟩
    obtain ⟨x, y, rfl⟩ := integer_coordinates hl
    have hp := interior_mono hs hp
    rw [interior_prod_eq, interior_Icc, interior_univ] at hp
    have hb : (0 : ℝ) < (x : ℝ) ∧ (x : ℝ) < 1 := hp.1
    have hx₀ : (0 : ℤ) < x := by exact_mod_cast hb.1
    have hx₁ : x < 1 := by exact_mod_cast hb.2
    omega
  · have hlo : T ⊆ {p | (0 : ℝ) ≤ p.2} := by
      apply convexHull_min _ (convex_halfSpace_ge (LinearMap.snd ℝ ℝ ℝ).isLinear 0)
      rintro p (rfl | rfl | rfl) <;> norm_num
    have hhi : T ⊆ {p | p.2 - 2 * p.1 ≤ (0 : ℝ)} := by
      let f := LinearMap.snd ℝ ℝ ℝ - (2 : ℝ) • LinearMap.fst ℝ ℝ ℝ
      apply convexHull_min _ (convex_halfSpace_le f.isLinear 0)
      rintro p (rfl | rfl | rfl) <;> norm_num [f]
    ext p
    constructor
    · rintro ⟨⟨hp, hl⟩, hv⟩
      obtain ⟨x, y, rfl⟩ := integer_coordinates hl
      have hb : (0 : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) ≤ 1 := (hs hp).1
      have hx₀ : (0 : ℤ) ≤ x := by exact_mod_cast hb.1
      have hx₁ : x ≤ 1 := by exact_mod_cast hb.2
      have hy₀ : (0 : ℤ) ≤ y := by exact_mod_cast (show (0 : ℝ) ≤ (y : ℝ) from hlo hp)
      have hy₂ : y ≤ 2 * x := by
        have h : (y : ℝ) - 2 * (x : ℝ) ≤ 0 := hhi hp
        exact_mod_cast (sub_nonpos.mp h)
      have hxy : x = 0 ∧ y = 0 ∨ x = 1 ∧ (y = 0 ∨ y = 1 ∨ y = 2) := by omega
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩
      · norm_num at hv
      · norm_num at hv
      · norm_num
      · norm_num at hv
    · rintro rfl
      have he : ((1, 1) : ℝ × ℝ) ∈ segment ℝ (1, 0) (1, 2) ∩ latticePoints := by
        rw [edge_points]
        simp
      refine ⟨⟨?_, he.2⟩, by norm_num⟩
      apply (convex_convexHull ℝ _).segment_subset _ _ he.1
      all_goals exact subset_convexHull ℝ _ (by simp)

-- Client check away from the initial indices: 7/5 = [1; 2, 2].
example :
    (segment ℝ (convergentVec (7 / 5) 0) (convergentVec (7 / 5) 2) ∩ latticePoints).ncard = 3 := by
  let g := GenContFract.of (7 / 5 : ℚ)
  have hm : IsLeast {k | g.TerminatedAt k} 2 := by
    refine ⟨GenContFract.terminatedAt_iff_s_none.mpr
      (Option.isNone_iff_eq_none.mp (by decide +kernel)), ?_⟩
    intro k hk
    by_contra! h
    have h₁ : (g.s.get? 1).isSome := by decide +kernel
    exact Option.isSome_iff_ne_none.mp h₁
      (GenContFract.terminated_stable (by omega : k ≤ 1) hk)
  have hm' : IsLeast {k | (GenContFract.of ((7 : ℚ) / (5 : ℕ))).TerminatedAt k} 2 := by
    simpa [g] using hm
  have hc := (convergentVec_triangle_latticePoints (a := 5) (n := 7) (i := 2)
    (by decide) (by decide) hm' (by decide)).1
  have hb : g.partDens.get? 1 = some 2 := by decide +kernel
  have hq : partialQuotient (7 / 5) 2 = 2 := (convergentVec_recurrence (7 / 5) 0 hb).2
  norm_num at hc
  rw [hq] at hc
  norm_num at hc
  exact_mod_cast hc

end MetaMathlibExt
