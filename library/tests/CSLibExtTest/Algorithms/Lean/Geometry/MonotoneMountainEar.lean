/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.MonotoneMountainEar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Monotone mountain ear fixtures

Checks `monotoneMountain_exists_convex_and_isDiagonal` on a trapezoid
`[(0, 0), (1, 2), (2, 2), (3, 0)]` with tied maximum height at indices `1` and `2`, confirming
that leftmost tie-breaking picks index `1` and that `(0, 2)` is an internal diagonal.
-/

namespace Cslib.Algorithms.Lean.Geometry.PolygonTriangulation

open MathlibExt.Geometry.PolygonTriangulation (IsPolygonRegion diagonalAndTriangulationDefinitions)
open MathlibExt.Geometry.SegmentVisibilityShared (IsSimplePolygon edge)
open Set

-- Helper: closed segment equivalence for non-vertical segments.
private lemma mem_seg_iff {a b q : ℝ × ℝ} (h : a.1 < b.1) :
    q ∈ segment ℝ a b ↔ a.1 ≤ q.1 ∧ q.1 ≤ b.1 ∧
      (b.1 - a.1) * (q.2 - a.2) = (b.2 - a.2) * (q.1 - a.1) := by
  have hpos : 0 < b.1 - a.1 := sub_pos.mpr h
  constructor
  · rintro ⟨u, v, hu, hv, huv, rfl⟩
    have hu_eq : u = 1 - v := by linarith
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.snd_add, Prod.smul_snd, hu_eq]
    have h1 : a.1 ≤ (1 - v) * a.1 + v * b.1 := by
      have : 0 ≤ v * (b.1 - a.1) := mul_nonneg hv hpos.le; linarith
    have h2 : (1 - v) * a.1 + v * b.1 ≤ b.1 := by
      have : 0 ≤ (1 - v) * (b.1 - a.1) := mul_nonneg (by linarith) hpos.le; linarith
    exact ⟨h1, h2, by ring⟩
  · rintro ⟨h1, h2, hy⟩
    refine ⟨1 - (q.1 - a.1) / (b.1 - a.1), (q.1 - a.1) / (b.1 - a.1), ?_, ?_, by ring, ?_⟩
    · have : (q.1 - a.1) / (b.1 - a.1) ≤ 1 := by rw [div_le_one hpos]; linarith
      linarith
    · exact div_nonneg (sub_nonneg.mpr h1) hpos.le
    · ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; field_simp [hpos.ne']; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; field_simp [hpos.ne']; linarith

-- Fixture: trapezoid `[(0, 0), (1, 2), (2, 2), (3, 0)]` with tied maximum heights at `1` and `2`.
private def trapV : Fin 4 → ℝ × ℝ := ![(0, 0), (1, 2), (2, 2), (3, 0)]

private def trapP : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.2 ∧ q.2 ≤ 2 ∧ q.2 ≤ 2 * q.1 ∧ q.2 ≤ 6 - 2 * q.1}

private lemma trap_edge0 : edge trapV 0 = {q | 0 ≤ q.1 ∧ q.1 ≤ 1 ∧ q.2 = 2 * q.1} := by
  ext q
  rw [edge, show finRotate 4 0 = 1 by decide]
  change q ∈ segment ℝ (0, 0) (1, 2) ↔ _
  rw [mem_seg_iff (by norm_num)]
  exact ⟨fun ⟨a, b, c⟩ => ⟨a, b, by linarith⟩,
    fun ⟨a, b, c⟩ => ⟨a, b, by linarith⟩⟩

private lemma trap_edge1 : edge trapV 1 = {q | 1 ≤ q.1 ∧ q.1 ≤ 2 ∧ q.2 = 2} := by
  ext q
  rw [edge, show finRotate 4 1 = 2 by decide]
  change q ∈ segment ℝ (1, 2) (2, 2) ↔ _
  rw [mem_seg_iff (by norm_num)]
  exact ⟨fun ⟨a, b, c⟩ => ⟨a, b, by linarith⟩,
    fun ⟨a, b, c⟩ => ⟨a, b, by linarith⟩⟩

private lemma trap_edge2 : edge trapV 2 = {q | 2 ≤ q.1 ∧ q.1 ≤ 3 ∧ q.2 = 6 - 2 * q.1} := by
  ext q
  rw [edge, show finRotate 4 2 = 3 by decide]
  change q ∈ segment ℝ (2, 2) (3, 0) ↔ _
  rw [mem_seg_iff (by norm_num)]
  exact ⟨fun ⟨a, b, c⟩ => ⟨a, b, by linarith⟩,
    fun ⟨a, b, c⟩ => ⟨a, b, by linarith⟩⟩

private lemma trap_edge3 : edge trapV 3 = {q | 0 ≤ q.1 ∧ q.1 ≤ 3 ∧ q.2 = 0} := by
  ext q
  rw [edge, show finRotate 4 3 = 0 by decide, segment_symm]
  change q ∈ segment ℝ (0, 0) (3, 0) ↔ _
  rw [mem_seg_iff (by norm_num)]
  exact ⟨fun ⟨a, b, c⟩ => ⟨a, b, by linarith⟩,
    fun ⟨a, b, c⟩ => ⟨a, b, by linarith⟩⟩

private lemma trap_isPolygonRegion : IsPolygonRegion trapV trapP := by
  have hsimp : IsSimplePolygon trapV := by
    refine ⟨by omega, ?_, ?_⟩
    · intro i
      fin_cases i
      · change trapV 0 ≠ trapV (finRotate 4 0)
        rw [show finRotate 4 0 = 1 by decide]; simp [trapV]
      · change trapV 1 ≠ trapV (finRotate 4 1)
        rw [show finRotate 4 1 = 2 by decide]; simp [trapV]
      · change trapV 2 ≠ trapV (finRotate 4 2)
        rw [show finRotate 4 2 = 3 by decide]; simp [trapV]
      · change trapV 3 ≠ trapV (finRotate 4 3)
        rw [show finRotate 4 3 = 0 by decide]; simp [trapV]
    · intro i j hij
      have hr0 : finRotate 4 0 = 1 := by decide
      have hr1 : finRotate 4 1 = 2 := by decide
      have hr2 : finRotate 4 2 = 3 := by decide
      have hr3 : finRotate 4 3 = 0 := by decide
      have he : ∀ (a b : Fin 4) (v : ℝ × ℝ),
          edge trapV a ∩ edge trapV b = {v} → edge trapV b ∩ edge trapV a = {v} :=
        fun _ _ _ h => by rwa [inter_comm]
      have hd : ∀ (a b : Fin 4), Disjoint (edge trapV a) (edge trapV b) →
          Disjoint (edge trapV b) (edge trapV a) :=
        fun _ _ h => h.symm
      have e01 : edge trapV 0 ∩ edge trapV 1 = {trapV 1} := by
        ext q; rw [mem_inter_iff, trap_edge0, trap_edge1, mem_singleton_iff]
        change (_ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _) ↔ q = (1, 2)
        exact ⟨fun ⟨⟨_, _, c1⟩, ⟨_, _, c2⟩⟩ => Prod.ext (by linarith) c2,
          fun hq => by rw [hq]; norm_num⟩
      have e12 : edge trapV 1 ∩ edge trapV 2 = {trapV 2} := by
        ext q; rw [mem_inter_iff, trap_edge1, trap_edge2, mem_singleton_iff]
        change (_ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _) ↔ q = (2, 2)
        exact ⟨fun ⟨⟨_, _, c1⟩, ⟨_, _, c2⟩⟩ => Prod.ext (by linarith) c1,
          fun hq => by rw [hq]; norm_num⟩
      have e23 : edge trapV 2 ∩ edge trapV 3 = {trapV 3} := by
        ext q; rw [mem_inter_iff, trap_edge2, trap_edge3, mem_singleton_iff]
        change (_ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _) ↔ q = (3, 0)
        exact ⟨fun ⟨⟨_, _, c1⟩, ⟨_, _, c2⟩⟩ => Prod.ext (by linarith) c2,
          fun hq => by rw [hq]; norm_num⟩
      have e30 : edge trapV 3 ∩ edge trapV 0 = {trapV 0} := by
        ext q; rw [mem_inter_iff, trap_edge3, trap_edge0, mem_singleton_iff]
        change (_ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _) ↔ q = (0, 0)
        exact ⟨fun ⟨⟨_, _, c1⟩, ⟨_, _, c2⟩⟩ => Prod.ext (by linarith) c1,
          fun hq => by rw [hq]; norm_num⟩
      have d02 : Disjoint (edge trapV 0) (edge trapV 2) :=
        Set.disjoint_left.mpr fun q h1 h2 => by
          rw [trap_edge0] at h1; rw [trap_edge2] at h2; linarith [h1.2.1, h2.1]
      have d13 : Disjoint (edge trapV 1) (edge trapV 3) :=
        Set.disjoint_left.mpr fun q h1 h2 => by
          rw [trap_edge1] at h1; rw [trap_edge3] at h2; linarith [h1.2.2, h2.2.2]
      fin_cases i <;> fin_cases j <;>
        refine ⟨fun h => ?_, fun h => ?_, fun h1 h2 => ?_⟩
      all_goals
        first
        | exact (hij rfl).elim
        | exact e01 | exact he 0 1 _ e01
        | exact e12 | exact he 1 2 _ e12
        | exact e23 | exact he 2 3 _ e23
        | exact e30 | exact he 3 0 _ e30
        | exact d02 | exact hd 0 2 d02
        | exact d13 | exact hd 1 3 d13
        | (exfalso; simp [hr0, hr1, hr2, hr3] at h)
        | (exfalso; simp [hr0, hr1, hr2, hr3] at h1 h2)
  have hcomp : IsCompact trapP := by
    refine IsCompact.of_isClosed_subset (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Set.Icc (0 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 2)) ?_ ?_
    · have hc1 : IsClosed {q : ℝ × ℝ | 0 ≤ q.2} :=
        isClosed_le continuous_const continuous_snd
      have hc2 : IsClosed {q : ℝ × ℝ | q.2 ≤ 2} :=
        isClosed_le continuous_snd continuous_const
      have hc3 : IsClosed {q : ℝ × ℝ | q.2 ≤ 2 * q.1} :=
        isClosed_le continuous_snd (continuous_const.mul continuous_fst)
      have hc4 : IsClosed {q : ℝ × ℝ | q.2 ≤ 6 - 2 * q.1} :=
        isClosed_le continuous_snd (continuous_const.sub (continuous_const.mul continuous_fst))
      have heq : trapP = ({q : ℝ × ℝ | 0 ≤ q.2} ∩ {q : ℝ × ℝ | q.2 ≤ 2}) ∩
          ({q : ℝ × ℝ | q.2 ≤ 2 * q.1} ∩ {q : ℝ × ℝ | q.2 ≤ 6 - 2 * q.1}) := by
        ext q; simp [trapP, and_assoc]
      rw [heq]
      exact (hc1.inter hc2).inter (hc3.inter hc4)
    · intro q hq
      exact ⟨⟨by linarith [hq.1, hq.2.2.1], by linarith [hq.1, hq.2.2.2]⟩,
        ⟨hq.1, hq.2.1⟩⟩
  have hopen : IsOpen
      {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < 2 ∧ q.2 < 2 * q.1 ∧ q.2 < 6 - 2 * q.1} := by
    have h1 : IsOpen {q : ℝ × ℝ | 0 < q.2} := isOpen_lt continuous_const continuous_snd
    have h2 : IsOpen {q : ℝ × ℝ | q.2 < 2} := isOpen_lt continuous_snd continuous_const
    have h3 : IsOpen {q : ℝ × ℝ | q.2 < 2 * q.1} :=
      isOpen_lt continuous_snd (continuous_const.mul continuous_fst)
    have h4 : IsOpen {q : ℝ × ℝ | q.2 < 6 - 2 * q.1} :=
      isOpen_lt continuous_snd (continuous_const.sub (continuous_const.mul continuous_fst))
    have heq : {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < 2 ∧ q.2 < 2 * q.1 ∧ q.2 < 6 - 2 * q.1} =
        ({q : ℝ × ℝ | 0 < q.2} ∩ {q : ℝ × ℝ | q.2 < 2}) ∩
        ({q : ℝ × ℝ | q.2 < 2 * q.1} ∩ {q : ℝ × ℝ | q.2 < 6 - 2 * q.1}) := by
      ext q; simp [and_assoc]
    rw [heq]
    exact (h1.inter h2).inter (h3.inter h4)
  have hsub_open :
      {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < 2 ∧ q.2 < 2 * q.1 ∧ q.2 < 6 - 2 * q.1} ⊆ trapP :=
    fun _ hq => ⟨hq.1.le, hq.2.1.le, hq.2.2.1.le, hq.2.2.2.le⟩
  have hint_ne : (interior trapP).Nonempty :=
    ⟨((3 / 2 : ℝ), 1), interior_maximal hsub_open hopen
      (show (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧
          (1 : ℝ) < 2 * (3 / 2) ∧ (1 : ℝ) < 6 - 2 * (3 / 2) by
        norm_num)⟩
  have hfront : frontier trapP = ⋃ i, edge trapV i := by
    have hint_eq : interior trapP =
        {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < 2 ∧ q.2 < 2 * q.1 ∧ q.2 < 6 - 2 * q.1} := by
      ext q
      constructor
      · intro hq
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hq)
        have h1 : (q.1, q.2 - ε / 2) ∈ trapP :=
          hball (by
            rw [Metric.mem_ball, Prod.dist_eq]; simp [Real.dist_eq]
            rw [abs_of_pos (half_pos hε)]; linarith)
        have h2 : (q.1, q.2 + ε / 2) ∈ trapP :=
          hball (by
            rw [Metric.mem_ball, Prod.dist_eq]; simp [Real.dist_eq]
            rw [abs_of_pos (half_pos hε)]; linarith)
        refine ⟨by linarith [h1.1], by linarith [h2.2.1],
          by linarith [h2.2.2.1], by linarith [h2.2.2.2]⟩
      · intro hq
        exact interior_maximal hsub_open hopen hq
    rw [frontier, hcomp.isClosed.closure_eq, hint_eq]
    ext q
    simp only [mem_sdiff, trapP, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4⟩, hnot⟩
      by_cases e1 : q.2 = 0
      · exact ⟨3, by rw [trap_edge3]; exact ⟨by linarith, by linarith, e1⟩⟩
      · by_cases e2 : q.2 = 2
        · exact ⟨1, by rw [trap_edge1]; exact ⟨by linarith, by linarith, e2⟩⟩
        · by_cases e3 : q.2 = 2 * q.1
          · exact ⟨0, by rw [trap_edge0]; exact ⟨by linarith, by linarith, e3⟩⟩
          · have e4 : q.2 = 6 - 2 * q.1 := by
              by_contra hne
              exact hnot ⟨lt_of_le_of_ne h1 (Ne.symm e1), lt_of_le_of_ne h2 e2,
                lt_of_le_of_ne h3 e3, lt_of_le_of_ne h4 hne⟩
            exact ⟨2, by rw [trap_edge2]; exact ⟨by linarith, by linarith, e4⟩⟩
    · rintro ⟨i, hi⟩
      fin_cases i
      · change q ∈ edge trapV 0 at hi; rw [trap_edge0] at hi
        rcases hi with ⟨h1, h2, h3⟩
        exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩,
          fun h => by linarith [h.2.2.1]⟩
      · change q ∈ edge trapV 1 at hi; rw [trap_edge1] at hi
        rcases hi with ⟨h1, h2, h3⟩
        exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩,
          fun h => by linarith [h.2.1]⟩
      · change q ∈ edge trapV 2 at hi; rw [trap_edge2] at hi
        rcases hi with ⟨h1, h2, h3⟩
        exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩,
          fun h => by linarith [h.2.2.2]⟩
      · change q ∈ edge trapV 3 at hi; rw [trap_edge3] at hi
        rcases hi with ⟨h1, h2, h3⟩
        exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩,
          fun h => by linarith [h.1]⟩
  exact ⟨hsimp, hcomp, hint_ne, hfront⟩

-- Verify leftmost tie-breaking picks index `1` (not `2`) and that `(0, 2)` is an internal diagonal.
example :
    (∃ i, 0 < i ∧ i < Fin.last 3 ∧
      (∀ j, planarTurn (trapV 0) (trapV (Fin.last 3)) (trapV j) ≤
        planarTurn (trapV 0) (trapV (Fin.last 3)) (trapV i)) ∧
      (∀ j, planarTurn (trapV 0) (trapV (Fin.last 3)) (trapV j) =
        planarTurn (trapV 0) (trapV (Fin.last 3)) (trapV i) → i ≤ j) ∧
      planarTurn (trapV ((finRotate 4).symm i)) (trapV i) (trapV (finRotate 4 i)) < 0 ∧
      i = 1) ∧
    (diagonalAndTriangulationDefinitions trapV trapP trap_isPolygonRegion).IsDiagonal (0, 2) := by
  have hx : StrictMono fun i => (trapV i).1 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [trapV] at hij ⊢
    norm_num
  have habove : ∀ i, 0 < i → i < Fin.last 3 →
      0 < planarTurn (trapV 0) (trapV (Fin.last 3)) (trapV i) := by
    intro i h0 hl
    fin_cases i <;> simp [trapV, planarTurn, Matrix.det_fin_two] at h0 hl ⊢
  obtain ⟨⟨i, h0, hl, hmax, hleft, hconv⟩, hdiag⟩ :=
    monotoneMountain_exists_convex_and_isDiagonal (by omega) trapV trapP trap_isPolygonRegion
      hx habove
  have hi_eq : i = 1 := by
    have h1 := hmax 1
    have h2 := hleft 1
    fin_cases i <;> simp [trapV, planarTurn, Matrix.det_fin_two] at h0 hl h1 h2 ⊢
  have hprev1 : (finRotate 4).symm 1 = 0 := by decide
  have hnext1 : finRotate 4 1 = 2 := by decide
  have hd : (diagonalAndTriangulationDefinitions trapV trapP trap_isPolygonRegion).IsDiagonal
      (0, 2) := by
    have h := hdiag 1 (by decide) (by decide)
      (by
        change planarTurn (trapV ((finRotate 4).symm 1)) (trapV 1) (trapV (finRotate 4 1)) < 0
        rw [hprev1, hnext1]
        simp [trapV, planarTurn, Matrix.det_fin_two])
    simpa [hprev1, hnext1] using h
  exact ⟨⟨i, h0, hl, hmax, hleft, hconv, hi_eq⟩, hd⟩

end Cslib.Algorithms.Lean.Geometry.PolygonTriangulation
