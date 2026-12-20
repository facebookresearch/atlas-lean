/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.QuadtreePacking
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Quadtree packing tests

Compute overlap and counts directly for quarter intervals, a mixed-depth pair, and the four
quadrants of a square. A tangency checks that overlap is with the open ball. Then use the packing
bound as a client on the mixed-depth family.
-/

namespace Cslib.Algorithms.Lean.Geometry

noncomputable section

open Set

private abbrev Line := EuclideanSpace ℝ (Fin 1)

private def point (a : ℝ) : Line := WithLp.toLp 2 (fun _ => a)

private def box {d : ℕ} (l u : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  WithLp.ofLp ⁻¹' Set.pi Set.univ (fun i => Icc (l i) (u i))

private theorem mem_box {d : ℕ} {l u : Fin d → ℝ} {p : EuclideanSpace ℝ (Fin d)} :
    p ∈ box l u ↔ ∀ i, p i ∈ Icc (l i) (u i) := by
  simp only [box, mem_preimage, mem_pi, mem_univ, true_implies]

private theorem mem_interior_box {d : ℕ} {l u : Fin d → ℝ} {p : EuclideanSpace ℝ (Fin d)} :
    p ∈ interior (box l u) ↔ ∀ i, p i ∈ Ioo (l i) (u i) := by
  let e := PiLp.homeomorph 2 (fun _ : Fin d => ℝ)
  change p ∈ interior (e ⁻¹' Set.pi Set.univ (fun i => Icc _ _)) ↔ _
  rw [← e.preimage_interior, interior_pi_set finite_univ]
  simp [interior_Icc, e, PiLp.homeomorph]

private def segment (a b : ℝ) : Set Line := box (fun _ => a) (fun _ => b)

private theorem mem_segment {p : Line} {a b : ℝ} : p ∈ segment a b ↔ p 0 ∈ Icc a b := by
  rw [segment, mem_box]
  exact ⟨fun h => h 0, fun h i => by simpa only [Fin.eq_zero i] using h⟩

private theorem point_ball {p : Line} {c r : ℝ} : p ∈ Metric.ball (point c) r ↔ |p 0 - c| < r := by
  rw [Metric.mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq dist_nonneg,
    Real.dist_eq]
  rfl

private def quarter (k : Fin 4) : Set Line := segment (k.val / 4) ((k.val + 1) / 4)

-- The open ball (1/8, 3/8) meets exactly the first two of the four quarter-cells.
example (k : Fin 4) : ((quarter k) ∩ Metric.ball (point (1 / 4)) (1 / 8)).Nonempty ↔
    k = 0 ∨ k = 1 := by
  fin_cases k
  · norm_num [Fin.ext_iff]
    refine ⟨point (3 / 16), ?_, ?_⟩
    · norm_num [quarter, mem_segment, point]
    · apply point_ball.mpr
      change |(3 / 16 : ℝ) - 1 / 4| < 1 / 8
      norm_num [abs_of_nonpos]
  · norm_num [Fin.ext_iff]
    refine ⟨point (5 / 16), ?_, ?_⟩
    · norm_num [quarter, mem_segment, point]
    · apply point_ball.mpr
      change |(5 / 16 : ℝ) - 1 / 4| < 1 / 8
      norm_num [abs_of_nonneg]
  · norm_num [Fin.ext_iff]
    rintro ⟨p, hp, hb⟩
    have hlo := (mem_segment.mp hp).1
    norm_num at hlo
    have hhi := (abs_lt.mp (point_ball.mp hb)).2
    linarith
  · norm_num [Fin.ext_iff]
    rintro ⟨p, hp, hb⟩
    have hlo := (mem_segment.mp hp).1
    norm_num at hlo
    have hhi := (abs_lt.mp (point_ball.mp hb)).2
    linarith

-- The left endpoint of the third quarter is on this sphere, but not in the open ball.
example : point (1 / 2) ∈ quarter 2 ∩ Metric.sphere (point (3 / 8)) (1 / 8) ∧
    ¬ (quarter 2 ∩ Metric.ball (point (3 / 8)) (1 / 8)).Nonempty := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · norm_num [quarter, mem_segment, point]
  · rw [Metric.mem_sphere, EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq dist_nonneg,
      Real.dist_eq]
    norm_num [point, abs_of_nonneg]
  · rintro ⟨p, hp, hb⟩
    have hlo := (mem_segment.mp hp).1
    norm_num at hlo
    have hhi := (abs_lt.mp (point_ball.mp hb)).2
    linarith

private def mixed : Set (Set Line) := {segment 0 (1 / 2), segment (1 / 2) (3 / 4)}

private theorem mixed_disjoint : mixed.PairwiseDisjoint interior := by
  have hd : Disjoint (interior (segment 0 (1 / 2))) (interior (segment (1 / 2) (3 / 4))) := by
    apply Set.disjoint_left.mpr
    intro p hp hq
    exact ((mem_interior_box.mp hp 0).2.not_ge (mem_interior_box.mp hq 0).1.le)
  intro A hA B hB hne
  have memb {S : Set Line} (h : S ∈ mixed) :
      S = segment 0 (1 / 2) ∨ S = segment (1 / 2) (3 / 4) := by simpa [mixed] using h
  rcases memb hA with rfl | rfl <;> rcases memb hB with rfl | rfl
  · exact (hne rfl).elim
  · exact hd
  · exact hd.symm
  · exact (hne rfl).elim

private theorem mixed_meets (A : Set Line) (hA : A ∈ mixed) :
    (A ∩ Metric.ball (point (1 / 2)) (1 / 8)).Nonempty := by
  refine ⟨point (1 / 2), ?_, ?_⟩
  · have h : A = segment 0 (1 / 2) ∨ A = segment (1 / 2) (3 / 4) := by simpa [mixed] using hA
    rcases h with rfl | rfl <;> norm_num [mem_segment, point]
  · norm_num [point_ball, point]

-- Independently count the two distinct cells; both contain their common endpoint.
example : mixed.encard = 2 := by
  apply Set.encard_pair
  intro h
  have hz : point 0 ∈ segment 0 (1 / 2) := by norm_num [mem_segment, point]
  rw [h] at hz
  norm_num [mem_segment, point] at hz

private theorem ceil_one : ⌈2 * (1 / 8 : ℝ) / (1 / 4)⌉₊ = 1 := by
  exact (Nat.ceil_eq_iff (by decide : (1 : ℕ) ≠ 0)).mpr (by norm_num)

-- Client: use the sharp bound on the mixed-depth collection, not a full quadtree level.
example : mixed.encard ≤ 2 := by
  have hcell (A : Set Line) (hA : A ∈ mixed) : ∃ (j : ℕ) (k : Fin 1 → Fin (2 ^ j)),
      (1 / 4 : ℝ) ≤ ((2 : ℝ) ^ j)⁻¹ ∧ A = box
        (fun i => (k i).val / (2 : ℝ) ^ j) (fun i => ((k i).val + 1) / (2 : ℝ) ^ j) := by
    have h : A = segment 0 (1 / 2) ∨ A = segment (1 / 2) (3 / 4) := by simpa [mixed] using hA
    rcases h with rfl | rfl
    · exact ⟨1, fun _ => 0, by norm_num [segment]⟩
    · exact ⟨2, fun _ => 2, by norm_num [segment]⟩
  have h := (encard_quadtreeCells_meeting_ball_le (point (1 / 2)) (by norm_num : 0 < (1 / 8 : ℝ))
    (by norm_num : 0 < (1 / 4 : ℝ)) mixed mixed_disjoint hcell mixed_meets).1
  rw [ceil_one] at h
  simpa using h

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

-- With side 1/2 and radius 1/8 the ceiling is one, so the planar bound is four.
example : (1 + ⌈2 * (1 / 8 : ℝ) / (1 / 2)⌉₊) ^ 2 = 4 := by
  have h : ⌈2 * (1 / 8 : ℝ) / (1 / 2)⌉₊ = 1 :=
    (Nat.ceil_eq_iff (by decide : (1 : ℕ) ≠ 0)).mpr (by norm_num)
  rw [h]
  norm_num

-- Above the threshold r / x = 2 the majorant uses r / x, not the constant 2.
example : ((1 + ⌈2 * (9 / 16 : ℝ) / (1 / 4)⌉₊ : ℕ) : ℝ) ^ 2 = 36 ∧
    (3 * max 2 ((9 / 16 : ℝ) / (1 / 4))) ^ 2 = 729 / 16 := by
  have h : ⌈2 * (9 / 16 : ℝ) / (1 / 4)⌉₊ = 5 :=
    (Nat.ceil_eq_iff (by decide : (5 : ℕ) ≠ 0)).mpr (by norm_num)
  rw [h]
  norm_num [max_def]

private def quadrant (k : Fin 2 → Bool) : Set Plane :=
  box (fun i => if k i then 1 / 2 else 0) (fun i => if k i then 1 else 1 / 2)

-- All four half-side cells meet the ball at the center, with no interior overlap.
private theorem quadrant_geometry :
    (Set.range quadrant).encard = 4 ∧ (Set.range quadrant).PairwiseDisjoint interior ∧
    ∀ A ∈ Set.range quadrant,
      (A ∩ Metric.ball (WithLp.toLp 2 (fun _ => 1 / 2)) (1 / 8)).Nonempty := by
  refine ⟨?_, ?_, ?_⟩
  · have hinj : Function.Injective quadrant := by
      intro a b hab
      funext i
      by_contra hne
      let p : Plane := WithLp.toLp 2 (fun j => if a j then 1 else 0)
      have hp : p ∈ quadrant a := by
        apply mem_box.mpr
        intro j
        change (if a j then (1 : ℝ) else 0) ∈ Icc _ _
        cases a j <;> norm_num
      rw [hab] at hp
      have hi := mem_box.mp hp i
      change (if a i then (1 : ℝ) else 0) ∈ Icc _ _ at hi
      cases ha : a i <;> cases hb : b i <;> norm_num [ha, hb] at hne
      all_goals norm_num [ha, hb] at hi
    rw [hinj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fun]
    simp
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne
    have hab : a ≠ b := fun h => hne (congrArg quadrant h)
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
      by_contra! h
      exact hab (funext h)
    apply Set.disjoint_left.mpr
    intro p hp hq
    have hpa := mem_interior_box.mp hp i
    have hpb := mem_interior_box.mp hq i
    cases ha : a i <;> cases hb : b i <;> norm_num [ha, hb] at hi
    all_goals norm_num [ha, hb] at hpa hpb
    all_goals linarith [hpa.1, hpa.2, hpb.1, hpb.2]
  · rintro _ ⟨a, rfl⟩
    refine ⟨WithLp.toLp 2 (fun _ => 1 / 2), mem_box.mpr (fun i => ?_), ?_⟩
    · change (1 / 2 : ℝ) ∈ Icc _ _
      cases a i <;> norm_num
    · norm_num [Metric.mem_ball]

-- Here 2 * r / x = 1 / 2, not an integer. Require both public conclusion types directly,
-- before simplification can discharge the numerical majorant independently of the theorem.
example : (Set.range quadrant).encard ≤ ((1 + ⌈2 * (1 / 8 : ℝ) / (1 / 2)⌉₊) ^ 2 : ℕ) ∧
    ((1 + ⌈2 * (1 / 8 : ℝ) / (1 / 2)⌉₊ : ℕ) : ℝ) ^ 2 ≤
      (3 * max 2 ((1 / 8 : ℝ) / (1 / 2))) ^ 2 := by
  have hcell (A : Set Plane) (hA : A ∈ Set.range quadrant) :
      ∃ (j : ℕ) (k : Fin 2 → Fin (2 ^ j)),
        (1 / 2 : ℝ) ≤ ((2 : ℝ) ^ j)⁻¹ ∧ A = box
          (fun i => (k i).val / (2 : ℝ) ^ j) (fun i => ((k i).val + 1) / (2 : ℝ) ^ j) := by
    obtain ⟨bits, rfl⟩ := hA
    refine ⟨1, fun i => if bits i then 1 else 0, by norm_num, ?_⟩
    ext p
    simp only [quadrant, mem_box]
    apply forall_congr'
    intro i
    cases hi : bits i <;> norm_num [hi]
  exact encard_quadtreeCells_meeting_ball_le (WithLp.toLp 2 (fun _ => 1 / 2))
    (by norm_num) (by norm_num) (Set.range quadrant)
    quadrant_geometry.2.1 hcell quadrant_geometry.2.2

end

end Cslib.Algorithms.Lean.Geometry
