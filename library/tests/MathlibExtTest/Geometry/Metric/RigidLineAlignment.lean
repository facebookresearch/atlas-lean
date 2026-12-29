/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Metric.RigidLineAlignment
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Bounded diameter, tests on subconfigurations and sharp alignment examples -/

open Set Metric Bornology Real

namespace RigidLineAlignmentTest

-- Jiří Lebl, Basic Analysis I, v6.3, §7.1, Exercise 7.1.9(a,b), p. 262, https://www.jirka.org/ra/.
-- Express finiteness of the supremum with the extended diameter, so that an unbounded
-- set cannot satisfy the condition by a convention about suprema in the real numbers.
example {X : Type*} [MetricSpace X] [Nonempty X] (S : Set X) :
    (IsBounded S ↔ ∀ p : X, ∃ B : ℝ, 0 < B ∧ ∀ x ∈ S, dist p x ≤ B) ∧
    (S.Nonempty → (IsBounded S ↔ ediam S < ⊤)) := by
  refine ⟨⟨?_,?_⟩,fun _ ↦ isBounded_iff_ediam_ne_top.trans lt_top_iff_ne_top.symm⟩
  · intro h p; obtain ⟨r,hr⟩ := (isBounded_iff_subset_closedBall p).mp h
    refine ⟨max 1 r, lt_of_lt_of_le zero_lt_one (le_max_left ..), fun x hx ↦ ?_⟩
    rw [dist_comm]; exact (mem_closedBall.mp (hr hx)).trans (le_max_right ..)
  · intro h; obtain ⟨p⟩ := ‹Nonempty X›; obtain ⟨B,_,hB⟩ := h p
    exact (isBounded_iff_subset_closedBall p).mpr ⟨B, fun x hx ↦ by
      rw [mem_closedBall,dist_comm]; exact hB x hx⟩

-- If pair distances agree exactly, the general bound actually gives an exact rigid motion,
-- with no assumption that the original configuration is injective.
example {ι : Type*} (x y : ι → ℝ) (h : ∀ i j, |y i - y j| = |x i - x j|) :
    HasLineAlignment x y 0 := by
  simpa using hasLineAlignment_of_pair_distortion x y (D := 0) le_rfl (fun i j ↦ by simp [h])

-- Every triple can fit with error two, yet a four-label subconfiguration certifies failure.
example : ∃ x y : Fin 4 → ℝ, (∀ v : Fin 3 → Fin 4, HasLineAlignment (x ∘ v) (y ∘ v) 2) ∧
    ∃ v : Fin 4 → Fin 4, ¬ HasLineAlignment (x ∘ v) (y ∘ v) 2 := by
  obtain ⟨x,y,_,hm,ht⟩ := exists_four_label_alignment_obstruction
  refine ⟨x,y,ht,?_⟩; by_contra! h
  have H := hm.2 ((hasLineAlignment_iff_four x y 2).mpr h); norm_num at H

-- The same four-tuple test works when the labels repeat and with the opposite orientation.
example {ι : Type*} (x : ι → ℝ) (t : ℝ) (v : Fin 4 → ι) :
    HasLineAlignment (x ∘ v) ((fun i ↦ t-x i) ∘ v) 0 := by
  apply (hasLineAlignment_iff_four _ _ 0).mp _ v; right
  exact ⟨t,fun i ↦ by simp⟩

private def shift : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | n+2 => n+2

private lemma swap_dist (i j : ℕ) : abs (|shift i - shift j| - |(i:ℝ) - j|) ≤ 1 := by
  have hb (k : ℕ) : |shift k - (k:ℝ)| ≤ 1 := by
    rcases k with _ | (_ | k) <;> norm_num [shift, Nat.cast_succ]
    ring_nf; norm_num
  have he (k : ℕ) (hk : 2 ≤ k) : shift k = (k:ℝ) := by
    rcases k with _ | (_ | k) <;> norm_num [shift, Nat.cast_succ] at *
    ring
  by_cases hi : 2 ≤ i
  · rw [he i hi]; refine (abs_abs_sub_abs_le_abs_sub ..).trans ?_
    simpa only [show (i:ℝ)-shift j-(i-j) = -(shift j-j) by ring, abs_neg] using hb j
  by_cases hj : 2 ≤ j
  · rw [he j hj]; refine (abs_abs_sub_abs_le_abs_sub ..).trans ?_
    simpa only [show shift i-(j:ℝ)-(i-j) = shift i-i by ring] using hb i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> norm_num [shift]

-- Swapping 0 and 1 and fixing 2,3,… on a single ray attains the unbounded-case constant:
-- distance distortion at most 1, but even the best alignment needs position error 1.
example : (∀ i j, abs (|shift i - shift j| - |(i:ℝ) - j|) ≤ 1) ∧
    IsLeast {r | HasLineAlignment (fun n : ℕ ↦ (n:ℝ)) shift r} 1 := by
  refine ⟨swap_dist,⟨hasLineAlignment_of_unbounded_configuration _ _ ?_ swap_dist,?_⟩⟩
  · rintro ⟨C,hC⟩; obtain ⟨n,hn⟩ := exists_nat_gt C
    have H := hC (mem_range_self n); rw [abs_of_nonneg (Nat.cast_nonneg n)] at H; linarith
  · rintro r (⟨t,h⟩ | ⟨t,h⟩)
    · have A := (abs_le.mp (h 0)).2; have B := (abs_le.mp (h 1)).1
      norm_num [shift] at A B; linarith
    · have A := (abs_le.mp (h 2)).1; have B := (abs_le.mp (h 3)).2
      norm_num [shift] at A B; linarith

end RigidLineAlignmentTest
