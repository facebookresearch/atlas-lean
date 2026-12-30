/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.MotionPlanning.ConfigurationSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.Convex.StrictConvexBetween
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section

/-!
# Local Euclidean path shortening

For a feasible polyline in the Euclidean plane with a non-weakly-between bend
at an interior point of the feasible set, a strictly shorter feasible polyline
with the same endpoints exists, obtained by shortcutting the bend with nearby
points on the two incident segments. Consequently, a length-minimal feasible
polyline is weakly between at every interior bend.

Context: shortest-path roadmaps (LaValle, Planning Algorithms, Chapter 6).
The local statements here are precise Euclidean helpers.
-/


namespace Cslib.Planning.MotionPlanning.PathShortening

open Metric

/-- Total Euclidean length of a finite polyline (sum of consecutive distances). -/
noncomputable def polyLen : List plane → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => dist a b + polyLen (b :: rest)

/-- Every vertex lies in `F`, and every closed segment between consecutive vertices lies in `F`; the empty polyline is vacuously feasible. -/
def Feasible (F : Set plane) : List plane → Prop
  | [] => True
  | [x] => x ∈ F
  | a :: b :: rest => segment ℝ a b ⊆ F ∧ Feasible F (b :: rest)

@[simp]
theorem polyLen_nil : polyLen [] = 0 :=
  rfl

@[simp]
theorem polyLen_singleton (x : plane) : polyLen [x] = 0 :=
  rfl

theorem polyLen_cons_cons (a b : plane) (rest : List plane) :
    polyLen (a :: b :: rest) = dist a b + polyLen (b :: rest) :=
  rfl

@[simp]
theorem feasible_nil (F : Set plane) : Feasible F [] :=
  trivial

@[simp]
theorem feasible_singleton (F : Set plane) (x : plane) : x ∈ F → Feasible F [x] :=
  fun h => h

theorem feasible_cons_cons (F : Set plane) (a b : plane) (rest : List plane) :
    Feasible F (a :: b :: rest) ↔ segment ℝ a b ⊆ F ∧ Feasible F (b :: rest) :=
  Iff.rfl

theorem feasible_head_mem (F : Set plane) (a : plane) (rest : List plane)
    (h : Feasible F (a :: rest)) : a ∈ F := by
  cases rest with
  | nil => exact h
  | cons b rest' =>
    rw [feasible_cons_cons] at h
    exact h.1 (left_mem_segment ℝ a b)

theorem feasible_append_cons (F : Set plane) (a : plane) (rest : List plane) :
    ∀ l₁ : List plane,
      Feasible F (l₁ ++ a :: rest) ↔ Feasible F (l₁ ++ [a]) ∧ Feasible F (a :: rest)
  | [] => by
    simp only [List.nil_append]
    exact ⟨fun h => ⟨feasible_head_mem F a rest h, h⟩, And.right⟩
  | [y] => by
    simp only [List.cons_append, List.nil_append, feasible_cons_cons]
    exact ⟨fun h => ⟨⟨h.1, feasible_head_mem F a rest h.2⟩, h.2⟩,
      fun h => ⟨h.1.1, h.2⟩⟩
  | y :: z :: l₁ => by
    have ih := feasible_append_cons F a rest (z :: l₁)
    simp only [List.cons_append, feasible_cons_cons] at ih ⊢
    rw [ih]
    tauto

theorem polyLen_append_cons (a : plane) (rest : List plane) :
    ∀ l₁ : List plane,
      polyLen (l₁ ++ a :: rest) = polyLen (l₁ ++ [a]) + polyLen (a :: rest)
  | [] => by simp
  | [y] => by simp [polyLen_cons_cons]
  | y :: z :: l₁ => by
    have ih := polyLen_append_cons a rest (z :: l₁)
    simp only [List.cons_append, polyLen_cons_cons] at ih ⊢
    rw [ih]
    ring

/-- (L-core) Shared shortening core: shortcut a non-between bend given a
locally convex feasible neighborhood. Both `local_shortening` and
`local_shortening_of_locally_convex` derive from this lemma. -/
theorem local_shortening_core (F : Set plane) (l₁ l₂ : List plane) (a b c : plane)
    (hfeas : Feasible F (l₁ ++ [a, b, c] ++ l₂))
    (hconv : ∃ U ∈ nhds b, Convex ℝ (U ∩ F))
    (hbc : ¬ Wbtw ℝ a b c) (ε : ℝ) (hε : 0 < ε) :
    ∃ a' c' : plane, a' ∈ segment ℝ a b ∧ c' ∈ segment ℝ b c ∧
      dist a' b < ε ∧ dist c' b < ε ∧
      Feasible F (l₁ ++ [a, a', c', c] ++ l₂) ∧
      polyLen (l₁ ++ [a, a', c', c] ++ l₂) < polyLen (l₁ ++ [a, b, c] ++ l₂) := by
  obtain ⟨U, hU_mem, hU_conv⟩ := hconv
  -- Choose the same small positive parameter on both segments out of b.
  have hnear (x : plane) : ∀ᶠ u in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      AffineMap.lineMap b x u ∈ U ∩ ball b ε :=
    AffineMap.lineMap_continuous.continuousWithinAt.eventually_mem (by
      rw [AffineMap.lineMap_apply_zero]
      exact Filter.inter_mem hU_mem (ball_mem_nhds b hε))
  obtain ⟨u, hu, ⟨ha'_U, ha'_ball⟩, hc'_U, hc'_ball⟩ :=
    (Filter.Eventually.and (Ioo_mem_nhdsGT zero_lt_one) ((hnear a).and (hnear c))).exists
  let a' := AffineMap.lineMap b a u
  let c' := AffineMap.lineMap b c u
  have hu_Icc := Set.Ioo_subset_Icc_self hu
  have ha'_mem : a' ∈ segment ℝ a b := by
    rw [segment_symm]
    exact lineMap_mem_segment ℝ b a hu_Icc
  have hc'_mem : c' ∈ segment ℝ b c := lineMap_mem_segment ℝ b c hu_Icc
  -- The dilation fixes b and preserves the failure of betweenness.
  have hstrict : dist a' c' < dist a' b + dist b c' := by
    apply dist_lt_dist_add_dist_iff.mpr
    have hinj := AffineMap.homothety_injective b hu.1.ne'
    simpa only [AffineMap.homothety_eq_lineMap, AffineMap.lineMap_same_apply] using
      hinj.wbtw_map_iff.not.mpr hbc
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hfeas ⊢
  rw [feasible_append_cons] at hfeas
  simp only [feasible_cons_cons] at hfeas
  obtain ⟨hpre, hab_seg, hbc_seg, hsuf⟩ := hfeas
  have hseg1 : segment ℝ a a' ⊆ F :=
    ((convex_segment a b).segment_subset (left_mem_segment ℝ a b) ha'_mem).trans hab_seg
  have hseg2 : segment ℝ a' c' ⊆ F :=
    (hU_conv.segment_subset ⟨ha'_U, hab_seg ha'_mem⟩
      ⟨hc'_U, hbc_seg hc'_mem⟩).trans Set.inter_subset_right
  have hseg3 : segment ℝ c' c ⊆ F :=
    ((convex_segment b c).segment_subset hc'_mem (right_mem_segment ℝ b c)).trans hbc_seg
  refine ⟨a', c', ha'_mem, hc'_mem, mem_ball.mp ha'_ball, mem_ball.mp hc'_ball, ?_, ?_⟩
  · rw [feasible_append_cons]
    simp only [feasible_cons_cons]
    exact ⟨hpre, hseg1, hseg2, hseg3, hsuf⟩
  · rw [polyLen_append_cons a (a' :: c' :: c :: l₂), polyLen_append_cons a (b :: c :: l₂)]
    simp only [polyLen_cons_cons]
    linarith only [hstrict, dist_add_dist_of_mem_segment ha'_mem,
      dist_add_dist_of_mem_segment hc'_mem]

/-- (L) Local shortening at an interior non-between bend. -/
theorem local_shortening (F : Set plane) (l₁ l₂ : List plane) (a b c : plane)
    (hfeas : Feasible F (l₁ ++ [a, b, c] ++ l₂))
    (hb : b ∈ interior F) (hbc : ¬ Wbtw ℝ a b c) (ε : ℝ) (hε : 0 < ε) :
    ∃ a' c' : plane, a' ∈ segment ℝ a b ∧ c' ∈ segment ℝ b c ∧
      dist a' b < ε ∧ dist c' b < ε ∧
      Feasible F (l₁ ++ [a, a', c', c] ++ l₂) ∧
      polyLen (l₁ ++ [a, a', c', c] ++ l₂) < polyLen (l₁ ++ [a, b, c] ++ l₂) := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hb
  obtain ⟨δ, hδpos, hδsub⟩ := hb
  exact local_shortening_core F l₁ l₂ a b c hfeas
    ⟨ball b δ, ball_mem_nhds b hδpos, by
      rw [Set.inter_eq_self_of_subset_left hδsub]
      exact convex_ball b δ⟩
    hbc ε hε

/-- (T0) A length-minimal feasible polyline is weakly between at every interior bend. -/
theorem wbtw_of_minimal (F : Set plane) (l₁ l₂ : List plane) (a b c : plane)
    (hfeas : Feasible F (l₁ ++ [a, b, c] ++ l₂)) (hb : b ∈ interior F)
    (hmin : ∀ l' : List plane, Feasible F l' →
      l'.head? = (l₁ ++ [a, b, c] ++ l₂).head? →
      l'.getLast? = (l₁ ++ [a, b, c] ++ l₂).getLast? →
      polyLen (l₁ ++ [a, b, c] ++ l₂) ≤ polyLen l') :
    Wbtw ℝ a b c := by
  by_contra hbc
  obtain ⟨a', c', _, _, _, _, hfeas', hlt⟩ :=
    local_shortening F l₁ l₂ a b c hfeas hb hbc 1 one_pos
  have hhead : (l₁ ++ [a, a', c', c] ++ l₂).head? = (l₁ ++ [a, b, c] ++ l₂).head? := by simp
  have hlast : (l₁ ++ [a, a', c', c] ++ l₂).getLast? = (l₁ ++ [a, b, c] ++ l₂).getLast? := by simp
  have hle := hmin _ hfeas' hhead hlast
  linarith

end Cslib.Planning.MotionPlanning.PathShortening
