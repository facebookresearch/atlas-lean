/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Cell
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Exterior face of the mesh

List the four sides clockwise starting at the southwest corner.
The first step of each side turns right and all subsequent steps
are straight. Each corner belongs to its outgoing side.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open scoped Fin.CommRing
open StatMech.Onsager Finset

namespace Mesh

/-- Side of length `n` at heading `i`, turning right on its first step if nonempty. -/
def border (f : ℕ → ℕ) (i : Fin 4) (n : ℕ) : List Step :=
  (List.range n).map fun j => ⟨if j = 0 then i + 1 else i, f j, i, f (j + 1)⟩

private theorem border_spec (f : ℕ → ℕ) (i : Fin 4) (n : ℕ) (hn : 0 < n) :
    Trace (border f i n) (f 0, i + 1) (f n, i) ∧ rotation (border f i n) = -1 ∧
      ∀ a ∈ border f i n, a.turn ≤ 0 := by
  have hr : ons_turnPow (i + 1) i = -1 := (by decide : ∀ i : Fin 4, ons_turnPow (i + 1) i = -1) i
  have hs : ons_turnPow i i = 0 := (by decide : ∀ i : Fin 4, ons_turnPow i i = 0) i
  induction n, hn using Nat.le_induction with
  | base =>
    have hx : i ≠ i + 1 + 2 := (by decide : ∀ j : Fin 4, j ≠ j + 1 + 2) i
    simp [border, List.range_succ, Trace, Step.start, Step.finish, Step.turn, rotation, hr, hx]
  | succ n hn ih =>
    have he : border f i (n + 1) = border f i n ++ [⟨i, f n, i, f (n + 1)⟩] := by
      simp [border, List.range_succ, show n ≠ 0 by omega]
    rw [he, rotation_append, ih.2.1]
    refine ⟨trace_append.mpr ⟨_, ih.1, rfl, ?_, rfl⟩, ?_, ?_⟩
    · exact (by decide : ∀ i : Fin 4, i ≠ i + 2) i
    · simp [rotation, Step.turn, hs]
    · intro a ha
      rcases List.mem_append.mp ha with h | h
      · exact ih.2.2 a h
      · rw [List.mem_singleton] at h
        simp [h, Step.turn, hs]

/-- Clockwise exterior boundary of the index mesh with compass offset zero. -/
def perimeter (m : Mesh) : List Step :=
  border (fun j => node (0, j)) 1 m.h ++ border (fun j => node (j, m.h)) 0 m.w ++
    border (fun j => node (m.w, m.h - j)) 3 m.h ++ border (fun j => node (m.w - j, 0)) 2 m.w

private theorem perimeter_simple (m : Mesh) : (bases m.perimeter).Nodup := by
  have := m.wide
  have := m.high
  simp only [perimeter, bases, List.map_append, border, List.map_map, Function.comp_def,
    List.nodup_append, List.nodup_map_iff_inj_on List.nodup_range, List.forall_mem_append,
    List.forall_mem_map, List.mem_range, ne_eq, node_eq, Prod.mk.injEq]
  repeat' apply And.intro
  all_goals intros; omega

/-- The perimeter is a simple exterior face of rotation minus four. -/
theorem perimeter_face (m : Mesh) : Face m.perimeter ∧ rotation m.perimeter = -4 := by
  obtain ⟨t₁, r₁, h₁⟩ := border_spec (fun j => node (0,j)) 1 m.h m.high
  obtain ⟨t₂, r₂, h₂⟩ := border_spec (fun j => node (j,m.h)) 0 m.w m.wide
  obtain ⟨t₃, r₃, h₃⟩ := border_spec (fun j => node (m.w,m.h-j)) 3 m.h m.high
  obtain ⟨t₄, r₄, h₄⟩ := border_spec (fun j => node (m.w-j,0)) 2 m.w m.wide
  have hr : rotation m.perimeter = -4 := by
    rw [perimeter, rotation_append, rotation_append, rotation_append, r₁, r₂, r₃, r₄]
    decide
  refine ⟨⟨?_, m.perimeter_simple, .inr ⟨hr, ?_⟩⟩, hr⟩
  · simp only [Nat.sub_self, Nat.sub_zero] at t₃ t₄
    exact ⟨_, trace_append.mpr ⟨_, trace_append.mpr ⟨_, trace_append.mpr
      ⟨_, t₁, t₂⟩, t₃⟩, t₄⟩⟩
  · simp only [perimeter, List.forall_mem_append]
    exact ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩

private theorem border_sum (f : ℕ → ℕ) (i : Fin 4) (n : ℕ) :
    ((border f i n).map Step.edge : Multiset Dart) =
      ∑ j ∈ range n, ({Dart.mk (f j) i (f (j + 1))} : Multiset Dart) := by
  induction n with
  | zero => simp [border]
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    simp only [border, List.range_succ, List.map_append, List.map_cons, List.map_nil,
      ← Multiset.coe_add, Multiset.coe_singleton]

/-- The perimeter traversals grouped by index, with the bottom and
right sides reindexed in increasing order. -/
theorem perimeter_darts (m : Mesh) :
    ((m.perimeter.map Step.edge) : Multiset Dart) =
      (∑ y ∈ range m.h, ({Dart.mk (node (0,y)) 1 (node (0,y+1))} : Multiset Dart)) +
      (∑ x ∈ range m.w, ({Dart.mk (node (x,m.h)) 0 (node (x+1,m.h))} : Multiset Dart)) +
      (∑ y ∈ range m.h, ({Dart.mk (node (m.w,y+1)) 3 (node (m.w,y))} : Multiset Dart)) +
      ∑ x ∈ range m.w, ({Dart.mk (node (x+1,0)) 2 (node (x,0))} : Multiset Dart) := by
  simp only [perimeter, List.map_append, ← Multiset.coe_add, border_sum]
  apply congrArg₂ (· + ·)
  · refine congrArg₂ (· + ·) rfl ?_
    rw [← sum_range_reflect (fun y => ({Dart.mk (node (m.w,y+1)) 3 (node (m.w,y))} :
      Multiset Dart))]
    exact sum_congr rfl fun j hj => by
      rw [mem_range] at hj
      rw [show m.h - 1 - j + 1 = m.h - j by omega, show m.h - 1 - j = m.h - (j + 1) by omega]
  · rw [← sum_range_reflect (fun x => ({Dart.mk (node (x+1,0)) 2 (node (x,0))} :
      Multiset Dart))]
    exact sum_congr rfl fun j hj => by
      rw [mem_range] at hj
      rw [show m.w - 1 - j + 1 = m.w - j by omega, show m.w - 1 - j = m.w - (j + 1) by omega]

end Mesh

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
