/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Compass
import Mathlib.Tactic.FinCases

/-!
# Splitting a reflex corner

Start a bounded face at a right turn. The remaining turns add to
five. Stop at the side reached when they first add to two. That side
is perpendicular to the direction of arrival at the original corner.
A new chord in this arrival direction gives two closed boundaries of
turn four, with no new right turns.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
open StatMech.Onsager
open scoped Fin.CommRing

variable {a b : Step} {l p q : List Step} {w : ℕ}

private theorem reach_rotation (l : List Step) (m : ℤ) (hm : 0 < m) (hl : m ≤ rotation l) :
    ∃ p b q, l = p ++ b :: q ∧ rotation p + b.turn = m := by
  induction l generalizing m with
  | nil => simp [rotation] at hl; omega
  | cons a l ih =>
    have hs : rotation (a :: l) = a.turn + rotation l := by simp [rotation]
    have := a.turn_le
    by_cases h : m = a.turn
    · exact ⟨[], a, l, rfl, by simp [rotation, h]⟩
    obtain ⟨p, b, q, he, ht⟩ := ih (m - a.turn) (by omega) (by omega)
    refine ⟨a :: p, b, q, by rw [he]; rfl, ?_⟩
    rw [show rotation (a :: p) = a.turn + rotation p by simp [rotation]]
    omega

/-- Cut data for a simple face of turn four. The initial turn at `a` is right, the turns
after it through `b` sum to two, and the remaining turns sum to three. -/
structure Slit where
  /-- The step leaving the reflex corner. -/
  a : Step
  /-- The steps strictly between the reflex corner and the side to split. -/
  p : List Step
  /-- Side to subdivide. -/
  b : Step
  /-- The rest of the boundary. -/
  q : List Step
  /-- The original boundary is a face. -/
  face : Face (a :: (p ++ b :: q))
  /-- The initial turn is right. -/
  right : a.turn < 0
  /-- The turns through the side to split sum to two. -/
  prefix_turn : rotation p + b.turn = 2
  /-- The remaining turns sum to three. -/
  suffix_turn : rotation q = 3

namespace Slit

variable (s : Slit)

/-- Boundary before cutting, starting at the reflex vertex. -/
def original : List Step := s.a :: (s.p ++ s.b :: s.q)

/-- Every simple face of turn four with a negative turn has the same multiset of steps
as the original boundary of some slit. -/
theorem exists_of_reflex (hf : Face l) (ht : rotation l = 4)
    (hr : ∃ a ∈ l, a.turn < 0) : ∃ s : Slit, (s.original : Multiset Step) = ↑l := by
  obtain ⟨a, ha, hn⟩ := hr
  obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp ha
  have he : rotation (r ++ l) = 5 := by
    rw [rotation_append]
    rw [rotation_append, show rotation (a :: r) = a.turn + rotation r by simp [rotation]] at ht
    have := (a.right hn).1
    omega
  obtain ⟨p, b, q, h, h'⟩ := reach_rotation (r ++ l) 2 (by decide) (by omega)
  have hq : rotation q = 3 := by
    rw [h, rotation_append, show rotation (b :: q) = b.turn + rotation q by simp [rotation]] at he
    omega
  have hg : Face (a :: (p ++ b :: q)) := by rw [← h]; exact hf.rotate
  refine ⟨⟨a, p, b, q, hg, hn, h', hq⟩, ?_⟩
  change (↑(a :: (p ++ b :: q)) : Multiset Step) = _
  rw [← h]
  exact Multiset.coe_eq_coe.mpr (show ((a :: r) ++ l).Perm _ from List.perm_append_comm)

/-- The chosen side heads a quarter turn left of the incoming direction. -/
theorem perpendicular : s.b.edge.dir = s.a.arrive + 1 := by
  obtain ⟨x, hx⟩ := s.face.cycle
  rw [Trace] at hx
  obtain ⟨y, hp, hb⟩ := trace_append.mp hx.2.2
  rw [Trace] at hb
  have h : Trace (s.p ++ [s.b]) s.a.finish s.b.finish :=
    trace_append.mpr ⟨_, hp, hb.1, hb.2.1, rfl⟩
  have he : rotation (s.p ++ [s.b]) = 2 := by
    rw [rotation_append, show rotation [s.b] = s.b.turn by simp [rotation], s.prefix_turn]
  have e := h.heading
  change s.b.edge.dir = s.a.edge.dir + _ at e
  rw [he, (s.a.right s.right).2] at e
  exact e.trans ((by decide : ∀ i : Fin 4, i - 1 + ((2 : ℤ) : Fin 4) = i + 1) _)

/-- Directed chord, from the reflex vertex to the new subdivision point. -/
def chord (w : ℕ) : Dart := ⟨s.a.edge.src, s.a.arrive, w⟩

/-- Portion of the face returning along the reverse chord. -/
def first (w : ℕ) : List Step :=
  ⟨s.a.arrive + 2, s.a.edge⟩ :: (s.p ++
    [⟨s.b.arrive, {s.b.edge with dst := w}⟩, ⟨s.b.edge.dir, (s.chord w).rev⟩])

/-- Portion of the face leaving along the chord. -/
def second (w : ℕ) : List Step :=
  ⟨s.a.arrive, s.chord w⟩ :: ⟨s.a.arrive, {s.b.edge with src := w}⟩ :: s.q

/-- Both new boundaries have signed turn four for any label at the cut. -/
theorem turns (w : ℕ) : rotation (s.first w) = 4 ∧ rotation (s.second w) = 4 := by
  have ht : ∀ i : Fin 4, ons_turnPow (i + 2) (i - 1) = 1 ∧
      ons_turnPow (i + 1) (i + 2) = 1 ∧ ons_turnPow i i = 0 ∧ ons_turnPow i (i + 1) = 1 :=
    by decide
  obtain ⟨h₁, h₂, h₃, h₄⟩ := ht s.a.arrive
  have h := s.prefix_turn
  have h' := s.suffix_turn
  simp only [rotation] at h h'
  simp only [first, second, rotation, List.map_cons, List.map_append, List.map_nil,
    List.sum_cons, List.sum_nil, List.sum_append, chord, Dart.rev]
  simp only [Step.turn, (s.a.right s.right).2, s.perpendicular, h₁, h₂, h₃, h₄] at *
  omega

private theorem cycles (w : ℕ) :
    Trace (s.first w) (s.a.edge.src, s.a.arrive + 2) (s.a.edge.src, s.a.arrive + 2) ∧
    Trace (s.second w) s.a.start s.a.start := by
  obtain ⟨x, hx⟩ := s.face.cycle
  rw [Trace] at hx
  obtain ⟨rfl, -, hx⟩ := hx
  obtain ⟨y, hp, hb⟩ := trace_append.mp hx
  rw [Trace] at hb
  obtain ⟨rfl, hn, hq⟩ := hb
  have h : ∀ i : Fin 4, i - 1 ≠ i + 2 + 2 ∧ i + 2 ≠ i + 1 + 2 ∧
      i ≠ i + 2 ∧ i + 1 ≠ i + 2 := by decide
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h s.a.arrive
  constructor
  · refine ⟨rfl, (s.a.right s.right).2 ▸ h₁, trace_append.mpr ⟨_, hp, ?_⟩⟩
    exact ⟨rfl, hn, rfl, (by change s.a.arrive + 2 ≠ s.b.edge.dir + 2
                             rw [s.perpendicular]; exact h₂), rfl⟩
  · exact ⟨rfl, h₃, rfl, (by change s.b.edge.dir ≠ s.a.arrive + 2
                             rw [s.perpendicular]; exact h₄), hq⟩

/-- Inserting a fresh subdivision vertex gives two simple faces. -/
theorem faces (hw : w ∉ bases s.original) : Face (s.first w) ∧ Face (s.second w) := by
  obtain ⟨h₁, h₂⟩ := s.cycles w
  obtain ⟨ha, hb⟩ := s.turns w
  refine ⟨⟨⟨_, h₁⟩, ?_, Or.inl ha⟩, ⟨⟨_, h₂⟩, ?_, Or.inl hb⟩⟩
  all_goals
    have ht := s.face.simple
    simp only [original, first, second, chord, Dart.rev, bases, List.map_cons,
      List.map_append, List.map_nil, List.nodup_cons, List.nodup_append,
      List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil,
      List.nodup_nil] at hw ht ⊢
    grind

end Slit

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
