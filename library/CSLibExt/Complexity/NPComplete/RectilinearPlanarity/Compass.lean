/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.LatticeUmlaufsatz
public import Mathlib.Data.Multiset.Bind
public import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases

/-!
# Oriented boundaries with prescribed compass directions

A side records the direction of arrival at its starting vertex and
the direction of departure. A trace matches the vertices and headings
at the joins and excludes reversals. A face keeps the region on the
left, so that a left turn uses one quadrant and a right turn uses three.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
open StatMech.Onsager
open scoped Fin.CommRing

/-- A directed side from `src` to `dst` with departure heading `dir`,
using east, north, west, south in that order. -/
structure Dart where
  /-- Starting vertex. -/
  src : ℕ
  /-- Compass heading. -/
  dir : Fin 4
  /-- Ending vertex. -/
  dst : ℕ
  deriving DecidableEq

/-- Traverse a side in the opposite direction. -/
def Dart.rev (e : Dart) : Dart := ⟨e.dst, e.dir + 2, e.src⟩

/-- Reversing a directed side twice recovers the original side. -/
theorem Dart.rev_rev (e : Dart) : e.rev.rev = e := by
  have h : ∀ a : Fin 4, a + 2 + 2 = a := by decide
  simp [rev, h]

/-- One boundary step, including the heading of the preceding side. -/
structure Step where
  /-- Arrival heading at the initial vertex of this step. -/
  arrive : Fin 4
  /-- Side traversed. -/
  edge : Dart
  deriving DecidableEq

namespace Step

/-- Signed quarter turn on entering the side, with zero also used for
a reversal outside a valid trace. -/
def turn (e : Step) : ℤ := ons_turnPow e.arrive e.edge.dir

/-- The vertex and heading just before making this turn. -/
def start (e : Step) : ℕ × Fin 4 := (e.edge.src, e.arrive)

/-- The vertex and heading after traversing the side. -/
def finish (e : Step) : ℕ × Fin 4 := (e.edge.dst, e.edge.dir)

/-- The quadrants occupied on the left of a nonreversing turn. A
quadrant is named by the heading on its clockwise boundary. -/
def sectors (e : Step) : Multiset (ℕ × Fin 4) :=
  (e.edge.src, e.edge.dir) ::ₘ
    if e.turn = 1 then 0 else
      (e.edge.src, e.edge.dir + 1) ::ₘ
        if e.turn = 0 then 0 else {(e.edge.src, e.edge.dir + 2)}

/-- The signed turn is at most one quarter turn. -/
theorem turn_le (e : Step) : e.turn ≤ 1 := by
  exact (by decide : ∀ a b : Fin 4, ons_turnPow a b ≤ 1) e.arrive e.edge.dir

/-- A negative turn is one right turn. -/
theorem right (e : Step) (h : e.turn < 0) :
    e.turn = -1 ∧ e.edge.dir = e.arrive - 1 :=
  (by decide : ∀ a b : Fin 4, ons_turnPow a b < 0 →
    ons_turnPow a b = -1 ∧ b = a - 1) _ _ h

end Step

/-- A list of sides fits from one vertex-heading pair to another,
with all turns nonreversing. -/
def Trace : List Step → ℕ × Fin 4 → ℕ × Fin 4 → Prop
  | [], x, y => x = y
  | a :: t, x, y => x = a.start ∧ a.edge.dir ≠ a.arrive + 2 ∧ Trace t a.finish y

/-- The total signed turn on a list of steps. -/
def rotation (l : List Step) : ℤ := (l.map Step.turn).sum

/-- The list of starting vertices of the sides. -/
def bases (l : List Step) : List ℕ := l.map fun s => s.edge.src

/-- A simple closed trace with total turn four, or a simple closed trace of turn minus
four having only straight and right turns. -/
structure Face (l : List Step) : Prop where
  /-- The walk closes in both vertex and heading. -/
  cycle : ∃ x, Trace l x x
  /-- No starting vertex repeats. -/
  simple : (bases l).Nodup
  /-- Choice of orientation and turn condition. -/
  angle : rotation l = 4 ∨ rotation l = -4 ∧ ∀ e ∈ l, e.turn ≤ 0

variable {a b : Step} {l r : List Step} {x y z : ℕ × Fin 4}

/-- Rotation adds under concatenation, by `List.sum_append`. -/
theorem rotation_append (l r : List Step) : rotation (l ++ r) = rotation l + rotation r := by
  simp [rotation]

/-- Concatenation of traces is equivalent to matching at an intermediate
vertex and heading. -/
theorem trace_append : Trace (l ++ r) x z ↔ ∃ y, Trace l x y ∧ Trace r y z := by
  induction l generalizing x with
  | nil => simp [Trace]
  | cons a l ih =>
    simp only [List.cons_append, Trace, ih]
    grind

/-- The total signed turn takes the initial heading of a trace to
the final heading modulo four. -/
theorem Trace.heading (h : Trace l x y) :
    y.2 = x.2 + (rotation l : Fin 4) := by
  induction l generalizing x with
  | nil =>
    rw [Trace] at h
    simp [rotation, h]
  | cons a l ih =>
    obtain ⟨rfl, ha, ht⟩ := (show x = a.start ∧ _ ∧ _ from h)
    have e : ∀ u v : Fin 4, v ≠ u + 2 → v = u + (ons_turnPow u v : Fin 4) := by decide
    have he : a.finish.2 = a.start.2 + (a.turn : Fin 4) := e _ _ ha
    rw [ih ht, he, add_assoc]
    simp [rotation]

/-- Changing the starting point of a boundary preserves its face
conditions. -/
theorem Face.rotate (h : Face (l ++ r)) : Face (r ++ l) := by
  obtain ⟨x, hx⟩ := h.cycle
  obtain ⟨y, hy, hz⟩ := trace_append.mp hx
  refine ⟨⟨y, trace_append.mpr ⟨x, hz, hy⟩⟩, ?_, ?_⟩
  · simpa only [bases, List.map_append] using List.nodup_append_comm.mp
      (show (bases l ++ bases r).Nodup by simpa [bases] using h.simple)
  · rw [rotation_append, add_comm, ← rotation_append]
    exact h.angle.imp_right fun ⟨h₁, h₂⟩ =>
      ⟨h₁, fun e he => h₂ e (List.mem_append.mpr (List.mem_append.mp he).symm)⟩

/-- A face cannot contain the reverse of any of its own sides. -/
theorem Face.no_reverse (h : Face l) (ha : a ∈ l) (hb : b ∈ l) : b.edge ≠ a.edge.rev := by
  obtain ⟨p, q, rfl⟩ := List.mem_iff_append.mp ha
  have hf : Face (a :: (q ++ p)) := h.rotate
  have hm : b ∈ a :: (q ++ p) := List.mem_append.mp hb |>.elim
    (fun h => List.mem_cons_of_mem _ (List.mem_append_right _ h))
    (fun h => List.mem_append_left _ h)
  generalize q ++ p = t at hf hm
  obtain ⟨x, hx⟩ := hf.cycle
  rw [Trace] at hx
  obtain ⟨rfl, ha, ht⟩ := hx
  have hn := hf.simple
  intro e
  have he : b.edge.src = a.edge.dst := congrArg Dart.src e
  cases t with
  | nil =>
    have h₁ : rotation [a] = a.turn := by simp [rotation]
    rcases hf.angle with h | ⟨h, _⟩
    · have := a.turn_le
      omega
    · have ht := a.right (by omega)
      omega
  | cons c t =>
    rw [Trace] at ht
    have h₁ : a.edge.dst = c.edge.src := congrArg Prod.fst ht.1
    have h₂ : a.edge.dir = c.arrive := congrArg Prod.snd ht.1
    have hv : b = c := by
      apply List.inj_on_of_nodup_map hn hm (by simp)
      exact he.trans h₁
    subst b
    apply ht.2.1
    rw [← h₂]
    exact congrArg Dart.dir e

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
