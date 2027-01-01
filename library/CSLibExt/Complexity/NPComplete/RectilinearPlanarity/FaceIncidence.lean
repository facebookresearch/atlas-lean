/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Compass
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Incidence conditions for a disk with a rectangular frame

Each face is given by its cyclic list of sides, including the
exterior face with the opposite orientation. Reversal exchanges
the two incidences of each edge. A vertex contributes each of its
four quadrants once. We count directed incidences in the Euler
identity, so that each edge contributes two.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
open scoped Fin.CommRing

/-- All steps in the boundary lists, counted with multiplicities. -/
def steps (F : Multiset (List Step)) : Multiset Step := F.bind fun l => ↑l

/-- Directed edge incidences in the boundary lists. -/
def darts (F : Multiset (List Step)) : Multiset Dart := (steps F).map Step.edge

/-- The four quadrants at a vertex in compass order. -/
def quadrants (v : ℕ) : Multiset (ℕ × Fin 4) :=
  {(v, 0), (v, 1), (v, 2), (v, 3)}

/-- One for a step with a negative turn and zero otherwise. -/
def Step.reflex (a : Step) : ℕ := if a.turn < 0 then 1 else 0

/-- Number of negative turns on the faces, including the exterior. -/
def reflexCount (F : Multiset (List Step)) : ℕ := ((steps F).map Step.reflex).sum

/-- One for a boundary with rotation minus four and zero for any other list. -/
def exteriorMark (l : List Step) : ℕ := if rotation l = -4 then 1 else 0

/-- Connectivity expressed by constancy of every vertex coloring by
two colors that is constant on edges. -/
def VertexConnected (V : Finset ℕ) (E : Multiset Dart) : Prop :=
  ∀ c : ℕ → Bool, (∀ e ∈ E, c e.src = c e.dst) → ∃ b, ∀ v ∈ V, c v = b

/-- Incidence and angle data for an abstract disk, with simple face
boundaries, one exterior of turn minus four, paired darts, complete
quadrant partitions, connected vertex graph and Euler characteristic
two including the exterior. -/
structure Disk (V : Finset ℕ) (F : Multiset (List Step)) : Prop where
  /-- Each boundary is a simple closed face with its prescribed turns. -/
  face : ∀ l ∈ F, Face l
  /-- Exactly one boundary has the exterior orientation. -/
  exterior : (F.map exteriorMark).sum = 1
  /-- Reversal permutes all directed sides. -/
  paired : (darts F).map Dart.rev = darts F
  /-- Precisely the four quadrants of every listed vertex occur. -/
  cover : (steps F).bind Step.sectors = V.val.bind quadrants
  /-- The vertex graph is connected. -/
  connected : VertexConnected V (darts F)
  /-- Euler's identity, counting directed sides. -/
  euler : 2 * V.card + 2 * F.card = (darts F).card + 4

variable {V : Finset ℕ} {F : Multiset (List Step)} {a : Step} {e : Dart}
  {l : List Step} {v : ℕ}

/-- Characterize the steps by membership in a constituent list. -/
theorem mem_steps : a ∈ steps F ↔ ∃ l ∈ F, a ∈ l := by
  simp only [steps, Multiset.mem_bind, Multiset.mem_coe]

/-- A directed side occurs exactly when a face has a step traversing it. -/
theorem mem_darts : e ∈ darts F ↔ ∃ l ∈ F, ∃ a ∈ l, a.edge = e := by
  simp only [darts, Multiset.mem_map, mem_steps]
  grind

/-- The initial vertex of each step of a disk belongs to its vertex set. -/
theorem Disk.source (h : Disk V F) (ha : a ∈ steps F) : a.edge.src ∈ V := by
  have hm : (a.edge.src, a.edge.dir) ∈ (steps F).bind Step.sectors :=
    Multiset.mem_bind.mpr ⟨a, ha, by simp [Step.sectors]⟩
  rw [h.cover] at hm
  obtain ⟨w, hw, he⟩ := Multiset.mem_bind.mp hm
  simp [quadrants] at he
  change w ∈ V at hw
  grind

/-- Every starting vertex of a face lies in the disk's vertex set. -/
theorem Disk.bases (h : Disk V F) (hl : l ∈ F) (hv : v ∈ bases l) : v ∈ V := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
  exact h.source (mem_steps.mpr ⟨l, hl, ha⟩)

/-- For a step on a face of a disk, a reversed side occurs in a face remaining after
erasing one occurrence of the given face. -/
theorem Disk.mate (h : Disk V F) (hl : l ∈ F) (ha : a ∈ l) :
    ∃ r ∈ F.erase l, ∃ b ∈ r, b.edge = a.edge.rev := by
  have hm : a.edge.rev ∈ (darts F).map Dart.rev :=
    Multiset.mem_map.mpr ⟨a.edge, mem_darts.mpr ⟨l, hl, a, ha, rfl⟩, rfl⟩
  rw [h.paired] at hm
  obtain ⟨r, hr, b, hb, he⟩ := mem_darts.mp hm
  have hn : r ≠ l := by
    rintro rfl
    exact (h.face _ hl).no_reverse ha hb he
  exact ⟨r, (Multiset.mem_erase_of_ne hn).mpr hr, b, hb, he⟩

/-- The four successive headings starting at any `i` list the four quadrants of `v` as a
multiset. -/
theorem quadrants_split (v : ℕ) (i : Fin 4) :
    ({(v, i), (v, i + 1), (v, i + 2), (v, i + 3)} : Multiset (ℕ × Fin 4)) =
      quadrants v := by
  have he : ∀ i : Fin 4, ({i, i + 1, i + 2, i + 3} : Multiset (Fin 4)) = {0, 1, 2, 3} := by
    decide
  simpa [quadrants] using congrArg (Multiset.map (Prod.mk v)) (he i)

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
