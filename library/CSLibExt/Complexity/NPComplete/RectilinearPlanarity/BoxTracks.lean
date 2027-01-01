/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.BoxPaths
public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.MeshBalance
import Mathlib.Tactic.Choose

/-!
# Extracting a balanced assignment from the link devices

The path marks are private to each link. Taking the two marked arcs
for every link therefore gives a system of tracks. With two layers
of padding the frame values and the outer cell circulations vanish.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity.Mesh

/-- Link weights at most two on the mesh, zero whenever either
coordinate of the starting vertex is within one unit of the frame. -/
structure Padded (m : Mesh) (k : Link → ℕ) : Prop where
  /-- Each weight is in the device range. -/
  small : ∀ e ∈ m.links, k e ≤ 2
  /-- Padding measured at the initial endpoint. -/
  blank : ∀ e ∈ m.links,
    e.1.1 ≤ 1 ∨ e.1.2 ≤ 1 ∨ m.w ≤ e.1.1 + 1 ∨ m.h ≤ e.1.2 + 1 → k e = 0

/-- All the pieces for the weights on the mesh have marked segments. -/
def Draws (m : Mesh) (k : Link → ℕ) (p : Plot Label) :=
  ∀ e ∈ m.links, Drawn p e (k e)

variable {m : Mesh} {k : Link → ℕ} {p : Plot Label} {q : Link → ℤ}

/-- The endpoints of each positive link are mesh vertices. -/
theorem ends {e : Link} (he : e ∈ m.links) : e.1 ∈ m.points ∧ tip e ∈ m.points := by
  rcases e with ⟨⟨x,y⟩, _ | _⟩
  · have h := mem_east.mp he
    simp [points, tip]
    omega
  · have h := mem_north.mp he
    simp [points, tip]
    omega

/-- If all link devices are drawn, every primary vertex in the mesh
has its own diagonal mark. -/
theorem Draws.pin (h : m.Draws k p) {v} (hv : v ∈ m.points) : p.Pin (baseLabel v) := by
  have endsPin (e) (he : e ∈ m.links) :
      p.Pin (baseLabel e.1) ∧ p.Pin (baseLabel (tip e)) := by
    have ht := h e he
    by_cases hz : k e = 0
    · obtain ⟨_, hl⟩ := ht (baseLabel e.1, baseLabel (tip e)) (by simp [pieces, hz])
      exact ⟨hl.src, hl.dst⟩
    obtain ⟨_, hs⟩ := ht (baseLabel e.1, post e 0) (by simp [pieces, hz])
    refine ⟨hs.src, ?_⟩
    by_cases hu : k e = 1
    · obtain ⟨_, hl⟩ := ht (post e 2, baseLabel (tip e)) (by simp [pieces, hu])
      exact hl.dst
    · obtain ⟨_, hl⟩ := ht (post e 1, baseLabel (tip e)) (by simp [pieces, hz, hu])
      exact hl.dst
  obtain ⟨x, y⟩ := v
  have hv : x ≤ m.w ∧ y ≤ m.h := by simpa [points] using hv
  cases x with
  | zero => exact (endsPin (east 0 y) (mem_east.mpr ⟨m.wide, hv.2⟩)).1
  | succ x => exact (endsPin (east x y) (mem_east.mpr hv)).2

private theorem Padded.balance (hp : m.Padded k) (g : Tracks m q)
    (hu : ∀ e ∈ m.links, (q e).natAbs = k e) : m.Balanced q := by
  have hz (e) (he : e ∈ m.links) (ha : e.1.1 ≤ 1 ∨ e.1.2 ≤ 1 ∨
      m.w ≤ e.1.1 + 1 ∨ m.h ≤ e.1.2 + 1) : q e = 0 := by
    have := (hu _ he).trans (hp.blank _ he ha)
    omega
  apply g.balanced
  · intro e he
    have := hu _ he
    have := hp.small _ he
    rw [abs_le]
    omega
  · intro x hx
    exact ⟨hz _ (mem_east.mpr ⟨hx, Nat.zero_le _⟩) (by simp [east]),
      hz _ (mem_east.mpr ⟨hx, le_rfl⟩) (by simp [east])⟩
  · intro y hy
    exact ⟨hz _ (mem_north.mpr ⟨Nat.zero_le _, hy⟩) (by simp [north]),
      hz _ (mem_north.mpr ⟨le_rfl, hy⟩) (by simp [north])⟩
  · intro x hx y hy hh
    rw [curl, hz _ (mem_east.mpr ⟨hx, hy.le⟩) (by simp [east]; omega),
      hz (north (x+1) y) (mem_north.mpr ⟨hx, hy⟩) (by simp [north]; omega),
      hz (east x (y+1)) (mem_east.mpr ⟨hx, hy⟩) (by simp [east]; omega),
      hz _ (mem_north.mpr ⟨hx.le, hy⟩) (by simp [north]; omega)]
    rfl

/-- A drawing of the pieces of a padded mesh yields balanced integer
turn sums of the prescribed absolute weights on every link. -/
theorem Draws.sign (h : m.Draws k p) (hp : m.Padded k) :
    ∃ q, m.Balanced q ∧ ∀ e ∈ m.links, (q e).natAbs = k e := by
  choose! i j q hs using fun e he => (h e he).path (hp.small e he)
  have hq := fun e he => (hs e he).2
  refine ⟨q, hp.balance ?_ hq, hq⟩
  refine ⟨p.atSite ∘ baseLabel, fun e => {z | LinkMark e (p.mark z)}, i, j,
    ?_, ?_, ?_, fun e he => (hs e he).1.pos, fun e he => (hs e he).1.neg⟩
  · intro u hu v hv he
    exact Sum.inl.inj ((h.pin hu).inj (h.pin hv) he)
  · intro v hv e _ hz
    change LinkMark e (p.mark (p.atSite (baseLabel v))) at hz
    rw [h.pin hv] at hz
    exact LinkMark.clear _ _ hz
  · exact fun e _ d _ hne => Set.disjoint_left.mpr fun _ ha hb =>
      hne (LinkMark.unique ha hb)

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity.Mesh
