/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.Seal
import Mathlib.Tactic.FinCases

/-!
# The grid mesh

The mesh of a grid of `W × H` cells: a wall per grid vertex, per grid edge and per incidence. Its
cells form a system of faces. With at least two rows and columns of cells, the grid minus the
corners of a cell is connected, so the edges off the sides of a cell are linked; in a drawing
without points with two odd coordinates, the sides of the cells are then disjoint.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal

open MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition

/- Edges of the grid mesh: `(p, false)` from `p` to the right, `(p, true)` from `p` up. -/
def gEnds (e : (ℕ × ℕ) × Bool) : (ℕ × ℕ) × (ℕ × ℕ) :=
  if e.2 then (e.1, (e.1.1, e.1.2 + 1)) else (e.1, (e.1.1 + 1, e.1.2))

/- The walls of a grid mesh with `W × H` cells. -/
def gOk (W H : ℕ) : MWall (ℕ × ℕ) ((ℕ × ℕ) × Bool) → Prop
  | .vert z => z.1 ≤ W ∧ z.2 ≤ H
  | .edge e => if e.2 then e.1.1 ≤ W ∧ e.1.2 < H else e.1.1 < W ∧ e.1.2 ≤ H
  | .conn z e => (if e.2 then e.1.1 ≤ W ∧ e.1.2 < H else e.1.1 < W ∧ e.1.2 ≤ H) ∧
      (z = (gEnds e).1 ∨ z = (gEnds e).2)

/- Cells of the grid. -/
abbrev Cell (W H : ℕ) : Type := {c : ℕ × ℕ // c.1 < W ∧ c.2 < H}

/- The corners of a cell, counterclockwise from the lower left one. -/
def cCx (c : ℕ × ℕ) : Fin 4 → ℕ × ℕ :=
  ![c, (c.1 + 1, c.2), (c.1 + 1, c.2 + 1), (c.1, c.2 + 1)]

/- The sides of a cell: bottom, right, top, left. -/
def cCe (c : ℕ × ℕ) : Fin 4 → (ℕ × ℕ) × Bool :=
  ![(c, false), ((c.1 + 1, c.2), true), ((c.1, c.2 + 1), false), (c, true)]

theorem cCx_inj (c : ℕ × ℕ) : Function.Injective (cCx c) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [cCx, Prod.ext_iff]

theorem cCe_inj (c : ℕ × ℕ) : Function.Injective (cCe c) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [cCe, Prod.ext_iff]

namespace MeshDrawing

/- The faces of a mesh drawing of the grid. -/
def gridSys {W H : ℕ} (D : MeshDrawing (ℕ × ℕ) ((ℕ × ℕ) × Bool)) (hD : D.ok = gOk W H) :
    FaceSys D gEnds (Cell W H) where
  cx c := cCx c.1
  ce c := cCe c.1
  hx c := cCx_inj c.1
  he c := cCe_inj c.1
  J c i := by
    fin_cases i <;> simp [Joins, gEnds, cCx, cCe, Prod.ext_iff]
  hok c i := by
    obtain ⟨⟨a, b⟩, h1, h2⟩ := c
    rw [hD]
    fin_cases i <;> simp [gOk, gEnds, cCe] at * <;> omega
  hov c i := by
    obtain ⟨⟨a, b⟩, h1, h2⟩ := c
    rw [hD]
    fin_cases i <;> simp [gOk, cCx] at * <;> omega

end MeshDrawing

/- Grid vertices off the corners of the cell `(a, b)`. -/
private def VOk (W H a b : ℕ) (z : ℕ × ℕ) : Prop :=
  z.1 ≤ W ∧ z.2 ≤ H ∧ ¬ ((z.1 = a ∨ z.1 = a + 1) ∧ (z.2 = b ∨ z.2 = b + 1))

/- Neighbouring grid vertices off the corners of the cell `(a, b)`. -/
private def VRel (W H a b : ℕ) (z z' : ℕ × ℕ) : Prop :=
  VOk W H a b z ∧ VOk W H a b z' ∧ GridAdj z z'

private theorem vrel_symm {W H a b : ℕ} {z z' : ℕ × ℕ}
    (h : VRel W H a b z z') : VRel W H a b z' z :=
  ⟨h.2.1, h.1, by have := h.2.2; simp only [GridAdj] at this ⊢; omega⟩

private theorem line_h {W H a b y : ℕ} : ∀ n x, (∀ t ≤ n, VOk W H a b (x + t, y)) →
    Relation.ReflTransGen (VRel W H a b) (x, y) (x + n, y) := by
  intro n
  induction n with
  | zero => intro x _; exact Relation.ReflTransGen.refl
  | succ n ih =>
    intro x h
    refine (ih x fun t ht => h t (by omega)).tail ⟨h n (by omega), h (n + 1) le_rfl, ?_⟩
    right; exact ⟨rfl, .inl (by omega)⟩

private theorem line_v {W H a b x : ℕ} : ∀ n y, (∀ t ≤ n, VOk W H a b (x, y + t)) →
    Relation.ReflTransGen (VRel W H a b) (x, y) (x, y + n) := by
  intro n
  induction n with
  | zero => intro y _; exact Relation.ReflTransGen.refl
  | succ n ih =>
    intro y h
    refine (ih y fun t ht => h t (by omega)).tail ⟨h n (by omega), h (n + 1) le_rfl, ?_⟩
    left; exact ⟨rfl, .inl (by omega)⟩

private theorem rtg_symm {W H a b : ℕ} {z z' : ℕ × ℕ}
    (h : Relation.ReflTransGen (VRel W H a b) z z') :
    Relation.ReflTransGen (VRel W H a b) z' z := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h' ih => exact Relation.ReflTransGen.head (vrel_symm h') ih

/- **The grid minus the corners of a cell is connected**, if it has at least two rows and two
columns of cells: every other vertex is joined to a fixed one. -/
private theorem grid_conn {W H a b : ℕ} (hW : 2 ≤ W) (hH : 2 ≤ H) (ha : a < W) (hb : b < H)
    {z : ℕ × ℕ} (hz : VOk W H a b z) :
    Relation.ReflTransGen (VRel W H a b) z (0, if 1 ≤ b then 0 else H) := by
  obtain ⟨x, y⟩ := z
  set R := if 1 ≤ b then 0 else H with hR
  have hRb : R ≠ b ∧ R ≠ b + 1 ∧ R ≤ H := by
    simp only [hR]; split_ifs <;> omega
  -- the free row `R`
  have rowR : ∀ x', x' ≤ W → Relation.ReflTransGen (VRel W H a b) (x', R) (0, R) := by
    intro x' hx'
    have := line_h (W := W) (H := H) (a := a) (b := b) (y := R) x' 0 (fun t ht => by
      refine ⟨by omega, hRb.2.2, ?_⟩; simp only; omega)
    simpa using rtg_symm this
  -- a free column from `(x', y')` to row `R`
  have colR : ∀ x' y', x' ≤ W → y' ≤ H → (x' ≠ a ∧ x' ≠ a + 1 ∨
      (y' < b ∧ R < b) ∨ (b + 1 < y' ∧ b + 1 < R)) →
      Relation.ReflTransGen (VRel W H a b) (x', y') (x', R) := by
    intro x' y' hx' hy' hfree
    rcases Nat.le_total y' R with h | h
    · obtain ⟨n, hn⟩ : ∃ n, R = y' + n := ⟨R - y', by omega⟩
      rw [hn]
      exact line_v n y' fun t ht => ⟨hx', by omega, by simp only; omega⟩
    · obtain ⟨n, hn⟩ : ∃ n, y' = R + n := ⟨y' - R, by omega⟩
      rw [hn]
      exact rtg_symm (line_v n R fun t ht => ⟨hx', by omega, by simp only; omega⟩)
  obtain ⟨hx, hy, hc⟩ := hz
  simp only at hx hy hc
  by_cases hxa : x ≠ a ∧ x ≠ a + 1
  · exact (colR x y hx hy (.inl hxa)).trans (rowR x hx)
  · -- `x` is a corner column: `y` is off the corner rows
    have hy' : y ≠ b ∧ y ≠ b + 1 := by omega
    by_cases hside : (y < b ∧ R < b) ∨ (b + 1 < y ∧ b + 1 < R)
    · exact (colR x y hx hy (.inr hside)).trans (rowR x hx)
    · -- move sideways in row `y` to a free column first
      set x' := if 1 ≤ a then a - 1 else a + 2
      have hx' : x' ≤ W ∧ x' ≠ a ∧ x' ≠ a + 1 := by simp only [x']; split_ifs <;> omega
      have side : Relation.ReflTransGen (VRel W H a b) (x, y) (x', y) := by
        rcases Nat.le_total x x' with h | h
        · obtain ⟨n, hn⟩ : ∃ n, x' = x + n := ⟨x' - x, by omega⟩
          rw [hn]; exact line_h n x fun t ht => ⟨by omega, hy, by simp only; omega⟩
        · obtain ⟨n, hn⟩ : ∃ n, x = x' + n := ⟨x - x', by omega⟩
          rw [hn]; exact rtg_symm (line_h n x' fun t ht => ⟨by omega, hy, by simp only; omega⟩)
      exact (side.trans (colR x' y hx'.1 hy (.inl hx'.2))).trans (rowR x' hx'.1)

namespace MeshDrawing

variable {W H : ℕ} {D : MeshDrawing (ℕ × ℕ) ((ℕ × ℕ) × Bool)} (hD : D.ok = gOk W H)

private theorem grid_corner (F : Cell W H) (z : ℕ × ℕ) :
    (gridSys D hD).Corner F z ↔ (z.1 = F.1.1 ∨ z.1 = F.1.1 + 1) ∧
      (z.2 = F.1.2 ∨ z.2 = F.1.2 + 1) := by
  obtain ⟨⟨a, b⟩, -⟩ := F
  simp only [FaceSys.Corner, gridSys]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [cCx]
  · rintro ⟨h1 | h1, h2 | h2⟩
    · exact ⟨0, by simp [cCx, Prod.ext_iff, h1, h2]⟩
    · exact ⟨3, by simp [cCx, Prod.ext_iff, h1, h2]⟩
    · exact ⟨1, by simp [cCx, Prod.ext_iff, h1, h2]⟩
    · exact ⟨2, by simp [cCx, Prod.ext_iff, h1, h2]⟩

private theorem grid_isEdge (F : Cell W H) (e : (ℕ × ℕ) × Bool) :
    (gridSys D hD).IsEdge F e ↔ e = (F.1, false) ∨ e = ((F.1.1 + 1, F.1.2), true) ∨
      e = ((F.1.1, F.1.2 + 1), false) ∨ e = (F.1, true) := by
  simp only [FaceSys.IsEdge, gridSys]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [cCe]
  · rintro (h | h | h | h)
    · exact ⟨0, by simp [cCe, h]⟩
    · exact ⟨1, by simp [cCe, h]⟩
    · exact ⟨2, by simp [cCe, h]⟩
    · exact ⟨3, by simp [cCe, h]⟩

/- One step of `EdgeRel` at a corner `i + 1` of a cell `c` that is no corner of `F`. -/
private theorem grid_step (F : Cell W H) (c : ℕ × ℕ) (hc : c.1 < W ∧ c.2 < H) (i : Fin 4)
    (hz : ¬ ((cCx c (i + 1)).1 = F.1.1 ∨ (cCx c (i + 1)).1 = F.1.1 + 1) ∨
      ¬ ((cCx c (i + 1)).2 = F.1.2 ∨ (cCx c (i + 1)).2 = F.1.2 + 1)) :
    (gridSys D hD).EdgeRel F (cCe c i) (cCe c (i + 1)) := by
  refine ⟨⟨c, hc⟩, i, fun h => ?_, .inl ⟨rfl, rfl⟩⟩
  rw [grid_corner] at h
  simp only [gridSys] at h
  tauto

/- A valid edge of the grid. -/
private def ValidE (W H : ℕ) (e : (ℕ × ℕ) × Bool) : Prop :=
  if e.2 then e.1.1 ≤ W ∧ e.1.2 < H else e.1.1 < W ∧ e.1.2 ≤ H

private theorem edgeRel_symm {F : Cell W H} {f g : (ℕ × ℕ) × Bool}
    (h : (gridSys D hD).EdgeRel F f g) : (gridSys D hD).EdgeRel F g f := by
  obtain ⟨F', i, hc, h | h⟩ := h
  · exact ⟨F', i, hc, .inr ⟨h.1, h.2⟩⟩
  · exact ⟨F', i, hc, .inl ⟨h.1, h.2⟩⟩

private theorem rtg_edge_symm {F : Cell W H} {f g : (ℕ × ℕ) × Bool}
    (h : Relation.ReflTransGen ((gridSys D hD).EdgeRel F) f g) :
    Relation.ReflTransGen ((gridSys D hD).EdgeRel F) g f := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h' ih => exact Relation.ReflTransGen.head (edgeRel_symm hD h') ih

/- **All edges at a vertex off the corners of `F` are linked** to a chosen one. -/
private theorem star (hW : 1 ≤ W) (hH : 1 ≤ H) (F : Cell W H) {z : ℕ × ℕ}
    (hz : VOk W H F.1.1 F.1.2 z) {f : (ℕ × ℕ) × Bool} (hf : ValidE W H f)
    (hzf : z = (gEnds f).1 ∨ z = (gEnds f).2) :
    Relation.ReflTransGen ((gridSys D hD).EdgeRel F) f
      (if z.2 < H then (z, true) else ((z.1, z.2 - 1), true)) := by
  obtain ⟨x, y⟩ := z
  obtain ⟨hx, hy, hc⟩ := hz
  simp only at hx hy hc
  have nc : ∀ p : ℕ × ℕ, p = (x, y) → ¬ (p.1 = F.1.1 ∨ p.1 = F.1.1 + 1) ∨
      ¬ (p.2 = F.1.2 ∨ p.2 = F.1.2 + 1) := by
    rintro p rfl; simp only; tauto
  -- the four steps around `(x, y)`
  have s1 : x < W → y < H → (gridSys D hD).EdgeRel F ((x, y), true) ((x, y), false) := by
    intro h1 h2
    have := grid_step hD F (x, y) ⟨h1, h2⟩ 3 (nc _ (by simp [cCx]))
    simpa [cCe] using this
  have s2 : 1 ≤ x → y < H → (gridSys D hD).EdgeRel F ((x - 1, y), false) ((x, y), true) := by
    intro h1 h2
    have := grid_step hD F (x - 1, y) ⟨by omega, h2⟩ 0
      (nc _ (by simp [cCx]; omega))
    simp only [cCe, Matrix.cons_val_zero, zero_add, Matrix.cons_val_one] at this
    rwa [show x - 1 + 1 = x by omega] at this
  have s3 : 1 ≤ x → 1 ≤ y → (gridSys D hD).EdgeRel F ((x, y - 1), true) ((x - 1, y), false) := by
    intro h1 h2
    have := grid_step hD F (x - 1, y - 1) ⟨by omega, by omega⟩ 1
      (nc _ (by simp [cCx]; omega))
    simp only [cCe] at this
    rw [show x - 1 + 1 = x by omega, show y - 1 + 1 = y by omega] at this
    simpa using this
  have s4 : x < W → 1 ≤ y → (gridSys D hD).EdgeRel F ((x, y), false) ((x, y - 1), true) := by
    intro h1 h2
    have := grid_step hD F (x, y - 1) ⟨h1, by omega⟩ 2
      (nc _ (by simp [cCx]; omega))
    simp only [cCe] at this
    rw [show y - 1 + 1 = y by omega] at this
    simpa using this
  have one : ∀ {f g}, (gridSys D hD).EdgeRel F f g →
    Relation.ReflTransGen ((gridSys D hD).EdgeRel F) f g :=
    fun h => Relation.ReflTransGen.single h
  have one' : ∀ {f g}, (gridSys D hD).EdgeRel F f g →
    Relation.ReflTransGen ((gridSys D hD).EdgeRel F) g f :=
    fun h => Relation.ReflTransGen.single (edgeRel_symm hD h)
  -- the incident edge
  obtain ⟨⟨p1, p2⟩, d⟩ := f
  cases d with
  | false =>
    simp only [ValidE, gEnds, Bool.false_eq_true, ite_false] at hf hzf
    rcases hzf with h | h <;> simp only [Prod.mk.injEq] at h
    · -- right of the vertex
      have e : ((p1, p2), false) = (((x, y), false) : (ℕ × ℕ) × Bool) := by
        rw [show p1 = x by omega, show p2 = y by omega]
      rw [e]
      split_ifs with hyH
      · exact one' (s1 (by omega) hyH)
      · exact one (s4 (by omega) (by omega))
    · -- left of the vertex
      have e : ((p1, p2), false) = (((x - 1, y), false) : (ℕ × ℕ) × Bool) := by
        rw [show p1 = x - 1 by omega, show p2 = y by omega]
      rw [e]
      split_ifs with hyH
      · exact one (s2 (by omega) hyH)
      · exact one' (s3 (by omega) (by omega))
  | true =>
    simp only [ValidE, gEnds, ite_true] at hf hzf
    rcases hzf with h | h <;> simp only [Prod.mk.injEq] at h
    · -- up from the vertex
      have e : ((p1, p2), true) = (((x, y), true) : (ℕ × ℕ) × Bool) := by
        rw [show p1 = x by omega, show p2 = y by omega]
      rw [e, ite_eq_left (by omega)]
    · -- down from the vertex
      have e : ((p1, p2), true) = (((x, y - 1), true) : (ℕ × ℕ) × Bool) := by
        rw [show p1 = x by omega, show p2 = y - 1 by omega]
      rw [e]
      split_ifs with hyH
      · rcases Nat.lt_or_ge x W with hpW | hpW
        · exact (one' (s4 hpW (by omega))).trans (one' (s1 hpW hyH))
        · exact (one (s3 (by omega) (by omega))).trans (one (s2 (by omega) hyH))
      · exact Relation.ReflTransGen.refl

/- The chosen edge at a vertex. -/
private def hub (H : ℕ) (z : ℕ × ℕ) : (ℕ × ℕ) × Bool :=
    if z.2 < H then (z, true) else ((z.1, z.2 - 1), true)

private theorem hub_step (hW : 1 ≤ W) (hH : 1 ≤ H) (F : Cell W H) {z z' : ℕ × ℕ}
    (h : VRel W H F.1.1 F.1.2 z z') :
    Relation.ReflTransGen ((gridSys D hD).EdgeRel F) (hub H z) (hub H z') := by
  obtain ⟨hz, hz', hadj⟩ := h
  obtain ⟨e, he, h1, h2⟩ : ∃ e, ValidE W H e ∧ (z = (gEnds e).1 ∨ z = (gEnds e).2) ∧
      (z' = (gEnds e).1 ∨ z' = (gEnds e).2) := by
    obtain ⟨x, y⟩ := z
    obtain ⟨x', y'⟩ := z'
    obtain ⟨b1, b2, -⟩ := hz
    obtain ⟨b1', b2', -⟩ := hz'
    simp only [GridAdj] at hadj b1 b2 b1' b2'
    rcases hadj with ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩
    · exact ⟨((x, y), true), by simp [ValidE]; omega, .inl rfl, .inr (by simp [gEnds]; omega)⟩
    · exact ⟨((x, y'), true), by simp [ValidE]; omega, .inr (by simp [gEnds]; omega), .inl rfl⟩
    · exact ⟨((x, y), false), by simp [ValidE]; omega, .inl rfl, .inr (by simp [gEnds]; omega)⟩
    · exact ⟨((x', y), false), by simp [ValidE]; omega, .inr (by simp [gEnds]; omega), .inl rfl⟩
  exact (rtg_edge_symm hD (star hD hW hH F hz he h1)).trans (star hD hW hH F hz' he h2)

private theorem hub_rtg (hW : 1 ≤ W) (hH : 1 ≤ H) (F : Cell W H) {z z' : ℕ × ℕ}
    (h : Relation.ReflTransGen (VRel W H F.1.1 F.1.2) z z') :
    Relation.ReflTransGen ((gridSys D hD).EdgeRel F) (hub H z) (hub H z') := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h' ih => exact ih.trans (hub_step hD hW hH F h')

private theorem cell_edge_valid (c : Cell W H) (i : Fin 4) : ValidE W H (cCe c.1 i) := by
  obtain ⟨⟨a, b⟩, h1, h2⟩ := c
  fin_cases i <;> simp [ValidE, cCe] <;> omega

private theorem edge_of_corners (a b : ℕ) (e : (ℕ × ℕ) × Bool)
    (h1 : ((gEnds e).1.1 = a ∨ (gEnds e).1.1 = a + 1) ∧ ((gEnds e).1.2 = b ∨ (gEnds e).1.2 = b + 1))
    (h2 : ((gEnds e).2.1 = a ∨ (gEnds e).2.1 = a + 1) ∧ ((gEnds e).2.2 = b ∨ (gEnds e).2.2 = b + 1))
      :
    e = ((a, b), false) ∨ e = ((a + 1, b), true) ∨ e = ((a, b + 1), false) ∨
      e = ((a, b), true) := by
  obtain ⟨⟨p, q⟩, d⟩ := e
  cases d <;> simp only [gEnds, Bool.false_eq_true, ite_false, ite_true] at h1 h2
  · have hp : p = a := by omega
    subst hp
    rcases h1.2 with rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr (.inl rfl))
  · have hq : q = b := by omega
    subst hq
    rcases h1.1 with rfl | rfl
    · exact .inr (.inr (.inr rfl))
    · exact .inr (.inl rfl)

/- An edge of a cell that is not a side of `F` has an end off the corners of `F`. -/
private theorem endpoint_off (F : Cell W H) (c : Cell W H) (i : Fin 4)
    (hf : ¬ (gridSys D hD).IsEdge F (cCe c.1 i)) :
    ∃ z, VOk W H F.1.1 F.1.2 z ∧ (z = (gEnds (cCe c.1 i)).1 ∨ z = (gEnds (cCe c.1 i)).2) := by
  have hv := cell_edge_valid c i
  have bnd : ((gEnds (cCe c.1 i)).1.1 ≤ W ∧ (gEnds (cCe c.1 i)).1.2 ≤ H) ∧
      ((gEnds (cCe c.1 i)).2.1 ≤ W ∧ (gEnds (cCe c.1 i)).2.2 ≤ H) := by
    generalize cCe c.1 i = e at hv ⊢
    obtain ⟨⟨p, q⟩, d⟩ := e
    cases d <;> simp only [ValidE, gEnds, Bool.false_eq_true, ite_false, ite_true] at hv ⊢ <;> omega
  by_cases c1 : ((gEnds (cCe c.1 i)).1.1 = F.1.1 ∨ (gEnds (cCe c.1 i)).1.1 = F.1.1 + 1) ∧
      ((gEnds (cCe c.1 i)).1.2 = F.1.2 ∨ (gEnds (cCe c.1 i)).1.2 = F.1.2 + 1)
  · by_cases c2 : ((gEnds (cCe c.1 i)).2.1 = F.1.1 ∨ (gEnds (cCe c.1 i)).2.1 = F.1.1 + 1) ∧
        ((gEnds (cCe c.1 i)).2.2 = F.1.2 ∨ (gEnds (cCe c.1 i)).2.2 = F.1.2 + 1)
    · exact absurd ((grid_isEdge hD F _).mpr (edge_of_corners _ _ _ c1 c2)) hf
    · exact ⟨_, ⟨bnd.2.1, bnd.2.2, c2⟩, .inr rfl⟩
  · exact ⟨_, ⟨bnd.1.1, bnd.1.2, c1⟩, .inl rfl⟩

/- **The edges off the sides of a cell are linked**, if the grid has at least two rows and two
columns of cells. -/
private theorem grid_conn_edges (hW : 2 ≤ W) (hH : 2 ≤ H) (F F1 : Cell W H) (i1 : Fin 4)
    (F2 : Cell W H)
    (i2 : Fin 4) (h1 : ¬ (gridSys D hD).IsEdge F (cCe F1.1 i1))
    (h2 : ¬ (gridSys D hD).IsEdge F (cCe F2.1 i2)) :
    Relation.ReflTransGen ((gridSys D hD).EdgeRel F) (cCe F1.1 i1) (cCe F2.1 i2) := by
  obtain ⟨z1, hz1, e1⟩ := endpoint_off hD F F1 i1 h1
  obtain ⟨z2, hz2, e2⟩ := endpoint_off hD F F2 i2 h2
  have s1 := star hD (by omega) (by omega) F hz1 (cell_edge_valid F1 i1) e1
  have s2 := star hD (by omega) (by omega) F hz2 (cell_edge_valid F2 i2) e2
  have c1 := grid_conn hW hH F.2.1 F.2.2 hz1
  have c2 := grid_conn hW hH F.2.1 F.2.2 hz2
  have k1 := hub_rtg hD (by omega) (by omega) F c1
  have k2 := hub_rtg hD (by omega) (by omega) F c2
  exact ((s1.trans k1).trans (rtg_edge_symm hD k2)).trans (rtg_edge_symm hD s2)

private theorem grid_dist (F F' : Cell W H) (hFF : F ≠ F') : ∃ j,
    ¬ (gridSys D hD).IsEdge F' (cCe F.1 j) := by
  by_contra hno
  push Not at hno
  have h0 := (grid_isEdge hD F' _).mp (hno 0)
  have h2 := (grid_isEdge hD F' _).mp (hno 2)
  apply hFF
  obtain ⟨⟨a, b⟩, ha⟩ := F
  obtain ⟨⟨a', b'⟩, ha'⟩ := F'
  simp only [cCe, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    Prod.mk.injEq, Bool.false_eq_true, and_false, and_true, false_or, or_false] at h0 h2
  apply Subtype.ext
  simp only [Prod.mk.injEq]
  omega

/- **The cells of a grid drawing form a good system**, if the grid has at least two rows and two
columns of cells and no point of a wall has two odd coordinates. -/
theorem grid_good (hW : 2 ≤ W) (hH : 2 ≤ H)
    (hpar : ∀ w, D.ok w → ∀ c ∈ D.wall w, ¬ OddOdd c) : (gridSys D hD).Good where
  conn F F1 i1 F2 i2 h1 h2 := grid_conn_edges hD hW hH F F1 i1 F2 i2 h1 h2
  ne F := by
    obtain ⟨F', hF'⟩ : ∃ F' : Cell W H, F' ≠ F := by
      by_cases h : F.1 = (0, 0)
      · exact ⟨⟨(1, 0), by omega, by omega⟩, fun e => by
          have := congrArg Subtype.val e; rw [h] at this; simp at this⟩
      · exact ⟨⟨(0, 0), by omega, by omega⟩, fun e => h (congrArg Subtype.val e).symm⟩
    obtain ⟨j, hj⟩ := grid_dist hD F' F hF'
    have hg := FaceSys.gend_mem (D := D) ((gridSys D hD).inc F' j).1 ((gridSys D hD).hok F' j).1
      ((gridSys D hD).hok F' j).2 (z := (gEnds ((gridSys D hD).ce F' j)).1) (.inl rfl)
    exact ⟨_, (gridSys D hD).gam_rest F' j hj _ hg⟩
  dist F F' h := grid_dist hD F F' h
  par F c hc := by
    obtain ⟨k, hk⟩ := (gridSys D hD).mem_loop.mp hc
    exact hpar _ ((gridSys D hD).wall_ok F k) c ((gridSys D hD).arc_sub F k c hk)

end MeshDrawing

end MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal
