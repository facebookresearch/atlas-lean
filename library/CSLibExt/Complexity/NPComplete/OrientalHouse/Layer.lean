/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Rectangles

/-!
# Separation of an entire crossing

Fold the vertical seam test down the program, leaving a free margin on
both sides. In the margins route west to the first input, and the last
output to east. The only exposed runs are the four leads.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Crossing

open Tile Logic

/-- Inclusive margins of a stack of layers. -/
def InBand (h : ℤ) (r : Tile.Run) :=
  12 ≤ r.box.lo.1 ∧ r.box.hi.1 ≤ 108 ∧ 0 ≤ r.box.lo.2 ∧ r.box.hi.2 ≤ h ∧
    (r.box.lo.2 = 0 ∨ r.box.hi.2 = h → r.a.1 = r.b.1)

/-- Bounds of the patch, with vertical and horizontal outer contacts. -/
def InPanel (r : Tile.Run) :=
  0 ≤ r.box.lo.1 ∧ r.box.hi.1 ≤ 127 ∧ 0 ≤ r.box.lo.2 ∧ r.box.hi.2 ≤ 1087 ∧
    (r.box.lo.1 = 0 ∨ r.box.hi.1 = 127 → r.a.2 = 544 ∧ r.b.2 = 544) ∧
    (r.box.lo.2 = 0 ∨ r.box.hi.2 = 1087 → r.a.1 = 64 ∧ r.b.1 = 64)

private theorem layer_gap {k : ℕ} {op : Option Op} (h : legal k op) :
    Tile.Run.gaps (layer k op) := by
  rcases op with _ | ⟨j⟩ | ⟨j⟩
  · have ok : ∀ a : Fin 6, legal a.val none → Tile.Run.gaps (layer a.val none) := by
      decide +kernel
    exact ok ⟨k, by simp [legal] at h; omega⟩ h
  · have ok : ∀ a : Fin 5, ∀ b : Fin 4, legal a.val (some (.dup b.val)) →
        Tile.Run.gaps (layer a.val (some (.dup b.val))) := by decide +kernel
    have h' := h
    simp [legal] at h'
    exact ok ⟨k, by omega⟩ ⟨j, by omega⟩ h
  · have ok : ∀ a : Fin 6, ∀ b : Fin 4, legal a.val (some (.nand b.val)) →
        Tile.Run.gaps (layer a.val (some (.nand b.val))) := by decide +kernel
    have h' := h
    simp [legal] at h'
    exact ok ⟨k, by omega⟩ ⟨j, by omega⟩ h

private theorem band (zs : List (ℕ × Option Op)) (h : ∀ z ∈ zs, legal z.1 z.2 = true) :
    Tile.Run.Clean (bands zs) ∧ ∀ r ∈ bands zs, InBand (32 * (zs.length : ℤ)) r := by
  induction zs with
  | nil => exact ⟨Tile.Run.clean rfl rfl, by simp [bands]⟩
  | cons z zs ih =>
    obtain ⟨k, op⟩ := z
    rw [List.forall_mem_cons] at h
    obtain ⟨clean, tail⟩ := ih h.2
    have ok := fits_layer (k := k) (op := op) h.1
    simp only [fitsLayer, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
    have first := Tile.Run.clean ok.1.1.1 (layer_gap h.1)
    have front (r) (hr : r ∈ layer k op) : InBand 32 r := by
      obtain ⟨x, y, a, b⟩ := ok.2 r hr
      refine ⟨x, y, a, b, ?_⟩
      have ends (l t) (h : rim (layer k op) l t) : ¬ (r.a.2 = l ∧ r.b.2 = l) := by
        have e := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 r hr
        rintro ⟨ha, hb⟩
        simp [ha, hb] at e
      have top := ends _ _ ok.1.1.2
      have bot := ends _ _ ok.1.2
      have ax := first.axial _ hr
      simp [Tile.Run.axial, Tile.Run.box] at ax ⊢
      omega
    rw [bands]
    constructor
    · apply first.append (clean.shifted _)
      intro r hr s hs near
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
      have a := front r hr
      have b := tail t ht
      simp [Tile.Box.apart, (Tile.Run.box_shift _ _).1, (Tile.Run.box_shift _ _).2] at near
      simp only [InBand] at a b
      simp only [(Tile.Run.box_shift _ _).1, (Tile.Run.box_shift _ _).2, Prod.snd_add]
      refine ⟨a.2.2.2.2 (.inr (by omega)), ?_, .inl (by omega)⟩
      exact congrArg ((0 : ℤ) + ·) (b.2.2.2.2 (.inl (by omega)))
    rw [List.forall_mem_append]
    constructor
    · intro r hr
      have a := front r hr
      simp only [InBand, List.length_cons, Nat.cast_add, Nat.cast_one] at a ⊢
      omega
    intro r hr
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    have a := tail t ht
    simp only [InBand, List.length_cons, Nat.cast_add, Nat.cast_one,
      (Tile.Run.box_shift _ _).1, (Tile.Run.box_shift _ _).2, Prod.fst_add, Prod.snd_add] at a ⊢
    refine ⟨by omega, by omega, by omega, by omega, fun e => ?_⟩
    exact congrArg ((0 : ℤ) + ·) (a.2.2.2.2 (.inr (by omega)))

/-- The four leads and all instructions of any of the three programs
satisfy the separation and valence requirements of a segment drawing. -/
theorem panel_clean (mask : Option Bool) :
    Tile.Run.Clean (panel mask) ∧ ∀ r ∈ panel mask, InPanel r := by
  obtain ⟨len, -, -, valid, -⟩ := layers_ok mask
  obtain ⟨clean, bound⟩ := band _ valid
  rw [len] at bound
  have ends : ∀ r ∈ leads, InPanel r ∧
      (r.box.hi.2 = 32 ∨ r.box.lo.2 = 1056 → r.a.1 = r.b.1) := by
    unfold InPanel
    decide +kernel
  rw [panel]
  constructor
  · apply (Tile.Run.clean leads_ok.1 (by decide +kernel)).append (clean.shifted _)
    intro r hr s hs near
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    have e := (leads_ok.2 _ hr).2.2.2.2
    have a := bound _ ht
    simp only [InBand, Nat.cast_ofNat] at a
    simp [Tile.Box.apart, (Tile.Run.box_shift _ _).1, (Tile.Run.box_shift _ _).2] at near
    simp only [(Tile.Run.box_shift _ _).1, (Tile.Run.box_shift _ _).2, Prod.snd_add]
    refine ⟨(ends _ hr).2 (by omega), ?_, by omega⟩
    exact congrArg ((0 : ℤ) + ·) (a.2.2.2.2 (by omega))
  rw [List.forall_mem_append]
  refine ⟨fun r hr => (ends _ hr).1, ?_⟩
  intro r hr
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
  have a := bound _ ht
  simp only [InBand, Nat.cast_ofNat] at a
  simp only [InPanel, (Tile.Run.box_shift _ _).1, (Tile.Run.box_shift _ _).2,
    Prod.fst_add, Prod.snd_add]
  omega

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Crossing
