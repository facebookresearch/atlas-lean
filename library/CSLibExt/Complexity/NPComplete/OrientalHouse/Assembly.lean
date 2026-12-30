/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Grid

/-!
# Inserting the switches in a block drawing

Partition the grid into white block corners, receivers and senders. A
marked side of a white block becomes a detour through the two corresponding
switch cells. The next-contact labels also identify the mark to insert, so
no search along a contour is needed.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse

open Equiv Perm

namespace Orbit.OrderLabels

variable {W J X : Type} [DecidableEq W] {c : Perm W} {mark : J → W} {order : Perm J}
  (l : OrderLabels c mark order)

/-- Subdivide each marked step with the receiver and the sender of its slot. -/
def insertPair : Perm (W ⊕ J ⊕ J) where
  toFun
    | .inl x => if mark (l.label x) = x then .inr (.inl (l.label x)) else .inl (c x)
    | .inr (.inl j) => .inr (.inr j)
    | .inr (.inr j) => .inl (c (mark j))
  invFun
    | .inl y => if mark (l.label (c.symm y)) = c.symm y then .inr (.inr (l.label (c.symm y)))
      else .inl (c.symm y)
    | .inr (.inl j) => .inl (mark j)
    | .inr (.inr j) => .inr (.inl j)
  left_inv := by
    rintro (x | j | j)
    · by_cases h : mark (l.label x) = x
      · simp only [ite_eq_left h]; exact congrArg Sum.inl h
      · simp [h]
    · simp
    · simp [l.atMark]
  right_inv := by
    rintro (x | j | j)
    · by_cases h : mark (l.label (c.symm x)) = c.symm x <;> simp [h]
    · simp [l.atMark]
    · rfl

/-- The reference permutation on the actual board. -/
def reference (cells : (W ⊕ J ⊕ J) ≃ X) : Perm X := cells.permCongr l.insertPair

/-- The reference permutation satisfies the detour equations used for contraction. -/
def detours (cells : (W ⊕ J ⊕ J) ≃ X) : Detours c mark 1 (l.reference cells) where
  white w := cells (.inl w)
  recv j := cells (.inr (.inl j))
  send j := cells (.inr (.inr j))
  injective := by intro a b h; simpa using h
  disjoint := by simp
  separate := by simp
  total := by
    intro x
    obtain ⟨w | j | j, rfl⟩ := cells.surjective x
    · exact .inl ⟨w, rfl⟩
    · exact .inr (.inl ⟨j, rfl⟩)
    · exact .inr (.inr ⟨j, rfl⟩)
  along := by
    intro w hw
    simp [reference, Equiv.permCongr_apply, insertPair, (hw (l.label w)).symm]
  enter := by intro j; simp [reference, Equiv.permCongr_apply, insertPair, l.atMark]
  pair := by intro j; simp [reference, Equiv.permCongr_apply, insertPair]
  leave := by intro j; simp [reference, Equiv.permCongr_apply, insertPair]

end Orbit.OrderLabels

namespace Net

open Switch Block

variable {A : Type} {N : Net A} {i : OrientalHouseInstance}
  {base : Perm (Cell i)} {recv send : A × Track → Cell i}

/-- Local data for the cells of one hub, relative to the block at `origin`.
Two spokes from each exposed block side meet the exterior wire. -/
structure Mounted (N : Net A) (i : OrientalHouseInstance) (base : Perm (Cell i))
    (recv send : A × Track → Cell i) where
  origin : Point
  dir : Fin 4
  width : ℕ
  slot : Fin (2 * width) → A × Track
  inj : Function.Injective slot
  next (k) : slot (finRotate _ k) = N.advance (slot k)
  label : ℕ
  inPos (k) : pos (recv (slot k)) = place origin dir ((sink k).2, (sink k).1)
  outPos (k) : pos (send (slot k)) = place origin dir ((source k).2, (source k).1)
  inside (k) : coords (recv (slot k)) ≠ i.2.1
  marks (k) : entry i (recv (slot k)) = (label, sinkClue (frame dir) k) ∧
    entry i (send (slot k)) = (label, sourceClue (frame dir) k)
  inWire (k) : (entry i (base.symm (recv (slot k)))).1 ≠ label ∧
    pos (base.symm (recv (slot k))) = pos (recv (slot k)) + delta (dir + face k)
  outWire (k) : (entry i (base (send (slot k)))).1 ≠ label ∧
    pos (base (send (slot k))) = pos (send (slot k)) + delta (dir + face k)
  isolated (k j) : Neighbor (pos (recv (slot k))) (pos (send j)) → j ∈ Set.range slot

/-- Local coordinate and ink checks produce the switch chart, including
both spoke directions in the rotated frame. -/
def Mounted.chart (M : N.Mounted i base recv send) (hr : Function.Injective recv)
    (hs : Function.Injective send) : N.Chart i base recv send where
  frame := frame M.dir
  width := M.width
  slot := M.slot
  next := M.next
  hub := {
    recv := recv ∘ M.slot
    send := send ∘ M.slot
    recv_inj := hr.comp M.inj
    send_inj := hs.comp M.inj
    internal := M.inside
    same := by
      intro j k
      simp only [Function.comp_apply, (M.marks j).1, (M.marks k).2]
    clueIn := fun j => congrArg Prod.snd (M.marks j).1
    clueOut := fun k => congrArg Prod.snd (M.marks k).2
    grid := by
      intro j k
      rw [adjacent, Function.comp_apply, Function.comp_apply, M.inPos, M.outPos]
      exact Block.near _ _ _ _ (by unfold sink; split <;> simp)
        (by unfold source; split <;> simp) }
  sinkAt _ := rfl
  sourceAt _ := rfl
  entryAt := by
    intro k
    obtain ⟨hl, hm⟩ := M.inWire k
    refine ⟨by simp only [Function.comp_apply, (M.marks k).1]; exact hl, ?_⟩
    have he := ((moves _).mpr hm).rev
    have dir : back (code (M.dir + face k)) = incoming (frame M.dir) k := by
      unfold incoming face
      split
      · exact (by decide : ∀ d : Fin 4, back (code (d + 0)) = (frame d).s) M.dir
      · exact (by decide : ∀ d : Fin 4, back (code (d + 2)) = (frame d).n) M.dir
    rwa [dir] at he
  exitAt := by
    intro k
    obtain ⟨hl, hm⟩ := M.outWire k
    refine ⟨by simp only [Function.comp_apply, (M.marks k).2]; exact hl.symm, ?_⟩
    have dir : code (M.dir + face k) = outgoing (frame M.dir) k := by
      unfold outgoing face
      split
      · rw [add_zero]; rfl
      · rfl
    rw [← dir, moves]
    exact hm
  isolated := by
    intro k j d h
    obtain ⟨a, ha⟩ := M.isolated k j (adjacent.mp ⟨d, h⟩)
    exact ⟨a, congrArg send ha.symm⟩

end Net

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse
