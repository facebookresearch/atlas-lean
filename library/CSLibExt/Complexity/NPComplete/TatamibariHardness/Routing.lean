/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TatamibariHardness.Lanes

/-!
# Making room for a wire and closing a gap

Use lanes of width 24. A duplication moves the later wires right by 12 twice,
and a NAND moves them left by 12 twice. Each move stays inside its own bar.
Both blocks reserve space for the longer list of wires at both ends.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Tatamibari.Block

/-- The standard list of contacts, with offset 11 in each lane. -/
def tracks := wires 24 11

private def shifted := wires 24 23

private def space (n : ℕ) : Contacts := List.replicate n none

private theorem shift (v : List Bool) :
    shifted v ++ space 12 = space 12 ++ tracks v := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    change (atPort 24 23 b ++ shifted v) ++ _ =
      _ ++ (atPort 24 11 b ++ tracks v)
    rw [List.append_assoc, ih, ← List.append_assoc, ← List.append_assoc]
    rfl

/-- Two rows separate a duplicated first wire and shift the `k` following wires
right by a full lane. -/
def splitFirst (k : ℕ) : Block :=
  (((bus 24 (fun j => j == 11) (fun j => j == 11 || j == 23)).beside
    (lanes 24 11 23 k)).padRow 0 24).stack
    (((lanes 12 11 11 1).beside (lanes 24 11 23 (k + 1))).padRow 0 12)

private theorem split_start (k : ℕ) :
    (((bus 24 (fun j => j == 11) (fun j => j == 11 || j == 23)).beside
      (lanes 24 11 23 k)).padRow 0 24).Drives
      (fun a : Bool × List Bool => True ∧ a.2.length = k)
      (fun a => tracks (a.1 :: a.2) ++ space 24)
      (fun a => atPort 12 11 a.1 ++ tracks (a.1 :: a.2) ++ space 12) := by
  have h₁ := fanout (w := 24) (x := 11) (by decide) (fun j => j == 11 || j == 23)
  have h₂ := lanes_drive (w := 24) (x := 11) (by decide) 23 k
  apply ((h₁.beside h₂ (lanes_height ..).symm).padRow rfl 0 24).congr
  · intros; rfl
  · rintro ⟨a, v⟩ _
    change (ports 24 (fun j => j == 11 || j == 23) a ++ shifted v) ++
      (space 12 ++ space 12) = (atPort 12 11 a ++ (atPort 24 11 a ++ tracks v)) ++ space 12
    rw [← List.append_assoc, List.append_assoc _ (shifted v), shift,
      ← List.append_assoc, ← List.append_assoc _ (atPort 24 11 a)]
    rfl

private theorem split_end (k : ℕ) :
    (((lanes 12 11 11 1).beside (lanes 24 11 23 (k + 1))).padRow 0 12).Drives
      (fun a : List Bool × List Bool => a.1.length = 1 ∧ a.2.length = k + 1)
      (fun a => wires 12 11 a.1 ++ tracks a.2 ++ space 12)
      (fun a => wires 12 11 a.1 ++ (space 12 ++ tracks a.2)) := by
  have h₁ := lanes_drive (w := 12) (x := 11) (by decide) 11 1
  have h₂ := lanes_drive (w := 24) (x := 11) (by decide) 23 (k + 1)
  apply ((h₁.beside h₂ (by rw [lanes_height, lanes_height])).padRow rfl 0 12).congr
  · intros; rfl
  · intro a _
    change (wires 12 11 a.1 ++ shifted a.2) ++ space 12 = _
    rw [List.append_assoc, shift]

/-- With exactly `k` trailing bits, the two-row split consumes a spare final lane
and outputs two copies of the first bit followed by the unchanged trailing bits. -/
theorem split_drive (k : ℕ) :
    (splitFirst k).Drives (fun a : Bool × List Bool => True ∧ a.2.length = k)
      (fun a => tracks (a.1 :: a.2) ++ List.replicate 24 none)
      (fun a => tracks (a.1 :: a.1 :: a.2)) := by
  have hw :
      (((bus 24 (fun j => j == 11) (fun j => j == 11 || j == 23)).beside
        (lanes 24 11 23 k)).padRow 0 24).width =
      (((lanes 12 11 11 1).beside (lanes 24 11 23 (k + 1))).padRow 0 12).width := by
    simp only [padRow, beside, blanks, bus, lanes_width]
    omega
  exact (split_start k).stack (split_end k) hw (fun a => ([a.1], a.1 :: a.2))
    (by rintro ⟨_, v⟩ ⟨_, hv⟩; simp [hv]) (by intros; rfl)

/-- Place blank strips of widths `l` and `r` on both sides of a positive-height block. -/
def border (p : Block) (l r : ℕ) : Block :=
  (((blanks l).copies (p.height - 1)).beside p).beside ((blanks r).copies (p.height - 1))

private theorem empty_strip (w k : ℕ) :
    ((blanks w).copies k).Drives (fun _ : Unit => True) (fun _ => space w) (fun _ => space w) := by
  apply Drives.copies
  refine ⟨(blanks_realizes w).congr ?_, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  intro a b
  simp [space]

/-- Adding blank strips adds no active contacts and does not affect any signal. -/
theorem Drives.border {α : Type} {p : Block} {P : α → Prop} {u v : α → Contacts}
    (h : p.Drives P u v) (l r : ℕ) :
    (p.border l r).Drives P (fun a => padContacts l r (u a)) (fun a => padContacts l r (v a)) := by
  have hh (w : ℕ) : ((blanks w).copies (p.height - 1)).height = p.height := by
    have := h.realizes.positive
    rw [copies_height]
    simp only [blanks, one_mul]
    omega
  have h' := (empty_strip l _).beside h (hh l)
  apply (h'.beside (empty_strip r (p.height - 1))
    ((hh l).trans (hh r).symm)).reindex (fun a => (((), a), ()))
  · exact fun a ha => ⟨⟨trivial, ha⟩, trivial⟩
  · rintro ⟨⟨_, a⟩, _⟩ ⟨⟨_, ha⟩, _⟩
    exact ⟨a, ha, rfl⟩
  · simp
  · intros; rfl
  · intros; rfl

private theorem nand_drive : nand.Drives (fun _ : Bool × Bool => True)
    (fun a => nandInputs a.1 a.2) (fun a => nandOutput (!(a.1 && a.2))) where
  fixed := by intros; rfl
  unique := by
    rintro ⟨a, b⟩ ⟨c, d⟩ _ _ eq
    simpa [nandInputs, padContacts] using eq
  realizes := by
    apply nand_realizes.congr
    intro u v
    simp

/-- The first row of a NAND operation with `k` later wires moves its operands to
offsets 19 and 27 and the later wires left by 12. -/
def approach (k : ℕ) : Block :=
  (((bus 24 (fun j => j == 11) (fun j => j == 19)).beside
    (bus 12 (fun j => j == 11) (fun j => j == 3))).beside (lanes 24 23 11 k)).padRow 0 12

/-- The NAND gate with the following `k` wires carried vertically at shifted positions. -/
def operate (k : ℕ) : Block :=
  ((nand.border 14 3).beside ((lanes 24 11 11 k).copies 2)).border 0 12

/-- Five rows that apply NAND to the first pair, shifting `k` trailing wires one
lane left and leaving a blank final lane. -/
def mergeFirst (k : ℕ) : Block :=
  ((approach k).stack (operate k)).stack ((lanes 24 23 11 (k + 1)).padRow 0 24)

private def domain (k : ℕ) (a : (Bool × Bool) × List Bool) : Prop :=
  (True ∧ True) ∧ a.2.length = k

private def approaching (a : (Bool × Bool) × List Bool) :=
  padContacts 14 3 (nandInputs a.1.1 a.1.2) ++ tracks a.2 ++ space 12

private def merged (a : (Bool × Bool) × List Bool) := (!(a.1.1 && a.1.2)) :: a.2

private theorem approach_drive (k : ℕ) :
    (approach k).Drives (domain k) (fun a => tracks (a.1.1 :: a.1.2 :: a.2)) approaching := by
  have h₁ := fanout (w := 24) (x := 11) (by decide) (fun j => j == 19)
  have h₂ := fanout (w := 12) (x := 11) (by decide) (fun j => j == 3)
  have h₃ := lanes_drive (w := 24) (x := 23) (by decide) 11 k
  apply (((h₁.beside h₂ rfl).beside h₃ (lanes_height ..).symm).padRow rfl 0 12).congr
  · rintro ⟨⟨a, b⟩, v⟩ _
    change ((atPort 24 11 a ++ atPort 12 11 b) ++ shifted v) ++ space 12 = _
    rw [List.append_assoc _ (shifted v), shift, ← List.append_assoc]
    rfl
  · intros; rfl

private theorem operate_drive (k : ℕ) :
    (operate k).Drives (domain k) approaching (fun a => shifted (merged a) ++ space 24) := by
  have h := (nand_drive.border 14 3).beside
    ((lanes_drive (w := 24) (x := 11) (by decide) 11 k).copies 2)
    (by rw [copies_height, lanes_height]; rfl)
  apply (h.border 0 12).reindex id
  · rintro ⟨a, v⟩ ⟨_, hv⟩
    exact ⟨trivial, hv⟩
  · rintro ⟨a, v⟩ ⟨_, hv⟩
    exact ⟨(a, v), ⟨⟨trivial, trivial⟩, hv⟩, rfl⟩
  · exact fun _ _ _ _ e => e
  · intros; rfl
  · rintro ⟨⟨a, b⟩, v⟩ _
    change (padContacts 14 3 (nandOutput (!(a && b))) ++ tracks v) ++ space 12 =
      (atPort 24 23 (!(a && b)) ++ shifted v) ++ (space 12 ++ space 12)
    rw [← List.append_assoc _ (space 12), List.append_assoc _ (shifted v), shift,
      ← List.append_assoc _ (space 12)]
    rfl

/-- For a pair of input bits and a list of exactly `k` more bits, the five-row block
leaves their NAND and the trailing bits, then 24 absent contacts. -/
theorem merge_drive (k : ℕ) :
    (mergeFirst k).Drives (fun a : (Bool × Bool) × List Bool => a.2.length = k)
      (fun a => tracks (a.1.1 :: a.1.2 :: a.2))
      (fun a => tracks ((!(a.1.1 && a.1.2)) :: a.2) ++ List.replicate 24 none) := by
  have hw : (approach k).width = (operate k).width := by
    simp only [approach, operate, padRow, border, beside, copies_width, blanks, lanes_width, bus]
    rfl
  have he : ((approach k).stack (operate k)).width =
      ((lanes 24 23 11 (k + 1)).padRow 0 24).width := by
    simp only [approach, padRow, beside, stack, lanes_width, bus, blanks]
    omega
  have h := (approach_drive k).stack (operate_drive k) hw id (fun _ h => h) (by intros; rfl)
  have endRow := (lanes_drive (w := 24) (x := 23) (by decide) 11 (k + 1)).padRow
    (lanes_height ..) 0 24
  have hh := h.stack endRow he merged (by rintro a ⟨_, h⟩; simp [merged, h]) (by intros; rfl)
  apply hh.reindex id
  · exact fun _ h => ⟨⟨trivial, trivial⟩, h⟩
  · exact fun a h => ⟨a, h.2, rfl⟩
  · exact fun _ _ _ _ e => e
  · intros; rfl
  · intros; rfl

/-- Both operations reserve `k + 2` lanes, including the spare lane on the shorter
side. A split takes two rows and a merge takes five. -/
theorem operation_size (k : ℕ) :
    (splitFirst k).width = 24 * (k + 2) ∧ (splitFirst k).height = 2 ∧
    (mergeFirst k).width = 24 * (k + 2) ∧ (mergeFirst k).height = 5 := by
  have hn : nand.height = 3 := rfl
  simp only [splitFirst, mergeFirst, approach, operate, stack, padRow, beside, border,
    blanks, bus, lanes_width, copies_height, hn, lanes_height, true_and, and_true]
  omega

end MetaMathlibExt.Complexity.NPComplete.Tatamibari.Block
