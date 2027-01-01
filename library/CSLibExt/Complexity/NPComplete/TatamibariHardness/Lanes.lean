/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TatamibariHardness.Tracks

/-!
# Moving parallel wires

Each lane has a single contact on each edge. The horizontal location can change
across a row of lanes, including a shift of half the lane width. Repeated rows with
coincident input and output positions give straight wires of any positive height.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Tatamibari.Block

/-- A bit at contact `j` in a lane of width `w`. If `j ≥ w` all contacts are absent. -/
def atPort (w j : ℕ) := ports w (fun k => k == j)

/-- Concatenate lanes of width `w` with one contact per bit at offset `j` if `j < w`,
and no contacts otherwise. -/
def wires (w j : ℕ) (a : List Bool) := a.flatMap (atPort w j)

/-- A single row of `n` parallel bars of width `w` with contact offsets `x` and `y`
on the upper and lower edges, respectively. Out-of-range offsets give no contact. -/
def lanes (w x y : ℕ) : ℕ → Block
  | 0 => blanks 0
  | n + 1 => (bus w (fun j => j == x) (fun j => j == y)).beside (lanes w x y n)

/-- A row of parallel lanes has height one, including a row with no lanes. -/
theorem lanes_height (w x y n : ℕ) : (lanes w x y n).height = 1 := by cases n <;> rfl

/-- The width of a row of parallel lanes is the sum of their widths. -/
theorem lanes_width (w x y n : ℕ) : (lanes w x y n).width = w * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [lanes, beside, bus, ih, Nat.mul_succ, Nat.add_comm]

/-- A bar with one upper contact at `x < w` transmits its bit to any chosen
set of lower contacts. -/
theorem fanout {w x : ℕ} (hx : x < w) (d : ℕ → Bool) :
    (bus w (fun j => j == x) d).Drives (fun _ => True) (atPort w x) (ports w d) where
  realizes := by
    have h := bus_realizes (n := fun j => j == x) (d := d) (w := w) (by omega)
      (fun _ => Or.inl (by simp [show x = 0 by omega]))
    apply h.congr
    simp [atPort]
  fixed := by
    intro a b _ _
    simp only [atPort, ports, List.map_map]
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply]
    split <;> rfl
  unique := by
    intro a b _ _ h
    have e := congrArg (fun l : Contacts => l[x]?) h
    simpa [atPort, ports, List.getElem?_range, hx] using e

/-- Parallel bars of width `w` read `n` bits at offset `x < w`, placing them at offset `y`
when `y < w` and leaving all output contacts empty otherwise. -/
theorem lanes_drive {w x : ℕ} (hx : x < w) (y n : ℕ) :
    (lanes w x y n).Drives (fun a : List Bool => a.length = n) (wires w x) (wires w y) := by
  induction n with
  | zero =>
    refine ⟨(blanks_realizes 0).congr ?_, ?_, ?_⟩
    · intro a b
      simp [wires]
    · simp
    · simp
  | succ n ih =>
    rw [lanes]
    have h := (fanout hx (fun j => j == y)).beside ih (lanes_height w x y n).symm
    apply h.reindex (fun l => (l.headD false, l.tail))
    · intro l hl
      simp [hl]
    · rintro ⟨b, l⟩ ⟨_, hl⟩
      exact ⟨b :: l, by simp [hl], rfl⟩
    · rintro (_ | ⟨b, l⟩) (_ | ⟨c, m⟩) <;> simp_all
    · rintro (_ | ⟨b, l⟩) hl
      · simp at hl
      · rfl
    · rintro (_ | ⟨b, l⟩) hl
      · simp at hl
      · rfl

/-- Stack `k + 1` copies of a block. -/
def copies (p : Block) : ℕ → Block
  | 0 => p
  | k + 1 => p.stack (p.copies k)

/-- Stacking copies leaves the width unchanged. -/
theorem copies_width (p : Block) (k : ℕ) : (p.copies k).width = p.width := by cases k <;> rfl

/-- Stacking `k + 1` copies multiplies height by `k + 1`. -/
theorem copies_height (p : Block) (k : ℕ) : (p.copies k).height = p.height * (k + 1) := by
  induction k with
  | zero => simp [copies]
  | succ k ih => rw [copies, stack, Nat.mul_succ _ (k + 1)]; dsimp; omega

/-- Repeating a block which passes each allowed input unchanged preserves its relation. -/
theorem Drives.copies {α : Type} {p : Block} {P : α → Prop} {u : α → Contacts}
    (h : p.Drives P u u) (k : ℕ) : (p.copies k).Drives P u u := by
  induction k with
  | zero => exact h
  | succ k ih =>
    exact h.stack ih (copies_width p k).symm id (fun _ ha => ha) (fun _ _ => rfl)

end MetaMathlibExt.Complexity.NPComplete.Tatamibari.Block
