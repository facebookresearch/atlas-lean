/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumnsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ClickomaniaMemNP
import CSLibExt.Complexity.NPComplete.MultipleDepotVehicleSchedulingMemNP
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.Preimage

/-!
# CLICKOMANIA with two colors and two columns belongs to NP

This module proves `clickomaniaTwoColorsTwoColumns_mem_NP`, in the namespace
`MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns`: CLICKOMANIA with two colors
and two columns belongs to NP.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Clickomania
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The restriction on encodings -/

/-- The block `y` or the block `z` has the first block's color `a`, or `y` and `z` have the same
color, read on `delimit y ++ a` and `z`. -/
private def pairColor (c z : List Bool) : Bool :=
  decide (decodeNat (firstFrame c) = decodeNat (afterFrame c)) ||
    decide (decodeNat z = decodeNat (afterFrame c)) ||
    decide (decodeNat (firstFrame c) = decodeNat z)

/-- Every block of the list `L` passes `pairColor` with the block `y`, read on `delimit a ++ L`
and `y`. -/
private def rowColor (c y : List Bool) : Bool :=
  allF pairColor (delimit y ++ firstFrame c) (afterFrame c)

/-- Every two blocks of the list `L` pass `pairColor`, with `a` the first block's color. -/
private def colorsRaw (L : List Bool) : Bool :=
  allF rowColor (delimit (firstFrame L) ++ L) L

/-- `x` is not a sequence of more than two frames, and the entries of its first two frames,
written one after the other, pass `colorsRaw`. On a well-formed encoded board this says that the
board has at most two columns and at most two colors. -/
private def restrictedRaw (x : List Bool) : Bool :=
  !frameLt (encodeNat 2) x && colorsRaw (firstFrame x ++ firstFrame (afterFrame x))

/-- The encoded empty board, a no-instance of CLICKOMANIA. -/
private def noBoard : List Bool := bitEncode ([] : Board)

/-- The reduction: a bit string passing `restrictedRaw` is kept, and every other one becomes
`noBoard`. -/
private def reduce (x : List Bool) : List Bool := if restrictedRaw x then x else noBoard

/-! ### Decoding -/

-- The first two columns of an encoded board with at most two columns, written one after the
-- other, encode the list of its blocks.
private theorem decode_columns {x : List Bool} {B : Board}
    (hx : bitDecode (α := Board) x = some B) (hB : B.length ≤ 2) :
    bitDecode (α := List ℕ) (firstFrame x ++ firstFrame (afterFrame x)) = some B.flatten := by
  obtain ⟨bs, rfl, hf⟩ := ResourceConstrainedScheduling.blocks_of_decode hx
  cases hf with
  | nil => rfl
  | @cons b₀ c₀ bs B h₀ hf =>
    cases hf with
    | nil =>
      have e : (List.map delimit [b₀]).flatten = delimit b₀ ++ [] := by simp
      rw [e, firstFrame_delimit, afterFrame_delimit]
      simpa using h₀
    | @cons b₁ c₁ bs B h₁ hf =>
      cases hf with
      | nil =>
        have e : (List.map delimit [b₀, b₁]).flatten = delimit b₀ ++ (delimit b₁ ++ []) := by
          simp
        rw [e, firstFrame_delimit, afterFrame_delimit, firstFrame_delimit,
          MultipleDepotVehicleScheduling.decodeAppend h₀ h₁]
        simp
      | cons => simp at hB

-- The first frame of an encoded nonempty list of numbers decodes to its first entry.
private theorem decodeNat_firstFrame {L : List Bool} {l : List ℕ}
    (h : bitDecode (α := List ℕ) L = some l) (hl : l ≠ []) :
    decodeNat (firstFrame L) = l.head hl := by
  obtain ⟨bs, rfl, hf⟩ := ResourceConstrainedScheduling.blocks_of_decode h
  cases hf with
  | nil => exact absurd rfl hl
  | cons h₀ _ =>
    rw [List.map_cons, List.flatten_cons, firstFrame_delimit]
    exact Option.some.inj h₀

private theorem colorsRaw_eq {L : List Bool} {l : List ℕ}
    (h : bitDecode (α := List ℕ) L = some l) (hl : l ≠ []) :
    colorsRaw L = decide (∀ y ∈ l, ∀ z ∈ l, y = l.head hl ∨ z = l.head hl ∨ y = z) := by
  have ha := decodeNat_firstFrame h hl
  have hrow : ∀ (w : List Bool) (y : ℕ), bitDecode (α := ℕ) w = some y →
      rowColor (delimit (firstFrame L) ++ L) w =
        l.all fun z => decide (y = l.head hl) || decide (z = l.head hl) || decide (y = z) := by
    intro w y hw
    rw [rowColor, firstFrame_delimit, afterFrame_delimit]
    refine allF_decode h fun v z hv => ?_
    rw [pairColor, firstFrame_delimit, afterFrame_delimit, ha,
      (Option.some.inj hw : decodeNat w = y), (Option.some.inj hv : decodeNat v = z)]
  rw [colorsRaw, allF_decode h hrow, Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, or_assoc]

-- A nonempty list takes at most two values exactly when every two entries other than the first
-- entry's value are equal.
private theorem two_colors_iff {l : List ℕ} (hl : l ≠ []) :
    (∀ y ∈ l, ∀ z ∈ l, y = l.head hl ∨ z = l.head hl ∨ y = z) ↔
      ∃ a b : ℕ, ∀ e ∈ l, e = a ∨ e = b := by
  constructor
  · intro h
    by_cases hall : ∀ e ∈ l, e = l.head hl
    · exact ⟨l.head hl, l.head hl, fun e he => Or.inl (hall e he)⟩
    · obtain ⟨b, hb⟩ := not_forall.1 hall
      obtain ⟨hb, hba⟩ := not_imp.1 hb
      refine ⟨l.head hl, b, fun e he => ?_⟩
      rcases h e he b hb with h₁ | h₁ | h₁
      · exact Or.inl h₁
      · exact absurd h₁ hba
      · exact Or.inr h₁
  · rintro ⟨a, b, hab⟩ y hy z hz
    have h₀ := hab _ (List.head_mem hl)
    have h₁ := hab y hy
    have h₂ := hab z hz
    omega

private theorem restrictedRaw_iff {x : List Bool} {B : Board}
    (hx : bitDecode (α := Board) x = some B) (hwf : Clickomania.WellFormed B) :
    restrictedRaw x = true ↔ B.length ≤ 2 ∧ ∃ a b : ℕ, ∀ col ∈ B, ∀ e ∈ col, e = a ∨ e = b := by
  rw [restrictedRaw, frameLt_decode hx, decode_encodeNat]
  by_cases hB : B.length ≤ 2
  · have hl : B.flatten ≠ [] := by
      obtain ⟨hne, hcol⟩ := hwf
      obtain ⟨c, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
      rw [List.flatten_cons]
      exact fun h => (hcol c List.mem_cons_self).1 (List.append_eq_nil_iff.1 h).1
    have key : ∀ a b : ℕ,
        (∀ e ∈ B.flatten, e = a ∨ e = b) ↔ ∀ col ∈ B, ∀ e ∈ col, e = a ∨ e = b :=
      fun a b => ⟨fun h col hc e he => h e (List.mem_flatten.2 ⟨col, hc, he⟩),
        fun h e he => by
          obtain ⟨col, hc, he⟩ := List.mem_flatten.1 he
          exact h col hc e he⟩
    rw [colorsRaw_eq (decode_columns hx hB) hl, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_iff, two_colors_iff hl]
    simp only [not_lt, key]
  · have h₂ : 2 < B.length := by omega
    simp [h₂, hB]

private theorem noBoard_no : clickomaniaDec noBoard = false := by
  simp [clickomaniaDec, noBoard, Clickomania.WellFormed]

private theorem dec_iff {x : List Bool} {B : Board} (hx : bitDecode (α := Board) x = some B) :
    clickomaniaDec x = true ↔ Clickomania.WellFormed B ∧ ClickomaniaFeasible B := by
  simp [clickomaniaDec, hx]

private theorem reduce_spec (x : List Bool) :
    clickomaniaTwoColorsTwoColumnsDec x = clickomaniaDec (reduce x) := by
  cases hx : bitDecode (α := Board) x with
  | none =>
    have h₁ : clickomaniaTwoColorsTwoColumnsDec x = false := by
      simp [clickomaniaTwoColorsTwoColumnsDec, hx]
    have h₂ : clickomaniaDec x = false := by simp [clickomaniaDec, hx]
    unfold reduce
    split <;> simp [h₁, h₂, noBoard_no]
  | some B =>
    have h₂ : clickomaniaTwoColorsTwoColumnsDec x = true ↔
        WellFormed B ∧ ClickomaniaFeasible B := by
      simp [clickomaniaTwoColorsTwoColumnsDec, hx]
    rw [Bool.eq_iff_iff, h₂]
    by_cases hwf : Clickomania.WellFormed B
    · by_cases hr : B.length ≤ 2 ∧ ∃ a b : ℕ, ∀ col ∈ B, ∀ e ∈ col, e = a ∨ e = b
      · have hk : reduce x = x := by simp [reduce, (restrictedRaw_iff hx hwf).2 hr]
        rw [hk, dec_iff hx]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hr⟩, h.2⟩⟩
      · have hf : restrictedRaw x = false := by
          simpa using mt (restrictedRaw_iff hx hwf).1 hr
        have hk : reduce x = noBoard := by simp [reduce, hf]
        rw [hk, noBoard_no]
        exact ⟨fun h => absurd h.1.2 hr, fun h => absurd h Bool.false_ne_true⟩
    · have hk : clickomaniaDec (reduce x) = false := by
        unfold reduce
        split
        · exact Bool.eq_false_iff.2 fun h => hwf ((dec_iff hx).1 h).1
        · exact noBoard_no
      rw [hk]
      exact ⟨fun h => absurd h.1.1 hwf, fun h => absurd h Bool.false_ne_true⟩

/-! ### Running time -/

private theorem polyPairColor : IsPolyTime fun s => pairColor (firstFrame s) (afterFrame s) := by
  have y := polyFirstFrame.comp polyFirstFrame
  have a := polyFirstFrame.comp polyAfterFrame
  exact combine Bool.or (combine Bool.or (polyNatEq y a) (polyNatEq polyAfterFrame a))
    (polyNatEq y polyAfterFrame)

private theorem polyRowColor : IsPolyTime fun s => rowColor (firstFrame s) (afterFrame s) :=
  polyAllF polyPairColor (polyPack polyAfterFrame (polyFirstFrame.comp polyFirstFrame))
    (polyFirstFrame.comp polyAfterFrame)

private theorem polyColorsRaw {L : List Bool → List Bool} (hL : IsPolyTime L) :
    IsPolyTime fun s => colorsRaw (L s) :=
  polyAllF polyRowColor (polyPack (hL.comp polyFirstFrame) hL) hL

private theorem polyRestrictedRaw : IsPolyTime restrictedRaw :=
  combine Bool.and (polyNotB (polyFrameLt (polyConst (encodeNat 2)) PolyTime.polyId))
    (polyColorsRaw (StreamScan.polyAppend polyFirstFrame (polyAfterFrame.comp polyFirstFrame)))

private theorem polyReduce : IsPolyTime reduce :=
  polyIte polyRestrictedRaw PolyTime.polyId (polyConst noBoard)

/-! ### Membership -/

/-- **CLICKOMANIA with two colors and two columns belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem clickomaniaTwoColorsTwoColumns_mem_NP :
    clickomaniaTwoColorsTwoColumnsDec ∈ Cslib.Complexity.NP :=
  -- `reduce` reduces this problem to CLICKOMANIA in polynomial time.
  mem_NP_of_polyManyOneRed clickomania_mem_NP ⟨reduce, polyReduce, reduce_spec⟩

end MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns
