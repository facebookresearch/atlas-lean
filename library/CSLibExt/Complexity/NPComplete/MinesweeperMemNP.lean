/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinesweeperDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Finset.Card

/-!
# Minesweeper consistency belongs to NP

The board dimensions are binary, so a bitmap of the whole board need not be short.
Instead, concatenate the lists of mines counted by the clues. This uses at most eight
pairs of coordinates per clue. The verifier treats repeated coordinates as one mine:
it checks for `k` distinct neighbours and rules out `k + 1`. Each search nests at most
nine loops over the certificate, independent of the input dimensions.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Minesweeper

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MaximumWeightConnectedSubgraph (polyNatAdd size_decodeNat_le length_encode_list_le)

private abbrev Bits := List Bool
private abbrev Cell := ℕ × ℕ
private abbrev Clue := ℕ × ℕ × ℕ

private def neighbour (c : Clue) (m : Cell) : Bool :=
  decide (m.1 ≤ c.1 + 1) && decide (c.1 ≤ m.1 + 1) &&
    decide (m.2 ≤ c.2.1 + 1) && decide (c.2.1 ≤ m.2 + 1) && !(m == (c.1, c.2.1))

-- Coordinates still available after choosing the mines in `seen`.
private def available (c : Clue) (ms seen : List Cell) : Finset Cell :=
  ms.toFinset.filter fun m => neighbour c m ∧ m ∉ seen

private theorem mem_available {c : Clue} {ms seen : List Cell} {m : Cell} :
    m ∈ available c ms seen ↔ m ∈ ms ∧ neighbour c m = true ∧ m ∉ seen := by
  simp [available]

private theorem available_cons (c : Clue) (ms seen : List Cell) (m : Cell) :
    available c ms (m :: seen) = (available c ms seen).erase m := by
  ext p
  simp only [mem_available, List.mem_cons, Finset.mem_erase]
  tauto

private theorem available_card {ms : List Cell} (h : ms.Nodup) (c : Clue) :
    (available c ms []).card = (ms.filter (neighbour c)).length := by
  rw [← List.toFinset_card_of_nodup (h.filter (neighbour c))]
  congr 1
  ext m
  simp [mem_available]

private def fits (i : MinesweeperInstance) (ms : List Cell) : Prop :=
  (∀ m ∈ ms, m.1 < i.1 ∧ m.2 < i.2.1) ∧
    ∀ c ∈ i.2.2, (c.1, c.2.1) ∉ ms ∧ (available c ms []).card = c.2.2

private theorem feasible_of_fits {i : MinesweeperInstance} {ms : List Cell} (h : fits i ms) :
    MinesweeperFeasible i := by
  refine ⟨ms.dedup, List.nodup_dedup _, fun m hm => h.1 m (List.mem_dedup.mp hm), ?_⟩
  intro c hc
  obtain ⟨hne, hcard⟩ := h.2 c hc
  refine ⟨fun hm => hne (List.mem_dedup.mp hm), ?_⟩
  have he : available c ms.dedup [] = available c ms [] := by
    ext m
    simp only [mem_available, List.mem_dedup]
  exact (available_card (List.nodup_dedup ms) c).symm.trans ((congrArg Finset.card he).trans hcard)

private theorem short_mines {i : MinesweeperInstance} (hw : WellFormed i)
    (hf : MinesweeperFeasible i) : ∃ ms, fits i ms ∧ ms.length ≤ 8 * i.2.2.length := by
  obtain ⟨M, hM, hb, hc⟩ := hf
  let localMines := fun c : Clue => M.filter (neighbour c)
  have hsub : i.2.2.flatMap localMines ⊆ M := by
    intro m hm
    obtain ⟨c, -, hm⟩ := List.mem_flatMap.mp hm
    exact (List.mem_filter.mp hm).1
  refine ⟨i.2.2.flatMap localMines, ⟨fun m hm => hb m (hsub hm), ?_⟩, ?_⟩
  · intro c h
    refine ⟨fun hm => (hc c h).1 (hsub hm), ?_⟩
    have he : available c (i.2.2.flatMap localMines) [] = available c M [] := by
      ext m
      rw [mem_available, mem_available]
      exact ⟨fun hm => ⟨hsub hm.1, hm.2⟩, fun hm =>
        ⟨List.mem_flatMap.mpr ⟨c, h, List.mem_filter.mpr ⟨hm.1, hm.2.1⟩⟩, hm.2⟩⟩
    rw [he, available_card hM]
    exact (hc c h).2
  · rw [List.length_flatMap, Nat.mul_comm]
    have hsum := List.sum_le_length_nsmul (i.2.2.map fun c => (localMines c).length) 8 (by
      intro n hn
      obtain ⟨c, h, rfl⟩ := List.mem_map.mp hn
      exact (hc c h).2.trans_le (hw c h).2.2)
    simpa [smul_eq_mul, Function.comp_def] using hsum

/-! ### Counting distinct neighbours on raw frames -/

private def cell (p : Bits) : Cell := (decodeNat (firstFrame p), decodeNat (afterFrame p))

private def clue (q : Bits) : Clue := (decodeNat (firstFrame q), cell (afterFrame q))

private theorem cell_eq {p : Bits} {m : Cell} (h : bitDecode p = some m) : cell p = m := by
  obtain ⟨hr, hc⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj hr) (Option.some.inj hc)

private theorem clue_eq {q : Bits} {c : Clue} (h : bitDecode q = some c) : clue q = c := by
  obtain ⟨hr, ht⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj hr) (cell_eq ht)

-- Test a pair of raw coordinates, not the bits of their possibly noncanonical encodings.
private def containsCell (w r s : Bits) : Bool :=
  anyF (fun a p => decide ((decodeNat (firstFrame a), decodeNat (afterFrame a)) = cell p))
    (delimit r ++ s) w

private theorem containsCell_eq {w : Bits} {ms : List Cell} (h : bitDecode w = some ms)
    (r s : Bits) : containsCell w r s = decide ((decodeNat r, decodeNat s) ∈ ms) := by
  unfold containsCell
  rw [anyF_decode (Q := fun m => decide ((decodeNat r, decodeNat s) = m)) h
    (fun p m hp => by simp only [firstFrame_delimit, afterFrame_delimit, cell_eq hp])]
  rw [Bool.eq_iff_iff]
  simp

-- The context of the inner loop packs the clue, the full certificate and the chosen mines.
private def atLeast : ℕ → Bits → Bits → Bits → Bool
  | 0, _, _, _ => true
  | n + 1, q, w, seen => anyF (fun ctx p =>
      let rest := afterFrame ctx
      neighbour (clue (firstFrame ctx)) (cell p) &&
        !containsCell (afterFrame rest) (firstFrame p) (afterFrame p) &&
        atLeast n (firstFrame ctx) (firstFrame rest) (delimit p ++ afterFrame rest))
      (delimit q ++ (delimit w ++ seen)) w

private theorem atLeast_eq (n : ℕ) (q : Bits) {w t : Bits} {ms seen : List Cell}
    (hw : bitDecode w = some ms) (ht : bitDecode t = some seen) :
    atLeast n q w t = decide (n ≤ (available (clue q) ms seen).card) := by
  induction n generalizing t seen with
  | zero => simp [atLeast]
  | succ n ih =>
    let A := available (clue q) ms seen
    rw [atLeast, anyF_decode (Q := fun m => neighbour (clue q) m && !decide (m ∈ seen) &&
      decide (n ≤ (A.erase m).card)) hw (by
        intro p m hp
        have ht' : bitDecode (delimit p ++ t) = some (m :: seen) := by
          rw [decode_list_delimit, hp, ht]
          rfl
        simp only [firstFrame_delimit, afterFrame_delimit, containsCell_eq ht, ih ht',
          available_cons, cell_eq hp, show (decodeNat (firstFrame p), decodeNat (afterFrame p)) =
            m from cell_eq hp, A])]
    rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    constructor
    · rintro ⟨m, hm, ⟨hn, hs⟩, hk⟩
      have ha : m ∈ A := mem_available.mpr ⟨hm, hn, hs⟩
      exact (Nat.succ_le_succ hk).trans_eq (Finset.card_erase_add_one ha)
    · intro hk
      obtain ⟨m, ha⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hk)
      obtain ⟨hm, hn, hs⟩ := mem_available.mp ha
      refine ⟨m, hm, ⟨hn, hs⟩, ?_⟩
      exact Nat.le_of_succ_le_succ (hk.trans_eq (Finset.card_erase_add_one ha).symm)

private def countOK (ns : List ℕ) (q w : Bits) : Bool :=
  ns.any fun n => decide ((clue q).2.2 = n) && atLeast n q w [] && !atLeast (n + 1) q w []

private theorem countOK_iff (q : Bits) {w : Bits} {ms : List Cell} (hw : bitDecode w = some ms) :
    countOK (List.range 9) q w = true ↔
      (clue q).2.2 ≤ 8 ∧ (available (clue q) ms []).card = (clue q).2.2 := by
  have he : bitDecode [] = some ([] : List Cell) := rfl
  simp only [countOK, List.any_eq_true, List.mem_range, Bool.and_eq_true, atLeast_eq _ _ hw he,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨n, hn, ⟨heq, hle⟩, hlt⟩
    omega
  · intro h
    exact ⟨(clue q).2.2, by omega, ⟨rfl, by omega⟩, by omega⟩

private def inside (x r s : Bits) : Bool :=
  decide (decodeNat r < decodeNat (firstFrame x)) &&
    decide (decodeNat s < decodeNat (firstFrame (afterFrame x)))

private def check (x w : Bits) : Bool :=
  allF (fun b p => inside b (firstFrame p) (afterFrame p)) x w &&
    allF (fun b q => inside (firstFrame b) (firstFrame q) (firstFrame (afterFrame q)) &&
      !containsCell (afterFrame b) (firstFrame q) (firstFrame (afterFrame q)) &&
      countOK (List.range 9) q (afterFrame b)) (delimit x ++ w) (afterFrame (afterFrame x))

private theorem check_iff {x w : Bits} {i : MinesweeperInstance} {ms : List Cell}
    (hx : bitDecode x = some i) (hw : bitDecode w = some ms) :
    check x w = true ↔ WellFormed i ∧ fits i ms := by
  obtain ⟨hr, ht⟩ := decode_pair_fields hx
  obtain ⟨hs, hc⟩ := decode_pair_fields ht
  rw [check, allF_decode (Q := fun m => decide (m.1 < i.1 ∧ m.2 < i.2.1)) hw (by
    intro p m hp
    obtain ⟨ha, hb⟩ := decode_pair_fields hp
    simp only [inside, Option.some.inj hr, Option.some.inj hs, Option.some.inj ha,
      Option.some.inj hb, Bool.decide_and]),
    allF_decode (Q := fun c => decide ((c.1 < i.1 ∧ c.2.1 < i.2.1 ∧ c.2.2 ≤ 8) ∧
      (c.1, c.2.1) ∉ ms ∧ (available c ms []).card = c.2.2)) hc (by
        intro q c hq
        obtain ⟨ha, hb⟩ := decode_pair_fields hq
        have hd := (decode_pair_fields hb).1
        rw [Bool.eq_iff_iff]
        simp only [firstFrame_delimit, afterFrame_delimit, inside, Bool.and_eq_true,
          containsCell_eq hw, countOK_iff q hw, clue_eq hq, Option.some.inj ha, Option.some.inj hd,
          Option.some.inj hr, Option.some.inj hs, decide_eq_true_eq, Bool.not_eq_true',
          decide_eq_false_iff_not]
        tauto)]
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, WellFormed, fits]
  exact ⟨fun h => ⟨fun c hc => (h.2 c hc).1, h.1, fun c hc => (h.2 c hc).2⟩,
    fun h => ⟨h.2.1, fun c hc => ⟨h.1 c hc, h.2.2 c hc⟩⟩⟩

private def verify (z : Bits × Bits) : Bool :=
  (bitDecode (α := MinesweeperInstance) z.1).isSome &&
    (bitDecode (α := List Cell) z.2).isSome && check z.1 z.2

/-! ### Running time -/

-- Check the one-step inequality by comparison and binary addition, without constructing
-- a successor of either input coordinate.
private theorem polyWithinOne {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => decide (decodeNat (a s) ≤ decodeNat (b s) + 1) := by
  have h := combine Bool.or (polyNotB (polyNatLt hb ha)) (polyNatAdd hb (polyConst [true]) ha)
  convert h using 1
  funext s
  rw [Bool.eq_iff_iff, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, decide_eq_true_eq, show decodeNat [true] = 1 by rfl]
  omega

private theorem polyNeighbour {q p : Bits → Bits} (hq : IsPolyTime q) (hp : IsPolyTime p) :
    IsPolyTime fun s => neighbour (clue (q s)) (cell (p s)) := by
  have ha := hp.comp polyFirstFrame
  have hb := hp.comp polyAfterFrame
  have hr := hq.comp polyFirstFrame
  have hs := (hq.comp polyAfterFrame).comp polyFirstFrame
  have he : IsPolyTime fun s => cell (p s) == ((clue (q s)).1, (clue (q s)).2.1) := by
    convert combine Bool.and (polyNatEq ha hr) (polyNatEq hb hs) using 1
    funext s
    rw [Bool.eq_iff_iff]
    simp [Prod.ext_iff, cell, clue]
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polyWithinOne ha hr) (polyWithinOne hr ha)) (polyWithinOne hb hs))
    (polyWithinOne hs hb)) (polyNotB he)

private theorem polyContainsCell {w r t : Bits → Bits} (hw : IsPolyTime w) (hr : IsPolyTime r)
    (ht : IsPolyTime t) : IsPolyTime fun s => containsCell (w s) (r s) (t s) := by
  unfold containsCell
  refine polyAnyF ?_ (polyPack hr ht) hw
  simp only [cell, Prod.ext_iff, Bool.decide_and]
  exact combine Bool.and
    (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
    (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))

private theorem polyAtLeast (n : ℕ) {q w t : Bits → Bits} (hq : IsPolyTime q) (hw : IsPolyTime w)
    (ht : IsPolyTime t) : IsPolyTime fun s => atLeast n (q s) (w s) (t s) := by
  induction n generalizing q w t with
  | zero => exact combine (fun _ _ => true) polyIsEmpty polyIsEmpty
  | succ n ih =>
    simp only [atLeast]
    refine polyAnyF ?_ (polyPack hq (polyPack hw ht)) hw
    have hc := polyFirstFrame.comp polyFirstFrame
    have hr := polyFirstFrame.comp polyAfterFrame
    have hs := hr.comp polyAfterFrame
    exact combine Bool.and (combine Bool.and (polyNeighbour hc polyAfterFrame)
      (polyNotB (polyContainsCell hs (polyAfterFrame.comp polyFirstFrame)
        (polyAfterFrame.comp polyAfterFrame))))
      (ih hc (hr.comp polyFirstFrame) (polyPack polyAfterFrame hs))

private theorem polyCountOK (ns : List ℕ) {q w : Bits → Bits} (hq : IsPolyTime q)
    (hw : IsPolyTime w) : IsPolyTime fun s => countOK ns (q s) (w s) := by
  induction ns with
  | nil => exact combine (fun _ _ => false) polyIsEmpty polyIsEmpty
  | cons n ns ih =>
    have he : IsPolyTime fun s => decide ((clue (q s)).2.2 = n) := by
      have h := polyNatEq ((hq.comp polyAfterFrame).comp polyAfterFrame) (polyConst (encodeNat n))
      have hn : decodeNat (encodeNat n) = n := Option.some.inj (bitDecode_bitEncode n)
      simpa only [clue, cell, Function.comp_apply, hn] using! h
    exact combine Bool.or (combine Bool.and
      (combine Bool.and he (polyAtLeast n hq hw (polyConst [])))
      (polyNotB (polyAtLeast (n + 1) hq hw (polyConst [])))) ih

private theorem polyInside {x r t : Bits → Bits} (hx : IsPolyTime x) (hr : IsPolyTime r)
    (ht : IsPolyTime t) : IsPolyTime fun s => inside (x s) (r s) (t s) :=
  combine Bool.and (polyNatLt hr (hx.comp polyFirstFrame))
    (polyNatLt ht ((hx.comp polyAfterFrame).comp polyFirstFrame))

private theorem polyCheck {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => check (x s) (w s) := by
  unfold check
  refine combine Bool.and (polyAllF ?_ hx hw)
    (polyAllF ?_ (polyPack hx hw) ((hx.comp polyAfterFrame).comp polyAfterFrame))
  · exact polyInside polyFirstFrame (polyAfterFrame.comp polyFirstFrame)
      (polyAfterFrame.comp polyAfterFrame)
  · have hr := polyAfterFrame.comp polyFirstFrame
    have hs := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
    have hm := polyFirstFrame.comp polyAfterFrame
    exact combine Bool.and (combine Bool.and (polyInside (polyFirstFrame.comp polyFirstFrame) hr hs)
      (polyNotB (polyContainsCell hm hr hs))) (polyCountOK _ polyAfterFrame hm)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hp : PolyDecodable Cell := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hi : PolyDecodable MinesweeperInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat hp)))
  refine polyFromRaw (combine Bool.and (combine Bool.and (hi _ hx) (polyDecodable_list hp _ hw))
    (polyCheck hx hw)) ?_
  rintro ⟨x, w⟩
  simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-! ### Certificate size and NP membership -/

private theorem certificate_bound {x : Bits} {i : MinesweeperInstance} {ms : List Cell}
    (hx : bitDecode x = some i) (hf : fits i ms) (hl : ms.length ≤ 8 * i.2.2.length) :
    (bitEncode ms).length ≤ 8 * x.length * (6 * x.length + 9) := by
  obtain ⟨hr, ht⟩ := decode_pair_fields hx
  obtain ⟨hs, hc⟩ := decode_pair_fields ht
  have h₁ := length_frames x
  have h₂ := length_frames (afterFrame x)
  have hlen : i.2.2.length ≤ x.length := (decoded_list_length_le hc).trans (by omega)
  have hr' := size_decodeNat_le (firstFrame x)
  have hs' := size_decodeNat_le (firstFrame (afterFrame x))
  rw [Option.some.inj hr] at hr'
  rw [Option.some.inj hs] at hs'
  have he : ∀ m ∈ ms, (bitEncode m).length ≤ 3 * x.length + 4 := by
    intro m hm
    obtain ⟨ha, hb⟩ := hf.1 m hm
    have ha' := (Nat.size_le_size ha.le).trans hr'
    have hb' := (Nat.size_le_size hb.le).trans hs'
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  exact (length_encode_list_le _ ms he).trans
    (Nat.mul_le_mul (hl.trans (Nat.mul_le_mul_left 8 hlen)) (by omega))

/-- **MINESWEEPER CONSISTENCY belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minesweeper_mem_NP :
    minesweeperDec ∈ Cslib.Complexity.NP := by
  classical
  open Polynomial in
    refine ⟨C 8 * X * (C 6 * X + C 9), verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MinesweeperInstance) x with
  | none => simp [minesweeperDec, hx, verify]
  | some i =>
    simp only [minesweeperDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨ms, hms, hl⟩ := short_mines hw hf
      refine ⟨bitEncode ms, ?_, ?_⟩
      · simpa using certificate_bound hx hms hl
      · have hc := (check_iff hx (bitDecode_bitEncode ms)).mpr ⟨hw, hms⟩
        simp [verify, hx, hc]
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true] at hv
      obtain ⟨ms, hm⟩ := Option.isSome_iff_exists.mp hv.1.2
      obtain ⟨hw, hf⟩ := (check_iff hx hm).mp hv.2
      exact ⟨hw, feasible_of_fits hf⟩

end MetaMathlibExt.Complexity.NPComplete.Minesweeper
