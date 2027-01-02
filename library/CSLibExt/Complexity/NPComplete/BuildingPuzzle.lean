/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.LatinSquareCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.Complexity
public import Mathlib.Data.Fintype.Card
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Perm.Subperm

/-!
# BUILDING PUZZLE (SKYSCRAPERS) belongs to NP

The Building puzzle (Skyscrapers) is played on an `n × n` grid of cells, with some Building
numbers in `[n] = {1, …, n}` written next to the ends of the rows and columns (a line has two
ends, so there are at most `4n` Building numbers). A solution fills all `n²` cells with integers
in `[n]` so that

* the integers form an `n × n` Latin square (in each row and column every integer in `[n]`
  appears exactly once), and
* the Building condition holds: reading each cell as a building of that height, for every
  Building number `b` one sees exactly `b` buildings when looking along its line from the end
  where `b` is written; a building is hidden by any higher building in front of it.

INSTANCE: an `n × n` Building puzzle instance and an `n × n` partial Latin square `S`.
QUESTION: is there a solution to the instance that extends `S`?
(Haraguchi and Tanaka 2017, Section 1, state the problem in this form as the one Iwamoto and
Matsui 2016 prove NP-complete.)

The grid part reuses `LatinSquareCompletion`: `n` and the partial square `S`, row by row, with
`0` for a blank cell. The Building numbers are four lists of length `n`, with `0` for no
number: `top`/`bottom` entry `c` is written above/below column `c`, and `left`/`right` entry
`r` to the left/right of row `r`. `WellFormed` asks for `LatinSquareCompletion.WellFormed`
(`n ≥ 1`, an `n × n` grid with entries at most `n`), no nonzero integer repeated in a row or
column of `S` (a partial Latin square; the blank `0` may repeat), and Building numbers at most
`n`.

A building is seen from an end of its line exactly when it is higher than every building
between it and that end, so the number of buildings seen is the number of such cells.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The certificate gives the completed grid and the indices from `1` to `n - 1`. Prepending
zero gives a checked enumeration of `Fin n`. Every loop uses framed data, never the binary
size as fuel. For each nonzero clue, count the strictly visible buildings
with one empty frame per visible building and compare the tally with the clue. The extension
and injectivity checks also rule out repeated nonzero entries of the partial square.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BuildingPuzzle

@[expose] public section

open LatinSquareCompletion

/-- An instance: a size `n` and a list of rows of naturals, read as the partial Latin square
`S` (`0` = blank), and four lists of naturals, read as the Building numbers
`(top, bottom, left, right)` (`0` = none). The data are raw: `S` need not be an `n × n` grid
(`entry` reads a missing square as a blank), its entries may exceed `n`, a nonzero entry may
repeat in a row or column, and the four lists need not have length `n` or entries at most `n`;
these conditions and `n ≥ 1` belong to `WellFormed`. -/
abbrev BuildingPuzzleInstance :=
  LatinSquareCompletionInstance × (List ℕ × List ℕ × List ℕ × List ℕ)

/-- The grid size `n`. -/
def size (i : BuildingPuzzleInstance) : ℕ := i.1.1

/-- The entry of `S` in row `r`, column `c` (`0` = blank). -/
def entry (i : BuildingPuzzleInstance) (r c : ℕ) : ℕ := (i.1.2.getD r []).getD c 0

/-- Well-formedness: `S` is an `n × n` grid with entries at most `n` and `n ≥ 1`, no nonzero
integer appears twice in a row or column of `S` (`0` is a blank and may repeat), and the four
lists of Building numbers have length `n` and entries at most `n`. -/
def WellFormed (i : BuildingPuzzleInstance) : Prop :=
  LatinSquareCompletion.WellFormed i.1 ∧
    (∀ r < size i, ∀ c < size i, ∀ c' < size i, c ≠ c' → entry i r c ≠ 0 →
      entry i r c ≠ entry i r c') ∧
    (∀ c < size i, ∀ r < size i, ∀ r' < size i, r ≠ r' → entry i r c ≠ 0 →
      entry i r c ≠ entry i r' c) ∧
    i.2.1.length = size i ∧ i.2.2.1.length = size i ∧ i.2.2.2.1.length = size i ∧
    i.2.2.2.2.length = size i ∧
    ∀ b ∈ i.2.1 ++ i.2.2.1 ++ i.2.2.2.1 ++ i.2.2.2.2, b ≤ size i

/-- The filled grid `h` (heights) satisfies the Building numbers: for each nonzero Building
number `b`, exactly `b` cells of its line are higher than every cell between them and the end
where `b` is written. -/
def BuildingCondition (i : BuildingPuzzleInstance) (h : Fin (size i) → Fin (size i) → ℕ) :
    Prop :=
  (∀ c : Fin (size i), i.2.1.getD c 0 ≠ 0 →
    (Finset.univ.filter fun r => ∀ r' < r, h r' c < h r c).card = i.2.1.getD c 0) ∧
  (∀ c : Fin (size i), i.2.2.1.getD c 0 ≠ 0 →
    (Finset.univ.filter fun r => ∀ r', r < r' → h r' c < h r c).card = i.2.2.1.getD c 0) ∧
  (∀ r : Fin (size i), i.2.2.2.1.getD r 0 ≠ 0 →
    (Finset.univ.filter fun c => ∀ c' < c, h r c' < h r c).card = i.2.2.2.1.getD r 0) ∧
  ∀ r : Fin (size i), i.2.2.2.2.getD r 0 ≠ 0 →
    (Finset.univ.filter fun c => ∀ c', c < c' → h r c' < h r c).card = i.2.2.2.2.getD r 0

/-- Some filling `h` with integers in `[n]` is a Latin square (no integer twice in a row or a
column), extends `S`, and satisfies the Building condition. -/
def BuildingPuzzleFeasible (i : BuildingPuzzleInstance) : Prop :=
  ∃ h : Fin (size i) → Fin (size i) → ℕ,
    (∀ r c, 1 ≤ h r c ∧ h r c ≤ size i) ∧
    (∀ r, Function.Injective (h r)) ∧
    (∀ c, Function.Injective fun r => h r c) ∧
    (∀ r c : Fin (size i), entry i r c = 0 ∨ entry i r c = h r c) ∧
    BuildingCondition i h

open Classical in
/-- BUILDING PUZZLE as a decision problem over bitstrings. -/
noncomputable def buildingPuzzleDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := BuildingPuzzleInstance) x with
  | some i => decide (WellFormed i ∧ BuildingPuzzleFeasible i)
  | none => false

end

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MaximumLeafSpanningTree (natLtRaw natLtRaw_eq ascending ascending_iff decode_shift)
open MaximumWeightConnectedSubgraph (frames_of_decode)

private abbrev Bits := List Bool
private abbrev Grid := List (List ℕ)
private abbrev Cert := List ℕ × Grid

/-! ### Reading a row or column along the certified enumeration -/

private def pack (a b : Bits) := delimit a ++ b

-- Compare the indices in lockstep with their successors, including the terminal bound.
private def enumeration (n u : Bits) :=
  frameCountEq n u && all2 natLtRaw [] u (afterFrame u ++ delimit n)

private theorem enumeration_iff {u : Bits} {js : List ℕ} (h : bitDecode u = some js) (n : Bits) :
    enumeration n (pack [] u) = true ↔ 0 :: js = List.range (decodeNat n) := by
  have hu : bitDecode (pack [] u) = some (0 :: js) := by
    rw [pack, decode_list_delimit, h]; rfl
  have ht := decode_shift hu (s := n) (b := decodeNat n) rfl
  rw [enumeration, Bool.and_eq_true, frameCountEq_decode hu, decide_eq_true_eq,
    all2_decode hu ht (Q := fun a b => decide (a < b)) (fun _ _ _ _ ha hb => natLtRaw_eq [] ha hb)]
  change ((0 :: js).length = decodeNat n ∧ ascending id (0 :: js) (decodeNat n) = true) ↔ _
  rw [ascending_iff, List.map_id]
  constructor
  · rintro ⟨hlen, -, hp, hb⟩
    refine List.Perm.eq_of_pairwise' hp List.pairwise_lt_range ?_
    apply (List.perm_ext_iff_of_nodup hp.nodup List.nodup_range).mpr
    intro j
    rw [List.mem_range]
    exact ⟨hb j, MaximumLeafSpanningTree.mem_of_pairwise hp hb hlen⟩
  · intro he
    refine ⟨by rw [he, List.length_range], List.cons_ne_nil _ _, ?_, ?_⟩
    · rw [he]; exact List.pairwise_lt_range
    · rw [he]; exact fun _ ha => List.mem_range.mp ha

private theorem polyEnumeration {n u : Bits → Bits} (hn : IsPolyTime n) (hu : IsPolyTime u) :
    IsPolyTime fun s => enumeration (n s) (u s) := by
  refine combine Bool.and (polyFrameCountEq hn hu) (polyAll2 ?_ (polyConst []) hu
    (polyAppend (hu.comp polyAfterFrame) (hn.comp polyDelimit)))
  exact polyNatLt (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame)

-- A related list of payloads and decoded values stays related at a defaulted index
-- when their defaults correspond, even for a short row or a missing clue.
private theorem lookup {α : Type} [BitstringEncoding α] {x : Bits} {xs : List α}
    (hx : bitDecode x = some xs) (j : Bits) {d : α} (hd : bitDecode [] = some d) :
    bitDecode (frameAt j x) = some (xs.getD (decodeNat j) d) := by
  obtain ⟨ps, rfl, rel⟩ := frames_of_decode hx
  simp only [frameAt, undelimitBlocks_flatten_delimit]
  clear hx
  generalize decodeNat j = k
  induction rel generalizing k with
  | nil => simpa using hd
  | cons h _ ih =>
    cases k with
    | zero => exact h
    | succ k => exact ih k

private theorem allIndices {u c : Bits} {n : ℕ} {p : Bits → Bits → Bool}
    (hu : bitDecode u = some (List.range n)) (P : ℕ → Prop)
    (hp : ∀ b, p c b = true ↔ P (decodeNat b)) :
    allF p c u = true ↔ ∀ j : Fin n, P j := by
  classical
  rw [allF_decode hu (Q := fun j => decide (P j)) (fun b a ha => by
    rw [Bool.eq_iff_iff, hp, Option.some.inj ha, decide_eq_true_eq])]
  simp only [List.all_eq_true, Fin.forall_iff, List.mem_range, decide_eq_true_eq]

private def line (col : Bool) (G : Grid) (l j : ℕ) : ℕ :=
  if col then (G.getD j []).getD l 0 else (G.getD l []).getD j 0

-- The context `q` packs a line index followed by the grid.
private def height (col : Bool) (q j : Bits) : Bits :=
  if col then frameAt (firstFrame q) (frameAt j (afterFrame q))
  else frameAt j (frameAt (firstFrame q) (afterFrame q))

private theorem height_eq (col : Bool) {g : Bits} {G : Grid} (hg : bitDecode g = some G)
    (l j : Bits) :
    decodeNat (height col (delimit l ++ g) j) = line col G (decodeNat l) (decodeNat j) := by
  have e (a b : Bits) : decodeNat (frameAt b (frameAt a g)) =
      (G.getD (decodeNat a) []).getD (decodeNat b) 0 :=
    Option.some.inj (lookup (lookup hg a (d := []) rfl) b (d := 0) rfl)
  cases col <;> simp [height, e, line]

private def distinct (col : Bool) (g u : Bits) :=
  allF (fun q l => allF (fun t j => allF (fun s k =>
    !decide (decodeNat (height col (afterFrame s) (firstFrame s)) =
      decodeNat (height col (afterFrame s) k)) || decide (decodeNat (firstFrame s) = decodeNat k))
    (pack j (firstFrame t)) (afterFrame t)) (pack (pack l (firstFrame q)) (afterFrame q))
      (afterFrame q)) (pack g u) u

private theorem distinct_iff (col : Bool) {g u : Bits} {G : Grid} {n : ℕ}
    (hg : bitDecode g = some G) (hu : bitDecode u = some (List.range n)) :
    distinct col g u = true ↔ ∀ l : Fin n, Function.Injective fun j : Fin n => line col G l j := by
  unfold distinct
  refine (allIndices hu (fun l => ∀ j k : Fin n, line col G l j = line col G l k → j = k) ?_)
  intro l
  simp only [pack, firstFrame_delimit, afterFrame_delimit]
  refine allIndices hu (fun j => ∀ k : Fin n,
    line col G (decodeNat l) j = line col G (decodeNat l) k → j = k.val) ?_ |>.trans ?_
  · intro j
    simp only [firstFrame_delimit, afterFrame_delimit]
    refine allIndices hu (fun k => line col G (decodeNat l) (decodeNat j) =
      line col G (decodeNat l) k → decodeNat j = k) ?_
    intro k
    simp only [firstFrame_delimit, afterFrame_delimit, height_eq col hg]
    simp [imp_iff_not_or]
  · simp only [Fin.val_inj]

/-! ### Counting visible buildings from either end of every line -/

-- The state carries the remaining frames, the line context, and a unary tally. A successful
-- test contributes one empty frame, not a copy of the index. Once the input is exhausted the
-- state is fixed, so the bit length of the initial state gives enough fuel.
private def tick (P : Bits → Bits → Bool) (s : Bits) : Bits :=
  let rest := firstFrame s
  let c := firstFrame (afterFrame s)
  let mark := if !rest.isEmpty && P c (firstFrame rest) then [false] else []
  pack (afterFrame rest) (pack c (mark ++ afterFrame (afterFrame s)))

private def tally (P : Bits → Bits → Bool) (c u : Bits) :=
  let start := pack u (pack c [])
  afterFrame (afterFrame ((tick P)^[(bitEncode start).length + 1] start))

private theorem polyTally {P : Bits → Bits → Bool}
    (hp : IsPolyTime fun s => P (firstFrame s) (afterFrame s))
    {c u : Bits → Bits} (hc : IsPolyTime c) (hu : IsPolyTime u) :
    IsPolyTime fun s => tally P (c s) (u s) := by
  have f := polyFirstFrame
  have t := polyAfterFrame
  have test : IsPolyTime fun s => P (firstFrame (afterFrame s)) (firstFrame (firstFrame s)) := by
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
      (polyPack (t.comp f) (f.comp f)).comp hp
  have step : IsPolyTime (tick P) := polyPack (f.comp t) (polyPack (t.comp f)
    (polyAppend (polyIte (combine Bool.and (polyNotB (f.comp polyIsEmpty)) test)
      (polyConst [false]) (polyConst [])) (t.comp t)))
  have loop := IsPolyTime.iterate step 9 (fun s => by
    have := length_frames s
    have h := length_frames (afterFrame s)
    have h' := length_afterFrame_le (firstFrame s)
    rw [length_bitEncode_bits, length_bitEncode_bits]
    simp only [tick, pack, List.length_append, length_delimit]
    split <;> simp only [List.length_cons, List.length_nil] <;> omega)
  exact ((polyPack hu (polyPack hc (polyConst []))).comp loop).comp (t.comp t)

private theorem tally_eq {u c : Bits} {js : List ℕ} {P : Bits → Bits → Bool} {p : ℕ → Bool}
    (hu : bitDecode u = some js) (hp : ∀ b, P c b = p (decodeNat b)) (d : Bits) :
    frameCountEq d (tally P c u) = decide (js.countP p = decodeNat d) := by
  have run {ps : List Bits} {xs : List ℕ}
      (rel : List.Forall₂ (fun b a => bitDecode b = some a) ps xs)
      (fuel a : ℕ) (len : xs.length ≤ fuel) :
      (tick P)^[fuel] (pack (ps.map delimit).flatten (pack c (List.replicate a false))) =
        pack [] (pack c (List.replicate (a + xs.countP p) false)) := by
    induction rel generalizing fuel a with
    | nil =>
      simp only [List.map_nil, List.flatten_nil, List.countP_nil, Nat.add_zero]
      exact Function.iterate_fixed (by simp [tick, pack]) fuel
    | @cons b j ps xs h _ ih =>
      cases fuel with
      | zero => simp at len
      | succ fuel =>
        have hne : (delimit b ++ (ps.map delimit).flatten).isEmpty = false := by cases b <;> rfl
        have hl : xs.length ≤ fuel := Nat.le_of_succ_le_succ len
        rw [Function.iterate_succ_apply, List.map_cons, List.flatten_cons, List.countP_cons]
        simp only [tick, pack, firstFrame_delimit, afterFrame_delimit, hne, Bool.not_false,
          Bool.true_and, hp, Option.some.inj h]
        cases hj : p j
        · simpa only [pack, Bool.false_eq_true, ↓reduceIte, List.nil_append, Nat.add_zero]
            using ih fuel a hl
        · simpa only [pack, ↓reduceIte, List.singleton_append, List.replicate_succ,
            Nat.add_assoc, Nat.add_comm 1] using ih fuel (a + 1) hl
  have hk (k : ℕ) : bitDecode (List.replicate k false) = some (List.replicate k (0 : ℕ)) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change bitDecode (delimit [] ++ List.replicate k false) = some (0 :: List.replicate k (0 : ℕ))
      rw [decode_list_delimit, ih]; rfl
  obtain ⟨ps, rfl, rel⟩ := frames_of_decode hu
  have hlen := decoded_list_length_le hu
  have hr := run rel ((bitEncode (pack (ps.map delimit).flatten (pack c []))).length + 1) 0
    (by simp only [length_bitEncode_bits, pack, List.length_append, length_delimit]; omega)
  simp only [List.replicate_zero, Nat.zero_add] at hr
  simp only [tally, hr]
  simp only [pack, afterFrame_delimit, frameCountEq_decode (hk _), List.length_replicate]

private def nearer (back : Bool) (k j : ℕ) :=
  if back then decide (j < k) else decide (k < j)

-- Here `q` packs the line context and the enumeration. The inner loop looks for blockers.
private def visible (col back : Bool) (q j : Bits) :=
  allF (fun s k => !nearer back (decodeNat k) (decodeNat (firstFrame s)) ||
    decide (decodeNat (height col (afterFrame s) k) <
      decodeNat (height col (afterFrame s) (firstFrame s)))) (pack j (firstFrame q)) (afterFrame q)

private def side (col back : Bool) (clues g u : Bits) :=
  allF (fun q l =>
    let b := frameAt l (firstFrame q)
    b.isEmpty || frameCountEq b (tally (visible col back)
      (pack (pack l (firstFrame (afterFrame q))) (afterFrame (afterFrame q)))
      (afterFrame (afterFrame q)))) (pack clues (pack g u)) u

private theorem side_iff (col back : Bool) {clues g u : Bits} {bs : List ℕ} {G : Grid} {n : ℕ}
    (hb : bitDecode clues = some bs) (hg : bitDecode g = some G)
    (hu : bitDecode u = some (List.range n)) :
    side col back clues g u = true ↔ ∀ l : Fin n, bs.getD l 0 ≠ 0 →
      (Finset.univ.filter fun j : Fin n => ∀ k : Fin n, nearer back k j = true →
        line col G l k < line col G l j).card = bs.getD l 0 := by
  unfold side
  let seen (l j : ℕ) := ∀ k : Fin n, nearer back k j = true → line col G l k < line col G l j
  refine allIndices hu (fun l => bs.getD l 0 ≠ 0 →
    (Finset.univ.filter fun j : Fin n => seen l j).card = bs.getD l 0) ?_
  intro l
  let p (j : ℕ) := decide (seen (decodeNat l) j)
  have hvis (j : Bits) : visible col back (pack (pack l g) u) j = p (decodeNat j) := by
    rw [Bool.eq_iff_iff]
    unfold p visible
    rw [decide_eq_true_eq]
    simp only [pack, firstFrame_delimit, afterFrame_delimit]
    refine allIndices hu (fun k => nearer back k (decodeNat j) = true →
      line col G (decodeNat l) k < line col G (decodeNat l) (decodeNat j)) ?_
    intro k
    simp only [firstFrame_delimit, afterFrame_delimit, height_eq col hg]
    simp [imp_iff_not_or]
  have hf := tally_eq hu hvis (frameAt l clues)
  have hc : (List.range n).countP p =
      (Finset.univ.filter fun j : Fin n => seen (decodeNat l) j).card := by
    rw [← List.nodup_range.card_eq_countP (P := seen (decodeNat l)), List.toFinset_range]
    symm
    refine Finset.card_bij (fun j _ => j.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.isLt, (Finset.mem_filter.mp hj).2⟩
    · intro j hj
      obtain ⟨hj, hs⟩ := Finset.mem_filter.mp hj
      exact ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩
  have hb' : decodeNat (frameAt l clues) = bs.getD (decodeNat l) 0 :=
    Option.some.inj (lookup hb l (d := 0) rfl)
  simp only [pack, firstFrame_delimit, afterFrame_delimit] at hf ⊢
  rw [Bool.or_eq_true, List.isEmpty_iff, ← decodeNat_eq_zero_iff, hf,
    decide_eq_true_eq, hc, hb']
  simp [imp_iff_not_or]

/-! ### Checking the input and the completed grid -/

private def validList (n xs : Bits) :=
  frameCountEq n xs && allF (fun d b => !decide (decodeNat d < decodeNat b)) n xs

private def square (n g : Bits) := frameCountEq n g && allF validList n g

private theorem validList_iff {xs : Bits} {l : List ℕ} (h : bitDecode xs = some l) (n : Bits) :
    validList n xs = true ↔ l.length = decodeNat n ∧ ∀ a ∈ l, a ≤ decodeNat n := by
  rw [validList, frameCountEq_decode h,
    allF_decode h (Q := fun a => !decide (decodeNat n < a))
      (fun b a ha => by rw [Option.some.inj ha])]
  simp

private def Square (n : ℕ) (G : Grid) : Prop :=
  G.length = n ∧ ∀ r ∈ G, r.length = n ∧ ∀ a ∈ r, a ≤ n

private theorem square_iff {g : Bits} {G : Grid} (hg : bitDecode g = some G) (n : Bits) :
    square n g = true ↔ Square (decodeNat n) G := by
  classical
  rw [square, Square, frameCountEq_decode hg, allF_decode hg
    (Q := fun r => decide (r.length = decodeNat n ∧ ∀ a ∈ r, a ≤ decodeNat n)) (by
      intro b r hr
      rw [Bool.eq_iff_iff, validList_iff hr, decide_eq_true_eq])]
  simp

private def extendsGrid (s g u : Bits) :=
  allF (fun q r => allF (fun t c =>
    let a := frameAt c (firstFrame t)
    let b := frameAt c (afterFrame t)
    !b.isEmpty && (a.isEmpty || decide (decodeNat a = decodeNat b)))
    (pack (frameAt r (firstFrame q)) (frameAt r (firstFrame (afterFrame q))))
    (afterFrame (afterFrame q))) (pack s (pack g u)) u

private def filling (G : Grid) {n : ℕ} (r c : Fin n) := (G.getD r []).getD c 0

private theorem extendsGrid_iff {s g u : Bits} {S G : Grid} {n : ℕ}
    (hs : bitDecode s = some S) (hg : bitDecode g = some G)
    (hu : bitDecode u = some (List.range n)) :
    extendsGrid s g u = true ↔ ∀ r c : Fin n, 1 ≤ filling G r c ∧
      (filling S r c = 0 ∨ filling S r c = filling G r c) := by
  unfold extendsGrid
  refine allIndices hu (fun r => ∀ c : Fin n, 1 ≤ line false G r c ∧
    (line false S r c = 0 ∨ line false S r c = line false G r c)) ?_
  intro r
  simp only [pack, firstFrame_delimit, afterFrame_delimit]
  refine allIndices hu (fun c => 1 ≤ line false G (decodeNat r) c ∧
    (line false S (decodeNat r) c = 0 ∨
      line false S (decodeNat r) c = line false G (decodeNat r) c)) ?_
  intro c
  have a := Option.some.inj (lookup (lookup hs r (d := []) rfl) c (d := 0) rfl)
  have b := Option.some.inj (lookup (lookup hg r (d := []) rfl) c (d := 0) rfl)
  simp only [line, Bool.false_eq_true, ↓reduceIte, ← a, ← b]
  simp [Nat.one_le_iff_ne_zero, decodeNat_eq_zero_iff]

private def check (x w : Bits) :=
  let n := firstFrame (firstFrame x)
  let s := afterFrame (firstFrame x)
  let t := firstFrame (afterFrame x)
  let b := firstFrame (afterFrame (afterFrame x))
  let l := firstFrame (afterFrame (afterFrame (afterFrame x)))
  let r := afterFrame (afterFrame (afterFrame (afterFrame x)))
  let u := pack [] (firstFrame w)
  let g := afterFrame w
  enumeration n u && (square n s && square n g) &&
    (validList n t && validList n b && validList n l && validList n r) &&
    (extendsGrid s g u && distinct false g u && distinct true g u) &&
    (side true false t g u && side true true b g u && side false false l g u &&
      side false true r g u)

private def Solves (i : BuildingPuzzleInstance) (h : Fin (size i) → Fin (size i) → ℕ) : Prop :=
  (∀ r c, 1 ≤ h r c ∧ h r c ≤ size i) ∧
  (∀ r, Function.Injective (h r)) ∧ (∀ c, Function.Injective fun r => h r c) ∧
  (∀ r c : Fin (size i), entry i r c = 0 ∨ entry i r c = h r c) ∧ BuildingCondition i h

private theorem check_iff {x w : Bits} {i : BuildingPuzzleInstance} {js : List ℕ} {G : Grid}
    (hx : bitDecode x = some i) (hw : bitDecode w = some (js, G)) :
    check x w = true ↔ 0 :: js = List.range (size i) ∧ Square (size i) G ∧
      WellFormed i ∧ Solves i (filling G) := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hx
  obtain ⟨hn, hs⟩ := decode_pair_fields h₁
  obtain ⟨ht, h₃⟩ := decode_pair_fields h₂
  obtain ⟨hb, h₄⟩ := decode_pair_fields h₃
  obtain ⟨hl, hr⟩ := decode_pair_fields h₄
  obtain ⟨hj, hg⟩ := decode_pair_fields hw
  have en : decodeNat (firstFrame (firstFrame x)) = size i := Option.some.inj hn
  simp only [check, Bool.and_eq_true, enumeration_iff hj, square_iff hs, square_iff hg,
    validList_iff ht, validList_iff hb, validList_iff hl, validList_iff hr, en, and_assoc]
  refine and_congr_right fun he => ?_
  have hu : bitDecode (pack [] (firstFrame w)) = some (List.range (size i)) := by
    rw [← he, pack, decode_list_delimit, hj]; rfl
  have hnpos : 0 < size i := by
    have h := congrArg List.length he
    rw [List.length_cons, List.length_range] at h
    omega
  rw [extendsGrid_iff hs hg hu, distinct_iff false hg hu, distinct_iff true hg hu,
    side_iff true false ht hg hu, side_iff true true hb hg hu, side_iff false false hl hg hu,
    side_iff false true hr hg hu]
  simp only [WellFormed, LatinSquareCompletion.WellFormed, List.forall_mem_append, Solves,
    BuildingCondition, nearer, line, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
    ← Fin.lt_def, filling, entry]
  constructor
  · rintro ⟨⟨hlen, hrows⟩, hG, tl, tv, bl, bv, ll, lv, rl, rv, ext, rows, cols, vis⟩
    refine ⟨hG, ⟨⟨hnpos, hlen, fun r h => (hrows r h).1, fun r h => (hrows r h).2⟩,
      ?_, ?_, tl, bl, ll, rl, ⟨⟨tv, bv⟩, lv⟩, rv⟩,
      fun r c => ⟨(ext r c).1, ?_⟩, rows, cols, fun r c => (ext r c).2, vis⟩
    · intro r hr c hc d hd hne hn eq
      have h := (ext ⟨r, hr⟩ ⟨c, hc⟩).2.resolve_left hn
      have h' := (ext ⟨r, hr⟩ ⟨d, hd⟩).2.resolve_left (eq ▸ hn)
      exact hne (congrArg Fin.val (rows ⟨r, hr⟩ (a₁ := ⟨c, hc⟩) (a₂ := ⟨d, hd⟩)
        (h.symm.trans (eq.trans h'))))
    · intro c hc r hr d hd hne hn eq
      have h := (ext ⟨r, hr⟩ ⟨c, hc⟩).2.resolve_left hn
      have h' := (ext ⟨d, hd⟩ ⟨c, hc⟩).2.resolve_left (eq ▸ hn)
      exact hne (congrArg Fin.val (cols ⟨c, hc⟩ (a₁ := ⟨r, hr⟩) (a₂ := ⟨d, hd⟩)
        (h.symm.trans (eq.trans h'))))
    · have h := r.isLt.trans_eq hG.1.symm
      rw [List.getD_eq_getElem _ _ h]
      obtain ⟨hlen, hb⟩ := hG.2 _ (List.getElem_mem h)
      rw [List.getD_eq_getElem _ _ (c.isLt.trans_eq hlen.symm)]
      exact hb _ (List.getElem_mem _)
  · rintro ⟨hG, ⟨⟨-, hlen, hrows, bounds⟩, -, -, tl, bl, ll, rl, ⟨⟨tv, bv⟩, lv⟩, rv⟩,
      h, rows, cols, ext, vis⟩
    exact ⟨⟨hlen, fun r hr => ⟨hrows r hr, bounds r hr⟩⟩, hG, tl, tv, bl, bv, ll, lv, rl, rv,
      fun r c => ⟨(h r c).1, ext r c⟩, rows, cols, vis⟩

/-! ### Polynomial time on arbitrary bit strings -/

private theorem polyHeight (col : Bool) {q j : Bits → Bits} (hq : IsPolyTime q)
    (hj : IsPolyTime j) : IsPolyTime fun s => height col (q s) (j s) := by
  cases col
  · exact polyFrameAt hj (polyFrameAt (hq.comp polyFirstFrame) (hq.comp polyAfterFrame))
  · exact polyFrameAt (hq.comp polyFirstFrame) (polyFrameAt hj (hq.comp polyAfterFrame))

private theorem polyDistinct (col : Bool) {g u : Bits → Bits} (hg : IsPolyTime g)
    (hu : IsPolyTime u) : IsPolyTime fun s => distinct col (g s) (u s) := by
  have f := polyFirstFrame
  have t := polyAfterFrame
  refine polyAllF ?_ (polyPack hg hu) hu
  refine polyAllF ?_ (polyPack (polyPack t (f.comp f)) (f.comp t)) (f.comp t)
  refine polyAllF ?_ (polyPack t (f.comp f)) (f.comp t)
  exact combine Bool.or (polyNotB (polyNatEq (polyHeight col (f.comp t) (f.comp f))
    (polyHeight col (f.comp t) t))) (polyNatEq (f.comp f) t)

private theorem polyVisible (col back : Bool) :
    IsPolyTime fun s => visible col back (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have t := polyAfterFrame
  have h : IsPolyTime fun s => nearer back (decodeNat (afterFrame s))
      (decodeNat (firstFrame (firstFrame s))) := by
    cases back
    · exact polyNatLt t (f.comp f)
    · exact polyNatLt (f.comp f) t
  refine polyAllF ?_ (polyPack t (f.comp f)) (f.comp t)
  exact combine Bool.or (polyNotB h) (polyNatLt (polyHeight col (f.comp t) t)
    (polyHeight col (f.comp t) (f.comp f)))

private theorem polySide (col back : Bool) {clues g u : Bits → Bits} (hc : IsPolyTime clues)
    (hg : IsPolyTime g) (hu : IsPolyTime u) :
    IsPolyTime fun s => side col back (clues s) (g s) (u s) := by
  have f := polyFirstFrame
  have t := polyAfterFrame
  have b := polyFrameAt t (f.comp f)
  have is := (f.comp t).comp t
  have q := polyPack (polyPack t ((f.comp t).comp f)) is
  refine polyAllF ?_ (polyPack hc (polyPack hg hu)) hu
  exact combine Bool.or (b.comp polyIsEmpty) (polyFrameCountEq b
    (polyTally (polyVisible col back) q is))

private theorem polyList {n xs : Bits → Bits} (hn : IsPolyTime n) (hx : IsPolyTime xs) :
    IsPolyTime fun s => validList (n s) (xs s) := by
  refine combine Bool.and (polyFrameCountEq hn hx) (polyAllF ?_ hn hx)
  exact polyNotB (polyNatLt polyFirstFrame polyAfterFrame)

private theorem polySquare {n g : Bits → Bits} (hn : IsPolyTime n) (hg : IsPolyTime g) :
    IsPolyTime fun s => square (n s) (g s) := by
  refine combine Bool.and (polyFrameCountEq hn hg) (polyAllF ?_ hn hg)
  exact polyList polyFirstFrame polyAfterFrame

private theorem polyExtends {s g u : Bits → Bits} (hs : IsPolyTime s) (hg : IsPolyTime g)
    (hu : IsPolyTime u) : IsPolyTime fun x => extendsGrid (s x) (g x) (u x) := by
  have f := polyFirstFrame
  have t := polyAfterFrame
  have a := polyFrameAt t (f.comp f)
  have b := polyFrameAt t (f.comp t)
  refine polyAllF ?_ (polyPack hs (polyPack hg hu)) hu
  refine polyAllF ?_ (polyPack a (polyFrameAt t ((f.comp t).comp f))) ((f.comp t).comp t)
  exact combine Bool.and (polyNotB (b.comp polyIsEmpty))
    (combine Bool.or (a.comp polyIsEmpty) (polyNatEq a b))

private theorem polyCheck {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => check (x s) (w s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have n := (hx.comp f).comp f
  have s := (hx.comp f).comp a
  have t := (hx.comp a).comp f
  have b := ((hx.comp a).comp a).comp f
  have l := (((hx.comp a).comp a).comp a).comp f
  have r := (((hx.comp a).comp a).comp a).comp a
  have u := polyPack (polyConst []) (hw.comp f)
  have g := hw.comp a
  have shape := combine Bool.and (polyEnumeration n u)
    (combine Bool.and (polySquare n s) (polySquare n g))
  have clues := combine Bool.and (combine Bool.and (combine Bool.and
    (polyList n t) (polyList n b)) (polyList n l)) (polyList n r)
  have latin := combine Bool.and (combine Bool.and (polyExtends s g u)
    (polyDistinct false g u)) (polyDistinct true g u)
  have views := combine Bool.and (combine Bool.and (combine Bool.and (polySide true false t g u)
    (polySide true true b g u)) (polySide false false l g u)) (polySide false true r g u)
  exact combine Bool.and (combine Bool.and (combine Bool.and shape clues) latin) views

private def verify (p : Bits × Bits) : Bool :=
  (bitDecode (α := BuildingPuzzleInstance) p.1).isSome &&
    (bitDecode (α := Cert) p.2).isSome && check p.1 p.2

private theorem polyVerify : IsPolyTime verify := by
  have l := polyDecodable_list polyDecodable_nat
  have grid := polyDecodable_list l
  have input := polyDecodable_prod (polyDecodable_prod polyDecodable_nat grid)
    (polyDecodable_prod l (polyDecodable_prod l (polyDecodable_prod l l)))
  have strip : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp strip
  have w := polyAfterFrame.comp strip
  have decodes := combine Bool.and (input _ x) (polyDecodable_prod l grid _ w)
  refine polyFromRaw (combine Bool.and decodes (polyCheck x w)) ?_
  rintro ⟨a, b⟩
  simp only [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

/-! ### Certificate size and membership -/

private theorem certBound {x : Bits} {i : BuildingPuzzleInstance} {G : Grid}
    (hx : bitDecode x = some i) (hi : WellFormed i) (hG : Square (size i) G) :
    (bitEncode ((List.range (size i)).tail, G)).length ≤ 16 * (x.length + 1) ^ 3 := by
  -- The top clues alone supply `n` frames, even with no nonzero clues.
  have hn : size i ≤ x.length := hi.2.2.2.1.symm.trans_le (decoded_middle_list_length_le hx)
  let m := x.length + 1
  have hu := bounded_nat_list_encode_length_le (List.range (size i)).tail m
    (by simp only [List.length_tail, List.length_range, m]; omega)
    (fun _ ha => (List.mem_range.mp (List.mem_of_mem_tail ha)).trans_le (by unfold m; omega))
  have hg : (bitEncode G).length ≤ m * (2 * (m * (2 * m + 1)) + 1) := by
    refine (MaximumLeafSpanningTree.length_encode_list_le G (B := m * (2 * m + 1)) ?_).trans
      (Nat.mul_le_mul_right _ (by rw [hG.1]; unfold m; omega))
    intro row hr
    obtain ⟨hlen, h⟩ := hG.2 row hr
    exact bounded_nat_list_encode_length_le row m (by rw [hlen]; unfold m; omega)
      (fun a ha => Nat.lt_succ_of_le ((h a ha).trans hn))
  change (delimit (bitEncode (List.range (size i)).tail) ++ bitEncode G).length ≤ _
  rw [List.length_append, length_delimit]
  unfold m at hu hg
  nlinarith [Nat.zero_le (x.length ^ 3)]

/-- **BUILDING PUZZLE (SKYSCRAPERS) belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem buildingPuzzle_mem_NP :
    buildingPuzzleDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 16 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := BuildingPuzzleInstance) x with
  | none => simp [buildingPuzzleDec, hx, verify]
  | some i =>
    simp only [buildingPuzzleDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hi, h, hs⟩
      let G := List.ofFn fun r => List.ofFn (h r)
      have hG : Square (size i) G := by
        refine ⟨List.length_ofFn, ?_⟩
        intro row hr
        obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hr
        refine ⟨List.length_ofFn, ?_⟩
        intro a ha
        obtain ⟨c, rfl⟩ := List.mem_ofFn.mp ha
        exact (hs.1 r c).2
      have he : @filling G (size i) = h := by
        funext r c
        have hr : r.val < G.length := r.isLt.trans_eq hG.1.symm
        rw [filling, List.getD_eq_getElem _ _ hr, List.getElem_ofFn,
          List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
      have hj : 0 :: (List.range (size i)).tail = List.range (size i) := by
        have hn : 0 < size i := hi.1.1
        cases hsize : size i with
        | zero => omega
        | succ n => rw [List.range_succ_eq_map]; rfl
      let w := ((List.range (size i)).tail, G)
      refine ⟨bitEncode w, by simpa [w] using certBound hx hi hG, ?_⟩
      simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
      exact (check_iff hx (bitDecode_bitEncode w)).mpr ⟨hj, hG, hi, by rw [he]; exact hs⟩
    · rintro ⟨w, -, hw⟩
      rw [verify, Bool.and_eq_true, Bool.and_eq_true] at hw
      obtain ⟨⟨js, G⟩, hd⟩ := Option.isSome_iff_exists.mp hw.1.2
      obtain ⟨-, -, hi, hs⟩ := (check_iff hx hd).mp hw.2
      exact ⟨hi, filling G, hs⟩

end MetaMathlibExt.Complexity.NPComplete.BuildingPuzzle
