/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Range

/-!
# SUDOKU belongs to NP

A generalized Sudoku instance: block size `n` and an `n^2` by `n^2` grid with entries `0`
(blank) through `n^2`. The question is whether the grid can be completed so that every row,
column, and `n` by `n` block is a permutation of `1, …, n^2`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The certificate supplies both a completed grid and the indices `1, …, n²` split into `n` bands
of `n` consecutive indices. Checking lengths, bounds and strict increase pins down the bands.
This lets the verifier visit each block using just loops over frames and indexed lookups, without
ever building a range from an untrusted binary number. In each row, column or block it suffices
to check that every digit occurs, since the number of cells is already known.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Sudoku

@[expose] public section

/-- **Sudoku instances.** A Sudoku instance is a pair $(n, G)$ of a natural number $n$, the block
size, and a grid $G$ given as a finite list of rows, each row a finite list of natural numbers;
an entry $0$ stands for a blank cell. -/
abbrev SudokuInstance := ℕ × List (List ℕ)

/-- **Well-formed Sudoku instances.** A Sudoku instance $(n, G)$, with block size $n$ and grid $G$
a list of rows of natural numbers, is well formed when $n > 0$, $G$ has exactly $n^2$ rows, every
row of $G$ has exactly $n^2$ entries, and every entry of $G$ is at most $n^2$. -/
def WellFormed (i : SudokuInstance) : Prop :=
  0 < i.1 ∧ i.2.length = i.1 * i.1 ∧ (∀ row ∈ i.2, row.length = i.1 * i.1) ∧
    ∀ row ∈ i.2, ∀ x ∈ row, x ≤ i.1 * i.1

/-- **Feasible Sudoku instances.** A Sudoku instance $(n, G)$, with block size $n$ and grid $G$ a
list of rows of natural numbers, is feasible when there is a grid $C$ of natural numbers with
exactly $n^2$ rows, each of exactly $n^2$ entries, such that, indexing rows and columns from $0$:
for all $r, c < n^2$ the entry $G_{rc}$ is $0$ or equals $C_{rc}$, where an entry missing from
$G$ counts as $0$; every row of $C$ and every column of $C$ lists each of $1, \dots, n^2$ exactly
once; and for all $b, b' < n$ the $n^2$ entries $C_{bn + i,\, b'n + j}$ with $i, j < n$ list each
of $1, \dots, n^2$ exactly once. -/
def SudokuFeasible
    (i : SudokuInstance) : Prop :=
  ∃ completion : List (List ℕ), completion.length = i.1 * i.1 ∧
    (∀ row ∈ completion, row.length = i.1 * i.1) ∧
    (∀ r < i.1 * i.1, ∀ c < i.1 * i.1, (i.2.getD r []).getD c 0 = 0 ∨
      (i.2.getD r []).getD c 0 = (completion.getD r []).getD c 0) ∧
    (∀ r < i.1 * i.1,
      (completion.getD r []).Perm ((List.range (i.1 * i.1)).map (· + 1))) ∧
    (∀ c < i.1 * i.1,
      ((List.range (i.1 * i.1)).map
        (fun r => (completion.getD r []).getD c 0)).Perm
        ((List.range (i.1 * i.1)).map (· + 1))) ∧
    ∀ br < i.1, ∀ bc < i.1,
      ((List.range (i.1 * i.1)).map (fun t =>
        (completion.getD (br * i.1 + t / i.1) []).getD (bc * i.1 + t % i.1) 0)).Perm
        ((List.range (i.1 * i.1)).map (· + 1))

open Classical in
/-- **SUDOKU as a decision problem.** The decision problem SUDOKU accepts a bitstring $x$ exactly
when $x$ decodes, under the canonical bitstring encoding of pairs of a natural number and a finite
list of finite lists of natural numbers, to a Sudoku instance that is well formed and feasible.
It rejects every bitstring that does not decode to an instance. -/
noncomputable def sudokuDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := SudokuInstance) x with
  | some i => decide (WellFormed i ∧ SudokuFeasible i)
  | none => false

end

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (unframeBits polyBlocks blocks_frame polyAppend)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Grid := List (List ℕ)
private abbrev Bits := List Bool
private abbrev Cert := Grid × Grid

/-! ### Certifying the index bands -/

private def digits (m : ℕ) := (List.range m).map (· + 1)

private def bands (n k : ℕ) : Grid :=
  (List.range k).map fun b => (List.range n).map fun j => b * n + j + 1

private theorem flatten_bands (n k : ℕ) : (bands n k).flatten = digits (k * n) := by
  induction k with
  | zero => simp [bands, digits]
  | succ k ih =>
    rw [bands, List.range_succ, List.map_append, List.flatten_append]
    unfold bands at ih
    rw [ih, Nat.succ_mul, digits, digits, List.range_add, List.map_append]
    simp [Function.comp_def]

private theorem bands_size (n : ℕ) :
    (bands n n).length = n ∧ ∀ row ∈ bands n n, row.length = n := by
  simp [bands]

private theorem unique_bands {n : ℕ} {g h : Grid}
    (gs : ∀ r ∈ g, r.length = n) (hs : ∀ r ∈ h, r.length = n)
    (len : g.length = h.length) (eq : g.flatten = h.flatten) : g = h := by
  induction g generalizing h with
  | nil => simpa using len.symm
  | cons a g ih =>
    cases h with
    | nil => simp at len
    | cons b h =>
      simp only [List.forall_mem_cons] at gs hs
      obtain ⟨rfl, e⟩ := List.append_inj (by simpa only [List.flatten_cons] using eq :
        a ++ g.flatten = b ++ h.flatten) (gs.1.trans hs.1.symm)
      rw [ih gs.2 hs.2 (by simpa using len) e]

private theorem length_square {g : Grid} {n : ℕ} (h : ∀ row ∈ g, row.length = n) :
    g.flatten.length = g.length * n := by
  induction g with
  | nil => simp
  | cons r g ih =>
    rw [List.forall_mem_cons] at h
    simp [h.1, ih h.2, Nat.succ_mul, Nat.add_comm]

private theorem digits_sorted (m : ℕ) : (digits m).Pairwise (· < ·) :=
  List.pairwise_map.mpr (List.pairwise_lt_range.imp fun h => Nat.succ_lt_succ h)

private theorem mem_digits {a m : ℕ} : a ∈ digits m ↔ 0 < a ∧ a ≤ m := by
  simp only [digits, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; omega
  · intro h; exact ⟨a - 1, by omega, by omega⟩

-- Compare successive entries, padding with zero at the start and end.
private theorem increasing_iff (xs : List ℕ) (hp : ∀ a ∈ xs, 0 < a) :
    (∀ p ∈ (0 :: xs).zip (xs ++ [0]), p.2 = 0 ∨ p.1 < p.2) ↔ xs.Pairwise (· < ·) := by
  rw [← List.isChain_iff_pairwise, List.isChain_iff_getElem]
  constructor
  · intro h i hi
    have hidx : i + 1 < ((0 :: xs).zip (xs ++ [0])).length := by simp; omega
    have h' := h _ (List.getElem_mem hidx)
    simp only [List.getElem_zip, List.getElem_cons_succ, List.getElem_append_left hi] at h'
    exact h'.resolve_left (hp _ (List.getElem_mem hi)).ne'
  · intro h p hmem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
    rw [List.getElem_zip]
    by_cases he : i < xs.length
    · rw [List.getElem_append_left he]
      right
      cases i with
      | zero => exact hp _ (List.getElem_mem he)
      | succ j => exact h j he
    · have : i = xs.length := by simp at hi; omega
      subst i
      simp

private theorem ordered_digits (xs : List ℕ) :
    ((∀ a ∈ xs, 0 < a ∧ a ≤ xs.length) ∧
      (∀ p ∈ (0 :: xs).zip (xs ++ [0]), p.2 = 0 ∨ p.1 < p.2)) ↔ xs = digits xs.length := by
  constructor
  · rintro ⟨bounds, inc⟩
    have hs := (increasing_iff xs fun a ha => (bounds a ha).1).mp inc
    have hsub : xs ⊆ digits xs.length := fun _ ha => mem_digits.mpr (bounds _ ha)
    have perm := (hs.nodup.subperm hsub).perm_of_length_le (by simp [digits])
    exact perm.eq_of_pairwise' hs (digits_sorted _)
  · intro eq
    have h : ∀ a ∈ xs, 0 < a ∧ a ≤ xs.length := fun a ha =>
      mem_digits.mp (eq ▸ ha : a ∈ digits xs.length)
    refine ⟨h, (increasing_iff xs fun a ha => (h a ha).1).mpr ?_⟩
    rw [eq]
    exact digits_sorted _

/-! ### Decoding the raw loops -/

private def pack (a b : Bits) := delimit a ++ b

private theorem all_iff {α : Type} [BitstringEncoding α] {raw c : Bits} {xs : List α}
    (h : bitDecode raw = some xs) {P : Bits → Bits → Bool} {Q : α → Prop}
    (he : ∀ b a, bitDecode b = some a → (P c b = true ↔ Q a)) :
    allF P c raw = true ↔ ∀ a ∈ xs, Q a := by
  classical
  rw [allF_decode h (Q := fun a => decide (Q a)) (fun b a hb => by
    exact Bool.eq_iff_iff.mpr (by simpa using he b a hb))]
  simp

private theorem any_iff {α : Type} [BitstringEncoding α] {raw c : Bits} {xs : List α}
    (h : bitDecode raw = some xs) {P : Bits → Bits → Bool} {Q : α → Prop}
    (he : ∀ b a, bitDecode b = some a → (P c b = true ↔ Q a)) :
    anyF P c raw = true ↔ ∃ a ∈ xs, Q a := by
  classical
  rw [anyF_decode h (Q := fun a => decide (Q a)) (fun b a hb => by
    exact Bool.eq_iff_iff.mpr (by simpa using he b a hb))]
  simp

private theorem decode_join {α : Type} [BitstringEncoding α] {x y : Bits} {xs ys : List α}
    (hx : bitDecode x = some xs) (hy : bitDecode y = some ys) :
    bitDecode (x ++ y) = some (xs ++ ys) := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some xs at hx
  obtain ⟨ps, hp, ha⟩ := Option.bind_eq_some_iff.mp hx
  rw [blocks_decode_sound hp]
  have hrel := List.mapM_eq_some_iff_forall₂.mp ha
  clear hp ha hx
  induction hrel with
  | nil => exact hy
  | cons hb _ ih =>
    simp only [List.map_cons, List.flatten_cons, List.append_assoc, decode_list_delimit,
      hb, Option.bind_some, List.cons_append]
    rw [ih]
    rfl

private theorem decode_flat {x : Bits} {g : Grid} (h : bitDecode x = some g) :
    bitDecode (unframeBits x) = some g.flatten := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some g at h
  obtain ⟨ps, hp, ha⟩ := Option.bind_eq_some_iff.mp h
  rw [blocks_decode_sound hp]
  have hrel := List.mapM_eq_some_iff_forall₂.mp ha
  clear hp ha h
  unfold unframeBits
  induction hrel with
  | nil => rw [List.map_nil, List.flatten_nil, StreamScan.blocks_nil]; rfl
  | cons hb _ ih =>
    rw [List.map_cons, List.flatten_cons, blocks_frame, List.flatten_cons]
    simpa using decode_join hb ih

private theorem decode_pad {α : Type} [BitstringEncoding α] {x : Bits} {xs : List α}
    (hx : bitDecode x = some xs) {d : α} (hd : bitDecode [] = some d) :
    bitDecode (pack [] x) = some (d :: xs) := by
  rw [pack, decode_list_delimit, hd, hx]
  rfl

private def ordered (x : Bits) :=
  allF (fun s a => !a.isEmpty && frameLt a s) (pack [] x) x &&
  all2 (fun _ a b => b.isEmpty || decide (decodeNat a < decodeNat b)) [] (pack [] x)
    (x ++ [false])

private theorem ordered_spec {x : Bits} {xs : List ℕ} (hx : bitDecode x = some xs) :
    ordered x = true ↔ xs = digits xs.length := by
  have hp := decode_pad hx (d := 0) rfl
  have ht := decode_join hx (y := [false]) (ys := [0]) rfl
  rw [ordered, Bool.and_eq_true, ← ordered_digits]
  apply and_congr
  · refine all_iff hx fun a i ha => ?_
    rw [Bool.and_eq_true, frameLt_decode hp, ← Option.some.inj ha]
    simp [Nat.pos_iff_ne_zero, decodeNat_eq_zero_iff]
  · rw [all2_decode hp ht (Q := fun a b => decide (b = 0 ∨ a < b)) (by
      intro a b i j hi hj
      rw [← Option.some.inj hi, ← Option.some.inj hj]
      apply Bool.eq_iff_iff.mpr
      simp [decodeNat_eq_zero_iff])]
    simp

private def checkBands (n bs : Bits) : Bool :=
  frameCountEq n bs && allF frameCountEq n bs && ordered (unframeBits bs)

private theorem bands_spec {bs n : Bits} {g : Grid} (hg : bitDecode bs = some g) :
    checkBands n bs = true ↔ g = bands (decodeNat n) (decodeNat n) := by
  have hs := bands_size (decodeNat n)
  rw [checkBands, Bool.and_eq_true, Bool.and_eq_true, frameCountEq_decode hg,
    decide_eq_true_eq, ordered_spec (decode_flat hg), all_iff hg
      (Q := fun row => row.length = decodeNat n) (fun b row hb => by
        rw [frameCountEq_decode hb, decide_eq_true_eq])]
  constructor
  · rintro ⟨⟨hlen, hr⟩, he⟩
    rw [length_square hr, hlen] at he
    exact unique_bands hr hs.2 (hlen.trans hs.1.symm) (he.trans (flatten_bands _ _).symm)
  · rintro rfl
    exact ⟨hs, by simp [flatten_bands, digits]⟩

private def sameSize (x y : Bits) := all2 (fun _ _ _ => true) [] x y

private theorem sameSize_spec {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {x y : Bits} {xs : List α} {ys : List β} (hx : bitDecode x = some xs)
    (hy : bitDecode y = some ys) : sameSize x y = true ↔ xs.length = ys.length := by
  rw [sameSize, all2_decode hx hy (Q := fun _ _ => true) (fun _ _ _ _ _ _ => rfl)]
  simp

private def square (g x : Bits) := sameSize g x && allF (fun s r => sameSize r s) x g

private theorem square_spec {g x : Bits} {G : Grid} {xs : List ℕ} (hg : bitDecode g = some G)
    (hx : bitDecode x = some xs) :
    square g x = true ↔ G.length = xs.length ∧ ∀ r ∈ G, r.length = xs.length := by
  rw [square, Bool.and_eq_true, sameSize_spec hg hx]
  exact and_congr_right' (all_iff hg fun _ _ hr => sameSize_spec hr hx)

private def valid (n g x : Bits) :=
  !n.isEmpty && square g x && allF (fun s r => allF (fun t a => frameLt a t) s r) (pack [] x) g

private theorem valid_spec {g x n : Bits} {G : Grid} {m : ℕ} (hg : bitDecode g = some G)
    (hn : decodeNat n = m) (hx : bitDecode x = some (digits (m * m))) :
    valid n g x = true ↔ WellFormed (m, G) := by
  subst m
  rw [valid, Bool.and_eq_true, Bool.and_eq_true, square_spec hg hx,
    all_iff hg (Q := fun r => ∀ i ∈ r, i ≤ decodeNat n * decodeNat n) (by
      intro b r hr
      refine all_iff hr fun a i hi => ?_
      rw [frameLt_decode (decode_pad hx (d := 0) rfl), Option.some.inj hi]
      simp [digits])]
  simp [WellFormed, Nat.pos_iff_ne_zero, decodeNat_eq_zero_iff, digits, and_assoc]

/-! ### One-based cell access and rectangular regions -/

private theorem lookup {α : Type} [BitstringEncoding α] {x : Bits} {xs : List α}
    (hx : bitDecode x = some xs) {d : α} (hd : bitDecode [] = some d) (j : Bits) :
    bitDecode (frameAt j x) = some (xs.getD (decodeNat j) d) := by
  by_cases hj : decodeNat j < xs.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact frameAt_decode hx hj
  · rw [List.getD_eq_default _ _ (by omega)]
    change (undelimitBlocks x).bind (List.mapM bitDecode) = some xs at hx
    obtain ⟨ps, hp, ha⟩ := Option.bind_eq_some_iff.mp hx
    have hl := (List.mapM_eq_some_iff_forall₂.mp ha).length_eq
    simp only [frameAt, hp]
    rw [List.getD_eq_default _ _ (by omega)]
    exact hd

private def cell (G : Grid) (r c : ℕ) := (0 :: ([] :: G).getD r []).getD c 0

private def rawCell (g r c : Bits) := frameAt c (pack [] (frameAt r (pack [] g)))

private theorem rawCell_spec {g r c : Bits} {G : Grid} {i j : ℕ} (hg : bitDecode g = some G)
    (hi : bitDecode r = some i) (hj : bitDecode c = some j) :
    decodeNat (rawCell g r c) = cell G i j := by
  have hr := lookup (decode_pad hg (d := []) rfl) (d := []) rfl r
  have hc := lookup (decode_pad hr (d := 0) rfl) (d := 0) rfl c
  rw [Option.some.inj hi, Option.some.inj hj] at hc
  exact Option.some.inj hc

-- A rectangle is determined by two lists of indices. The context `p` packs the grid
-- and a digit. At the inner loop we have packed the row index in front of that pair.
private def occurs (p rows cols : Bits) : Bool :=
  anyF (fun q r => anyF (fun t c =>
    decide (decodeNat (rawCell (firstFrame (afterFrame t)) (firstFrame t) c) =
      decodeNat (afterFrame (afterFrame t)))) (pack r (firstFrame q)) (afterFrame q))
    (pack p cols) rows

private def Occurs (G : Grid) (k : ℕ) (rs cs : List ℕ) : Prop :=
  ∃ i ∈ rs, ∃ j ∈ cs, cell G i j = k

private theorem occurs_spec {g k rows cols : Bits} {G : Grid} {a : ℕ} {rs cs : List ℕ}
    (hg : bitDecode g = some G) (hk : bitDecode k = some a)
    (hr : bitDecode rows = some rs) (hc : bitDecode cols = some cs) :
    occurs (pack g k) rows cols = true ↔ Occurs G a rs cs := by
  unfold occurs Occurs
  refine any_iff hr fun r i hi => ?_
  simp only [pack, firstFrame_delimit, afterFrame_delimit]
  refine any_iff hc fun c j hj => ?_
  simp only [firstFrame_delimit, afterFrame_delimit, rawCell_spec hg hi hj, Option.some.inj hk,
    decide_eq_true_eq]

private def linesOK (p x : Bits) :=
  allF (fun q r => occurs (firstFrame q) (pack r []) (afterFrame q) &&
    occurs (firstFrame q) (afterFrame q) (pack r [])) (pack p x) x

private def blocksOK (p bs : Bits) :=
  allF (fun q rs => allF (fun t cs => occurs (firstFrame t) (afterFrame t) cs)
    (pack (firstFrame q) rs) (afterFrame q)) (pack p bs) bs

private def cover (g x bs : Bits) :=
  allF (fun q k => linesOK (pack (firstFrame q) k) (firstFrame (afterFrame q)) &&
    blocksOK (pack (firstFrame q) k) (afterFrame (afterFrame q))) (pack g (pack x bs)) x

private theorem cover_spec {g x bs : Bits} {G B : Grid} {xs : List ℕ}
    (hg : bitDecode g = some G) (hx : bitDecode x = some xs) (hb : bitDecode bs = some B) :
    cover g x bs = true ↔ ∀ a ∈ xs,
      (∀ i ∈ xs, Occurs G a [i] xs ∧ Occurs G a xs [i]) ∧
      (∀ rs ∈ B, ∀ cs ∈ B, Occurs G a rs cs) := by
  unfold cover
  refine all_iff hx fun k a hk => ?_
  simp only [pack, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true]
  apply and_congr
  · unfold linesOK
    refine all_iff hx fun r i hi => ?_
    have hr : bitDecode (pack r []) = some [i] := by rw [pack, decode_list_delimit, hi]; rfl
    simp only [pack, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true]
    exact and_congr (occurs_spec hg hk hr hx) (occurs_spec hg hk hx hr)
  · unfold blocksOK
    refine all_iff hb fun r rs hr => ?_
    simp only [pack, firstFrame_delimit, afterFrame_delimit]
    refine all_iff hb fun c cs hc => ?_
    simp only [firstFrame_delimit, afterFrame_delimit]
    exact occurs_spec hg hk hr hc

private def clues (g w x : Bits) :=
  allF (fun q r => allF (fun p c =>
    let a := rawCell (firstFrame (afterFrame p)) (firstFrame p) c
    a.isEmpty || decide (decodeNat a =
      decodeNat (rawCell (afterFrame (afterFrame p)) (firstFrame p) c)))
    (pack r (firstFrame q)) (afterFrame q)) (pack (pack g w) x) x

private theorem clues_spec {g w x : Bits} {G W : Grid} {xs : List ℕ}
    (hg : bitDecode g = some G) (hw : bitDecode w = some W) (hx : bitDecode x = some xs) :
    clues g w x = true ↔ ∀ i ∈ xs, ∀ j ∈ xs, cell G i j = 0 ∨ cell G i j = cell W i j := by
  unfold clues
  refine all_iff hx fun r i hi => ?_
  simp only [pack, firstFrame_delimit, afterFrame_delimit]
  refine all_iff hx fun c j hj => ?_
  simp only [firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true, List.isEmpty_iff,
    ← decodeNat_eq_zero_iff, decide_eq_true_eq, rawCell_spec hg hi hj, rawCell_spec hw hi hj]

/-! ### Correctness of the verifier -/

private def column (G : Grid) (m c : ℕ) :=
  (List.range m).map fun r => (G.getD r []).getD c 0

private def block (G : Grid) (n b d : ℕ) :=
  (List.range (n * n)).map fun t =>
    (G.getD (b * n + t / n) []).getD (d * n + t % n) 0

private theorem lines_iff {G : Grid} {m a i : ℕ} (hi : i < m)
    (hl : G.length = m) (hr : ∀ r ∈ G, r.length = m) :
    (Occurs G a [i + 1] (digits m) ∧ Occurs G a (digits m) [i + 1]) ↔
      a ∈ G.getD i [] ∧ a ∈ column G m i := by
  have hrow : (G.getD i []).length = m := by
    rw [List.getD_eq_getElem _ _ (hi.trans_eq hl.symm)]
    exact hr _ (List.getElem_mem _)
  apply and_congr
  · suffices (∃ j < m, (G.getD i []).getD j 0 = a) ↔ a ∈ G.getD i [] by
      simpa [Occurs, digits, cell, List.mem_map] using this
    constructor
    · rintro ⟨j, hj, eq⟩
      have hj' := hj.trans_eq hrow.symm
      rw [List.getD_eq_getElem _ _ hj'] at eq
      exact List.mem_iff_getElem.mpr ⟨j, hj', eq⟩
    · intro ha
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
      exact ⟨j, hj.trans_eq hrow, List.getD_eq_getElem _ _ hj⟩
  · simp [Occurs, digits, cell, column, List.mem_map]

private theorem block_iff {G : Grid} {n : ℕ} (hn : 0 < n) (a b d : ℕ) :
    Occurs G a ((List.range n).map fun i => b * n + i + 1)
      ((List.range n).map fun j => d * n + j + 1) ↔ a ∈ block G n b d := by
  suffices (∃ i < n, ∃ j < n, (G.getD (b * n + i) []).getD (d * n + j) 0 = a) ↔
      ∃ t < n * n, (G.getD (b * n + t / n) []).getD (d * n + t % n) 0 = a by
    simpa [Occurs, cell, block, List.mem_map] using this
  constructor
  · rintro ⟨i, hi, j, hj, eq⟩
    have ht : n * i + j < n * n := by
      have := Nat.mul_le_mul_left n hi
      rw [Nat.mul_succ] at this
      omega
    refine ⟨n * i + j, ht, ?_⟩
    rwa [Nat.mul_add_div hn, Nat.div_eq_of_lt hj, Nat.add_zero, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hj]
  · rintro ⟨t, ht, eq⟩
    exact ⟨t / n, (Nat.div_lt_iff_lt_mul hn).mpr ht, t % n, Nat.mod_lt _ hn, eq⟩

private theorem perm_iff {l : List ℕ} {m : ℕ} (h : l.length = m) :
    l.Perm (digits m) ↔ ∀ a ∈ digits m, a ∈ l := by
  refine ⟨fun hp _ ha => hp.mem_iff.mpr ha, fun hs => ?_⟩
  exact (((digits_sorted m).nodup.subperm hs).perm_of_length_le (by simp [h, digits])).symm

private theorem cover_iff {g x bs : Bits} {G : Grid} {n : ℕ} (hn : 0 < n)
    (hg : bitDecode g = some G) (hx : bitDecode x = some (digits (n * n)))
    (hb : bitDecode bs = some (bands n n)) (hl : G.length = n * n)
    (hr : ∀ r ∈ G, r.length = n * n) :
    cover g x bs = true ↔
      (∀ r < n * n, (G.getD r []).Perm (digits (n * n))) ∧
      (∀ c < n * n, (column G (n * n) c).Perm (digits (n * n))) ∧
      ∀ b < n, ∀ d < n, (block G n b d).Perm (digits (n * n)) := by
  rw [cover_spec hg hx hb]
  have rowLen : ∀ r < n * n, (G.getD r []).length = n * n := by
    intro r h
    rw [List.getD_eq_getElem _ _ (h.trans_eq hl.symm)]
    exact hr _ (List.getElem_mem _)
  constructor
  · intro h
    refine ⟨fun r h' => (perm_iff (rowLen r h')).mpr fun a ha => ?_,
      fun c hc => (perm_iff (by simp [column])).mpr fun a ha => ?_,
      fun b hb' d hd => (perm_iff (by simp [block])).mpr fun a ha => ?_⟩
    · exact ((lines_iff h' hl hr).mp ((h a ha).1 _ (mem_digits.mpr (by omega)))).1
    · exact ((lines_iff hc hl hr).mp ((h a ha).1 _ (mem_digits.mpr (by omega)))).2
    · exact (block_iff hn a b d).mp ((h a ha).2 _
        (List.mem_map.mpr ⟨b, List.mem_range.mpr hb', rfl⟩) _
        (List.mem_map.mpr ⟨d, List.mem_range.mpr hd, rfl⟩))
  · rintro ⟨rows, cols, blocks⟩ a ha
    simp only [digits, bands, List.forall_mem_map, List.mem_range]
    exact ⟨fun i hi => (lines_iff hi hl hr).mpr
      ⟨(rows i hi).mem_iff.mpr ha, (cols i hi).mem_iff.mpr ha⟩,
      fun b hb' d hd => (block_iff hn a b d).mpr ((blocks b hb' d hd).mem_iff.mpr ha)⟩

private def check (x w : Bits) :=
  let bs := firstFrame w
  let y := unframeBits bs
  let g := afterFrame x
  let c := afterFrame w
  checkBands (firstFrame x) bs && (valid (firstFrame x) g y && (square c y &&
    (clues g c y && cover c y bs)))

private def Solves (n : ℕ) (G C : Grid) : Prop :=
  C.length = n * n ∧ (∀ r ∈ C, r.length = n * n) ∧
  (∀ r < n * n, ∀ c < n * n, (G.getD r []).getD c 0 = 0 ∨
    (G.getD r []).getD c 0 = (C.getD r []).getD c 0) ∧
  (∀ r < n * n, (C.getD r []).Perm (digits (n * n))) ∧
  (∀ c < n * n, (column C (n * n) c).Perm (digits (n * n))) ∧
  ∀ b < n, ∀ d < n, (block C n b d).Perm (digits (n * n))

private theorem check_spec {x w : Bits} {n : ℕ} {G B C : Grid}
    (hx : bitDecode x = some (n, G)) (hw : bitDecode w = some (B, C)) :
    check x w = true ↔ B = bands n n ∧ WellFormed (n, G) ∧ Solves n G C := by
  obtain ⟨hn, hg⟩ := decode_pair_fields hx
  obtain ⟨hb, hc⟩ := decode_pair_fields hw
  unfold check
  simp only [Bool.and_eq_true, bands_spec hb, Option.some.inj hn]
  refine and_congr_right fun he => ?_
  subst B
  have hy := decode_flat hb
  rw [flatten_bands] at hy
  rw [valid_spec hg (Option.some.inj hn) hy, square_spec hc hy, clues_spec hg hc hy]
  refine and_congr_right fun hv => ?_
  have len : (digits (n * n)).length = n * n := by simp [digits]
  rw [len, Solves, ← and_assoc (a := C.length = n * n)]
  refine and_congr_right fun hC => ?_
  rw [cover_iff hv.1 hc hy hb hC.1 hC.2]
  simp only [digits, List.forall_mem_map, List.mem_range, cell, List.getD_cons_succ]

/-! ### Polynomial time on arbitrary bitstrings -/

private theorem polyOrdered {x : Bits → Bits} (hx : IsPolyTime x) :
    IsPolyTime fun s => ordered (x s) := by
  have f := polyFirstFrame
  have t := polyAfterFrame
  refine combine Bool.and (polyAllF ?_ (polyPack (polyConst []) hx) hx)
    (polyAll2 ?_ (polyConst []) (polyPack (polyConst []) hx) (polyAppend hx (polyConst [false])))
  · exact combine Bool.and (polyNotB (t.comp polyIsEmpty)) (polyFrameLt t f)
  · exact combine Bool.or ((t.comp t).comp polyIsEmpty) (polyNatLt (t.comp f) (t.comp t))

private theorem polySameSize {x y : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime fun s => sameSize (x s) (y s) := by
  refine polyAll2 ?_ (polyConst []) hx hy
  exact combine (fun _ _ => true) polyIsEmpty polyIsEmpty

private theorem polySquare {g x : Bits → Bits} (hg : IsPolyTime g) (hx : IsPolyTime x) :
    IsPolyTime fun s => square (g s) (x s) := by
  refine combine Bool.and (polySameSize hg hx) (polyAllF ?_ hx hg)
  exact polySameSize polyAfterFrame polyFirstFrame

private theorem polyValid {n g x : Bits → Bits} (hn : IsPolyTime n) (hg : IsPolyTime g)
    (hx : IsPolyTime x) : IsPolyTime fun s => valid (n s) (g s) (x s) := by
  refine combine Bool.and (combine Bool.and (polyNotB (hn.comp polyIsEmpty)) (polySquare hg hx))
    (polyAllF ?_ (polyPack (polyConst []) hx) hg)
  refine polyAllF ?_ polyFirstFrame polyAfterFrame
  exact polyFrameLt polyAfterFrame polyFirstFrame

private theorem polyCell {g r c : Bits → Bits} (hg : IsPolyTime g) (hr : IsPolyTime r)
    (hc : IsPolyTime c) : IsPolyTime fun s => rawCell (g s) (r s) (c s) :=
  polyFrameAt hc (polyPack (polyConst []) (polyFrameAt hr (polyPack (polyConst []) hg)))

private theorem polyOccurs {p r c : Bits → Bits} (hp : IsPolyTime p) (hr : IsPolyTime r)
    (hc : IsPolyTime c) : IsPolyTime fun s => occurs (p s) (r s) (c s) := by
  have f := polyFirstFrame
  have t := polyAfterFrame
  refine polyAnyF ?_ (polyPack hp hc) hr
  refine polyAnyF ?_ (polyPack t (f.comp f)) (f.comp t)
  exact polyNatEq (polyCell ((f.comp t).comp f) (f.comp f) t) ((f.comp t).comp t)

private theorem polyCover {g x bs : Bits → Bits} (hg : IsPolyTime g) (hx : IsPolyTime x)
    (hb : IsPolyTime bs) : IsPolyTime fun s => cover (g s) (x s) (bs s) := by
  have f := polyFirstFrame
  have t := polyAfterFrame
  refine polyAllF ?_ (polyPack hg (polyPack hx hb)) hx
  have p := polyPack (f.comp f) t
  have indices := (f.comp t).comp f
  have groups := (f.comp t).comp t
  refine combine Bool.and (polyAllF ?_ (polyPack p indices) indices)
    (polyAllF ?_ (polyPack p groups) groups)
  · have one := polyPack t (polyConst [])
    exact combine Bool.and (polyOccurs (f.comp f) one (f.comp t))
      (polyOccurs (f.comp f) (f.comp t) one)
  · refine polyAllF ?_ (polyPack (f.comp f) t) (f.comp t)
    exact polyOccurs (f.comp f) (f.comp t) t

private theorem polyClues {g w x : Bits → Bits} (hg : IsPolyTime g) (hw : IsPolyTime w)
    (hx : IsPolyTime x) : IsPolyTime fun s => clues (g s) (w s) (x s) := by
  have f := polyFirstFrame
  have t := polyAfterFrame
  refine polyAllF ?_ (polyPack (polyPack hg hw) hx) hx
  refine polyAllF ?_ (polyPack t (f.comp f)) (f.comp t)
  have a := polyCell ((f.comp t).comp f) (f.comp f) t
  exact combine Bool.or (a.comp polyIsEmpty)
    (polyNatEq a (polyCell ((f.comp t).comp t) (f.comp f) t))

private theorem polyCheck {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => check (x s) (w s) := by
  have n := hx.comp polyFirstFrame
  have bs := hw.comp polyFirstFrame
  have g := hx.comp polyAfterFrame
  have c := hw.comp polyAfterFrame
  have u : IsPolyTime unframeBits := polyBlocks _ _ _
  have y := bs.comp u
  have h : IsPolyTime fun s => checkBands (firstFrame (x s)) (firstFrame (w s)) := by
    refine combine Bool.and (combine Bool.and (polyFrameCountEq n bs) (polyAllF ?_ n bs))
      (polyOrdered y)
    exact polyFrameCountEq polyFirstFrame polyAfterFrame
  exact combine Bool.and h (combine Bool.and (polyValid n g y) (combine Bool.and
    (polySquare c y) (combine Bool.and (polyClues g c y) (polyCover c y bs))))

private def verify (p : Bits × Bits) : Bool :=
  (bitDecode (α := SudokuInstance) p.1).isSome &&
    ((bitDecode (α := Cert) p.2).isSome && check p.1 p.2)

private theorem polyVerify : IsPolyTime verify := by
  have grid : PolyDecodable Grid := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have u : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp u
  have w := polyAfterFrame.comp u
  have hx := polyDecodable_prod polyDecodable_nat grid _ x
  have hw := polyDecodable_prod grid grid _ w
  refine polyFromRaw (combine Bool.and hx (combine Bool.and hw (polyCheck x w))) ?_
  rintro ⟨a, b⟩
  have h : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
  simp only [h, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-! ### Certificate size and membership -/

-- A square with at most `m` rows, each entry strictly below `m`.
private theorem grid_bound (g : Grid) (m : ℕ) (hl : g.length ≤ m)
    (hr : ∀ r ∈ g, r.length ≤ m) (ha : ∀ a ∈ g.flatten, a < m) :
    (bitEncode g).length ≤ m * (2 * (m * (2 * m + 1)) + 1) := by
  refine le_trans ?_ (Nat.mul_le_mul_right _ hl)
  clear hl
  induction g with
  | nil => exact Nat.zero_le _
  | cons r g ih =>
    rw [List.forall_mem_cons] at hr
    rw [List.flatten_cons, List.forall_mem_append] at ha
    have h := bounded_nat_list_encode_length_le r m hr.1 ha.1
    have ht := ih hr.2 ha.2
    change (delimit (bitEncode r) ++ bitEncode g).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.succ_mul g.length]
    omega

private theorem cert_bound {x : Bits} {n : ℕ} {G C : Grid} (hx : bitDecode x = some (n, G))
    (hv : WellFormed (n, G)) (hc : Solves n G C) :
    (bitEncode (bands n n, C)).length ≤ 24 * (x.length + 1) ^ 3 := by
  have hsize : n * n ≤ x.length := hv.2.1.symm.trans_le (decoded_snd_list_length_le hx)
  have hn : n ≤ x.length := (Nat.le_mul_of_pos_right n hv.1).trans hsize
  have hb := grid_bound (bands n n) (x.length + 1)
    (by rw [(bands_size n).1]; omega) (fun r hr => by rw [(bands_size n).2 r hr]; omega)
    (by rw [flatten_bands]; intro a ha; have := (mem_digits.mp ha).2; omega)
  have hw := grid_bound C (x.length + 1) (by rw [hc.1]; omega)
    (fun r hr => by rw [hc.2.1 r hr]; omega) (by
      intro a ha
      obtain ⟨row, hr, ha⟩ := List.mem_flatten.mp ha
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
      have h := hc.2.2.2.1 i (hi.trans_eq hc.1)
      rw [List.getD_eq_getElem _ _ hi] at h
      have := (mem_digits.mp (h.mem_iff.mp ha)).2
      omega)
  change (delimit (bitEncode (bands n n)) ++ bitEncode C).length ≤ _
  rw [List.length_append, length_delimit]
  nlinarith [Nat.zero_le (x.length ^ 3)]

/-- **SUDOKU belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem sudoku_mem_NP :
    sudokuDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 24 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := SudokuInstance) x with
  | none => simp [sudokuDec, hx, verify]
  | some i =>
    obtain ⟨n, G⟩ := i
    simp only [sudokuDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hv, C, hc⟩
      refine ⟨bitEncode (bands n n, C), ?_, ?_⟩
      · simpa using cert_bound (C := C) hx hv hc
      · simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
        exact (check_spec hx (bitDecode_bitEncode (bands n n, C))).mpr ⟨rfl, hv, hc⟩
    · rintro ⟨w, -, h⟩
      simp only [verify, Bool.and_eq_true] at h
      obtain ⟨⟨B, C⟩, hw⟩ := Option.isSome_iff_exists.mp h.2.1
      obtain ⟨-, hv, hc⟩ := (check_spec hx hw).mp h.2.2
      exact ⟨hv, C, hc⟩

end MetaMathlibExt.Complexity.NPComplete.Sudoku
