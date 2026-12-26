/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DeltoidalTrihexagonalSlitherLinkDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Deltoidal trihexagonal Slither Link belongs to NP

A certificate lists the vertices of a cycle, including a final copy of the starting vertex.
The verifier checks the board's encoding and dimensions, the cycle and all its clues. It
reads every certificate as a sequence of pairs of natural numbers, even when the certificate
is not a canonical encoding. The certificate length bound is quadratic in the input length.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DeltoidalTrihexagonalSlitherLink

open BitstringEncoding Computability ComplexityTheory SimpleGraph.Walk
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (Bits polyEncode polyDecode polyConst polyFromRaw)
open Cslib.Complexity.PolynomialEncoding FrameLoop FrameMap StreamScan

private abbrev Board := DeltoidalTrihexagonalSlitherLinkInstance
private abbrev Vertex := ℕ × ℕ

/-! ### Reading the board and the proposed walk -/

private def slot (x : Bits) (j : ℕ) := frameAt (encodeNat j) x

private def vertex (y : Bits) (j : ℕ) : Vertex :=
  (decodeNat (firstFrame (slot y j)), decodeNat (afterFrame (slot y j)))

private def entry (x : Bits) (c r k : ℕ) := decodeNat (slot (slot (slot x r) c) k)

private def Rectangle (x : Bits) : Prop :=
  0 < (frameMarks x).length ∧ 0 < (frameMarks (slot x 0)).length ∧
    ∀ r < (frameMarks x).length,
      (frameMarks (slot x r)).length = (frameMarks (slot x 0)).length ∧
      ∀ c < (frameMarks (slot x r)).length, (frameMarks (slot (slot x r) c)).length = 6

private def Tour (w h n : ℕ) (v : ℕ → Vertex) : Prop :=
  2 < n ∧ v 0 = v n ∧ ∀ j < n,
    (∀ l < n, v (j + 1) = v (l + 1) → j = l) ∧
    v j ≠ v (j + 1) ∧
    ∃ c < w, ∃ r < h, ∃ k < 6, s(v j, v (j + 1)) ∈ kiteSides c r k

open Classical in
private def Matches (w h : ℕ) (f : ℕ → ℕ → ℕ → ℕ) (n : ℕ) (v : ℕ → Vertex) : Prop :=
  ∀ r < h, ∀ c < w, ∀ k < 6, 0 < f c r k →
    (kiteSides c r k).countP (fun e => decide (∃ j < n, s(v j, v (j + 1)) = e)) + 1 = f c r k

open Classical in
private noncomputable def verify (z : Bits × Bits) : Bool :=
  let x := z.1
  let y := z.2
  let h := (frameMarks x).length
  let w := (frameMarks (slot x 0)).length
  let n := (frameMarks y).tail.length
  (bitDecode (α := Board) x).isSome &&
    decide (Rectangle x ∧ Tour w h n (vertex y) ∧ Matches w h (entry x) n (vertex y))

/-- The counter and the indexed reader agree with a decoded list. For lists whose default
value decodes from the empty payload the reader also gives the right answer out of bounds. -/
private theorem readList {α : Type} [BitstringEncoding α] {l : List α} {x : Bits}
    (hx : bitDecode x = some l) : (frameMarks x).length = l.length ∧
      ∀ d : α, bitDecode [] = some d → ∀ j, bitDecode (slot x j) = some (l.getD j d) := by
  have h := hx
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some l at h
  obtain ⟨bs, hb, hl⟩ := Option.bind_eq_some_iff.mp h
  have he := length_eq_of_mapM_eq_some _ hl
  constructor
  · rw [blocks_decode_sound hb, frameMarks_frames, List.length_replicate, he]
  intro d hd j
  by_cases hj : j < l.length
  · rw [List.getD_eq_getElem _ _ hj]
    simpa only [slot, decode_encodeNat] using
      (frameAt_decode hx (j := encodeNat j) (by simpa only [decode_encodeNat]))
  · simp only [slot, frameAt, hb, decode_encodeNat]
    rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega), hd]

private theorem board_read {x : Bits} {i : Board} (hx : bitDecode x = some i) :
    (frameMarks x).length = height i ∧ (frameMarks (slot x 0)).length = width i ∧
    entry x = clue i ∧ (Rectangle x ↔ WellFormed i) := by
  have rows := (readList hx).2 [] rfl
  have cells (r : ℕ) := (readList (rows r)).2 [] rfl
  have hrow (r : ℕ) := (readList (rows r)).1
  have hw : (frameMarks (slot x 0)).length = width i := by
    rw [hrow, width_eq]; cases i <;> rfl
  refine ⟨(readList hx).1.trans (height_eq i).symm, hw, ?_, ?_⟩
  · funext c r k
    rw [clue_eq]
    exact Option.some.inj ((readList (cells r c)).2 0 rfl k)
  · have mem {α : Type} (l : List α) (d : α) (P : α → Prop) :
        (∀ j < l.length, P (l.getD j d)) ↔ ∀ a ∈ l, P a := by
      constructor
      · intro h a ha
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
        simpa only [List.getD_eq_getElem _ _ hj] using h j hj
      · intro h j hj
        rw [List.getD_eq_getElem _ _ hj]
        exact h _ (List.getElem_mem _)
    have hcell (r c : ℕ) := (readList (cells r c)).1
    unfold Rectangle
    rw [wellFormed_eq, height_eq, (readList hx).1, hw]
    simp only [hrow, hcell, forall_and]
    rw [← mem i [] (fun row => row.length = width i),
      ← mem i [] (fun row => ∀ hex ∈ row, hex.length = 6)]
    simp only [← mem _ [] (fun hex : List ℕ => hex.length = 6)]

/-- The tour conditions characterize vertex sequences of cycles of length `n` in the grid. -/
private theorem tour_iff {i : Board} {n : ℕ} {v : ℕ → Vertex} :
    Tour (width i) (height i) n v ↔ ∃ u, ∃ p : (Graph i).Walk u u, p.IsCycle ∧
      p.length = n ∧ ∀ j ≤ n, p.getVert j = v j := by
  have adj (a b : Vertex) : (Graph i).Adj a b ↔ a ≠ b ∧
      ∃ c < width i, ∃ r < height i, ∃ k < 6, s(a, b) ∈ kiteSides c r k := by
    rw [graph_eq, SimpleGraph.fromRel_adj, Sym2.eq_swap (a := b) (b := a), or_self]
  constructor
  · rintro ⟨hn, hc, hs⟩
    let l := (List.range (n + 1)).map v
    have hl : l.length = n + 1 := by simp [l]
    have hnz : l ≠ [] := List.ne_nil_of_length_pos (by omega)
    have at_j (j) (hj : j < l.length) : l[j] = v j := by simp [l]
    have ha : l.IsChain (Graph i).Adj := by
      rw [List.isChain_iff_getElem]
      intro j hj
      rw [at_j, at_j, adj]
      exact (hs j (by omega)).2
    have close : l.getLast hnz = l.head hnz := by
      rw [List.getLast_eq_getElem, List.head_eq_getElem_zero, at_j, at_j, hl,
        Nat.add_sub_cancel, hc]
    let p := (ofSupport l hnz ha).copy rfl close
    have hp : p.length = n := by simp [p, hl]
    have hv (j : ℕ) (hj : j ≤ n) : p.getVert j = v j := by
      rw [p.getVert_eq_support_getElem (by omega)]
      simpa only [p, support_copy, support_ofSupport] using at_j j (by omega)
    refine ⟨_, p, isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, by omega⟩, hp, hv⟩
    apply (IsPath.getVert_injOn_iff p.tail).mp
    intro j hj k hk he
    change j ≤ p.tail.length at hj
    change k ≤ p.tail.length at hk
    rw [length_tail, hp] at hj hk
    rw [getVert_tail, getVert_tail, hv _ (by omega), hv _ (by omega)] at he
    exact (hs j (by omega)).1 k (by omega) he
  · rintro ⟨u, p, hp, rfl, hv⟩
    refine ⟨hp.three_le_length, by rw [← hv _ (by omega), ← hv _ le_rfl]; simp, ?_⟩
    intro j hj
    refine ⟨?_, (adj _ _).mp ?_⟩
    · intro k hk he
      rw [← hv _ hj, ← hv _ hk] at he
      exact Nat.succ.inj (hp.getVert_injOn ⟨by omega, hj⟩ ⟨by omega, hk⟩ he)
    · rw [← hv _ hj.le, ← hv _ hj]
      exact p.adj_getVert_succ hj

private theorem verify_iff {x y : Bits} {i : Board} (hx : bitDecode x = some i) :
    verify (x, y) ↔ WellFormed i ∧ ∃ u, ∃ p : (Graph i).Walk u u, p.IsCycle ∧
      p.length = (frameMarks y).tail.length ∧ (∀ j ≤ p.length, p.getVert j = vertex y j) ∧
      ∀ r < height i, ∀ c < width i, ∀ k < 6, 0 < clue i c r k →
        (kiteSides c r k).countP (· ∈ p.edges) + 1 = clue i c r k := by
  obtain ⟨hh, hw, hf, hr⟩ := board_read hx
  simp only [verify, hx, Option.isSome_some, Bool.true_and, decide_eq_true_eq, hh, hw, hf, hr,
    tour_iff, ← exists_and_right, and_assoc]
  refine and_congr_right fun _ => exists_congr fun u => exists_congr fun p =>
    and_congr_right fun _ => and_congr_right fun hn => ?_
  rw [← hn]
  refine and_congr_right fun hv => ?_
  have edges (e : Sym2 Vertex) : (∃ j < p.length, s(vertex y j, vertex y (j + 1)) = e) ↔
      e ∈ p.edges := by
    induction e using Sym2.inductionOn with
    | _ a b =>
      rw [p.mk_mem_edges_iff_exists]
      exact exists_congr fun j => and_congr_right fun hj => by rw [hv j hj.le, hv _ hj]
  simp only [Matches, edges]

/-! ### Polynomial time on raw frames -/

open Classical in
private def Fast (P : Bits → Prop) : Prop := IsPolyTime fun s => decide (P s)

section

variable {P Q : Bits → Prop} {x : Bits → Bits} {a b : Bits → ℕ}

private theorem Fast.both (hp : Fast P) (hq : Fast Q) : Fast (fun s => P s ∧ Q s) := by
  classical
  unfold Fast
  convert IsPolyTime.combine Bool.and hp hq using 2 with s
  simp

private theorem Fast.either (hp : Fast P) (hq : Fast Q) : Fast (fun s => P s ∨ Q s) := by
  classical
  unfold Fast
  convert IsPolyTime.combine Bool.or hp hq using 2 with s
  simp

private theorem Fast.neg (hp : Fast P) : Fast (fun s => ¬ P s) := by
  classical
  simpa only [Fast, decide_not] using polyNotB hp

private theorem Fast.implies (hp : Fast P) (hq : Fast Q) : Fast (fun s => P s → Q s) := by
  simpa only [imp_iff_not_or] using hp.neg.either hq

private theorem Fast.noneBelow (hx : IsPolyTime x) {F : Bits → ℕ → Prop}
    (hf : Fast fun s => F (afterFrame s) (firstFrame s).length) :
    Fast fun s => ¬ ∃ j < (x s).length, F s j := by
  classical
  -- Tabulate one bit per satisfying index. The framed index is unary, the rest is the context.
  let emit (i s : Bits) : Bits := if F s i.length then [true] else []
  have he : IsPolyTime (fun s => emit (firstFrame s) (afterFrame s)) := by
    simpa only [emit, decide_eq_true_eq] using polyIte hf (polyConst [true]) (polyConst [])
  have hid : IsPolyTime (fun s : Bits => s) := polyDecode polyEncode
  have h := (polyTabulate hx hid (f := emit) he).comp polyIsEmpty
  unfold Fast
  convert h using 2 with s
  rw [Bool.eq_iff_iff]
  simp [emit, List.flatMap_eq_nil_iff]

private theorem Fast.someBelow (hx : IsPolyTime x) {F : Bits → ℕ → Prop}
    (hf : Fast fun s => F (afterFrame s) (firstFrame s).length) :
    Fast fun s => ∃ j < (x s).length, F s j := by
  simpa only [not_not] using (Fast.noneBelow hx (F := F) hf).neg

private theorem Fast.eachBelow (hx : IsPolyTime x) {F : Bits → ℕ → Prop}
    (hf : Fast fun s => F (afterFrame s) (firstFrame s).length) :
    Fast fun s => ∀ j < (x s).length, F s j := by
  simpa only [not_exists, not_and, not_not] using
    Fast.noneBelow hx (F := fun s j => ¬ F s j) hf.neg

private theorem Fast.eachKite {F : Bits → ℕ → Prop} {m : ℕ}
    (hf : ∀ k < m, Fast fun s => F s k) : Fast fun s => ∀ k < m, F s k := by
  induction m with
  | zero =>
    simp only [Nat.not_lt_zero, false_implies, implies_true, Fast, decide_true]
    exact polyHead (polyConst [true])
  | succ m ih =>
    simp only [Nat.forall_lt_succ_right]
    exact (ih fun k hk => hf k (by omega)).both (hf m (by omega))

private theorem Fast.someKite {F : Bits → ℕ → Prop} {m : ℕ}
    (hf : ∀ k < m, Fast fun s => F s k) : Fast fun s => ∃ k < m, F s k := by
  simpa only [not_forall, not_not, exists_prop] using
    (Fast.eachKite (m := m) (F := fun s k => ¬ F s k) fun k hk => (hf k hk).neg).neg

private theorem number (n : ℕ) : IsPolyTime (fun _ : Bits => n) := polyDecode (polyConst _)

private theorem sizeOfWord (hx : IsPolyTime x) : IsPolyTime fun s => (x s).length := by
  apply polyDecode
  have h := (hx.comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame
  convert h using 2 with s
  exact (show firstFrame (delimit (encodeNat (x s).length)) = encodeNat (x s).length from
    by simpa only [List.append_nil] using firstFrame_delimit (encodeNat (x s).length) []).symm

private theorem readNumber (hx : IsPolyTime x) : IsPolyTime fun s => decodeNat (x s) := by
  apply polyDecode
  simpa only [Function.comp_def, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    BinaryNatEncoding.bitEncode_nat] using
    hx.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat

private theorem add (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => a s + b s := by
  apply polyDecode
  simpa only [Function.comp_def, BinaryNatEncoding.bitEncode_nat, decode_encodeNat] using
    polyEncodeAdd (ha.comp polyEncode) (hb.comp polyEncode)

private theorem twice (ha : IsPolyTime a) : IsPolyTime fun s => 2 * a s := by
  simpa only [two_mul] using add ha ha

private theorem parity (ha : IsPolyTime a) : IsPolyTime fun s => a s % 2 := by
  apply polyDecode
  have h := polyIte (polyHead (ha.comp polyEncode)) (polyConst (encodeNat 1))
    (polyConst (encodeNat 0))
  convert h using 2 with s
  simp only [Function.comp_apply, BinaryNatEncoding.bitEncode_nat,
    Cslib.Complexity.Karp.SSVerify.headD_encodeNat, decide_eq_true_eq]
  rcases Nat.mod_two_eq_zero_or_one (a s) with h₀ | h₁ <;> simp [*]

private theorem same (ha : IsPolyTime a) (hb : IsPolyTime b) : Fast fun s => a s = b s := by
  unfold Fast
  convert polyNatEq (ha.comp polyEncode) (hb.comp polyEncode) using 2 with s
  rw [Bool.eq_iff_iff]
  simp [decode_encodeNat]

private theorem smaller (ha : IsPolyTime a) (hb : IsPolyTime b) : Fast fun s => a s < b s := by
  unfold Fast
  convert polyNatLt (ha.comp polyEncode) (hb.comp polyEncode) using 2 with s
  rw [Bool.eq_iff_iff]
  simp [decode_encodeNat]

private theorem marks (hx : IsPolyTime x) : IsPolyTime fun s => frameMarks (x s) :=
  hx.comp (polyScan _ _ _)

private theorem indexed (hx : IsPolyTime x) (ha : IsPolyTime a) :
    IsPolyTime fun s => slot (x s) (a s) := polyFrameAt (ha.comp polyEncode) hx

private theorem fastRectangle (hx : IsPolyTime x) : Fast fun s => Rectangle (x s) := by
  have hw := sizeOfWord (marks (indexed hx (number 0)))
  refine (smaller (number 0) (sizeOfWord (marks hx))).both ((smaller (number 0) hw).both ?_)
  apply Fast.eachBelow (marks hx)
  have row := indexed (polyAfterFrame.comp hx) (sizeOfWord polyFirstFrame)
  refine (same (sizeOfWord (marks row)) (polyAfterFrame.comp hw)).both ?_
  apply Fast.eachBelow (marks row)
  exact same (sizeOfWord (marks (indexed (polyAfterFrame.comp row) (sizeOfWord polyFirstFrame))))
    (number 6)

end

/-! ### Geometry of the six kites

`Boundary` records a fixed list of sides with polynomial-time endpoints. -/

private def Located (p : Bits → Vertex) : Prop :=
  (IsPolyTime fun s => (p s).1) ∧ (IsPolyTime fun s => (p s).2)

private inductive Boundary : (Bits → List (Sym2 Vertex)) → Prop where
  | nil : Boundary (fun _ => [])
  | cons {p q : Bits → Vertex} {l : Bits → List (Sym2 Vertex)} :
      Located p → Located q → Boundary l → Boundary (fun s => s(p s, q s) :: l s)

private theorem layout {c r : Bits → ℕ} (hc : IsPolyTime c) (hr : IsPolyTime r)
    {k : ℕ} (hk : k < 6) : Boundary (fun s => kiteSides (c s) (r s) k) := by
  have x := twice (add (twice hc) (parity hr))
  have y := twice hr
  have x₁ := add x (number 1)
  have x₂ := add x (number 2)
  have x₃ := add x (number 3)
  have x₄ := add x (number 4)
  have y₁ := add y (number 1)
  have y₂ := add y (number 2)
  have kite {a b d : Bits → Vertex} (ha : Located a) (hb : Located b) (hd : Located d) :
      let z := fun s => (2 * (2 * c s + r s % 2) + 2, 2 * r s + 1)
      Boundary (fun s => [s(z s, a s), s(a s, b s), s(b s, d s), s(d s, z s)]) :=
    .cons ⟨x₂, y₁⟩ ha (.cons ha hb (.cons hb hd (.cons hd ⟨x₂, y₁⟩ .nil)))
  interval_cases k <;>
    simp only [kiteSides_eq, kites_eq, List.getD_cons_zero, List.getD_cons_succ] <;>
    apply kite <;> constructor <;> assumption

section

variable {p q a b : Bits → Vertex} {y : Bits → Bits} {j : Bits → ℕ}

private theorem Located.outer (hp : Located p) : Located fun s => p (afterFrame s) :=
  ⟨polyAfterFrame.comp hp.1, polyAfterFrame.comp hp.2⟩

private theorem locate (hy : IsPolyTime y) (hj : IsPolyTime j) :
    Located fun s => vertex (y s) (j s) :=
  ⟨readNumber ((indexed hy hj).comp polyFirstFrame),
    readNumber ((indexed hy hj).comp polyAfterFrame)⟩

private theorem Located.coincide (hp : Located p) (hq : Located q) : Fast fun s => p s = q s := by
  simp only [Prod.ext_iff]
  exact (same hp.1 hq.1).both (same hp.2 hq.2)

private theorem sameSide (hp : Located p) (hq : Located q) (ha : Located a) (hb : Located b) :
    Fast fun s => s(p s, q s) = s(a s, b s) := by
  simp only [Sym2.eq_iff]
  exact ((hp.coincide ha).both (hq.coincide hb)).either ((hp.coincide hb).both (hq.coincide ha))

variable {l : Bits → List (Sym2 Vertex)}

private theorem Boundary.incident (hl : Boundary l) (hp : Located p) (hq : Located q) :
    Fast (fun s => s(p s, q s) ∈ l s) := by
  induction hl with
  | nil =>
    simp only [List.not_mem_nil, Fast, decide_false]
    exact polyHead (polyConst [false])
  | cons ha hb _ ih =>
    simp only [List.mem_cons]
    exact (sameSide hp hq ha hb).either ih

open Classical in
private theorem Boundary.crossings (hl : Boundary l) (hy : IsPolyTime y) :
    IsPolyTime fun s => (l s).countP fun e => decide (∃ j < (frameMarks (y s)).tail.length,
      s(vertex (y s) j, vertex (y s) (j + 1)) = e) := by
  induction hl with
  | nil => exact number 0
  | @cons a b l ha hb _ ih =>
    have hit : Fast fun s => ∃ j < (frameMarks (y s)).tail.length,
        s(vertex (y s) j, vertex (y s) (j + 1)) = s(a s, b s) := by
      apply Fast.someBelow ((marks hy).comp polyTail)
      have i := sizeOfWord polyFirstFrame
      exact sameSide (locate (polyAfterFrame.comp hy) i)
        (locate (polyAfterFrame.comp hy) (add i (number 1))) ha.outer hb.outer
    simp only [List.countP_cons]
    apply add ih
    apply polyDecode
    convert polyIte hit (polyConst (encodeNat 1)) (polyConst (encodeNat 0)) using 2 with s
    simp only [decide_eq_true_eq, apply_ite bitEncode, BinaryNatEncoding.bitEncode_nat]

end

private theorem fastTour {x y : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    Fast fun s => Tour (frameMarks (slot (x s) 0)).length (frameMarks (x s)).length
      (frameMarks (y s)).tail.length (vertex (y s)) := by
  have n := (marks hy).comp polyTail
  have i := sizeOfWord polyFirstFrame
  refine (smaller (number 2) (sizeOfWord n)).both
    (((locate hy (number 0)).coincide (locate hy (sizeOfWord n))).both ?_)
  apply Fast.eachBelow n
  have a := locate (polyAfterFrame.comp hy) i
  have b := locate (polyAfterFrame.comp hy) (add i (number 1))
  refine Fast.both ?_ ((a.coincide b).neg.both ?_)
  · apply Fast.eachBelow (polyAfterFrame.comp n)
    have d := locate (polyAfterFrame.comp (polyAfterFrame.comp hy)) (add i (number 1))
    exact (b.outer.coincide d).implies (same (polyAfterFrame.comp i) i)
  · apply Fast.someBelow (polyAfterFrame.comp (marks (indexed hx (number 0))))
    apply Fast.someBelow (polyAfterFrame.comp (polyAfterFrame.comp (marks hx)))
    apply Fast.someKite
    intro k hk
    exact (layout (polyAfterFrame.comp i) i hk).incident a.outer.outer b.outer.outer

private theorem fastMatches {x y : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    Fast fun s => Matches (frameMarks (slot (x s) 0)).length (frameMarks (x s)).length
      (entry (x s)) (frameMarks (y s)).tail.length (vertex (y s)) := by
  unfold Matches
  apply Fast.eachBelow (marks hx)
  apply Fast.eachBelow (polyAfterFrame.comp (marks (indexed hx (number 0))))
  apply Fast.eachKite
  intro k hk
  have i := sizeOfWord polyFirstFrame
  have row := indexed (polyAfterFrame.comp hx) i
  have value := readNumber (indexed (indexed (polyAfterFrame.comp row) i) (number k))
  have cnt := (layout i (polyAfterFrame.comp i) hk).crossings
    (polyAfterFrame.comp (polyAfterFrame.comp hy))
  exact (smaller (number 0) value).implies (same (add cnt (number 1)) value)

private theorem polynomial : IsPolyTime verify := by
  have unframe : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp unframe
  have y := polyAfterFrame.comp unframe
  have ok : PolyDecodable Board :=
    polyDecodable_list (polyDecodable_list (polyDecodable_list polyDecodable_nat))
  have test := (fastRectangle x).both ((fastTour x y).both (fastMatches x y))
  apply polyFromRaw (IsPolyTime.combine Bool.and (ok _ x) test)
  rintro ⟨u, v⟩
  classical
  simp only [verify, Function.comp_apply,
    show bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v from rfl,
    firstFrame_delimit, afterFrame_delimit, unframeBits_encode]

/-! ### Size and correctness of the certificate -/

/-- For a well-formed board decoded from `x`, the support of any cycle has an encoding of
length at most `(24 * x.length + 1) * (20 * x.length + 15)`. -/
private theorem certificate_bound {x : Bits} {i : Board} (hx : bitDecode x = some i)
    (hw : WellFormed i) {u : Vertex} {p : (Graph i).Walk u u} (hp : p.IsCycle) :
    (bitEncode p.support).length ≤ (24 * x.length + 1) * (20 * x.length + 15) := by
  rw [wellFormed_eq] at hw
  have area : height i * width i ≤ x.length := by
    rw [height_eq]
    have h := sum_le_of_decode (List.length (α := List ℕ))
      (fun _ _ h => decoded_list_length_le h) hx
    have eq : i.map List.length = i.map (fun _ => width i) := List.map_congr_left hw.2.2.1
    rw [eq, List.map_const', List.sum_replicate, smul_eq_mul] at h
    exact h
  have side (e) (he : e ∈ p.edges) :
      ∃ c < width i, ∃ r < height i, e ∈ (kites c r).flatten := by
    induction e using Sym2.inductionOn with
    | _ a b =>
      have h := p.adj_of_mem_edges he
      rw [graph_eq, SimpleGraph.fromRel_adj, Sym2.eq_swap (a := b) (b := a), or_self] at h
      obtain ⟨c, hc, r, hr, k, hk, hmem⟩ := h.2
      have hk' : k < (kites c r).length := by rw [kites_eq]; exact hk
      rw [kiteSides_eq, List.getD_eq_getElem _ _ hk'] at hmem
      exact ⟨c, hc, r, hr, List.mem_flatten.mpr ⟨_, List.getElem_mem hk', hmem⟩⟩
  have steps : p.length ≤ 24 * x.length := by
    -- Include repetitions between kites. Each hexagon contributes 24 sides to this list.
    let sides := (List.range (height i)).flatMap fun r =>
      (List.range (width i)).flatMap fun c => (kites c r).flatten
    have sub : p.edges ⊆ sides := by
      intro e he
      obtain ⟨c, hc, r, hr, hs⟩ := side e he
      exact List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr,
        List.mem_flatMap.mpr ⟨c, List.mem_range.mpr hc, hs⟩⟩
    have hlen (c r : ℕ) : (kites c r).flatten.length = 24 := by rw [kites_eq]; rfl
    have hs : sides.length = height i * (width i * 24) := by
      simp [sides, List.length_flatMap, hlen, List.map_const']
    have h := hp.edges_nodup.length_le_of_subset sub
    rw [length_edges, hs, ← Nat.mul_assoc, Nat.mul_comm _ 24] at h
    exact h.trans (Nat.mul_le_mul_left _ area)
  have bounded (v : Vertex) (hv : v ∈ p.support) : (bitEncode v).length ≤ 10 * x.length + 7 := by
    obtain ⟨e, he, hv⟩ := (mem_support_iff_exists_mem_edges_of_not_nil hp.not_nil).mp hv
    obtain ⟨c, hc, r, hr, hs⟩ := side e he
    have box : ∀ t ∈ (kites c r).flatten, ∀ a ∈ t, a.1 ≤ 4 * c + 6 ∧ a.2 ≤ 2 * r + 2 := by
      simp only [kites_eq, List.flatten_cons, List.flatten_nil, List.cons_append,
        List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
        and_true, Sym2.forall_mem_pair]
      repeat' apply And.intro
      all_goals omega
    have row := (Nat.le_mul_of_pos_right (height i) hw.2.1).trans area
    have col := (Nat.le_mul_of_pos_left (width i) hw.1).trans area
    obtain ⟨h₁, h₂⟩ := box e hs v hv
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have hsize (z : ℕ) : z.size ≤ z := Nat.size_le.mpr Nat.lt_two_pow_self
    have := hsize v.1
    have := hsize v.2
    omega
  refine (MaximumLeafSpanningTree.length_encode_list_le p.support bounded).trans ?_
  exact Nat.mul_le_mul (by rw [length_support]; omega) (by omega)

/-- Encoding a walk's support gives the prescribed number of steps and every vertex,
including the final one. -/
private theorem read_support {i : Board} {u : Vertex} (p : (Graph i).Walk u u) :
    p.length = (frameMarks (bitEncode p.support)).tail.length ∧
    ∀ j ≤ p.length, p.getVert j = vertex (bitEncode p.support) j := by
  have hs := bitDecode_bitEncode p.support
  constructor
  · rw [List.length_tail, (readList hs).1, length_support, Nat.add_sub_cancel]
  intro j hj
  have h : bitDecode (slot (bitEncode p.support) j) = some (p.getVert j) := by
    rw [p.getVert_eq_support_getElem hj]
    simpa only [slot, decode_encodeNat] using
      (frameAt_decode hs (j := encodeNat j) (by rw [decode_encodeNat, length_support]; omega))
  obtain ⟨ha, hb⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj ha).symm (Option.some.inj hb).symm

/-- **DELTOIDAL TRIHEXAGONAL SLITHER LINK belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem deltoidalTrihexagonalSlitherLink_mem_NP :
    deltoidalTrihexagonalSlitherLinkDec ∈ Cslib.Complexity.NP := by
  refine ⟨(Polynomial.C 24 * Polynomial.X + 1) * (Polynomial.C 20 * Polynomial.X +
    Polynomial.C 15), verify, polynomial, fun x => ?_⟩
  rw [decision_iff]
  constructor
  · rintro ⟨i, hx, hw, hf⟩
    obtain ⟨u, p, hp, hc⟩ := (feasible_iff i).mp hf
    obtain ⟨hn, hv⟩ := read_support p
    refine ⟨bitEncode p.support, ?_, (verify_iff hx).mpr ⟨hw, u, p, hp, hn, hv, hc⟩⟩
    simpa using certificate_bound hx hw hp
  · rintro ⟨y, _, hy⟩
    cases hx : bitDecode (α := Board) x with
    | none => simp [verify, hx] at hy
    | some i =>
      obtain ⟨hw, u, p, hp, _, _, hc⟩ := (verify_iff hx).mp hy
      exact ⟨i, rfl, hw, (feasible_iff i).mpr ⟨u, p, hp, hc⟩⟩

end MetaMathlibExt.Complexity.NPComplete.DeltoidalTrihexagonalSlitherLink
