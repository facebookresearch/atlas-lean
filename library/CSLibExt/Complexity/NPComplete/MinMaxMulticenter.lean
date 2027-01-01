/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MinMaxMulticenter.Incidence
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import CSLibExt.Logics.Propositional.CookReckhowProperties
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to MIN-MAX MULTICENTER

The polynomial-time many-one reduction from SAT to absolute MIN-MAX MULTICENTER preserves
the answer on every bit string, including malformed inputs. It establishes NP-hardness only.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinMaxMulticenter

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open StreamScan FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect (cliqueToDensest edgesOfBits)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

private abbrev Word := List Bool

/-! ### An indexed pass with a polynomial output buffer -/

private def fit (m : ℕ) (s : Word) : Word :=
  (delimit s ++ List.replicate m false).take m

private theorem fit_length (m : ℕ) (s : Word) : (fit m s).length = m := by
  simp [fit]

private theorem fit_read {m : ℕ} {s : Word} (h : 2 * s.length + 1 ≤ m) :
    firstFrame (fit m s) = s := by
  rw [fit, List.take_append, List.take_of_length_le (by rwa [length_delimit]), firstFrame_delimit]

-- As in `polyTrimCoins` in `CSLibExt.Computability.Complexity.NPHardInBPP`, XOR with a
-- word of zeros takes a prefix. This bounds the frame length even on malformed input.
private theorem polyFit (p : Polynomial ℕ) {f : Word → Word} (hf : IsPolyTime f) :
    IsPolyTime (fun s => fit (p.eval s.length) (f s)) := by
  have hz := polySize p
  have hp := (polyPair hz (polyAppend (hf.comp polyDelimit) hz)).comp
    ZipXor.isPolyTime_zipWith_xor
  convert hp using 1
  funext s
  apply List.ext_getElem
  · simp [fit]
  · intro i h₁ h₂
    simp [fit]

private def tape (c j xs out : Word) : Word :=
  delimit c ++ (delimit j ++ (delimit xs ++ out))

private def packet (c j x : Word) : Word := delimit c ++ (delimit j ++ x)

private def output (s : Word) := afterFrame (afterFrame (afterFrame s))

private def step (f : Word → Word) (s : Word) : Word :=
  let c := firstFrame s
  let j := firstFrame (afterFrame s)
  let xs := firstFrame (afterFrame (afterFrame s))
  if xs.isEmpty then s else
    tape c (false :: j) (afterFrame xs) (output s ++ f (packet c j (firstFrame xs)))

private theorem polyStep {f : Word → Word} (hf : IsPolyTime f) : IsPolyTime (step f) := by
  have hj := polyAfterFrame.comp polyFirstFrame
  have ht := polyAfterFrame.comp polyAfterFrame
  have hx := ht.comp polyFirstFrame
  have hc := (polyPack polyFirstFrame (polyPack hj (hx.comp polyFirstFrame))).comp hf
  exact polyIte (hx.comp polyIsEmpty) isPolyTime_id
    (polyPack polyFirstFrame (polyPack (polyAppend (polyConst [false]) hj)
      (polyPack (hx.comp polyAfterFrame) (polyAppend (ht.comp polyAfterFrame) hc))))

private def advance (f : Word → Word) (s : Word) := fit s.length (step f (firstFrame s))

private theorem polyAdvance {f : Word → Word} (hf : IsPolyTime f) : IsPolyTime (advance f) := by
  unfold advance
  simpa only [Polynomial.eval_X, Function.comp_def] using
    polyFit Polynomial.X (polyFirstFrame.comp (polyStep hf))

private abbrev unary (j : ℕ) := List.replicate j false
private abbrev framesOf (xs : List Word) := (xs.map delimit).flatten

private theorem pass_correct (f : Word → Word) (q : Polynomial ℕ)
    (hq : ∀ s, (f s).length ≤ q.eval s.length) (c : Word) (b m : ℕ)
    (xs : List Word) (j : ℕ) (out : Word) (t : ℕ) (ht : xs.length ≤ t)
    (hb : (tape c (unary j) (framesOf xs) []).length ≤ b)
    (hm : 2 * ((tape c (unary j) (framesOf xs) out).length + xs.length * q.eval b) + 1 ≤ m) :
    output (firstFrame ((advance f)^[t] (fit m (tape c (unary j) (framesOf xs) out)))) =
      out ++ (xs.zipIdx j).flatMap fun p => f (packet c (unary p.2) p.1) := by
  induction xs generalizing t j out with
  | nil =>
    simp only [List.length_nil, zero_mul, Nat.add_zero] at hm
    have he : advance f (fit m (tape c (unary j) (framesOf []) out)) =
        fit m (tape c (unary j) (framesOf []) out) := by
      rw [advance, fit_length, fit_read hm]
      simp only [step, tape, firstFrame_delimit, afterFrame_delimit, framesOf, List.map_nil,
        List.flatten_nil, List.isEmpty_nil, ↓reduceIte]
    rw [Function.iterate_fixed he, fit_read hm]
    simp [output, tape]
  | cons x xs ih =>
    cases t with
    | zero => simp at ht
    | succ t =>
      let chunk := f (packet c (unary j) x)
      have hread : 2 * (tape c (unary j) (framesOf (x :: xs)) out).length + 1 ≤ m := by omega
      have hstep : step f (tape c (unary j) (framesOf (x :: xs)) out) =
          tape c (unary (j + 1)) (framesOf xs) (out ++ chunk) := by
        have hx : (delimit x ++ framesOf xs).isEmpty = false := by
          cases x <;> rfl
        simp only [step, output, tape, framesOf, List.map_cons, List.flatten_cons,
          firstFrame_delimit, afterFrame_delimit, hx, Bool.false_eq_true, ↓reduceIte,
          unary, List.replicate_succ, chunk]
      rw [Function.iterate_succ_apply, advance, fit_length, fit_read hread, hstep]
      have hchunk : chunk.length ≤ q.eval b := by
        refine (hq _).trans (TM2Composition.eval_mono q ?_)
        simp only [packet, tape, framesOf, List.map_cons, List.flatten_cons, List.length_append,
          length_delimit] at hb ⊢
        omega
      rw [ih (j + 1) (out ++ chunk) t (by simpa using ht)]
      · simp [List.zipIdx_cons, chunk, List.append_assoc]
      · simp only [tape, unary, framesOf, List.map_cons, List.flatten_cons, List.length_append,
          length_delimit, List.length_replicate] at hb ⊢
        omega
      · simp only [tape, unary, framesOf, List.map_cons, List.flatten_cons, List.length_append,
          length_delimit, List.length_replicate, List.length_cons, Nat.succ_mul] at hm ⊢
        omega

-- Pad the buffer to a fixed polynomial capacity so `advance` preserves length and meets
-- the constant-growth bound of `IsPolyTime.iterate`.
-- Each call sees at most the initial tape length b: each consumed frame releases at least
-- the space used by one more tally mark. There are at most b calls, each writing ≤ q(b) bits.
private theorem indexed_pass {f : Word → Word} (hf : IsPolyTime f) :
    ∃ g : Word → Word, IsPolyTime g ∧ ∀ (c : Word) (xs : List Word),
      g (tape c [] (framesOf xs) []) =
        xs.zipIdx.flatMap fun p => f (packet c (unary p.2) p.1) := by
  obtain ⟨q, hq⟩ := IsPolyTime.length_bound hf
  let p := Polynomial.C 2 * (Polynomial.X + Polynomial.X * q) + 1
  have hi := (polyAdvance hf).iterate 0 fun s => by
    simp only [length_bitEncode_bits, advance, fit_length, Nat.add_zero, le_refl]
  have ho := polyFirstFrame.comp ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)
  refine ⟨_, ((polyFit p isPolyTime_id).comp hi).comp ho, fun c xs => ?_⟩
  let b := (tape c [] (framesOf xs) []).length
  have hl : xs.length ≤ (framesOf xs).length := length_le_length_flatten_delimit xs
  have hb : xs.length ≤ b := by
    simp only [b, tape, List.length_append, length_delimit]
    omega
  have hsize : p.eval b = 2 * (b + b * q.eval b) + 1 := by simp [p]
  change output (firstFrame ((advance f)^[(bitEncode (fit (p.eval b)
    (tape c [] (framesOf xs) []))).length + 1] (fit (p.eval b) (tape c [] (framesOf xs) [])))) = _
  rw [length_bitEncode_bits, fit_length]
  exact pass_correct f q hq c b (p.eval b) xs 0 [] _ (by omega) le_rfl (by
    change 2 * (b + xs.length * q.eval b) + 1 ≤ _
    have := Nat.mul_le_mul_right (q.eval b) hb
    omega)

/-! ### Serialization of the incidence graph -/

private def bin (s : Word) := bitEncode s.length

-- Unlike `polyFramedLength` in `CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum`,
-- we need the unframed binary count, so we use `UnaryNat.run_raw`.
private theorem polyBin : IsPolyTime bin := by
  refine Host.isPolyTime_reduction (c := UnaryNat.component false) (cX := .A) (cO := .O)
    (start := .emit .hv) (done := .done) (gX := fun _ => EmitSS.U) (Equiv.refl Bool) bin
    (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl fun x => ?_
  let st := Function.update (fun a : EmitSS.K => ([] : List (EmitSS.Γ a))) EmitSS.K.A
    (x.map fun _ => EmitSS.U)
  obtain ⟨w, u, hr, ho, _⟩ := UnaryNat.run_raw x.length [] false st
    (by simp [st, TM2Program.cnt]) (by simp [st]) (by simp [st]) (by simp [st]) (by simp [st])
  refine ⟨w, u, hr.mono (by simp), ?_⟩
  change u .O = (Computability.encodeNat x.length).map id
  simpa using ho

private def edge (u v : Word) : Word := delimit (delimit u ++ (delimit v ++ bitEncode (1 : ℕ)))

private theorem polyEdge {u v : Word → Word} (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime (fun s => edge (u s) (v s)) :=
  (polyPack hu (polyPack hv (polyConst _))).comp polyDelimit

-- Each frame represents an original vertex (empty payload) or an edge (two binary naturals).
-- Its index labels the corresponding vertex in the unit network.
private def emitRow (s : Word) : Word :=
  let r := firstFrame s
  let j := bin (firstFrame (afterFrame s))
  let x := afterFrame (afterFrame s)
  if x.isEmpty then edge j r else edge (firstFrame x) j ++ edge (afterFrame x) j

private theorem polyRow : IsPolyTime emitRow := by
  have hj := (polyAfterFrame.comp polyFirstFrame).comp polyBin
  have hx := polyAfterFrame.comp polyAfterFrame
  exact polyIte (hx.comp polyIsEmpty) (polyEdge hj polyFirstFrame)
    (polyAppend (polyEdge (hx.comp polyFirstFrame) hj) (polyEdge (hx.comp polyAfterFrame) hj))

private def row (r : ℕ) (p : Word × ℕ) := emitRow (packet (bitEncode r) (unary p.2) p.1)

private theorem spokes_out (n r j : ℕ) :
    ((List.replicate n ([] : Word)).zipIdx j).flatMap (row r) =
      (List.range' j n).flatMap fun a => edge (bitEncode a) (bitEncode r) := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.zipIdx_cons, List.range'_succ, List.flatMap_cons, ih,
      List.flatMap_cons]
    simp only [row, emitRow, packet, firstFrame_delimit, afterFrame_delimit, bin, unary,
      List.length_replicate, List.isEmpty_nil, ↓reduceIte]

private theorem links_out (es : List (ℕ × ℕ)) (r j : ℕ) :
    ((es.map bitEncode).zipIdx j).flatMap (row r) =
      (es.zipIdx j).flatMap fun p => edge (bitEncode p.1.1) (bitEncode p.2) ++
        edge (bitEncode p.1.2) (bitEncode p.2) := by
  rw [List.zipIdx_map, List.flatMap_map]
  apply List.flatMap_congr
  rintro ⟨⟨u, v⟩, i⟩ _
  have he : bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v := rfl
  have hn : (delimit (bitEncode u) ++ bitEncode v).isEmpty = false := by
    cases bitEncode u <;> rfl
  simp only [row, Prod.map_apply, id_eq, emitRow, packet, he, firstFrame_delimit,
    afterFrame_delimit, hn, Bool.false_eq_true, ↓reduceIte, bin, unary, List.length_replicate]

private def assemble (g : Word → Word) (k xs : Word) : Word :=
  let l := marks [false] xs
  let r := bin (false :: l)
  let es := edge (bin l) r ++ g (tape r [] xs [])
  let weights := marks (delimit (bitEncode (1 : ℕ))) (false :: false :: xs)
  delimit (bin (false :: false :: l)) ++ (delimit es ++ (delimit weights ++
    (delimit (bin (false :: k)) ++ bitEncode ((1, 1) : ℕ × ℕ))))

private theorem polyAssemble {g k xs : Word → Word} (hg : IsPolyTime g) (hk : IsPolyTime k)
    (hx : IsPolyTime xs) : IsPolyTime (fun x => assemble g (k x) (xs x)) := by
  have hl : IsPolyTime (fun x => marks [false] (xs x)) := hx.comp (polyBlocks _ _ _)
  have hr := (polyAppend (polyConst [false]) hl).comp polyBin
  have ht := (polyPack hr (polyPack (polyConst []) (polyPack hx (polyConst [])))).comp hg
  have hw := (polyAppend (polyConst [false, false]) hx).comp
    (polyBlocks [] (fun _ => []) (fun _ => delimit (bitEncode (1 : ℕ))))
  exact polyPack ((polyAppend (polyConst [false, false]) hl).comp polyBin)
    (polyPack (polyAppend (polyEdge (hl.comp polyBin) hr) ht)
      (polyPack hw (polyPack ((polyAppend (polyConst [false]) hk).comp polyBin) (polyConst _))))

private theorem assemble_eq {g : Word → Word} (hg : ∀ (c : Word) (xs : List Word),
      g (tape c [] (framesOf xs) []) =
        xs.zipIdx.flatMap fun p => emitRow (packet c (unary p.2) p.1))
    (n k : ℕ) (es : List (ℕ × ℕ)) :
    assemble g (unary k) (unary n ++ bitEncode es) = bitEncode (coverInstance n es k) := by
  let xs := List.replicate n ([] : Word) ++ es.map bitEncode
  let l := n + es.length
  have hs : xs.length = l := by simp [xs, l]
  have hx : unary n ++ bitEncode es = framesOf xs := by
    simp only [xs, framesOf, List.map_append, List.flatten_append, List.map_replicate,
      show delimit [] = [false] from rfl, List.flatten_replicate_singleton]
    rfl
  have hl : marks [false] (framesOf xs) = unary l := by
    rw [framesOf, marks_frames, hs, List.flatten_replicate_singleton]
  have hw : marks (delimit (bitEncode (1 : ℕ))) (false :: false :: framesOf xs) =
      bitEncode (List.replicate (l + 2) (1 : ℕ)) := by
    change marks _ (framesOf ([] :: [] :: xs)) = _
    rw [framesOf, marks_frames, bitEncode_eq_flatMap, List.flatMap_replicate]
    simp [hs]
  have hrows : g (tape (bitEncode (l + 1)) [] (framesOf xs) []) =
      (List.range n).flatMap (fun a => edge (bitEncode a) (bitEncode (l + 1))) ++
      (es.zipIdx n).flatMap fun p => edge (bitEncode p.1.1) (bitEncode p.2) ++
        edge (bitEncode p.1.2) (bitEncode p.2) := by
    rw [hg]
    change xs.zipIdx.flatMap (row (l + 1)) = _
    unfold xs
    rw [List.zipIdx_append, List.flatMap_append, spokes_out, List.length_replicate,
      Nat.zero_add, links_out, List.range_eq_range']
  rw [hx, coverInstance_eq]
  unfold assemble
  simp only [hl, hw, bin, unary, List.length_replicate, List.length_cons, hrows]
  let edges := (l, l + 1) :: (((List.range n).map fun a => (a, l + 1)) ++
    (es.zipIdx n).flatMap fun p => [(p.1.1, p.2), (p.1.2, p.2)])
  have he : bitEncode (edges.map fun e => (e.1, e.2, (1 : ℕ))) =
      edge (bitEncode l) (bitEncode (l + 1)) ++
      ((List.range n).flatMap (fun a => edge (bitEncode a) (bitEncode (l + 1))) ++
      (es.zipIdx n).flatMap fun p => edge (bitEncode p.1.1) (bitEncode p.2) ++
        edge (bitEncode p.1.2) (bitEncode p.2)) := by
    simp only [edges, bitEncode_eq_flatMap, List.flatMap_map, List.flatMap_cons,
      List.flatMap_append, List.flatMap_assoc, List.flatMap_nil, List.append_nil]
    rfl
  rw [← he]
  rfl

/-! ### Reading VERTEX COVER and preserving the answer on all inputs -/

-- Send every run of ones followed by zero to a frame of that many zero bits. Only the
-- first two frames are used: the budget and the vertex count, respectively.
private def headers := scan (fun (_ : Unit) b => ((), if b then [true, false] else [false]))
  (fun _ => []) ()

private theorem headers_block (n : ℕ) (s : Word) :
    headers (List.replicate n true ++ false :: s) = delimit (unary n) ++ headers s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    exact congrArg (fun t => true :: false :: t) ih

-- Reuse the edge list from `cliqueToDensest`, ignoring its clique threshold. Reading the
-- vertex count and budget in unary avoids expanding a binary integer into a list of weights.
private def translate (g : Word → Word) (x : Word) : Word :=
  let y := cliqueToDensest x
  let k := firstFrame (headers x)
  let n := firstFrame (afterFrame (headers x))
  if y.isEmpty then [] else if decide (k.length ≤ n.length) then
    assemble g k (n ++ firstFrame (afterFrame y)) else []

private theorem polyTranslate {g : Word → Word} (hg : IsPolyTime g) : IsPolyTime (translate g) := by
  have hh : IsPolyTime headers := polyScan _ _ _
  have hk := hh.comp polyFirstFrame
  have hn := (hh.comp polyAfterFrame).comp polyFirstFrame
  have he := (isPolyTime_cliqueToDensest.comp polyAfterFrame).comp polyFirstFrame
  exact polyIte (isPolyTime_cliqueToDensest.comp polyIsEmpty) (polyConst [])
    (polyIte ((polyPair hn hk).comp polyLengthLe)
      (polyAssemble hg hk (polyAppend hn he)) (polyConst []))

private theorem translate_valid {g : Word → Word} (hg : ∀ (c : Word) (xs : List Word),
      g (tape c [] (framesOf xs) []) =
        xs.zipIdx.flatMap fun p => emitRow (packet c (unary p.2) p.1))
    {n : ℕ} {bits : Word} (hb : bits.length = (pairs n).length) (k : ℕ) :
    translate g (encodeKG k n bits) =
      if k ≤ n then bitEncode (coverInstance n (edgesOfBits n bits) k) else [] := by
  have hy : cliqueToDensest (encodeKG k n bits) = delimit (bitEncode n) ++
      (delimit (bitEncode (edgesOfBits n bits)) ++ bitEncode (k, k.choose 2)) := by
    rw [cliqueToDensest, decodeKG_eq_some_iff.mpr rfl]
    simp only [hb, ↓reduceIte]
    rfl
  have hn : (cliqueToDensest (encodeKG k n bits)).isEmpty = false := by
    rw [hy]
    cases bitEncode n <;> rfl
  have hh : headers (encodeKG k n bits) =
      delimit (unary k) ++ (delimit (unary n) ++ headers bits) := by
    rw [encodeKG, headers_block, headers_block]
  simp only [translate, hn, Bool.false_eq_true, ↓reduceIte, hh, firstFrame_delimit,
    afterFrame_delimit, unary, List.length_replicate, decide_eq_true_eq]
  rw [hy, afterFrame_delimit, firstFrame_delimit, assemble_eq hg]

private theorem all_edges {n : ℕ} {bits : Word} (hb : bits.length = (pairs n).length)
    (P : ℕ × ℕ → Prop) :
    (∀ e ∈ edgesOfBits n bits, P e) ↔
      ∀ i j, i < j → j < n → adjBits n bits i j = true → P (i, j) := by
  classical
  have ha := KGVerify.all_zip_pairs hb (fun e b => decide (b = true → P e))
  simp only [List.all_eq_true, decide_eq_true_eq] at ha
  rw [← ha]
  constructor
  · rintro h ⟨e, b⟩ he rfl
    exact h e (List.mem_filterMap.mpr ⟨(e, true), he, rfl⟩)
  · intro h e he
    obtain ⟨⟨p, b⟩, hm, heq⟩ := List.mem_filterMap.mp he
    cases b with
    | false => cases heq
    | true =>
      obtain rfl : p = e := Option.some.inj heq
      exact h _ hm rfl

private theorem cover_edges {n : ℕ} {bits : Word} (hb : bits.length = (pairs n).length)
    (S : Finset (Fin n)) :
    (∀ e ∈ edgesOfBits n bits, e.1 ∈ S.image Fin.val ∨ e.2 ∈ S.image Fin.val) ↔
      KGVerify.SetOk .cover n bits S := by
  have h (v : Fin n) : v.val ∈ S.image Fin.val ↔ v ∈ S :=
    Fin.val_injective.mem_finset_image
  rw [all_edges hb]
  constructor
  · intro hs i j hij
    cases he : adjBits n bits i j with
    | false => simp [KGVerify.Mode.ok]
    | true =>
      have hv := hs _ _ hij j.isLt he
      simpa [KGVerify.Mode.ok, h] using hv
  · intro hs i j hij hj ha
    have hv := hs ⟨i, hij.trans hj⟩ ⟨j, hj⟩ hij
    have hm : (⟨i, hij.trans hj⟩ : Fin n) ∈ S ∨ (⟨j, hj⟩ : Fin n) ∈ S := by
      simpa [KGVerify.Mode.ok, ha] using hv
    exact hm.imp (h _).mpr (h _).mpr

private theorem from_cover : PolyManyOneRed vertexCoverDec minMaxMulticenterDec := by
  obtain ⟨g, hg, hpass⟩ := indexed_pass polyRow
  refine ⟨translate g, polyTranslate hg, fun x => ?_⟩
  have no : minMaxMulticenterDec [] = false := rfl
  cases hd : decodeKG x with
  | none =>
    have hy : cliqueToDensest x = [] := by rw [cliqueToDensest, hd]
    rw [show translate g x = [] by simp [translate, hy], no]
    exact kgDec_of_decodeKG_eq_none hd
  | some a =>
    obtain ⟨k, n, bits⟩ := a
    obtain rfl := decodeKG_eq_some_iff.mp hd
    apply Bool.eq_iff_iff.mpr
    rw [vertexCoverDec, kgDec_encodeKG_eq_true]
    by_cases hb : bits.length = (pairs n).length
    · rw [translate_valid hpass hb, KGVerify.cover_iff]
      by_cases hk : k ≤ n
      · have hi := (all_edges hb (fun e => e.1 < e.2 ∧ e.2 < n)).mpr
          (fun _ _ h₁ h₂ _ => ⟨h₁, h₂⟩)
        simp only [hk, ↓reduceIte, coverInstance_iff hk hi, hb, true_and, cover_edges hb]
      · simp only [hk, ↓reduceIte, no, Bool.false_eq_true, iff_false]
        rintro ⟨_, S, hS, _⟩
        exact hk (by simpa [hS] using Finset.card_le_univ S)
    · have hy : cliqueToDensest (encodeKG k n bits) = [] := by
        rw [cliqueToDensest, hd]
        simp [hb]
      simp [translate, hy, hb, no]

/-- **SAT reduces to MIN-MAX MULTICENTER.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND50]; Kariv and Hakimi (1979).
-/
public theorem satDec_polyManyOneRed_minMaxMulticenter :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minMaxMulticenterDec :=
  satDec_polyManyOneRed_cliqueDec.trans (cliqueDec_polyManyOneRed_indSetDec.trans
    (indSetDec_polyManyOneRed_vertexCoverDec.trans from_cover))

end MetaMathlibExt.Complexity.NPComplete.MinMaxMulticenter
