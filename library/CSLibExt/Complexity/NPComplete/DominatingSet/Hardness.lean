/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSet.Incidence
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import CSLibExt.Computability.Complexity.PairEncodingConverter

/-!
# VERTEX COVER reduces to DOMINATING SET

Reuse the CLIQUE converter to validate the adjacency table and extract the list of true
edges. Prefix it with one empty frame per original vertex, taken from the unary header.
Each frame allocates a new vertex: an empty frame emits a spoke, a pair emits two links.
The output grows by a variable number of bits, so the loop works in a fixed-size buffer
with quadratic padding. A length guard makes the step nonexpanding even on arbitrary words.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSet

open BitstringEncoding ComplexityTheory Computability Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)

private abbrev Word := List Bool

private theorem polySelf : IsPolyTime (fun x : Word => x) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

/-! ### Fixed-size buffer updates -/

private def chop (s : Word) : Word :=
  if (firstFrame s).isEmpty then s else delimit (firstFrame s).tail ++ (afterFrame s).tail

private theorem chop_run (x y : Word) (t : ℕ) (h : x.length ≤ t) :
    afterFrame (chop^[t] (delimit x ++ y)) = y.drop x.length := by
  induction x generalizing y t with
  | nil =>
    rw [Function.iterate_fixed (show chop (delimit [] ++ y) = _ from by simp [chop])]
    simp
  | cons b x ih =>
    cases t with
    | zero => simp at h
    | succ t =>
      rw [Function.iterate_succ_apply]
      have hc : chop (delimit (b :: x) ++ y) = delimit x ++ y.tail := by simp [chop]
      rw [hc, ih _ _ (by simpa using h), List.drop_tail, List.length_cons]

private theorem polyDrop {f g : Word → Word} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => (g x).drop (f x).length) := by
  have hc : IsPolyTime chop := polyIte (polyFirstFrame.comp polyIsEmpty) polySelf
    (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))
  have hit := hc.iterate 3 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold chop
    split
    · omega
    · rw [List.length_append, length_delimit, List.length_tail, List.length_tail]
      have := length_frames s
      omega)
  convert ((polyPack hf hg).comp hit).comp polyAfterFrame using 2 with x
  symm
  apply chop_run
  rw [length_bitEncode_bits, List.length_append, length_delimit]
  omega

private def updateBuffer (f : Word → Word) (s : Word) : Word :=
  let w := delimit (f (firstFrame s))
  if decide (w.length ≤ s.length) then w ++ s.drop w.length else s

private theorem buffer_length (f : Word → Word) (s : Word) :
    (updateBuffer f s).length = s.length := by
  simp only [updateBuffer, decide_eq_true_eq]
  split
  · rw [List.length_append, List.length_drop]; omega
  · rfl

private theorem polyBuffer {f : Word → Word} (hf : IsPolyTime f) :
    IsPolyTime (fun s => (updateBuffer f)^[(bitEncode s).length + 1] s) := by
  have hw := (polyFirstFrame.comp hf).comp polyDelimit
  have hu : IsPolyTime (updateBuffer f) := polyIte ((polyPair polySelf hw).comp polyLengthLe)
    (polyAppend hw (polyDrop hw polySelf)) polySelf
  exact hu.iterate 0 fun s => by simp only [length_bitEncode_bits, buffer_length, Nat.add_zero,
    le_refl]

/-! ### Binary counter and edge emission -/

private def carry (q b : Bool) := (q && b, [xor q b])
private def flush (q : Bool) : Word := if q then [true] else []
private def inc := scan carry flush true

private theorem inc_code (n : ℕ) : inc (encodeNat n) = encodeNat (n + 1) := by
  have copy (x : Word) : scan carry flush false x = x := by
    induction x with
    | nil => rfl
    | cons b x ih => cases b <;> simp [scan, carry, ih]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [show n = 2 * m by omega]
      cases m with
      | zero => rfl
      | succ m =>
        rw [Emit3.encodeNat_bit0 _ (by omega), Emit3.encodeNat_bit1]
        simp [inc, scan, carry, copy]
    · rw [hm, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, Emit3.encodeNat_bit1,
        Emit3.encodeNat_bit0 _ (by omega), ← ih m (by omega)]
      rfl

private theorem inc_length (x : Word) : (inc x).length ≤ x.length + 1 := by
  unfold inc
  generalize true = q
  induction x generalizing q with
  | nil => cases q <;> decide
  | cons b x ih =>
    have := ih (q && b)
    simp only [scan, carry, List.length_append, List.length_cons, List.length_nil]
    omega

private def emit (b c : Word) : Word :=
  if b.isEmpty then delimit (delimit [] ++ c) else
    delimit (delimit (inc (inc (firstFrame b))) ++ c) ++
      delimit (delimit (inc (inc (afterFrame b))) ++ c)

private theorem emit_length (b c : Word) :
    (emit b c).length ≤ 4 * b.length + 4 * c.length + 22 := by
  have := length_frames b
  have := inc_length (firstFrame b)
  have := inc_length (inc (firstFrame b))
  have := inc_length (afterFrame b)
  have := inc_length (inc (afterFrame b))
  unfold emit
  split <;> simp only [length_delimit, List.length_append, List.length_nil] <;> omega

private def step (s : Word) : Word :=
  let p := firstFrame s
  let c := firstFrame (afterFrame s)
  if p.isEmpty then s else delimit (afterFrame p) ++
    (delimit (inc c) ++ (afterFrame (afterFrame s) ++ emit (firstFrame p) c))

private theorem polyStep : IsPolyTime step := by
  have hi : IsPolyTime inc := polyScan _ _ _
  have hc := polyAfterFrame.comp polyFirstFrame
  have hb := polyFirstFrame.comp polyFirstFrame
  have he : IsPolyTime (fun s => emit (firstFrame (firstFrame s)) (firstFrame (afterFrame s))) :=
    polyIte (hb.comp polyIsEmpty) ((polyPack (polyConst []) hc).comp polyDelimit)
      (polyAppend ((polyPack (((hb.comp polyFirstFrame).comp hi).comp hi) hc).comp polyDelimit)
        ((polyPack (((hb.comp polyAfterFrame).comp hi).comp hi) hc).comp polyDelimit))
  exact polyIte (polyFirstFrame.comp polyIsEmpty) polySelf
    (polyPack (polyFirstFrame.comp polyAfterFrame) (polyPack (hc.comp hi)
      (polyAppend (polyAfterFrame.comp polyAfterFrame) he)))

private def state (p : Word) (c : ℕ) (out : Word) :=
  delimit p ++ (delimit (encodeNat c) ++ out)

-- The first frame holds the pending input, next vertex label and output so far.
-- Each step consumes at least one pending bit and increases the label by one. Reserve
-- enough for two links and a counter update per remaining bit, including framing.
private def Fits (s p : Word) (c : ℕ) (out : Word) (L : ℕ) : Prop :=
  firstFrame s = state p c out ∧ p.length + c ≤ L ∧
    (delimit (state p c out)).length + p.length * (50 * (L + 1)) ≤ s.length

private theorem advance {s b p out : Word} {c L : ℕ} (h : Fits s (delimit b ++ p) c out L) :
    Fits (updateBuffer step s) p (c + 1) (out ++ emit b (encodeNat c)) L := by
  obtain ⟨hs, hl, hcap⟩ := h
  have hn : (delimit b ++ p).isEmpty = false := by
    cases b <;> simp [delimit]
  have he : step (firstFrame s) = state p (c + 1) (out ++ emit b (encodeNat c)) := by
    simp only [hs, step, state, firstFrame_delimit, afterFrame_delimit, hn, Bool.false_eq_true,
      ↓reduceIte, inc_code]
  rw [List.length_append, length_delimit] at hl
  have hcost : (delimit (state p (c + 1) (out ++ emit b (encodeNat c)))).length +
      p.length * (50 * (L + 1)) ≤ s.length := by
    have hmul := Nat.mul_le_mul_right (50 * (L + 1))
      (show p.length + 1 ≤ (delimit b ++ p).length by
        rw [List.length_append, length_delimit]; omega)
    rw [Nat.succ_mul] at hmul
    have := emit_length b (encodeNat c)
    have := EmitSS.encodeNat_length_le c
    have := EmitSS.encodeNat_length_le (c + 1)
    simp only [state, length_delimit, List.length_append] at hcap hmul ⊢
    omega
  refine ⟨?_, by omega, by rwa [buffer_length]⟩
  simp only [updateBuffer, he, decide_eq_true_eq, ite_eq_left (by omega :
    (delimit (state p (c + 1) (out ++ emit b (encodeNat c)))).length ≤ s.length),
    firstFrame_delimit]

/-! ### Correctness on framed input -/

private theorem done {s out : Word} {c L : ℕ} (h : Fits s [] c out L) (t : ℕ) :
    firstFrame ((updateBuffer step)^[t] s) = state [] c out := by
  induction t generalizing s with
  | zero => exact h.1
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    refine ⟨?_, h.2.1, by rw [buffer_length]; exact h.2.2⟩
    have he : step (firstFrame s) = state [] c out := by simp [h.1, step, state]
    have hc : (delimit (state [] c out)).length ≤ s.length := by simpa using h.2.2
    simp only [updateBuffer, he, decide_eq_true_eq, ite_eq_left hc, firstFrame_delimit]

private theorem emit_pair (e : ℕ × ℕ) (c : ℕ) : emit (bitEncode e) (encodeNat c) =
    delimit (bitEncode (e.1 + 2, c)) ++ delimit (bitEncode (e.2 + 2, c)) := by
  have hn : (delimit (encodeNat e.1) ++ encodeNat e.2).isEmpty = false := by
    cases encodeNat e.1 <;> simp [delimit]
  change emit (delimit (encodeNat e.1) ++ encodeNat e.2) _ = _
  simp only [emit, hn, Bool.false_eq_true, ↓reduceIte, firstFrame_delimit, afterFrame_delimit,
    inc_code]
  rfl

private theorem run_edges (es : List (ℕ × ℕ)) {s out : Word} {c L t : ℕ}
    (h : Fits s (bitEncode es) c out L) (ht : es.length ≤ t) :
    firstFrame ((updateBuffer step)^[t] s) =
      state [] (c + es.length) (out ++ bitEncode (incidenceLinks c es)) := by
  induction es generalizing s c out t with
  | nil =>
    change _ = state [] c (out ++ [])
    rw [List.append_nil]
    exact done h t
  | cons e es ih =>
    cases t with
    | zero => simp at ht
    | succ t =>
      rw [Function.iterate_succ_apply]
      rw [bitEncode_cons] at h
      rw [ih (advance h) (by simpa using ht), emit_pair, incidenceLinks, bitEncode_cons,
        bitEncode_cons, List.length_cons, show c + 1 + es.length = c + (es.length + 1) by omega]
      simp only [List.append_assoc]

private def spokes (n : ℕ) := (List.range (n + 1)).map fun j => (0, j + 1)

private theorem run_spokes (r m : ℕ) (es : List (ℕ × ℕ)) {s : Word} {L t : ℕ}
    (h : Fits s (List.replicate r false ++ bitEncode es) (m + 2) (bitEncode (spokes m)) L)
    (ht : r + es.length ≤ t) :
    firstFrame ((updateBuffer step)^[t] s) = state [] (m + r + 2 + es.length)
      (bitEncode (spokes (m + r)) ++ bitEncode (incidenceLinks (m + r + 2) es)) := by
  induction r generalizing s m t with
  | zero =>
    simp only [List.replicate_zero, List.nil_append] at h
    exact run_edges es h (by simpa using ht)
  | succ r ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [Function.iterate_succ_apply, show m + (r + 1) = m + 1 + r by omega]
      apply ih (m + 1) _ (by omega)
      rw [List.replicate_succ] at h
      have h' := advance (s := s) (b := []) (p := List.replicate r false ++ bitEncode es)
        (c := m + 2) (out := bitEncode (spokes m)) (L := L) h
      have he : bitEncode (spokes (m + 1)) =
          bitEncode (spokes m) ++ emit [] (encodeNat (m + 2)) := by
        unfold spokes
        rw [List.range_succ, List.map_append, bitEncode_eq_flatMap, List.flatMap_append,
          bitEncode_eq_flatMap, List.map_singleton, List.flatMap_singleton]
        rfl
      rw [he]
      exact h'

private def init (p : Word) := delimit (state p 2 (bitEncode (spokes 0))) ++
  List.replicate (p.length * (50 * (p.length + 3))) false

private def run (p : Word) : Word :=
  firstFrame ((updateBuffer step)^[(bitEncode (init p)).length + 1] (init p))

private theorem polyRun : IsPolyTime run := by
  have pad : IsPolyTime (fun p : Word =>
      List.replicate (p.length * (50 * (p.length + 3))) false) := by
    convert polySize (Polynomial.X * (Polynomial.C 50 * (Polynomial.X + Polynomial.C 3)))
      using 2 with x
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_C]
  have hi : IsPolyTime init := polyAppend ((polyPack polySelf
    (polyConst (delimit (encodeNat 2) ++ bitEncode (spokes 0)))).comp polyDelimit) pad
  exact (hi.comp (polyBuffer polyStep)).comp polyFirstFrame

private theorem run_eq (n : ℕ) (es : List (ℕ × ℕ)) :
    run (List.replicate n false ++ bitEncode es) = state [] (n + 2 + es.length)
      (bitEncode ((spokes n) ++ incidenceLinks (n + 2) es)) := by
  let p := List.replicate n false ++ bitEncode es
  have hs : Fits (init p) p 2 (bitEncode (spokes 0)) (p.length + 2) := by
    simp [Fits, init]
  have hlen := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le
    (bitDecode_bitEncode es)
  have ht : n + es.length ≤ (bitEncode (init p)).length + 1 := by
    simp only [length_bitEncode_bits, init, state, p, List.length_append, length_delimit,
      List.length_replicate]
    omega
  have hr := run_spokes n 0 es hs ht
  rw [Nat.zero_add] at hr
  rw [run, hr]
  simp only [bitEncode_eq_flatMap, List.flatMap_append]

/-! ### Reading the unary header and assembling the canonical tuple -/

private def unaryStep : Option Bool → Bool → Option Bool × Word
  | none, _ => (none, [])
  | some false, b => (some (!b), [])
  | some true, true => (some true, [false])
  | some true, false => (none, [])

private def blanks := scan unaryStep (fun _ => []) (some false)

private theorem blanks_encode (k n : ℕ) (bits : Word) :
    blanks (encodeKG k n bits) = List.replicate n false := by
  have stop : scan unaryStep (fun _ => []) none bits = [] := by
    induction bits with
    | nil => rfl
    | cons b bs ih => simp [scan, unaryStep, ih]
  induction k with
  | zero =>
    change scan unaryStep (fun _ => []) (some true) (List.replicate n true ++ false :: bits) = _
    induction n with
    | zero => exact stop
    | succ n ih => simp [List.replicate_succ, scan, unaryStep, ih]
  | succ k ih => simpa [blanks, encodeKG, List.replicate_succ, scan, unaryStep] using ih

private def assemble (x : Word) : Word :=
  let d := cliqueToDensest x
  let k := firstFrame (afterFrame (afterFrame d))
  let y := afterFrame (run (blanks x ++ firstFrame (afterFrame d)))
  if d.isEmpty then [] else if decide (decodeNat (firstFrame d) < decodeNat k) then [] else
    delimit (firstFrame y) ++ (delimit (afterFrame y) ++ inc k)

private theorem polyAssemble : IsPolyTime assemble := by
  have hd := isPolyTime_cliqueToDensest
  have hk := ((hd.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
  have hb : IsPolyTime blanks := polyScan _ _ _
  have hy := ((polyAppend hb ((hd.comp polyAfterFrame).comp polyFirstFrame)).comp polyRun).comp
    polyAfterFrame
  exact polyIte (hd.comp polyIsEmpty) (polyConst []) (polyIte
    (polyNatLt (hd.comp polyFirstFrame) hk) (polyConst [])
    (polyPack (hy.comp polyFirstFrame) (polyPack (hy.comp polyAfterFrame)
      (hk.comp (polyScan carry flush true)))))

/-- Map a VERTEX COVER string with a full adjacency table and `k ≤ n` to the canonical
encoding of the incidence instance. Send all other strings to the empty word. -/
@[expose] public def coverToDomination (x : List Bool) : List Bool :=
  match decodeKG x with
  | some (k, n, bits) => if bits.length = (pairs n).length ∧ k ≤ n then
      bitEncode (incidenceInstance n k (edgesOfBits n bits)) else []
  | none => []

private theorem polyCover : IsPolyTime coverToDomination := by
  suffices coverToDomination = assemble by rw [this]; exact polyAssemble
  funext x
  unfold coverToDomination assemble cliqueToDensest
  cases hx : decodeKG x with
  | none => rfl
  | some q =>
    obtain ⟨k, n, bits⟩ := q
    by_cases hb : bits.length = (pairs n).length
    · have hd : bitEncode (n, edgesOfBits n bits, k, k.choose 2) =
          delimit (encodeNat n) ++ (delimit (bitEncode (edgesOfBits n bits)) ++
            (delimit (encodeNat k) ++ encodeNat (k.choose 2))) := rfl
      have hn : (delimit (encodeNat n)).isEmpty = false := by cases encodeNat n <;> rfl
      rw [decodeKG_eq_some_iff.mp hx]
      simp only [hb, true_and, ↓reduceIte, hd, List.isEmpty_append, hn, Bool.false_and,
        Bool.false_eq_true, firstFrame_delimit, afterFrame_delimit, decode_encodeNat,
        decide_eq_true_eq, blanks_encode, run_eq, state, inc_code]
      by_cases hk : k ≤ n
      · rw [ite_eq_left hk, ite_eq_right (not_lt.mpr hk)]; rfl
      · rw [ite_eq_right hk, ite_eq_left (lt_of_not_ge hk)]
    · simp [hb]

/-- The incidence reduction preserves the decision on every word, including undecodable
headers, incomplete or overlong adjacency tables and oversized exact cover requests. -/
public theorem coverToDomination_correct (x : List Bool) :
    vertexCoverDec x = dominatingSetDec (coverToDomination x) := by
  have hno : dominatingSetDec [] = false := rfl
  unfold coverToDomination vertexCoverDec
  cases hx : decodeKG x with
  | none => exact (kgDec_of_decodeKG_eq_none hx).trans hno.symm
  | some q =>
    obtain ⟨k, n, bits⟩ := q
    rw [decodeKG_eq_some_iff.mp hx, Bool.eq_iff_iff, kgDec_encodeKG_eq_true]
    by_cases hb : bits.length = (pairs n).length
    · by_cases hk : k ≤ n
      · simp only [hb, hk, true_and, ↓reduceIte, dominatingSetDec, bitDecode_bitEncode,
          decide_eq_true_eq]
        exact (incidenceInstance_iff hb hk).symm
      · simp only [hb, hk, true_and, ↓reduceIte, hno, Bool.false_eq_true, iff_false]
        rintro ⟨s, rfl, _⟩
        exact hk (by simpa using s.card_le_univ)
    · simp [hb, hno]

/-- **VERTEX COVER reduces to DOMINATING SET.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), DOMINATING SET. -/
public theorem vertexCoverDec_polyManyOneRed_dominatingSet :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.vertexCoverDec dominatingSetDec :=
  ⟨coverToDomination, polyCover, coverToDomination_correct⟩

end MetaMathlibExt.Complexity.NPComplete.DominatingSet
