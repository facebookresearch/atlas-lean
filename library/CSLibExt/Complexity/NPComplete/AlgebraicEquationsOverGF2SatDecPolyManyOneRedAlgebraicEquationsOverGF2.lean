/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.AlgebraicEquationsOverGF2Defs

import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.ZMod.Basic
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to ALGEBRAIC EQUATIONS OVER GF[2]

The reduction sends a SAT input through 3-COLOR and encodes the resulting graph as a
system of multilinear equations. A linear equation makes each incident vertex select an
odd number of colors. Quadratic equations make the selected sets at the endpoints of every
edge disjoint. A proper coloring gives a solution by selecting one color per vertex, and
any solution gives a proper coloring by choosing from the selected sets.

The variable index for vertex `v` and color `c` is `4 * 2^v + c`. Its binary code has
linear length in the unary vertex label. Framed scans and a bounded loop write the encoded
system. The decision is preserved for every SAT input, including malformed encodings.
-/

namespace MetaMathlibExt.Complexity.NPComplete.AlgebraicEquationsOverGF2

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyLengthLe polySize)

private def index (v : ℕ) (c : Fin 3) : ℕ := 4 * 2 ^ v + c.val

private lemma index_lt {v n : ℕ} (h : v < n) (c : Fin 3) : index v c < 4 * 2 ^ n := by
  have hp : (2 : ℕ) ^ v < 2 ^ n := Nat.pow_lt_pow_right (by decide) h
  have hc := c.isLt
  unfold index
  omega

private lemma index_injective : Function.Injective (fun p : ℕ × Fin 3 => index p.1 p.2) := by
  rintro ⟨u, c⟩ ⟨v, d⟩ h
  change index u c = index v d at h
  have huv : u = v := by
    rcases lt_trichotomy u v with hlt | heq | hgt
    · have hbound := index_lt hlt c
      have hd := d.isLt
      unfold index at hbound h
      omega
    · exact heq
    · have hbound := index_lt hgt d
      have hc := c.isLt
      unfold index at hbound h
      omega
  subst v
  refine Prod.ext rfl (Fin.ext ?_)
  change c.val = d.val
  unfold index at h
  omega

private def palette (v : ℕ) : List (List ℕ) :=
  [[], [index v 0], [index v 1], [index v 2]]

private def exclusion (e : ℕ × ℕ) (c : Fin 3) : List (List ℕ) :=
  [[index e.1 c, index e.2 c]]

private def equations (e : ℕ × ℕ) : List (List (List ℕ)) :=
  palette e.1 :: palette e.2 :: (List.finRange 3).map (exclusion e)

private def system (n : ℕ) (es : List (ℕ × ℕ)) : AlgebraicEquationsOverGF2Instance :=
  (4 * 2 ^ n, es.flatMap equations)

private lemma system_wellFormed {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) : WellFormed (system n es) := by
  intro P hP t ht
  obtain ⟨e, he, hP⟩ := List.mem_flatMap.mp hP
  obtain ⟨hu, hv, hne⟩ := hb e he
  have hp (v : ℕ) (h : v < n) (t : List ℕ) (ht : t ∈ palette v) :
      t.Nodup ∧ ∀ j ∈ t, j < 4 * 2 ^ n := by
    simp only [palette, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> simp [index_lt h]
  simp only [equations, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hP
  rcases hP with rfl | rfl | ⟨c, rfl⟩
  · exact hp _ hu _ ht
  · exact hp _ hv _ ht
  · obtain rfl := List.mem_singleton.mp ht
    have hd : index e.1 c ≠ index e.2 c := fun h => by
      have hp : (e.1, c) = (e.2, c) := index_injective h
      exact hne (congrArg Prod.fst hp)
    change [index e.1 c, index e.2 c].Nodup ∧
      ∀ j ∈ [index e.1 c, index e.2 c], j < 4 * 2 ^ n
    simp [hd, index_lt hu, index_lt hv]

private def readValue {m : ℕ} (a : Fin m → ZMod 2) (j : ℕ) : ZMod 2 :=
  if h : j < m then a ⟨j, h⟩ else 0

private lemma eval_var {m : ℕ} (a : Fin m → ZMod 2) (j : ℕ) :
    MvPolynomial.eval a (var m j) = readValue a j := by
  by_cases h : j < m <;> simp [var, readValue, h]

private lemma eval_palette {m : ℕ} (a : Fin m → ZMod 2) (v : ℕ) :
    MvPolynomial.eval a (poly m (palette v)) =
      1 + (readValue a (index v 0) + (readValue a (index v 1) + readValue a (index v 2))) := by
  simp [poly, palette, term, eval_var]

private lemma eval_exclusion {m : ℕ} (a : Fin m → ZMod 2) (e : ℕ × ℕ) (c : Fin 3) :
    MvPolynomial.eval a (poly m (exclusion e c)) =
      readValue a (index e.1 c) * readValue a (index e.2 c) := by
  simp [poly, exclusion, term, eval_var]

private def indicator (a c : Fin 3) : ZMod 2 := if a = c then 1 else 0

private lemma indicator_palette : ∀ a : Fin 3,
    1 + (indicator a 0 + (indicator a 1 + indicator a 2)) = 0 := by decide

private lemma nonzero_one : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide

private lemma system_feasible {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    AlgebraicEquationsOverGF2Feasible (system n es) ↔ ∃ f, ColProper f es := by
  classical
  constructor
  · rintro ⟨a, ha⟩
    let used (v : ℕ) (c : Fin 3) := readValue a (index v c) ≠ 0
    let f (v : ℕ) : Fin 3 := if h : ∃ c, used v c then h.choose else 0
    have chosen (v : ℕ) (hv : palette v ∈ (system n es).2) : used v (f v) := by
      have hex : ∃ c, used v c := by
        by_contra hn
        have h := ha _ hv
        rw [eval_palette] at h
        have hz (c : Fin 3) : readValue a (index v c) = 0 :=
          not_not.mp (fun hc => hn ⟨c, hc⟩)
        simp [hz] at h
      simpa [f, hex] using hex.choose_spec
    refine ⟨f, fun e he hEq => ?_⟩
    have heq (P : List (List ℕ)) (h : P ∈ equations e) : P ∈ (system n es).2 :=
      List.mem_flatMap.mpr ⟨e, he, h⟩
    have h₁ : readValue a (index e.1 (f e.1)) = 1 :=
      nonzero_one _ (chosen e.1 (heq _ (by simp [equations])))
    have h₂ : readValue a (index e.2 (f e.2)) = 1 :=
      nonzero_one _ (chosen e.2 (heq _ (by simp [equations])))
    have hc := ha _ (heq (exclusion e (f e.1)) (by simp [equations]))
    rw [eval_exclusion, h₁, hEq, h₂, one_mul] at hc
    exact one_ne_zero hc
  · rintro ⟨f, hf⟩
    let extend := Function.extend (fun p : ℕ × Fin 3 => index p.1 p.2)
      (fun p => indicator (f p.1) p.2) (fun _ => 0)
    let a : Fin (4 * 2 ^ n) → ZMod 2 := fun j => extend j.val
    have read (v : ℕ) (h : v < n) (c : Fin 3) :
        readValue a (index v c) = indicator (f v) c := by
      rw [readValue, dite_eq_left (index_lt h c)]
      exact index_injective.extend_apply _ _ (v, c)
    refine ⟨a, fun P hP => ?_⟩
    change MvPolynomial.eval a (poly (4 * 2 ^ n) P) = 0
    obtain ⟨e, he, hP⟩ := List.mem_flatMap.mp hP
    obtain ⟨hu, hv⟩ := hb e he
    simp only [equations, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hP
    rcases hP with rfl | rfl | ⟨c, rfl⟩
    · rw [eval_palette, read _ hu, read _ hu, read _ hu]
      exact indicator_palette _
    · rw [eval_palette, read _ hv, read _ hv, read _ hv]
      exact indicator_palette _
    · rw [eval_exclusion, read _ hu, read _ hv]
      by_cases h : f e.1 = c
      · have h' : f e.2 ≠ c := fun h' => hf e he (h.trans h'.symm)
        simp [indicator, h']
      · simp [indicator, h]

/-! ### Writing the equations in polynomial time -/

private def tag (c : Fin 3) (p : List Bool) : List Bool := (c = 1) :: (c = 2) :: p

private lemma encode_index (v : ℕ) (c : Fin 3) :
    bitEncode (index v c) = tag c (Computability.encodeNat (2 ^ v)) := by
  have h : 0 < (2 : ℕ) ^ v := by positivity
  rw [BinaryNatEncoding.bitEncode_nat]
  fin_cases c
  · change Computability.encodeNat (4 * 2 ^ v + 0) = false :: false :: _
    rw [Nat.add_zero, show 4 * (2 : ℕ) ^ v = 2 * (2 * 2 ^ v) by omega,
      Emit3.encodeNat_bit0 _ (by omega), Emit3.encodeNat_bit0 _ h]
  · change Computability.encodeNat (4 * 2 ^ v + 1) = true :: false :: _
    rw [show 4 * (2 : ℕ) ^ v + 1 = 2 * (2 * 2 ^ v) + 1 by omega,
      Emit3.encodeNat_bit1, Emit3.encodeNat_bit0 _ h]
  · change Computability.encodeNat (4 * 2 ^ v + 2) = false :: true :: _
    rw [show 4 * (2 : ℕ) ^ v + 2 = 2 * (2 * 2 ^ v + 1) by omega,
      Emit3.encodeNat_bit0 _ (by omega), Emit3.encodeNat_bit1]

private def paletteBits (p : List Bool) : List Bool :=
  delimit (delimit [] ++
    (delimit (delimit (tag 0 p)) ++
      (delimit (delimit (tag 1 p)) ++ delimit (delimit (tag 2 p)))))

private def exclusionBits (c : Fin 3) (p q : List Bool) : List Bool :=
  delimit (delimit (delimit (tag c p) ++ delimit (tag c q)))

private def edgeOutput (p q : List Bool) : List Bool :=
  paletteBits p ++ (paletteBits q ++
    (exclusionBits 0 p q ++ (exclusionBits 1 p q ++ exclusionBits 2 p q)))

private lemma edgeOutput_encode (u v : ℕ) :
    edgeOutput (Computability.encodeNat (2 ^ u)) (Computability.encodeNat (2 ^ v)) =
      bitEncode (equations (u, v)) := by
  change _ = bitEncode [palette u, palette v, exclusion (u, v) 0, exclusion (u, v) 1,
    exclusion (u, v) 2]
  have encode_nil {α : Type} [BitstringEncoding α] : bitEncode ([] : List α) = [] := rfl
  simp only [edgeOutput, paletteBits, exclusionBits, palette, exclusion, bitEncode_cons,
    encode_index, encode_nil, List.append_nil]

private lemma poly_edgeOutput {f g : List Bool → List Bool}
    (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun s => edgeOutput (f s) (g s)) := by
  have tagPoly (c : Fin 3) {k : List Bool → List Bool} (hk : IsPolyTime k) :
      IsPolyTime (fun s => tag c (k s)) := polyAppend (polyConst [c = 1, c = 2]) hk
  have framed {k : List Bool → List Bool} (hk : IsPolyTime k) :
      IsPolyTime (fun s => delimit (k s)) := hk.comp polyDelimit
  unfold edgeOutput paletteBits exclusionBits
  repeat first
    | exact hf
    | exact hg
    | apply polyAppend
    | apply framed
    | apply tagPoly
    | apply polyConst

private lemma edgeOutput_length (p q : List Bool) :
    (edgeOutput p q).length ≤ 256 * (2 * p.length + 2 * q.length + 2) := by
  simp only [edgeOutput, paletteBits, exclusionBits, List.length_append, length_delimit,
    tag, List.length_cons, List.length_nil]
  omega

-- Recode each unary block as a frame containing the binary code of a power of two.
private def reframe : List Bool → List Bool :=
  scan (fun (_ : Unit) b => ((), if b then [true, false] else [true, true, false])) (fun _ => []) ()

private lemma reframe_unary (v : ℕ) (tail : List Bool) :
    reframe (List.replicate v true ++ false :: tail) =
      delimit (Computability.encodeNat (2 ^ v)) ++ reframe tail := by
  rw [Emit3.encodeNat_two_pow]
  induction v with
  | zero => rfl
  | succ v ih =>
    simpa only [List.replicate_succ, List.cons_append, List.nil_append, reframe, scan, ite_true,
      delimit, Prod.fst, Prod.snd] using congrArg (fun s => true :: false :: s) ih

private def framedEdges (es : List (ℕ × ℕ)) : List Bool :=
  es.flatMap fun e =>
    delimit (Computability.encodeNat (2 ^ e.1)) ++ delimit (Computability.encodeNat (2 ^ e.2))

private lemma reframe_graph (n : ℕ) (es : List (ℕ × ℕ)) :
    reframe (encodeE n es) = delimit (Computability.encodeNat (2 ^ n)) ++ framedEdges es := by
  unfold encodeE
  rw [reframe_unary]
  congr 1
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append,
      reframe_unary, framedEdges] at ih ⊢
    rw [ih]

-- The first frame provides space for the equations emitted as the second frame shrinks.
private def workspace (input output : List Bool) : List Bool :=
  delimit (List.replicate (128 * input.length) false) ++ (delimit input ++ output)

private lemma workspace_pending (input output : List Bool) :
    firstFrame (afterFrame (workspace input output)) = input := by
  simp only [workspace, afterFrame_delimit, firstFrame_delimit]

private lemma workspace_output (input output : List Bool) :
    afterFrame (afterFrame (workspace input output)) = output := by
  simp only [workspace, afterFrame_delimit]

-- Consume the two vertex frames of one edge and append its five equations.
private def emitEdge (state : List Bool) : List Bool :=
  let fields := afterFrame state
  let pending := firstFrame fields
  let second := afterFrame pending
  workspace (afterFrame second)
    (afterFrame fields ++ edgeOutput (firstFrame pending) (firstFrame second))

private def writeEdge (state : List Bool) : List Bool :=
  if decide ((emitEdge state).length ≤ state.length) then emitEdge state else state

private lemma poly_workspace {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun s => workspace (f s) (g s)) := by
  have hp := hf.comp (polySize (Polynomial.C 128 * Polynomial.X))
  simp only [Function.comp_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hp
  exact polyPack hp (polyPack hf hg)

private lemma poly_writeEdge : IsPolyTime writeEdge := by
  have hid : IsPolyTime (fun x : List Bool => x) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hp := polyAfterFrame.comp polyFirstFrame
  have hn := hp.comp polyAfterFrame
  have ha := polyAfterFrame.comp polyAfterFrame
  have hr : IsPolyTime emitEdge := poly_workspace (hn.comp polyAfterFrame)
    (polyAppend ha (poly_edgeOutput (hp.comp polyFirstFrame) (hn.comp polyFirstFrame)))
  exact polyIte ((polyPair hid hr).comp polyLengthLe) hr hid

private lemma workspace_length (p a : List Bool) :
    (workspace p a).length = 258 * p.length + 2 + a.length := by
  simp only [workspace, List.length_append, length_delimit, List.length_replicate]
  omega

private lemma writeEdge_length (s : List Bool) : (writeEdge s).length ≤ s.length := by
  simp only [writeEdge, decide_eq_true_eq]
  split
  · assumption
  · exact le_rfl

private lemma writeEdge_run (es : List (ℕ × ℕ)) (acc : List Bool) {k : ℕ}
    (hk : es.length ≤ k) :
    writeEdge^[k] (workspace (framedEdges es) acc) =
      workspace [] (acc ++ bitEncode (es.flatMap equations)) := by
  induction es generalizing k acc with
  | nil =>
    simp only [framedEdges, List.flatMap_nil]
    change writeEdge^[k] (workspace [] acc) = workspace [] (acc ++ [])
    rw [List.append_nil]
    apply Function.iterate_fixed _ k
    have h : ¬ (workspace [] (acc ++ edgeOutput [] [])).length ≤ (workspace [] acc).length := by
      have : 0 < (edgeOutput [] []).length := by
        simp only [edgeOutput, paletteBits, List.length_append, length_delimit]
        omega
      simp only [workspace_length, List.length_append]
      omega
    simp only [writeEdge, emitEdge, workspace_pending, workspace_output, afterFrame_nil,
      firstFrame_nil, decide_eq_true_eq, ite_eq_right h]
  | cons e es ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      let p := Computability.encodeNat (2 ^ e.1)
      let q := Computability.encodeNat (2 ^ e.2)
      let r := framedEdges es
      have hframes : framedEdges (e :: es) = delimit p ++ (delimit q ++ r) := by
        simp [framedEdges, p, q, r, List.append_assoc]
      have hfit : (workspace r (acc ++ edgeOutput p q)).length ≤
          (workspace (delimit p ++ (delimit q ++ r)) acc).length := by
        rw [workspace_length, workspace_length]
        simp only [List.length_append, length_delimit]
        have := edgeOutput_length p q
        omega
      have hstep : writeEdge (workspace (framedEdges (e :: es)) acc) =
          workspace r (acc ++ edgeOutput p q) := by
        simp only [writeEdge, emitEdge, workspace_pending, workspace_output, hframes,
          firstFrame_delimit, afterFrame_delimit, decide_eq_true_eq, ite_eq_left hfit]
      have hout : edgeOutput p q = bitEncode (equations e) := edgeOutput_encode e.1 e.2
      rw [Function.iterate_succ_apply, hstep, ih _ (by simpa using hk), hout]
      simp only [List.flatMap_cons, bitEncode_eq_flatMap, List.flatMap_append, List.append_assoc]

private lemma framedEdges_length (es : List (ℕ × ℕ)) : es.length ≤ (framedEdges es).length := by
  induction es with
  | nil => simp [framedEdges]
  | cons e es ih =>
    simp only [framedEdges, List.flatMap_cons, List.length_append, length_delimit,
      List.length_cons] at ih ⊢
    omega

private def translate (graph : List Bool) : List Bool :=
  let frames := reframe graph
  let header := delimit (tag 0 (firstFrame frames))
  let initial := workspace (afterFrame frames) header
  afterFrame (afterFrame (writeEdge^[(bitEncode initial).length + 1] initial))

private lemma poly_translate : IsPolyTime translate := by
  have hscan : IsPolyTime reframe := polyScan _ _ _
  have header := (polyAppend (polyConst [false, false]) polyFirstFrame).comp polyDelimit
  have loop := IsPolyTime.iterate poly_writeEdge 0 (fun s => by
    simpa only [length_bitEncode_bits, Nat.add_zero] using Nat.mul_le_mul_left 3
      (writeEdge_length s))
  exact ((hscan.comp (poly_workspace polyAfterFrame header)).comp loop).comp
    (polyAfterFrame.comp polyAfterFrame)

private lemma translate_encode (n : ℕ) (es : List (ℕ × ℕ)) :
    translate (encodeE n es) = bitEncode (system n es) := by
  have hk (header : List Bool) :
      es.length ≤ (bitEncode (workspace (framedEdges es) header)).length + 1 := by
    rw [length_bitEncode_bits, workspace_length]
    have := framedEdges_length es
    omega
  simp only [translate, reframe_graph, firstFrame_delimit, afterFrame_delimit]
  rw [writeEdge_run es _ (hk _), workspace_output]
  change _ = delimit (bitEncode (index n 0)) ++ bitEncode (es.flatMap equations)
  rw [encode_index]

/-- **SAT reduces to ALGEBRAIC EQUATIONS OVER GF[2].** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [AN9]; Fraenkel and Yesha (1979).
-/
public theorem satDec_polyManyOneRed_algebraicEquationsOverGF2 :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec algebraicEquationsOverGF2Dec := by
  refine ⟨translate ∘ reduceCol, isPolyTime_reduceCol.comp poly_translate, fun x => ?_⟩
  obtain ⟨n, es, he, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(hb e h).1, (hb e h).2.1⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, he, translate_encode, Bool.eq_iff_iff,
    col3Dec_encodeE_eq_true, and_iff_right hr, colorable_iff_exists_colProper hb]
  simp only [algebraicEquationsOverGF2Dec, bitDecode_bitEncode, decide_eq_true_eq,
    system_wellFormed hb, true_and, system_feasible hr]

end MetaMathlibExt.Complexity.NPComplete.AlgebraicEquationsOverGF2
