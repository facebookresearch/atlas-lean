/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MinimumTSpanner.Cover
public import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# Writing the spanner instance in polynomial time

An iteration reads edge frames from the left and prepends one block at a time to its
output. Its input to the block writer consists of a context frame and the unread suffix,
so the number of remaining entries gives each block its index. If `q` is a polynomial
bound on one block, reserve `m * q(m)` bits for an input of length `m`. Each step frees
at least `q(m)` bits. This works for repeated passes, including adding detours to the
fixed edges produced by a previous pass.
-/

noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumTSpanner.Reduction

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode polySize
  polyLengthLe)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction
open Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan hiding blocks
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)

private abbrev Bits := List Bool
private abbrev Writer := ℕ → ℕ → ℕ × ℕ → Edges

private theorem encode_append (A B : Edges) : bitEncode (A ++ B) = bitEncode A ++ bitEncode B := by
  simp only [bitEncode_eq_flatMap, List.flatMap_append]

private theorem identityPoly : IsPolyTime (fun x : Bits => x) := polyDecode polyEncode

private def state (q : Polynomial ℕ) (x out : Bits) :=
  delimit (List.replicate ((Polynomial.X * q).eval x.length) false) ++ (delimit x ++ out)

private def rest (x : Bits) := delimit (firstFrame x) ++ afterFrame (afterFrame x)

private def advance (q : Polynomial ℕ) (f : Bits → Bits) (z : Bits) :=
  let x := firstFrame (afterFrame z)
  let next := state q (rest x) (f x ++ afterFrame (afterFrame z))
  if (afterFrame x).isEmpty then z else if decide (next.length ≤ z.length) then next else z

private def emit (q : Polynomial ℕ) (f : Bits → Bits) (x : Bits) :=
  let z := state q x []
  afterFrame (afterFrame ((advance q f)^[(bitEncode z).length + 1] z))

private theorem poly_emit (q : Polynomial ℕ) {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (emit q f) := by
  have init {x y : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y) :
      IsPolyTime fun z => state q (x z) (y z) :=
    polyPack (hx.comp (polySize (Polynomial.X * q))) (polyPack hx hy)
  have hx := polyAfterFrame.comp polyFirstFrame
  have hout := polyAfterFrame.comp polyAfterFrame
  have hn := init (hx.comp (polyPack polyFirstFrame hout)) (polyAppend (hx.comp hf) hout)
  have ha : IsPolyTime (advance q f) :=
    polyIte ((hx.comp polyAfterFrame).comp polyIsEmpty) identityPoly
      (polyIte ((polyPair identityPoly hn).comp polyLengthLe) hn identityPoly)
  have bound (z : Bits) : (bitEncode (advance q f z)).length ≤ (bitEncode z).length + 0 := by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    simp only [advance, decide_eq_true_eq]
    split_ifs <;> omega
  exact ((init identityPoly (polyConst [])).comp (ha.iterate 0 bound)).comp hout

private theorem run_emit {q : Polynomial ℕ} {f : Bits → Bits}
    (hf : ∀ x, (f x).length ≤ q.eval x.length)
    (c : Bits) (g : ℕ → ℕ × ℕ → Edges)
    (hg : ∀ e E, f (delimit c ++ bitEncode (e :: E)) = bitEncode (g E.length e)) (E : Edges) :
    emit q f (delimit c ++ bitEncode E) = bitEncode (blocks g E) := by
  let input (A : Edges) := delimit c ++ bitEncode A
  have loop (A : Edges) (out : Bits) (j : ℕ) (hj : A.length ≤ j) :
      (advance q f)^[j] (state q (input A) out) =
        state q (input []) (bitEncode (blocks g A) ++ out) := by
    induction A generalizing out j with
    | nil =>
      have h : advance q f (state q (input []) out) = state q (input []) out := by
        simp only [advance, state, firstFrame_delimit, afterFrame_delimit, input,
          show bitEncode ([] : Edges) = [] from rfl, List.isEmpty_nil, ↓reduceIte]
      exact Function.iterate_fixed h _
    | cons e A ih =>
      cases j with
      | zero => simp at hj
      | succ j =>
        have hr : rest (input (e :: A)) = input A := by
          simp only [rest, input, firstFrame_delimit, afterFrame_delimit, bitEncode_cons]
        have ne : (afterFrame (input (e :: A))).isEmpty = false := by
          simp only [input, afterFrame_delimit, bitEncode_cons]
          cases bitEncode e <;> rfl
        have hlt : (input A).length < (input (e :: A)).length := by
          simp only [input, bitEncode_cons, List.length_append, length_delimit]; omega
        have hq := TM2Composition.eval_mono q hlt.le
        have hs := Nat.mul_le_mul_left (input A).length hq
        have ht := Nat.mul_le_mul_right (q.eval (input (e :: A)).length) hlt
        rw [Nat.succ_mul] at ht
        have hl : (state q (input A) (f (input (e :: A)) ++ out)).length ≤
            (state q (input (e :: A)) out).length := by
          have := hf (input (e :: A))
          simp only [state, List.length_append, length_delimit, List.length_replicate,
            Polynomial.eval_mul, Polynomial.eval_X]; omega
        have ha : advance q f (state q (input (e :: A)) out) =
            state q (input A) (bitEncode (g A.length e) ++ out) := by
          have hfst (x : Bits) : firstFrame (afterFrame (state q x out)) = x := by
            simp only [state, afterFrame_delimit, firstFrame_delimit]
          have hsnd (x : Bits) : afterFrame (afterFrame (state q x out)) = out := by
            simp only [state, afterFrame_delimit]
          simp only [advance, hfst, hsnd, ne, Bool.false_eq_true, ↓reduceIte, hr,
            decide_eq_true_eq, hl]
          rw [show f (input (e :: A)) = _ from hg e A]
        rw [Function.iterate_succ_apply, ha, ih _ j (by simpa using hj), blocks, encode_append,
          List.append_assoc]
  have hl := length_le_length_flatten_delimit (E.map bitEncode)
  rw [List.length_map] at hl
  change E.length ≤ (bitEncode E).length at hl
  unfold emit
  dsimp only
  rw [loop E, List.append_nil]
  · simp only [state, afterFrame_delimit]
  · simp only [length_bitEncode_bits, state, List.length_append, length_delimit]; omega

/-! ### Arithmetic on the context, index and endpoints -/

private def Num (u : Bits → ℕ) := IsPolyTime fun x => encodeNat (u x)

private theorem Num.add {u v : Bits → ℕ} (hu : Num u) (hv : Num v) : Num fun x => u x + v x := by
  simpa only [Num, decode_encodeNat] using polyEncodeAdd hu hv

private theorem Num.mul {u v : Bits → ℕ} (hu : Num u) (hv : Num v) : Num fun x => u x * v x := by
  simpa only [Num, decode_encodeNat] using polyEncodeMul hu hv

private theorem Num.const (n : ℕ) : Num fun _ => n := polyConst _

private theorem read_num {x : Bits → Bits} (hx : IsPolyTime x) : Num fun z => decodeNat (x z) := by
  simpa only [Num, decode_encodeNat, add_zero] using polyEncodeAdd hx (polyConst (encodeNat 0))

private theorem polyOnes : IsPolyTime fun x : Bits => List.replicate x.length true := by
  convert polyScan (fun (_ : Unit) _ => ((), [true])) (fun _ => []) () using 1
  funext x
  induction x <;> simp_all [scan, List.replicate_succ]

-- With zero vertices the density converter writes its unary budget in binary in field three.
private theorem length_num {x : Bits → Bits} (hx : IsPolyTime x) : Num fun z => (x z).length := by
  have hp : IsPolyTime (fun z => encodeKG (x z).length 0 []) :=
    polyAppend (hx.comp polyOnes) (polyConst [false, false])
  have he (m : ℕ) : firstFrame (afterFrame (afterFrame (cliqueToDensest (encodeKG m 0 [])))) =
      encodeNat m := by
    rw [cliqueToDensest, decodeKG_encodeKG]
    change firstFrame (afterFrame (afterFrame (delimit (bitEncode (0 : ℕ)) ++
      (delimit (bitEncode (edgesOfBits 0 [])) ++
        (delimit (bitEncode m) ++ bitEncode (m.choose 2)))))) = _
    rw [afterFrame_delimit, afterFrame_delimit, firstFrame_delimit, BinaryNatEncoding.bitEncode_nat]
  unfold Num
  convert (((hp.comp isPolyTime_cliqueToDensest).comp polyAfterFrame).comp
    polyAfterFrame).comp polyFirstFrame using 2 with z
  exact (he _).symm

private def size (x : Bits) := (marks [false] x).length

private theorem size_num {x : Bits → Bits} (hx : IsPolyTime x) : Num fun z => size (x z) :=
  length_num (hx.comp (polyBlocks [] (fun _ => []) (fun _ => [false])))

private theorem size_encode (E : Edges) : size (bitEncode E) = E.length := by
  change (marks [false] ((E.map bitEncode).map delimit).flatten).length = _
  rw [marks_frames, List.length_map]; simp

private def readEdge (x : Bits) := (decodeNat (firstFrame x), decodeNat (afterFrame x))

private def body (g : Writer) (x : Bits) :=
  bitEncode (g (decodeNat (firstFrame x)) (size (afterFrame (afterFrame x)))
    (readEdge (firstFrame (afterFrame x))))

private def Writes (g : Writer) := IsPolyTime (body g)

private theorem write_blocks {g : Writer} (hg : Writes g) :
    ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ (m : ℕ) (E : Edges),
      f (delimit (encodeNat m) ++ bitEncode E) = bitEncode (blocks (g m) E) := by
  unfold Writes at hg
  obtain ⟨q, hq⟩ := hg.length_bound
  refine ⟨_, poly_emit q hg, fun m E => run_emit hq _ _ ?_ E⟩
  rintro ⟨a, b⟩ A
  have he : bitEncode (a, b) = delimit (encodeNat a) ++ encodeNat b := rfl
  simp only [body, readEdge, bitEncode_cons, firstFrame_delimit, afterFrame_delimit, he,
    decode_encodeNat, size_encode]

private def Outputs (f : Bits → Edges) := IsPolyTime fun z => bitEncode (f z)

private theorem Outputs.append {f g : Bits → Edges} (hf : Outputs f) (hg : Outputs g) :
    Outputs fun z => f z ++ g z := by
  unfold Outputs; simp only [encode_append]; exact polyAppend hf hg

private theorem Outputs.cons {f : Bits → Edges} {u v : Bits → ℕ} (hu : Num u) (hv : Num v)
    (hf : Outputs f) : Outputs fun z => (u z, v z) :: f z := polyPack (polyPack hu hv) hf

private theorem empty : Outputs (fun _ => []) := polyConst _

private theorem polyChain {a n : Bits → ℕ} (ha : Num a) (hn : Num n) (s : ℕ) :
    Outputs fun x => chain (a x) (n x) s := by
  induction s with
  | zero => exact empty
  | succ s ih =>
    simp only [chain, List.range_succ, List.map_append, List.map_cons, List.map_nil]
    apply ih.append
    cases s with
    | zero => exact Outputs.cons ha hn empty
    | succ s =>
      simp only [link, Nat.succ_ne_zero, ↓reduceIte, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact Outputs.cons (hn.add (.const s)) ((hn.add (.const s)).add (.const 1)) empty

private theorem writer {g : Writer}
    (h : ∀ {m i a b : Bits → ℕ}, Num m → Num i → Num a → Num b →
      Outputs fun x => g (m x) (i x) (a x, b x)) : Writes g :=
  h (read_num polyFirstFrame) (size_num (polyAfterFrame.comp polyAfterFrame))
    (read_num ((polyAfterFrame.comp polyFirstFrame).comp polyFirstFrame))
    (read_num ((polyAfterFrame.comp polyFirstFrame).comp polyAfterFrame))

private theorem polyStart {n i : Bits → ℕ} (s : ℕ) (hn : Num n) (hi : Num i) :
    Num fun x => start s (n x) (i x) := (hn.add (.const 2)).add ((Num.const (s + 1)).mul hi)

private theorem branches (s : ℕ) : Writes fun n i => branch s (start s n i) := by
  apply writer; intro m i a b hm hi ha hb
  have hp := polyStart s hm hi
  exact Outputs.cons (ha.add (.const 2)) hp (Outputs.cons (hb.add (.const 2)) hp
    (polyChain hp (hp.add (.const 1)) s))

private theorem demands (s : ℕ) : Writes fun n i _ => [(0, start s n i + s)] := by
  apply writer; intro m i a b hm hi _ _
  exact Outputs.cons (.const 0) ((polyStart s hm hi).add (.const s)) empty

private theorem detours (s : ℕ) : Writes fun m i => cycle s (m + (s + 1) * i) := by
  apply writer; intro m i a b hm hi ha hb
  have hp := hm.add ((Num.const (s + 1)).mul hi)
  exact Outputs.cons ha hb ((polyChain ha hp (s + 1)).append
    (Outputs.cons hb (hp.add (.const s)) empty))

-- For stars, synthesize one dummy input frame per vertex from the unary header.
private def unaryStep (q : Option Bool) (b : Bool) : Option Bool × Bits :=
  match q with
  | none => (none, [])
  | some a => (if b then some a else if a then none else some true, if a && b then [true] else [])

private def width := scan unaryStep (fun _ => []) (some false)

private theorem width_eq (k n : ℕ) (bs : Bits) : (width (encodeKG k n bs)).length = n := by
  have done : scan unaryStep (fun _ => []) none bs = [] := by
    induction bs <;> simp_all [scan, unaryStep]
  have next (r : ℕ) : (scan unaryStep (fun _ => []) (some true)
      (List.replicate r true ++ false :: bs)).length = r := by
    induction r <;> simp_all [scan, unaryStep, List.replicate_succ]
  induction k <;> simp_all [width, encodeKG, scan, unaryStep, List.replicate_succ]

private theorem write_star (r : ℕ) : ∃ f : Bits → Bits, IsPolyTime f ∧
    ∀ x : Bits, f x = bitEncode (star r x.length) := by
  have hw : Writes (fun _ i _ => [(r, i + 2)]) := by
    apply writer; intro m i a b _ hi _ _
    exact Outputs.cons (.const r) (hi.add (.const 2)) empty
  obtain ⟨f, hf, he⟩ := write_blocks hw
  let dummy : ℕ × ℕ := (0, 0)
  have hd : IsPolyTime (fun x : Bits => bitEncode (List.replicate x.length dummy)) := by
    convert polyScan (fun (_ : Unit) _ => ((), delimit (bitEncode dummy))) (fun _ => []) () using 1
    funext x
    induction x with
    | nil => rfl
    | cons a x ih => rw [List.length_cons, List.replicate_succ, bitEncode_cons, ih, scan]
  refine ⟨_, (polyPack (polyConst (encodeNat 0)) hd).comp hf, fun x => ?_⟩
  rw [Function.comp_apply, he]
  congr 1
  generalize x.length = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, blocks, List.length_replicate, ih]
    simp [star, List.range_succ]

-- The density converter validates the matrix and supplies the canonical edge list and
-- budget. A budget greater than the number of vertices is invalid for exact-size cover.
/-- Convert a Karp adjacency matrix to an instance of stretch `s + 2`. Malformed matrices
and exact-size cover budgets greater than the vertex count map to the empty string. -/
@[expose] public def convertCover (s : ℕ) (x : List Bool) : List Bool :=
  match decodeKG x with
  | none => []
  | some (k, n, bs) => if bs.length = (pairs n).length then
      if n < k then [] else bitEncode (target s n k (edgesOfBits n bs))
    else []

/-- The conversion of a vertex-cover bit string is polynomial-time for each fixed stretch. -/
public theorem poly_convertCover (s : ℕ) : IsPolyTime (convertCover s) := by
  obtain ⟨a, ha, ea⟩ := write_star 0
  obtain ⟨b, hb, eb⟩ := write_star 1
  obtain ⟨c, hc, ec⟩ := write_blocks (branches s)
  obtain ⟨d, hd, ed⟩ := write_blocks (demands s)
  obtain ⟨f, hf, ef⟩ := write_blocks (detours s)
  let L (x : Bits) := firstFrame (afterFrame (cliqueToDensest x))
  let K (x : Bits) := firstFrame (afterFrame (afterFrame (cliqueToDensest x)))
  let N (x : Bits) := (width x).length
  let arg (x : Bits) := delimit (encodeNat (N x)) ++ L x
  let F (x : Bits) := bitEncode ([(0, 1)] : Edges) ++ b (width x) ++ c (arg x)
  let P (x : Bits) := a (width x) ++ d (arg x)
  let M (x : Bits) := start s (N x) (size (L x))
  let out (x : Bits) := delimit (encodeNat (M x + (s + 1) * size (F x))) ++
    (delimit (P x ++ f (delimit (encodeNat (M x)) ++ F x)) ++
      encodeNat (decodeNat (K x) + (s + 2) * size (F x)))
  have hw : IsPolyTime width := polyScan _ _ _
  have hn : Num N := length_num hw
  have hx := isPolyTime_cliqueToDensest
  have hl : IsPolyTime L := (hx.comp polyAfterFrame).comp polyFirstFrame
  have hk : IsPolyTime K := ((hx.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
  have harg : IsPolyTime arg := polyPack hn hl
  have hF : IsPolyTime F := polyAppend (polyAppend (polyConst _) (hw.comp hb)) (harg.comp hc)
  have hP : IsPolyTime P := polyAppend (hw.comp ha) (harg.comp hd)
  have hm : Num M := polyStart s hn (size_num hl)
  have hsize := size_num hF
  have ho : IsPolyTime out := polyPack (hm.add ((Num.const (s + 1)).mul hsize))
    (polyPack (polyAppend hP ((polyPack hm hF).comp hf))
      ((read_num hk).add ((Num.const (s + 2)).mul hsize)))
  have res := polyIte (hx.comp polyIsEmpty) (polyConst [])
    (polyIte (polyNatLt hn hk) (polyConst []) ho)
  convert res using 1
  funext x
  cases he : decodeKG x with
  | none => simp [convertCover, Function.comp_apply, cliqueToDensest, he]
  | some v =>
    obtain ⟨k, n, bs⟩ := v
    by_cases hl' : bs.length = (pairs n).length
    · let E := edgesOfBits n bs
      have hn' : N x = n := by unfold N; rw [decodeKG_eq_some_iff.mp he, width_eq]
      have ht : cliqueToDensest x = delimit (encodeNat n) ++
          (delimit (bitEncode E) ++ (delimit (encodeNat k) ++ encodeNat (k.choose 2))) := by
        simp only [cliqueToDensest, he, hl', ↓reduceIte]; rfl
      have hne : (cliqueToDensest x).isEmpty = false := by
        rw [ht]; cases encodeNat n <;> rfl
      have hL' : L x = bitEncode E := by simp only [L, ht, firstFrame_delimit, afterFrame_delimit]
      have hK' : K x = encodeNat k := by simp only [K, ht, firstFrame_delimit, afterFrame_delimit]
      have hF' : F x = bitEncode (fixed s n E) := by
        simp only [F, eb, show (width x).length = n from hn', arg, hL', hn', ec, fixed,
          encode_append]
        rfl
      have hP' : P x = bitEncode (optional s n E) := by
        simp only [P, ea, show (width x).length = n from hn', arg, hL', hn', ed, optional,
          encode_append]
      have hM' : M x = start s n E.length := by simp only [M, hn', hL', size_encode]
      simp only [convertCover, he, hl', Function.comp_apply, hne, Bool.false_eq_true, ↓reduceIte,
        hn', hK', decode_encodeNat, decide_eq_true_eq]
      split
      · rfl
      · simp only [out, hM', hF', hP', hK', decode_encodeNat, size_encode, ef, ← encode_append]; rfl
    · simp [convertCover, Function.comp_apply, cliqueToDensest, he, hl']

end MetaMathlibExt.Complexity.NPComplete.MinimumTSpanner.Reduction
