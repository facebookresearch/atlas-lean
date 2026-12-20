/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Logics.Propositional.CNF.Semantics
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.CookLevin.Family
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# Counting SAT is #P-complete

Counting the satisfying assignments of a CNF formula, as a function from bitstrings (decoding
to a unary variable count `n` - a bitstring of length `n` - and a CNF formula whose variables
are below `n`, malformed inputs giving `0`), is `#P`-complete. Assignments are functions `Fin n
→ Bool` counted with `Set.ncard`; the matrix is the canonical `Cslib.Logic.LegacyPL.CNF`.

## References

- [L. G. Valiant, *The Complexity of Enumeration and Reliability Problems*, SIAM Journal on
  Computing 8(3) (1979), 410-421][valiant1979complexity] (not read; unverified), credited for the
  `#P`-completeness of `#SAT`.
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.CountSATSharpPComplete

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

/-- **Counting satisfying assignments of a CNF formula.** The counting function $f$ from
bitstrings to natural numbers is defined as follows. If a bitstring $x$ decodes, under the
canonical bitstring encoding of pairs, to a pair $(s, \varphi)$ of a bitstring $s$ of length $n$
and a CNF formula $\varphi$ every literal of which has variable index less than $n$, then $f(x)$
is the number of assignments $a : \{0, \dots, n - 1\} \to \{\mathrm{true}, \mathrm{false}\}$
such that $\varphi$ is satisfied by the assignment sending each variable $v < n$ to $a(v)$ and
every other variable to false. Otherwise $f(x) = 0$.

The bitstring $s$ serves only to give the number of variables $n$ in unary. -/
public noncomputable def countSatFun (x : List Bool) : ℕ :=
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := List Bool × Cslib.Logic.LegacyPL.CNF) x with
  | some i =>
    if ∀ clause ∈ i.2, ∀ l ∈ clause, l.1 < i.1.length then
      Set.ncard {a : Fin i.1.length → Bool |
        Cslib.Logic.LegacyPL.CNF.Satisfies
          (fun v => if h : v < i.1.length then a ⟨v, h⟩ else false) i.2}
    else 0
  | none => 0

section Proof

open MetaMathlibExt BitstringEncoding Computability Function Turing
open Cslib.Logic.LegacyPL
open Cslib.Complexity.CookLevin.Situation
open Cslib.Complexity.CookLevin.Hardness
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (Bits polyConst polyDecode polyEncode polyFromRaw polySize)

-- Small encoding and polynomial-time combinators.

private theorem polyId : IsPolyTime (fun x : Bits => x) :=
  polyDecode polyEncode

private theorem polyEncodeLen {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime fun s => encodeNat (f s).length := by
  have h := (hf.comp NPComplete.CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame
  have he (w : Bits) : firstFrame (delimit w) = w := by simpa using firstFrame_delimit w []
  simpa [Function.comp_def, he] using h

private theorem polyAddNat {a b : Bits → ℕ}
    (ha : IsPolyTime fun s => encodeNat (a s))
    (hb : IsPolyTime fun s => encodeNat (b s)) :
    IsPolyTime fun s => encodeNat (a s + b s) := by
  simpa [decode_encodeNat] using polyEncodeAdd ha hb

private theorem polyMulNat {a b : Bits → ℕ}
    (ha : IsPolyTime fun s => encodeNat (a s))
    (hb : IsPolyTime fun s => encodeNat (b s)) :
    IsPolyTime fun s => encodeNat (a s * b s) := by
  simpa [decode_encodeNat] using polyEncodeMul ha hb

private theorem polyPolyNat {x : Bits → Bits} (hx : IsPolyTime x) (q : Polynomial ℕ) :
    IsPolyTime fun s => encodeNat (q.eval (x s).length) := by
  have h := polyEncodeLen (hx.comp (polySize q))
  simpa [Function.comp_def, List.length_replicate] using h

private theorem polyListFlatMap {α : Type} (xs : List α) {f : α → Bits → Bits}
    (hf : ∀ a ∈ xs, IsPolyTime (f a)) :
    IsPolyTime fun s => xs.flatMap (fun a => f a s) := by
  induction xs with
  | nil => exact polyConst []
  | cons a xs ih =>
    simpa [List.flatMap_cons] using
      polyAppend (hf a (by simp)) (ih fun b hb => hf b (by simp [hb]))

private theorem bitEncode_list_append {α : Type} [BitstringEncoding α] (l₁ l₂ : List α) :
    bitEncode (l₁ ++ l₂) = bitEncode l₁ ++ bitEncode l₂ := by
  simp only [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_append]

private theorem bitEncode_list_flatMap {α β : Type} [BitstringEncoding β] (l : List α)
    (f : α → List β) :
    bitEncode (l.flatMap f) = l.flatMap fun a => bitEncode (f a) := by
  simp only [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_assoc]

private theorem bitEncode_list_map {α β : Type} [BitstringEncoding β] (l : List α) (f : α → β) :
    bitEncode (l.map f) = l.flatMap fun a => delimit (bitEncode (f a)) := by
  simp only [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_map]

private theorem polyLitConst {v : Bits → ℕ} (hv : IsPolyTime fun s => encodeNat (v s))
    (b : Bool) : IsPolyTime fun s => bitEncode (v s, b) :=
  polyPack hv (polyConst [b])

private theorem polyLitDyn {v : Bits → ℕ} {b : Bits → Bool}
    (hv : IsPolyTime fun s => encodeNat (v s)) (hb : IsPolyTime b) :
    IsPolyTime fun s => bitEncode (v s, b s) := by
  have h := polyPack hv (polyIte hb (polyConst [true]) (polyConst [false]))
  convert h using 2 with s
  cases b s <;> rfl

-- Part 1: `#SAT` lies in `#P`.
-- Uses witnesses of length `|x|` and a polynomial-time verifier `satCheck` built from
-- framed-list scans and checks. On any bitstring `x` decoding under
-- `bitDecode (α := List Bool × CNF)` to `(s, φ)`, `satCheck x w` holds iff every literal index
-- in `φ` is below `|s|`, every witness bit from position `|s|` onward is `false` (so each
-- assignment on `Fin |s|` extends uniquely), and `φ` is satisfied by `w`; malformed inputs are
-- rejected directly by the `bitDecode` guard.

-- One step of dropping `|firstFrame z|` bits from `afterFrame z`.
private def dropStep (z : Bits) : Bits :=
  if (firstFrame z).isEmpty then z
  else delimit (firstFrame z).tail ++ (afterFrame z).tail

private theorem dropStep_poly : IsPolyTime dropStep :=
  polyIte (polyFirstFrame.comp polyIsEmpty) polyId
    (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))

private theorem dropStep_length (z : Bits) : (dropStep z).length ≤ z.length := by
  have h := length_frames z
  unfold dropStep
  split
  · exact le_rfl
  · rename_i hne
    have hpos : 0 < (firstFrame z).length := by
      cases hu : firstFrame z with
      | nil => simp [hu] at hne
      | cons _ _ => simp
    simp only [List.length_append, length_delimit, List.length_tail]
    omega

private theorem dropStep_iter (u w : Bits) (k : ℕ) (hk : u.length ≤ k) :
    dropStep^[k] (delimit u ++ w) = delimit [] ++ w.drop u.length := by
  induction u generalizing w k with
  | nil =>
    have hfix : dropStep (delimit [] ++ w) = delimit [] ++ w := by simp [dropStep]
    rw [Function.iterate_fixed hfix]
    simp
  | cons b u ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [Function.iterate_succ_apply]
      have hs : dropStep (delimit (b :: u) ++ w) = delimit u ++ w.tail := by
        simp [dropStep]
      rw [hs, ih w.tail k (by simpa using hk)]
      cases w <;> simp

private def dropPrefix (u w : Bits) : Bits :=
  let z := delimit u ++ w
  afterFrame (dropStep^[(bitEncode z).length + 1] z)

private theorem dropPrefix_eq (u w : Bits) : dropPrefix u w = w.drop u.length := by
  dsimp only [dropPrefix]
  rw [dropStep_iter]
  · simp
  · rw [length_bitEncode_bits, List.length_append, length_delimit]
    omega

private theorem polyDropPrefix {u w : Bits → Bits} (hu : IsPolyTime u) (hw : IsPolyTime w) :
    IsPolyTime fun s => dropPrefix (u s) (w s) := by
  have hi := dropStep_poly.iterate 0 fun z => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := dropStep_length z
    omega
  exact ((polyPack hu hw).comp hi).comp polyAfterFrame

private def allFalse : Bits → Bool :=
  fun w => (scan (fun q b => (q && !b, [])) (fun q => [q]) true w).headD false

private theorem allFalse_eq (w : Bits) : allFalse w = w.all (!·) := by
  have aux (q : Bool) (w : Bits) :
      scan (fun q b => (q && !b, [])) (fun q => [q]) q w = [q && w.all (!·)] := by
    induction w generalizing q with
    | nil => simp [scan]
    | cons b w ih =>
      simp [scan, ih, Bool.and_assoc]
  simp [allFalse, aux]

private theorem polyAllFalse : IsPolyTime allFalse :=
  polyHead (polyScan _ _ true)

private theorem frameAt_bitEncode_bits (j : Bits) (w : Bits) :
    (frameAt j (bitEncode w)).headD false = w.getD (decodeNat j) false := by
  have hdec : bitDecode (α := List Bool) (bitEncode w) = some w := bitDecode_bitEncode w
  by_cases hj : decodeNat j < w.length
  · have hf := frameAt_decode hdec hj
    have hb := bool_eq_of_decode hf
    rw [hb, List.headD_cons, List.getD_eq_getElem _ _ hj]
  · have hun : undelimitBlocks (bitEncode w) = some (w.map fun b => [b]) := by
      change undelimitBlocks (((w.map fun b => [b]).map delimit).flatten) = _
      exact undelimitBlocks_flatten_delimit (w.map fun b => [b])
    simp only [frameAt, hun, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (show (w.map fun b => [b]).length ≤ decodeNat j by simpa using hj),
      List.getElem?_eq_none (show w.length ≤ decodeNat j by omega)]
    rfl

private def satCheck (x w : Bits) : Bool :=
  let es := firstFrame x
  let eφ := afterFrame x
  let ew := bitEncode w
  (bitDecode (α := List Bool × CNF) x).isSome &&
    allF (fun s c => allF (fun s l => frameLt (firstFrame l) s) s c) es eφ &&
    allFalse (dropPrefix (marks [false] es) w) &&
    allF (fun a c => anyF (fun a l =>
      (frameAt (firstFrame l) a).headD false == (afterFrame l).headD false) a c) ew eφ

private theorem isPolyTime_satCheck : IsPolyTime fun q : Bits × Bits => satCheck q.1 q.2 := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx : IsPolyTime fun z => unframeBits (firstFrame z) := polyFirstFrame.comp hu
  have hw : IsPolyTime fun z => unframeBits (afterFrame z) := polyAfterFrame.comp hu
  have hDec : PolyDecodable (List Bool × CNF) :=
    polyDecodable_prod (polyDecodable_list polyDecodable_bool)
      (polyDecodable_list (polyDecodable_list
        (polyDecodable_prod polyDecodable_nat polyDecodable_bool)))
  have h1 := hDec _ hx
  have hLitBound : IsPolyTime fun z => frameLt (firstFrame (afterFrame z)) (firstFrame z) :=
    polyFrameLt (polyAfterFrame.comp polyFirstFrame) polyFirstFrame
  have hClauseBound : IsPolyTime fun z =>
      allF (fun s l => frameLt (firstFrame l) s) (firstFrame z) (afterFrame z) :=
    polyAllF hLitBound polyFirstFrame polyAfterFrame
  have h2 := polyAllF hClauseBound (hx.comp polyFirstFrame) (hx.comp polyAfterFrame)
  have hMarks : IsPolyTime (marks [false]) := polyBlocks _ _ _
  have h3 := (polyDropPrefix ((hx.comp polyFirstFrame).comp hMarks) hw).comp polyAllFalse
  have hLitSat : IsPolyTime fun z =>
      (frameAt (firstFrame (afterFrame z)) (firstFrame z)).headD false ==
        (afterFrame (afterFrame z)).headD false :=
    IsPolyTime.combine (· == ·)
      (polyHead (polyFrameAt (polyAfterFrame.comp polyFirstFrame) polyFirstFrame))
      (polyHead (polyAfterFrame.comp polyAfterFrame))
  have hClauseSat : IsPolyTime fun z =>
      anyF (fun a l => (frameAt (firstFrame l) a).headD false == (afterFrame l).headD false)
        (firstFrame z) (afterFrame z) :=
    polyAnyF hLitSat polyFirstFrame polyAfterFrame
  have h4 := polyAllF hClauseSat (hw.comp polyEncode) (hx.comp polyAfterFrame)
  have hall := IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and h1 h2) h3) h4
  apply polyFromRaw hall
  rintro ⟨x, w⟩
  change satCheck (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w)))
    (unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w))) = satCheck x w
  simp [unframeBits_encode]

private theorem marks_length_of_decode_list {α : Type} [BitstringEncoding α] {es : Bits}
    {s : List α} (h : bitDecode (α := List α) es = some s) :
    (marks [false] es).length = s.length := by
  change (undelimitBlocks es).bind (List.mapM bitDecode) = some s at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [blocks_decode_sound hb, marks_frames]
  have hlen := length_eq_of_mapM_eq_some bitDecode hm
  simp [hlen]

private theorem satCheck_eq_true_iff {x w : Bits} {s : List Bool} {φ : CNF}
    (hx : bitDecode (α := List Bool × CNF) x = some (s, φ)) :
    satCheck x w = true ↔
      (∀ clause ∈ φ, ∀ l ∈ clause, l.1 < s.length) ∧
      (∀ i, s.length ≤ i → i < w.length → w[i]? = some false) ∧
      φ.Satisfies (fun v => w.getD v false) := by
  obtain ⟨hes, heφ⟩ := decode_pair_fields hx
  have hMarks : (marks [false] (firstFrame x)).length = s.length :=
    marks_length_of_decode_list hes
  have hBound :
      allF (fun es c => allF (fun es l => frameLt (firstFrame l) es) es c)
        (firstFrame x) (afterFrame x) =
      φ.all fun clause => clause.all fun l => decide (l.1 < s.length) := by
    refine allF_decode heφ fun eC clause hC => ?_
    refine allF_decode hC fun eL l hL => ?_
    obtain ⟨hv, _⟩ := decode_pair_fields hL
    have hv' : decodeNat (firstFrame eL) = l.1 := Option.some.inj hv
    rw [frameLt_decode hes, hv']
  have hDrop : allFalse (dropPrefix (marks [false] (firstFrame x)) w) =
      (w.drop s.length).all (!·) := by
    rw [allFalse_eq, dropPrefix_eq, hMarks]
  have hSat :
      allF (fun a c => anyF (fun a l =>
        (frameAt (firstFrame l) a).headD false == (afterFrame l).headD false) a c)
        (bitEncode w) (afterFrame x) =
      φ.all fun clause => clause.any fun l => w.getD l.1 false == l.2 := by
    refine allF_decode heφ fun eC clause hC => ?_
    refine anyF_decode hC fun eL l hL => ?_
    obtain ⟨hv, hb⟩ := decode_pair_fields hL
    have hv' : decodeNat (firstFrame eL) = l.1 := Option.some.inj hv
    have hb' : afterFrame eL = [l.2] := bool_eq_of_decode hb
    rw [frameAt_bitEncode_bits, hv', hb', List.headD_cons]
  simp only [satCheck, hx, Option.isSome_some, Bool.true_and, hBound, hDrop, hSat,
    Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq, beq_iff_eq,
    CNF.satisfies_def, CNFClause.satisfies_def]
  have hPadIff : (∀ b ∈ w.drop s.length, (!b) = true) ↔
      ∀ i, s.length ≤ i → i < w.length → w[i]? = some false := by
    constructor
    · intro h i h1 h2
      have hmem : w[i] ∈ w.drop s.length := by
        rw [List.mem_iff_getElem]
        refine ⟨i - s.length, by simp; omega, ?_⟩
        simp [Nat.add_sub_of_le h1]
      have hbi : w[i] = false := by
        have := h _ hmem
        cases hb : w[i] <;> simp_all
      rw [List.getElem?_eq_getElem h2, hbi]
    · intro h b hb
      rw [List.mem_iff_getElem] at hb
      obtain ⟨j, hj, rfl⟩ := hb
      have hj' : s.length + j < w.length := by simp at hj; omega
      have hw := h (s.length + j) (by omega) hj'
      rw [List.getElem?_eq_getElem hj', Option.some.injEq] at hw
      simp [List.getElem_drop, hw]
  rw [hPadIff]
  tauto

private theorem countSatFun_mem_sharpP : countSatFun ∈ SharpP := by
  refine ⟨Polynomial.X, fun q => satCheck q.1 q.2, isPolyTime_satCheck, fun x => ?_⟩
  rw [Polynomial.eval_X]
  unfold countSatFun
  cases hx : bitDecode (α := List Bool × CNF) x with
  | none =>
    have hempty : {w : Fin x.length → Bool | satCheck x (List.ofFn w) = true} = ∅ := by
      ext w
      simp [satCheck, hx]
    rw [hempty, Set.ncard_empty]
  | some i =>
    rcases i with ⟨s, φ⟩
    dsimp only
    have hs : s.length ≤ x.length := decoded_fst_list_length_le hx
    by_cases hB : ∀ clause ∈ φ, ∀ l ∈ clause, l.1 < s.length
    · rw [ite_eq_left hB]
      let emb : (Fin s.length → Bool) → (Fin x.length → Bool) :=
        fun a i => if h : i.val < s.length then a ⟨i.val, h⟩ else false
      have hemb_inj : Injective emb := by
        intro a b hab
        funext i
        have := congrFun hab ⟨i.val, lt_of_lt_of_le i.isLt hs⟩
        simpa [emb, i.isLt] using this
      let S : Set (Fin s.length → Bool) :=
        {a | φ.Satisfies fun v => if h : v < s.length then a ⟨v, h⟩ else false}
      have himg : {w : Fin x.length → Bool | satCheck x (List.ofFn w) = true} = emb '' S := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_image, S]
        rw [satCheck_eq_true_iff hx]
        constructor
        · rintro ⟨_, hpad, hsat⟩
          refine ⟨fun i => w ⟨i.val, lt_of_lt_of_le i.isLt hs⟩, ?_, ?_⟩
          · intro clause hc
            obtain ⟨l, hl, hlsat⟩ := hsat clause hc
            refine ⟨l, hl, ?_⟩
            have hlt : l.1 < s.length := hB clause hc l hl
            simpa [CNFLiteral.Satisfies, hlt, List.getD_eq_getElem?_getD,
              lt_of_lt_of_le hlt hs] using hlsat
          · funext i
            by_cases hi : i.val < s.length
            · simp [emb, hi]
            · have hi' : s.length ≤ i.val := by omega
              have hwi := hpad i.val hi' (by simp)
              simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at hwi
              simp [emb, hi, hwi]
        · rintro ⟨a, ha, rfl⟩
          refine ⟨hB, ?_, ?_⟩
          · intro j hj1 hj2
            rw [List.length_ofFn] at hj2
            simp [hj2, emb, show ¬ j < s.length by omega]
          · intro clause hc
            obtain ⟨l, hl, hlsat⟩ := ha clause hc
            refine ⟨l, hl, ?_⟩
            have hlt : l.1 < s.length := hB clause hc l hl
            simpa [CNFLiteral.Satisfies, hlt, List.getD_eq_getElem?_getD,
              lt_of_lt_of_le hlt hs, emb] using hlsat
      rw [himg, Set.ncard_image_of_injective _ hemb_inj]
    · rw [ite_eq_right hB]
      have hempty : {w : Fin x.length → Bool | satCheck x (List.ofFn w) = true} = ∅ := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        exact hB ((satCheck_eq_true_iff hx).mp h).1
      rw [hempty, Set.ncard_empty]

-- Part 2: Parsimonious Cook-Levin tableau reduction for `#P`-hardness.
-- Given any `g ∈ SharpP` with polynomial-time verifier machine `V` and witness length `p(|x|)`,
-- `redQuery` emits the canonical encoding `bitEncode (List.replicate V_vars false, ψ)` with
-- every literal index of `ψ` below `V_vars`. The tableau pins every row-0 label and
-- non-certificate cell uniquely, constrains each certificate cell to one of the two witness bit
-- symbols, and uses both polarities of transition and cell-shift clauses so each accepting
-- witness determines a unique satisfying assignment of `ψ`.

section Tableau

variable {fv : Bits × Bits → Bool}
  (V : TM2ComputableInPolyTime Cslib.Complexity.DenseSAT.Verifier.pairEncode
    (fun b : Bool => [b]) fv)
  (p : Polynomial ℕ)

private noncomputable def mPoly : Polynomial ℕ := Polynomial.X + 1 + p

private noncomputable def tPoly : Polynomial ℕ := V.time.comp (mPoly p)

private noncomputable def tailPoly : Polynomial ℕ := (tPoly V p + 1) * Polynomial.C (depth V.tm) + 1

private noncomputable def hPoly : Polynomial ℕ := mPoly p + tailPoly V p

private noncomputable def wPoly : Polynomial ℕ :=
  Polynomial.C (vE V).A0 + Polynomial.C (vE V).KK * (hPoly V p * Polynomial.C (vE V).g)

private noncomputable def vPoly : Polynomial ℕ := (tPoly V p + 1) * wPoly V p

private noncomputable def tabL : Cslib.Complexity.CookLevin.Family.Layout :=
  ⟨(vE V).A0, (vE V).KK, (vE V).g, depth V.tm⟩

private noncomputable def cBit (b : Bool) : ℕ :=
  (vE V).enc V.tm.k₀ (V.inputAlphabet.symm (Sum.inl b))

private noncomputable def cSep : ℕ := (vE V).enc V.tm.k₀ (vsep V)

private noncomputable def cWit (b : Bool) : ℕ := (vE V).enc V.tm.k₀ (vY V b)

private noncomputable def shiftBoundPoly (i k : ℕ) : Polynomial ℕ :=
  mPoly p + tPoly V p * Polynomial.C (depth V.tm) +
    Polynomial.C (depth V.tm - max ((vE V).pl i k) ((vE V).cn i k) + 1)

private noncomputable def ovBasePoly (i k : ℕ) : Polynomial ℕ :=
  mPoly p + tPoly V p * Polynomial.C (depth V.tm) +
    Polynomial.C (depth V.tm - (vE V).cn i k + (vE V).pl i k + 1)

private theorem mPoly_eval (n : ℕ) : (mPoly p).eval n = n + 1 + p.eval n := by
  simp [mPoly]

private theorem tPoly_eval (n : ℕ) :
    (tPoly V p).eval n = V.time.eval (n + 1 + p.eval n) := by
  simp [tPoly, Polynomial.eval_comp, mPoly_eval]

private theorem hPoly_eval (n : ℕ) :
    (hPoly V p).eval n = capH ((mPoly p).eval n) ((tPoly V p).eval n) (depth V.tm) := by
  simp [hPoly, tailPoly, capH, Nat.add_assoc]

private theorem mPoly_add_tailPoly (n : ℕ) :
    (mPoly p).eval n + (tailPoly V p).eval n = (hPoly V p).eval n := by
  simp [hPoly]

private theorem wPoly_eval (n : ℕ) :
    (wPoly V p).eval n = (tabL V).rowW ((hPoly V p).eval n) := by
  simp [wPoly, tabL, Cslib.Complexity.CookLevin.Family.Layout.rowW]

private theorem vPoly_eval (n : ℕ) :
    (vPoly V p).eval n = (tabL V).numVars ((tPoly V p).eval n) ((hPoly V p).eval n) := by
  simp [vPoly, Cslib.Complexity.CookLevin.Family.Layout.numVars, wPoly_eval]

private theorem shiftBoundPoly_eval (i k n : ℕ) :
    (shiftBoundPoly V p i k).eval n =
      (hPoly V p).eval n - max ((vE V).pl i k) ((vE V).cn i k) := by
  have hpl := (vE V).pl_le i k
  have hcn := (vE V).cn_le i k
  simp only [shiftBoundPoly, hPoly, tailPoly, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_one]
  rw [Nat.add_one_mul]
  omega

private theorem ovBasePoly_eval (i k n : ℕ) :
    (ovBasePoly V p i k).eval n = (hPoly V p).eval n - (vE V).cn i k + (vE V).pl i k := by
  have hcn := (vE V).cn_le i k
  simp only [ovBasePoly, hPoly, tailPoly, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_one]
  rw [Nat.add_one_mul]
  omega

private theorem depth_le_hPoly (n : ℕ) : depth V.tm ≤ (hPoly V p).eval n := by
  rw [hPoly_eval]
  exact depth_le_capH V.tm ((mPoly p).eval n) ((tPoly V p).eval n)

private theorem mPoly_lt_hPoly (n : ℕ) : (mPoly p).eval n < (hPoly V p).eval n := by
  rw [hPoly_eval]
  unfold capH
  omega

private theorem hPoly_pos (n : ℕ) : 0 < (hPoly V p).eval n :=
  lt_of_le_of_lt (Nat.zero_le _) (mPoly_lt_hPoly V p n)

private theorem rowW_pos (H : ℕ) : 0 < (tabL V).rowW H := by
  have hA := (vE V).A0_pos
  unfold Cslib.Complexity.CookLevin.Family.Layout.rowW tabL
  dsimp only
  omega

private theorem enc_k₀_inj {a b : V.tm.Γ V.tm.k₀}
    (h : (vE V).enc V.tm.k₀ a = (vE V).enc V.tm.k₀ b) : a = b := by
  obtain ⟨i, hi⟩ := (vE V).input_mem a
  obtain ⟨j, hj⟩ := (vE V).input_mem b
  rw [← hi, ← hj, (vE V).enc_dec, (vE V).enc_dec] at h
  have hij : i = j := Fin.ext (by omega)
  rw [← hi, ← hj, hij]

private theorem cWit_ne : cWit V false ≠ cWit V true := by
  intro h
  have h1 := enc_k₀_inj V h
  unfold vY at h1
  have h2 := V.inputAlphabet.symm.injective h1
  simp at h2

private theorem cWit_lt (b : Bool) : cWit V b < (vE V).g :=
  (vE V).enc_lt V.tm.k₀ (vY V b) ((vE V).input_mem (vY V b))

private theorem enc_vacc_lt : (vE V).enc V.tm.k₁ (vacc V) < (vE V).g :=
  (vE V).enc_lt V.tm.k₁ (vacc V) (encX_acc V.tm (vacc V))

private theorem xIdx_lt {T H t u : ℕ} (ht : t ≤ T) (hu : u < (vE V).A0) :
    (tabL V).xIdx H t u < (tabL V).numVars T H := by
  refine lt_numVars ht ?_
  unfold Cslib.Complexity.CookLevin.Family.Layout.xIdx Cslib.Complexity.CookLevin.Family.Layout.rowW
    tabL
  dsimp only
  rw [Nat.succ_mul]
  omega

private theorem cIdx_lt {T H t k j sym : ℕ} (ht : t ≤ T) (hk : k < (vE V).KK) (hj : j < H)
    (hs : sym < (vE V).g) : (tabL V).cIdx H t k j sym < (tabL V).numVars T H :=
  lt_numVars ht (Cslib.Complexity.CookLevin.Family.cIdx_lt_next_row (L := tabL V) hk hj hs)

-- Explicit clauses of the parsimonious tableau.

private noncomputable def initLabelClauses (H : ℕ) : CNF :=
  (List.range (vE V).A0).map fun u =>
    [((tabL V).xIdx H 0 u, decide (u = (vE V).lc (some V.tm.main, V.tm.initialState)))]

private noncomputable def initOtherClauses (H : ℕ) : CNF :=
  ((List.range (vE V).KK).filter (· ≠ (vE V).kc V.tm.k₀)).flatMap fun k =>
    (List.range H).flatMap fun j =>
      (List.range (vE V).g).map fun s => [((tabL V).cIdx H 0 k j s, decide (s = 0))]

private noncomputable def initInputClauses (H : ℕ) (x : Bits) : CNF :=
  (List.range x.length).flatMap fun j =>
    (List.range (vE V).g).map fun s =>
      [((tabL V).cIdx H 0 ((vE V).kc V.tm.k₀) j s, decide (s = cBit V (x.getD j false)))]

private noncomputable def initSepClauses (H n : ℕ) : CNF :=
  (List.range (vE V).g).map fun s =>
    [((tabL V).cIdx H 0 ((vE V).kc V.tm.k₀) n s, decide (s = cSep V))]

private noncomputable def initCertClauses (H n L : ℕ) : CNF :=
  (List.range L).flatMap fun r =>
    (((List.range (vE V).g).filter fun s => s ≠ cWit V false ∧ s ≠ cWit V true).map fun s =>
      [((tabL V).cIdx H 0 ((vE V).kc V.tm.k₀) (n + 1 + r) s, false)]) ++
    [[((tabL V).cIdx H 0 ((vE V).kc V.tm.k₀) (n + 1 + r) (cWit V false), true),
      ((tabL V).cIdx H 0 ((vE V).kc V.tm.k₀) (n + 1 + r) (cWit V true), true)],
     [((tabL V).cIdx H 0 ((vE V).kc V.tm.k₀) (n + 1 + r) (cWit V false), false),
      ((tabL V).cIdx H 0 ((vE V).kc V.tm.k₀) (n + 1 + r) (cWit V true), false)]]

private noncomputable def initTailClauses (H m len : ℕ) : CNF :=
  (List.range len).flatMap fun q =>
    (List.range (vE V).g).map fun s =>
      [((tabL V).cIdx H 0 ((vE V).kc V.tm.k₀) (m + q) s, decide (s = 0))]

private noncomputable def sitPremise (H t i : ℕ) : CNFClause :=
  ((tabL V).xIdx H t ((vE V).la i), false) ::
    (List.range (vE V).KK).flatMap fun k =>
      (List.range (depth V.tm)).map fun j =>
        ((tabL V).cIdx H t k j ((vE V).wa i k j), false)

private noncomputable def transLabelClauses (H t i : ℕ) : CNF :=
  (List.range (vE V).A0).map fun u =>
    sitPremise V H t i ++ [((tabL V).xIdx H (t + 1) u, decide (u = (vE V).na i))]

private noncomputable def pushedClauses (H t i k : ℕ) : CNF :=
  (List.range ((vE V).pl i k)).flatMap fun j =>
    (List.range (vE V).g).map fun s =>
      sitPremise V H t i ++ [((tabL V).cIdx H (t + 1) k j s, decide (s = (vE V).pu i k j))]

private noncomputable def shiftClauses (n t i k : ℕ) : CNF :=
  let H := (hPoly V p).eval n
  (List.range ((shiftBoundPoly V p i k).eval n)).flatMap fun u =>
    (List.range (vE V).g).flatMap fun s =>
      [sitPremise V H t i ++
          [((tabL V).cIdx H t k (u + (vE V).cn i k) s, false),
           ((tabL V).cIdx H (t + 1) k (u + (vE V).pl i k) s, true)],
       sitPremise V H t i ++
          [((tabL V).cIdx H t k (u + (vE V).cn i k) s, true),
           ((tabL V).cIdx H (t + 1) k (u + (vE V).pl i k) s, false)]]

private noncomputable def overflowClauses (n t i k : ℕ) : CNF :=
  let H := (hPoly V p).eval n
  (List.range ((vE V).cn i k - (vE V).pl i k)).flatMap fun r =>
    (List.range (vE V).g).map fun s =>
      sitPremise V H t i ++
        [((tabL V).cIdx H (t + 1) k ((ovBasePoly V p i k).eval n + r) s, decide (s = 0))]

private noncomputable def transClauses (n : ℕ) : CNF :=
  let H := (hPoly V p).eval n
  let T := (tPoly V p).eval n
  (List.range T).flatMap fun t =>
    (List.range (vE V).N).flatMap fun i =>
      transLabelClauses V H t i ++
        (List.range (vE V).KK).flatMap fun k =>
          pushedClauses V H t i k ++ shiftClauses V p n t i k ++ overflowClauses V p n t i k

private noncomputable def acceptClauses (H T : ℕ) : CNF :=
  [[((tabL V).xIdx H T (vE V).acode, true)],
   [((tabL V).cIdx H T ((vE V).kc V.tm.k₁) 0 ((vE V).enc V.tm.k₁ (vacc V)), true)]]

private noncomputable def tableauCNF (x : Bits) : CNF :=
  let n := x.length
  let H := (hPoly V p).eval n
  let T := (tPoly V p).eval n
  initLabelClauses V H ++
    initOtherClauses V H ++
    initInputClauses V H x ++
    initSepClauses V H n ++
    initCertClauses V H n (p.eval n) ++
    initTailClauses V H ((mPoly p).eval n) ((tailPoly V p).eval n) ++
    transClauses V p n ++
    acceptClauses V H T

-- Variable index bounds for `tableauCNF`.

private theorem sitPremise_lt {T H t i : ℕ} (ht : t ≤ T) (hdH : depth V.tm ≤ H)
    {l : ℕ × Bool} (hl : l ∈ sitPremise V H t i) : l.1 < (tabL V).numVars T H := by
  simp only [sitPremise, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_range] at hl
  rcases hl with rfl | ⟨k, hk, j, hj, rfl⟩
  · exact xIdx_lt V ht ((vE V).la_lt i)
  · exact cIdx_lt V ht hk (lt_of_lt_of_le hj hdH) ((vE V).wa_lt i k j)

private theorem tableauCNF_vars_lt (x : Bits) :
    ∀ clause ∈ tableauCNF V p x, ∀ l ∈ clause, l.1 < (vPoly V p).eval x.length := by
  rw [vPoly_eval]
  have hdH := depth_le_hPoly V p x.length
  have hmH := mPoly_lt_hPoly V p x.length
  have hH_pos := hPoly_pos V p x.length
  have hm_eq := mPoly_eval p x.length
  have hmt := mPoly_add_tailPoly V p x.length
  intro clause hclause l hl
  simp only [tableauCNF, List.mem_append] at hclause
  rcases hclause with ((((((h | h) | h) | h) | h) | h) | h) | h
  · simp only [initLabelClauses, List.mem_map, List.mem_range] at h
    obtain ⟨u, hu, rfl⟩ := h
    simp only [List.mem_singleton] at hl
    subst hl
    exact xIdx_lt V (Nat.zero_le _) hu
  · simp only [initOtherClauses, List.mem_flatMap, List.mem_filter, List.mem_range,
      List.mem_map] at h
    obtain ⟨k, ⟨hk, _⟩, j, hj, s, hs, rfl⟩ := h
    simp only [List.mem_singleton] at hl
    subst hl
    exact cIdx_lt V (Nat.zero_le _) hk hj hs
  · simp only [initInputClauses, List.mem_flatMap, List.mem_range, List.mem_map] at h
    obtain ⟨j, hj, s, hs, rfl⟩ := h
    simp only [List.mem_singleton] at hl
    subst hl
    exact cIdx_lt V (Nat.zero_le _) ((vE V).kc_lt V.tm.k₀) (by omega) hs
  · simp only [initSepClauses, List.mem_map, List.mem_range] at h
    obtain ⟨s, hs, rfl⟩ := h
    simp only [List.mem_singleton] at hl
    subst hl
    exact cIdx_lt V (Nat.zero_le _) ((vE V).kc_lt V.tm.k₀) (by omega) hs
  · simp only [initCertClauses, List.mem_flatMap, List.mem_range, List.mem_append, List.mem_map,
      List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨r, hr, h | h | h⟩ := h
    · obtain ⟨s, ⟨hs, _⟩, rfl⟩ := h
      simp only [List.mem_singleton] at hl
      subst hl
      exact cIdx_lt V (Nat.zero_le _) ((vE V).kc_lt V.tm.k₀) (by omega) hs
    · subst h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact cIdx_lt V (Nat.zero_le _) ((vE V).kc_lt V.tm.k₀) (by omega) (cWit_lt V false)
      · exact cIdx_lt V (Nat.zero_le _) ((vE V).kc_lt V.tm.k₀) (by omega) (cWit_lt V true)
    · subst h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact cIdx_lt V (Nat.zero_le _) ((vE V).kc_lt V.tm.k₀) (by omega) (cWit_lt V false)
      · exact cIdx_lt V (Nat.zero_le _) ((vE V).kc_lt V.tm.k₀) (by omega) (cWit_lt V true)
  · simp only [initTailClauses, List.mem_flatMap, List.mem_range, List.mem_map] at h
    obtain ⟨q, hq, s, hs, rfl⟩ := h
    simp only [List.mem_singleton] at hl
    subst hl
    exact cIdx_lt V (Nat.zero_le _) ((vE V).kc_lt V.tm.k₀) (by omega) hs
  · simp only [transClauses, List.mem_flatMap, List.mem_range, List.mem_append] at h
    obtain ⟨t, ht, i, hi, h | ⟨k, hk, (h | h) | h⟩⟩ := h
    · simp only [transLabelClauses, List.mem_map, List.mem_range] at h
      obtain ⟨u, hu, rfl⟩ := h
      simp only [List.mem_append, List.mem_singleton] at hl
      rcases hl with hl | rfl
      · exact sitPremise_lt V (by omega) hdH hl
      · exact xIdx_lt V (by omega) hu
    · simp only [pushedClauses, List.mem_flatMap, List.mem_range, List.mem_map] at h
      obtain ⟨j, hj, s, hs, rfl⟩ := h
      simp only [List.mem_append, List.mem_singleton] at hl
      rcases hl with hl | rfl
      · exact sitPremise_lt V (by omega) hdH hl
      · have hpl := (vE V).pl_le i k
        exact cIdx_lt V (by omega) hk (by omega) hs
    · simp only [shiftClauses, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false] at h
      obtain ⟨u, hu, s, hs, h | h⟩ := h
      · subst h
        have hsb := shiftBoundPoly_eval V p i k x.length
        have hpl := (vE V).pl_le i k
        have hcn := (vE V).cn_le i k
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with hl | rfl | rfl
        · exact sitPremise_lt V (by omega) hdH hl
        · exact cIdx_lt V (by omega) hk (by omega) hs
        · exact cIdx_lt V (by omega) hk (by omega) hs
      · subst h
        have hsb := shiftBoundPoly_eval V p i k x.length
        have hpl := (vE V).pl_le i k
        have hcn := (vE V).cn_le i k
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with hl | rfl | rfl
        · exact sitPremise_lt V (by omega) hdH hl
        · exact cIdx_lt V (by omega) hk (by omega) hs
        · exact cIdx_lt V (by omega) hk (by omega) hs
    · simp only [overflowClauses, List.mem_flatMap, List.mem_range, List.mem_map] at h
      obtain ⟨r, hr, s, hs, rfl⟩ := h
      have hov := ovBasePoly_eval V p i k x.length
      have hcn := (vE V).cn_le i k
      simp only [List.mem_append, List.mem_singleton] at hl
      rcases hl with hl | rfl
      · exact sitPremise_lt V (by omega) hdH hl
      · exact cIdx_lt V (by omega) hk (by omega) hs
  · simp only [acceptClauses, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · simp only [List.mem_singleton] at hl
      subst hl
      exact xIdx_lt V le_rfl ((vE V).lc_lt _)
    · simp only [List.mem_singleton] at hl
      subst hl
      exact cIdx_lt V le_rfl ((vE V).kc_lt V.tm.k₁) hH_pos (enc_vacc_lt V)

-- Exact witness-to-assignment bijection.

private noncomputable def inputWord (x : Bits) (w : Fin (p.eval x.length) → Bool) :
    List (V.tm.Γ V.tm.k₀) :=
  (x.map (veqv.invFun)).map (vι V) ++ [vsep V] ++ (List.ofFn w).map (vY V)

private theorem inputWord_length (x : Bits) (w : Fin (p.eval x.length) → Bool) :
    (inputWord V p x w).length = (mPoly p).eval x.length := by
  simp only [inputWord, List.length_append, List.length_map, List.length_singleton,
    List.length_ofFn, mPoly_eval]

private theorem inputWord_getElem? (x : Bits) (w : Fin (p.eval x.length) → Bool) (j : ℕ) :
    (inputWord V p x w)[j]? =
      if j < x.length then some (V.inputAlphabet.symm (Sum.inl (x.getD j false)))
      else if j = x.length then some (vsep V)
      else if h2 : j - (x.length + 1) < p.eval x.length then
        some (vY V (w ⟨j - (x.length + 1), h2⟩))
      else none := by
  have hxmap : (x.map veqv.invFun).map (vι V) =
      x.map fun b => V.inputAlphabet.symm (Sum.inl b) := by
    rw [List.map_map]
    refine List.map_congr_left fun b _ => ?_
    change V.inputAlphabet.symm (Sum.inl (veqv (veqv.symm b))) = _
    rw [Equiv.apply_symm_apply]
  unfold inputWord
  rw [hxmap]
  by_cases h1 : j < x.length
  · rw [ite_eq_left h1, List.getElem?_append_left (by simp; omega),
      List.getElem?_append_left (by simp [h1]), List.getElem?_map,
      List.getElem?_eq_getElem h1, List.getD_eq_getElem _ _ h1]
    rfl
  · rw [ite_eq_right h1]
    by_cases hsep : j = x.length
    · subst hsep
      rw [ite_eq_left rfl, List.getElem?_append_left (by simp),
        List.getElem?_append_right (by simp)]
      simp
    · rw [ite_eq_right hsep, List.getElem?_append_right (by simp; omega)]
      simp only [List.length_append, List.length_map, List.length_singleton]
      by_cases h2 : j - (x.length + 1) < p.eval x.length
      · rw [dite_eq_left h2, List.getElem?_map, List.getElem?_ofFn, dite_eq_left h2]
        rfl
      · rw [dite_eq_right h2, List.getElem?_map, List.getElem?_ofFn, dite_eq_right h2]
        rfl

private noncomputable def asgOf (x : Bits) (w : Fin (p.eval x.length) → Bool)
    (v : Fin ((vPoly V p).eval x.length)) : Bool :=
  let H := (hPoly V p).eval x.length
  let W := (tabL V).rowW H
  let t := v.val / W
  let r := v.val % W
  if r < (vE V).A0 then
    decide (r = (vE V).code (runI V.tm (initList V.tm (inputWord V p x w)) t))
  else
    let q := r - (vE V).A0
    let kj := q / (vE V).g
    let sym := q % (vE V).g
    let k := kj / H
    let j := kj % H
    decide (sym = (vE V).cell (runI V.tm (initList V.tm (inputWord V p x w)) t) k j)

private noncomputable def extAsg {n : ℕ} (a : Fin n → Bool) : ℕ → Bool :=
  fun v => if h : v < n then a ⟨v, h⟩ else false

private theorem extAsg_asgOf_xVar (x : Bits) (w : Fin (p.eval x.length) → Bool)
    {t u : ℕ} (ht : t ≤ (tPoly V p).eval x.length) (hu : u < (vE V).A0) :
    extAsg (asgOf V p x w) ((tabL V).xIdx ((hPoly V p).eval x.length) t u) =
      decide (u = (vE V).code (runI V.tm (initList V.tm (inputWord V p x w)) t)) := by
  have hlt : (tabL V).xIdx ((hPoly V p).eval x.length) t u < (vPoly V p).eval x.length := by
    rw [vPoly_eval]; exact xIdx_lt V ht hu
  have hW : u < (tabL V).rowW ((hPoly V p).eval x.length) := by
    unfold Cslib.Complexity.CookLevin.Family.Layout.rowW tabL; dsimp only; omega
  have hWpos : 0 < (tabL V).rowW ((hPoly V p).eval x.length) := rowW_pos V _
  have hdiv : (t * (tabL V).rowW ((hPoly V p).eval x.length) + u) /
      (tabL V).rowW ((hPoly V p).eval x.length) = t := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hWpos, Nat.div_eq_of_lt hW, Nat.zero_add]
  have hmod : (t * (tabL V).rowW ((hPoly V p).eval x.length) + u) %
      (tabL V).rowW ((hPoly V p).eval x.length) = u := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hW]
  rw [extAsg, dite_eq_left hlt]
  simp only [asgOf, Cslib.Complexity.CookLevin.Family.Layout.xIdx, hdiv, hmod, hu, ↓reduceIte]

private theorem extAsg_asgOf_cVar (x : Bits) (w : Fin (p.eval x.length) → Bool)
    {t k j sym : ℕ} (ht : t ≤ (tPoly V p).eval x.length) (hk : k < (vE V).KK)
    (hj : j < (hPoly V p).eval x.length) (hs : sym < (vE V).g) :
    extAsg (asgOf V p x w) ((tabL V).cIdx ((hPoly V p).eval x.length) t k j sym) =
      decide (sym = (vE V).cell (runI V.tm (initList V.tm (inputWord V p x w)) t) k j) := by
  let H := (hPoly V p).eval x.length
  let W := (tabL V).rowW H
  have hlt : (tabL V).cIdx H t k j sym < (vPoly V p).eval x.length := by
    rw [vPoly_eval]; exact cIdx_lt V ht hk hj hs
  have hoff : (vE V).A0 + (k * H + j) * (vE V).g + sym < W := by
    rw [Nat.add_assoc]
    exact Cslib.Complexity.CookLevin.Situation.cell_off_lt (L := tabL V) hk hj hs
  have hWpos : 0 < W := rowW_pos V H
  have hgpos : 0 < (vE V).g := (vE V).g_pos
  have hHpos : 0 < H := by omega
  have hsplit :
      (tabL V).cIdx H t k j sym = t * W + ((vE V).A0 + (k * H + j) * (vE V).g + sym) := by
    unfold Cslib.Complexity.CookLevin.Family.Layout.cIdx
    change t * W + (vE V).A0 + (k * H + j) * (vE V).g + sym = _
    ring
  have hdiv : (tabL V).cIdx H t k j sym / W = t := by
    rw [hsplit, Nat.add_comm, Nat.add_mul_div_right _ _ hWpos, Nat.div_eq_of_lt hoff, Nat.zero_add]
  have hmod : (tabL V).cIdx H t k j sym % W = (vE V).A0 + (k * H + j) * (vE V).g + sym := by
    rw [hsplit, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hoff]
  have hnotA : ¬ (vE V).A0 + (k * H + j) * (vE V).g + sym < (vE V).A0 := by omega
  have hsub : (vE V).A0 + (k * H + j) * (vE V).g + sym - (vE V).A0 =
      (k * H + j) * (vE V).g + sym := by omega
  have hdivg : ((k * H + j) * (vE V).g + sym) / (vE V).g = k * H + j := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hgpos, Nat.div_eq_of_lt hs, Nat.zero_add]
  have hmodg : ((k * H + j) * (vE V).g + sym) % (vE V).g = sym := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
  have hdivH : (k * H + j) / H = k := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hHpos, Nat.div_eq_of_lt hj, Nat.zero_add]
  have hmodH : (k * H + j) % H = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  rw [extAsg, dite_eq_left hlt]
  change (if (tabL V).cIdx H t k j sym % W < (vE V).A0 then _ else _) = _
  rw [hdiv, hmod, ite_eq_right hnotA, hsub]
  dsimp only
  change decide (((k * H + j) * (vE V).g + sym) % (vE V).g =
    (vE V).cell (runI V.tm (initList V.tm (inputWord V p x w)) t)
      ((((k * H + j) * (vE V).g + sym) / (vE V).g) / H)
      ((((k * H + j) * (vE V).g + sym) / (vE V).g) % H)) = _
  rw [hdivg, hmodg, hdivH, hmodH]

private theorem asgOf_injective (x : Bits) : Injective (asgOf V p x) := by
  intro w₁ w₂ h
  funext r
  have hmH := mPoly_lt_hPoly V p x.length
  have hm_eq := mPoly_eval p x.length
  have hj : x.length + 1 + r.val < (hPoly V p).eval x.length := by omega
  have hlt : (tabL V).cIdx ((hPoly V p).eval x.length) 0 ((vE V).kc V.tm.k₀)
      (x.length + 1 + r.val) (cWit V true) < (vPoly V p).eval x.length := by
    rw [vPoly_eval]
    exact cIdx_lt V (Nat.zero_le _) ((vE V).kc_lt V.tm.k₀) hj (cWit_lt V true)
  have heq : extAsg (asgOf V p x w₁)
      ((tabL V).cIdx ((hPoly V p).eval x.length) 0 ((vE V).kc V.tm.k₀)
        (x.length + 1 + r.val) (cWit V true)) =
    extAsg (asgOf V p x w₂)
      ((tabL V).cIdx ((hPoly V p).eval x.length) 0 ((vE V).kc V.tm.k₀)
        (x.length + 1 + r.val) (cWit V true)) := by
    simp [extAsg, hlt, h]
  rw [extAsg_asgOf_cVar V p x w₁ (Nat.zero_le _) ((vE V).kc_lt V.tm.k₀) hj (cWit_lt V true),
    extAsg_asgOf_cVar V p x w₂ (Nat.zero_le _) ((vE V).kc_lt V.tm.k₀) hj (cWit_lt V true)] at heq
  have eval_cell (w : Fin (p.eval x.length) → Bool) :
      (vE V).cell (runI V.tm (initList V.tm (inputWord V p x w)) 0)
        ((vE V).kc V.tm.k₀) (x.length + 1 + r.val) = cWit V (w r) := by
    simp only [runI, Enc.cell_kc, Enc.initList_k₀, inputWord_getElem?]
    have hnot1 : ¬ x.length + 1 + r.val < x.length := by omega
    have hnot2 : x.length + 1 + r.val ≠ x.length := by omega
    have hsub : x.length + 1 + r.val - (x.length + 1) = r.val := by omega
    have hlt2 : x.length + 1 + r.val - (x.length + 1) < p.eval x.length := by omega
    rw [ite_eq_right hnot1, ite_eq_right hnot2, dite_eq_left hlt2]
    have hfin : (⟨x.length + 1 + r.val - (x.length + 1), hlt2⟩ : Fin (p.eval x.length)) = r :=
      Fin.ext hsub
    rw [hfin]
    rfl
  rw [eval_cell w₁, eval_cell w₂] at heq
  have hiff : cWit V true = cWit V (w₁ r) ↔ cWit V true = cWit V (w₂ r) :=
    decide_eq_decide.mp heq
  cases hw1 : w₁ r <;> cases hw2 : w₂ r
  · rfl
  · rw [hw1, hw2] at hiff
    exact (cWit_ne V (hiff.2 rfl).symm).elim
  · rw [hw1, hw2] at hiff
    exact (cWit_ne V (hiff.1 rfl).symm).elim
  · rfl

private theorem row0_cell_of_inputWord (x : Bits) (w : Fin (p.eval x.length) → Bool)
    {k j : ℕ} (hk : k < (vE V).KK) :
    (vE V).cell (initList V.tm (inputWord V p x w)) k j =
      if k = (vE V).kc V.tm.k₀ then
        if j < x.length then cBit V (x.getD j false)
        else if j = x.length then cSep V
        else if h2 : j - (x.length + 1) < p.eval x.length then
          cWit V (w ⟨j - (x.length + 1), h2⟩)
        else 0
      else 0 := by
  by_cases hkk : k = (vE V).kc V.tm.k₀
  · subst hkk
    rw [ite_eq_left rfl, Enc.cell_kc, Enc.initList_k₀, inputWord_getElem?]
    split_ifs <;> rfl
  · rw [ite_eq_right hkk]
    have hne : (vE V).kd k ≠ V.tm.k₀ := fun h => by
      have := (vE V).kc_kd k hk
      rw [h] at this
      exact hkk this.symm
    unfold Enc.cell
    rw [Enc.initList_ne _ _ hne]
    rfl

private theorem asgOf_satisfies (x : Bits) (w : Fin (p.eval x.length) → Bool)
    (hacc : fv (x, List.ofFn w) = true) :
    (tableauCNF V p x).Satisfies (extAsg (asgOf V p x w)) := by
  have hH_eq := hPoly_eval V p x.length
  have hdH := depth_le_hPoly V p x.length
  have hmH := mPoly_lt_hPoly V p x.length
  have hH_pos := hPoly_pos V p x.length
  have hm_eq := mPoly_eval p x.length
  have hmt := mPoly_add_tailPoly V p x.length
  have hlen : (inputWord V p x w).length ≤ (mPoly p).eval x.length :=
    le_of_eq (inputWord_length V p x w)
  have hSitFalse (t i : ℕ) (ht : t < (tPoly V p).eval x.length) (hi : i < (vE V).N)
      (hne : i ≠ (vE V).sitIdx (runI V.tm (initList V.tm (inputWord V p x w)) t)) :
      (sitPremise V ((hPoly V p).eval x.length) t i).Satisfies (extAsg (asgOf V p x w)) := by
    let c := runI V.tm (initList V.tm (inputWord V p x w)) t
    by_cases hla : (vE V).la i = (vE V).code c
    · have : ∃ k < (vE V).KK, ∃ j < depth V.tm, (vE V).wa i k j ≠ (vE V).cell c k j := by
        by_contra hno
        push Not at hno
        exact hne ((vE V).sit_inj c ((vE V).run_good (inputWord V p x w) t) hi hla hno)
      obtain ⟨k, hk, j, hj, hwa⟩ := this
      refine ⟨((tabL V).cIdx ((hPoly V p).eval x.length) t k j ((vE V).wa i k j), false), ?_, ?_⟩
      · simp only [sitPremise, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_range]
        exact Or.inr ⟨k, hk, j, hj, rfl⟩
      · simp only [CNFLiteral.Satisfies]
        rw [extAsg_asgOf_cVar V p x w (by omega) hk (lt_of_lt_of_le hj hdH) ((vE V).wa_lt i k j)]
        simpa [c] using hwa
    · refine ⟨((tabL V).xIdx ((hPoly V p).eval x.length) t ((vE V).la i), false),
        List.mem_cons_self, ?_⟩
      simp only [CNFLiteral.Satisfies]
      rw [extAsg_asgOf_xVar V p x w (by omega) ((vE V).la_lt i)]
      simpa [c] using hla
  intro clause hclause
  simp only [tableauCNF, List.mem_append] at hclause
  rcases hclause with ((((((h | h) | h) | h) | h) | h) | h) | h
  · -- initLabelClauses
    simp only [initLabelClauses, List.mem_map, List.mem_range] at h
    obtain ⟨u, hu, rfl⟩ := h
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    simp only [CNFLiteral.Satisfies]
    rw [extAsg_asgOf_xVar V p x w (Nat.zero_le _) hu]
    rfl
  · -- initOtherClauses
    simp only [initOtherClauses, List.mem_flatMap, List.mem_filter, List.mem_range,
      List.mem_map] at h
    obtain ⟨k, ⟨hk, hne⟩, j, hj, s, hs, rfl⟩ := h
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    simp only [CNFLiteral.Satisfies]
    rw [extAsg_asgOf_cVar V p x w (Nat.zero_le _) hk hj hs]
    have hne' : k ≠ (vE V).kc V.tm.k₀ := by simpa using hne
    simp [runI, row0_cell_of_inputWord V p x w hk, hne']
  · -- initInputClauses
    simp only [initInputClauses, List.mem_flatMap, List.mem_range, List.mem_map] at h
    obtain ⟨j, hj, s, hs, rfl⟩ := h
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    simp only [CNFLiteral.Satisfies]
    rw [extAsg_asgOf_cVar V p x w (Nat.zero_le _) ((vE V).kc_lt V.tm.k₀) (by omega) hs]
    simp [runI, row0_cell_of_inputWord V p x w ((vE V).kc_lt V.tm.k₀), hj]
  · -- initSepClauses
    simp only [initSepClauses, List.mem_map, List.mem_range] at h
    obtain ⟨s, hs, rfl⟩ := h
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    simp only [CNFLiteral.Satisfies]
    rw [extAsg_asgOf_cVar V p x w (Nat.zero_le _) ((vE V).kc_lt V.tm.k₀) (by omega) hs]
    simp [runI, row0_cell_of_inputWord V p x w ((vE V).kc_lt V.tm.k₀)]
  · -- initCertClauses
    simp only [initCertClauses, List.mem_flatMap, List.mem_range, List.mem_append, List.mem_map,
      List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨r, hr, h | h | h⟩ := h
    · obtain ⟨s, ⟨hs, hns⟩, rfl⟩ := h
      refine ⟨_, List.mem_singleton_self _, ?_⟩
      simp only [CNFLiteral.Satisfies]
      rw [extAsg_asgOf_cVar V p x w (Nat.zero_le _) ((vE V).kc_lt V.tm.k₀) (by omega) hs]
      have hcell : (vE V).cell (runI V.tm (initList V.tm (inputWord V p x w)) 0)
          ((vE V).kc V.tm.k₀) (x.length + 1 + r) = cWit V (w ⟨r, hr⟩) := by
        simp [runI, row0_cell_of_inputWord V p x w ((vE V).kc_lt V.tm.k₀),
          show ¬ x.length + 1 + r < x.length by omega, show x.length + 1 + r ≠ x.length by omega,
          show x.length + 1 + r - (x.length + 1) = r by omega, hr]
      rw [hcell]
      cases hw : w ⟨r, hr⟩ <;> simp_all
    · subst h
      have hcell : (vE V).cell (runI V.tm (initList V.tm (inputWord V p x w)) 0)
          ((vE V).kc V.tm.k₀) (x.length + 1 + r) = cWit V (w ⟨r, hr⟩) := by
        simp [runI, row0_cell_of_inputWord V p x w ((vE V).kc_lt V.tm.k₀),
          show ¬ x.length + 1 + r < x.length by omega, show x.length + 1 + r ≠ x.length by omega,
          show x.length + 1 + r - (x.length + 1) = r by omega, hr]
      cases hw : w ⟨r, hr⟩
      · refine ⟨_, List.mem_cons_self, ?_⟩
        simp only [CNFLiteral.Satisfies]
        rw [extAsg_asgOf_cVar V p x w (Nat.zero_le _) ((vE V).kc_lt V.tm.k₀) (by omega)
          (cWit_lt V false), hcell, hw]
        simp
      · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
        simp only [CNFLiteral.Satisfies]
        rw [extAsg_asgOf_cVar V p x w (Nat.zero_le _) ((vE V).kc_lt V.tm.k₀) (by omega)
          (cWit_lt V true), hcell, hw]
        simp
    · subst h
      have hcell : (vE V).cell (runI V.tm (initList V.tm (inputWord V p x w)) 0)
          ((vE V).kc V.tm.k₀) (x.length + 1 + r) = cWit V (w ⟨r, hr⟩) := by
        simp [runI, row0_cell_of_inputWord V p x w ((vE V).kc_lt V.tm.k₀),
          show ¬ x.length + 1 + r < x.length by omega, show x.length + 1 + r ≠ x.length by omega,
          show x.length + 1 + r - (x.length + 1) = r by omega, hr]
      cases hw : w ⟨r, hr⟩
      · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
        simp only [CNFLiteral.Satisfies]
        rw [extAsg_asgOf_cVar V p x w (Nat.zero_le _) ((vE V).kc_lt V.tm.k₀) (by omega)
          (cWit_lt V true), hcell, hw]
        simp [(cWit_ne V).symm]
      · refine ⟨_, List.mem_cons_self, ?_⟩
        simp only [CNFLiteral.Satisfies]
        rw [extAsg_asgOf_cVar V p x w (Nat.zero_le _) ((vE V).kc_lt V.tm.k₀) (by omega)
          (cWit_lt V false), hcell, hw]
        simp [cWit_ne V]
  · -- initTailClauses
    simp only [initTailClauses, List.mem_flatMap, List.mem_range, List.mem_map] at h
    obtain ⟨q, hq, s, hs, rfl⟩ := h
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    simp only [CNFLiteral.Satisfies]
    rw [extAsg_asgOf_cVar V p x w (Nat.zero_le _) ((vE V).kc_lt V.tm.k₀) (by omega) hs]
    simp [runI, row0_cell_of_inputWord V p x w ((vE V).kc_lt V.tm.k₀),
      show ¬ (mPoly p).eval x.length + q < x.length by omega,
      show (mPoly p).eval x.length + q ≠ x.length by omega,
      show ¬ (mPoly p).eval x.length + q - (x.length + 1) < p.eval x.length by omega]
  · -- transClauses
    simp only [transClauses, List.mem_flatMap, List.mem_range, List.mem_append] at h
    obtain ⟨t, ht, i, hi, h | ⟨k, hk, (h | h) | h⟩⟩ := h
    · simp only [transLabelClauses, List.mem_map, List.mem_range] at h
      obtain ⟨u, hu, rfl⟩ := h
      by_cases hsit : i = (vE V).sitIdx (runI V.tm (initList V.tm (inputWord V p x w)) t)
      · subst hsit
        have hhh : ∀ k', ((runI V.tm (initList V.tm (inputWord V p x w)) t).stk k').length ≤
            (hPoly V p).eval x.length - depth V.tm :=
          fun k' => hH_eq ▸ capH_height (inputWord V p x w) hlen (by omega) k'
        obtain ⟨-, -, -, hcode, -⟩ := (vE V).table_agree_run ((hPoly V p).eval x.length)
          (inputWord V p x w) t hhh
        refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
        simp only [CNFLiteral.Satisfies]
        rw [extAsg_asgOf_xVar V p x w (by omega) hu, hcode]
      · obtain ⟨l, hl, hls⟩ := hSitFalse t i ht hi hsit
        exact ⟨l, List.mem_append_left _ hl, hls⟩
    · simp only [pushedClauses, List.mem_flatMap, List.mem_range, List.mem_map] at h
      obtain ⟨j, hj, s, hs, rfl⟩ := h
      by_cases hsit : i = (vE V).sitIdx (runI V.tm (initList V.tm (inputWord V p x w)) t)
      · subst hsit
        have hhh : ∀ k', ((runI V.tm (initList V.tm (inputWord V p x w)) t).stk k').length ≤
            (hPoly V p).eval x.length - depth V.tm :=
          fun k' => hH_eq ▸ capH_height (inputWord V p x w) hlen (by omega) k'
        obtain ⟨-, -, -, -, hrow⟩ := (vE V).table_agree_run ((hPoly V p).eval x.length)
          (inputWord V p x w) t hhh
        have hpl := (vE V).pl_le
          ((vE V).sitIdx (runI V.tm (initList V.tm (inputWord V p x w)) t)) k
        refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
        simp only [CNFLiteral.Satisfies]
        rw [extAsg_asgOf_cVar V p x w (by omega) hk (by omega) hs, hrow k hk j (by omega)]
        simp [Enc.tabRow, hj]
      · obtain ⟨l, hl, hls⟩ := hSitFalse t i ht hi hsit
        exact ⟨l, List.mem_append_left _ hl, hls⟩
    · simp only [shiftClauses, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false] at h
      obtain ⟨u, hu, s, hs, h | h⟩ := h
      · subst h
        by_cases hsit : i = (vE V).sitIdx (runI V.tm (initList V.tm (inputWord V p x w)) t)
        · subst hsit
          have hhh : ∀ k', ((runI V.tm (initList V.tm (inputWord V p x w)) t).stk k').length ≤
              (hPoly V p).eval x.length - depth V.tm :=
            fun k' => hH_eq ▸ capH_height (inputWord V p x w) hlen (by omega) k'
          obtain ⟨-, -, -, -, hrow⟩ := (vE V).table_agree_run ((hPoly V p).eval x.length)
            (inputWord V p x w) t hhh
          have hsb := shiftBoundPoly_eval V p
            ((vE V).sitIdx (runI V.tm (initList V.tm (inputWord V p x w)) t)) k x.length
          have hpl := (vE V).pl_le
            ((vE V).sitIdx (runI V.tm (initList V.tm (inputWord V p x w)) t)) k
          have hcn := (vE V).cn_le
            ((vE V).sitIdx (runI V.tm (initList V.tm (inputWord V p x w)) t)) k
          by_cases hxc : s = (vE V).cell (runI V.tm (initList V.tm (inputWord V p x w)) t) k
              (u + (vE V).cn
                ((vE V).sitIdx (runI V.tm (initList V.tm (inputWord V p x w)) t)) k)
          · refine ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
            simp only [CNFLiteral.Satisfies]
            rw [extAsg_asgOf_cVar V p x w (by omega) hk (by omega) hs,
              hrow k hk _ (by omega)]
            unfold Enc.tabRow
            rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel, ← hxc]
            simp
          · refine ⟨_, List.mem_append_right _ List.mem_cons_self, ?_⟩
            simp only [CNFLiteral.Satisfies]
            rw [extAsg_asgOf_cVar V p x w (by omega) hk (by omega) hs]
            simpa using hxc
        · obtain ⟨l, hl, hls⟩ := hSitFalse t i ht hi hsit
          exact ⟨l, List.mem_append_left _ hl, hls⟩
      · subst h
        by_cases hsit : i = (vE V).sitIdx (runI V.tm (initList V.tm (inputWord V p x w)) t)
        · subst hsit
          have hhh : ∀ k', ((runI V.tm (initList V.tm (inputWord V p x w)) t).stk k').length ≤
              (hPoly V p).eval x.length - depth V.tm :=
            fun k' => hH_eq ▸ capH_height (inputWord V p x w) hlen (by omega) k'
          obtain ⟨-, -, -, -, hrow⟩ := (vE V).table_agree_run ((hPoly V p).eval x.length)
            (inputWord V p x w) t hhh
          have hsb := shiftBoundPoly_eval V p
            ((vE V).sitIdx (runI V.tm (initList V.tm (inputWord V p x w)) t)) k x.length
          have hpl := (vE V).pl_le
            ((vE V).sitIdx (runI V.tm (initList V.tm (inputWord V p x w)) t)) k
          have hcn := (vE V).cn_le
            ((vE V).sitIdx (runI V.tm (initList V.tm (inputWord V p x w)) t)) k
          by_cases hxc : s = (vE V).cell (runI V.tm (initList V.tm (inputWord V p x w)) t) k
              (u + (vE V).cn
                ((vE V).sitIdx (runI V.tm (initList V.tm (inputWord V p x w)) t)) k)
          · refine ⟨_, List.mem_append_right _ List.mem_cons_self, ?_⟩
            simp only [CNFLiteral.Satisfies]
            rw [extAsg_asgOf_cVar V p x w (by omega) hk (by omega) hs]
            simpa using hxc
          · refine ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
            simp only [CNFLiteral.Satisfies]
            rw [extAsg_asgOf_cVar V p x w (by omega) hk (by omega) hs,
              hrow k hk _ (by omega)]
            unfold Enc.tabRow
            rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel]
            simpa using hxc
        · obtain ⟨l, hl, hls⟩ := hSitFalse t i ht hi hsit
          exact ⟨l, List.mem_append_left _ hl, hls⟩
    · simp only [overflowClauses, List.mem_flatMap, List.mem_range, List.mem_map] at h
      obtain ⟨r, hr, s, hs, rfl⟩ := h
      by_cases hsit : i = (vE V).sitIdx (runI V.tm (initList V.tm (inputWord V p x w)) t)
      · subst hsit
        have hhh : ∀ k', ((runI V.tm (initList V.tm (inputWord V p x w)) t).stk k').length ≤
            (hPoly V p).eval x.length - depth V.tm :=
          fun k' => hH_eq ▸ capH_height (inputWord V p x w) hlen (by omega) k'
        obtain ⟨-, -, -, -, hrow⟩ := (vE V).table_agree_run ((hPoly V p).eval x.length)
          (inputWord V p x w) t hhh
        have hov := ovBasePoly_eval V p
          ((vE V).sitIdx (runI V.tm (initList V.tm (inputWord V p x w)) t)) k x.length
        have hpl := (vE V).pl_le
          ((vE V).sitIdx (runI V.tm (initList V.tm (inputWord V p x w)) t)) k
        have hcn := (vE V).cn_le
          ((vE V).sitIdx (runI V.tm (initList V.tm (inputWord V p x w)) t)) k
        refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
        simp only [CNFLiteral.Satisfies]
        rw [extAsg_asgOf_cVar V p x w (by omega) hk (by omega) hs, hrow k hk _ (by omega)]
        unfold Enc.tabRow
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      · obtain ⟨l, hl, hls⟩ := hSitFalse t i ht hi hsit
        exact ⟨l, List.mem_append_left _ hl, hls⟩
  · -- acceptClauses
    have hrun : runI V.tm (initList V.tm (inputWord V p x w)) ((tPoly V p).eval x.length) =
        haltList V.tm [V.outputAlphabet.symm (fv (x, List.ofFn w))] := by
      have hT : V.time.eval (x.length + 1 + (List.ofFn w).length) ≤
          (tPoly V p).eval x.length := by
        simp [tPoly_eval]
      exact v_run V x (List.ofFn w) hT
    simp only [acceptClauses, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · refine ⟨_, List.mem_singleton_self _, ?_⟩
      simp only [CNFLiteral.Satisfies]
      have hac : (vE V).acode < (vE V).A0 := (vE V).lc_lt _
      rw [extAsg_asgOf_xVar V p x w le_rfl hac, hrun]
      simp [Enc.code, Enc.acode, haltList]
    · refine ⟨_, List.mem_singleton_self _, ?_⟩
      simp only [CNFLiteral.Satisfies]
      rw [extAsg_asgOf_cVar V p x w le_rfl ((vE V).kc_lt V.tm.k₁) hH_pos (enc_vacc_lt V),
        hrun, Enc.cell_kc]
      simp [haltList, hacc, vacc]

private theorem row0_of_satisfies (x : Bits) (a : Fin ((vPoly V p).eval x.length) → Bool)
    (ha : (tableauCNF V p x).Satisfies (extAsg a)) :
    let w : Fin (p.eval x.length) → Bool := fun r =>
      extAsg a ((tabL V).cIdx ((hPoly V p).eval x.length) 0 ((vE V).kc V.tm.k₀)
        (x.length + 1 + r.val) (cWit V true))
    (∀ u < (vE V).A0, extAsg a ((tabL V).xIdx ((hPoly V p).eval x.length) 0 u) =
      decide (u = (vE V).code (runI V.tm (initList V.tm (inputWord V p x w)) 0))) ∧
    (∀ k < (vE V).KK, ∀ j < (hPoly V p).eval x.length, ∀ s < (vE V).g,
      extAsg a ((tabL V).cIdx ((hPoly V p).eval x.length) 0 k j s) =
        decide (s = (vE V).cell (runI V.tm (initList V.tm (inputWord V p x w)) 0) k j)) := by
  intro w
  have hm_eq := mPoly_eval p x.length
  have hmt := mPoly_add_tailPoly V p x.length
  have hUnit {c : CNFClause} (hc : c ∈ tableauCNF V p x) {l : ℕ × Bool} (hce : c = [l]) :
      extAsg a l.1 = l.2 := by
    obtain ⟨l', hl', hsat⟩ := ha c hc
    rw [hce, List.mem_singleton] at hl'
    subst hl'
    exact hsat
  constructor
  · intro u hu
    have hmem : [((tabL V).xIdx ((hPoly V p).eval x.length) 0 u,
        decide (u = (vE V).lc (some V.tm.main, V.tm.initialState)))] ∈ tableauCNF V p x := by
      simp only [tableauCNF, List.mem_append]
      left; left; left; left; left; left; left
      exact List.mem_map.2 ⟨u, List.mem_range.2 hu, rfl⟩
    exact hUnit hmem rfl
  · intro k hk j hj s hs
    rw [show runI V.tm (initList V.tm (inputWord V p x w)) 0 =
        initList V.tm (inputWord V p x w) from rfl,
      row0_cell_of_inputWord V p x w hk]
    by_cases hkk : k = (vE V).kc V.tm.k₀
    · subst hkk
      rw [ite_eq_left rfl]
      by_cases h1 : j < x.length
      · rw [ite_eq_left h1]
        have hmem : [((tabL V).cIdx ((hPoly V p).eval x.length) 0 ((vE V).kc V.tm.k₀) j s,
            decide (s = cBit V (x.getD j false)))] ∈ tableauCNF V p x := by
          simp only [tableauCNF, List.mem_append]
          left; left; left; left; left; right
          exact List.mem_flatMap.2 ⟨j, List.mem_range.2 h1,
            List.mem_map.2 ⟨s, List.mem_range.2 hs, rfl⟩⟩
        exact hUnit hmem rfl
      · rw [ite_eq_right h1]
        by_cases hsep : j = x.length
        · subst hsep
          rw [ite_eq_left rfl]
          have hmem : [((tabL V).cIdx ((hPoly V p).eval x.length) 0 ((vE V).kc V.tm.k₀) x.length s,
              decide (s = cSep V))] ∈ tableauCNF V p x := by
            simp only [tableauCNF, List.mem_append]
            left; left; left; left; right
            exact List.mem_map.2 ⟨s, List.mem_range.2 hs, rfl⟩
          exact hUnit hmem rfl
        · rw [ite_eq_right hsep]
          by_cases h2 : j - (x.length + 1) < p.eval x.length
          · rw [dite_eq_left h2]
            let r : Fin (p.eval x.length) := ⟨j - (x.length + 1), h2⟩
            have hjr : x.length + 1 + r.val = j := by dsimp [r]; omega
            have hCertMem : ∀ c ∈
                (((List.range (vE V).g).filter fun s => s ≠ cWit V false ∧ s ≠ cWit V true).map
                  fun s => [((tabL V).cIdx ((hPoly V p).eval x.length) 0 ((vE V).kc V.tm.k₀)
                    (x.length + 1 + r.val) s, false)]) ++
                [[((tabL V).cIdx ((hPoly V p).eval x.length) 0 ((vE V).kc V.tm.k₀)
                    (x.length + 1 + r.val) (cWit V false), true),
                  ((tabL V).cIdx ((hPoly V p).eval x.length) 0 ((vE V).kc V.tm.k₀)
                    (x.length + 1 + r.val) (cWit V true), true)],
                 [((tabL V).cIdx ((hPoly V p).eval x.length) 0 ((vE V).kc V.tm.k₀)
                    (x.length + 1 + r.val) (cWit V false), false),
                  ((tabL V).cIdx ((hPoly V p).eval x.length) 0 ((vE V).kc V.tm.k₀)
                    (x.length + 1 + r.val) (cWit V true), false)]],
                c ∈ tableauCNF V p x := by
              intro c hc
              simp only [tableauCNF, List.mem_append]
              left; left; left; right
              exact List.mem_flatMap.2 ⟨r.val, List.mem_range.2 r.isLt, hc⟩
            have hAlo := ha _ (hCertMem _ (List.mem_append_right _ List.mem_cons_self))
            have hAmo := ha _ (hCertMem _ (List.mem_append_right _
              (List.mem_cons_of_mem _ List.mem_cons_self)))
            simp only [CNFClause.satisfies_cons, CNFClause.satisfies_nil, or_false,
              CNFLiteral.satisfies_def, hjr] at hAlo hAmo
            have hwr : w r = extAsg a ((tabL V).cIdx ((hPoly V p).eval x.length) 0
                ((vE V).kc V.tm.k₀) j (cWit V true)) := by
              simp [w, hjr]
            by_cases hsT : s = cWit V true
            · subst hsT
              cases hw : w r <;> simp [hwr.symm, hw, (cWit_ne V).symm]
            · by_cases hsF : s = cWit V false
              · subst hsF
                cases hw : w r
                · have hF : extAsg a ((tabL V).cIdx ((hPoly V p).eval x.length) 0
                      ((vE V).kc V.tm.k₀) j (cWit V false)) = true := by
                    rw [← hwr, hw] at hAlo
                    simpa using hAlo
                  simp [hF]
                · have hF : extAsg a ((tabL V).cIdx ((hPoly V p).eval x.length) 0
                      ((vE V).kc V.tm.k₀) j (cWit V false)) = false := by
                    rw [← hwr, hw] at hAmo
                    simpa using hAmo
                  simp [hF, cWit_ne V]
              · have hmem := hCertMem
                  [((tabL V).cIdx ((hPoly V p).eval x.length) 0 ((vE V).kc V.tm.k₀)
                    (x.length + 1 + r.val) s, false)]
                  (List.mem_append_left _ (List.mem_map.2 ⟨s,
                    List.mem_filter.2 ⟨List.mem_range.2 hs, by simp [hsF, hsT]⟩, rfl⟩))
                have hval := hUnit hmem rfl
                rw [hjr] at hval
                cases hw : w r <;> simp [hval, hsF, hsT]
          · rw [dite_eq_right h2]
            have hq : j - (mPoly p).eval x.length < (tailPoly V p).eval x.length := by omega
            have hjq : (mPoly p).eval x.length + (j - (mPoly p).eval x.length) = j := by omega
            have hmem : [((tabL V).cIdx ((hPoly V p).eval x.length) 0 ((vE V).kc V.tm.k₀)
                ((mPoly p).eval x.length + (j - (mPoly p).eval x.length)) s, decide (s = 0))] ∈
                tableauCNF V p x := by
              simp only [tableauCNF, List.mem_append]
              left; left; right
              exact List.mem_flatMap.2 ⟨j - (mPoly p).eval x.length, List.mem_range.2 hq,
                List.mem_map.2 ⟨s, List.mem_range.2 hs, rfl⟩⟩
            rw [hjq] at hmem
            exact hUnit hmem rfl
    · rw [ite_eq_right hkk]
      have hmem : [((tabL V).cIdx ((hPoly V p).eval x.length) 0 k j s, decide (s = 0))] ∈
          tableauCNF V p x := by
        simp only [tableauCNF, List.mem_append]
        left; left; left; left; left; left; right
        exact List.mem_flatMap.2 ⟨k, List.mem_filter.2 ⟨List.mem_range.2 hk, by simpa using hkk⟩,
          List.mem_flatMap.2 ⟨j, List.mem_range.2 hj,
            List.mem_map.2 ⟨s, List.mem_range.2 hs, rfl⟩⟩⟩
      exact hUnit hmem rfl

private theorem row_step_of_satisfies (x : Bits) (a : Fin ((vPoly V p).eval x.length) → Bool)
    (ha : (tableauCNF V p x).Satisfies (extAsg a))
    (w : Fin (p.eval x.length) → Bool) {t : ℕ} (ht : t < (tPoly V p).eval x.length)
    (hCodeT : ∀ u < (vE V).A0, extAsg a ((tabL V).xIdx ((hPoly V p).eval x.length) t u) =
      decide (u = (vE V).code (runI V.tm (initList V.tm (inputWord V p x w)) t)))
    (hCellT : ∀ k < (vE V).KK, ∀ j < (hPoly V p).eval x.length, ∀ s < (vE V).g,
      extAsg a ((tabL V).cIdx ((hPoly V p).eval x.length) t k j s) =
        decide (s = (vE V).cell (runI V.tm (initList V.tm (inputWord V p x w)) t) k j)) :
    (∀ u < (vE V).A0, extAsg a ((tabL V).xIdx ((hPoly V p).eval x.length) (t + 1) u) =
      decide (u = (vE V).code (runI V.tm (initList V.tm (inputWord V p x w)) (t + 1)))) ∧
    (∀ k < (vE V).KK, ∀ j < (hPoly V p).eval x.length, ∀ s < (vE V).g,
      extAsg a ((tabL V).cIdx ((hPoly V p).eval x.length) (t + 1) k j s) =
        decide (s = (vE V).cell (runI V.tm (initList V.tm (inputWord V p x w)) (t + 1)) k j)) := by
  have hH_eq := hPoly_eval V p x.length
  have hdH := depth_le_hPoly V p x.length
  have hlen : (inputWord V p x w).length ≤ (mPoly p).eval x.length :=
    le_of_eq (inputWord_length V p x w)
  have hhh : ∀ k', ((runI V.tm (initList V.tm (inputWord V p x w)) t).stk k').length ≤
      (hPoly V p).eval x.length - depth V.tm :=
    fun k' => hH_eq ▸ capH_height (inputWord V p x w) hlen (by omega) k'
  obtain ⟨hiN, hla, hwa, hnextCode, hnextCell⟩ :=
    (vE V).table_agree_run ((hPoly V p).eval x.length) (inputWord V p x w) t hhh
  set i := (vE V).sitIdx (runI V.tm (initList V.tm (inputWord V p x w)) t)
  have hPremFalse : ¬ (sitPremise V ((hPoly V p).eval x.length) t i).Satisfies (extAsg a) := by
    rintro ⟨l, hl, hls⟩
    simp only [sitPremise, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_range] at hl
    rcases hl with rfl | ⟨k, hk, j, hj, rfl⟩
    · simp only [CNFLiteral.Satisfies] at hls
      rw [hCodeT ((vE V).la i) ((vE V).la_lt i), hla] at hls
      simp at hls
    · simp only [CNFLiteral.Satisfies] at hls
      rw [hCellT k hk j (lt_of_lt_of_le hj hdH) ((vE V).wa i k j) ((vE V).wa_lt i k j),
        hwa k hk j hj] at hls
      simp at hls
  have hImply {rest : CNFClause}
      (hmem : sitPremise V ((hPoly V p).eval x.length) t i ++ rest ∈ tableauCNF V p x) :
      rest.Satisfies (extAsg a) := by
    obtain ⟨l, hl, hls⟩ := ha _ hmem
    rcases List.mem_append.1 hl with hl | hl
    · exact (hPremFalse ⟨l, hl, hls⟩).elim
    · exact ⟨l, hl, hls⟩
  have hTransMem {cl : CNFClause}
      (h : cl ∈ transLabelClauses V ((hPoly V p).eval x.length) t i ∨
        ∃ k < (vE V).KK, cl ∈ pushedClauses V ((hPoly V p).eval x.length) t i k ∨
          cl ∈ shiftClauses V p x.length t i k ∨ cl ∈ overflowClauses V p x.length t i k) :
      cl ∈ tableauCNF V p x := by
    simp only [tableauCNF, List.mem_append]
    left; right
    refine List.mem_flatMap.2 ⟨t, List.mem_range.2 ht,
      List.mem_flatMap.2 ⟨i, List.mem_range.2 hiN, ?_⟩⟩
    rcases h with h | ⟨k, hk, h⟩
    · exact List.mem_append_left _ h
    · refine List.mem_append_right _ (List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, ?_⟩)
      rcases h with h | h | h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · exact List.mem_append_left _ (List.mem_append_right _ h)
      · exact List.mem_append_right _ h
  constructor
  · intro u hu
    have hsat := hImply (hTransMem (Or.inl
      (List.mem_map.2 ⟨u, List.mem_range.2 hu, rfl⟩)))
    simp only [CNFClause.satisfies_cons, CNFClause.satisfies_nil, or_false,
      CNFLiteral.satisfies_def] at hsat
    rw [hnextCode]
    exact hsat
  · intro k hk j hj s hs
    rw [hnextCell k hk j hj]
    have hpl := (vE V).pl_le i k
    have hcn := (vE V).cn_le i k
    rcases Cslib.Complexity.CookLevin.Shift.depth_cover
        (H := (hPoly V p).eval x.length) (p := (vE V).pl i k) (c := (vE V).cn i k)
        (by omega) (by omega) j hj with
      hj1 | ⟨u, hu, rfl⟩ | ⟨r, hr, rfl⟩
    · -- pushed fill
      have hsat := hImply (hTransMem (Or.inr ⟨k, hk, Or.inl
        (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj1,
          List.mem_map.2 ⟨s, List.mem_range.2 hs, rfl⟩⟩)⟩))
      simp only [CNFClause.satisfies_cons, CNFClause.satisfies_nil, or_false,
        CNFLiteral.satisfies_def] at hsat
      unfold Enc.tabRow
      rw [ite_eq_left hj1]
      exact hsat
    · -- in-range shift
      have hsb := shiftBoundPoly_eval V p i k x.length
      have hu' : u < (shiftBoundPoly V p i k).eval x.length := by rw [hsb]; exact hu
      have hsat1 := hImply (hTransMem (Or.inr ⟨k, hk, Or.inr (Or.inl
        (List.mem_flatMap.2 ⟨u, List.mem_range.2 hu',
          List.mem_flatMap.2 ⟨s, List.mem_range.2 hs, List.mem_cons_self⟩⟩))⟩))
      have hsat2 := hImply (hTransMem (Or.inr ⟨k, hk, Or.inr (Or.inl
        (List.mem_flatMap.2 ⟨u, List.mem_range.2 hu',
          List.mem_flatMap.2 ⟨s, List.mem_range.2 hs,
            List.mem_cons_of_mem _ List.mem_cons_self⟩⟩))⟩))
      simp only [CNFClause.satisfies_cons, CNFClause.satisfies_nil, or_false,
        CNFLiteral.satisfies_def] at hsat1 hsat2
      have hprev := hCellT k hk (u + (vE V).cn i k) (by omega) s hs
      have hEq :
          extAsg a ((tabL V).cIdx ((hPoly V p).eval x.length) (t + 1) k (u + (vE V).pl i k) s) =
          extAsg a ((tabL V).cIdx ((hPoly V p).eval x.length) t k (u + (vE V).cn i k) s) := by
        cases h1 : extAsg a ((tabL V).cIdx ((hPoly V p).eval x.length) t k
            (u + (vE V).cn i k) s) <;>
          cases h2 : extAsg a ((tabL V).cIdx ((hPoly V p).eval x.length) (t + 1) k
            (u + (vE V).pl i k) s) <;>
            simp_all
      rw [hEq, hprev]
      unfold Enc.tabRow
      rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel]
    · -- overflow fill
      have hov := ovBasePoly_eval V p i k x.length
      have hsat := hImply (hTransMem (Or.inr ⟨k, hk, Or.inr (Or.inr
        (List.mem_flatMap.2 ⟨r, List.mem_range.2 hr,
          List.mem_map.2 ⟨s, List.mem_range.2 hs, rfl⟩⟩))⟩))
      simp only [CNFClause.satisfies_cons, CNFClause.satisfies_nil, or_false,
        CNFLiteral.satisfies_def] at hsat
      rw [hov] at hsat
      unfold Enc.tabRow
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact hsat

private theorem eq_asgOf_of_satisfies (x : Bits) (a : Fin ((vPoly V p).eval x.length) → Bool)
    (ha : (tableauCNF V p x).Satisfies (extAsg a)) :
    ∃ w : Fin (p.eval x.length) → Bool, fv (x, List.ofFn w) = true ∧ a = asgOf V p x w := by
  have hH_pos := hPoly_pos V p x.length
  let w : Fin (p.eval x.length) → Bool := fun r =>
    extAsg a ((tabL V).cIdx ((hPoly V p).eval x.length) 0 ((vE V).kc V.tm.k₀)
      (x.length + 1 + r.val) (cWit V true))
  have hRow : ∀ t ≤ (tPoly V p).eval x.length,
      (∀ u < (vE V).A0, extAsg a ((tabL V).xIdx ((hPoly V p).eval x.length) t u) =
        decide (u = (vE V).code (runI V.tm (initList V.tm (inputWord V p x w)) t))) ∧
      (∀ k < (vE V).KK, ∀ j < (hPoly V p).eval x.length, ∀ s < (vE V).g,
        extAsg a ((tabL V).cIdx ((hPoly V p).eval x.length) t k j s) =
          decide (s = (vE V).cell (runI V.tm (initList V.tm (inputWord V p x w)) t) k j)) := by
    intro t
    induction t with
    | zero => intro _; exact row0_of_satisfies V p x a ha
    | succ t ih =>
      intro ht
      obtain ⟨hCodeT, hCellT⟩ := ih (by omega)
      exact row_step_of_satisfies V p x a ha w (by omega) hCodeT hCellT
  have hAcc : fv (x, List.ofFn w) = true := by
    have hmem : [((tabL V).cIdx ((hPoly V p).eval x.length) ((tPoly V p).eval x.length)
        ((vE V).kc V.tm.k₁) 0 ((vE V).enc V.tm.k₁ (vacc V)), true)] ∈ tableauCNF V p x := by
      simp only [tableauCNF, List.mem_append]
      right
      exact List.mem_cons_of_mem _ List.mem_cons_self
    obtain ⟨l', hl', hval⟩ := ha _ hmem
    rw [List.mem_singleton] at hl'
    subst hl'
    change extAsg a ((tabL V).cIdx ((hPoly V p).eval x.length) ((tPoly V p).eval x.length)
        ((vE V).kc V.tm.k₁) 0 ((vE V).enc V.tm.k₁ (vacc V))) = true at hval
    rw [(hRow _ le_rfl).2 ((vE V).kc V.tm.k₁) ((vE V).kc_lt V.tm.k₁) 0 hH_pos
      ((vE V).enc V.tm.k₁ (vacc V)) (enc_vacc_lt V)] at hval
    have hrun : runI V.tm (initList V.tm (inputWord V p x w)) ((tPoly V p).eval x.length) =
        haltList V.tm [V.outputAlphabet.symm (fv (x, List.ofFn w))] := by
      have hT : V.time.eval (x.length + 1 + (List.ofFn w).length) ≤
          (tPoly V p).eval x.length := by
        simp [tPoly_eval]
      exact v_run V x (List.ofFn w) hT
    have hgood := (vE V).run_good (inputWord V p x w) ((tPoly V p).eval x.length)
    rw [hrun, Enc.cell_kc] at hval
    rw [hrun] at hgood
    have hval' : (vE V).enc V.tm.k₁ (vacc V) =
        (vE V).enc V.tm.k₁ (V.outputAlphabet.symm (fv (x, List.ofFn w))) := by
      simpa [haltList] using hval
    obtain ⟨i₁, hi₁⟩ := encX_acc V.tm (vacc V)
    change (vE V).dec V.tm.k₁ i₁ = vacc V at hi₁
    obtain ⟨i₂, hi₂⟩ := hgood V.tm.k₁ (V.outputAlphabet.symm (fv (x, List.ofFn w)))
      (by simp [haltList])
    have he1 : (vE V).enc V.tm.k₁ (vacc V) = i₁.val + 1 := by
      have := (vE V).enc_dec V.tm.k₁ i₁
      rwa [hi₁] at this
    have he2 : (vE V).enc V.tm.k₁ (V.outputAlphabet.symm (fv (x, List.ofFn w))) = i₂.val + 1 := by
      have := (vE V).enc_dec V.tm.k₁ i₂
      rwa [hi₂] at this
    rw [he1, he2] at hval'
    have hij : (i₁ : Fin ((vE V).sz V.tm.k₁)) = i₂ := Fin.ext (by omega)
    have hsym : vacc V = V.outputAlphabet.symm (fv (x, List.ofFn w)) := by
      rw [← hi₁, ← hi₂, hij]
    exact (V.outputAlphabet.symm.injective hsym).symm
  refine ⟨w, hAcc, ?_⟩
  funext v
  have hvlt : v.val < (tabL V).numVars ((tPoly V p).eval x.length) ((hPoly V p).eval x.length) := by
    simpa [vPoly_eval] using v.isLt
  let H := (hPoly V p).eval x.length
  let W := (tabL V).rowW H
  have hHpos' : 0 < H := hH_pos
  have hWpos : 0 < W := rowW_pos V H
  have ht : v.val / W ≤ (tPoly V p).eval x.length := by
    have : v.val / W < (tPoly V p).eval x.length + 1 :=
      (Nat.div_lt_iff_lt_mul hWpos).2
        (by simpa [Cslib.Complexity.CookLevin.Family.Layout.numVars, mul_comm] using hvlt)
    omega
  have hrW : v.val % W < W := Nat.mod_lt _ hWpos
  by_cases hrA : v.val % W < (vE V).A0
  · have hvEq : v.val = (tabL V).xIdx H (v.val / W) (v.val % W) := by
      unfold Cslib.Complexity.CookLevin.Family.Layout.xIdx
      rw [mul_comm]
      exact (Nat.div_add_mod v.val W).symm
    have h1 : extAsg a ((tabL V).xIdx H (v.val / W) (v.val % W)) = a v := by
      simp [extAsg, ← hvEq, v.isLt]
    have h2 :
        extAsg (asgOf V p x w) ((tabL V).xIdx H (v.val / W) (v.val % W)) = asgOf V p x w v := by
      simp [extAsg, ← hvEq, v.isLt]
    rw [← h1, ← h2, (hRow (v.val / W) ht).1 _ hrA, extAsg_asgOf_xVar V p x w ht hrA]
  · let q := v.val % W - (vE V).A0
    have hWdef : W = (vE V).A0 + (vE V).KK * (H * (vE V).g) := rfl
    have hqLt : q < (vE V).KK * (H * (vE V).g) := by
      have : v.val % W < (vE V).A0 + (vE V).KK * (H * (vE V).g) := hWdef ▸ hrW
      dsimp only [q]; omega
    have hgpos : 0 < (vE V).g := (vE V).g_pos
    have hkjLt : q / (vE V).g < (vE V).KK * H := by
      refine (Nat.div_lt_iff_lt_mul hgpos).2 ?_
      have e : (vE V).KK * H * (vE V).g = (vE V).KK * (H * (vE V).g) := by ring
      omega
    have hkLt : (q / (vE V).g) / H < (vE V).KK :=
      (Nat.div_lt_iff_lt_mul hHpos').2 hkjLt
    have hjLt : (q / (vE V).g) % H < H := Nat.mod_lt _ hHpos'
    have hsLt : q % (vE V).g < (vE V).g := Nat.mod_lt _ hgpos
    have hvEq : v.val = (tabL V).cIdx H (v.val / W) ((q / (vE V).g) / H) ((q / (vE V).g) % H)
        (q % (vE V).g) := by
      unfold Cslib.Complexity.CookLevin.Family.Layout.cIdx
      have h1 : (q / (vE V).g) / H * H + (q / (vE V).g) % H = q / (vE V).g := by
        rw [mul_comm]; exact Nat.div_add_mod (q / (vE V).g) H
      have h2 : (q / (vE V).g) * (vE V).g + q % (vE V).g = q := by
        rw [mul_comm]; exact Nat.div_add_mod q (vE V).g
      have h3 : (v.val / W) * W + v.val % W = v.val := by
        rw [mul_comm]; exact Nat.div_add_mod v.val W
      change v.val = v.val / W * W + (vE V).A0 +
        ((q / (vE V).g / H * H + q / (vE V).g % H) * (vE V).g) + q % (vE V).g
      rw [h1, Nat.add_assoc, h2]
      have hq : (vE V).A0 + q = v.val % W := by dsimp only [q]; omega
      omega
    have h1 : extAsg a ((tabL V).cIdx H (v.val / W) ((q / (vE V).g) / H) ((q / (vE V).g) % H)
        (q % (vE V).g)) = a v := by
      simp [extAsg, ← hvEq, v.isLt]
    have h2 : extAsg (asgOf V p x w) ((tabL V).cIdx H (v.val / W) ((q / (vE V).g) / H)
        ((q / (vE V).g) % H) (q % (vE V).g)) = asgOf V p x w v := by
      simp [extAsg, ← hvEq, v.isLt]
    rw [← h1, ← h2, (hRow (v.val / W) ht).2 _ hkLt _ hjLt _ hsLt,
      extAsg_asgOf_cVar V p x w ht hkLt hjLt hsLt]

-- Polynomial-time emission of `(List.replicate V_vars false, tableauCNF V p x)`.

private theorem polyXVar {x : Bits → Bits} {t : Bits → ℕ} (hx : IsPolyTime x)
    (ht : IsPolyTime fun s => encodeNat (t s)) (u : ℕ) :
    IsPolyTime fun s => encodeNat ((tabL V).xIdx ((hPoly V p).eval (x s).length) (t s) u) := by
  have hW : IsPolyTime fun s => encodeNat ((tabL V).rowW ((hPoly V p).eval (x s).length)) := by
    simpa [wPoly_eval] using polyPolyNat hx (wPoly V p)
  exact polyAddNat (polyMulNat ht hW) (polyConst (encodeNat u))

private theorem polyCVar {x : Bits → Bits} {t j : Bits → ℕ} (hx : IsPolyTime x)
    (ht : IsPolyTime fun s => encodeNat (t s)) (k : ℕ)
    (hj : IsPolyTime fun s => encodeNat (j s)) (sym : ℕ) :
    IsPolyTime fun s =>
      encodeNat ((tabL V).cIdx ((hPoly V p).eval (x s).length) (t s) k (j s) sym) := by
  have hH : IsPolyTime fun s => encodeNat ((hPoly V p).eval (x s).length) :=
    polyPolyNat hx (hPoly V p)
  have hW : IsPolyTime fun s => encodeNat ((tabL V).rowW ((hPoly V p).eval (x s).length)) := by
    simpa [wPoly_eval] using polyPolyNat hx (wPoly V p)
  have h1 := polyAddNat (polyMulNat ht hW) (polyConst (encodeNat (vE V).A0))
  have h2 := polyMulNat (polyAddNat (polyMulNat (polyConst (encodeNat k)) hH) hj)
    (polyConst (encodeNat (vE V).g))
  exact polyAddNat (polyAddNat h1 h2) (polyConst (encodeNat sym))

private theorem polySitPremise {x : Bits → Bits} {t : Bits → ℕ} (hx : IsPolyTime x)
    (ht : IsPolyTime fun s => encodeNat (t s)) (i : ℕ) :
    IsPolyTime fun s => bitEncode (sitPremise V ((hPoly V p).eval (x s).length) (t s) i) := by
  have hHead := (polyLitConst (polyXVar V p hx ht ((vE V).la i)) false).comp polyDelimit
  have hTail : IsPolyTime fun s =>
      (List.range (vE V).KK).flatMap fun k =>
        (List.range (depth V.tm)).flatMap fun j =>
          delimit (bitEncode ((tabL V).cIdx ((hPoly V p).eval (x s).length) (t s) k j
            ((vE V).wa i k j), false)) := by
    refine polyListFlatMap (List.range (vE V).KK) fun k _ => ?_
    refine polyListFlatMap (List.range (depth V.tm)) fun j _ => ?_
    exact (polyLitConst (polyCVar V p hx ht k (polyConst (encodeNat j)) ((vE V).wa i k j))
      false).comp polyDelimit
  have hEq (s : Bits) : bitEncode (sitPremise V ((hPoly V p).eval (x s).length) (t s) i) =
      delimit (bitEncode ((tabL V).xIdx ((hPoly V p).eval (x s).length) (t s) ((vE V).la i),
        false)) ++
        (List.range (vE V).KK).flatMap fun k =>
          (List.range (depth V.tm)).flatMap fun j =>
            delimit (bitEncode ((tabL V).cIdx ((hPoly V p).eval (x s).length) (t s) k j
              ((vE V).wa i k j), false)) := by
    unfold sitPremise
    change delimit (bitEncode ((tabL V).xIdx ((hPoly V p).eval (x s).length) (t s) ((vE V).la i),
        false)) ++
      bitEncode ((List.range (vE V).KK).flatMap fun k =>
        (List.range (depth V.tm)).map fun j =>
          ((tabL V).cIdx ((hPoly V p).eval (x s).length) (t s) k j ((vE V).wa i k j), false)) = _
    rw [bitEncode_list_flatMap]
    congr 1
    refine List.flatMap_congr fun k _ => ?_
    exact bitEncode_list_map _ _
  simpa only [Function.comp_def, hEq] using polyAppend hHead hTail

private theorem polySingleClause {l : Bits → ℕ × Bool}
    (hl : IsPolyTime fun s => bitEncode (l s)) :
    IsPolyTime fun s => delimit (bitEncode ([l s] : CNFClause)) := by
  have hEq (s : Bits) : delimit (bitEncode ([l s] : CNFClause)) =
      delimit (delimit (bitEncode (l s))) := by
    change delimit (delimit (bitEncode (l s)) ++ []) = _
    simp
  simpa only [Function.comp_def, hEq] using (hl.comp polyDelimit).comp polyDelimit

private theorem polyPairClause {l₁ l₂ : Bits → ℕ × Bool}
    (h1 : IsPolyTime fun s => bitEncode (l₁ s))
    (h2 : IsPolyTime fun s => bitEncode (l₂ s)) :
    IsPolyTime fun s => delimit (bitEncode ([l₁ s, l₂ s] : CNFClause)) := by
  have hEq (s : Bits) : delimit (bitEncode ([l₁ s, l₂ s] : CNFClause)) =
      delimit (delimit (bitEncode (l₁ s)) ++ delimit (bitEncode (l₂ s))) := by
    change delimit (delimit (bitEncode (l₁ s)) ++ (delimit (bitEncode (l₂ s)) ++ [])) = _
    simp
  simpa only [Function.comp_def, hEq] using
    (polyAppend (h1.comp polyDelimit) (h2.comp polyDelimit)).comp polyDelimit

private theorem polyInitLabel :
    IsPolyTime fun x : Bits => bitEncode (initLabelClauses V ((hPoly V p).eval x.length)) := by
  have hEq (x : Bits) : bitEncode (initLabelClauses V ((hPoly V p).eval x.length)) =
      (List.range (vE V).A0).flatMap fun u =>
        delimit (bitEncode ([((tabL V).xIdx ((hPoly V p).eval x.length) 0 u,
          decide (u = (vE V).lc (some V.tm.main, V.tm.initialState)))] : CNFClause)) :=
    bitEncode_list_map _ _
  simp only [hEq]
  refine polyListFlatMap (List.range (vE V).A0) fun u _ => ?_
  exact polySingleClause (polyLitConst (polyXVar V p polyId (polyConst (encodeNat 0)) u) _)

private theorem polyInitOther :
    IsPolyTime fun x : Bits => bitEncode (initOtherClauses V ((hPoly V p).eval x.length)) := by
  have hEq (x : Bits) : bitEncode (initOtherClauses V ((hPoly V p).eval x.length)) =
      ((List.range (vE V).KK).filter (· ≠ (vE V).kc V.tm.k₀)).flatMap fun k =>
        (List.range ((hPoly V p).eval x.length)).flatMap fun j =>
          (List.range (vE V).g).flatMap fun s =>
            delimit (bitEncode ([((tabL V).cIdx ((hPoly V p).eval x.length) 0 k j s,
              decide (s = 0))] : CNFClause)) := by
    unfold initOtherClauses
    rw [bitEncode_list_flatMap]
    refine List.flatMap_congr fun k _ => ?_
    rw [bitEncode_list_flatMap]
    refine List.flatMap_congr fun j _ => ?_
    exact bitEncode_list_map _ _
  simp only [hEq]
  refine polyListFlatMap _ fun k _ => ?_
  refine polyFlatMapRange (polySize (hPoly V p)) ?_
  refine polyListFlatMap (List.range (vE V).g) fun s _ => ?_
  exact polySingleClause (polyLitConst
    (polyCVar V p polyAfterFrame (polyConst (encodeNat 0)) k (polyEncodeLen polyFirstFrame) s) _)

private theorem polyInitInput :
    IsPolyTime fun x : Bits => bitEncode (initInputClauses V ((hPoly V p).eval x.length) x) := by
  have hEq (x : Bits) : bitEncode (initInputClauses V ((hPoly V p).eval x.length) x) =
      (List.range x.length).flatMap fun j =>
        (List.range (vE V).g).flatMap fun sym =>
          delimit (bitEncode ([((tabL V).cIdx ((hPoly V p).eval x.length) 0 ((vE V).kc V.tm.k₀)
            j sym, decide (sym = cBit V (x.getD j false)))] : CNFClause)) := by
    unfold initInputClauses
    rw [bitEncode_list_flatMap]
    refine List.flatMap_congr fun j _ => ?_
    exact bitEncode_list_map _ _
  simp only [hEq]
  refine polyFlatMapRange (by simpa using polySize Polynomial.X) ?_
  have hBit : IsPolyTime fun s => (afterFrame s).getD (firstFrame s).length false := by
    have h := polyHead (polyFrameAt (polyEncodeLen polyFirstFrame) (polyAfterFrame.comp polyEncode))
    convert h using 2 with s
    simp only [Function.comp_apply, frameAt_bitEncode_bits, decode_encodeNat]
  refine polyListFlatMap (List.range (vE V).g) fun sym _ => ?_
  have hPol : IsPolyTime fun s =>
      decide (sym = cBit V ((afterFrame s).getD (firstFrame s).length false)) := by
    have h := polyIteB hBit (polyHead (polyConst [decide (sym = cBit V true)]))
      (polyHead (polyConst [decide (sym = cBit V false)]))
    convert h using 2 with s
    cases (afterFrame s).getD (firstFrame s).length false <;> simp
  exact polySingleClause (polyLitDyn
    (polyCVar V p polyAfterFrame (polyConst (encodeNat 0)) ((vE V).kc V.tm.k₀)
      (polyEncodeLen polyFirstFrame) sym) hPol)

private theorem polyInitSep :
    IsPolyTime fun x : Bits =>
      bitEncode (initSepClauses V ((hPoly V p).eval x.length) x.length) := by
  have hEq (x : Bits) : bitEncode (initSepClauses V ((hPoly V p).eval x.length) x.length) =
      (List.range (vE V).g).flatMap fun sym =>
        delimit (bitEncode ([((tabL V).cIdx ((hPoly V p).eval x.length) 0 ((vE V).kc V.tm.k₀)
          x.length sym, decide (sym = cSep V))] : CNFClause)) :=
    bitEncode_list_map _ _
  simp only [hEq]
  refine polyListFlatMap (List.range (vE V).g) fun sym _ => ?_
  exact polySingleClause (polyLitConst
    (polyCVar V p polyId (polyConst (encodeNat 0)) ((vE V).kc V.tm.k₀)
      (polyEncodeLen polyId) sym) _)

private theorem polyInitCert :
    IsPolyTime fun x : Bits =>
      bitEncode (initCertClauses V ((hPoly V p).eval x.length) x.length (p.eval x.length)) := by
  have hEq (x : Bits) :
      bitEncode (initCertClauses V ((hPoly V p).eval x.length) x.length (p.eval x.length)) =
      (List.range (p.eval x.length)).flatMap fun r =>
        (((List.range (vE V).g).filter fun s => s ≠ cWit V false ∧ s ≠ cWit V true).flatMap
          fun s => delimit (bitEncode ([((tabL V).cIdx ((hPoly V p).eval x.length) 0
            ((vE V).kc V.tm.k₀) (x.length + 1 + r) s, false)] : CNFClause))) ++
        (delimit (bitEncode ([((tabL V).cIdx ((hPoly V p).eval x.length) 0 ((vE V).kc V.tm.k₀)
            (x.length + 1 + r) (cWit V false), true),
          ((tabL V).cIdx ((hPoly V p).eval x.length) 0 ((vE V).kc V.tm.k₀)
            (x.length + 1 + r) (cWit V true), true)] : CNFClause)) ++
         delimit (bitEncode ([((tabL V).cIdx ((hPoly V p).eval x.length) 0 ((vE V).kc V.tm.k₀)
            (x.length + 1 + r) (cWit V false), false),
          ((tabL V).cIdx ((hPoly V p).eval x.length) 0 ((vE V).kc V.tm.k₀)
            (x.length + 1 + r) (cWit V true), false)] : CNFClause))) := by
    unfold initCertClauses
    rw [bitEncode_list_flatMap]
    refine List.flatMap_congr fun r _ => ?_
    rw [bitEncode_list_append, bitEncode_list_map]
    change _ ++ (delimit _ ++ (delimit _ ++ [])) = _
    simp
  simp only [hEq]
  refine polyFlatMapRange (polySize p) ?_
  have hDepth : IsPolyTime fun s => encodeNat ((afterFrame s).length + 1 + (firstFrame s).length) :=
    polyAddNat (polyAddNat (polyEncodeLen polyAfterFrame) (polyConst (encodeNat 1)))
      (polyEncodeLen polyFirstFrame)
  have hZeros : IsPolyTime fun s =>
      ((List.range (vE V).g).filter fun sym => sym ≠ cWit V false ∧ sym ≠ cWit V true).flatMap
        fun sym => delimit (bitEncode ([((tabL V).cIdx ((hPoly V p).eval (afterFrame s).length) 0
          ((vE V).kc V.tm.k₀) ((afterFrame s).length + 1 + (firstFrame s).length) sym, false)] :
          CNFClause)) := by
    refine polyListFlatMap _ fun sym _ => ?_
    exact polySingleClause (polyLitConst
      (polyCVar V p polyAfterFrame (polyConst (encodeNat 0)) ((vE V).kc V.tm.k₀) hDepth sym) false)
  have hAlo := polyPairClause
    (polyLitConst (polyCVar V p polyAfterFrame (polyConst (encodeNat 0)) ((vE V).kc V.tm.k₀)
      hDepth (cWit V false)) true)
    (polyLitConst (polyCVar V p polyAfterFrame (polyConst (encodeNat 0)) ((vE V).kc V.tm.k₀)
      hDepth (cWit V true)) true)
  have hAmo := polyPairClause
    (polyLitConst (polyCVar V p polyAfterFrame (polyConst (encodeNat 0)) ((vE V).kc V.tm.k₀)
      hDepth (cWit V false)) false)
    (polyLitConst (polyCVar V p polyAfterFrame (polyConst (encodeNat 0)) ((vE V).kc V.tm.k₀)
      hDepth (cWit V true)) false)
  exact polyAppend hZeros (polyAppend hAlo hAmo)

private theorem polyInitTail :
    IsPolyTime fun x : Bits =>
      bitEncode (initTailClauses V ((hPoly V p).eval x.length)
        ((mPoly p).eval x.length) ((tailPoly V p).eval x.length)) := by
  have hEq (x : Bits) :
      bitEncode (initTailClauses V ((hPoly V p).eval x.length)
        ((mPoly p).eval x.length) ((tailPoly V p).eval x.length)) =
      (List.range ((tailPoly V p).eval x.length)).flatMap fun q =>
        (List.range (vE V).g).flatMap fun s =>
          delimit (bitEncode ([((tabL V).cIdx ((hPoly V p).eval x.length) 0 ((vE V).kc V.tm.k₀)
            ((mPoly p).eval x.length + q) s, decide (s = 0))] : CNFClause)) := by
    unfold initTailClauses
    rw [bitEncode_list_flatMap]
    refine List.flatMap_congr fun q _ => ?_
    exact bitEncode_list_map _ _
  simp only [hEq]
  refine polyFlatMapRange (polySize (tailPoly V p)) ?_
  have hDepth : IsPolyTime fun s =>
      encodeNat ((mPoly p).eval (afterFrame s).length + (firstFrame s).length) :=
    polyAddNat (polyPolyNat polyAfterFrame (mPoly p)) (polyEncodeLen polyFirstFrame)
  refine polyListFlatMap (List.range (vE V).g) fun sym _ => ?_
  exact polySingleClause (polyLitConst
    (polyCVar V p polyAfterFrame (polyConst (encodeNat 0)) ((vE V).kc V.tm.k₀) hDepth sym) _)

private theorem polyTransLabel (i : ℕ) :
    IsPolyTime fun s =>
      bitEncode (transLabelClauses V ((hPoly V p).eval (afterFrame s).length)
        (firstFrame s).length i) := by
  have hx := polyAfterFrame
  have ht := polyEncodeLen polyFirstFrame
  have ht1 : IsPolyTime fun s => encodeNat ((firstFrame s).length + 1) :=
    polyAddNat ht (polyConst (encodeNat 1))
  have hPrem := polySitPremise V p hx ht i
  have hE (s : Bits) :
      bitEncode (transLabelClauses V ((hPoly V p).eval (afterFrame s).length)
        (firstFrame s).length i) =
      (List.range (vE V).A0).flatMap fun u =>
        delimit (bitEncode (sitPremise V ((hPoly V p).eval (afterFrame s).length)
            (firstFrame s).length i) ++
          delimit (bitEncode ((tabL V).xIdx ((hPoly V p).eval (afterFrame s).length)
            ((firstFrame s).length + 1) u, decide (u = (vE V).na i)))) := by
    unfold transLabelClauses
    rw [bitEncode_list_map]
    refine List.flatMap_congr fun u _ => ?_
    rw [bitEncode_list_append]
    change delimit (_ ++ (delimit _ ++ [])) = _
    simp
  simp only [hE]
  refine polyListFlatMap (List.range (vE V).A0) fun u _ => ?_
  have h := (polyAppend hPrem
    ((polyLitConst (polyXVar V p hx ht1 u) (decide (u = (vE V).na i))).comp polyDelimit)).comp
    polyDelimit
  simpa only [Function.comp_def] using h

private theorem polyPushed (i k : ℕ) :
    IsPolyTime fun s =>
      bitEncode (pushedClauses V ((hPoly V p).eval (afterFrame s).length)
        (firstFrame s).length i k) := by
  have hx := polyAfterFrame
  have ht := polyEncodeLen polyFirstFrame
  have ht1 : IsPolyTime fun s => encodeNat ((firstFrame s).length + 1) :=
    polyAddNat ht (polyConst (encodeNat 1))
  have hPrem := polySitPremise V p hx ht i
  have hE (s : Bits) :
      bitEncode (pushedClauses V ((hPoly V p).eval (afterFrame s).length)
        (firstFrame s).length i k) =
      (List.range ((vE V).pl i k)).flatMap fun j =>
        (List.range (vE V).g).flatMap fun sym =>
          delimit (bitEncode (sitPremise V ((hPoly V p).eval (afterFrame s).length)
              (firstFrame s).length i) ++
            delimit (bitEncode ((tabL V).cIdx ((hPoly V p).eval (afterFrame s).length)
              ((firstFrame s).length + 1) k j sym, decide (sym = (vE V).pu i k j)))) := by
    unfold pushedClauses
    rw [bitEncode_list_flatMap]
    refine List.flatMap_congr fun j _ => ?_
    rw [bitEncode_list_map]
    refine List.flatMap_congr fun sym _ => ?_
    rw [bitEncode_list_append]
    change delimit (_ ++ (delimit _ ++ [])) = _
    simp
  simp only [hE]
  refine polyListFlatMap (List.range ((vE V).pl i k)) fun j _ => ?_
  refine polyListFlatMap (List.range (vE V).g) fun sym _ => ?_
  have h := (polyAppend hPrem
    ((polyLitConst (polyCVar V p hx ht1 k (polyConst (encodeNat j)) sym)
      (decide (sym = (vE V).pu i k j))).comp polyDelimit)).comp polyDelimit
  simpa only [Function.comp_def] using h

private theorem polyShift (i k : ℕ) :
    IsPolyTime fun s =>
      bitEncode (shiftClauses V p (afterFrame s).length (firstFrame s).length i k) := by
  have hE (s : Bits) :
      bitEncode (shiftClauses V p (afterFrame s).length (firstFrame s).length i k) =
      (List.range ((shiftBoundPoly V p i k).eval (afterFrame s).length)).flatMap fun u =>
        (List.range (vE V).g).flatMap fun sym =>
          delimit (bitEncode (sitPremise V ((hPoly V p).eval (afterFrame s).length)
              (firstFrame s).length i) ++
            (delimit (bitEncode ((tabL V).cIdx ((hPoly V p).eval (afterFrame s).length)
                (firstFrame s).length k (u + (vE V).cn i k) sym, false)) ++
             delimit (bitEncode ((tabL V).cIdx ((hPoly V p).eval (afterFrame s).length)
                ((firstFrame s).length + 1) k (u + (vE V).pl i k) sym, true)))) ++
          delimit (bitEncode (sitPremise V ((hPoly V p).eval (afterFrame s).length)
              (firstFrame s).length i) ++
            (delimit (bitEncode ((tabL V).cIdx ((hPoly V p).eval (afterFrame s).length)
                (firstFrame s).length k (u + (vE V).cn i k) sym, true)) ++
             delimit (bitEncode ((tabL V).cIdx ((hPoly V p).eval (afterFrame s).length)
                ((firstFrame s).length + 1) k (u + (vE V).pl i k) sym, false)))) := by
    unfold shiftClauses
    rw [bitEncode_list_flatMap]
    refine List.flatMap_congr fun u _ => ?_
    rw [bitEncode_list_flatMap]
    refine List.flatMap_congr fun sym _ => ?_
    change delimit (bitEncode (_ ++ _)) ++ (delimit (bitEncode (_ ++ _)) ++ []) = _
    simp only [bitEncode_list_append, List.append_nil]
    change delimit (_ ++ (delimit _ ++ (delimit _ ++ []))) ++
      delimit (_ ++ (delimit _ ++ (delimit _ ++ []))) = _
    simp
  simp only [hE]
  refine polyFlatMapRange (polyAfterFrame.comp (polySize (shiftBoundPoly V p i k))) ?_
  have hx2 := polyAfterFrame.comp polyAfterFrame
  have ht2 := polyEncodeLen (polyAfterFrame.comp polyFirstFrame)
  have ht2' : IsPolyTime fun z => encodeNat ((firstFrame (afterFrame z)).length + 1) :=
    polyAddNat ht2 (polyConst (encodeNat 1))
  have hu2 := polyEncodeLen polyFirstFrame
  have hPrem2 := polySitPremise V p hx2 ht2 i
  have hUc := polyAddNat hu2 (polyConst (encodeNat ((vE V).cn i k)))
  have hUp := polyAddNat hu2 (polyConst (encodeNat ((vE V).pl i k)))
  refine polyListFlatMap (List.range (vE V).g) fun sym _ => ?_
  have hC1 := (polyAppend hPrem2 (polyAppend
    ((polyLitConst (polyCVar V p hx2 ht2 k hUc sym) false).comp polyDelimit)
    ((polyLitConst (polyCVar V p hx2 ht2' k hUp sym) true).comp polyDelimit))).comp polyDelimit
  have hC2 := (polyAppend hPrem2 (polyAppend
    ((polyLitConst (polyCVar V p hx2 ht2 k hUc sym) true).comp polyDelimit)
    ((polyLitConst (polyCVar V p hx2 ht2' k hUp sym) false).comp polyDelimit))).comp polyDelimit
  simpa only [Function.comp_def] using polyAppend hC1 hC2

private theorem polyOverflow (i k : ℕ) :
    IsPolyTime fun s =>
      bitEncode (overflowClauses V p (afterFrame s).length (firstFrame s).length i k) := by
  have hx := polyAfterFrame
  have ht := polyEncodeLen polyFirstFrame
  have ht1 : IsPolyTime fun s => encodeNat ((firstFrame s).length + 1) :=
    polyAddNat ht (polyConst (encodeNat 1))
  have hPrem := polySitPremise V p hx ht i
  have hE (s : Bits) :
      bitEncode (overflowClauses V p (afterFrame s).length (firstFrame s).length i k) =
      (List.range ((vE V).cn i k - (vE V).pl i k)).flatMap fun r =>
        (List.range (vE V).g).flatMap fun sym =>
          delimit (bitEncode (sitPremise V ((hPoly V p).eval (afterFrame s).length)
              (firstFrame s).length i) ++
            delimit (bitEncode ((tabL V).cIdx ((hPoly V p).eval (afterFrame s).length)
              ((firstFrame s).length + 1) k ((ovBasePoly V p i k).eval (afterFrame s).length + r)
              sym, decide (sym = 0)))) := by
    unfold overflowClauses
    rw [bitEncode_list_flatMap]
    refine List.flatMap_congr fun r _ => ?_
    rw [bitEncode_list_map]
    refine List.flatMap_congr fun sym _ => ?_
    rw [bitEncode_list_append]
    change delimit (_ ++ (delimit _ ++ [])) = _
    simp
  simp only [hE]
  refine polyListFlatMap (List.range ((vE V).cn i k - (vE V).pl i k)) fun r _ => ?_
  refine polyListFlatMap (List.range (vE V).g) fun sym _ => ?_
  have hDepth := polyAddNat (polyPolyNat hx (ovBasePoly V p i k)) (polyConst (encodeNat r))
  have h := (polyAppend hPrem
    ((polyLitConst (polyCVar V p hx ht1 k hDepth sym) (decide (sym = 0))).comp polyDelimit)).comp
    polyDelimit
  simpa only [Function.comp_def] using h

private theorem polyTrans :
    IsPolyTime fun x : Bits => bitEncode (transClauses V p x.length) := by
  have hEq (x : Bits) : bitEncode (transClauses V p x.length) =
      (List.range ((List.replicate ((tPoly V p).eval x.length) false).length)).flatMap fun t =>
        (List.range (vE V).N).flatMap fun i =>
          bitEncode (transLabelClauses V ((hPoly V p).eval x.length) t i) ++
            (List.range (vE V).KK).flatMap fun k =>
              bitEncode (pushedClauses V ((hPoly V p).eval x.length) t i k) ++
                bitEncode (shiftClauses V p x.length t i k) ++
                bitEncode (overflowClauses V p x.length t i k) := by
    rw [List.length_replicate]
    dsimp only [transClauses]
    rw [bitEncode_list_flatMap]
    refine List.flatMap_congr fun t _ => ?_
    rw [bitEncode_list_flatMap]
    refine List.flatMap_congr fun i _ => ?_
    rw [bitEncode_list_append, bitEncode_list_flatMap]
    refine congrArg (bitEncode (transLabelClauses V ((hPoly V p).eval x.length) t i) ++ ·) ?_
    refine List.flatMap_congr fun k _ => ?_
    rw [bitEncode_list_append, bitEncode_list_append]
  have hBody : IsPolyTime fun s =>
      (List.range (vE V).N).flatMap fun i =>
        bitEncode (transLabelClauses V ((hPoly V p).eval (afterFrame s).length)
            (firstFrame s).length i) ++
          (List.range (vE V).KK).flatMap fun k =>
            bitEncode (pushedClauses V ((hPoly V p).eval (afterFrame s).length)
                (firstFrame s).length i k) ++
              bitEncode (shiftClauses V p (afterFrame s).length (firstFrame s).length i k) ++
              bitEncode (overflowClauses V p (afterFrame s).length (firstFrame s).length i k) := by
    refine polyListFlatMap (List.range (vE V).N) fun i _ => ?_
    refine polyAppend (polyTransLabel V p i) ?_
    refine polyListFlatMap (List.range (vE V).KK) fun k _ => ?_
    exact polyAppend (polyAppend (polyPushed V p i k) (polyShift V p i k)) (polyOverflow V p i k)
  have hMain := polyFlatMapRange
    (f := fun x t =>
      (List.range (vE V).N).flatMap fun i =>
        bitEncode (transLabelClauses V ((hPoly V p).eval x.length) t i) ++
          (List.range (vE V).KK).flatMap fun k =>
            bitEncode (pushedClauses V ((hPoly V p).eval x.length) t i k) ++
              bitEncode (shiftClauses V p x.length t i k) ++
              bitEncode (overflowClauses V p x.length t i k))
    (polySize (tPoly V p)) hBody
  simpa only [hEq, List.length_replicate] using hMain

private theorem polyAccept :
    IsPolyTime fun x : Bits =>
      bitEncode (acceptClauses V ((hPoly V p).eval x.length) ((tPoly V p).eval x.length)) := by
  have hT := polyPolyNat polyId (tPoly V p)
  have h1 := polySingleClause (polyLitConst (polyXVar V p polyId hT (vE V).acode) true)
  have h2 := polySingleClause (polyLitConst
    (polyCVar V p polyId hT ((vE V).kc V.tm.k₁) (polyConst (encodeNat 0))
      ((vE V).enc V.tm.k₁ (vacc V))) true)
  have hEq (x : Bits) :
      bitEncode (acceptClauses V ((hPoly V p).eval x.length) ((tPoly V p).eval x.length)) =
      delimit (bitEncode ([((tabL V).xIdx ((hPoly V p).eval x.length) ((tPoly V p).eval x.length)
        (vE V).acode, true)] : CNFClause)) ++
      delimit (bitEncode ([((tabL V).cIdx ((hPoly V p).eval x.length) ((tPoly V p).eval x.length)
        ((vE V).kc V.tm.k₁) 0 ((vE V).enc V.tm.k₁ (vacc V)), true)] : CNFClause)) := by
    unfold acceptClauses
    change delimit _ ++ (delimit _ ++ []) = _
    simp
  simp only [hEq]
  exact polyAppend h1 h2

private noncomputable def redQuery (x : Bits) : Bits :=
  bitEncode (List.replicate ((vPoly V p).eval x.length) false, tableauCNF V p x)

private theorem isPolyTime_redQuery : IsPolyTime (redQuery V p) := by
  have hCNF : IsPolyTime fun x : Bits => bitEncode (tableauCNF V p x) := by
    have hEq (x : Bits) : bitEncode (tableauCNF V p x) =
        bitEncode (initLabelClauses V ((hPoly V p).eval x.length)) ++
        bitEncode (initOtherClauses V ((hPoly V p).eval x.length)) ++
        bitEncode (initInputClauses V ((hPoly V p).eval x.length) x) ++
        bitEncode (initSepClauses V ((hPoly V p).eval x.length) x.length) ++
        bitEncode (initCertClauses V ((hPoly V p).eval x.length) x.length (p.eval x.length)) ++
        bitEncode (initTailClauses V ((hPoly V p).eval x.length)
          ((mPoly p).eval x.length) ((tailPoly V p).eval x.length)) ++
        bitEncode (transClauses V p x.length) ++
        bitEncode (acceptClauses V ((hPoly V p).eval x.length) ((tPoly V p).eval x.length)) := by
      simp [tableauCNF, bitEncode_list_append]
    simp only [hEq]
    exact polyAppend (polyAppend (polyAppend (polyAppend (polyAppend (polyAppend
      (polyAppend (polyInitLabel V p) (polyInitOther V p)) (polyInitInput V p))
      (polyInitSep V p)) (polyInitCert V p)) (polyInitTail V p)) (polyTrans V p)) (polyAccept V p)
  have hUnary : IsPolyTime fun x : Bits =>
      bitEncode (List.replicate ((vPoly V p).eval x.length) false) :=
    (polySize (vPoly V p)).comp polyEncode
  exact polyPack hUnary hCNF

private theorem countSatFun_redQuery (x : Bits) :
    countSatFun (redQuery V p x) =
      Set.ncard {w : Fin (p.eval x.length) → Bool | fv (x, List.ofFn w) = true} := by
  unfold countSatFun redQuery
  rw [bitDecode_bitEncode]
  dsimp only
  have hVars : ∀ clause ∈ tableauCNF V p x, ∀ l ∈ clause,
      l.1 < (List.replicate ((vPoly V p).eval x.length) false).length := by
    simpa only [List.length_replicate] using tableauCNF_vars_lt V p x
  rw [ite_eq_left hVars]
  let e : (Fin (List.replicate ((vPoly V p).eval x.length) false).length → Bool) ≃
      (Fin ((vPoly V p).eval x.length) → Bool) :=
    Equiv.arrowCongr (finCongr (List.length_replicate ..)) (Equiv.refl Bool)
  have hSetEq :
      {a : Fin (List.replicate ((vPoly V p).eval x.length) false).length → Bool |
        (tableauCNF V p x).Satisfies
          (fun v => if h : v < (List.replicate ((vPoly V p).eval x.length) false).length
            then a ⟨v, h⟩ else false)} =
      (fun w => e.symm (asgOf V p x w)) ''
        {w : Fin (p.eval x.length) → Bool | fv (x, List.ofFn w) = true} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    have hExt (a : Fin (List.replicate ((vPoly V p).eval x.length) false).length → Bool) :
        (fun v => if h : v < (List.replicate ((vPoly V p).eval x.length) false).length
          then a ⟨v, h⟩ else false) = extAsg (e a) := by
      funext v
      by_cases hv : v < (vPoly V p).eval x.length
      · simp [extAsg, e, hv]
      · simp [extAsg, hv]
    constructor
    · intro ha
      rw [hExt] at ha
      obtain ⟨w, hw, heq⟩ := eq_asgOf_of_satisfies V p x (e a) ha
      refine ⟨w, hw, ?_⟩
      rw [← heq, Equiv.symm_apply_apply]
    · rintro ⟨w, hw, rfl⟩
      rw [hExt, Equiv.apply_symm_apply]
      exact asgOf_satisfies V p x w hw
  rw [hSetEq]
  exact Set.ncard_image_of_injective _ (e.symm.injective.comp (asgOf_injective V p x))

end Tableau

-- Wrapping the parsimonious reduction into a 1-query oracle machine.

private def oracleFinal (p : Bits × List (Bits × ℕ)) : ℕ :=
  match p.2 with
  | (_, ans) :: _ => ans
  | [] => 0

private theorem isPolyTime_oracleFinal : IsPolyTime oracleFinal := by
  apply polyEncoded (polyAfterFrame.comp (polyFirstFrame.comp polyAfterFrame))
  rintro ⟨x, hist⟩
  change afterFrame (firstFrame (afterFrame (delimit (bitEncode x) ++ bitEncode hist))) =
    bitEncode (oracleFinal (x, hist))
  rw [afterFrame_delimit]
  cases hist with
  | nil => rfl
  | cons hd tl =>
    rcases hd with ⟨q, ans⟩
    change afterFrame (firstFrame (delimit (delimit (bitEncode q) ++ bitEncode ans) ++
      bitEncode tl)) = bitEncode ans
    simp

private theorem isPolyTime_fstHistory :
    IsPolyTime (Prod.fst : Bits × List (Bits × ℕ) → Bits) := by
  apply polyEncoded polyFirstFrame
  rintro ⟨x, hist⟩
  exact firstFrame_delimit (bitEncode x) (bitEncode hist)

private theorem countSatFun_sharpP_hard_of_machine {R : Bits × Bits → Bool}
    (V : TM2ComputableInPolyTime Cslib.Complexity.DenseSAT.Verifier.pairEncode
      (fun b : Bool => [b]) R)
    (p : Polynomial ℕ) (g : Bits → ℕ)
    (hg : ∀ x, g x = Set.ncard {w : Fin (p.eval x.length) → Bool | R (x, List.ofFn w) = true}) :
    ∃ p' q : Polynomial ℕ,
      ∃ nextQ : Bits × List (Bits × ℕ) → Bits,
      ∃ final : Bits × List (Bits × ℕ) → ℕ,
      IsPolyTime nextQ ∧ IsPolyTime final ∧
      ∀ x, g x = evalOracle (q.eval x.length) nextQ final countSatFun x (p'.eval x.length) [] := by
  have hRed : IsPolyTime (redQuery V p) := isPolyTime_redQuery V p
  obtain ⟨qCap, hqCap⟩ := hRed.length_bound
  refine ⟨Polynomial.C 1, qCap, fun s => redQuery V p s.1, oracleFinal,
    isPolyTime_fstHistory.comp hRed, isPolyTime_oracleFinal, fun x => ?_⟩
  rw [Polynomial.eval_C, evalOracle]
  simp only [hqCap x, ↓reduceIte, List.nil_append, evalOracle, oracleFinal]
  rw [countSatFun_redQuery V p x, hg x]

private theorem countSatFun_sharpP_hard :
    ∀ g ∈ SharpP, ∃ p q : Polynomial ℕ,
      ∃ nextQ : Bits × List (Bits × ℕ) → Bits,
      ∃ final : Bits × List (Bits × ℕ) → ℕ,
      IsPolyTime nextQ ∧ IsPolyTime final ∧
      ∀ x, g x = evalOracle (q.eval x.length) nextQ final countSatFun x (p.eval x.length) [] := by
  rintro g ⟨p, R, ⟨V₀⟩, hg⟩
  exact countSatFun_sharpP_hard_of_machine
    (TM2Composition.compComputable Cslib.Complexity.DenseSAT.ToCanonical.computable V₀) p g hg

end Proof

/-- **Counting SAT is #P-complete.** The function counting the satisfying assignments of a CNF
formula is $\#P$-complete: it lies in $\#P$, and every function in $\#P$ is computed from it by
a polynomial-time oracle machine.

Source: L. G. Valiant, "The complexity of enumeration and
reliability problems", SIAM Journal on Computing 8 (1979), 410-421. -/
public theorem count_sat_sharpP_complete :
    SharpPComplete countSatFun :=
  ⟨countSatFun_mem_sharpP, countSatFun_sharpP_hard⟩

end MetaMathlibExt.Complexity.KeyTheorems.CountSATSharpPComplete
