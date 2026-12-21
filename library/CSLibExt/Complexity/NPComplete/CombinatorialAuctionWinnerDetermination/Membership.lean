/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CombinatorialAuctionWinnerDeterminationDefs
public import CSLibExt.Computability.Complexity.Defs

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.Knapsack
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.BinaryNatEncoding
import MathlibExt.Computability.TuringMachine.Composition
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# COMBINATORIAL AUCTION WINNER DETERMINATION belongs to NP

A certificate for an instance `x` is a mask with one bit per bid, true at the accepted bids,
followed by a KNAPSACK certificate; it has length at most `2 |x| + 1 + p(|x|)`, where `p` bounds
the KNAPSACK certificates.

The verifier reads `x` as a raw bit string and checks that it splits into the number `m` of items,
the bids and the target `K`. It scans the bids one at a time (`IsPolyTime.iterate` of a
polynomial-time step on a raw state). For each bid it checks with the GRAPH COLORING certificate
check `GraphColoring.Verification.gcCheck` that the items of the bid are distinct and below `m`,
and it collects the items and prices of the accepted bids. It then checks the same way that the
collected items are distinct, which makes the accepted bids pairwise disjoint. Last, it checks that
the accepted prices sum to at least `K` with the KNAPSACK verifier of
`Knapsack.knapsack_npComplete`, on the KNAPSACK instance whose items have weight `0` and the
accepted prices as values, with capacity `0` and target `K`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CombinatorialAuctionWinnerDetermination

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polySize polyLengthLe)
open Computability (decodeNat)

/-! ### Polynomial-time maps on raw bit strings -/

private theorem polyId : IsPolyTime (fun x : List Bool => x) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private theorem polyPairOf {f g : List Bool → List Bool} (hf : IsPolyTime f)
    (hg : IsPolyTime g) : IsPolyTime (fun x => (f x, g x)) :=
  ((isPolyTime_dup.comp hg.map_fst).comp isPolyTime_swap).comp hf.map_fst

private theorem bitEncode_bits_append (x y : List Bool) :
    bitEncode (x ++ y) = bitEncode x ++ bitEncode y := by
  change (((x ++ y).map bitEncode).map delimit).flatten =
    ((x.map bitEncode).map delimit).flatten ++ ((y.map bitEncode).map delimit).flatten
  simp

private theorem length_bitEncode_bits (x : List Bool) : (bitEncode x).length = 3 * x.length := by
  change (((x.map bitEncode).map delimit).flatten).length = _
  induction x with
  | nil => rfl
  | cons b x ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit,
      List.length_cons] at ih ⊢
    change 2 * 1 + 1 + _ = _
    omega

private theorem polyToRaw : IsPolyTime (fun q : List Bool × List Bool => delimit q.1 ++ q.2) := by
  have hc : IsPolyTime (fun q : List Bool × List Bool => q.1 ++ q.2) := by
    apply polyEncoded (polyField true true)
    rintro ⟨x, y⟩
    change field true true (delimit (bitEncode x) ++ bitEncode y) = bitEncode (x ++ y)
    rw [field_delimit, bitEncode_bits_append]
    simp
  exact polyDelimit.map_fst.comp hc

private def gateStep : Option Bool → Bool → Option Bool × List Bool
  | none, c => (some c, [])
  | some g, c => (some g, if g then [c] else [])

/-- The tail of `b :: l` when `b` is true, and the empty string otherwise. -/
private def gate : List Bool → List Bool := scan gateStep (fun _ => []) none

private theorem gate_cons (b : Bool) (l : List Bool) : gate (b :: l) = if b then l else [] := by
  have keep : ∀ (g : Bool) (l : List Bool),
      scan gateStep (fun _ => []) (some g) l = if g then l else [] := by
    intro g l
    induction l with
    | nil => cases g <;> rfl
    | cons c l ih => cases g <;> simp_all [scan, gateStep]
  simp [gate, scan, gateStep, keep]

private theorem polyIte {p : List Bool → Bool} {f : List Bool → List Bool}
    (hp : IsPolyTime p) (hf : IsPolyTime f) :
    IsPolyTime (fun s => if p s then f s else []) := by
  convert (polyAppend (hp.comp isPolyTime_singleton) hf).comp
    (polyScan gateStep (fun _ => []) none) using 1
  funext s
  exact (gate_cons (p s) (f s)).symm

private theorem polyAnd {p q : List Bool → Bool} (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime (fun s => p s && q s) :=
  IsPolyTime.combine Bool.and hp hq

private theorem polyNot {p : List Bool → Bool} (hp : IsPolyTime p) :
    IsPolyTime (fun s => !p s) :=
  IsPolyTime.combine (fun a _ => !a) hp hp

private theorem scan_nonempty (s : List Bool) :
    scan (fun _ _ => (true, [])) (fun q => [q]) false s = [!s.isEmpty] := by
  have h : ∀ t : List Bool, scan (fun _ _ => (true, [])) (fun q => [q]) true t = [true] := by
    intro t
    induction t with
    | nil => rfl
    | cons b t ih => simpa [scan] using ih
  cases s with
  | nil => rfl
  | cons b s => simpa [scan] using h s

private theorem polyNonempty : IsPolyTime (fun s : List Bool => !s.isEmpty) := by
  apply polyDecode
  have h : scan (fun (_ : Bool) (_ : Bool) => (true, ([] : List Bool))) (fun q => [q]) false =
      fun s => bitEncode (!s.isEmpty) := funext scan_nonempty
  exact h ▸ polyScan _ _ _

private theorem polyHead : IsPolyTime (fun s : List Bool => s.headD false) :=
  isPolyTime_dup.comp (isPolyTime_heads fun a _ => a)

private def tailStep (seen b : Bool) : Bool × List Bool := (true, if seen then [b] else [])

private theorem polyTail : IsPolyTime (fun s : List Bool => s.tail) := by
  have h : ∀ t, scan tailStep (fun _ => []) true t = t := by
    intro t
    induction t with
    | nil => rfl
    | cons b t ih => simp [scan, tailStep, ih]
  convert polyScan tailStep (fun _ => []) false using 1
  funext s
  cases s with
  | nil => rfl
  | cons b s => simp [scan, tailStep, h]

private theorem polyCons (b : Bool) {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun s => b :: f s) :=
  polyAppend (polyConst [b]) hf

/-! ### The state of the bid scan -/

/-- The suffix of a raw string after its first `k` frames. -/
private def suf : ℕ → List Bool → List Bool
  | 0, s => s
  | k + 1, s => suf k (field false true s)

/-- The payload of the frame after the first `k` frames. -/
private def fld (k : ℕ) (s : List Bool) : List Bool := field true false (suf k s)

private theorem polySuf (k : ℕ) : IsPolyTime (suf k) := by
  induction k with
  | zero => exact polyId
  | succ k ih => exact (polyField false true).comp ih

private theorem polyFld (k : ℕ) : IsPolyTime (fld k) :=
  (polySuf k).comp (polyField true false)

/-- The state: the raw item bound `m`, the unread mask, the failure log, the items of the
selected bids, the unread bids, and the knapsack items of the selected bids. -/
private def lay (mR MR FR IA BR KA : List Bool) : List Bool :=
  delimit mR ++ (delimit MR ++ (delimit FR ++ (delimit IA ++ (delimit BR ++ KA))))

private theorem fld_lay (mR MR FR IA BR KA : List Bool) :
    fld 0 (lay mR MR FR IA BR KA) = mR ∧ fld 1 (lay mR MR FR IA BR KA) = MR ∧
      fld 2 (lay mR MR FR IA BR KA) = FR ∧ fld 3 (lay mR MR FR IA BR KA) = IA ∧
      fld 4 (lay mR MR FR IA BR KA) = BR ∧ suf 5 (lay mR MR FR IA BR KA) = KA := by
  simp [fld, suf, lay, field_delimit]

private theorem polyLay {a b c d e f : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) (hc : IsPolyTime c) (hd : IsPolyTime d) (he : IsPolyTime e)
    (hf : IsPolyTime f) : IsPolyTime (fun s => lay (a s) (b s) (c s) (d s) (e s) (f s)) :=
  polyAppend (ha.comp polyDelimit) <| polyAppend (hb.comp polyDelimit) <|
    polyAppend (hc.comp polyDelimit) <| polyAppend (hd.comp polyDelimit) <|
      polyAppend (he.comp polyDelimit) hf

/-! ### Distinct items below a bound, through the GRAPH COLORING check -/

/-- For framed raw numbers `p`, the frames `delimit (delimit (true :: p))`: the encodings of the
pairs `(2 p + 1, 0)`. -/
private def colorEdges : List Bool → List Bool :=
  blocks [true, true, true, true] (fun b => [true, true, true, b]) (fun _ => [true, false, false])

/-- Range and distinctness check for a sequence `I` of framed naturals with raw bound `mR`.
For `m` decoded from `mR`, run the GRAPH COLORING check of `(2 m + 1, E, 2 m + 1)` with
certificate `E`, where `E` lists `(2 p + 1, 0)` for the numbers `p` in the frames of `I`. -/
public def gcOK (mR I : List Bool) : Bool :=
  GraphColoring.Verification.gcCheck
    (delimit (true :: mR) ++ (delimit (colorEdges I) ++ (true :: mR))) (colorEdges I)

/-- The distinctness and range check on raw frames takes polynomial time when its bound and
frame string are polynomial-time functions of the input bit string. -/
public theorem polyGcOK {m i : List Bool → List Bool} (hm : IsPolyTime m) (hi : IsPolyTime i) :
    IsPolyTime (fun s => gcOK (m s) (i s)) := by
  have he : IsPolyTime (fun s => colorEdges (i s)) := hi.comp (polyBlocks _ _ _)
  have hx : IsPolyTime (fun s =>
      delimit (true :: m s) ++ (delimit (colorEdges (i s)) ++ (true :: m s))) :=
    polyAppend ((polyCons true hm).comp polyDelimit)
      (polyAppend (he.comp polyDelimit) (polyCons true hm))
  exact (polyPairOf hx he).comp GraphColoring.Verification.isPolyTime_gcCheck

/-! ### One step of the bid scan -/

/-- The check of one raw bid `b`: it splits as `delimit I ++ p`, `I` is a list of frames, and the
numbers of `I` are distinct and below the raw bound `mR`. -/
private def okBid (mR b : List Bool) : Bool :=
  gcOK mR (field true false b) && (undelimit b).isSome &&
    (undelimitBlocks (field true false b)).isSome

private def hdS (s : List Bool) : List Bool := field true false (fld 4 s)

private def okS (s : List Bool) : Bool := okBid (fld 0 s) (hdS s)

private def selS (s : List Bool) : Bool := (fld 1 s).headD false && okS s

/-- Read the first unread bid: log a failure if its check fails, and when the mask selects it and
the check passes, append its items and its knapsack item `(0, price)`. -/
private def stepRaw (s : List Bool) : List Bool :=
  lay (fld 0 s) (fld 1 s).tail (fld 2 s ++ if !okS s then [true] else [])
    (fld 3 s ++ if selS s then field true false (hdS s) else [])
    (field false true (fld 4 s))
    (suf 5 s ++ if selS s then delimit (false :: field false true (hdS s)) else [])

/-- A bid is left and `stepRaw` lengthens the state by at most two bits. The bound holds on every
well-formed state, and it makes `step` meet the length condition of `IsPolyTime.iterate`. -/
private def canStep (s : List Bool) : Bool :=
  !(fld 4 s).isEmpty && decide ((stepRaw s).length ≤ (s ++ [false, false]).length)

private def step (s : List Bool) : List Bool :=
  (if canStep s then stepRaw s else []) ++ if !canStep s then s else []

private theorem polyOkS : IsPolyTime okS := by
  have hh : IsPolyTime hdS := (polyFld 4).comp (polyField true false)
  have hi : IsPolyTime (fun s => field true false (hdS s)) := hh.comp (polyField true false)
  exact polyAnd (polyAnd (polyGcOK (polyFld 0) hi) (hh.comp polyUndelimitIsSome))
    (hi.comp polyUndelimitBlocksIsSome)

private theorem polyStepRaw : IsPolyTime stepRaw := by
  have hh : IsPolyTime hdS := (polyFld 4).comp (polyField true false)
  have hsel : IsPolyTime selS := polyAnd ((polyFld 1).comp polyHead) polyOkS
  refine polyLay (polyFld 0) ((polyFld 1).comp polyTail)
    (polyAppend (polyFld 2) (polyIte (polyNot polyOkS) (polyConst [true])))
    (polyAppend (polyFld 3) (polyIte hsel (hh.comp (polyField true false))))
    ((polyFld 4).comp (polyField false true))
    (polyAppend (polySuf 5) (polyIte hsel ?_))
  exact (polyCons false (hh.comp (polyField false true))).comp polyDelimit

private theorem polyStep : IsPolyTime step := by
  have hc : IsPolyTime canStep := by
    refine polyAnd ((polyFld 4).comp polyNonempty) ?_
    exact (polyPairOf (polyAppend polyId (polyConst [false, false])) polyStepRaw).comp
      polyLengthLe
  exact polyAppend (polyIte hc polyStepRaw) (polyIte (polyNot hc) polyId)

private theorem length_step (s : List Bool) : (step s).length ≤ s.length + 2 := by
  unfold step
  cases h : canStep s
  · simp
  · have := h
    simp only [canStep, Bool.and_eq_true, decide_eq_true_eq] at this
    simpa using this.2

/-! ### The bid scan on well-formed states -/

/-- The raw bid with framed raw items `r.1` and raw price `r.2`. -/
private def rbid (r : List (List Bool) × List Bool) : List Bool :=
  delimit (r.1.map delimit).flatten ++ r.2

private theorem okBid_rbid (mR : List Bool) (r : List (List Bool) × List Bool) :
    okBid mR (rbid r) = gcOK mR (r.1.map delimit).flatten := by
  simp [okBid, rbid, field_delimit, undelimitBlocks_flatten_delimit]

private theorem exists_rbid {mR b : List Bool} (h : okBid mR b = true) : ∃ r, b = rbid r := by
  simp only [okBid, Bool.and_eq_true, Option.isSome_iff_exists] at h
  obtain ⟨⟨-, ⟨⟨I, pR⟩, hb⟩⟩, ⟨ps, hps⟩⟩ := h
  rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hb] at hps ⊢
  rw [field_delimit] at hps
  simp only [↓reduceIte, Bool.false_eq_true, List.append_nil] at hps
  exact ⟨(ps, pR), by rw [rbid, ← Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hps]⟩

private theorem step_cons (mR MR FR IA b rest KA : List Bool) :
    step (lay mR MR FR IA (delimit b ++ rest) KA) =
      lay mR MR.tail (FR ++ if !okBid mR b then [true] else [])
        (IA ++ if MR.headD false && okBid mR b then field true false b else []) rest
        (KA ++ if MR.headD false && okBid mR b then
          delimit (false :: field false true b) else []) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := fld_lay mR MR FR IA (delimit b ++ rest) KA
  have hraw : stepRaw (lay mR MR FR IA (delimit b ++ rest) KA) =
      lay mR MR.tail (FR ++ if !okBid mR b then [true] else [])
        (IA ++ if MR.headD false && okBid mR b then field true false b else []) rest
        (KA ++ if MR.headD false && okBid mR b then
          delimit (false :: field false true b) else []) := by
    have hb : hdS (lay mR MR FR IA (delimit b ++ rest) KA) = b := by
      simp [hdS, h4, field_delimit]
    simp only [stepRaw, selS, okS, hb, h0, h1, h2, h3, h4, h5, field_delimit]
    simp
  have hlen : (stepRaw (lay mR MR FR IA (delimit b ++ rest) KA)).length ≤
      (lay mR MR FR IA (delimit b ++ rest) KA ++ [false, false]).length := by
    rw [hraw]
    cases hok : okBid mR b
    · simp only [lay, Bool.not_false, ↓reduceIte, Bool.and_false, Bool.false_eq_true,
        List.append_nil, List.length_append, length_delimit, List.length_tail,
        List.length_cons, List.length_nil]
      omega
    · obtain ⟨r, rfl⟩ := exists_rbid hok
      simp only [lay, rbid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.append_nil,
        Bool.and_true, field_delimit, List.length_append, length_delimit, List.length_tail,
        List.length_cons]
      split <;> simp <;> omega
  have hc : canStep (lay mR MR FR IA (delimit b ++ rest) KA) = true := by
    simp only [canStep, h4, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    exact ⟨by cases b <;> rfl, hlen⟩
  simp [step, hc, hraw]

private theorem step_nil (mR MR FR IA KA : List Bool) :
    step (lay mR MR FR IA [] KA) = lay mR MR FR IA [] KA := by
  have hc : canStep (lay mR MR FR IA [] KA) = false := by
    simp [canStep, (fld_lay mR MR FR IA [] KA).2.2.2.2.1]
  simp [step, hc]

/-- The failure log of a scan of the raw bids `bs` under the mask `w`. -/
private def fails (mR : List Bool) : List (List Bool) → List Bool → List Bool
  | [], _ => []
  | b :: bs, w => (if !okBid mR b then [true] else []) ++ fails mR bs w.tail

/-- The items of the selected bids that pass their check. -/
private def selI (mR : List Bool) : List (List Bool) → List Bool → List Bool
  | [], _ => []
  | b :: bs, w =>
    (if w.headD false && okBid mR b then field true false b else []) ++ selI mR bs w.tail

/-- The knapsack items `(0, price)` of the selected bids that pass their check. -/
private def selK (mR : List Bool) : List (List Bool) → List Bool → List Bool
  | [], _ => []
  | b :: bs, w =>
    (if w.headD false && okBid mR b then delimit (false :: field false true b) else []) ++
      selK mR bs w.tail

private theorem step_iterate (mR : List Bool) (bs : List (List Bool)) :
    ∀ (MR FR IA KA : List Bool) (N : ℕ), bs.length ≤ N →
      step^[N] (lay mR MR FR IA (bs.map delimit).flatten KA) =
        lay mR (MR.drop bs.length) (FR ++ fails mR bs MR) (IA ++ selI mR bs MR) []
          (KA ++ selK mR bs MR) := by
  induction bs with
  | nil =>
    intro MR FR IA KA N _
    simpa [fails, selI, selK] using Function.iterate_fixed (step_nil mR MR FR IA KA) N
  | cons b bs ih =>
    intro MR FR IA KA N hN
    obtain ⟨N, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by simp at hN; omega⟩
    rw [Function.iterate_succ_apply, List.map_cons, List.flatten_cons, step_cons,
      ih _ _ _ _ N (by simpa using hN)]
    simp [fails, selI, selK, List.drop_tail, List.append_assoc]

/-! ### The verifier -/

/-- On `delimit x ++ w`, the initial state: `x = delimit m ++ (delimit B ++ K)` gives the bound
`m` and the bids `B`, and the mask is the first frame of `w`. -/
private def initS (t : List Bool) : List Bool :=
  lay (field true false (field true false t)) (field true false (field false true t)) [] []
    (field true false (field false true (field true false t))) []

private def finS (t : List Bool) : List Bool :=
  step^[(bitEncode (initS t)).length + 1] (initS t)

/-- The raw instance splits into three fields and its bids into frames. -/
private def topOK (x : List Bool) : Bool :=
  (undelimit x).isSome && (undelimit (field false true x)).isSome &&
    (undelimitBlocks (field true false (field false true x))).isSome

/-- The KNAPSACK instance of the selected prices, with capacity `0` and target `K`. -/
private def knS (t : List Bool) : List Bool :=
  delimit (suf 5 (finS t)) ++
    (delimit [] ++ field false true (field false true (field true false t)))

/-- The KNAPSACK certificate: the rest of `w` after the mask. -/
private def w2S (t : List Bool) : List Bool := field false true (field false true t)

/-- The verifier on `delimit x ++ w`, for a KNAPSACK verifier `Rk` with witness bound `pk`. -/
private def checkT (pk : Polynomial ℕ) (Rk : List Bool × List Bool → Bool) (t : List Bool) :
    Bool :=
  topOK (field true false t) && (fld 2 (finS t)).isEmpty &&
    gcOK (fld 0 (finS t)) (fld 3 (finS t)) &&
    decide ((w2S t).length ≤ pk.eval (knS t).length) && Rk (knS t, w2S t)

private theorem polyFinS : IsPolyTime finS := by
  have hf := polyField true false
  have hs := polyField false true
  have hinit : IsPolyTime initS :=
    polyLay (hf.comp hf) (hs.comp hf) (polyConst []) (polyConst [])
      ((hf.comp hs).comp hf) (polyConst [])
  have hiter := IsPolyTime.iterate polyStep 6 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_step s
    omega)
  exact hinit.comp hiter

private theorem polyCheckT (pk : Polynomial ℕ) {Rk : List Bool × List Bool → Bool}
    (hRk : IsPolyTime Rk) : IsPolyTime (checkT pk Rk) := by
  have hf := polyField true false
  have hs := polyField false true
  have htop : IsPolyTime topOK :=
    polyAnd (polyAnd polyUndelimitIsSome (hs.comp polyUndelimitIsSome))
      ((hs.comp hf).comp polyUndelimitBlocksIsSome)
  have hkn : IsPolyTime knS :=
    polyAppend ((polyFinS.comp (polySuf 5)).comp polyDelimit)
      (polyAppend (polyConst (delimit [])) ((hf.comp hs).comp hs))
  have hw2 : IsPolyTime w2S := hs.comp hs
  have hlen : IsPolyTime (fun t => decide ((w2S t).length ≤ pk.eval (knS t).length)) := by
    convert (polyPairOf (hkn.comp (polySize pk)) hw2).comp polyLengthLe using 1
    funext t
    simp
  refine polyAnd (polyAnd (polyAnd (polyAnd (hf.comp htop) ?_) ?_) hlen)
    ((polyPairOf hkn hw2).comp hRk)
  · convert polyNot ((polyFinS.comp (polyFld 2)).comp polyNonempty) using 1
    funext t
    simp
  · exact polyGcOK (polyFinS.comp (polyFld 0)) (polyFinS.comp (polyFld 3))

private theorem finS_frames (mR KR w : List Bool) (bs : List (List Bool)) :
    finS (delimit (delimit mR ++ (delimit (bs.map delimit).flatten ++ KR)) ++ w) =
      lay mR ((field true false w).drop bs.length)
        (fails mR bs (field true false w)) (selI mR bs (field true false w)) []
        (selK mR bs (field true false w)) := by
  have hi : initS (delimit (delimit mR ++ (delimit (bs.map delimit).flatten ++ KR)) ++ w) =
      lay mR (field true false w) [] [] (bs.map delimit).flatten [] := by
    simp [initS, field_delimit]
  rw [finS, hi, step_iterate]
  · simp
  · rw [length_bitEncode_bits]
    have := length_le_length_flatten_delimit bs
    simp only [lay, List.length_append, length_delimit]
    omega

/-! ### Decoding -/

private theorem decodeNat_true_cons (p : List Bool) :
    decodeNat (true :: p) = 2 * decodeNat p + 1 := by
  by_cases hp : p = []
  · subst hp
    rfl
  · simp [Computability.decodeNat, Computability.decodeNum, Computability.decodePosNum, hp,
      PosNum.cast_bit1]
    omega

private theorem decode_nat (p : List Bool) : bitDecode (α := ℕ) p = some (decodeNat p) := rfl

private theorem decode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (x : List Bool) :
    bitDecode (α := α × β) x = (match undelimit x with
      | none => none
      | some (p, r) => match bitDecode (α := α) p, bitDecode (α := β) r with
        | some a, some b => some (a, b)
        | _, _ => none) := rfl

private theorem decode_pair_delimit {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {p r : List Bool} {a : α} {b : β} (ha : bitDecode p = some a) (hb : bitDecode r = some b) :
    bitDecode (α := α × β) (delimit p ++ r) = some (a, b) := by
  rw [decode_pair, undelimit_delimit]
  simp [ha, hb]

private theorem decode_pair_some {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {x : List Bool} {a : α} {b : β} (h : bitDecode (α := α × β) x = some (a, b)) :
    ∃ p r, x = delimit p ++ r ∧ bitDecode p = some a ∧ bitDecode r = some b := by
  rw [decode_pair] at h
  rcases hx : undelimit x with _ | ⟨p, r⟩
  · simp [hx] at h
  · rw [hx] at h
    refine ⟨p, r, (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hx, ?_⟩
    cases ha : bitDecode (α := α) p <;> cases hb : bitDecode (α := β) r <;> simp_all

private theorem decode_frames {ι α : Type} [BitstringEncoding α] (g : ι → List Bool)
    (f : ι → α) : ∀ ps : List ι, (∀ p ∈ ps, bitDecode (α := α) (g p) = some (f p)) →
      bitDecode (α := List α) (ps.map fun p => delimit (g p)).flatten = some (ps.map f)
  | [], _ => rfl
  | p :: ps, h => by
    rw [List.map_cons, List.flatten_cons, Cslib.Complexity.PolynomialEncoding.decode_list_delimit,
      h p (by simp), decode_frames g f ps (fun q hq => h q (by simp [hq]))]
    rfl

/-- Every successful list decoding comes from a list of frames. -/
private theorem decode_list_some {α : Type} [BitstringEncoding α] {x : List Bool}
    {as : List α} (h : bitDecode (α := List α) x = some as) :
    ∃ ps : List (List Bool), x = (ps.map delimit).flatten ∧
      List.Forall₂ (fun p a => bitDecode (α := α) p = some a) ps as := by
  obtain ⟨ps, hps, -⟩ := Option.bind_eq_some_iff.mp h
  have hx := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hps
  refine ⟨ps, hx, ?_⟩
  subst hx
  clear hps
  induction ps generalizing as with
  | nil =>
    change some [] = some as at h
    cases h
    exact List.Forall₂.nil
  | cons p ps ih =>
    rw [List.map_cons, List.flatten_cons,
      Cslib.Complexity.PolynomialEncoding.decode_list_delimit] at h
    obtain ⟨a, ha, h'⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨as', has, rfl⟩ := Option.map_eq_some_iff.mp h'
    exact List.Forall₂.cons ha (ih has)

/-! ### The GRAPH COLORING check on frames -/

private theorem delimit_delimit (p : List Bool) :
    delimit (delimit p) = p.flatMap (fun b => [true, true, true, b]) ++ [true, false, false] := by
  induction p with
  | nil => rfl
  | cons b p ih => simp [delimit, ih]

private theorem colorEdges_frames (ps : List (List Bool)) :
    colorEdges (ps.map delimit).flatten =
      (ps.map fun p => delimit (delimit (true :: p))).flatten := by
  induction ps with
  | nil => simp [colorEdges]
  | cons p ps ih =>
    simp only [colorEdges, List.map_cons, List.flatten_cons] at ih ⊢
    rw [blocks_frame, ih]
    simp [delimit, delimit_delimit]

private theorem ok_odd (m : ℕ) (as : List ℕ) :
    GraphColoring.Verification.ok (2 * m + 1) (2 * m + 1) (as.map fun a => (2 * a + 1, 0))
      (as.map fun a => (2 * a + 1, 0)) = true ↔ (∀ a ∈ as, a < m) ∧ as.Nodup := by
  have hr : GraphColoring.Verification.recs (as.map fun a => (2 * a + 1, 0))
      (as.map fun a => (2 * a + 1, 0)) = as.map fun a => (2 * a + 1, 0, 2 * a + 1, 0) := by
    simp [GraphColoring.Verification.recs]
  have hs (a : ℕ) : GraphColoring.Verification.single (2 * m + 1) (2 * m + 1)
      (2 * a + 1, 0, 2 * a + 1, 0) = true ↔ a < m := by
    rw [GraphColoring.Verification.single_iff]
    dsimp only
    omega
  have hp (a b : ℕ) : GraphColoring.Verification.pairOk (2 * a + 1, 0, 2 * a + 1, 0)
      (2 * b + 1, 0, 2 * b + 1, 0) = true ↔ a ≠ b := by
    rw [GraphColoring.Verification.pairOk_iff]
    dsimp only
    omega
  simp only [GraphColoring.Verification.ok, hr, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, hs, GraphColoring.Verification.allPairs_iff, List.pairwise_map, hp]
  simp [List.Nodup]

/-- The GRAPH COLORING check on the frames `ps` holds exactly when their numbers are distinct and
below the number of `mR`. -/
public theorem gcOK_frames (mR : List Bool) (ps : List (List Bool)) :
    gcOK mR (ps.map delimit).flatten = true ↔
      (∀ p ∈ ps, decodeNat p < decodeNat mR) ∧ (ps.map decodeNat).Nodup := by
  have hE : bitDecode (α := List (ℕ × ℕ)) (colorEdges (ps.map delimit).flatten) =
      some ((ps.map decodeNat).map fun a => (2 * a + 1, 0)) := by
    rw [colorEdges_frames, List.map_map]
    apply decode_frames (fun p => delimit (true :: p))
    intro p _
    have h := decode_nat (true :: p)
    rw [decodeNat_true_cons] at h
    rw [← List.append_nil (delimit (true :: p))]
    exact decode_pair_delimit h (decode_nat [])
  have hx : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit (true :: mR) ++ (delimit (colorEdges (ps.map delimit).flatten) ++ (true :: mR))) =
      some (2 * decodeNat mR + 1, (ps.map decodeNat).map (fun a => (2 * a + 1, 0)),
        2 * decodeNat mR + 1) := by
    rw [← decodeNat_true_cons]
    exact decode_pair_delimit (decode_nat _) (decode_pair_delimit hE (decode_nat _))
  have hc : gcOK mR (ps.map delimit).flatten =
      GraphColoring.Verification.ok (2 * decodeNat mR + 1) (2 * decodeNat mR + 1)
        ((ps.map decodeNat).map fun a => (2 * a + 1, 0))
        ((ps.map decodeNat).map fun a => (2 * a + 1, 0)) := by
    simp only [gcOK, GraphColoring.Verification.gcCheck, hx, hE]
  rw [hc, ok_odd]
  simp

/-! ### The scan on well-formed bids -/

/-- The raw items of the bids selected by a mask. -/
private def pickR : List (List (List Bool) × List Bool) → List Bool → List (List Bool)
  | [], _ => []
  | r :: rs, w => (if w.headD false then r.1 else []) ++ pickR rs w.tail

/-- The raw prices of the bids selected by a mask. -/
private def pickP : List (List (List Bool) × List Bool) → List Bool → List (List Bool)
  | [], _ => []
  | r :: rs, w => (if w.headD false then [r.2] else []) ++ pickP rs w.tail

private theorem selI_rbid (mR : List Bool) :
    ∀ (rs : List (List (List Bool) × List Bool)) (w : List Bool),
      (∀ r ∈ rs, okBid mR (rbid r) = true) →
        selI mR (rs.map rbid) w = ((pickR rs w).map delimit).flatten
  | [], _, _ => rfl
  | r :: rs, w, h => by
    have hr := h r (by simp)
    simp only [List.map_cons, selI, hr, Bool.and_true, pickR, List.map_append,
      List.flatten_append, selI_rbid mR rs w.tail (fun q hq => h q (by simp [hq]))]
    congr 1
    split <;> simp [rbid, field_delimit]

private theorem selK_rbid (mR : List Bool) :
    ∀ (rs : List (List (List Bool) × List Bool)) (w : List Bool),
      (∀ r ∈ rs, okBid mR (rbid r) = true) →
        selK mR (rs.map rbid) w = ((pickP rs w).map fun p => delimit (false :: p)).flatten
  | [], _, _ => rfl
  | r :: rs, w, h => by
    have hr := h r (by simp)
    simp only [List.map_cons, selK, hr, Bool.and_true, pickP, List.map_append,
      List.flatten_append, selK_rbid mR rs w.tail (fun q hq => h q (by simp [hq]))]
    congr 1
    split <;> simp [rbid, field_delimit]

private theorem length_selK (mR : List Bool) : ∀ (bs : List (List Bool)) (w : List Bool),
    (selK mR bs w).length ≤ ((bs.map delimit).flatten).length
  | [], _ => le_rfl
  | b :: bs, w => by
    have ih := length_selK mR bs w.tail
    simp only [selK, List.map_cons, List.flatten_cons, List.length_append]
    split
    · rename_i h
      obtain ⟨r, rfl⟩ := exists_rbid (Bool.and_eq_true _ _ ▸ h).2
      have e : field false true (rbid r) = r.2 := by simp [rbid, field_delimit]
      rw [e]
      simp only [rbid, length_delimit, List.length_append, List.length_cons]
      omega
    · simp only [List.length_nil, Nat.zero_add]
      omega

private theorem fails_eq_nil (mR : List Bool) : ∀ (bs : List (List Bool)) (w : List Bool),
    fails mR bs w = [] ↔ ∀ b ∈ bs, okBid mR b = true
  | [], _ => by simp [fails]
  | b :: bs, w => by
    rw [fails, List.append_eq_nil_iff, fails_eq_nil mR bs w.tail]
    cases h : okBid mR b <;> simp [h]

/-- The decoded bid of a raw bid. -/
private def dec (r : List (List Bool) × List Bool) : List ℕ × ℕ :=
  (r.1.map decodeNat, decodeNat r.2)

private theorem decode_rbid (r : List (List Bool) × List Bool) :
    bitDecode (α := List ℕ × ℕ) (rbid r) = some (dec r) :=
  decode_pair_delimit (decode_frames id decodeNat r.1 (fun p _ => decode_nat p)) (decode_nat _)

private theorem decode_inst (mR KR : List Bool) (rs : List (List (List Bool) × List Bool)) :
    bitDecode (α := CombinatorialAuctionWinnerDeterminationInstance)
      (delimit mR ++ (delimit ((rs.map rbid).map delimit).flatten ++ KR)) =
      some (decodeNat mR, rs.map dec, decodeNat KR) := by
  refine decode_pair_delimit (decode_nat _) (decode_pair_delimit ?_ (decode_nat _))
  rw [List.map_map]
  exact decode_frames rbid dec rs (fun r _ => decode_rbid r)

private theorem exists_raw {x : List Bool} {i : CombinatorialAuctionWinnerDeterminationInstance}
    (h : bitDecode x = some i) :
    ∃ (mR KR : List Bool) (rs : List (List (List Bool) × List Bool)),
      x = delimit mR ++ (delimit ((rs.map rbid).map delimit).flatten ++ KR) ∧
      i = (decodeNat mR, rs.map dec, decodeNat KR) := by
  obtain ⟨m, bids, K⟩ := i
  obtain ⟨mR, y, rfl, hm, hy⟩ := decode_pair_some h
  obtain ⟨BR, KR, rfl, hB, hK⟩ := decode_pair_some hy
  obtain ⟨bs, rfl, hbs⟩ := decode_list_some hB
  have hraw : ∀ (bs : List (List Bool)) (bids : List (List ℕ × ℕ)),
      List.Forall₂ (fun p a => bitDecode (α := List ℕ × ℕ) p = some a) bs bids →
        ∃ rs : List (List (List Bool) × List Bool), bs = rs.map rbid ∧ bids = rs.map dec := by
    intro bs bids hf
    induction hf with
    | nil => exact ⟨[], rfl, rfl⟩
    | @cons b a bs bids hb _ ih =>
      obtain ⟨rs, rfl, rfl⟩ := ih
      obtain ⟨a₁, a₂⟩ := a
      obtain ⟨I, pR, rfl, hI, hp⟩ := decode_pair_some hb
      obtain ⟨ps, rfl, -⟩ := decode_list_some hI
      have h₁ : bitDecode (α := List ℕ) (ps.map delimit).flatten = some (ps.map decodeNat) :=
        decode_frames id decodeNat ps (fun p _ => decode_nat p)
      have e₁ : ps.map decodeNat = a₁ := Option.some.inj (h₁.symm.trans hI)
      have e₂ : decodeNat pR = a₂ := Option.some.inj ((decode_nat pR).symm.trans hp)
      exact ⟨(ps, pR) :: rs, rfl, by simp [dec, e₁, e₂]⟩
  obtain ⟨rs, rfl, rfl⟩ := hraw bs bids hbs
  have e₁ : decodeNat mR = m := Option.some.inj ((decode_nat mR).symm.trans hm)
  have e₂ : decodeNat KR = K := Option.some.inj ((decode_nat KR).symm.trans hK)
  exact ⟨mR, KR, rs, rfl, by rw [e₁, e₂]⟩

/-! ### The KNAPSACK instance of the selected prices -/

private theorem decode_kn (KR : List Bool) (prs : List (List Bool)) :
    bitDecode (α := Knapsack.KnapsackInstance)
      (delimit ((prs.map fun p => delimit (false :: p)).flatten) ++ (delimit [] ++ KR)) =
      some (prs.map fun p => (0, decodeNat p), 0, decodeNat KR) := by
  refine decode_pair_delimit ?_ (decode_pair_delimit (decode_nat []) (decode_nat _))
  apply decode_frames (fun p => false :: p)
  intro p _
  exact decode_pair_delimit (p := []) (decode_nat []) (decode_nat p)

private theorem knapsackDec_iff {y : List Bool} {i : Knapsack.KnapsackInstance}
    (h : bitDecode y = some i) : Knapsack.knapsackDec y = true ↔ Knapsack.KnapsackFeasible i := by
  unfold Knapsack.knapsackDec
  rw [h]
  simp

private theorem knapsack_kn (KR : List Bool) (prs : List (List Bool)) :
    Knapsack.knapsackDec
      (delimit ((prs.map fun p => delimit (false :: p)).flatten) ++ (delimit [] ++ KR)) = true ↔
      decodeNat KR ≤ (prs.map decodeNat).sum := by
  have hsum : ((prs.map fun p => ((0 : ℕ), decodeNat p)).map Prod.snd) = prs.map decodeNat := by
    simp [List.map_map, Function.comp_def]
  rw [knapsackDec_iff (decode_kn KR prs), Knapsack.KnapsackFeasible]
  constructor
  · rintro ⟨chosen, hc, -, hv⟩
    have := (hc.map Prod.snd).sum_le_sum (fun _ _ => Nat.zero_le _)
    rw [hsum] at this
    dsimp only at hv
    omega
  · intro h
    refine ⟨_, List.Sublist.refl _, ?_, by rw [hsum]; exact h⟩
    simp [List.map_map, Function.comp_def]

/-! ### Selections by a mask -/

/-- The items of the bids selected by a mask. -/
private def pickI : List (List ℕ × ℕ) → List Bool → List ℕ
  | [], _ => []
  | b :: bs, w => (if w.headD false then b.1 else []) ++ pickI bs w.tail

/-- The total price of the bids selected by a mask. -/
private def pickS : List (List ℕ × ℕ) → List Bool → ℕ
  | [], _ => 0
  | b :: bs, w => (if w.headD false then b.2 else 0) + pickS bs w.tail

private theorem pickR_dec : ∀ (rs : List (List (List Bool) × List Bool)) (w : List Bool),
    (pickR rs w).map decodeNat = pickI (rs.map dec) w
  | [], _ => rfl
  | r :: rs, w => by
    simp only [pickR, List.map_cons, pickI, List.map_append, pickR_dec rs w.tail]
    split <;> simp [dec]

private theorem pickP_dec : ∀ (rs : List (List (List Bool) × List Bool)) (w : List Bool),
    ((pickP rs w).map decodeNat).sum = pickS (rs.map dec) w
  | [], _ => rfl
  | r :: rs, w => by
    simp only [pickP, List.map_cons, pickS, List.map_append, List.sum_append,
      pickP_dec rs w.tail]
    split <;> simp [dec]

private theorem mem_pickR : ∀ {rs : List (List (List Bool) × List Bool)} {w : List Bool}
    {p : List Bool}, p ∈ pickR rs w → ∃ r ∈ rs, p ∈ r.1
  | [], _, _, h => by simp [pickR] at h
  | r :: rs, w, p, h => by
    simp only [pickR, List.mem_append] at h
    rcases h with h | h
    · split at h
      · exact ⟨r, by simp, h⟩
      · simp at h
    · obtain ⟨q, hq, hp⟩ := mem_pickR h
      exact ⟨q, by simp [hq], hp⟩

/-- The positions selected by a mask. -/
private def sel (n : ℕ) (w : List Bool) : List (Fin n) :=
  (List.finRange n).filter fun j => w.getD j false

private theorem sel_succ (n : ℕ) (w : List Bool) :
    sel (n + 1) w = (if w.headD false then [0] else []) ++ (sel n w.tail).map Fin.succ := by
  unfold sel
  rw [List.finRange_succ, List.filter_cons, List.filter_map]
  have h0 : w.getD (0 : Fin (n + 1)) false = w.headD false := by cases w <;> rfl
  have hs : ((fun j : Fin (n + 1) => w.getD j false) ∘ Fin.succ) =
      fun j : Fin n => w.tail.getD j false := by
    funext j
    cases w <;> simp
  rw [h0, hs]
  split <;> simp_all

private theorem sel_nodup (n : ℕ) (w : List Bool) : (sel n w).Nodup :=
  (List.nodup_finRange n).filter _

private theorem pickI_eq : ∀ (bids : List (List ℕ × ℕ)) (w : List Bool),
    pickI bids w = (sel bids.length w).flatMap fun j => (bids.get j).1
  | [], _ => rfl
  | b :: bs, w => by
    change _ = (sel (bs.length + 1) w).flatMap fun j : Fin (bs.length + 1) => ((b :: bs).get j).1
    rw [sel_succ, List.flatMap_append, List.flatMap_map]
    simp only [pickI, pickI_eq bs w.tail, Fin.succ, List.get_cons_succ]
    split <;> simp

private theorem pickS_eq : ∀ (bids : List (List ℕ × ℕ)) (w : List Bool),
    pickS bids w = ((sel bids.length w).map fun j => (bids.get j).2).sum
  | [], _ => rfl
  | b :: bs, w => by
    change _ = ((sel (bs.length + 1) w).map fun j : Fin (bs.length + 1) => ((b :: bs).get j).2).sum
    rw [sel_succ, List.map_append, List.sum_append, List.map_map]
    simp only [pickS, pickS_eq bs w.tail, Function.comp_def, Fin.succ, List.get_cons_succ]
    split <;> simp

/-- A mask whose selected bids have distinct items and total price at least `K` gives a feasible
instance. -/
private theorem feasible_of_pick {m K : ℕ} {bids : List (List ℕ × ℕ)} {w : List Bool}
    (hn : (pickI bids w).Nodup) (hK : K ≤ pickS bids w) :
    CombinatorialAuctionWinnerDeterminationFeasible (m, bids, K) := by
  classical
  refine ⟨(sel bids.length w).toFinset, ?_, ?_⟩
  · intro i hi j hj hij
    rw [pickI_eq, List.nodup_flatMap] at hn
    have : Std.Symm (Function.onFun List.Disjoint fun j : Fin bids.length => (bids.get j).1) :=
      ⟨fun _ _ h => h.symm⟩
    exact List.disjoint_toFinset_iff_disjoint.mpr
      (hn.2.forall (List.mem_toFinset.mp (Finset.mem_coe.mp hi))
        (List.mem_toFinset.mp (Finset.mem_coe.mp hj)) hij)
  · change K ≤ ∑ j ∈ (sel bids.length w).toFinset, (bids.get j).2
    rw [List.sum_toFinset _ (sel_nodup _ _), ← pickS_eq]
    exact hK

/-- A feasible instance whose bids have distinct items has a mask of the length of its bid list
whose selected bids have distinct items and total price at least `K`. -/
private theorem pick_of_feasible {m K : ℕ} {bids : List (List ℕ × ℕ)}
    (hw : ∀ b ∈ bids, b.1.Nodup)
    (h : CombinatorialAuctionWinnerDeterminationFeasible (m, bids, K)) :
    ∃ w : List Bool, w.length = bids.length ∧ (pickI bids w).Nodup ∧ K ≤ pickS bids w := by
  classical
  obtain ⟨W, hd, hK⟩ := h
  let w := List.ofFn fun j : Fin bids.length => decide (j ∈ W)
  have hsel : (sel bids.length w).toFinset = W := by
    ext j
    simp [sel, w]
  refine ⟨w, by simp [w], ?_, ?_⟩
  · rw [pickI_eq, List.nodup_flatMap]
    refine ⟨fun j _ => hw _ (List.get_mem _ _), ?_⟩
    apply (sel_nodup _ _).pairwise_of_forall_ne
    intro i hi j hj hij
    have hi' : i ∈ W := hsel ▸ List.mem_toFinset.mpr hi
    have hj' : j ∈ W := hsel ▸ List.mem_toFinset.mpr hj
    exact List.disjoint_toFinset_iff_disjoint.mp
      (hd (Finset.mem_coe.mpr hi') (Finset.mem_coe.mpr hj') hij)
  · rw [pickS_eq, ← List.sum_toFinset _ (sel_nodup _ _), hsel]
    exact hK

/-! ### Membership in NP -/

private theorem field_fst (p r : List Bool) : field true false (delimit p ++ r) = p := by
  simp [field_delimit]

private theorem field_snd (p r : List Bool) : field false true (delimit p ++ r) = r := by
  simp [field_delimit]

private theorem fld0_lay (a b c d e f : List Bool) : fld 0 (lay a b c d e f) = a :=
  (fld_lay a b c d e f).1

private theorem fld2_lay (a b c d e f : List Bool) : fld 2 (lay a b c d e f) = c :=
  (fld_lay a b c d e f).2.2.1

private theorem fld3_lay (a b c d e f : List Bool) : fld 3 (lay a b c d e f) = d :=
  (fld_lay a b c d e f).2.2.2.1

private theorem suf5_lay (a b c d e f : List Bool) : suf 5 (lay a b c d e f) = f :=
  (fld_lay a b c d e f).2.2.2.2.2

private theorem topOK_some {x : List Bool} (h : topOK x = true) :
    ∃ (mR KR : List Bool) (bs : List (List Bool)),
      x = delimit mR ++ (delimit (bs.map delimit).flatten ++ KR) := by
  simp only [topOK, Bool.and_eq_true, Option.isSome_iff_exists] at h
  obtain ⟨⟨⟨⟨mR, y⟩, h₁⟩, ⟨⟨BR, KR⟩, h₂⟩⟩, ⟨bs, h₃⟩⟩ := h
  rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp h₁, field_snd] at h₂ h₃
  rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp h₁,
    (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp h₂]
  rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp h₂, field_fst] at h₃
  exact ⟨mR, KR, bs, by rw [← Cslib.Complexity.PolynomialEncoding.blocks_decode_sound h₃]⟩

private theorem topOK_raw (mR KR : List Bool) (bs : List (List Bool)) :
    topOK (delimit mR ++ (delimit (bs.map delimit).flatten ++ KR)) = true := by
  simp [topOK, field_fst, field_snd, undelimitBlocks_flatten_delimit]

private theorem exists_rbids {mR : List Bool} :
    ∀ {bs : List (List Bool)}, (∀ b ∈ bs, okBid mR b = true) →
      ∃ rs : List (List (List Bool) × List Bool), bs = rs.map rbid
  | [], _ => ⟨[], rfl⟩
  | b :: bs, h => by
    obtain ⟨r, rfl⟩ := exists_rbid (h b (by simp))
    obtain ⟨rs, rfl⟩ := exists_rbids (bs := bs) (fun c hc => h c (by simp [hc]))
    exact ⟨r :: rs, rfl⟩

private theorem wellFormed_iff (mR : List Bool) (rs : List (List (List Bool) × List Bool))
    (K : ℕ) : WellFormed (decodeNat mR, rs.map dec, K) ↔ ∀ r ∈ rs, okBid mR (rbid r) = true := by
  change (∀ b ∈ rs.map dec, b.1.Nodup ∧ ∀ y ∈ b.1, y < decodeNat mR) ↔ _
  constructor
  · intro h r hr
    have hb := h (dec r) (List.mem_map_of_mem hr)
    rw [okBid_rbid, gcOK_frames]
    exact ⟨fun p hp => hb.2 _ (List.mem_map_of_mem hp), hb.1⟩
  · intro h b hb
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
    have hg := (gcOK_frames _ _).mp ((okBid_rbid mR r).symm.trans (h r hr))
    refine ⟨hg.2, fun y hy => ?_⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    exact hg.1 p hp

/-- The scan of `delimit x ++ w` on a raw instance `x` with well-formed bids. -/
private theorem checkT_raw (pk : Polynomial ℕ) (Rk : List Bool × List Bool → Bool)
    (mR KR w : List Bool) (rs : List (List (List Bool) × List Bool))
    (hok : ∀ r ∈ rs, okBid mR (rbid r) = true) :
    checkT pk Rk (delimit (delimit mR ++ (delimit ((rs.map rbid).map delimit).flatten ++ KR)) ++
      w) = (gcOK mR ((pickR rs (field true false w)).map delimit).flatten &&
        decide ((field false true w).length ≤ pk.eval (delimit
          ((pickP rs (field true false w)).map fun p => delimit (false :: p)).flatten ++
            (delimit [] ++ KR)).length) &&
        Rk (delimit ((pickP rs (field true false w)).map fun p => delimit (false :: p)).flatten ++
          (delimit [] ++ KR), field false true w)) := by
  have hok' : ∀ b ∈ rs.map rbid, okBid mR b = true := by
    intro b hb
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
    exact hok r hr
  have hf : fails mR (rs.map rbid) (field true false w) = [] :=
    (fails_eq_nil mR _ _).mpr hok'
  simp only [checkT, knS, w2S, field_fst, field_snd, topOK_raw, finS_frames, fld0_lay, fld2_lay,
    fld3_lay, suf5_lay, hf, selI_rbid mR rs _ hok, selK_rbid mR rs _ hok, List.isEmpty_nil,
    Bool.true_and]

/-- **COMBINATORIAL AUCTION WINNER DETERMINATION belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem combinatorialAuctionWinnerDetermination_mem_NP :
    combinatorialAuctionWinnerDeterminationDec ∈ Cslib.Complexity.NP := by
  obtain ⟨pk, Rk, hRk, hk⟩ := Knapsack.knapsack_npComplete.1
  refine ⟨2 * Polynomial.X + 1 + pk, fun q => checkT pk Rk (delimit q.1 ++ q.2),
    polyToRaw.comp (polyCheckT pk hRk), fun x => ?_⟩
  constructor
  · intro hx
    unfold combinatorialAuctionWinnerDeterminationDec at hx
    cases hd : bitDecode (α := CombinatorialAuctionWinnerDeterminationInstance) x with
    | none => rw [hd] at hx; exact absurd hx (by simp)
    | some i =>
      rw [hd] at hx
      simp only [decide_eq_true_eq] at hx
      obtain ⟨hwf, hfeas⟩ := hx
      obtain ⟨mR, KR, rs, rfl, rfl⟩ := exists_raw hd
      have hok := (wellFormed_iff mR rs _).mp hwf
      obtain ⟨M, hM, hn, hK⟩ := pick_of_feasible (fun b hb => (hwf b hb).1) hfeas
      have hkn := (knapsack_kn KR (pickP rs M)).mpr (by rw [pickP_dec]; exact hK)
      obtain ⟨w₂, hw₂, hR⟩ := (hk _).mp hkn
      refine ⟨delimit M ++ w₂, ?_, ?_⟩
      · have hK' := length_selK mR (rs.map rbid) M
        rw [selK_rbid mR rs M hok] at hK'
        have hb := length_le_length_flatten_delimit (rs.map rbid)
        have hM' : M.length = rs.length := by simpa using hM
        have hlen : (delimit ((pickP rs M).map fun p => delimit (false :: p)).flatten ++
            (delimit [] ++ KR)).length ≤
            (delimit mR ++ (delimit ((rs.map rbid).map delimit).flatten ++ KR)).length := by
          simp only [List.length_append, length_delimit, List.length_nil]
          omega
        have hmono := MetaMathlibExt.TM2Composition.eval_mono pk hlen
        have hMx : M.length ≤
            (delimit mR ++ (delimit ((rs.map rbid).map delimit).flatten ++ KR)).length := by
          rw [List.length_map] at hb
          simp only [List.length_append, length_delimit]
          omega
        generalize (delimit mR ++ (delimit ((rs.map rbid).map delimit).flatten ++ KR)).length = n
          at hmono hMx ⊢
        simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
        omega
      · change checkT pk Rk (delimit _ ++ (delimit M ++ w₂)) = true
        rw [checkT_raw pk Rk mR KR _ rs hok, field_fst, field_snd]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨(gcOK_frames _ _).mpr ⟨fun p hp => ?_, ?_⟩, hw₂⟩, hR⟩
        · obtain ⟨r, hr, hpr⟩ := mem_pickR hp
          exact ((gcOK_frames _ _).mp ((okBid_rbid mR r).symm.trans (hok r hr))).1 p hpr
        · rw [pickR_dec]
          exact hn
  · rintro ⟨w, -, hw⟩
    change checkT pk Rk (delimit x ++ w) = true at hw
    have htop : topOK x = true := by
      simp only [checkT, field_fst, Bool.and_eq_true] at hw
      exact hw.1.1.1.1
    obtain ⟨mR, KR, bs, rfl⟩ := topOK_some htop
    have hfail : (fld 2 (finS (delimit (delimit mR ++ (delimit (bs.map delimit).flatten ++ KR)) ++
        w))).isEmpty = true := by
      simp only [checkT, Bool.and_eq_true] at hw
      exact hw.1.1.1.2
    rw [finS_frames, fld2_lay, List.isEmpty_iff, fails_eq_nil] at hfail
    obtain ⟨rs, rfl⟩ := exists_rbids hfail
    have hok : ∀ r ∈ rs, okBid mR (rbid r) = true := fun r hr => hfail _ (List.mem_map_of_mem hr)
    rw [checkT_raw pk Rk mR KR w rs hok] at hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨hgc, hlen⟩, hR⟩ := hw
    have hkn := (knapsack_kn KR (pickP rs (field true false w))).mp ((hk _).mpr ⟨_, hlen, hR⟩)
    rw [pickP_dec] at hkn
    have hn := ((gcOK_frames _ _).mp hgc).2
    rw [pickR_dec] at hn
    unfold combinatorialAuctionWinnerDeterminationDec
    rw [decode_inst]
    simp only [decide_eq_true_eq]
    exact ⟨(wellFormed_iff mR rs _).mpr hok, feasible_of_pick hn hkn⟩

end MetaMathlibExt.Complexity.NPComplete.CombinatorialAuctionWinnerDetermination
