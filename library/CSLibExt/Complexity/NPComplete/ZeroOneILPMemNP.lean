/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ZeroOneILPDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.SSVerifierSum

/-!
# 0-1 INTEGER PROGRAMMING FEASIBILITY belongs to NP

An instance `(n, A, b)` lists the rows of `A` and the entries of `b` as pairs `(p, q)` of naturals,
read as the integers `p - q`. A certificate is an assignment `x` together with one record
`((b⁺, b⁻), T, s)` per row: a copy of the row's right-hand side entry `(b⁺, b⁻)`, a total `T` and a
slack `s`. For a row with entries `(p₁, q₁), …, (pₙ, qₙ)`, the integer inequality
`∑ⱼ (pⱼ - qⱼ) xⱼ ≤ b⁺ - b⁻` holds exactly when `∑ⱼ pⱼ xⱼ + b⁻ ≤ ∑ⱼ qⱼ xⱼ + b⁺` holds in the
naturals, that is, when some `s` gives `∑ⱼ pⱼ xⱼ + b⁻ + s = T` for `T = ∑ⱼ qⱼ xⱼ + b⁺`. The check
`check i C` asks that every row has `n` entries, that `x` has `n` entries unless there is no row
(a system with no inequality is feasible for every `n`, and its certificate leaves `x` empty, so
that it stays short when `n` is large), that there are as many records as rows and as entries of
`b`, that each record copies the entry of `b` at its position, and that the SUBSET-SUM verifier
`Cslib.Complexity.Karp.SSVerify.ssCheck` accepts, for each row and its record, the numbers
`q₁, …, qₙ, b⁺` with target `T` and mask `x` followed by `true`, and the numbers
`p₁, …, pₙ, b⁻, s` with target `T` and mask `x` followed by `true, true`. Numbers are only added
through that verifier and compared, never enumerated, so the certificate stays short when the
coefficients are large.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed feasible instance, and
  a well-formed instance with a feasible assignment passes the certificate of that assignment,
  which has at most `16 (|y| + 1)²` bits on an encoding `y` (`length_certificateOf_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq` relates
  it to `check`. The SUBSET-SUM instances are assembled from the frames of the input and of the
  certificate with finite-state maps (`Cslib.Complexity.PolynomialEncoding.FrameMap`).
* `zeroOneILP_mem_NP`: 0-1 INTEGER PROGRAMMING FEASIBILITY belongs to NP.

The scaffolding is adapted from `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`: the
decoded check and the raw check over frames; `verify`, `verify_of_decode`,
`verify_of_decode_none_left`, `verify_of_decode_none_right` and `polyVerify`, from its private
declarations of the same names; the certificate bound, from its private
`length_certificateOf_le_of_decode`; and the proof of `zeroOneILP_mem_NP`, from its proof of
`conjunctiveBooleanQuery_mem_NP`. Its private `size_decodeNat_le` is copied here, and its private
`length_encode_pairs_le` is generalized to `length_encode_list_le`. The use of the SUBSET-SUM
verifier for sums follows `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`. `normList` and
`normList_frames` are adapted from the private declarations of the same names of
`CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum`, and the decoding steps that open
`normList_frameMap` and `unframeBits_of_decode` follow the private `blocks_of_decode` of
`CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop`. `fstFrames` and `sndFrames` run
the scans of that module's public `firstFrame` and `afterFrame` (their step, finish and start
state) on every frame.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ZeroOneILP

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyAppend polyDelimit polyPair
  polyBlocks blocks blocks_frame unframeBits unframeBits_encode)
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMap frameMap_frames polyFrameMap)
open Cslib.Complexity.Karp.SSVerify (ssCheck pick ssCheck_encode sum_pick_cons)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-! ### Masked sums -/

-- The masked sum of a list, as a sum over the positions of the list.
private theorem sum_pick_eq_sum_range (l : List ℕ) (x : List Bool) :
    ((pick l x).sum : ℤ) =
      ∑ j ∈ Finset.range l.length, (l.getD j 0 : ℤ) * (if x.getD j false then 1 else 0) := by
  induction l generalizing x with
  | nil => simp [pick]
  | cons a l ih =>
    rw [sum_pick_cons, List.length_cons, Finset.sum_range_succ']
    cases x with
    | nil =>
      have := ih []
      simp_all
    | cons c x =>
      have := ih x
      cases c <;> simp_all [add_comm]

-- A mask that selects every number after the first `|l|` positions adds those numbers.
private theorem sum_pick_append (l cs : List ℕ) (x : List Bool) (hx : x.length = l.length) :
    (pick (l ++ cs) (x ++ List.replicate cs.length true)).sum = (pick l x).sum + cs.sum := by
  induction l generalizing x with
  | nil =>
    rw [List.length_eq_zero_iff.mp hx]
    simp [Cslib.Complexity.SSVerifierSum.pick_all _ _ le_rfl, pick]
  | cons a l ih =>
    cases x with
    | nil => simp at hx
    | cons c x =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hx
      rw [List.cons_append, List.cons_append, sum_pick_cons, sum_pick_cons]
      simp only [List.headD_cons, List.tail_cons]
      rw [ih x hx]
      cases c <;> simp [Nat.add_assoc]

-- The integer sum of a row with a mask is the masked sum of the positive parts minus that of the
-- negative parts.
private theorem row_sum_eq (row : List (ℕ × ℕ)) (x : List Bool) :
    ∑ j ∈ Finset.range row.length, ((((row.getD j (0, 0)).1 : ℤ) -
        ((row.getD j (0, 0)).2 : ℤ)) * (if x.getD j false then (1 : ℤ) else 0)) =
      ((pick (row.map Prod.fst) x).sum : ℤ) - ((pick (row.map Prod.snd) x).sum : ℤ) := by
  rw [sum_pick_eq_sum_range, sum_pick_eq_sum_range, List.length_map, List.length_map,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h₁ : (row.map Prod.fst).getD j 0 = (row.getD j (0, 0)).1 := List.getD_map row (0, 0) _
  have h₂ : (row.map Prod.snd).getD j 0 = (row.getD j (0, 0)).2 := List.getD_map row (0, 0) _
  rw [h₁, h₂, sub_mul]

/-! ### The check on decoded instances -/

/-- A record `((b⁺, b⁻), T, s)`: a copy of a right-hand side entry, a total and a slack. -/
private abbrev Record := (ℕ × ℕ) × ℕ × ℕ

/-- The certificate: an assignment and one record per row. -/
private abbrev Certificate := List Bool × List Record

/-- The row `row` with the assignment `x` against its record: `∑ qⱼ xⱼ + b⁺ = T` and
`∑ pⱼ xⱼ + b⁻ + s = T`, as SUBSET-SUM sums. -/
private def rowOk (x : List Bool) (row : List (ℕ × ℕ)) (t : Record) : Bool :=
  decide ((pick (row.map Prod.snd ++ [t.1.1]) (x ++ [true])).sum = t.2.1) &&
    decide ((pick (row.map Prod.fst ++ [t.1.2, t.2.2]) (x ++ [true, true])).sum = t.2.1)

/-- The record `t` copies the right-hand side entry `e`. -/
private def copyOk (e : ℕ × ℕ) (t : Record) : Bool :=
  decide (t.1.1 = e.1) && decide (t.1.2 = e.2)

/-- The check of a certificate against a decoded instance. -/
private def check (i : ZeroOneILPInstance) (C : Certificate) : Bool :=
  (decide (i.2.1.length = 0) || decide (C.1.length = i.1)) &&
    i.2.1.all (fun row => decide (row.length = i.1)) &&
    (decide (i.2.2.length = C.2.length) && (i.2.2.zip C.2).all fun p => copyOk p.1 p.2) &&
    (decide (i.2.1.length = C.2.length) && (i.2.1.zip C.2).all fun p => rowOk C.1 p.1 p.2)

-- The integer inequality of a row, from the sums of its record.
private theorem row_le_of_rowOk {x : List Bool} {row : List (ℕ × ℕ)} {t : Record}
    {e : ℕ × ℕ} (hx : x.length = row.length) (hr : rowOk x row t = true)
    (hc : copyOk e t = true) :
    ∑ j ∈ Finset.range row.length, ((((row.getD j (0, 0)).1 : ℤ) -
        ((row.getD j (0, 0)).2 : ℤ)) * (if x.getD j false then (1 : ℤ) else 0)) ≤
      (e.1 : ℤ) - (e.2 : ℤ) := by
  obtain ⟨⟨bp, bm⟩, T, s⟩ := t
  simp only [rowOk, copyOk, Bool.and_eq_true, decide_eq_true_eq] at hr hc
  obtain ⟨h₁, h₂⟩ := hr
  obtain ⟨hbp, hbm⟩ := hc
  have hx₁ : x.length = (row.map Prod.snd).length := by simpa using hx
  have hx₂ : x.length = (row.map Prod.fst).length := by simpa using hx
  rw [show x ++ [true] = x ++ List.replicate [bp].length true from rfl,
    sum_pick_append _ _ _ hx₁] at h₁
  rw [show x ++ [true, true] = x ++ List.replicate [bm, s].length true from rfl,
    sum_pick_append _ _ _ hx₂] at h₂
  rw [row_sum_eq]
  simp only [List.sum_cons, List.sum_nil] at h₁ h₂
  omega

/-- **Soundness.** A passing certificate gives a well-formed feasible instance. -/
private theorem check_sound {i : ZeroOneILPInstance} {C : Certificate}
    (h : check i C = true) : WellFormed i ∧ ZeroOneILPFeasible i := by
  obtain ⟨n, A, b⟩ := i
  obtain ⟨x, R⟩ := C
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true]
    at h
  obtain ⟨⟨⟨hx, hrows⟩, hbl, hcopy⟩, hAl, hrec⟩ := h
  have hF₁ : List.Forall₂ (fun e t => copyOk e t = true) b R :=
    List.forall₂_iff_zip.mpr ⟨hbl, fun h => hcopy _ h⟩
  have hF₂ : List.Forall₂ (fun row t => rowOk x row t = true) A R :=
    List.forall₂_iff_zip.mpr ⟨hAl, fun h => hrec _ h⟩
  refine ⟨⟨hAl.trans hbl.symm, hrows⟩, ?_⟩
  rcases hx with hA | hx
  · exact ⟨List.replicate n false, by simp, fun r hr => absurd hr (by simp [hA])⟩
  · refine ⟨x, hx, fun r hr => ?_⟩
    dsimp only at hr ⊢
    have hrb : r < b.length := by omega
    rw [List.getD_eq_getElem _ _ hr, List.getD_eq_getElem _ _ hrb]
    have hlen : A[r].length = n := hrows _ (List.getElem_mem hr)
    have hc : copyOk b[r] (R[r]'(hbl ▸ hrb)) = true := by
      simpa using (List.forall₂_iff_get.mp hF₁).2 r hrb (hbl ▸ hrb)
    have hk : rowOk x A[r] (R[r]'(hAl ▸ hr)) = true := by
      simpa using (List.forall₂_iff_get.mp hF₂).2 r hr (hAl ▸ hr)
    have := row_le_of_rowOk (hx.trans hlen.symm) hk hc
    rwa [hlen] at this

/-- The total `∑ qⱼ xⱼ + b⁺` of a row with right-hand side entry `e` under the assignment `x`. -/
private def total (x : List Bool) (row : List (ℕ × ℕ)) (e : ℕ × ℕ) : ℕ :=
  (pick (row.map Prod.snd) x).sum + e.1

/-- The record of a row with right-hand side entry `e` under the assignment `x`. -/
private def recordOf (x : List Bool) (row : List (ℕ × ℕ)) (e : ℕ × ℕ) : Record :=
  (e, total x row e, total x row e - ((pick (row.map Prod.fst) x).sum + e.2))

/-- The certificate of an assignment: the assignment, left out when there is no row, and the
record of each row. -/
private def certificateOf (i : ZeroOneILPInstance) (x : List Bool) : Certificate :=
  (if i.2.1 = [] then [] else x, (i.2.1.zip i.2.2).map fun p => recordOf x p.1 p.2)

/-- **Completeness.** A well-formed instance with a feasible assignment passes the certificate of
that assignment. -/
private theorem check_complete {i : ZeroOneILPInstance} (hw : WellFormed i) {x : List Bool}
    (hx : x.length = i.1)
    (hf : ∀ r < i.2.1.length,
      ((Finset.range i.1).sum (fun j =>
        ((((i.2.1.getD r []).getD j (0, 0)).1 : ℤ) -
        (((i.2.1.getD r []).getD j (0, 0)).2 : ℤ)) *
        (if x.getD j false then (1 : ℤ) else 0))) ≤
      (((i.2.2.getD r (0, 0)).1 : ℤ) - ((i.2.2.getD r (0, 0)).2 : ℤ))) :
    check i (certificateOf i x) = true := by
  obtain ⟨hAb, hrows⟩ := hw
  have hRl : (certificateOf i x).2.length = i.2.1.length := by
    simp [certificateOf, hAb]
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, hrows⟩, by rw [hRl, hAb], ?_⟩, hRl.symm, ?_⟩
  · by_cases hA : i.2.1 = []
    · exact Or.inl (by simp [hA])
    · exact Or.inr (by simp [certificateOf, hA, hx])
  · rintro ⟨e, t⟩ hp
    refine (List.forall₂_iff_zip.mp ((List.forall₂_iff_get
      (R := fun e t => copyOk e t = true)).mpr ⟨by rw [hRl, hAb], fun k hk _ => ?_⟩)).2 hp
    simp [certificateOf, copyOk, recordOf]
  · rintro ⟨row, t⟩ hp
    refine (List.forall₂_iff_zip.mp ((List.forall₂_iff_get
      (R := fun row t => rowOk (certificateOf i x).1 row t = true)).mpr
      ⟨hRl.symm, fun k hk _ => ?_⟩)).2 hp
    simp only [List.get_eq_getElem]
    have hkb : k < i.2.2.length := hAb ▸ hk
    have hA : i.2.1 ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hlen : i.2.1[k].length = i.1 := hrows _ (List.getElem_mem hk)
    have hineq := hf k hk
    rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hkb, ← hlen, row_sum_eq] at hineq
    have hx₁ : x.length = (i.2.1[k].map Prod.snd).length := by simp [hx, hlen]
    have hx₂ : x.length = (i.2.1[k].map Prod.fst).length := by simp [hx, hlen]
    simp only [certificateOf, List.getElem_map, List.getElem_zip, hA, ↓reduceIte, rowOk,
      recordOf, total, Bool.and_eq_true, decide_eq_true_eq]
    rw [show x ++ [true] = x ++ List.replicate [i.2.2[k].1].length true from rfl,
      sum_pick_append _ _ _ hx₁,
      show x ++ [true, true] = x ++ List.replicate
        [i.2.2[k].2, (pick (i.2.1[k].map Prod.snd) x).sum + i.2.2[k].1 -
          ((pick (i.2.1[k].map Prod.fst) x).sum + i.2.2[k].2)].length true from rfl,
      sum_pick_append _ _ _ hx₂]
    simp only [List.sum_cons, List.sum_nil]
    omega

/-! ### Normalized lists of positive and negative parts -/

-- Normalize every framed binary payload of a raw list. Copy of the private `normList` of
-- `Karp/CardinalitySubsetSum.lean`; sibling membership proofs may carry the same glue.
private def normList : List Bool → List Bool :=
  blocks [] (fun b => [true, b])
    (fun last => if last = some false then [true, true, false] else [false])

-- Adapted from the private `normList_frames` of `Karp/CardinalitySubsetSum.lean`, stated before
-- re-encoding the payloads.
private theorem normList_frames (ps : List (List Bool)) :
    normList (ps.map delimit).flatten = (ps.map fun p => delimit (normalizeNat p)).flatten := by
  induction ps with
  | nil => simp [normList]
  | cons p ps ih =>
    simp only [List.map_cons, List.flatten_cons]
    unfold normList at ih ⊢
    rw [blocks_frame, ih, Cslib.Complexity.DenseSAT.Converter.delimit_eq, normalizeNat]
    cases h : p.getLast? with
    | none => simp
    | some b => cases b <;> simp [List.append_assoc]

-- The scan of `FrameLoop.firstFrame` (its step, finish and start state), run on every frame by
-- `frameMap`.
/-- The positive parts of the entries of a raw row, each framed. -/
private def fstFrames : List Bool → List Bool :=
  frameMap (fun q b => match q with
    | none => (none, [])
    | some false => (if b then some true else none, [])
    | some true => (some false, [b])) (fun _ => []) (some false)

-- The scan of `FrameLoop.afterFrame` (its step, finish and start state), run on every frame by
-- `frameMap`.
/-- The negative parts of the entries of a raw row, each framed. -/
private def sndFrames : List Bool → List Bool :=
  frameMap (fun q b => match q with
    | none => (none, [b])
    | some false => (if b then some true else none, [])
    | some true => (some false, [])) (fun _ => []) (some false)

-- A finite-state map over the frames of a raw list of pairs that reads one component of each
-- pair, followed by normalization, gives the canonical encoding of the list of components.
-- The decoding steps follow the private `blocks_of_decode` of `PolynomialEncoding/FrameLoop.lean`.
private theorem normList_frameMap {Q : Type} {step : Q → Bool → Q × List Bool}
    {finish : Q → List Bool} {q₀ : Q} {g : List Bool → List Bool}
    (hg : scan step finish q₀ = g) {f : ℕ × ℕ → ℕ}
    (hf : ∀ y e, bitDecode (α := ℕ × ℕ) y = some e → decodeNat (g y) = f e) {R : List Bool}
    {row : List (ℕ × ℕ)} (h : bitDecode R = some row) :
    normList (frameMap step finish q₀ R) = (row.map f).flatMap fun a => delimit (encodeNat a) := by
  change (undelimitBlocks R).bind (List.mapM bitDecode) = some row at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hfa := List.mapM_eq_some_iff_forall₂.mp hm
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb, frameMap_frames, hg,
    show (bs.map fun p => delimit (g p)) = (bs.map g).map delimit by simp, normList_frames]
  clear hb hm h
  induction hfa with
  | nil => rfl
  | @cons y e ys es hye _ ih =>
    simp only [List.map_cons, List.flatten_cons, List.flatMap_cons]
    rw [ih, normalizeNat_eq_encode_decode, hf y e hye]

private theorem fstList_eq {R : List Bool} {row : List (ℕ × ℕ)} (h : bitDecode R = some row) :
    normList (fstFrames R) = (row.map Prod.fst).flatMap fun a => delimit (encodeNat a) :=
  normList_frameMap (g := firstFrame) rfl (fun y e hy => by
    obtain ⟨p, q⟩ := e
    exact Option.some.inj (decode_pair_fields hy).1) h

private theorem sndList_eq {R : List Bool} {row : List (ℕ × ℕ)} (h : bitDecode R = some row) :
    normList (sndFrames R) = (row.map Prod.snd).flatMap fun a => delimit (encodeNat a) :=
  normList_frameMap (g := afterFrame) rfl (fun y e hy => by
    obtain ⟨p, q⟩ := e
    exact Option.some.inj (decode_pair_fields hy).2) h

-- A raw list that decodes as a list of Booleans lists them one per frame. The decoding steps follow
-- the private `blocks_of_decode` of `PolynomialEncoding/FrameLoop.lean`.
private theorem unframeBits_of_decode {X x : List Bool}
    (h : bitDecode (α := List Bool) X = some x) : unframeBits X = x := by
  change (undelimitBlocks X).bind (List.mapM bitDecode) = some x at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hfa := List.mapM_eq_some_iff_forall₂.mp hm
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb]
  clear hb hm h
  induction hfa with
  | nil => simp [unframeBits]
  | @cons y c ys cs hyc _ ih =>
    rw [bool_eq_of_decode hyc]
    simp only [List.map_cons, List.flatten_cons]
    unfold unframeBits at ih ⊢
    rw [blocks_frame, ih]
    simp

/-! ### The check on raw bit strings -/

/-- The SUBSET-SUM instance with the negative parts of the raw row `r` and the entry `b⁺` of the
raw record `t` as numbers and the total of `t` as target. -/
private def negSS (r t : List Bool) : List Bool :=
  delimit (normalizeNat (firstFrame (afterFrame t))) ++
    (normList (sndFrames r) ++ delimit (normalizeNat (firstFrame (firstFrame t))))

/-- The SUBSET-SUM instance with the positive parts of the raw row `r`, the entry `b⁻` and the
slack of the raw record `t` as numbers and the total of `t` as target. -/
private def posSS (r t : List Bool) : List Bool :=
  delimit (normalizeNat (firstFrame (afterFrame t))) ++
    (normList (fstFrames r) ++ (delimit (normalizeNat (afterFrame (firstFrame t))) ++
      delimit (normalizeNat (afterFrame (afterFrame t)))))

/-- A raw row `r` against its raw record `t`, read on `delimit c ++ delimit r ++ t` with the raw
assignment `c`. -/
private def rowOkRaw (c r t : List Bool) : Bool :=
  ssCheck (negSS r t) (unframeBits c ++ [true]) &&
    ssCheck (posSS r t) (unframeBits c ++ [true, true])

/-- A raw right-hand side entry `e` copied in the raw record `t`, read on
`delimit c ++ delimit e ++ t`. -/
private def copyRaw (_c e t : List Bool) : Bool :=
  decide (decodeNat (firstFrame (firstFrame t)) = decodeNat (firstFrame e)) &&
    decide (decodeNat (afterFrame (firstFrame t)) = decodeNat (afterFrame e))

/-- The check on a raw instance `y` and a raw certificate `w`. -/
private def checkRaw (y w : List Bool) : Bool :=
  (frameCountEq [] (firstFrame (afterFrame y)) || frameCountEq (firstFrame y) (firstFrame w)) &&
    allF frameCountEq (firstFrame y) (firstFrame (afterFrame y)) &&
    all2 copyRaw [] (afterFrame (afterFrame y)) (afterFrame w) &&
    all2 rowOkRaw (firstFrame w) (firstFrame (afterFrame y)) (afterFrame w)

-- Adapted from the private `verify` of `ConjunctiveBooleanQueryMemNP.lean`.
/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := ZeroOneILPInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem rowOkRaw_eq {c r t : List Bool} {x : List Bool} {row : List (ℕ × ℕ)}
    {rec : Record} (hc : bitDecode c = some x) (hr : bitDecode r = some row)
    (ht : bitDecode t = some rec) : rowOkRaw c r t = rowOk x row rec := by
  obtain ⟨⟨bp, bm⟩, T, s⟩ := rec
  obtain ⟨hb, hTs⟩ := decode_pair_fields ht
  obtain ⟨hbp, hbm⟩ := decode_pair_fields hb
  obtain ⟨hT, hs⟩ := decode_pair_fields hTs
  have e₁ : negSS r t = Cslib.Complexity.Karp.encodeSS (row.map Prod.snd ++ [bp]) T := by
    rw [negSS, sndList_eq hr, normalizeNat_eq_encode_decode, normalizeNat_eq_encode_decode,
      Option.some.inj hT, Option.some.inj hbp, Cslib.Complexity.Karp.encodeSS,
      List.flatMap_append]
    simp
  have e₂ : posSS r t = Cslib.Complexity.Karp.encodeSS (row.map Prod.fst ++ [bm, s]) T := by
    rw [posSS, fstList_eq hr, normalizeNat_eq_encode_decode, normalizeNat_eq_encode_decode,
      normalizeNat_eq_encode_decode, Option.some.inj hT, Option.some.inj hbm,
      Option.some.inj hs, Cslib.Complexity.Karp.encodeSS, List.flatMap_append]
    simp
  rw [rowOkRaw, rowOk, unframeBits_of_decode hc, e₁, e₂]
  congr 1 <;> rw [Bool.eq_iff_iff, ssCheck_encode, decide_eq_true_iff]

private theorem copyRaw_eq (c : List Bool) {e t : List Bool} {be : ℕ × ℕ} {rec : Record}
    (he : bitDecode e = some be) (ht : bitDecode t = some rec) :
    copyRaw c e t = copyOk be rec := by
  obtain ⟨⟨bp, bm⟩, T, s⟩ := rec
  obtain ⟨b₁, b₂⟩ := be
  obtain ⟨he₁, he₂⟩ := decode_pair_fields he
  obtain ⟨hb, -⟩ := decode_pair_fields ht
  obtain ⟨hbp, hbm⟩ := decode_pair_fields hb
  simp only [copyRaw, copyOk, Option.some.inj he₁, Option.some.inj he₂,
    Option.some.inj hbp, Option.some.inj hbm]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {y w : List Bool} {i : ZeroOneILPInstance} {C : Certificate}
    (hy : bitDecode y = some i) (hw : bitDecode w = some C) : checkRaw y w = check i C := by
  obtain ⟨n, A, b⟩ := i
  obtain ⟨x, R⟩ := C
  obtain ⟨hN, hy₁⟩ := decode_pair_fields hy
  obtain ⟨hA, hB⟩ := decode_pair_fields hy₁
  obtain ⟨hX, hR⟩ := decode_pair_fields hw
  have en := Option.some.inj hN
  simp only [checkRaw, check]
  rw [frameCountEq_decode hA, frameCountEq_decode hX, en,
    allF_decode hA (fun r row hr => by rw [frameCountEq_decode hr, en]),
    all2_decode hB hR (fun e t be rec he ht => copyRaw_eq [] he ht),
    all2_decode hA hR (fun r t row rec hr ht => rowOkRaw_eq hX hr ht)]
  rfl

-- `verify_of_decode` and the two lemmas after it are adapted from the private lemmas of the same
-- names of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem verify_of_decode {y w : List Bool} {i : ZeroOneILPInstance} {C : Certificate}
    (hy : bitDecode y = some i) (hw : bitDecode w = some C) :
    verify (y, w) = check i C := by
  simp [verify, hy, hw, checkRaw_eq hy hw]

private theorem verify_of_decode_none_left {y : List Bool}
    (hy : bitDecode (α := ZeroOneILPInstance) y = none) (w : List Bool) :
    verify (y, w) = false := by
  simp [verify, hy]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (y : List Bool) : verify (y, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyNormDelim {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun s => delimit (normalizeNat (g s)) :=
  (hg.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat).comp polyDelimit

private theorem polyRowOkRaw : IsPolyTime fun s =>
    rowOkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hn : IsPolyTime normList := polyBlocks _ _ _
  have hr := hA.comp hF
  have ht := hA.comp hA
  have hT := polyNormDelim ((ht.comp hA).comp hF)
  have hbp := polyNormDelim ((ht.comp hF).comp hF)
  have hbm := polyNormDelim ((ht.comp hF).comp hA)
  have hs := polyNormDelim ((ht.comp hA).comp hA)
  have hneg : IsPolyTime fun s => negSS (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyAppend hT (polyAppend ((hr.comp (polyFrameMap _ _ _)).comp hn) hbp)
  have hpos : IsPolyTime fun s => posSS (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyAppend hT (polyAppend ((hr.comp (polyFrameMap _ _ _)).comp hn) (polyAppend hbm hs))
  have hm₁ := polyAppend (hF.comp hu) (polyConst [true])
  have hm₂ := polyAppend (hF.comp hu) (polyConst [true, true])
  exact combine Bool.and ((polyPair hneg hm₁).comp Cslib.Complexity.Karp.isPolyTime_ssCheck)
    ((polyPair hpos hm₂).comp Cslib.Complexity.Karp.isPolyTime_ssCheck)

private theorem polyCopyRaw : IsPolyTime fun s =>
    copyRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have he := hA.comp hF
  have ht := hA.comp hA
  exact combine Bool.and (polyNatEq ((ht.comp hF).comp hF) (he.comp hF))
    (polyNatEq ((ht.comp hF).comp hA) (he.comp hA))

private theorem polyCheckRaw {Y W : List Bool → List Bool} (hY : IsPolyTime Y)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (Y s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hN := hY.comp hF
  have hAr := (hY.comp hA).comp hF
  have hB := (hY.comp hA).comp hA
  have hX := hW.comp hF
  have hR := hW.comp hA
  have h₁ := combine Bool.or (polyFrameCountEq (polyConst []) hAr) (polyFrameCountEq hN hX)
  have h₂ := polyAllF (P := frameCountEq) (polyFrameCountEq hF hA) hN hAr
  have h₃ := polyAll2 polyCopyRaw (polyConst []) hB hR
  have h₄ := polyAll2 polyRowOkRaw hX hAr hR
  exact combine Bool.and (combine Bool.and (combine Bool.and h₁ h₂) h₃) h₄

-- Adapted from the private `polyVerify` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hY := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hpair : PolyDecodable (ℕ × ℕ) := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hinst : PolyDecodable ZeroOneILPInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list hpair)) (polyDecodable_list hpair))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_bool)
      (polyDecodable_list (polyDecodable_prod hpair hpair))
  have h := combine Bool.and (combine Bool.and (hinst _ hY) (hcert _ hW)) (polyCheckRaw hY hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨y, w⟩ := q
  have he : bitEncode (y, w) = delimit (bitEncode y) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem size_add_le (a b : ℕ) : (a + b).size ≤ a.size + b.size := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  have h₁ := Nat.lt_size_self a
  have h₂ := Nat.lt_size_self b
  have h₃ : 2 ≤ 2 ^ a.size := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ a.size := Nat.pow_le_pow_right (by norm_num) (Nat.size_pos.mpr ha)
  have h₄ : 2 ≤ 2 ^ b.size := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ b.size := Nat.pow_le_pow_right (by norm_num) (Nat.size_pos.mpr hb)
  rw [Nat.size_le, pow_add]
  nlinarith

-- Copy of the private `size_decodeNat_le` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

-- A raw pair of binary naturals is at least as long as the sizes of its two components.
private theorem size_entry_le {y : List Bool} {e : ℕ × ℕ} (h : bitDecode y = some e) :
    e.1.size + e.2.size ≤ y.length := by
  obtain ⟨p, q⟩ := e
  obtain ⟨P, Q, rfl, hP, hQ⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h
  rw [← Option.some.inj hP, ← Option.some.inj hQ]
  have h₂ := size_decodeNat_le Q
  simp only [List.length_append, length_delimit]
  cases P with
  | nil =>
    rw [show decodeNat [] = 0 from rfl, Nat.size_zero]
    omega
  | cons c P =>
    have h₁ := size_decodeNat_le (c :: P)
    simp only [List.length_cons] at h₁ ⊢
    omega

private theorem length_encode_record (r : Record) :
    (bitEncode r).length =
      2 * (2 * r.1.1.size + 1 + r.1.2.size) + 1 + (2 * r.2.1.size + 1 + r.2.2.size) := by
  obtain ⟨⟨a, b⟩, T, s⟩ := r
  change (delimit (delimit (bitEncode a) ++ bitEncode b) ++
    (delimit (bitEncode T) ++ bitEncode s)).length = _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]

-- Adapted from the private `length_encode_pairs_le` of `ConjunctiveBooleanQueryMemNP.lean`, for
-- lists of any encoded type.
private theorem length_encode_list_le {α : Type} [BitstringEncoding α] (L : List α) (B : ℕ)
    (h : ∀ a ∈ L, (bitEncode a).length ≤ B) : (bitEncode L).length ≤ L.length * (2 * B + 1) := by
  induction L with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons a L ih =>
    have ha := h a (by simp)
    have hL := ih fun q hq => h q (by simp [hq])
    change (delimit (bitEncode a) ++ bitEncode L).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

-- The total of a row is no larger in size than the row's entries and its right-hand side entry.
private theorem size_total_le (x : List Bool) (row : List (ℕ × ℕ)) (e : ℕ × ℕ) :
    (total x row e).size ≤ (row.map fun e => e.1.size + e.2.size).sum + e.1.size := by
  have h₁ : (pick (row.map Prod.snd) x).sum ≤ (row.map Prod.snd).sum :=
    (Cslib.Complexity.Karp.SSVerify.pick_sublist _ _).sum_le_sum fun _ _ => Nat.zero_le _
  have h₂ : ((row.map Prod.snd).map Nat.size).sum ≤ (row.map fun e => e.1.size + e.2.size).sum := by
    rw [List.map_map]
    exact List.sum_le_sum fun e _ => by simp
  calc (total x row e).size ≤ ((row.map Prod.snd).sum + e.1).size :=
        Nat.size_le_size (by unfold total; omega)
    _ ≤ ((row.map Prod.snd).sum).size + e.1.size := size_add_le _ _
    _ ≤ _ := by
        have := List.le_sum_of_subadditive Nat.size Nat.size_zero.le size_add_le
          (row.map Prod.snd)
        omega

-- Adapted from the private `length_certificateOf_le_of_decode` of
-- `ConjunctiveBooleanQueryMemNP.lean`.
/-- **The certificate is short.** On an encoding `y` of a well-formed instance, the certificate of
an assignment is at most `16 (|y| + 1)²` bits long. -/
private theorem length_certificateOf_le {y : List Bool} {i : ZeroOneILPInstance}
    (hy : bitDecode y = some i) (hw : WellFormed i) {x : List Bool} (hx : x.length = i.1) :
    (bitEncode (certificateOf i x)).length ≤ 16 * (y.length + 1) ^ 2 := by
  obtain ⟨n, A, b⟩ := i
  obtain ⟨Np, r₁, rfl, -, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hy
  obtain ⟨Ap, Bp, rfl, hA, hB⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  obtain ⟨-, hrows⟩ := hw
  dsimp only at hrows hx
  have hX : Ap.length + Bp.length ≤ (delimit Np ++ (delimit Ap ++ Bp)).length := by
    simp only [List.length_append, length_delimit]; omega
  generalize (delimit Np ++ (delimit Ap ++ Bp)).length = X at hX
  have hbs : (b.map fun e => e.1.size + e.2.size).sum ≤ Bp.length :=
    sum_le_of_decode _ (fun _ _ he => size_entry_le he) hB
  have hAs : (A.map fun row => (row.map fun e => e.1.size + e.2.size).sum).sum ≤ Ap.length :=
    sum_le_of_decode _ (fun _ _ hr => sum_le_of_decode _ (fun _ _ he => size_entry_le he) hr) hA
  have hAl : A.length ≤ Ap.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hA
  have hxs : (if A = [] then [] else x).length ≤ X := by
    split_ifs with h
    · simp
    · obtain ⟨row, hrow⟩ := List.exists_mem_of_ne_nil A h
      have hrl : (A.map List.length).sum ≤ Ap.length := sum_le_of_decode _
        (fun _ _ hr => Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hr) hA
      have := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) hrow)
      have := hrows row hrow
      omega
  have hrec : ∀ r ∈ (A.zip b).map (fun p => recordOf x p.1 p.2),
      (bitEncode r).length ≤ 7 * X + 4 := by
    intro r hr
    obtain ⟨⟨row, e⟩, hp, rfl⟩ := List.mem_map.mp hr
    have he : e.1.size + e.2.size ≤ Bp.length :=
      (List.le_sum_of_mem (List.mem_map_of_mem (f := fun e => e.1.size + e.2.size)
        (List.of_mem_zip hp).2)).trans hbs
    have hrs : (row.map fun e => e.1.size + e.2.size).sum ≤ Ap.length :=
      (List.le_sum_of_mem (List.mem_map_of_mem
        (f := fun row => (row.map fun e => e.1.size + e.2.size).sum)
        (List.of_mem_zip hp).1)).trans hAs
    have hT := size_total_le x row e
    have hs : (total x row e - ((pick (row.map Prod.fst) x).sum + e.2)).size ≤
        (total x row e).size := Nat.size_le_size (Nat.sub_le _ _)
    rw [length_encode_record]
    simp only [recordOf]
    omega
  have hL := length_encode_list_le _ _ hrec
  have hlen : ((A.zip b).map fun p => recordOf x p.1 p.2).length ≤ X := by
    simp only [List.length_map, List.length_zip]
    omega
  change (delimit (bitEncode (if A = [] then [] else x)) ++
    bitEncode ((A.zip b).map fun p => recordOf x p.1 p.2)).length ≤ _
  rw [List.length_append, length_delimit, length_bitEncode_bits]
  have hm := Nat.mul_le_mul_right (2 * (7 * X + 4) + 1) hlen
  nlinarith

/-- **0-1 INTEGER PROGRAMMING FEASIBILITY belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem zeroOneILP_mem_NP :
    zeroOneILPDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 16 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun y => ?_⟩
  cases hy : bitDecode (α := ZeroOneILPInstance) y with
  | none =>
    simp [zeroOneILPDec, hy, verify_of_decode_none_left hy]
  | some i =>
    simp only [zeroOneILPDec, hy, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, x, hx, hf⟩
      refine ⟨bitEncode (certificateOf i x), ?_, ?_⟩
      · simpa using length_certificateOf_le hy hw hx
      · rw [verify_of_decode hy (bitDecode_bitEncode _)]
        exact check_complete hw hx hf
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some C =>
        rw [verify_of_decode hy hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.ZeroOneILP
