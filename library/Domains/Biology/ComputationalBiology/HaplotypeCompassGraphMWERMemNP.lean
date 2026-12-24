/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMWERDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Sym

/-!
# Minimum weighted edge removal on the compass graph belongs to NP

The MWER decision problem has a polynomial-time verifier with certificates no longer than
the input bit string.
-/

namespace WantedExt.Biology.ComputationalBiology.HaplotypeCompassGraphWanted

open Domains.Biology.ComputationalBiology.HaplotypeCompassGraph
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.MinimumErrorCorrection
open MetaMathlibExt.Complexity.NPComplete.CardinalitySubsetSum (polyFramedLength)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (Bits polyConst polySize polyEncode polyFromRaw)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Finset SimpleGraph

section Phasing

variable {m : ℕ} {F : Type} [Fintype F] (M : F → Fin m → Option Bool) (h : Fin m → Bool)

private def discard : Sym2 (Fin m) → Prop :=
  Sym2.lift ⟨fun k l => (compassGraph M).Adj k l ∧ majorityPhase M k l ≠ some (h k == h l), by
    intro k l
    dsimp only
    rw [adj_comm, majorityPhase, majorityPhase, weight_comm M k l]
    cases h k <;> cases h l <;> rfl⟩

open Classical in
private noncomputable def removed : Finset (Sym2 (Fin m)) :=
  (univ.sym2.filter fun e : Sym2 (Fin m) => ¬ e.IsDiag).filter (discard M h)

private theorem mem_removed (k l : Fin m) : s(k, l) ∈ removed M h ↔
    (compassGraph M).Adj k l ∧ majorityPhase M k l ≠ some (h k == h l) := by
  classical
  rw [removed, mem_filter, mem_filter, mem_sym2_iff, Sym2.mk_isDiag_iff]
  exact ⟨fun a => a.2, fun a => ⟨⟨fun _ _ => mem_univ _, a.1.ne⟩, a⟩⟩

-- Discard ties for free and pay for each majority the phasing contradicts. Conversely,
-- removing ties from a feasible remainder preserves cycle consistency, so the nonzero
-- edges left admit a common phasing.
private theorem feasible_iff_removal (K : ℕ) : IsMWERFeasible M K ↔
    ∃ p, (∑ e ∈ removed M p, |edgeWeight M e|) ≤ K := by
  classical
  constructor
  · rintro ⟨R, -, hK, hc⟩
    let G := (compassGraph M).deleteEdges ↑R
    let H := G.deleteEdges {e | edgeWeight M e = 0}
    have sub : H ≤ G := deleteEdges_le _
    have nz : ∀ ⦃k l⦄, H.Adj k l → weight M k l ≠ 0 :=
      fun _ _ a => (deleteEdges_adj.mp a).2
    obtain ⟨p, hp⟩ := (forall_not_isConflicting_iff_exists_phasing M nz).mp (by
      intro u c cyc
      have cyc' := cyc.mapLe sub
      have ok := hc u (c.mapLe sub) cyc'
      rwa [isConflicting_iff M cyc', Walk.edges_mapLe_eq_edges, ← isConflicting_iff M cyc] at ok)
    refine ⟨p, le_trans ?_ hK⟩
    calc
      _ = ∑ e ∈ (removed M p ∩ R), |edgeWeight M e| := by
        symm
        apply sum_subset inter_subset_left
        intro e
        refine Sym2.ind (fun k l he hn => ?_) e
        obtain ⟨a, bad⟩ := (mem_removed M p k l).mp he
        have out : s(k, l) ∉ R := fun he' => hn (mem_inter.mpr ⟨he, he'⟩)
        have z : edgeWeight M s(k, l) = 0 := by
          by_contra hz
          exact bad (hp (deleteEdges_adj.mpr ⟨deleteEdges_adj.mpr ⟨a, out⟩, hz⟩))
        rw [z, abs_zero]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => abs_nonneg _
  · rintro ⟨p, hp⟩
    refine ⟨removed M p, ?_, hp, ?_⟩
    · intro e
      exact Sym2.ind (fun k l he => ((mem_removed M p k l).mp he).1) e
    · intro u c _ bad
      apply bad
      refine ⟨p, fun d _ => ?_⟩
      obtain ⟨a, hn⟩ := deleteEdges_adj.mp d.adj
      exact by_contra fun hne => hn ((mem_removed M p _ _).mpr ⟨a, hne⟩)

private def penalty (k l : Fin m) : ℕ :=
  let same := pairCount M k l false false + pairCount M k l true true
  let diff := pairCount M k l false true + pairCount M k l true false
  if h k == h l then diff - same else same - diff

open Classical in
private theorem penalty_eq {k l : Fin m} (hlt : k < l) :
    (penalty M h k l : ℤ) = if discard M h s(k, l) then |edgeWeight M s(k, l)| else 0 := by
  classical
  simp only [discard, edgeWeight, Sym2.lift_mk]
  by_cases ha : (compassGraph M).Adj k l
  · rcases lt_trichotomy 0 (weight M k l) with hp | hz | hn
    · simp only [ha, true_and, majorityPhase, hp, ↓reduceIte, abs_of_pos hp, penalty]
      unfold weight at hp ⊢
      rcases Bool.eq_false_or_eq_true (h k == h l) with he | he <;> simp [he] <;> omega
    · simp [ha, majorityPhase, ← hz, penalty]
      unfold weight at hz
      split <;> omega
    · simp only [ha, true_and, majorityPhase, hn, hn.not_gt, ↓reduceIte, abs_of_neg hn, penalty]
      unfold weight at hn ⊢
      rcases Bool.eq_false_or_eq_true (h k == h l) with he | he <;> simp [he] <;> omega
  · have hz (a b : Bool) : pairCount M k l a b = 0 := by
      rw [pairCount, card_eq_zero, filter_eq_empty_iff]
      rintro i - ⟨h₁, h₂⟩
      exact ha ⟨hlt.ne, i, by simp [h₁], by simp [h₂]⟩
    simp [ha, penalty, hz]

private theorem cost_eq : (∑ e ∈ removed M h, |edgeWeight M e|) =
    ((∑ k, ∑ l, if k < l then penalty M h k l else 0 : ℕ) : ℤ) := by
  classical
  have hs : (univ : Finset (Fin m)).offDiag.filter (fun p => p.1 < p.2) =
      univ.filter (fun p : Fin m × Fin m => p.1 < p.2) := by
    ext p
    simp only [mem_filter, mem_offDiag, mem_univ, true_and]
    exact ⟨And.right, fun hl => ⟨hl.ne, hl⟩⟩
  rw [removed, sum_filter, sum_sym2_filter_not_isDiag, hs, sum_filter, Fintype.sum_prod_type]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  by_cases hl : k < l <;> simp [hl, penalty_eq M h]

end Phasing

/-! ### Reading the raw fields and counting votes -/

private def validRows (width rows : Bits) : Bool :=
  allF (fun n row => frameCountEq n row &&
    allF (fun _ v => decide (decodeNat v < 3)) [] row) width rows

private def votes (a b : Bool) (rows k l : Bits) : Bits :=
  (List.range (marks [true] rows).length).flatMap fun i =>
    let row := frameAt (encodeNat i) rows
    if decide (decodeNat (frameAt k row) = a.toNat) &&
        decide (decodeNat (frameAt l row) = b.toNat) then [true] else []

private def excess (against support : Bits) : Bits :=
  (List.range against.length).flatMap fun i => if i < support.length then [] else [true]

private def charge (rows w k l : Bits) : Bits :=
  let same := votes false false rows k l ++ votes true true rows k l
  let diff := votes false true rows k l ++ votes true false rows k l
  let side := fun j => (frameAt j (bitEncode w)).headD false
  if decide (decodeNat k < decodeNat l) then
    if side k == side l then excess diff same else excess same diff
  else []

-- Count the excess votes against the phasing in unary, once per unordered SNP pair.
-- The loops use the certificate length, not the binary width. With no fragments there
-- is no cost, so even an arbitrarily large width needs no witness bits.
private def bill (rows w : Bits) : Bits :=
  (List.range w.length).flatMap fun k =>
    (List.range w.length).flatMap fun l => charge rows w (encodeNat k) (encodeNat l)

private def verify (q : Bits × Bits) : Bool :=
  let width := firstFrame q.1
  let rows := firstFrame (afterFrame q.1)
  let bound := afterFrame (afterFrame q.1)
  (bitDecode (α := MinimumErrorCorrectionInstance) q.1).isSome && validRows width rows &&
    (frameCountEq [] rows || (decide (q.2.length = decodeNat width) &&
      !decide (decodeNat bound < (bill rows q.2).length)))

private theorem validRows_iff {rows width : Bits} {rs : List (List ℕ)} {m : ℕ}
    (hw : bitDecode width = some m) (hr : bitDecode rows = some rs) (K : ℕ) :
    validRows width rows = true ↔ WellFormed (m, rs, K) := by
  have hm : decodeNat width = m := Option.some.inj hw
  unfold validRows
  rw [allF_decode (Q := fun r => decide (r.length = m) && r.all fun x => decide (x < 3)) hr]
  · simp [WellFormed, Nat.lt_succ_iff]
  · intro r xs hx
    rw [frameCountEq_decode hx, hm, allF_decode (Q := fun x => decide (x < 3)) hx]
    intro v n hn
    rw [show decodeNat v = n from Option.some.inj hn]

private theorem loop_length (n : ℕ) (f : ℕ → Bits) :
    ((List.range n).flatMap f).length = ∑ i : Fin n, (f i).length := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Fin.sum_univ_castSucc, ih]

private theorem excess_length (against support : Bits) :
    (excess against support).length = against.length - support.length := by
  unfold excess
  induction against.length with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    by_cases hn : n < support.length <;> simp [hn] <;> omega

private theorem row_count {rows : Bits} {rs : List (List ℕ)} (hr : bitDecode rows = some rs) :
    (marks [true] rows).length = rs.length := by
  change (undelimitBlocks rows).bind (List.mapM bitDecode) = some rs at hr
  obtain ⟨bs, hb, hd⟩ := Option.bind_eq_some_iff.mp hr
  rw [blocks_decode_sound hb, marks_frames, ← (List.mapM_eq_some_iff_forall₂.mp hd).length_eq]
  simp

private theorem at_index {α : Type} [BitstringEncoding α] {x : Bits} {xs : List α}
    (hx : bitDecode x = some xs) {j : ℕ} (hj : j < xs.length) :
    bitDecode (frameAt (encodeNat j) x) = some xs[j] := by
  simpa only [decode_encodeNat] using
    frameAt_decode hx (j := encodeNat j) (by simpa only [decode_encodeNat] using hj)

private theorem allele_iff (n : ℕ) (a : Bool) : entryOfCode n = some a ↔ n = a.toNat := by
  match n with
  | 0 | 1 | _ + 2 => cases a <;> simp [entryOfCode]

section Matrix

variable {rows : Bits} {rs : List (List ℕ)} {m K : ℕ}
  (hr : bitDecode rows = some rs) (hw : WellFormed (m, rs, K))

include hr hw in
private theorem votes_length (a b : Bool) (k l : Fin m) :
    (votes a b rows (encodeNat k) (encodeNat l)).length =
      pairCount (matrixOf (m, rs, K)) k l a b := by
  rw [votes, row_count hr, loop_length, pairCount, card_filter]
  apply sum_congr rfl
  intro i _
  have hi := at_index hr i.isLt
  have len : rs[i.val].length = m := (hw _ (List.getElem_mem i.isLt)).1
  have val (j : Fin m) : decodeNat (frameAt (encodeNat j) (frameAt (encodeNat i) rows)) =
      rs[i.val].getD j 2 := by
    have hj : j.val < rs[i.val].length := len.symm ▸ j.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    exact Option.some.inj (at_index hi hj)
  simp only [val, matrixOf, List.get_eq_getElem, allele_iff, Bool.and_eq_true, decide_eq_true_eq]
  split <;> rfl

include hr hw in
private theorem bill_length (p : Fin m → Bool) :
    (bill rows (List.ofFn p)).length =
      ∑ k, ∑ l, if k < l then penalty (matrixOf (m, rs, K)) p k l else 0 := by
  have bit (j : Fin m) : (frameAt (encodeNat j) (bitEncode (List.ofFn p))).headD false = p j := by
    have hj : j.val < (List.ofFn p).length := by simp
    rw [bool_eq_of_decode (at_index (bitDecode_bitEncode (List.ofFn p)) hj)]
    simp
  simp only [bill, List.length_ofFn, loop_length]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  simp only [charge, decode_encodeNat, decide_eq_true_eq, bit, Fin.lt_def]
  split
  · unfold penalty
    split <;> simp only [excess_length, List.length_append, votes_length hr hw]
  · rfl

end Matrix

/-! ### Polynomial time on arbitrary bit strings -/

private theorem polyWidth {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun s => encodeNat (f s).length) := by
  have h := (hf.comp polyFramedLength).comp polyFirstFrame
  convert h using 2 with s
  simpa using (firstFrame_delimit (encodeNat (f s).length) []).symm

private theorem polyLoop {f : Bits → Bits} (hf : IsPolyTime f) {g : Bits → ℕ → Bits}
    (hg : IsPolyTime fun s => g (afterFrame s) (firstFrame s).length) :
    IsPolyTime fun s => (List.range (f s).length).flatMap (g s) := by
  apply polyFlatMapRange _ hg
  simpa only [Function.comp_def, Polynomial.eval_X] using hf.comp (polySize Polynomial.X)

private theorem polyValidRows {width rows : Bits → Bits} (hw : IsPolyTime width)
    (hr : IsPolyTime rows) : IsPolyTime fun s => validRows (width s) (rows s) := by
  unfold validRows
  apply polyAllF _ hw hr
  refine combine Bool.and (polyFrameCountEq polyFirstFrame polyAfterFrame) ?_
  apply polyAllF _ (polyConst []) polyAfterFrame
  simpa only [decode_encodeNat] using polyNatLt polyAfterFrame (polyConst (encodeNat 3))

private theorem polyVotes (a b : Bool) {rows k l : Bits → Bits} (hr : IsPolyTime rows)
    (hk : IsPolyTime k) (hl : IsPolyTime l) :
    IsPolyTime fun s => votes a b (rows s) (k s) (l s) := by
  have hm : IsPolyTime (marks [true]) := polyBlocks _ _ _
  unfold votes
  apply polyLoop (hr.comp hm)
  have hi := polyFrameAt (polyWidth polyFirstFrame) (polyAfterFrame.comp hr)
  have ha := polyNatEq (polyFrameAt (polyAfterFrame.comp hk) hi) (polyConst (encodeNat a.toNat))
  have hb := polyNatEq (polyFrameAt (polyAfterFrame.comp hl) hi) (polyConst (encodeNat b.toNat))
  simpa only [Function.comp_def, decode_encodeNat] using
    polyIte (combine Bool.and ha hb) (polyConst [true]) (polyConst [])

private theorem polyExcess {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => excess (a s) (b s) := by
  unfold excess
  apply polyLoop ha
  have h := polyNatLt (polyWidth polyFirstFrame) (polyWidth (polyAfterFrame.comp hb))
  simpa only [Function.comp_def, decode_encodeNat, decide_eq_true_eq] using
    polyIte h (polyConst []) (polyConst [true])

private theorem polyCharge {rows w k l : Bits → Bits} (hr : IsPolyTime rows) (hw : IsPolyTime w)
    (hk : IsPolyTime k) (hl : IsPolyTime l) :
    IsPolyTime fun s => charge (rows s) (w s) (k s) (l s) := by
  have hs := polyAppend (polyVotes false false hr hk hl) (polyVotes true true hr hk hl)
  have hd := polyAppend (polyVotes false true hr hk hl) (polyVotes true false hr hk hl)
  have he := hw.comp polyEncode
  have hp := combine (fun a b => a == b) (polyHead (polyFrameAt hk he))
    (polyHead (polyFrameAt hl he))
  exact polyIte (polyNatLt hk hl) (polyIte hp (polyExcess hd hs) (polyExcess hs hd)) (polyConst [])

private theorem polyBill {rows w : Bits → Bits} (hr : IsPolyTime rows) (hw : IsPolyTime w) :
    IsPolyTime fun s => bill (rows s) (w s) := by
  unfold bill
  apply polyLoop hw
  apply polyLoop (polyAfterFrame.comp hw)
  have hc := polyAfterFrame.comp polyAfterFrame
  exact polyCharge (hc.comp hr) (hc.comp hw) (polyWidth (polyAfterFrame.comp polyFirstFrame))
    (polyWidth polyFirstFrame)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hm := hx.comp polyFirstFrame
  have hr := (hx.comp polyAfterFrame).comp polyFirstFrame
  have hK := (hx.comp polyAfterFrame).comp polyAfterFrame
  have hi : PolyDecodable MinimumErrorCorrectionInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
      polyDecodable_nat)
  have hv := combine Bool.and (combine Bool.and (hi _ hx) (polyValidRows hm hr))
    (combine Bool.or (polyFrameCountEq (polyConst []) hr)
      (combine Bool.and (polyNatEq (polyWidth hw) hm)
        (polyNotB (polyNatLt hK (polyWidth (polyBill hr hw))))))
  apply polyFromRaw hv
  rintro ⟨x, w⟩
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    decode_encodeNat, verify]

/-! ### Certificate equivalence and length bound -/

private theorem certificate_iff {x : Bits} {rs : List (List ℕ)} {m K : ℕ}
    (hx : bitDecode x = some (m, rs, K)) :
    WellFormed (m, rs, K) ∧ IsMWERFeasible (matrixOf (m, rs, K)) K ↔
      ∃ w : Bits, w.length ≤ x.length ∧ verify (x, w) = true := by
  obtain ⟨hm, ht⟩ := decode_pair_fields hx
  obtain ⟨hr, hK⟩ := decode_pair_fields ht
  have hm' : decodeNat (firstFrame x) = m := Option.some.inj hm
  have hK' : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hK
  have hz : decodeNat [] = 0 := rfl
  simp only [verify, hx, Option.isSome_some, Bool.and_eq_true, Bool.or_eq_true, true_and,
    validRows_iff hm hr K, frameCountEq_decode hr, hz, List.length_eq_zero_iff,
    decide_eq_true_eq, ← decide_not, not_lt, hm', hK',
    feasible_iff_removal, cost_eq, Int.ofNat_le]
  constructor
  · rintro ⟨hw, p, hp⟩
    by_cases hempty : rs = []
    · exact ⟨[], by simp, hw, Or.inl hempty⟩
    have hlen : m ≤ x.length := by
      have hsum := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hr
      have h₁ := length_frames x
      have h₂ := length_frames (afterFrame x)
      cases rs with
      | nil => contradiction
      | cons r rs =>
        have he : r.length = m := (hw r List.mem_cons_self).1
        simp only [List.map_cons, List.sum_cons] at hsum
        omega
    refine ⟨List.ofFn p, by simpa, hw, Or.inr ⟨List.length_ofFn, ?_⟩⟩
    rwa [bill_length hr hw]
  · rintro ⟨w, -, hw, h⟩
    refine ⟨hw, ?_⟩
    rcases h with rfl | ⟨rfl, hb⟩
    · refine ⟨fun _ => false, ?_⟩
      simp [penalty, pairCount]
    · refine ⟨w.get, ?_⟩
      rw [← bill_length hr hw, List.ofFn_get]
      exact hb

/-- **MWER belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time.

Source: D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent
shared tracts, Bioinformatics 29 (2013), i352–i360, Section 3.1 (membership in NP). -/
public theorem mwer_mem_NP : mwerDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.X, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MinimumErrorCorrectionInstance) x with
  | none => simp [mwerDec, hx, verify]
  | some i =>
    obtain ⟨m, rs, K⟩ := i
    simp only [mwerDec, hx, decide_eq_true_eq, Polynomial.eval_X]
    exact certificate_iff hx

end WantedExt.Biology.ComputationalBiology.HaplotypeCompassGraphWanted
