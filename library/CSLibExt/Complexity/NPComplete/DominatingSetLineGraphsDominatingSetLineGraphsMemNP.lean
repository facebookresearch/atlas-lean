/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DominatingSetLineGraphsDefs
import CSLibExt.Complexity.NPComplete.IntervalGraphCompletionLineGraphsMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.Preimage
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import Mathlib.Data.Finset.Sort

/-!
# DOMINATING SET belongs to NP for line graphs

This module proves `dominatingSetLineGraphs_mem_NP`. Line-graph recognition reuses the
certificate for interval graph completion with an unrestricted completion budget. A dominating
set is represented by its size and its omitted vertices, so isolated vertices need no records.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetLineGraphs

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open DominatingSet (DominatingSetInstance Graph DominatingSetFeasible)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (polyConst polyFromRaw polySize polyLengthLe)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

section Helpers

private abbrev Bits := List Bool

open Classical in
private noncomputable def lineDec (x : Bits) : Bool :=
  match bitDecode (α := DominatingSetInstance) x with
  | none => false
  | some i => decide (DominatingSet.WellFormed i ∧ SimpleGraph.IsLineGraph (Graph i))

private def completionInput (x : Bits) : Bits :=
  if (bitDecode (α := DominatingSetInstance) x).isSome then
    delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++
      encodeNat (decodeNat (firstFrame x) * decodeNat (firstFrame x) + 1))
  else []

private theorem completionInput_decode {x : Bits} {n k : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, E, k)) :
    bitDecode (α := DominatingSetInstance) (completionInput x) = some (n, E, n * n + 1) := by
  obtain ⟨hn, ht⟩ := decode_pair_fields hx
  obtain ⟨he, -⟩ := decode_pair_fields ht
  simp only [completionInput, hx, Option.isSome_some, ite_true, Option.some.inj hn]
  have hbudget : bitDecode (α := ℕ) (encodeNat (n * n + 1)) = some (n * n + 1) :=
    bitDecode_bitEncode _
  simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
    undelimit_delimit, hn, he, hbudget, Option.bind_some, Option.map_some]

private theorem completion_exists (n k : ℕ) (E : List (ℕ × ℕ)) :
    IntervalGraphCompletion.IntervalGraphCompletionFeasible (n, E, k + n * n + 1) := by
  classical
  refine ⟨⊤, le_top, ?_, ?_⟩
  · have hc : Fintype.card (Sym2 (Fin n)) ≤ n * n := by
      simpa using Fintype.card_le_of_surjective
        (fun p : Fin n × Fin n => s(p.1, p.2)) Sym2.mk_surjective
    have bound : (⊤ : SimpleGraph (Fin n)).edgeSet.ncard ≤
        Fintype.card (Sym2 (Fin n)) := by
      simpa only [Nat.card_eq_fintype_card] using
        (Set.ncard_le_card (⊤ : SimpleGraph (Fin n)).edgeSet)
    change ((⊤ : SimpleGraph (Fin n)).edgeSet \ _).ncard ≤ k + n * n + 1
    calc
      _ ≤ (⊤ : SimpleGraph (Fin n)).edgeSet.ncard := Set.ncard_le_ncard Set.sdiff_subset
      _ ≤ n * n := bound.trans hc
      _ ≤ k + n * n + 1 := by omega
  · refine ⟨fun _ => 0, fun _ => 0, fun _ => le_rfl, fun u v huv => ?_⟩
    simp [huv]

private theorem completionInput_correct (x : Bits) :
    lineDec x = IntervalGraphCompletionLineGraphs.intervalGraphCompletionLineGraphsDec
      (completionInput x) := by
  classical
  cases hx : bitDecode (α := DominatingSetInstance) x with
  | none =>
    simp [lineDec, hx, completionInput,
      IntervalGraphCompletionLineGraphs.intervalGraphCompletionLineGraphsDec,
      Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit]
  | some i =>
    obtain ⟨n, E, k⟩ := i
    rw [lineDec, hx, IntervalGraphCompletionLineGraphs.intervalGraphCompletionLineGraphsDec,
      completionInput_decode hx]
    have hf := completion_exists n 0 E
    simp only [Nat.zero_add] at hf
    simp [IntervalGraphCompletionLineGraphs.WellFormed, IntervalGraphCompletion.WellFormed,
      DominatingSet.WellFormed, Graph, IntervalGraphCompletion.Graph, hf]

private theorem polyIdentity : IsPolyTime (id : Bits → Bits) :=
  polyFromRaw (f := unframeBits) (polyBlocks [] (fun b => [b]) (fun _ => []))
    unframeBits_encode

private theorem polyCompletionInput : IsPolyTime completionInput := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have nat := polyDecodable_nat
  have pairs := polyDecodable_list (polyDecodable_prod nat nat)
  have dec := polyDecodable_prod nat (polyDecodable_prod pairs nat)
  have one := polyConst (encodeNat 1)
  have payload := polyPack f (polyPack (a.comp f) (polyEncodeAdd (polyEncodeMul f f) one))
  have raw := polyIte (dec _ (show IsPolyTime (id : Bits → Bits) from
    polyIdentity)) payload (polyConst [])
  convert raw using 2 with x
  simp only [completionInput, Function.comp_apply, decode_encodeNat, id_eq]

private theorem line_mem_NP : lineDec ∈ Cslib.Complexity.NP :=
  mem_NP_of_polyManyOneRed
    IntervalGraphCompletionLineGraphs.intervalGraphCompletionLineGraphs_mem_NP
    ⟨completionInput, polyCompletionInput, completionInput_correct⟩

private def CutCovered (E : List (ℕ × ℕ)) (D : List ℕ) : Prop :=
  ∀ v ∈ D, ∃ e ∈ E, (e.1 = v ∧ e.2 ∉ D) ∨ (e.2 = v ∧ e.1 ∉ D)

private theorem feasible_of_cut {n k m : ℕ} {E : List (ℕ × ℕ)} {D : List ℕ}
    (hw : DominatingSet.WellFormed (n, E, k)) (hm : m ≤ k)
    (hcount : m + D.length = n) (hnd : D.Nodup) (hb : ∀ v ∈ D, v < n)
    (hcut : CutCovered E D) : DominatingSetFeasible (n, E, k) := by
  classical
  let T := Finset.univ.filter fun v : Fin n => v.val ∈ D
  have mem (v : Fin n) : v ∈ T ↔ v.val ∈ D := by simp [T]
  have image : T.image Fin.val = D.toFinset := by
    ext a
    simp only [Finset.mem_image, List.mem_toFinset]
    exact ⟨fun ⟨v, hv, he⟩ => he ▸ (mem v).mp hv,
      fun ha => ⟨⟨a, hb a ha⟩, (mem _).mpr ha, rfl⟩⟩
  have hc : T.card = D.length := by
    have := congrArg Finset.card image
    simpa [Finset.card_image_of_injective _ Fin.val_injective,
      List.toFinset_card_of_nodup hnd] using this
  refine ⟨Tᶜ, ?_, fun v => ?_⟩
  · rw [Finset.card_compl, Fintype.card_fin, hc]
    change n - D.length ≤ k
    omega
  · by_cases hv : v.val ∈ D
    · obtain ⟨⟨a, b⟩, he, hcross⟩ := hcut v.val hv
      obtain ⟨ha, hb', -, -⟩ := hw.2 _ he
      change (a = v.val ∧ b ∉ D) ∨ (b = v.val ∧ a ∉ D) at hcross
      rcases hcross with ⟨rfl, hout⟩ | ⟨rfl, hout⟩
      · refine Or.inr ⟨⟨b, hb'⟩, Finset.mem_compl.mpr (mt (mem _).mp hout), ?_⟩
        refine ⟨fun e => hout ?_, Or.inr he⟩
        have ev : b = v.val := congrArg Fin.val e
        simpa only [ev] using hv
      · refine Or.inr ⟨⟨a, ha⟩, Finset.mem_compl.mpr (mt (mem _).mp hout), ?_⟩
        refine ⟨fun e => hout ?_, Or.inl he⟩
        have ev : a = v.val := congrArg Fin.val e
        simpa only [ev] using hv
    · exact Or.inl (Finset.mem_compl.mpr (mt (mem _).mp hv))

private theorem cut_of_feasible {n k : ℕ} {E : List (ℕ × ℕ)}
    (hf : DominatingSetFeasible (n, E, k)) :
    ∃ m D, m ≤ k ∧ m + D.length = n ∧ D.Pairwise (· < ·) ∧
      (∀ v ∈ D, v < n) ∧ CutCovered E D ∧ D.length ≤ 2 * E.length := by
  classical
  obtain ⟨S, hsize, hdom⟩ := hf
  let D := (Sᶜ.image Fin.val).sort (· ≤ ·)
  have hd (v : Fin n) : v.val ∈ D ↔ v ∉ S := by
    simp [D, Fin.val_injective.eq_iff]
  have ordered : D.Pairwise (· < ·) := (Sᶜ.image Fin.val).sortedLT_sort.pairwise
  have cut : CutCovered E D := by
    intro a ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_sort _ |>.mp ha)
    obtain ⟨u, hu, hadj⟩ := (hdom v).resolve_left (Finset.mem_compl.mp hv)
    have hout : u.val ∉ D := fun h => (hd u).mp h hu
    rcases hadj.2 with he | he
    · exact ⟨_, he, Or.inr ⟨rfl, hout⟩⟩
    · exact ⟨_, he, Or.inl ⟨rfl, hout⟩⟩
  refine ⟨S.card, D, hsize, ?_, ordered, ?_, cut, ?_⟩
  · have hle : S.card ≤ n := by simpa using S.card_le_univ
    simp only [D, Finset.length_sort, Finset.card_image_of_injective _ Fin.val_injective,
      Finset.card_compl, Fintype.card_fin]
    omega
  · intro a ha
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_sort _ |>.mp ha)
    exact v.isLt
  · have sub : D ⊆ E.map Prod.fst ++ E.map Prod.snd := by
      intro a ha
      obtain ⟨e, he, hc⟩ := cut a ha
      rcases hc with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact List.mem_append_left _ (List.mem_map_of_mem he)
      · exact List.mem_append_right _ (List.mem_map_of_mem he)
    simpa [two_mul] using List.Nodup.length_le_of_subset (ordered.imp ne_of_lt) sub

private def increasing (N D : Bits) : Bool :=
  all2 (fun _ a b => decide (decodeNat a < decodeNat b)) [] D
    (afterFrame (D ++ delimit N))

private theorem increasing_iff {D : Bits} {ds : List ℕ}
    (hd : bitDecode D = some ds) (N : Bits) :
    increasing N D = true ↔ ds.Pairwise (· < ·) ∧ ∀ a ∈ ds, a < decodeNat N := by
  rw [decode_list_nat] at hd
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hd
  rw [blocks_decode_sound hb]
  have shift : afterFrame ((bs.map delimit).flatten ++ delimit N) =
      ((bs ++ [N]).tail.map delimit).flatten := by
    cases bs with
    | nil => simpa using afterFrame_delimit N []
    | cons => simp [List.append_assoc]
  have chain : increasing N (bs.map delimit).flatten = true ↔
      ((bs ++ [N]).map decodeNat).IsChain (· < ·) := by
    rw [increasing, shift, all2_frames, List.isChain_map, List.isChain_iff_forall₂,
      List.dropLast_concat, List.forall₂_iff_zip]
    simp
  rw [chain, List.isChain_iff_pairwise, List.map_append, List.pairwise_append]
  simp

private def countCheck (N M D : Bits) : Bool :=
  Cslib.Complexity.Karp.SSVerify.ssCheck
    (delimit (Cslib.Complexity.FramedCNF.normalizeNat N) ++
      (delimit (Cslib.Complexity.FramedCNF.normalizeNat M) ++
        marks (delimit (encodeNat 1)) D)) (true :: marks [true] D)

private theorem countCheck_iff {D : Bits} {ds : List ℕ}
    (hd : bitDecode D = some ds) (N M : Bits) :
    countCheck N M D = true ↔ decodeNat M + ds.length = decodeNat N := by
  rw [decode_list_nat] at hd
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hd
  have ones (j : ℕ) : (Cslib.Complexity.Karp.SSVerify.pick
      (List.replicate j 1) (List.replicate j true)).sum = j := by
    induction j with
    | zero => rfl
    | succ j ih => simp [List.replicate_succ, Cslib.Complexity.Karp.SSVerify.pick, ih, Nat.add_comm]
  simp only [countCheck, blocks_decode_sound hb, marks_frames, List.length_map,
    List.flatten_replicate_singleton, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  have repeated : (List.replicate bs.length (delimit (encodeNat 1))).flatten =
      (List.replicate bs.length 1).flatMap (fun a => delimit (encodeNat a)) := by
    simp [List.flatMap_def]
  rw [repeated]
  change Cslib.Complexity.Karp.SSVerify.ssCheck
    (Cslib.Complexity.Karp.encodeSS (decodeNat M :: List.replicate bs.length 1) (decodeNat N))
    _ = true ↔ _
  rw [Cslib.Complexity.Karp.SSVerify.ssCheck_encode]
  simp [Cslib.Complexity.Karp.SSVerify.pick, ones]

private def cutEdge (ctx e : Bits) : Bool :=
  let D := firstFrame ctx
  let v := afterFrame ctx
  (decide (decodeNat (firstFrame e) = decodeNat v) &&
    !ClosureCertificatesRaw.natMemRaw D (afterFrame e)) ||
  (decide (decodeNat (afterFrame e) = decodeNat v) &&
    !ClosureCertificatesRaw.natMemRaw D (firstFrame e))

private def coveredVertex (ctx v : Bits) : Bool :=
  anyF cutEdge (delimit (afterFrame ctx) ++ v) (firstFrame ctx)

private theorem coveredVertex_iff {D E : Bits} {ds : List ℕ} {es : List (ℕ × ℕ)}
    (hd : bitDecode D = some ds) (he : bitDecode E = some es) :
    allF coveredVertex (delimit E ++ D) D = true ↔ CutCovered es ds := by
  have run (v : Bits) : coveredVertex (delimit E ++ D) v = es.any fun e =>
      decide (e.1 = decodeNat v ∧ e.2 ∉ ds ∨ e.2 = decodeNat v ∧ e.1 ∉ ds) := by
    simp only [coveredVertex, firstFrame_delimit, afterFrame_delimit]
    apply anyF_decode he
    intro e p hp
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hp
    simp [cutEdge, ClosureCertificatesRaw.natMemRaw_eq hd, Option.some.inj h₁,
      Option.some.inj h₂]
  rw [allF_decode (Q := fun a => es.any fun e =>
    decide (e.1 = a ∧ e.2 ∉ ds ∨ e.2 = a ∧ e.1 ∉ ds)) hd]
  · simp [CutCovered]
  · intro v a ha
    rw [run, Option.some.inj ha]

private def domFields (N E K M D : Bits) : Bool :=
  decide (0 < decodeNat K) && !decide (decodeNat N < decodeNat K) &&
    !decide (decodeNat K < decodeNat M) && countCheck N M D && increasing N D &&
    allF coveredVertex (delimit E ++ D) D

private theorem domFields_iff {N E K D : Bits} {n k : ℕ} {es : List (ℕ × ℕ)}
    {ds : List ℕ} (hn : bitDecode N = some n) (he : bitDecode E = some es)
    (hk : bitDecode K = some k) (hd : bitDecode D = some ds) (M : Bits) :
    domFields N E K M D = true ↔ 0 < k ∧ k ≤ n ∧ decodeNat M ≤ k ∧
      decodeNat M + ds.length = n ∧ ds.Pairwise (· < ·) ∧
      (∀ a ∈ ds, a < n) ∧ CutCovered es ds := by
  simp only [domFields, Bool.and_eq_true, increasing_iff hd, countCheck_iff hd,
    coveredVertex_iff hd he, Option.some.inj hn, Option.some.inj hk, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt, and_assoc]

private def verify (p : Polynomial ℕ) (R : Bits × Bits → Bool) (q : Bits × Bits) : Bool :=
  let W := firstFrame q.2
  let M := firstFrame (afterFrame q.2)
  let D := afterFrame (afterFrame q.2)
  decide (W.length ≤ p.eval q.1.length) && R (q.1, W) &&
    (bitDecode (α := List ℕ) D).isSome &&
    domFields (firstFrame q.1) (firstFrame (afterFrame q.1))
      (afterFrame (afterFrame q.1)) M D

private theorem polyDomFields {N E K M D : Bits → Bits}
    (hn : IsPolyTime N) (he : IsPolyTime E) (hk : IsPolyTime K)
    (hm : IsPolyTime M) (hd : IsPolyTime D) :
    IsPolyTime fun s => domFields (N s) (E s) (K s) (M s) (D s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have norm := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have mark (b : Bits) : IsPolyTime (marks b) := polyBlocks _ _ _
  have count := (polyPair (polyPack (hn.comp norm) (polyPack (hm.comp norm)
    (hd.comp (mark (delimit (encodeNat 1))))))
    (polyAppend (polyConst [true]) (hd.comp (mark [true])))).comp
      Cslib.Complexity.Karp.isPolyTime_ssCheck
  have order := polyAll2 (P := fun _ x y => decide (decodeNat x < decodeNat y))
    (polyNatLt (a.comp f) (a.comp a)) (polyConst []) hd
    ((polyAppend hd (hn.comp polyDelimit)).comp a)
  have edge : IsPolyTime fun s => cutEdge (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (a.comp f) (f.comp a))
        (polyNotB (ClosureCertificatesRaw.polyNatMemRaw (f.comp f) (a.comp a))))
      (combine Bool.and (polyNatEq (a.comp a) (f.comp a))
        (polyNotB (ClosureCertificatesRaw.polyNatMemRaw (f.comp f) (a.comp f))))
  have vertex : IsPolyTime fun s => coveredVertex (firstFrame s) (afterFrame s) :=
    polyAnyF edge (polyPack (f.comp a) a) (f.comp f)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polyNatLt (polyConst []) hk) (polyNotB (polyNatLt hn hk)))
      (polyNotB (polyNatLt hk hm))) count) order)
    (polyAllF vertex (polyPack he hd) hd)

private theorem polyVerify (p : Polynomial ℕ) {R : Bits × Bits → Bool}
    (hR : IsPolyTime R) : IsPolyTime (verify p R) := by
  have unframe : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp unframe
  have w := polyAfterFrame.comp unframe
  have W := w.comp polyFirstFrame
  have M := (w.comp polyAfterFrame).comp polyFirstFrame
  have D := (w.comp polyAfterFrame).comp polyAfterFrame
  have budget := (polyPair (x.comp (polySize p)) W).comp polyLengthLe
  have relation := (polyPair x W).comp hR
  have fields := polyDomFields (x.comp polyFirstFrame)
    ((x.comp polyAfterFrame).comp polyFirstFrame)
    ((x.comp polyAfterFrame).comp polyAfterFrame) M D
  have check := combine Bool.and (combine Bool.and (combine Bool.and budget relation)
    (polyDecodable_list polyDecodable_nat _ D)) fields
  apply polyFromRaw check
  rintro ⟨a, b⟩
  simp only [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    List.length_replicate]
  rfl

private theorem short_cut {x : Bits} {n k m : ℕ} {E : List (ℕ × ℕ)} {D : List ℕ}
    (hx : bitDecode x = some (n, E, k)) (hc : m + D.length = n)
    (hb : ∀ a ∈ D, a < n) (hl : D.length ≤ 2 * E.length) :
    (delimit (bitEncode m) ++ bitEncode D).length ≤ 20 * (x.length + 1) ^ 2 := by
  have he := decoded_middle_list_length_le hx
  have hn : n.size ≤ x.length + 1 := by
    obtain ⟨N, T, rfl, hN, -⟩ := decoded_pair_parts hx
    have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le N
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, Option.some.inj hN,
      BinaryNatEncoding.length_encodeNat] at h
    simp only [List.length_append, length_delimit]
    omega
  have hm := (Nat.size_le_size (show m ≤ n by omega)).trans hn
  have hd := list_nat_encode_length_le D (x.length + 1) fun a ha =>
    (Nat.size_le_size (hb a ha).le).trans hn
  have bound := hd.trans (Nat.mul_le_mul_right _ (hl.trans (Nat.mul_le_mul_left 2 he)))
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  nlinarith

private theorem verifies {p : Polynomial ℕ} {R : Bits × Bits → Bool}
    (hline : ∀ x, lineDec x ↔ ∃ w : Bits, w.length ≤ p.eval x.length ∧ R (x, w))
    (x : Bits) : dominatingSetLineGraphsDec x ↔
      ∃ w : Bits, w.length ≤ (2 * p + Polynomial.C 24 * (Polynomial.X + 1) ^ 2).eval
        x.length ∧ verify p R (x, w) := by
  classical
  cases hx : bitDecode (α := DominatingSetInstance) x with
  | none =>
    simp only [dominatingSetLineGraphsDec, hx, Bool.false_eq_true, false_iff]
    rintro ⟨w, -, hv⟩
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at hv
    have h := (hline x).mpr ⟨firstFrame w, hv.1.1.1, hv.1.1.2⟩
    simp [lineDec, hx] at h
  | some i =>
    obtain ⟨n, E, k⟩ := i
    obtain ⟨hn, ht⟩ := decode_pair_fields hx
    obtain ⟨he, hk⟩ := decode_pair_fields ht
    simp only [dominatingSetLineGraphsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hw, hpos, hkn, hg⟩, hf⟩
      have line : lineDec x = true := by simp [lineDec, hx, hw, hg]
      obtain ⟨W, hW, hR⟩ := (hline x).mp line
      obtain ⟨m, ds, hm, hc, ho, hb, hcov, hl⟩ := cut_of_feasible hf
      refine ⟨delimit W ++ (delimit (bitEncode m) ++ bitEncode ds), ?_, ?_⟩
      · have hshort := short_cut hx hc hb hl
        simp only [List.length_append, length_delimit] at hshort
        simp only [List.length_append, length_delimit, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
        nlinarith
      · simp only [verify, firstFrame_delimit, afterFrame_delimit, bitDecode_bitEncode,
          Option.isSome_some, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨⟨hW, hR⟩, trivial⟩, ?_⟩
        exact (domFields_iff hn he hk (bitDecode_bitEncode ds) (bitEncode m)).mpr
          ⟨hpos, hkn, by simpa using hm, by simpa using hc, ho, hb, hcov⟩
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨⟨⟨hbudget, hR⟩, hds⟩, hfields⟩ := hv
      have line := (hline x).mpr ⟨_, hbudget, hR⟩
      have hgraph : DominatingSet.WellFormed (n, E, k) ∧
          SimpleGraph.IsLineGraph (Graph (n, E, k)) := by
        simpa [lineDec, hx] using line
      obtain ⟨ds, hd⟩ := Option.isSome_iff_exists.mp hds
      obtain ⟨hpos, hkn, hm, hc, ho, hb, hcov⟩ :=
        (domFields_iff hn he hk hd _).mp hfields
      exact ⟨⟨hgraph.1, hpos, hkn, hgraph.2⟩,
        feasible_of_cut hgraph.1 hm hc (ho.imp ne_of_lt) hb hcov⟩

end Helpers

/-- **DOMINATING SET belongs to NP for line graphs.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem dominatingSetLineGraphs_mem_NP :
    dominatingSetLineGraphsDec ∈ Cslib.Complexity.NP
    := by
  obtain ⟨p, R, hR, hline⟩ := line_mem_NP
  exact ⟨2 * p + Polynomial.C 24 * (Polynomial.X + 1) ^ 2, verify p R,
    polyVerify p hR, verifies hline⟩

end MetaMathlibExt.Complexity.NPComplete.DominatingSetLineGraphs
