/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetBipartiteDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Finset.Sort

/-!
# DOMINATING SET on bipartite graphs belongs to NP

The binary vertex count `n` can be exponentially larger than the edge list. Instead of listing
all vertices of a dominating set, the certificate lists the vertices **omitted** from it, in
increasing order. Each must have an edge to a vertex outside the list, so there are at most
twice as many entries as edges. In particular, no isolated vertex needs to be listed.

The certificate also gives the set's size `m` and a two-colouring of the edge endpoints for
the GRAPH COLORING verifier. The SUBSET-SUM verifier checks that `m` plus one for
each omitted vertex equals `n`. Neither verifier needs to enumerate `Fin n`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetBipartite

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open DominatingSet (DominatingSetInstance DominatingSetFeasible Graph)
open GraphColoring.Verification (gcCheck ok)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.FramedCNF Cslib.Complexity.Karp
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Describing a dominating set by its complement -/

private def Covered (es : List (ℕ × ℕ)) (ds : List ℕ) : Prop :=
  ∀ v ∈ ds, ∃ e ∈ es, (v = e.1 ∧ e.2 ∉ ds) ∨ (v = e.2 ∧ e.1 ∉ ds)

private theorem of_omissions {n k m : ℕ} {es : List (ℕ × ℕ)} {ds : List ℕ}
    (hw : DominatingSet.WellFormed (n, es, k)) (hm : m ≤ k) (hs : m + ds.length = n)
    (ho : ds.Pairwise (· < ·)) (hb : ∀ v ∈ ds, v < n) (hc : Covered es ds) :
    DominatingSetFeasible (n, es, k) := by
  let D := Finset.univ.filter fun v : Fin n => v.val ∈ ds
  have hD (v : Fin n) : v ∈ D ↔ v.val ∈ ds := by simp [D]
  have him : D.image Fin.val = ds.toFinset := by
    ext v
    rw [Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (hD u).mp hu
    · intro hv
      exact ⟨⟨v, hb v hv⟩, (hD _).mpr hv, rfl⟩
  refine ⟨Dᶜ, ?_, fun v => ?_⟩
  · have hcard := congrArg Finset.card him
    rw [Finset.card_image_of_injective _ Fin.val_injective,
      List.toFinset_card_of_nodup (ho.imp ne_of_lt)] at hcard
    change Dᶜ.card ≤ k
    rw [Finset.card_compl, Fintype.card_fin, hcard]
    omega
  · by_cases hv : v.val ∈ ds
    · right
      obtain ⟨⟨a, b⟩, he, h⟩ := hc v.val hv
      obtain ⟨ha, hb', -, -⟩ := hw.2 _ he
      rcases h with ⟨rfl, hout⟩ | ⟨rfl, hout⟩
      · refine ⟨⟨b, hb'⟩, Finset.mem_compl.mpr (mt (hD _).mp hout), ?_⟩
        exact ⟨fun h => hout (congrArg Fin.val h ▸ hv), Or.inr he⟩
      · refine ⟨⟨a, ha⟩, Finset.mem_compl.mpr (mt (hD _).mp hout), ?_⟩
        exact ⟨fun h => hout (congrArg Fin.val h ▸ hv), Or.inl he⟩
    · exact Or.inl (Finset.mem_compl.mpr (mt (hD _).mp hv))

private theorem omissions {n k : ℕ} {es : List (ℕ × ℕ)}
    (hf : DominatingSetFeasible (n, es, k)) :
    ∃ (m : ℕ) (ds : List ℕ), m ≤ k ∧ m + ds.length = n ∧ ds.Pairwise (· < ·) ∧
      (∀ v ∈ ds, v < n) ∧ Covered es ds ∧ ds.length ≤ 2 * es.length := by
  obtain ⟨S, hS, hd⟩ := hf
  let D := Sᶜ.image Fin.val
  let ds := D.sort (· ≤ ·)
  have hmem (v : Fin n) : v.val ∈ ds ↔ v ∉ S := by
    simp [ds, D, Fin.val_injective.eq_iff]
  have ho := D.sortedLT_sort.pairwise
  have hc : Covered es ds := by
    intro a ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ((Finset.mem_sort _).mp ha)
    obtain ⟨u, hu, -, h⟩ := (hd v).resolve_left (Finset.mem_compl.mp hv)
    have hu' : u.val ∉ ds := fun h => (hmem u).mp h hu
    rcases h with h | h
    · exact ⟨_, h, Or.inr ⟨rfl, hu'⟩⟩
    · exact ⟨_, h, Or.inl ⟨rfl, hu'⟩⟩
  refine ⟨S.card, ds, hS, ?_, ho, ?_, hc, ?_⟩
  · have hl : S.card ≤ n := by simpa using S.card_le_univ
    simp only [ds, D, Finset.length_sort, Finset.card_image_of_injective _ Fin.val_injective,
      Finset.card_compl, Fintype.card_fin]
    omega
  · intro v hv
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp ((Finset.mem_sort _).mp hv)
    exact u.isLt
  · have hsub : ds ⊆ es.map Prod.fst ++ es.map Prod.snd := by
      intro v hv
      obtain ⟨e, he, h⟩ := hc v hv
      rw [List.mem_append]
      rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact Or.inl (List.mem_map_of_mem he)
      · exact Or.inr (List.mem_map_of_mem he)
    simpa [two_mul, ds] using List.Nodup.length_le_of_subset (ho.imp ne_of_lt) hsub

/-! ### Order and cardinality on framed omissions -/

-- Shift the list with `n` appended, so even the last entry is checked.
private def ordered (N D : List Bool) : Bool :=
  all2 (fun _ a b => decide (decodeNat a < decodeNat b)) [] D (afterFrame (D ++ delimit N))

private theorem ordered_iff {D : List Bool} {ds : List ℕ} (hd : bitDecode D = some ds)
    (N : List Bool) : ordered N D = true ↔ ds.Pairwise (· < ·) ∧ ∀ v ∈ ds, v < decodeNat N := by
  rw [decode_list_nat] at hd
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hd
  rw [blocks_decode_sound hb]
  have ht : afterFrame ((bs.map delimit).flatten ++ delimit N) =
      ((bs ++ [N]).tail.map delimit).flatten := by
    cases bs with
    | nil => simpa using afterFrame_delimit N []
    | cons => simp [List.append_assoc]
  have hchain : ordered N (bs.map delimit).flatten = true ↔
      ((bs ++ [N]).map decodeNat).IsChain (· < ·) := by
    rw [ordered, ht, all2_frames, List.isChain_map, List.isChain_iff_forall₂,
      List.dropLast_concat, List.forall₂_iff_zip]
    simp
  rw [hchain, List.isChain_iff_pairwise, List.map_append, List.pairwise_append]
  simp

-- Select `m` and one unit per omission, with target `n`.
private def total (N M D : List Bool) : Bool :=
  SSVerify.ssCheck (delimit (normalizeNat N) ++
    (delimit (normalizeNat M) ++ marks (delimit (encodeNat 1)) D)) (true :: marks [true] D)

private theorem total_iff {D : List Bool} {ds : List ℕ} (hd : bitDecode D = some ds)
    (N M : List Bool) : total N M D = true ↔ decodeNat M + ds.length = decodeNat N := by
  rw [decode_list_nat] at hd
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hd
  have hones (j : ℕ) :
      (SSVerify.pick (List.replicate j 1) (List.replicate j true)).sum = j := by
    induction j with
    | zero => rfl
    | succ j ih => simp [List.replicate_succ, SSVerify.pick, ih, Nat.add_comm]
  rw [total, blocks_decode_sound hb, marks_frames, marks_frames,
    List.flatten_replicate_singleton, normalizeNat_eq_encode_decode,
    normalizeNat_eq_encode_decode, List.length_map]
  have he : (List.replicate bs.length (delimit (encodeNat 1))).flatten =
      (List.replicate bs.length 1).flatMap (fun a => delimit (encodeNat a)) := by
    rw [List.flatMap_def, List.map_replicate]
  rw [he]
  change SSVerify.ssCheck (encodeSS (decodeNat M :: List.replicate bs.length 1) (decodeNat N))
    _ = true ↔ _
  rw [SSVerify.ssCheck_encode]
  simp [SSVerify.pick, hones]

/-! ### Each omitted vertex has an edge across the cut -/

private def outside (v D : List Bool) : Bool :=
  !anyF (fun a b => decide (decodeNat a = decodeNat b)) v D

private def crosses (ctx e : List Bool) : Bool :=
  let v := decodeNat (firstFrame ctx)
  let D := afterFrame ctx
  (decide (v = decodeNat (firstFrame e)) && outside (afterFrame e) D) ||
    (decide (v = decodeNat (afterFrame e)) && outside (firstFrame e) D)

private def hasNeighbour (ctx v : List Bool) : Bool :=
  anyF crosses (delimit v ++ afterFrame ctx) (firstFrame ctx)

private theorem covers_iff {D E : List Bool} {ds : List ℕ} {es : List (ℕ × ℕ)}
    (hd : bitDecode D = some ds) (he : bitDecode E = some es) :
    allF hasNeighbour (delimit E ++ D) D = true ↔ Covered es ds := by
  have hout (v : List Bool) : outside v D = decide (decodeNat v ∉ ds) := by
    unfold outside
    rw [anyF_decode (Q := fun b => decide (decodeNat v = b)) hd fun x b hx => by
      simp only [Option.some.inj hx]]
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false, decide_eq_true_eq,
      decide_not, decide_eq_false_iff_not]
    exact ⟨fun h hv => h _ hv rfl, fun h x hx e => h (e.symm ▸ hx)⟩
  let test (v : ℕ) (e : ℕ × ℕ) :=
    (decide (v = e.1) && decide (e.2 ∉ ds)) || (decide (v = e.2) && decide (e.1 ∉ ds))
  have hn (v : List Bool) : hasNeighbour (delimit E ++ D) v = es.any (test (decodeNat v)) := by
    rw [hasNeighbour, afterFrame_delimit, firstFrame_delimit]
    refine anyF_decode he fun e p hp => ?_
    obtain ⟨a, b⟩ := p
    obtain ⟨ha, hb⟩ := decode_pair_fields hp
    simp only [crosses, firstFrame_delimit, afterFrame_delimit, hout, Option.some.inj ha,
      Option.some.inj hb, test]
  rw [allF_decode (Q := fun v => es.any (test v)) hd fun x v hx => by
    rw [hn, Option.some.inj hx]]
  simp [Covered, test]

/-! ### Checking the fields of an instance and certificate -/

private def fields (N E K C M D : List Bool) : Bool :=
  gcCheck (delimit N ++ (delimit E ++ bitEncode (2 : ℕ))) C &&
    decide (0 < decodeNat K) && !decide (decodeNat K < decodeNat M) && total N M D &&
    ordered N D && allF hasNeighbour (delimit E ++ D) D

private theorem fields_iff {N E K C M D : List Bool} {n k : ℕ} {es cs : List (ℕ × ℕ)}
    {ds : List ℕ} (hn : bitDecode N = some n) (he : bitDecode E = some es)
    (hk : bitDecode K = some k) (hc : bitDecode C = some cs) (hd : bitDecode D = some ds) :
    fields N E K C M D = true ↔ ok n 2 es cs = true ∧ 0 < k ∧ decodeNat M ≤ k ∧
      decodeNat M + ds.length = n ∧ ds.Pairwise (· < ·) ∧ (∀ v ∈ ds, v < n) ∧ Covered es ds := by
  have hg : bitDecode (α := DominatingSetInstance)
      (delimit N ++ (delimit E ++ bitEncode (2 : ℕ))) = some (n, es, 2) := by
    simp only [DominatingSetInstance, ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind, Option.map_some, hn, he, bitDecode_bitEncode]
  simp only [fields, gcCheck, hg, hc, Bool.and_eq_true, total_iff hd, ordered_iff hd,
    covers_iff hd he, Option.some.inj hn, Option.some.inj hk, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, and_assoc]

-- The two framed certificate fields contain the colouring and the size of the set.
-- Only their projections matter; the remaining suffix must decode as the omission list.
private def verify (q : List Bool × List Bool) : Bool :=
  let D := afterFrame (afterFrame q.2)
  (bitDecode (α := DominatingSetInstance) q.1).isSome &&
    (bitDecode (α := List ℕ) D).isSome &&
    fields (firstFrame q.1) (firstFrame (afterFrame q.1)) (afterFrame (afterFrame q.1))
      (firstFrame q.2) (firstFrame (afterFrame q.2)) D

private theorem polyFields {N E K C M D : List Bool → List Bool}
    (hn : IsPolyTime N) (he : IsPolyTime E) (hk : IsPolyTime K) (hc : IsPolyTime C)
    (hm : IsPolyTime M) (hd : IsPolyTime D) :
    IsPolyTime fun x => fields (N x) (E x) (K x) (C x) (M x) (D x) := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have hgc := (polyPair (polyPack hn (polyPack he (polyConst (bitEncode (2 : ℕ))))) hc).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have hmarks (b : List Bool) : IsPolyTime (marks b) := polyBlocks _ _ _
  have norm := NormalizeMachine.isPolyTime_normalizeNat
  have hsum := (polyPair (polyPack (hn.comp norm) (polyPack (hm.comp norm)
    (hd.comp (hmarks (delimit (encodeNat 1))))))
    (polyAppend (polyConst [true]) (hd.comp (hmarks [true])))).comp isPolyTime_ssCheck
  have hord := polyAll2 (P := fun _ a b => decide (decodeNat a < decodeNat b))
    (polyNatLt (r.comp f) (r.comp r)) (polyConst []) hd
    ((polyAppend hd (hn.comp polyDelimit)).comp r)
  have hout {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
      IsPolyTime fun x => outside (a x) (b x) :=
    polyNotB (polyAnyF (P := fun s t => decide (decodeNat s = decodeNat t)) (polyNatEq f r) ha hb)
  have hcross : IsPolyTime fun s => crosses (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (f.comp f) (r.comp f)) (hout (r.comp r) (f.comp r)))
      (combine Bool.and (polyNatEq (f.comp f) (r.comp r)) (hout (r.comp f) (f.comp r)))
  have hneigh : IsPolyTime fun s => hasNeighbour (firstFrame s) (afterFrame s) :=
    polyAnyF hcross (polyPack r (f.comp r)) (f.comp f)
  have hpos := polyNatLt (polyConst []) hk
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and hgc hpos) (polyNotB (polyNatLt hk hm))) hsum) hord)
    (polyAllF hneigh (polyPack he hd) hd)

private theorem polynomial : IsPolyTime verify := by
  have unpack : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp unpack
  have w := polyAfterFrame.comp unpack
  have xr := x.comp polyAfterFrame
  have wr := w.comp polyAfterFrame
  have d := wr.comp polyAfterFrame
  have pairs := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have valid := polyDecodable_prod polyDecodable_nat (polyDecodable_prod pairs polyDecodable_nat)
  have checks := polyFields (x.comp polyFirstFrame) (xr.comp polyFirstFrame)
    (xr.comp polyAfterFrame) (w.comp polyFirstFrame) (wr.comp polyFirstFrame) d
  refine polyFromRaw (combine Bool.and (combine Bool.and (valid _ x)
    (polyDecodable_list polyDecodable_nat _ d)) checks) ?_
  rintro ⟨a, b⟩
  rw [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### Polynomial bound and correctness -/

private theorem small {x : List Bool} {n k m : ℕ} {es cs : List (ℕ × ℕ)} {ds : List ℕ}
    (hx : bitDecode x = some (n, es, k)) (hl : cs.length = es.length)
    (hcs : ∀ c ∈ cs, c.1 < 2 * es.length ∧ c.2 < 2 * es.length)
    (hs : m + ds.length = n) (hb : ∀ v ∈ ds, v < n) (hd : ds.length ≤ 2 * es.length) :
    (delimit (bitEncode cs) ++ (delimit (bitEncode m) ++ bitEncode ds)).length ≤
      40 * (x.length + 1) ^ 2 := by
  have he := decoded_middle_list_length_le hx
  have hn : n.size ≤ x.length + 1 := by
    obtain ⟨p, r, rfl, hp, -⟩ := decoded_pair_parts hx
    have h := length_normalizeNat_le p
    rw [normalizeNat_eq_encode_decode, Option.some.inj hp] at h
    rw [← BinaryNatEncoding.length_bitEncode]
    exact h.trans (Nat.add_le_add_right (by simp [length_delimit]; omega) _)
  have hm := (Nat.size_le_size (show m ≤ n by omega)).trans hn
  have hc := GraphColoring.Verification.witness_length_le cs _ hcs
  have hD := list_nat_encode_length_le ds (x.length + 1) fun v hv =>
    (Nat.size_le_size (hb v hv).le).trans hn
  have dc := hc.trans (Nat.mul_le_mul (show cs.length ≤ x.length by omega)
    (show 6 * (2 * es.length) + 3 ≤ 12 * x.length + 3 by omega))
  have dd := hD.trans (Nat.mul_le_mul_right _ (show ds.length ≤ 2 * x.length by omega))
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  nlinarith

private theorem accepted {x : List Bool} {n k : ℕ} {es : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, es, k)) :
    WellFormed (n, es, k) ∧ DominatingSetFeasible (n, es, k) ↔
      ∃ w : List Bool, w.length ≤ 40 * (x.length + 1) ^ 2 ∧ verify (x, w) = true := by
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hr
  constructor
  · rintro ⟨⟨hw, hbi, hpos⟩, hf⟩
    obtain ⟨cs, hc, hl, hc'⟩ := GraphColoring.Verification.complete (n := n) (K := 2)
      (es := es) hw hbi
    obtain ⟨m, ds, hm, hs, ho, hb, hcov, hd⟩ := omissions hf
    refine ⟨_, small hx hl hc' hs hb hd, ?_⟩
    simp only [verify, hx, firstFrame_delimit, afterFrame_delimit, bitDecode_bitEncode,
      Option.isSome_some, Bool.true_and]
    apply (fields_iff hn he hk (bitDecode_bitEncode cs) (bitDecode_bitEncode ds)).mpr
    rw [show decodeNat (bitEncode m) = m from decode_encodeNat m]
    exact ⟨hc, hpos, hm, hs, ho, hb, hcov⟩
  · rintro ⟨w, -, hv⟩
    simp only [verify, Bool.and_eq_true] at hv
    obtain ⟨⟨-, hd⟩, h⟩ := hv
    obtain ⟨ds, hd⟩ := Option.isSome_iff_exists.mp hd
    cases hc : bitDecode (α := List (ℕ × ℕ)) (firstFrame w) with
    | none => simp [fields, gcCheck, hc] at h
    | some cs =>
      obtain ⟨hg, hpos, hm, hs, ho, hb, hcov⟩ := (fields_iff hn he hk hc hd).mp h
      obtain ⟨hw, hbi⟩ := GraphColoring.Verification.sound hg
      exact ⟨⟨hw, hbi, hpos⟩, of_omissions hw hm hs ho hb hcov⟩

/-- **DOMINATING SET on bipartite graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem dominatingSetBipartite_mem_NP :
    dominatingSetBipartiteDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 40 * (Polynomial.X + 1) ^ 2, verify, polynomial, fun x => ?_⟩
  cases hx : bitDecode (α := DominatingSetInstance) x with
  | none => simp [dominatingSetBipartiteDec, hx, verify]
  | some i =>
    obtain ⟨n, es, k⟩ := i
    simpa [dominatingSetBipartiteDec, hx] using accepted hx

end MetaMathlibExt.Complexity.NPComplete.DominatingSetBipartite
