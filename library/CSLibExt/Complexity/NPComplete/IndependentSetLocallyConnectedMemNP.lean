/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.IndependentSetLocallyConnectedDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesLocallyConnectedMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.Preimage
import Mathlib.Data.Finset.Sort

/-!
# INDEPENDENT SET on locally connected graphs belongs to NP

An instance `(n, E, K)` has a simple edge list and a locally connected graph with `n > 0`
exactly when `(n, E, n)` is a yes-instance of PARTITION INTO CLIQUES on locally connected
graphs: with `n` blocks, one vertex per block always works. By closure of NP under
polynomial-time preimages, there is a polynomially bounded certificate for this part. The
verifier checks its length and validity. The rest of the certificate lists `K` vertices in
increasing order below `n`, and no edge of `E` may join two of them.

Although `n` is binary, a yes-instance has no isolated vertex, so `K ≤ n ≤ 2 |E|`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetLocallyConnected

open TriangleFreeIndependentSet (TriangleFreeIndependentSetInstance Graph
  TriangleFreeIndependentSetFeasible)
open PartitionIntoCliquesLocallyConnected (partitionIntoCliquesLocallyConnectedDec)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw polySize polyLengthLe)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MaximumLeafSpanningTree (ascending ascending_iff gcInst decode_gcInst decode_shift natLtRaw
  natLtRaw_eq length_encode_list_le)

private abbrev Bits := List Bool

/-! ## The listed vertices -/

-- The frame `a` holds the number `v`.
private def sameRaw (v a : Bits) : Bool := decide (decodeNat v = decodeNat a)

-- Not both ends of the edge `e` occur in the list `L`.
private def outRaw (L e : Bits) : Bool :=
  !(anyF sameRaw (firstFrame e) L && anyF sameRaw (afterFrame e) L)

-- `L` lists `K` numbers, increasing and below `n`, and no edge of `E` joins two of them.
private def setRaw (N E K L : Bits) : Bool :=
  frameCountEq K L && all2 natLtRaw [] L (afterFrame L ++ delimit N) && allF outRaw L E

private def setOk (n K : ℕ) (es : List (ℕ × ℕ)) (l : List ℕ) : Bool :=
  decide (l.length = K) && ascending id l n &&
    es.all fun e => !(l.any (fun a => decide (e.1 = a)) && l.any (fun a => decide (e.2 = a)))

private theorem outRaw_eq {L e : Bits} {l : List ℕ} {p : ℕ × ℕ} (hL : bitDecode L = some l)
    (he : bitDecode e = some p) :
    outRaw L e = !(l.any (fun a => decide (p.1 = a)) && l.any (fun a => decide (p.2 = a))) := by
  obtain ⟨u, v⟩ := p
  obtain ⟨h₁, h₂⟩ := decode_pair_fields he
  rw [outRaw, anyF_decode (Q := fun a => decide (u = a)) hL fun b a hb => by
      simp only [sameRaw, Option.some.inj h₁, Option.some.inj hb],
    anyF_decode (Q := fun a => decide (v = a)) hL fun b a hb => by
      simp only [sameRaw, Option.some.inj h₂, Option.some.inj hb]]

private theorem setRaw_eq {N E K L : Bits} {n : ℕ} {es : List (ℕ × ℕ)} {l : List ℕ}
    (hN : bitDecode (α := ℕ) N = some n) (hE : bitDecode E = some es)
    (hL : bitDecode L = some l) : setRaw N E K L = setOk n (decodeNat K) es l := by
  rw [setRaw, setOk, frameCountEq_decode hL,
    all2_decode hL (decode_shift hL hN) fun u v a b hu hv => natLtRaw_eq [] hu hv,
    allF_decode (Q := fun e => !(l.any (fun a => decide (e.1 = a)) &&
      l.any (fun a => decide (e.2 = a)))) hE fun b p hb => outRaw_eq hL hb]
  rfl

private theorem set_sound {n K : ℕ} {es : List (ℕ × ℕ)} {l : List ℕ}
    (h : setOk n K es l = true) :
    0 < K ∧ K ≤ n ∧ TriangleFreeIndependentSetFeasible (n, es, K) := by
  simp only [setOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hlen, hasc⟩, hind⟩ := h
  obtain ⟨hne, hpw, hlt⟩ := ascending_iff.mp hasc
  rw [List.map_id] at hpw
  let s : Finset (Fin n) := Finset.univ.filter fun v => v.val ∈ l
  have hs : s.map Fin.valEmbedding = l.toFinset := by
    ext a
    simp only [s, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, List.mem_toFinset]
    exact ⟨fun ⟨v, hv, e⟩ => e ▸ hv, fun ha => ⟨⟨a, hlt a ha⟩, ha, rfl⟩⟩
  have hcard : s.card = K := by
    rw [← Finset.card_map Fin.valEmbedding, hs, List.toFinset_card_of_nodup (hpw.imp ne_of_lt),
      hlen]
  refine ⟨hlen ▸ List.length_pos_of_ne_nil hne,
    hcard ▸ (Finset.card_le_univ s).trans (by simp), s, hcard.ge, ?_⟩
  intro u hu v hv huv hadj
  have hu' : u.val ∈ l := (Finset.mem_filter.mp hu).2
  have hv' : v.val ∈ l := (Finset.mem_filter.mp hv).2
  have key (a b : ℕ) (hab : (a, b) ∈ es) (ha : a ∈ l) (hb : b ∈ l) : False := by
    have := hind (a, b) hab
    simp only [Bool.not_and, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      List.any_eq_false, decide_eq_true_eq] at this
    rcases this with h | h
    · exact h _ ha rfl
    · exact h _ hb rfl
  rcases ((SimpleGraph.fromRel_adj _ _ _).mp hadj).2 with he | he
  · exact key _ _ he hu' hv'
  · exact key _ _ he hv' hu'

private theorem set_complete {n K : ℕ} {es : List (ℕ × ℕ)} (hK : 0 < K)
    (hloop : ∀ e ∈ es, e.1 ≠ e.2) (hf : TriangleFreeIndependentSetFeasible (n, es, K)) :
    ∃ l : List ℕ, setOk n K es l = true ∧ l.length = K ∧ ∀ a ∈ l, a < n := by
  obtain ⟨s, hs, hind⟩ := hf
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq hs
  let l := (t.map Fin.valEmbedding).sort (· ≤ ·)
  have hmem (a : ℕ) : a ∈ l ↔ ∃ v ∈ t, v.val = a := by simp [l]
  have hlen : l.length = K := by simp [l, htc]
  have hlt (a) (ha : a ∈ l) : a < n := by
    obtain ⟨v, -, rfl⟩ := (hmem a).mp ha
    exact v.isLt
  have hpw : l.Pairwise (· < ·) :=
    ((Finset.pairwise_sort _ _).and (Finset.sort_nodup _ _)).imp fun h => lt_of_le_of_ne h.1 h.2
  have hne : l ≠ [] := fun h => by simp [h] at hlen; omega
  have hasc : ascending id l n = true :=
    ascending_iff.mpr ⟨hne, by rw [List.map_id]; exact hpw, hlt⟩
  refine ⟨l, ?_, hlen, hlt⟩
  simp only [setOk, hlen, hasc, decide_true, Bool.true_and, List.all_eq_true]
  intro e he
  by_contra hc
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, List.any_eq_true,
    decide_eq_true_eq] at hc
  obtain ⟨⟨a, ha, hea⟩, ⟨b, hb, heb⟩⟩ := hc
  obtain ⟨u, hu, rfl⟩ := (hmem a).mp ha
  obtain ⟨v, hv, rfl⟩ := (hmem b).mp hb
  have huv : u ≠ v := fun h => hloop e he (by rw [hea, heb, h])
  apply hind (hts hu) (hts hv) huv
  refine (SimpleGraph.fromRel_adj _ _ _).mpr ⟨huv, Or.inl ?_⟩
  rw [← hea, ← heb]
  exact he

/-! ## The locally connected graph -/

-- The PARTITION INTO CLIQUES instance `(n, E, n)` of an instance `(n, E, K)`.
private def toCliques (x : Bits) : Bits := gcInst (firstFrame x) (firstFrame (afterFrame x))

private theorem polyToCliques : IsPolyTime toCliques := by
  have h := polyPack polyFirstFrame (polyPack (polyAfterFrame.comp polyFirstFrame) polyFirstFrame)
  have e : toCliques = fun x =>
      delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x) := by
    funext x
    simp [toCliques, gcInst, List.append_assoc]
  rw [e]
  exact h

private theorem cliques_iff {x : Bits} {i : TriangleFreeIndependentSetInstance}
    (hx : bitDecode x = some i) :
    partitionIntoCliquesLocallyConnectedDec (toCliques x) = true ↔
      PartitionIntoCliquesLocallyConnected.WellFormed (i.1, i.2.1, i.1) := by
  obtain ⟨n, es, K⟩ := i
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, -⟩ := decode_pair_fields hx₁
  have hd : bitDecode (α := PartitionIntoCliques.PartitionIntoCliquesInstance) (toCliques x) =
      some (n, es, n) := by
    have h := decode_gcInst (firstFrame x) (firstFrame (afterFrame x)) hE
    rw [Option.some.inj hN] at h
    exact h
  simp only [partitionIntoCliquesLocallyConnectedDec, hd, decide_eq_true_eq]
  exact ⟨And.left, fun h => ⟨h, n, le_rfl, id, fun j a ha b hb hab =>
    (hab ((show a = j from ha).trans (show b = j from hb).symm)).elim⟩⟩

/-! ## The verifier -/

-- The certificate is the framed vertex list followed by a certificate for `(n, E, n)`.
private def verify (p : Polynomial ℕ) (R : Bits × Bits → Bool) (q : Bits × Bits) : Bool :=
  (bitDecode (α := TriangleFreeIndependentSetInstance) q.1).isSome &&
    (bitDecode (α := List ℕ) (firstFrame q.2)).isSome &&
    decide ((afterFrame q.2).length ≤ p.eval q.1.length) && R (q.1, afterFrame q.2) &&
    setRaw (firstFrame q.1) (firstFrame (afterFrame q.1)) (afterFrame (afterFrame q.1))
      (firstFrame q.2)

private theorem polySetRaw {N E K L : Bits → Bits} (hN : IsPolyTime N) (hE : IsPolyTime E)
    (hK : IsPolyTime K) (hL : IsPolyTime L) :
    IsPolyTime fun s => setRaw (N s) (E s) (K s) (L s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hD := StreamScan.polyDelimit
  have hSame : IsPolyTime fun s => sameRaw (firstFrame s) (afterFrame s) := polyNatEq hF hA
  have hOut : IsPolyTime fun s => outRaw (firstFrame s) (afterFrame s) :=
    polyNotB (combine Bool.and (polyAnyF hSame (hA.comp hF) hF) (polyAnyF hSame (hA.comp hA) hF))
  have hNat : IsPolyTime fun s => natLtRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatLt (hA.comp hF) (hA.comp hA)
  exact combine Bool.and (combine Bool.and (polyFrameCountEq hK hL)
    (polyAll2 hNat (polyConst []) hL (StreamScan.polyAppend (hL.comp hA) (hN.comp hD))))
    (polyAllF hOut hL hE)

private theorem polyVerify (p : Polynomial ℕ) {R : Bits × Bits → Bool} (hr : IsPolyTime R) :
    IsPolyTime (verify p R) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := hF.comp hu
  have hc := hA.comp hu
  have nat := polyDecodable_nat
  have inst : PolyDecodable TriangleFreeIndependentSetInstance :=
    polyDecodable_prod nat
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod nat nat)) nat)
  have bound := (StreamScan.polyPair (hx.comp (polySize p)) (hc.comp hA)).comp polyLengthLe
  have sub := (StreamScan.polyPair hx (hc.comp hA)).comp hr
  have set := polySetRaw (hx.comp hF) ((hx.comp hA).comp hF) ((hx.comp hA).comp hA) (hc.comp hF)
  have h := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (inst _ hx) (polyDecodable_list nat _ (hc.comp hF))) bound) sub) set
  refine polyFromRaw h ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, List.length_replicate, verify]

/-! ## Correctness and certificate size -/

private theorem sound {p : Polynomial ℕ} {R : Bits × Bits → Bool}
    (hR : ∀ x, partitionIntoCliquesLocallyConnectedDec (toCliques x) = true ↔
      ∃ w : Bits, w.length ≤ p.eval x.length ∧ R (x, w) = true)
    {x w : Bits} (hv : verify p R (x, w) = true) : independentSetLocallyConnectedDec x = true := by
  simp only [verify, Bool.and_eq_true, Option.isSome_iff_exists, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨i, hx⟩, ⟨l, hl⟩⟩, hlen⟩, hr⟩, hset⟩ := hv
  have hw := (cliques_iff hx).mp ((hR x).mpr ⟨_, hlen, hr⟩)
  obtain ⟨n, es, K⟩ := i
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hx₁
  rw [setRaw_eq hN hE hl, Option.some.inj hK] at hset
  obtain ⟨hpos, hle, hf⟩ := set_sound hset
  unfold independentSetLocallyConnectedDec
  rw [hx]
  simp only [decide_eq_true_eq]
  exact ⟨⟨hw.1.1, hpos, hle, fun v => hw.2 v⟩, hf⟩

private theorem complete {p : Polynomial ℕ} {R : Bits × Bits → Bool}
    (hR : ∀ x, partitionIntoCliquesLocallyConnectedDec (toCliques x) = true ↔
      ∃ w : Bits, w.length ≤ p.eval x.length ∧ R (x, w) = true)
    {x : Bits} (hx : independentSetLocallyConnectedDec x = true) :
    ∃ w : Bits, w.length ≤ (Polynomial.C 16 * (Polynomial.X + 1) ^ 2 + p).eval x.length ∧
      verify p R (x, w) = true := by
  unfold independentSetLocallyConnectedDec at hx
  cases h : bitDecode (α := TriangleFreeIndependentSetInstance) x with
  | none => simp [h] at hx
  | some i =>
    rw [h] at hx
    simp only [decide_eq_true_eq] at hx
    obtain ⟨⟨hsimple, hpos, hle, hlc⟩, hf⟩ := hx
    have hw : PartitionIntoCliquesLocallyConnected.WellFormed (i.1, i.2.1, i.1) :=
      ⟨⟨hsimple, hpos.trans_le hle, le_rfl⟩, hlc⟩
    obtain ⟨w, hwlen, hwR⟩ := (hR x).mp ((cliques_iff h).mpr hw)
    have hv : i.1 ≤ 2 * i.2.1.length :=
      PartitionIntoCliquesLocallyConnected.vertex_bound (i := (i.1, i.2.1, i.1)) hw
    obtain ⟨n, es, K⟩ := i
    obtain ⟨hN, hx₁⟩ := decode_pair_fields h
    obtain ⟨hE, hK⟩ := decode_pair_fields hx₁
    obtain ⟨l, hset, hllen, hlt⟩ :=
      set_complete hpos (fun e he => (hsimple.2 e he).2.2.1) hf
    refine ⟨delimit (bitEncode l) ++ w, ?_, ?_⟩
    · have hm : es.length ≤ x.length := decoded_middle_list_length_le h
      have hb : (bitEncode l).length ≤ l.length * (2 * n + 1) :=
        length_encode_list_le l fun a ha => by
          change (encodeNat a).length ≤ n
          rw [BinaryNatEncoding.length_encodeNat]
          exact Nat.size_le.mpr ((hlt a ha).trans Nat.lt_two_pow_self)
      have hv' : n ≤ 2 * x.length := hv.trans (Nat.mul_le_mul_left 2 hm)
      have hK' : l.length ≤ 2 * x.length := hllen ▸ hle.trans hv'
      have hprod : l.length * (2 * n + 1) ≤ 2 * x.length * (2 * (2 * x.length) + 1) :=
        Nat.mul_le_mul hK' (by omega)
      simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      nlinarith
    · simp only [verify, firstFrame_delimit, afterFrame_delimit, h, bitDecode_bitEncode,
        Option.isSome_some, hwlen, decide_true, hwR, setRaw_eq hN hE (bitDecode_bitEncode l),
        Option.some.inj hK, hset, Bool.and_self]

/-- **INDEPENDENT SET on locally connected graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem independentSetLocallyConnected_mem_NP :
    independentSetLocallyConnectedDec ∈ Cslib.Complexity.NP := by
  obtain ⟨p, R, hr, hR⟩ := comp_mem_NP
    PartitionIntoCliquesLocallyConnected.partitionIntoCliquesLocallyConnected_mem_NP polyToCliques
  exact ⟨Polynomial.C 16 * (Polynomial.X + 1) ^ 2 + p, verify p R, polyVerify p hr,
    fun x => ⟨complete hR, fun ⟨_, _, hv⟩ => sound hR hv⟩⟩

end MetaMathlibExt.Complexity.NPComplete.IndependentSetLocallyConnected
