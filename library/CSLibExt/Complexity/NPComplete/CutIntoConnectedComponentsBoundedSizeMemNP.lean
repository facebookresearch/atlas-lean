/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CutIntoConnectedComponentsBoundedSizeDefs
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# CUT INTO CONNECTED COMPONENTS OF BOUNDED SIZE belongs to NP

Use two MAXIMUM WEIGHT CONNECTED SUBGRAPH witnesses on the same edge list. Each witness
supplies its own weights and threshold: their values do not matter for soundness, since every
passing witness lists a connected set once per vertex. For completeness take all weights and
thresholds zero. Supplying these lists rather than generating them avoids a loop up to the
binary vertex count on no-instances. On yes-instances all but at most two vertices are edge
endpoints, so even these lists are short.

Compare the two lists of entries for disjointness and check that their lengths sum to the vertex
count and are each at most the bound. In particular the input bound is at least half the vertex
count, without any separate arithmetic check.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CutIntoConnectedComponentsBoundedSize

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open GraphColoring (Graph GraphColoringInstance)
open MaximumWeightConnectedSubgraph (Certificate verify_sound verify_complete frames_of_decode)

private abbrev Bits := List Bool

-- Replace the third field of the input by the weights and threshold from the witness.
private def weighted (x r : Bits) : Bits :=
  delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ r)

private def part (x w : Bits) : Bool :=
  MaximumWeightConnectedSubgraph.verify (weighted x (firstFrame w), afterFrame w)

private def entries (w : Bits) : Bits := afterFrame (afterFrame w)

private theorem weighted_decode {x : Bits} {n K : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, E, K)) (r : Bits) :
    bitDecode (α := MaximumWeightConnectedSubgraph.MaximumWeightConnectedSubgraphInstance)
      (weighted x r) = (bitDecode r).map (fun t => (n, E, t)) := by
  obtain ⟨hn, ht⟩ := decode_pair_fields hx
  obtain ⟨hE, -⟩ := decode_pair_fields ht
  simp only [weighted, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
    undelimit_delimit, Option.bind_some, hn, hE, Option.map_map, Function.comp_def]

private theorem part_sound {x w : Bits} {n K : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, E, K)) (hv : part x w = true) :
    GraphColoring.WellFormed (n, E, K) ∧
    ∃ (S : Finset (Fin n)) (C : Certificate), bitDecode (entries w) = some C ∧
      C.length = S.card ∧ S.map Fin.valEmbedding = (C.map Prod.fst).toFinset ∧
      ((Graph (n, E, K)).induce (S : Set (Fin n))).Connected := by
  obtain ⟨i, S, C, hi, hw, hconn, -, hc, hl, hm⟩ := verify_sound hv
  rw [weighted_decode hx] at hi
  obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.mp hi
  exact ⟨hw.1, S, C, hc, hl, hm, hconn⟩

-- Even for a sparse input, a connected part has at most one vertex not listed as an endpoint.
private theorem card_part_le {n K : ℕ} {E : List (ℕ × ℕ)} {S : Finset (Fin n)}
    (h : ((Graph (n, E, K)).induce (S : Set (Fin n))).Connected) :
    S.card ≤ 2 * E.length + 1 := by
  obtain ⟨r⟩ := h.nonempty
  let vs := r.val.val :: (E.map Prod.fst ++ E.map Prod.snd)
  have hs : S.map Fin.valEmbedding ⊆ vs.toFinset := by
    intro a ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp ha
    let u : S := ⟨v, hv⟩
    change u.val.val ∈ vs.toFinset
    rw [List.mem_toFinset, List.mem_cons, List.mem_append]
    by_cases he : u = r
    · exact Or.inl (by rw [he])
    obtain ⟨p, hp, -⟩ := SimpleGraph.exists_parent h he
    have hadj : (Graph (n, E, K)).Adj u.val p.val := hp
    rcases hadj.2 with he | he
    · exact Or.inr (Or.inl (List.mem_map_of_mem (f := Prod.fst) he))
    · exact Or.inr (Or.inr (List.mem_map_of_mem (f := Prod.snd) he))
  have hl := (Finset.card_le_card hs).trans (List.toFinset_card_le vs)
  simpa [vs, two_mul] using hl

private def zeros (n : ℕ) : List (ℕ × ℕ) × ℕ × ℕ := (List.replicate n (0, 0), 0, 0)

private theorem zeros_length (n : ℕ) : (bitEncode (zeros n)).length = 6 * n + 2 := by
  have h : (bitEncode (List.replicate n ((0, 0) : ℕ × ℕ))).length = 3 * n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ]
      change (delimit (bitEncode ((0, 0) : ℕ × ℕ)) ++
        bitEncode (List.replicate n ((0, 0) : ℕ × ℕ))).length = _
      rw [List.length_append, ih, show (delimit (bitEncode ((0, 0) : ℕ × ℕ))).length = 3 by rfl]
      omega
  change (delimit (bitEncode (List.replicate n ((0, 0) : ℕ × ℕ))) ++
    bitEncode ((0, 0) : ℕ × ℕ)).length = _
  rw [List.length_append, length_delimit, h, show (bitEncode ((0, 0) : ℕ × ℕ)).length = 1 by rfl]
  omega

private theorem part_complete {x : Bits} {n K : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, E, K)) (hw : GraphColoring.WellFormed (n, E, K))
    (hn : n ≤ 4 * x.length + 2) {S : Finset (Fin n)}
    (hconn : ((Graph (n, E, K)).induce (S : Set (Fin n))).Connected) :
    ∃ (w : Bits) (C : Certificate), w.length ≤ 200000 * (x.length + 1) ^ 2 ∧
      part x w = true ∧ bitDecode (entries w) = some C ∧ C.length = S.card ∧
      S.map Fin.valEmbedding = (C.map Prod.fst).toFinset := by
  let r := bitEncode (zeros n)
  let i := (n, E, zeros n)
  have hi : bitDecode (weighted x r) = some i := by
    rw [weighted_decode hx, bitDecode_bitEncode]; rfl
  have hwi : MaximumWeightConnectedSubgraph.WellFormed i := ⟨hw, List.length_replicate⟩
  have hs : MaximumWeightConnectedSubgraph.bound i ≤
      ∑ v ∈ S, MaximumWeightConnectedSubgraph.weight i v := by
    simp [MaximumWeightConnectedSubgraph.weight, MaximumWeightConnectedSubgraph.bound, i, zeros]
  obtain ⟨w, C, hl, hv, hc, hlen, hm⟩ := verify_complete hi hwi (S := S) hconn hs
  refine ⟨delimit r ++ w, C, ?_, by simpa [part] using hv, by simpa [entries] using hc, hlen, hm⟩
  have hr : r.length = 6 * n + 2 := zeros_length n
  have hsize : (weighted x r).length + 1 ≤ 25 * (x.length + 1) := by
    have := length_frames x
    have := length_frames (afterFrame x)
    simp only [weighted, List.length_append, length_delimit]
    omega
  have hl' := hl.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsize 2))
  rw [List.length_append, length_delimit]
  nlinarith

-- Compare vertex fields by their decoded values, even for noncanonical payloads.
private def apart (u v : Bits) : Bool :=
  allF (fun ys e => allF (fun a b => !decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)))
    e ys) v u

private theorem apart_iff {u v : Bits} {C D : Certificate}
    (hu : bitDecode u = some C) (hv : bitDecode v = some D) :
    apart u v = true ↔ Disjoint (C.map Prod.fst).toFinset (D.map Prod.fst).toFinset := by
  have he : apart u v = (C.all fun e => D.all fun f => !decide (e.1 = f.1)) := by
    refine allF_decode hu fun a e ha => ?_
    refine allF_decode hv fun b f hb => ?_
    rw [Option.some.inj (decode_pair_fields ha).1, Option.some.inj (decode_pair_fields hb).1]
  rw [he, Finset.disjoint_iff_ne]
  simp only [List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.mem_toFinset,
    List.mem_map]
  constructor
  · rintro h _ ⟨e, he, rfl⟩ _ ⟨f, hf, rfl⟩
    exact h e he f hf
  · exact fun h e he f hf => h _ ⟨e, he, rfl⟩ _ ⟨f, hf, rfl⟩

private theorem count_append {u v : Bits} {C D : Certificate}
    (hu : bitDecode u = some C) (hv : bitDecode v = some D) (p : Bits) :
    frameCountEq p (u ++ v) = decide (C.length + D.length = decodeNat p) := by
  obtain ⟨a, rfl, ha⟩ := frames_of_decode hu
  obtain ⟨b, rfl, hb⟩ := frames_of_decode hv
  rw [← List.flatten_append, ← List.map_append]
  simp only [frameCountEq, undelimitBlocks_flatten_delimit, List.length_append, ha.length_eq,
    hb.length_eq]

private def partitionCheck (x u v : Bits) : Bool :=
  let k := afterFrame (afterFrame x)
  !frameLt k u && !frameLt k v && frameCountEq (firstFrame x) (u ++ v) && apart u v

private theorem partitionCheck_iff {x u v : Bits} {n K : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, E, K)) {S T : Finset (Fin n)} {C D : Certificate}
    (hu : bitDecode u = some C) (hv : bitDecode v = some D)
    (hc : C.length = S.card) (hd : D.length = T.card)
    (hs : S.map Fin.valEmbedding = (C.map Prod.fst).toFinset)
    (ht : T.map Fin.valEmbedding = (D.map Prod.fst).toFinset) :
    partitionCheck x u v = true ↔ S.card ≤ K ∧ T.card ≤ K ∧ T = Sᶜ := by
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨-, hk⟩ := decode_pair_fields hr
  simp only [partitionCheck, frameLt_decode hu, frameLt_decode hv, count_append hu hv,
    Option.some.inj hn, Option.some.inj hk, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, decide_eq_true_eq, hc, hd, apart_iff hu hv, ← hs, ← ht,
    Finset.disjoint_map]
  constructor
  · rintro ⟨⟨⟨h₁, h₂⟩, hsum⟩, hdis⟩
    refine ⟨h₁, h₂, Finset.eq_of_subset_of_card_le (fun v hv => Finset.mem_compl.mpr
      (Finset.disjoint_left.mp hdis.symm hv)) ?_⟩
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  · rintro ⟨h₁, h₂, rfl⟩
    exact ⟨⟨⟨h₁, h₂⟩, by simp⟩, disjoint_compl_right⟩

private def check (x w : Bits) : Bool :=
  (bitDecode (α := GraphColoringInstance) x).isSome && part x (firstFrame w) &&
    part x (afterFrame w) && partitionCheck x (entries (firstFrame w)) (entries (afterFrame w))

private theorem polyCheck : IsPolyTime fun q : Bits × Bits => check q.1 q.2 := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have X := F.comp hu
  have W := A.comp hu
  have hinst : PolyDecodable GraphColoringInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)
  have hp {y : Bits → Bits} (hy : IsPolyTime y) :
      IsPolyTime fun s => part (unframeBits (firstFrame s)) (y s) := by
    exact (polyPair (polyPack (X.comp F) (polyPack ((X.comp A).comp F) (hy.comp F)))
      (hy.comp A)).comp MaximumWeightConnectedSubgraph.polyVerify
  have U := ((W.comp F).comp A).comp A
  have V := ((W.comp A).comp A).comp A
  have K := (X.comp A).comp A
  have ha : IsPolyTime fun s => apart (entries (firstFrame (unframeBits (afterFrame s))))
      (entries (afterFrame (unframeBits (afterFrame s)))) := by
    let diff := fun a b => !decide (decodeNat (firstFrame a) = decodeNat (firstFrame b))
    have hdiff : IsPolyTime fun s => diff (firstFrame s) (afterFrame s) :=
      polyNotB (polyNatEq (F.comp F) (A.comp F))
    exact polyAllF (P := fun ys e => allF diff e ys) (polyAllF (P := diff) hdiff A F) V U
  have h := combine Bool.and (combine Bool.and (combine Bool.and (hinst _ X) (hp (W.comp F)))
    (hp (W.comp A))) (combine Bool.and (combine Bool.and (combine Bool.and
      (polyNotB (polyFrameLt K U)) (polyNotB (polyFrameLt K V)))
      (polyFrameCountEq (X.comp F) (polyAppend U V))) ha)
  apply MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, check, partitionCheck, entries]

/-- **CUT INTO CONNECTED COMPONENTS OF BOUNDED SIZE belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem cutIntoConnectedComponentsBoundedSize_mem_NP :
    cutIntoConnectedComponentsBoundedSizeDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 600001 * (Polynomial.X + 1) ^ 2, fun q => check q.1 q.2, polyCheck,
    fun x => ?_⟩
  cases hx : bitDecode (α := GraphColoringInstance) x with
  | none => simp [cutIntoConnectedComponentsBoundedSizeDec, hx, check]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [cutIntoConnectedComponentsBoundedSizeDec, hx, decide_eq_true_eq, check,
      Option.isSome_some, Bool.true_and, Bool.and_eq_true]
    constructor
    · rintro ⟨⟨hw, -⟩, S, hs, ht, hconn, hconn'⟩
      have hn : n ≤ 4 * x.length + 2 := by
        have he := decoded_list_length_le (decode_pair_fields (decode_pair_fields hx).2).1
        have := length_frames (afterFrame x)
        have := length_afterFrame_le x
        have h₁ := card_part_le hconn
        have h₂ := card_part_le hconn'
        have hsum : S.card + Sᶜ.card = n := by simp
        omega
      obtain ⟨y, C, hy, hpy, hc, hl, hm⟩ := part_complete hx hw hn hconn
      obtain ⟨z, D, hz, hpz, hd, hl', hm'⟩ := part_complete hx hw hn hconn'
      refine ⟨delimit y ++ z, ?_, ?_⟩
      · simp only [List.length_append, length_delimit, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        nlinarith
      · rw [firstFrame_delimit, afterFrame_delimit]
        exact ⟨⟨hpy, hpz⟩, (partitionCheck_iff hx hc hd hl hl' hm hm').2 ⟨hs, ht, rfl⟩⟩
    · rintro ⟨w, -, ⟨hy, hz⟩, hp⟩
      obtain ⟨hw, S, C, hc, hl, hm, hconn⟩ := part_sound hx hy
      obtain ⟨-, T, D, hd, hl', hm', hconn'⟩ := part_sound hx hz
      obtain ⟨hs, ht, rfl⟩ := (partitionCheck_iff hx hc hd hl hl' hm hm').1 hp
      refine ⟨⟨hw, ?_⟩, S, hs, ht, hconn, hconn'⟩
      change n ≤ 2 * K
      have : S.card + Sᶜ.card = n := by simp
      omega

end MetaMathlibExt.Complexity.NPComplete.CutIntoConnectedComponentsBoundedSize
