/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.IndependentSetDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.InducedSubgraph
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds

/-!
# INDEPENDENT SET on `K_1,4`-free graphs belongs to NP

The vertex count is binary. Rather than list an independent set, which could have exponentially
many isolated vertices, we list a vertex cover drawn from the endpoints of the edges. The
certificate also contains a coloring of `(n, E, n)` for the GRAPH COLORING check, which validates
the edge list, and two binary numbers: the length of the cover and its sum with `K`.

The absence of an induced star is checked, not promised, with the polynomial-time test
`GraphColoring.exists_isPolyTime_isIndContained` for a fixed pattern without isolated vertices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetK14Free

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open TriangleFreeIndependentSet (TriangleFreeIndependentSetInstance Graph
  TriangleFreeIndependentSetFeasible)
open MaximumLeafSpanningTree (gcInst decode_gcInst gcCheck_eq)

/-! ### The edge list and the induced star -/

-- Every vertex of the star has a neighbour, as the induced-subgraph test requires.
private theorem star_adj_exists (a : Fin 1 ⊕ Fin 4) :
    ∃ b, (completeBipartiteGraph (Fin 1) (Fin 4)).Adj a b := by
  cases a with
  | inl _ => exact ⟨.inr 0, by simp⟩
  | inr _ => exact ⟨.inl 0, by simp⟩

-- A passing GRAPH COLORING certificate of `(n, E, n)` makes the edge list simple.
private theorem simple_of_gcCheck {N E C : List Bool} {n : ℕ} {es : List (ℕ × ℕ)}
    (hN : bitDecode (α := ℕ) N = some n) (hE : bitDecode E = some es)
    (h : GraphColoring.Verification.gcCheck (gcInst N E) C = true) :
    GraphColoring.WellFormed (n, es, n) := by
  cases hC : bitDecode (α := List (ℕ × ℕ)) C with
  | none => simp [GraphColoring.Verification.gcCheck, decode_gcInst N E hE, hC] at h
  | some cs => exact (GraphColoring.Verification.sound ((gcCheck_eq hN hE hC).symm.trans h)).1

-- A simple edge list has a short GRAPH COLORING certificate with `n` colors.
private theorem gcCheck_of_simple {N E : List Bool} {n : ℕ} {es : List (ℕ × ℕ)}
    (hN : bitDecode (α := ℕ) N = some n) (hE : bitDecode E = some es)
    (hw : GraphColoring.WellFormed (n, es, n)) :
    ∃ C : List Bool, GraphColoring.Verification.gcCheck (gcInst N E) C = true ∧
      C.length ≤ es.length * (6 * (2 * es.length) + 3) := by
  have hf : GraphColoring.GraphColoringFeasible (n, es, n) := by
    change (GraphColoring.Graph (n, es, n)).Colorable n
    simpa using (GraphColoring.Graph (n, es, n)).colorable_of_fintype
  obtain ⟨cs, hok, hlen, hb⟩ := GraphColoring.Verification.complete hw hf
  refine ⟨bitEncode cs, (gcCheck_eq hN hE (bitDecode_bitEncode cs)).trans hok, ?_⟩
  simpa [hlen] using GraphColoring.Verification.witness_length_le cs (2 * es.length) hb

/-! ### A sparse cover certificate -/

private def covers (E : List (ℕ × ℕ)) (L : List ℕ) : Prop := ∀ p ∈ E, p.1 ∈ L ∨ p.2 ∈ L

-- Repetitions and out-of-range entries in a witness can only increase its length. Removing
-- the listed vertices therefore leaves at least K vertices, and hits on all edges suffice.
private theorem feasible_of_cover {n K : ℕ} {E : List (ℕ × ℕ)} {L : List ℕ} (hc : covers E L)
    (hk : K + L.length ≤ n) : TriangleFreeIndependentSetFeasible (n, E, K) := by
  let c := Finset.univ.filter fun v : Fin n => v.val ∈ L
  have hcard : c.card ≤ L.length := by
    refine le_trans (b := L.toFinset.card) ?_ (List.toFinset_card_le _)
    exact Finset.card_le_card_of_injOn Fin.val (fun v hv =>
      List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2) Fin.val_injective.injOn
  refine ⟨cᶜ, ?_, ?_⟩
  · change K ≤ (cᶜ).card
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  · intro a ha b hb _ hab
    have ha' : a.val ∉ L := fun h => Finset.mem_compl.mp ha (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, h⟩)
    have hb' : b.val ∉ L := fun h => Finset.mem_compl.mp hb (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, h⟩)
    rcases hab.2 with h | h
    · exact (hc _ h).elim ha' hb'
    · exact (hc _ h).elim hb' ha'

-- The cover: the endpoints of edges that lie outside the independent set.
private theorem short_cover {n K : ℕ} {E : List (ℕ × ℕ)}
    (hw : GraphColoring.WellFormed (n, E, n)) (hf : TriangleFreeIndependentSetFeasible (n, E, K)) :
    ∃ L : List ℕ, covers E L ∧ K + L.length ≤ n ∧ L.length ≤ 2 * E.length ∧ ∀ v ∈ L, v < n := by
  obtain ⟨s, hk, hs⟩ := hf
  change Finset (Fin n) at s
  change K ≤ s.card at hk
  let c := (E.map Prod.fst ++ E.map Prod.snd).toFinset ∩ (sᶜ).image Fin.val
  have hsub : c.card ≤ (sᶜ).card :=
    (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_image_le
  have hlen : c.card ≤ (E.map Prod.fst ++ E.map Prod.snd).length :=
    (Finset.card_le_card Finset.inter_subset_left).trans (List.toFinset_card_le _)
  refine ⟨c.toList, ?_, ?_, ?_, ?_⟩
  · rintro ⟨u, v⟩ he
    obtain ⟨hu, hv, hne, -⟩ := hw.2 _ he
    by_cases h : (⟨u, hu⟩ : Fin n) ∈ s
    · have h' : (⟨v, hv⟩ : Fin n) ∉ s := fun hv' => hs h hv'
        (fun eq => hne (congrArg Fin.val eq)) ⟨fun eq => hne (congrArg Fin.val eq), Or.inl he⟩
      exact Or.inr (Finset.mem_toList.mpr (Finset.mem_inter.mpr
        ⟨List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map_of_mem (f := Prod.snd) he)),
          Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_compl.mpr h', rfl⟩⟩))
    · exact Or.inl (Finset.mem_toList.mpr (Finset.mem_inter.mpr
        ⟨List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) he)),
          Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_compl.mpr h, rfl⟩⟩))
  · rw [Finset.length_toList]
    have h := Finset.card_add_card_compl s
    rw [Fintype.card_fin] at h
    omega
  · simpa [two_mul] using hlen
  · intro v hv
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp (Finset.mem_toList.mp hv)).2
    exact u.isLt

/-! ### The verifier on bit strings -/

-- The raw edge `p` has an endpoint among the raw numbers listed in `l`.
private def hits (l p : List Bool) : Bool :=
  anyF (fun q b => decide (decodeNat (firstFrame q) = decodeNat b) ||
    decide (decodeNat (afterFrame q) = decodeNat b)) p l

private theorem hits_iff {e l : List Bool} {E : List (ℕ × ℕ)} {L : List ℕ}
    (he : bitDecode e = some E) (hl : bitDecode l = some L) :
    allF hits l e = true ↔ covers E L := by
  rw [allF_decode (Q := fun p => decide (p.1 ∈ L ∨ p.2 ∈ L)) he (by
    rintro q ⟨u, v⟩ hq
    obtain ⟨hu, hv⟩ := decode_pair_fields hq
    rw [hits, anyF_decode (Q := fun a => decide (u = a) || decide (v = a)) hl (by
      intro b a hb
      rw [(Option.some.inj hu : decodeNat (firstFrame q) = u),
        (Option.some.inj hv : decodeNat (afterFrame q) = v),
        (Option.some.inj hb : decodeNat b = a)]),
      Bool.eq_iff_iff]
    simp only [List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    grind)]
  simp only [List.all_eq_true, decide_eq_true_eq, covers]

-- The check on the raw input `x`, its fields `N`, `E`, `K`, and the raw certificate fields:
-- a GRAPH COLORING certificate `C` of `(n, E, n)`, the cover length `D`, the sum `S` and the
-- cover `L`. The star test `t` reads the edge list of `x`.
private def rawCheck (t : List Bool → Bool) (x N E K C D S L : List Bool) : Bool :=
  GraphColoring.Verification.gcCheck (gcInst N E) C && !t x &&
    decide (decodeNat [] < decodeNat K) && frameCountEq D L &&
    decide (decodeNat (encodeNat (decodeNat K + decodeNat D)) = decodeNat S) &&
    !decide (decodeNat N < decodeNat S) && allF hits L E

-- The instance and the cover decode, and the raw check passes.
private def k14Verifier (t : List Bool → Bool) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := TriangleFreeIndependentSetInstance) q.1).isSome &&
    (bitDecode (α := List ℕ) (afterFrame (afterFrame (afterFrame q.2)))).isSome &&
    rawCheck t q.1 (firstFrame q.1) (firstFrame (afterFrame q.1)) (afterFrame (afterFrame q.1))
      (firstFrame q.2) (firstFrame (afterFrame q.2)) (firstFrame (afterFrame (afterFrame q.2)))
      (afterFrame (afterFrame (afterFrame q.2)))

private theorem isPolyTime_k14Verifier {t : List Bool → Bool} (ht : IsPolyTime t) :
    IsPolyTime (k14Verifier t) := by
  have hf := polyFirstFrame
  have ha := polyAfterFrame
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := hf.comp hu
  have hw := ha.comp hu
  have hn := hx.comp hf
  have he := (hx.comp ha).comp hf
  have hk := (hx.comp ha).comp ha
  have hd := (hw.comp ha).comp hf
  have hs := ((hw.comp ha).comp ha).comp hf
  have hl := ((hw.comp ha).comp ha).comp ha
  have hi : PolyDecodable TriangleFreeIndependentSetInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)
  have hg : IsPolyTime fun s => gcInst (firstFrame s) (firstFrame (afterFrame s)) := by
    simpa only [gcInst, List.append_assoc, Function.comp_def] using
      polyPack polyFirstFrame (polyPack (polyAfterFrame.comp polyFirstFrame) polyFirstFrame)
  have hgc := (StreamScan.polyPair (hx.comp hg) (hw.comp hf)).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have hp : IsPolyTime fun s => hits (firstFrame s) (afterFrame s) :=
    polyAnyF (combine Bool.or (polyNatEq (hf.comp hf) ha) (polyNatEq (hf.comp ha) ha)) ha hf
  have h₁ := combine Bool.and (hi _ hx) (polyDecodable_list polyDecodable_nat _ hl)
  have h₂ := combine Bool.and (combine Bool.and hgc (polyNotB (hx.comp ht)))
    (polyNatLt (polyConst []) hk)
  have h₃ := combine Bool.and (combine Bool.and h₂ (polyFrameCountEq hd hl))
    (polyNatEq (polyEncodeAdd hk hd) hs)
  have h₄ := combine Bool.and (combine Bool.and h₃ (polyNotB (polyNatLt hn hs)))
    (polyAllF hp hl he)
  refine polyFromRaw (combine Bool.and h₁ h₄) fun q => ?_
  obtain ⟨x, w⟩ := q
  have hq : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [hq, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, k14Verifier, rawCheck]

private def cert (c : List Bool) (K : ℕ) (L : List ℕ) : List Bool :=
  delimit c ++ (delimit (encodeNat L.length) ++
    (delimit (encodeNat (K + L.length)) ++ bitEncode L))

private theorem cert_length {x c : List Bool} {n K : ℕ} {E : List (ℕ × ℕ)} {L : List ℕ}
    (hx : bitDecode x = some (n, E, K)) (hk : K + L.length ≤ n)
    (hl : L.length ≤ 2 * E.length) (hv : ∀ v ∈ L, v < n)
    (hc : c.length ≤ E.length * (6 * (2 * E.length) + 3)) :
    (cert c K L).length ≤ (Polynomial.C 300 * (Polynomial.X + 1) ^ 2).eval x.length := by
  have he : E.length ≤ x.length := decoded_middle_list_length_le hx
  have hn : n.size ≤ x.length + 1 := by
    obtain ⟨p, r, rfl, hp, -⟩ := decoded_pair_parts hx
    rw [← (Option.some.inj hp : decodeNat p = n), ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, List.length_append,
      length_delimit]
    have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le p
    omega
  have hL := list_nat_encode_length_le L n.size fun v h => Nat.size_le_size (hv v h).le
  have hs := Nat.size_le_size hk
  have hd := Nat.size_le_size (show L.length ≤ n by omega)
  have hm : L.length * (2 * n.size + 1) ≤ 2 * x.length * (2 * x.length + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hc' : c.length ≤ x.length * (6 * (2 * x.length) + 3) :=
    hc.trans (Nat.mul_le_mul he (by omega))
  simp only [cert, List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  nlinarith

/-- **INDEPENDENT SET on `K_1,4`-free graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem independentSetK14Free_mem_NP :
    independentSetK14FreeDec ∈ Cslib.Complexity.NP := by
  obtain ⟨t, ht, hstar⟩ := GraphColoring.exists_isPolyTime_isIndContained _ star_adj_exists
  refine ⟨Polynomial.C 300 * (Polynomial.X + 1) ^ 2, k14Verifier t, isPolyTime_k14Verifier ht,
    fun x => ?_⟩
  cases hx : bitDecode (α := TriangleFreeIndependentSetInstance) x with
  | none => simp [independentSetK14FreeDec, hx, k14Verifier]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    obtain ⟨hn, hr⟩ := decode_pair_fields hx
    obtain ⟨he, hk⟩ := decode_pair_fields hr
    have hN : decodeNat (firstFrame x) = n := Option.some.inj hn
    have hK : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hk
    have h0 : decodeNat [] = 0 := rfl
    have hS (hw : GraphColoring.WellFormed (n, E, n)) : t x = true ↔
        (completeBipartiteGraph (Fin 1) (Fin 4)).IsIndContained (Graph (n, E, K)) :=
      hstar x (n, E, K) hx hw
    simp only [independentSetK14FreeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hw, hfree, hpos, -⟩, hf⟩
      change GraphColoring.WellFormed (n, E, n) at hw
      obtain ⟨L, hc, hsum, hlen, hv⟩ := short_cover hw hf
      obtain ⟨c, hgc, hcLen⟩ := gcCheck_of_simple hn he hw
      refine ⟨cert c K L, cert_length hx hsum hlen hv hcLen, ?_⟩
      have hl : bitDecode (bitEncode L) = some L := bitDecode_bitEncode _
      have ht' : t x = false := Bool.eq_false_iff.mpr (mt (hS hw).mp hfree)
      simp only [k14Verifier, rawCheck, cert, firstFrame_delimit, afterFrame_delimit, hx, hl,
        Option.isSome_some, hgc, ht', h0, hK, hN, frameCountEq_decode hl, decode_encodeNat,
        Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, not_lt,
        hits_iff he hl, true_and, and_true]
      exact ⟨⟨hpos, hsum⟩, hc⟩
    · rintro ⟨w, -, hv⟩
      simp only [k14Verifier, rawCheck, Bool.and_eq_true, hx, Option.isSome_some, true_and, h0,
        hK, hN, decode_encodeNat, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
        not_lt] at hv
      obtain ⟨hl, ⟨⟨⟨⟨⟨⟨hgc, hfree⟩, hpos⟩, hd⟩, hs⟩, hle⟩, hc⟩⟩ := hv
      obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp hl
      rw [frameCountEq_decode hL, decide_eq_true_eq] at hd
      have hw := simple_of_gcCheck hn he hgc
      have hsum : K + L.length ≤ n := by omega
      exact ⟨⟨hw, fun h => Bool.false_ne_true (hfree.symm.trans ((hS hw).mpr h)),
        hpos, by change K ≤ n; omega⟩, feasible_of_cover ((hits_iff he hL).mp hc) hsum⟩

end MetaMathlibExt.Complexity.NPComplete.IndependentSetK14Free
