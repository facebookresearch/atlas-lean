/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HarmoniousColoringDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop

/-!
# HARMONIOUS COLORING belongs to NP

This module proves `harmoniousColoring_mem_NP`. A certificate for an instance `(n, E, K)` is the
certificate of GRAPH COLORING for the same instance: for each edge `(u, v)` of `E` in order, the
colors `(a, b)` of its two endpoints. Write `C` for this list of color pairs. The verifier tests
`0 < K` and runs the GRAPH COLORING verifier `GraphColoring.Verification.gcCheck` twice:

* on the instance `(n, E, K)` with the certificate `C`: the edge list is well formed, and the
  colors are below `K`, differ along each edge and agree at every shared endpoint;
* on the instance `(K, C, K)`, with `C` itself as the certificate: read as an edge list on `K`
  vertices, `C` is well formed, so no color pair occurs twice and none occurs reversed. Distinct
  positions of a well-formed edge list hold distinct edges, so two edges with the same unordered
  pair of colors are the same edge.

`feasible_of_ok` reads a harmonious coloring off a passing certificate: each vertex takes the color
of its first occurrence among the edges, and `0` if it lies on no edge
(`GraphColoring.Verification.colorOf`). Conversely, `certificate_of_harmonious` writes the
certificate of a harmonious coloring with colors `Fin K`. Its colors are below `K`, so it has at
most `|E| (6 s + 3)` bits, where `s` is the number of binary digits of `K`
(`length_certificate_le`), hence at most `15 (|x| + 1)²` bits on an encoding `x` of the instance.
Vertices and colors are only compared, never enumerated, so the certificate stays short when `n`
and `K` are large.

Source: derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HarmoniousColoring

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open GraphColoring.Verification (gcCheck ok recs colorOf)
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyBlocks polyPair unframeBits
  unframeBits_encode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The verifier -/

-- The verifier on an instance `x` and a certificate `w`. With `k` the raw bound of `x`, the bits
-- after its first two frames, `w` passes the GRAPH COLORING verifier on `x` and on the raw
-- instance `(k, w, k)`, and `k` has a positive value.
private def verify (q : List Bool × List Bool) : Bool :=
  gcCheck q.1 q.2 &&
    gcCheck (delimit (afterFrame (afterFrame q.1)) ++
      (delimit q.2 ++ afterFrame (afterFrame q.1))) q.2 &&
    decide (0 < decodeNat (afterFrame (afterFrame q.1)))

private theorem polyVerify : IsPolyTime verify := by
  -- `verify` is run on the encoding `δ(x') w'` of its argument `(x, w)`, where `x'` and `w'` encode
  -- the bit strings `x` and `w`: `unframeBits` reads `x` back from the first frame and `w` from the
  -- bits after it.
  have hread : IsPolyTime unframeBits := polyBlocks _ _ _
  have hfst : IsPolyTime fun s => unframeBits (firstFrame s) := polyFirstFrame.comp hread
  have hsnd : IsPolyTime fun s => unframeBits (afterFrame s) := polyAfterFrame.comp hread
  have hbound : IsPolyTime fun s => afterFrame (afterFrame (unframeBits (firstFrame s))) :=
    (hfst.comp polyAfterFrame).comp polyAfterFrame
  have hraw : IsPolyTime fun s => verify (unframeBits (firstFrame s), unframeBits (afterFrame s)) :=
    combine Bool.and (combine Bool.and
        ((polyPair hfst hsnd).comp GraphColoring.Verification.isPolyTime_gcCheck)
        ((polyPair (polyPack hbound (polyPack hsnd hbound)) hsnd).comp
          GraphColoring.Verification.isPolyTime_gcCheck))
      (polyNatLt (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) hbound)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw hraw fun ⟨x, w⟩ => ?_
  change verify (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w)),
    unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w))) = verify (x, w)
  rw [firstFrame_delimit, afterFrame_delimit, unframeBits_encode, unframeBits_encode]

-- The raw instance `(k, w, k)` decodes to `(K, C, K)` when `k` decodes to `K` and `w` to `C`.
private theorem decode_colorInstance {k w : List Bool} {K : ℕ} {cs : List (ℕ × ℕ)}
    (hk : bitDecode (α := ℕ) k = some K) (hw : bitDecode (α := List (ℕ × ℕ)) w = some cs) :
    bitDecode (α := GraphColoring.GraphColoringInstance) (delimit k ++ (delimit w ++ k)) =
      some (K, cs, K) := by
  simp [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, hk, hw]

/-! ### Soundness -/

/-- **A passing certificate gives a harmonious coloring.** If the color pairs `C` pass the GRAPH
COLORING check on `(n, E, K)` and on `(K, C, K)`, and `0 < K`, then the graph of `(n, E, K)` has a
harmonious coloring with colors `Fin K`. -/
private theorem feasible_of_ok {n K : ℕ} {E cs : List (ℕ × ℕ)} (h₁ : ok n K E cs = true)
    (h₂ : ok K K cs cs = true) (hK : 0 < K) : HarmoniousColoringFeasible (n, E, K) := by
  simp only [ok, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h₁
  obtain ⟨⟨⟨hlen, -⟩, hs⟩, hp⟩ := h₁
  obtain ⟨hnd, hcs⟩ := (GraphColoring.Verification.sound h₂).1
  -- The color pairs of the records, in order, are the certificate.
  have hmap : (recs E cs).map (fun r => (r.2.2.1, r.2.2.2)) = cs := by
    conv_rhs => rw [← List.map_snd_zip hlen.ge]
    simp [recs, List.zip_eq_zipWith, List.map_zipWith]
  -- Each edge `uv` has a record with the endpoints `u` and `v` and with the unordered pair of
  -- colors of `u` and `v`.
  have hadj : ∀ u v : Fin n, (Graph (n, E, K)).Adj u v → ∃ r ∈ recs E cs,
      s(r.1, r.2.1) = s((u : ℕ), (v : ℕ)) ∧
        s(r.2.2.1, r.2.2.2) = s(colorOf (recs E cs) u, colorOf (recs E cs) v) := by
    have key : ∀ a b : ℕ, (a, b) ∈ E → ∃ r ∈ recs E cs, s(r.1, r.2.1) = s(a, b) ∧
        s(r.2.2.1, r.2.2.2) = s(colorOf (recs E cs) a, colorOf (recs E cs) b) := by
      intro a b hab
      obtain ⟨r, hr, ha, hb⟩ := GraphColoring.Verification.mem_es hlen hab
      obtain ⟨ca, cb⟩ := GraphColoring.Verification.colorOf_rec hs hp hr
      refine ⟨r, hr, ?_, ?_⟩
      · rw [ha, hb]
      · rw [← ca, ← cb, ha, hb]
    intro u v huv
    change u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ E ∨ ((v : ℕ), (u : ℕ)) ∈ E) at huv
    rcases huv.2 with h | h
    · exact key _ _ h
    · obtain ⟨r, hr, he, hc⟩ := key _ _ h
      exact ⟨r, hr, he.trans Sym2.eq_swap, hc.trans Sym2.eq_swap⟩
  -- Two records with the same unordered pair of colors are the same record.
  have hinj : ∀ r ∈ recs E cs, ∀ t ∈ recs E cs,
      s(r.2.2.1, r.2.2.2) = s(t.2.2.1, t.2.2.2) → r = t := by
    intro r hr t ht hrt
    have hrc : (r.2.2.1, r.2.2.2) ∈ cs := hmap ▸ List.mem_map_of_mem hr
    have htc : (t.2.2.1, t.2.2.2) ∈ cs := hmap ▸ List.mem_map_of_mem ht
    rcases Sym2.eq_iff.1 hrt with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact List.inj_on_of_nodup_map (hmap ▸ hnd) hr ht (Prod.ext h₁ h₂)
    · rw [h₁, h₂] at hrc
      exact absurd hrc (hcs _ htc).2.2.2
  refine ⟨SimpleGraph.Coloring.mk
    (fun v => ⟨colorOf (recs E cs) v, GraphColoring.Verification.colorOf_lt hs hK _⟩) ?_, ?_⟩
  · intro u v huv hc
    obtain ⟨r, hr, -, hcol⟩ := hadj u v huv
    have hne := ((GraphColoring.Verification.single_iff n K r).1 (hs r hr)).2.2.2.2.2
    rw [show colorOf (recs E cs) u = colorOf (recs E cs) v from congrArg Fin.val hc] at hcol
    exact hne (Sym2.mk_isDiag_iff.1 (hcol ▸ Sym2.mk_isDiag_iff.2 rfl))
  · intro u v x y huv hxy hc
    obtain ⟨r, hr, er, cr⟩ := hadj u v huv
    obtain ⟨t, ht, et, ct⟩ := hadj x y hxy
    have hc' := congrArg (Sym2.map Fin.val) hc
    simp only [Sym2.map_mk] at hc'
    obtain rfl := hinj r hr t ht (cr.trans (hc'.trans ct.symm))
    apply Sym2.map.injective Fin.val_injective
    simpa only [Sym2.map_mk] using er.symm.trans et

/-! ### Completeness -/

/-- **A harmonious coloring gives a passing certificate.** If `(n, E, K)` is well formed and `c`
is a harmonious coloring of its graph with colors `Fin K`, then the list `C` of the color pairs of
the endpoints of the edges of `E` passes the GRAPH COLORING check on `(n, E, K)` and on
`(K, C, K)`; it has one pair for each edge, and its colors are below `K`. -/
private theorem certificate_of_harmonious {n K : ℕ} {E : List (ℕ × ℕ)}
    (hw : WellFormed (n, E, K)) {c : (Graph (n, E, K)).Coloring (Fin K)} (hc : IsHarmonious c) :
    ∃ cs : List (ℕ × ℕ), ok n K E cs = true ∧ ok K K cs cs = true ∧ cs.length = E.length ∧
      ∀ p ∈ cs, p.1 < K ∧ p.2 < K := by
  obtain ⟨⟨hnd, hE⟩, hK⟩ := hw
  -- The color of a vertex, and `0` off the vertex set.
  let col : ℕ → ℕ := fun v => if h : v < n then (c ⟨v, h⟩ : ℕ) else 0
  have hcol : ∀ v (h : v < n), col v = c ⟨v, h⟩ := fun v h => by simp only [col, h, dite_true]
  have hlt : ∀ v, col v < K := fun v => by
    by_cases h : v < n
    · rw [hcol v h]
      exact (c ⟨v, h⟩).isLt
    · simp only [col, h, dite_false]
      exact hK
  have hadj : ∀ e ∈ E, ∀ (h₁ : e.1 < n) (h₂ : e.2 < n),
      (Graph (n, E, K)).Adj ⟨e.1, h₁⟩ ⟨e.2, h₂⟩ := fun e he h₁ h₂ =>
    ⟨fun h => (hE e he).2.2.1 (congrArg Fin.val h), Or.inl he⟩
  -- The two endpoints of an edge get different colors.
  have hne : ∀ e ∈ E, col e.1 ≠ col e.2 := by
    intro e he h
    obtain ⟨h₁, h₂, -, -⟩ := hE e he
    rw [hcol _ h₁, hcol _ h₂] at h
    exact c.valid (hadj e he h₁ h₂) (Fin.ext h)
  -- Two edges with the same unordered pair of colors are the same edge.
  have hsame : ∀ e ∈ E, ∀ f ∈ E, s(col e.1, col e.2) = s(col f.1, col f.2) → e = f := by
    intro e he f hf h
    obtain ⟨he₁, he₂, -, hrev⟩ := hE e he
    obtain ⟨hf₁, hf₂, -, -⟩ := hE f hf
    rw [hcol _ he₁, hcol _ he₂, hcol _ hf₁, hcol _ hf₂] at h
    have hv := hc _ _ _ _ (hadj e he he₁ he₂) (hadj f hf hf₁ hf₂)
      (Sym2.map.injective Fin.val_injective (by simpa only [Sym2.map_mk] using h))
    rcases Sym2.eq_iff.1 hv with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Prod.ext (congrArg Fin.val h₁) (congrArg Fin.val h₂)
    · have hfe : f = (e.2, e.1) := Prod.ext (congrArg Fin.val h₂).symm (congrArg Fin.val h₁).symm
      exact absurd (hfe ▸ hf) hrev
  refine ⟨E.map fun e => (col e.1, col e.2), ?_, ?_, List.length_map _, ?_⟩
  · simp only [ok, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne, ne_eq,
      List.all_eq_true, List.length_map, GraphColoring.Verification.recs_map,
      GraphColoring.Verification.allPairs_iff, List.pairwise_map]
    refine ⟨⟨⟨trivial, Or.inr hK.ne'⟩, ?_⟩, hnd.imp_of_mem fun {e f} he hf hef => ?_⟩
    · intro r hr
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr
      obtain ⟨h₁, h₂, h₃, -⟩ := hE e he
      exact (GraphColoring.Verification.single_iff _ _ _).2
        ⟨h₁, h₂, hlt _, hlt _, h₃, hne e he⟩
    · rw [GraphColoring.Verification.pairOk_iff]
      refine ⟨fun h => hef (Prod.ext h.1 h.2), fun h => (hE e he).2.2.2 ?_,
        fun h => congrArg col h, fun h => congrArg col h, fun h => congrArg col h,
        fun h => congrArg col h⟩
      rwa [show (e.2, e.1) = f from Prod.ext h.2 h.1]
  · have hrecs : recs (E.map fun e => (col e.1, col e.2)) (E.map fun e => (col e.1, col e.2)) =
        E.map fun e => (col e.1, col e.2, col e.1, col e.2) := by
      have h := GraphColoring.Verification.recs_map (E.map fun e => (col e.1, col e.2)) id
      rw [List.map_id] at h
      rw [h, List.map_map]
      rfl
    simp only [ok, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne, ne_eq,
      List.all_eq_true, hrecs, GraphColoring.Verification.allPairs_iff, List.pairwise_map]
    refine ⟨⟨⟨trivial, Or.inr hK.ne'⟩, ?_⟩, hnd.imp_of_mem fun {e f} he hf hef => ?_⟩
    · intro r hr
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr
      exact (GraphColoring.Verification.single_iff _ _ _).2
        ⟨hlt _, hlt _, hlt _, hlt _, hne e he, hne e he⟩
    · rw [GraphColoring.Verification.pairOk_iff]
      refine ⟨fun h => hef (hsame e he f hf ?_), fun h => hef (hsame e he f hf ?_), id, id, id, id⟩
      · obtain ⟨h₁, h₂⟩ := h
        simp only at h₁ h₂
        rw [h₁, h₂]
      · obtain ⟨h₁, h₂⟩ := h
        simp only at h₁ h₂
        rw [h₁, h₂, Sym2.eq_swap]
  · intro p hp
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hp
    exact ⟨hlt _, hlt _⟩

/-- **Length of a certificate.** A list `C` of pairs of natural numbers below `K` has an encoding
of at most `|C| (6 s + 3)` bits, where `s` is the number of binary digits of `K`. -/
private theorem length_certificate_le (cs : List (ℕ × ℕ)) (K : ℕ)
    (h : ∀ p ∈ cs, p.1 < K ∧ p.2 < K) : (bitEncode cs).length ≤ cs.length * (6 * K.size + 3) := by
  rw [GraphColoring.Verification.encoded_pairs_length]
  have hb : ∀ m ∈ cs.map fun p => 4 * p.1.size + 2 * p.2.size + 3, m ≤ 6 * K.size + 3 := by
    intro m hm
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
    have h₁ := Nat.size_le_size (h p hp).1.le
    have h₂ := Nat.size_le_size (h p hp).2.le
    omega
  simpa using List.sum_le_length_nsmul _ _ hb

/-! ### Membership in NP -/

/-- **HARMONIOUS COLORING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem harmoniousColoring_mem_NP :
    harmoniousColoringDec ∈ Cslib.Complexity.NP := by
  refine ⟨GraphColoring.Verification.witnessBound, verify, polyVerify, fun x => ?_⟩
  rw [GraphColoring.Verification.eval_witnessBound]
  cases hx : bitDecode (α := HarmoniousColoringInstance) x with
  | none => simp [harmoniousColoringDec, hx, verify, gcCheck]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    have hx' : bitDecode (α := GraphColoring.GraphColoringInstance) x = some (n, E, K) := hx
    have hk : bitDecode (α := ℕ) (afterFrame (afterFrame x)) = some K :=
      (decode_pair_fields (decode_pair_fields hx).2).2
    have hkv : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hk
    simp only [harmoniousColoringDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, c, hc⟩
      obtain ⟨cs, h₁, h₂, hlen, hlt⟩ := certificate_of_harmonious hw hc
      refine ⟨bitEncode cs, ?_, ?_⟩
      · have hE : E.length ≤ x.length :=
          Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
        have hs : K.size ≤ x.length + 1 := by
          rw [← hkv, ← BinaryNatEncoding.length_encodeNat,
            ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
          have := (length_afterFrame_le (afterFrame x)).trans (length_afterFrame_le x)
          have := Cslib.Complexity.FramedCNF.length_normalizeNat_le (afterFrame (afterFrame x))
          omega
        have hb := length_certificate_le cs K hlt
        rw [hlen] at hb
        have := Nat.mul_le_mul hE (show 6 * K.size + 3 ≤ 6 * (x.length + 1) + 3 by omega)
        nlinarith
      · simp only [verify, gcCheck, hx', bitDecode_bitEncode,
          decode_colorInstance hk (bitDecode_bitEncode cs), h₁, h₂, hkv, hw.2, decide_true,
          Bool.and_self]
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨⟨h₁, h₂⟩, hpos⟩ := hv
      unfold gcCheck at h₁ h₂
      rw [hx'] at h₁
      cases hw : bitDecode (α := List (ℕ × ℕ)) w with
      | none =>
        rw [hw] at h₁
        exact absurd h₁ (by simp)
      | some cs =>
        rw [hw] at h₁
        rw [decode_colorInstance hk hw, hw] at h₂
        rw [hkv] at hpos
        exact ⟨⟨(GraphColoring.Verification.sound h₁).1, hpos⟩, feasible_of_ok h₁ h₂ hpos⟩

end MetaMathlibExt.Complexity.NPComplete.HarmoniousColoring
