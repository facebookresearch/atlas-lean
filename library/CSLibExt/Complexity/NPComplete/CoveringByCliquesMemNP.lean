/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CoveringByCliquesDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# COVERING BY CLIQUES belongs to NP

The witness lists the cliques, each as a list of vertex labels. Its bit length is at most
`12 * (x.length + 1) ^ 3` for a suitable witness to each yes-instance `x`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CoveringByCliques

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MaximumLeafSpanningTree (gcInst length_encode_list_le)

/-- The list conditions ignore repetitions and allow unused labels outside the vertex set. -/
private def Covers (es : List (ℕ × ℕ)) (cs : List (List ℕ)) : Prop :=
  (∀ s ∈ cs, ∀ u ∈ s, ∀ v ∈ s, u = v ∨ (u, v) ∈ es ∨ (v, u) ∈ es) ∧
    ∀ e ∈ es, ∃ s ∈ cs, e.1 ∈ s ∧ e.2 ∈ s

-- Intersecting the lists with the vertex set recovers a cover from any passing certificate.
private theorem feasible_of_covers {i : CoveringByCliquesInstance} {cs : List (List ℕ)}
    (hk : cs.length ≤ i.2.2) (hc : Covers i.2.1 cs) : CoveringByCliquesFeasible i := by
  refine ⟨cs.length, hk, fun j => {v | v.val ∈ cs.get j}, fun j => ?_, ?_⟩
  · intro u hu v hv hne
    exact ⟨hne, (hc.1 _ (cs.get_mem j) u.val hu v.val hv).resolve_left (hne ∘ Fin.ext)⟩
  · intro u v huv
    rcases huv.2 with he | he
    · obtain ⟨s, hs, hu, hv⟩ := hc.2 _ he
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hs
      exact ⟨j, hu, hv⟩
    · obtain ⟨s, hs, hv, hu⟩ := hc.2 _ he
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hs
      exact ⟨j, hu, hv⟩

-- Restrict the cliques to occurrences in the endpoint list, without enumerating `Fin n`.
private theorem sparse_cover {n K : ℕ} {es : List (ℕ × ℕ)} (hw : WellFormed (n, es, K))
    (hf : CoveringByCliquesFeasible (n, es, K)) :
    ∃ cs : List (List ℕ), cs.length ≤ K ∧ Covers es cs ∧
      ∀ s ∈ cs, s.length ≤ 2 * es.length ∧ ∀ v ∈ s, v < n := by
  classical
  obtain ⟨k, hk, S, hcl, hcov⟩ := hf
  let ends := es.flatMap fun e => [e.1, e.2]
  let row := fun j => ends.filter fun v => decide (∃ a ∈ S j, a.val = v)
  have mem (j : Fin k) (v : ℕ) : v ∈ row j ↔ v ∈ ends ∧ ∃ a ∈ S j, a.val = v := by
    simp only [row, List.mem_filter, decide_eq_true_eq]
  refine ⟨List.ofFn row, by simpa using hk, ⟨?_, ?_⟩, ?_⟩
  · intro s hs u hu v hv
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hs
    obtain ⟨a, ha, rfl⟩ := ((mem j u).mp hu).2
    obtain ⟨b, hb, rfl⟩ := ((mem j v).mp hv).2
    by_cases hab : a = b
    · exact Or.inl (congrArg Fin.val hab)
    · exact Or.inr (hcl j ha hb hab).2
  · intro e he
    obtain ⟨hu, hv, hne, -⟩ := hw.1.2 e he
    obtain ⟨j, ha, hb⟩ := hcov ⟨e.1, hu⟩ ⟨e.2, hv⟩
      ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
    exact ⟨row j, List.mem_ofFn.mpr ⟨j, rfl⟩,
      (mem j _).mpr ⟨List.mem_flatMap.mpr ⟨e, he, by simp⟩, _, ha, rfl⟩,
      (mem j _).mpr ⟨List.mem_flatMap.mpr ⟨e, he, by simp⟩, _, hb, rfl⟩⟩
  · intro s hs
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hs
    refine ⟨(List.length_filter_le _ ends).trans ?_, fun v hv => ?_⟩
    · simp [ends, List.length_flatMap, Nat.mul_comm]
    · obtain ⟨a, -, rfl⟩ := ((mem j v).mp hv).2
      exact a.isLt

private theorem short_cover {x : List Bool} {n K : ℕ} {es : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, es, K)) {cs : List (List ℕ)} (hc : cs.length ≤ es.length)
    (hs : ∀ s ∈ cs, s.length ≤ 2 * es.length ∧ ∀ v ∈ s, v < n) :
    (bitEncode cs).length ≤ 12 * (x.length + 1) ^ 3 := by
  have he := decoded_middle_list_length_le hx
  have hn : n.size ≤ x.length + 1 := by
    obtain ⟨p, r, rfl, hp, -⟩ := decoded_pair_parts hx
    rw [← (Option.some.inj hp : decodeNat p = n), ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    refine (Cslib.Complexity.FramedCNF.length_normalizeNat_le p).trans ?_
    simp only [List.length_append, length_delimit]
    omega
  have hrow : ∀ s ∈ cs, (bitEncode s).length ≤ 2 * x.length * (2 * (x.length + 1) + 1) := by
    intro s h
    obtain ⟨hl, hv⟩ := hs s h
    exact (list_nat_encode_length_le s (x.length + 1) fun v h' =>
      (Nat.size_le_size (hv v h').le).trans hn).trans (Nat.mul_le_mul_right _ (by omega))
  refine (length_encode_list_le cs hrow).trans ((Nat.mul_le_mul_right _ (hc.trans he)).trans ?_)
  nlinarith [Nat.zero_le (x.length ^ 3)]

open GraphColoring.Verification in
/-- Coloring each endpoint by its own label tests exactly the edge-list conditions. -/
private theorem identity_ok (n : ℕ) (es : List (ℕ × ℕ)) :
    ok n n es es = true ↔ GraphColoring.WellFormed (n, es, n) := by
  refine ⟨fun h => (sound h).1, fun h => ?_⟩
  have hr : recs es es = es.map fun e => (e.1, e.2, e.1, e.2) := by
    simpa using recs_map es id
  simp only [ok, hr, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne, List.all_eq_true,
    allPairs_iff, List.pairwise_map, true_and]
  refine ⟨⟨em _, ?_⟩, ?_⟩
  · intro r hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    obtain ⟨ha, hb, hab, -⟩ := h.2 e he
    exact (single_iff ..).mpr ⟨ha, hb, ha, hb, hab, hab⟩
  · refine h.1.imp_of_mem fun {e f} he hf hne => (pairOk_iff ..).mpr ?_
    exact ⟨fun h => hne (Prod.ext h.1 h.2), fun h' =>
      (h.2 e he).2.2.2 ((Prod.ext h'.2 h'.1 : (e.2, e.1) = f).symm ▸ hf), id, id, id, id⟩

/-! ### Frame scans for cliques and coverage -/

private def matchesCliquePair (p e : List Bool) : Bool :=
  (decide (decodeNat (firstFrame p) = decodeNat (firstFrame e)) &&
    decide (decodeNat (afterFrame p) = decodeNat (afterFrame e))) ||
  (decide (decodeNat (afterFrame p) = decodeNat (firstFrame e)) &&
    decide (decodeNat (firstFrame p) = decodeNat (afterFrame e)))

/-- The context holds a vertex followed by the edge list. -/
private def linked (c v : List Bool) : Bool :=
  decide (decodeNat (firstFrame c) = decodeNat v) ||
    anyF matchesCliquePair (delimit (firstFrame c) ++ v) (afterFrame c)

/-- The context holds the edge list followed by the clique. -/
private def rowCheck (c u : List Bool) : Bool :=
  allF linked (delimit u ++ firstFrame c) (afterFrame c)

private def cliqueCheck (E s : List Bool) : Bool := allF rowCheck (delimit E ++ s) s

private def hasBoth (e s : List Bool) : Bool :=
  anyF (fun a b => decide (decodeNat a = decodeNat b)) (firstFrame e) s &&
    anyF (fun a b => decide (decodeNat a = decodeNat b)) (afterFrame e) s

private def covered (C e : List Bool) : Bool := anyF hasBoth e C

-- The edge list itself is the certificate for the identity coloring in the GRAPH COLORING
-- verifier. Compare the binary bound with frame counts and scan nested frames to check
-- adjacency in either orientation and coverage of every listed edge.
private def checkCover (N E K C : List Bool) : Bool :=
  GraphColoring.Verification.gcCheck (gcInst N E) E && decide (decodeNat [] < decodeNat K) &&
    (frameLt K E || frameCountEq K E) && !frameLt K C && allF cliqueCheck E C && allF covered C E

private def verifyCover (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := CoveringByCliquesInstance) q.1).isSome &&
    (bitDecode (α := List (List ℕ)) q.2).isSome &&
    checkCover (firstFrame q.1) (firstFrame (afterFrame q.1)) (afterFrame (afterFrame q.1)) q.2

private theorem linked_iff {E : List Bool} {es : List (ℕ × ℕ)} (he : bitDecode E = some es)
    (u v : List Bool) : linked (delimit u ++ E) v = true ↔
      decodeNat u = decodeNat v ∨ (decodeNat u, decodeNat v) ∈ es ∨
        (decodeNat v, decodeNat u) ∈ es := by
  simp only [linked, firstFrame_delimit, afterFrame_delimit]
  rw [anyF_decode he (Q := fun e => decide ((decodeNat u, decodeNat v) = e ∨
      (decodeNat v, decodeNat u) = e)) fun p e hp => by
    obtain ⟨ha, hb⟩ := decode_pair_fields hp
    simp only [matchesCliquePair, firstFrame_delimit, afterFrame_delimit, Option.some.inj ha,
      Option.some.inj hb, Prod.ext_iff, Bool.decide_and, Bool.decide_or]]
  simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
  grind

private theorem cliqueCheck_iff {E s : List Bool} {es : List (ℕ × ℕ)} {l : List ℕ}
    (he : bitDecode E = some es) (hs : bitDecode s = some l) :
    cliqueCheck E s = true ↔ ∀ u ∈ l, ∀ v ∈ l, u = v ∨ (u, v) ∈ es ∨ (v, u) ∈ es := by
  classical
  rw [cliqueCheck, allF_decode hs (Q := fun a => l.all fun b =>
      decide (a = b ∨ (a, b) ∈ es ∨ (b, a) ∈ es)) fun u a hu => by
    rw [rowCheck, firstFrame_delimit, afterFrame_delimit, allF_decode hs]
    intro v b hv
    rw [Bool.eq_iff_iff, linked_iff he, decide_eq_true_eq, Option.some.inj hu, Option.some.inj hv]]
  simp only [List.all_eq_true, decide_eq_true_eq]

private theorem covered_iff {C e : List Bool} {cs : List (List ℕ)} {p : ℕ × ℕ}
    (hc : bitDecode C = some cs) (hp : bitDecode e = some p) :
    covered C e = true ↔ ∃ l ∈ cs, p.1 ∈ l ∧ p.2 ∈ l := by
  obtain ⟨ha, hb⟩ := decode_pair_fields hp
  rw [covered, anyF_decode hc (Q := fun l => decide (p.1 ∈ l ∧ p.2 ∈ l)) fun s l hs => by
    rw [hasBoth, anyF_decode hs (Q := fun v => decide (p.1 = v)) fun u v hu => by
      rw [Option.some.inj ha, Option.some.inj hu],
      anyF_decode hs (Q := fun v => decide (p.2 = v)) fun u v hu => by
        rw [Option.some.inj hb, Option.some.inj hu]]
    rw [Bool.eq_iff_iff]
    simp [List.any_eq_true]]
  simp only [List.any_eq_true, decide_eq_true_eq]

private theorem verifyCover_iff {x w : List Bool} {n K : ℕ} {es : List (ℕ × ℕ)} {cs : List (List ℕ)}
    (hx : bitDecode x = some (n, es, K)) (hw : bitDecode w = some cs) :
    verifyCover (x, w) = true ↔ WellFormed (n, es, K) ∧ cs.length ≤ K ∧ Covers es cs := by
  classical
  obtain ⟨hN, hR⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hR
  have hg : bitDecode (α := GraphColoring.GraphColoringInstance)
      (gcInst (firstFrame x) (firstFrame (afterFrame x))) = some (n, es, n) := by
    simp only [gcInst, List.append_assoc,
      Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, hN, hE, Option.map_some]
  simp only [verifyCover, hx, hw, Option.isSome_some, Bool.true_and, checkCover,
    GraphColoring.Verification.gcCheck, hg, hE, frameLt_decode hE, frameCountEq_decode hE,
    frameLt_decode hw, Option.some.inj hK]
  rw [allF_decode hw (Q := fun l => decide (∀ u ∈ l, ∀ v ∈ l,
        u = v ∨ (u, v) ∈ es ∨ (v, u) ∈ es)) fun s l hs => by
      rw [Bool.eq_iff_iff, cliqueCheck_iff hE hs, decide_eq_true_eq],
    allF_decode hE (Q := fun p => decide (∃ l ∈ cs, p.1 ∈ l ∧ p.2 ∈ l)) fun e p hp => by
      rw [Bool.eq_iff_iff, covered_iff hw hp, decide_eq_true_eq]]
  have hz : decodeNat [] = 0 := rfl
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, hz, identity_ok, List.all_eq_true, WellFormed, Covers,
    GraphColoring.WellFormed, not_lt]
  rw [eq_comm (a := es.length), ← Nat.le_iff_lt_or_eq]
  tauto

/-! ### Polynomial time on arbitrary bit strings -/

private theorem polyCheckCover {N E K C : List Bool → List Bool}
    (hn : IsPolyTime N) (he : IsPolyTime E) (hk : IsPolyTime K) (hc : IsPolyTime C) :
    IsPolyTime fun x => checkCover (N x) (E x) (K x) (C x) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hsame : IsPolyTime fun x => matchesCliquePair (firstFrame x) (afterFrame x) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (f.comp f) (a.comp f)) (polyNatEq (f.comp a) (a.comp a)))
      (combine Bool.and (polyNatEq (f.comp a) (a.comp f)) (polyNatEq (f.comp f) (a.comp a)))
  have hlink : IsPolyTime fun x => linked (firstFrame x) (afterFrame x) :=
    combine Bool.or (polyNatEq (f.comp f) a) (polyAnyF hsame (polyPack (f.comp f) a) (f.comp a))
  have hrow : IsPolyTime fun x => rowCheck (firstFrame x) (afterFrame x) :=
    polyAllF hlink (polyPack a (f.comp f)) (f.comp a)
  have hcl : IsPolyTime fun x => cliqueCheck (firstFrame x) (afterFrame x) :=
    polyAllF hrow (polyPack f a) a
  have hboth : IsPolyTime fun x => hasBoth (firstFrame x) (afterFrame x) :=
    combine Bool.and (polyAnyF (P := fun u v => decide (decodeNat u = decodeNat v))
      (polyNatEq f a) (f.comp f) a) (polyAnyF (P := fun u v => decide (decodeNat u = decodeNat v))
        (polyNatEq f a) (f.comp a) a)
  have hcov : IsPolyTime fun x => covered (firstFrame x) (afterFrame x) := polyAnyF hboth a f
  have hgc : IsPolyTime fun x => gcInst (N x) (E x) :=
    StreamScan.polyAppend (StreamScan.polyAppend (hn.comp StreamScan.polyDelimit)
      (he.comp StreamScan.polyDelimit)) hn
  have hg := (StreamScan.polyPair hgc he).comp GraphColoring.Verification.isPolyTime_gcCheck
  have hb := combine Bool.or (polyFrameLt hk he) (polyFrameCountEq hk he)
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and hg (polyNatLt (polyConst []) hk)) hb)
    (polyNotB (polyFrameLt hk hc))) (polyAllF hcl he hc)) (polyAllF hcov hc he)

private theorem polyVerifyCover : IsPolyTime verifyCover := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hr := hx.comp polyAfterFrame
  have hi : PolyDecodable CoveringByCliquesInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)
  have hc := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw))
    (polyCheckCover (hx.comp polyFirstFrame) (hr.comp polyFirstFrame) (hr.comp polyAfterFrame) hw)
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  have hp : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [hp, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verifyCover]

/-- **COVERING BY CLIQUES belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem coveringByCliques_mem_NP :
    coveringByCliquesDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 12 * (Polynomial.X + 1) ^ 3, verifyCover, polyVerifyCover, fun x => ?_⟩
  cases hx : bitDecode (α := CoveringByCliquesInstance) x with
  | none => simp [coveringByCliquesDec, hx, verifyCover]
  | some i =>
    obtain ⟨n, es, K⟩ := i
    simp only [coveringByCliquesDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨cs, hk, hc, hs⟩ := sparse_cover hw hf
      refine ⟨bitEncode cs, ?_, (verifyCover_iff hx (bitDecode_bitEncode cs)).mpr ⟨hw, hk, hc⟩⟩
      simpa using short_cover hx (hk.trans hw.2.2) hs
    · rintro ⟨w, -, hv⟩
      have hd : (bitDecode (α := List (List ℕ)) w).isSome = true :=
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hv).1).2
      obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.mp hd
      obtain ⟨hw, hk, hc⟩ := (verifyCover_iff hx hcs).mp hv
      exact ⟨hw, feasible_of_covers hk hc⟩

end MetaMathlibExt.Complexity.NPComplete.CoveringByCliques
