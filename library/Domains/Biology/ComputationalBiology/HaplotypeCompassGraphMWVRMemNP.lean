/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMWVRDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin

/-!
# Minimum weighted vertex removal on compass graphs belongs to NP

The two bit lists mark deleted columns and specify a phasing. All loops over columns are
bounded by the length of the weight list, even if there are no rows and the width is binary.
-/

namespace WantedExt.Biology.ComputationalBiology.HaplotypeCompassGraphWanted

open Domains.Biology.ComputationalBiology.HaplotypeCompassGraph
open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimumErrorCorrection
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Finset

private abbrev Rows := List (List ℕ)
private abbrev Witness := List Bool × List Bool

private def votes (a b : ℕ) (rs : Rows) (k l : ℕ) : ℕ :=
  (rs.map fun row ↦ if row.getD k 2 = a ∧ row.getD l 2 = b then 1 else 0).sum

private def adjacent (rs : Rows) (k l : ℕ) : Bool :=
  !decide (k = l) && rs.any fun row ↦ decide (row.getD k 2 < 2) && decide (row.getD l 2 < 2)

-- A tie on a retained edge is not a phasing, even if the edge belongs to no cycle.
private def agrees (rs : Rows) (w : Witness) (k l : ℕ) : Bool :=
  let same := votes 0 0 rs k l + votes 1 1 rs k l
  let diff := votes 0 1 rs k l + votes 1 0 rs k l
  w.1.getD k false || w.1.getD l false || !(adjacent rs k l) ||
    if w.2.getD k false = w.2.getD l false then decide (diff < same) else decide (same < diff)

private def cost (ws : List ℕ) (w : Witness) : ℕ :=
  ((List.range ws.length).map fun k ↦ if w.1.getD k false then ws.getD k 0 else 0).sum

private def verify (p : MWVRInstance × Witness) : Bool :=
  let i := p.1.1
  let ws := p.1.2
  let w := p.2
  let cols := List.range ws.length
  decide (ws.length = i.1) &&
    (i.2.1.all fun row ↦ decide (row.length = i.1) && row.all fun v ↦ decide (v < 3)) &&
    !decide (i.2.2 < cost ws w) && (cols.all fun k ↦ cols.all fun l ↦ agrees i.2.1 w k l)

private theorem polyVerify : PolyRaw verify := by
  have hv (a b : ℕ) : PolyRaw (fun q : Rows × ℕ × ℕ ↦ votes a b q.1 q.2.1 q.2.2) := by
    apply PolyRaw.listSum
    fun_prop
  have hc : PolyRaw (fun q : List ℕ × Witness ↦ cost q.1 q.2) := by
    apply PolyRaw.listSum
    fun_prop
  unfold verify agrees adjacent
  fun_prop

private lemma code_eq (v : ℕ) (b : Bool) : entryOfCode v = some b ↔ v = b.toNat := by
  match v, b with
  | 0, false | 0, true | 1, false | 1, true | _ + 2, false | _ + 2, true => simp [entryOfCode]

private lemma observed (v : ℕ) : entryOfCode v ≠ none ↔ v < 2 := by
  match v with
  | 0 | 1 | _ + 2 => simp [entryOfCode]

private theorem votes_eq (i : MinimumErrorCorrectionInstance) (k l : Fin i.1) (a b : Bool) :
    votes a.toNat b.toNat i.2.1 k l = pairCount (matrixOf i) k l a b := by
  unfold votes
  conv_lhs => rw [← List.ofFn_get i.2.1, List.map_ofFn, List.sum_ofFn]
  simp only [pairCount, card_filter, matrixOf, code_eq, Function.comp_apply]

private theorem adjacent_iff (i : MinimumErrorCorrectionInstance) (k l : Fin i.1) :
    adjacent i.2.1 k l = true ↔ (compassGraph (matrixOf i)).Adj k l := by
  simp only [adjacent, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.any_eq_true, decide_eq_true_eq, Fin.val_inj, compassGraph, matrixOf, observed]
  constructor
  · rintro ⟨hne, row, hr, hk, hl⟩
    obtain ⟨r, rfl⟩ := List.mem_iff_get.mp hr
    exact ⟨hne, r, hk, hl⟩
  · rintro ⟨hne, r, hk, hl⟩
    exact ⟨hne, _, List.get_mem _ r, hk, hl⟩

private def deleted (m : ℕ) (w : Witness) :=
  univ.filter fun k : Fin m ↦ w.1.getD k false = true

private theorem agrees_iff (i : MinimumErrorCorrectionInstance) (w : Witness) (k l : Fin i.1) :
    agrees i.2.1 w k l = true ↔ k ∉ deleted i.1 w → l ∉ deleted i.1 w →
      (compassGraph (matrixOf i)).Adj k l →
        majorityPhase (matrixOf i) k l = some (w.2.getD k false == w.2.getD l false) := by
  have hp : (if w.2.getD k false = w.2.getD l false then
      decide (votes 0 1 i.2.1 k l + votes 1 0 i.2.1 k l <
        votes 0 0 i.2.1 k l + votes 1 1 i.2.1 k l) else
      decide (votes 0 0 i.2.1 k l + votes 1 1 i.2.1 k l <
        votes 0 1 i.2.1 k l + votes 1 0 i.2.1 k l)) = true ↔
      majorityPhase (matrixOf i) k l = some (w.2.getD k false == w.2.getD l false) := by
    simp only [← Bool.toNat_false, ← Bool.toNat_true, votes_eq]
    unfold majorityPhase weight
    split_ifs <;> simp_all <;> omega
  have he : (!adjacent i.2.1 k l) = true ↔ ¬ (compassGraph (matrixOf i)).Adj k l := by
    rw [← adjacent_iff, Bool.not_eq_true', Bool.eq_false_iff]
  simp only [agrees, deleted, mem_filter, mem_univ, true_and, Bool.or_eq_true, he, hp]
  tauto

private theorem cost_eq {m : ℕ} (ws : List ℕ) (hw : ws.length = m) (w : Witness) :
    cost ws w = ∑ k ∈ deleted m w, ws.getD k 0 := by
  unfold cost deleted
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, hw,
    ← Fin.sum_univ_eq_sum_range, sum_filter]

private theorem verify_iff (i : MinimumErrorCorrectionInstance) (ws : List ℕ) (w : Witness) :
    verify ((i, ws), w) = true ↔ WellFormed i ∧ ws.length = i.1 ∧
      (∑ k ∈ deleted i.1 w, ws.getD k 0) ≤ i.2.2 ∧
      ∀ k l : Fin i.1, k ∉ deleted i.1 w → l ∉ deleted i.1 w →
        (compassGraph (matrixOf i)).Adj k l →
          majorityPhase (matrixOf i) k l = some (w.2.getD k false == w.2.getD l false) := by
  by_cases hw : ws.length = i.1
  · have hcheck : ((List.range ws.length).all fun k ↦
        (List.range ws.length).all fun l ↦ agrees i.2.1 w k l) = true ↔
        ∀ k l : Fin i.1, agrees i.2.1 w k l = true := by
      simp only [hw, List.all_eq_true, List.mem_range]
      exact ⟨fun h k l ↦ h _ k.isLt _ l.isLt, fun h k hk l hl ↦ h ⟨k, hk⟩ ⟨l, hl⟩⟩
    simp only [verify, Bool.and_eq_true, hcheck, agrees_iff, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not, not_lt, cost_eq ws hw, and_assoc]
    simp [hw, WellFormed, Nat.lt_succ_iff]
  · simp [verify, hw]

private def certificate {m : ℕ} (L : Finset (Fin m)) (h : Fin m → Bool) : Witness :=
  (List.ofFn fun k ↦ decide (k ∈ L), List.ofFn h)

private theorem certificate_ok (i : MinimumErrorCorrectionInstance) (ws : List ℕ)
    (hi : WellFormed i) (hw : ws.length = i.1) {L : Finset (Fin i.1)} {h : Fin i.1 → Bool}
    (hL : (∑ k ∈ L, ws.getD k 0) ≤ i.2.2)
    (hh : ∀ ⦃k l⦄, k ∉ L → l ∉ L → (compassGraph (matrixOf i)).Adj k l →
      majorityPhase (matrixOf i) k l = some (h k == h l)) :
    verify ((i, ws), certificate L h) = true := by
  have he : deleted i.1 (certificate L h) = L := by
    ext k
    simp [deleted, certificate, List.getD_eq_getElem?_getD]
  rw [verify_iff, he]
  refine ⟨hi, hw, hL, fun k l hk hl hadj ↦ ?_⟩
  simpa [certificate, List.getD_eq_getElem?_getD] using hh hk hl hadj

private theorem certificate_length (i : MWVRInstance) (hw : i.2.length = i.1.1)
    (L : Finset (Fin i.1.1)) (h : Fin i.1.1 → Bool) :
    (bitEncode (certificate L h)).length ≤ 9 * (bitEncode i).length + 1 := by
  have hlen (f : Fin i.1.1 → Bool) : (bitEncode (List.ofFn f)).length ≤ i.1.1 * 3 := by
    simpa using PolyRaw.length_encode_list_le (List.ofFn f) 1
      (fun x _ ↦ by simp [PolyRaw.encode_bool])
  have hw' := (PolyRaw.length_le_encode_list i.2).trans (PolyRaw.length_encode_snd_le i)
  have h₁ := hlen (fun k ↦ decide (k ∈ L))
  have h₂ := hlen h
  rw [certificate, PolyRaw.length_encode_prod]
  dsimp only
  omega

/-- **MWVR belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time.

Source: D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent
shared tracts, Bioinformatics 29 (2013), i352–i360, Section 3.1 (membership in NP). -/
public theorem mwvr_mem_NP : mwvrDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cb := polyCanonical_list polyCanonical_bool
  have db := polyDecodable_list polyDecodable_bool
  refine mem_NP_of_polyRaw
    (polyCanonical_prod (polyCanonical_prod cn (polyCanonical_prod
      (polyCanonical_list (polyCanonical_list cn)) cn)) (polyCanonical_list cn))
    (polyDecodable_prod (polyDecodable_prod dn (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list dn)) dn)) (polyDecodable_list dn))
    (polyCanonical_prod cb cb) (polyDecodable_prod db db)
    (P := fun i : MWVRInstance ↦ WellFormed i.1 ∧ i.2.length = i.1.1 ∧
      IsMWVRFeasible (matrixOf i.1) (fun k ↦ i.2.getD k 0) i.1.2.2)
    ?_ polyVerify ?_ (Polynomial.C 9 * Polynomial.X + 1) ?_
  · intro x
    unfold mwvrDec
    cases bitDecode (α := MWVRInstance) x <;> simp
  · rintro ⟨i, ws⟩ w hv
    obtain ⟨hi, hw, hc, ha⟩ := (verify_iff i ws w).mp hv
    exact ⟨hi, hw, deleted i.1 w, hc, fun k ↦ w.2.getD k false, fun k l ↦ ha k l⟩
  · rintro ⟨i, ws⟩ ⟨hi, hw, L, hL, h, hh⟩
    refine ⟨certificate L h, certificate_ok i ws hi hw hL hh, ?_⟩
    simpa using certificate_length (i, ws) hw L h

end WantedExt.Biology.ComputationalBiology.HaplotypeCompassGraphWanted
