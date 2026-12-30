/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.AcyclicPartitionDefs
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
import CSLibExt.Computability.Complexity.Karp.CliqueEmit
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decode
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import MathlibExt.Combinatorics.Digraph.FiniteDAG

/-!
# ACYCLIC PARTITION with unit weights and costs belongs to NP

The certificate lists a block label for each vertex. We use positions in a topological order
of the occupied blocks as labels, so checking that labels never decrease along an arc suffices.
Unit weights and costs reduce both budget checks to lengths of filtered lists. The weight list
bounds the vertex count even though the latter is written in binary.

The restricted definitions come from `AcyclicPartitionUnitWeightsWanted`. As in
`MinBisectionMemNP`, the verifier works on the decoded input, not just canonical encodings.
Here `PolyRaw.decodeElim` handles canonicalization and rejection of undecodable strings.
-/

namespace MetaMathlibExt.Complexity.NPComplete.AcyclicPartitionUnitWeights

open MetaMathlibExt.Complexity.NPComplete.AcyclicPartition
  (AcyclicPartitionInstance AcyclicPartitionFeasible quotientArc)

@[expose] public section

/-- Well-formedness of an instance: a well-formed ACYCLIC PARTITION instance in which every
vertex weight and every arc cost is `1`. -/
def WellFormed (i : AcyclicPartitionInstance) : Prop :=
  AcyclicPartition.WellFormed i ∧ (∀ x ∈ i.2.1, x = 1) ∧ ∀ a ∈ i.2.2.1, a.2.2 = 1

open Classical in
/-- ACYCLIC PARTITION with unit weights and costs as a decision problem over bitstrings. -/
noncomputable def acyclicPartitionUnitWeightsDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := AcyclicPartitionInstance) x with
  | some i => decide (WellFormed i ∧ AcyclicPartitionFeasible i)
  | none => false

end

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan

private abbrev Arc := ℕ × ℕ × ℕ
private abbrev Input := AcyclicPartitionInstance × List ℕ

private def Valid (i : AcyclicPartitionInstance) (l : List ℕ) : Prop :=
  l.length = i.1 ∧
    (∀ a ∈ i.2.2.1, l.getD a.1 0 ≤ l.getD a.2.1 0) ∧
    (∀ b ∈ l, (l.filter fun y => decide (y = b)).length ≤ i.2.2.2.1) ∧
    (i.2.2.1.filter fun a => decide (l.getD a.1 0 ≠ l.getD a.2.1 0)).length ≤ i.2.2.2.2

/-! ### Counting the vertices in each block and the arcs between blocks -/

variable {i : AcyclicPartitionInstance}

private theorem blockWeight (hw : WellFormed i) (p : ℕ → ℕ) (b : ℕ) :
    ∑ v ∈ (Finset.range i.1).filter (fun v => p v = b), i.2.1.getD v 0 =
      (((List.range i.1).map p).filter fun y => decide (y = b)).length := by
  have one (v : ℕ) (hv : v ∈ (Finset.range i.1).filter (fun v => p v = b)) :
      i.2.1.getD v 0 = 1 := by
    have h : v < i.2.1.length := hw.1.1.symm ▸ Finset.mem_range.mp (Finset.mem_filter.mp hv).1
    rw [List.getD_eq_getElem _ _ h]
    exact hw.2.1 _ (List.getElem_mem h)
  rw [Finset.sum_congr rfl one, Finset.sum_const, smul_eq_mul, mul_one,
    ← List.toFinset_range, List.filter_toFinset, List.toFinset_card_of_nodup
      (List.nodup_range.filter _), List.filter_map, List.length_map]
  rfl

private theorem cutCost (hw : WellFormed i) (p : ℕ → ℕ) :
    ((i.2.2.1.filter fun a => decide (p a.1 ≠ p a.2.1)).map fun a => a.2.2).sum =
      (i.2.2.1.filter fun a => decide (p a.1 ≠ p a.2.1)).length := by
  rw [List.map_congr_left (g := fun _ => 1) (fun a ha => hw.2.2 a (List.mem_filter.mp ha).1),
    List.map_const']
  simp

private theorem sound (hw : WellFormed i) {l : List ℕ} (h : Valid i l) :
    AcyclicPartitionFeasible i := by
  obtain ⟨hlen, ha, hb, hk⟩ := h
  let p := fun v => l.getD v 0
  refine ⟨p, ?_, ?_, by rw [cutCost hw]; exact hk⟩
  · have inc : quotientArc i p ≤ (· < ·) := by
      rintro _ _ ⟨hne, a, hm, rfl, rfl⟩
      exact lt_of_le_of_ne (ha a hm) hne
    have step := Relation.TransGen.mono inc
    rw [Relation.transGen_eq_self (r := ((· < ·) : ℕ → ℕ → Prop))] at step
    exact fun b hcycle => (lt_irrefl b) (step b b hcycle)
  · intro b
    rw [blockWeight hw, ← hlen, Cslib.Complexity.Karp.EmitClique.map_getD_range l 0]
    by_cases hm : b ∈ l
    · exact hb b hm
    · have empty : (l.filter fun y => decide (y = b)) = [] := by
        rw [List.filter_eq_nil_iff]
        exact fun y hy he => hm (of_decide_eq_true he ▸ hy)
      simp [empty]

/-! ### Renumbering the blocks in topological order -/

private theorem complete (hw : WellFormed i) (hf : AcyclicPartitionFeasible i) :
    ∃ l, Valid i l ∧ ∀ b ∈ l, b < i.1 := by
  obtain ⟨p, hac, hb, hk⟩ := hf
  let S := (Finset.range i.1).image p
  let G : Digraph S := ⟨fun u v => quotientArc i p u.val v.val⟩
  have dag : G.IsAcyclic := fun u h => hac u.val
    (Relation.TransGen.lift (r := G.Adj) (p := quotientArc i p) Subtype.val
      (fun _ _ e => e) u u h)
  obtain ⟨σ, hσ⟩ := dag.exists_isTopologicalOrder
  let block (v : ℕ) (hv : v < i.1) : S :=
    ⟨p v, Finset.mem_image_of_mem p (Finset.mem_range.mpr hv)⟩
  let q (v : ℕ) := if h : v < i.1 then (σ (block v h)).val else 0
  let l := (List.range i.1).map q
  have get (v : ℕ) (h : v < i.1) : l.getD v 0 = q v := by
    rw [List.getD_eq_getElem _ _ (by simpa [l] using h)]
    simp [l]
  have same (u v : ℕ) (hu : u < i.1) (hv : v < i.1) : q u = q v ↔ p u = p v := by
    simp only [q, hu, hv, ↓reduceDIte, Fin.val_inj, σ.injective.eq_iff]
    exact Subtype.ext_iff
  refine ⟨l, ⟨by simp [l], ?_, ?_, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨hu, hv, -⟩ := hw.1.2.2.2.1 a ha
    rw [get _ hu, get _ hv]
    by_cases e : p a.1 = p a.2.1
    · exact ((same _ _ hu hv).mpr e).le
    · simp only [q, hu, hv, ↓reduceDIte]
      exact (Fin.lt_def.mp (hσ (u := block _ hu) (v := block _ hv)
        ⟨e, a, ha, rfl, rfl⟩)).le
  · intro b hm
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
    rw [← blockWeight hw q, Finset.filter_congr (q := fun u => p u = p v)
      (fun u hu => same u v (Finset.mem_range.mp hu) (List.mem_range.mp hv))]
    exact hb (p v)
  · rw [cutCost hw p] at hk
    refine le_trans (le_of_eq (congrArg List.length (List.filter_congr ?_))) hk
    intro a ha
    obtain ⟨hu, hv, -⟩ := hw.1.2.2.2.1 a ha
    simp only [get _ hu, get _ hv, ne_eq, same _ _ hu hv]
  · intro b hm
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
    have bound : Fintype.card S ≤ i.1 := by
      rw [Fintype.card_coe]
      exact Finset.card_image_le.trans (Finset.card_range _).le
    simp only [q, List.mem_range.mp hv, ↓reduceDIte]
    exact (Fin.isLt _).trans_le bound

/-! ### Polynomial-time operations on canonical encodings -/

private theorem polyDistinct : PolyRaw (fun l : List (ℕ × ℕ) => decide l.Nodup) := by
  simp_rw [← List.dedup_eq_self]
  exact PolyRaw.decide_eq (PolyRaw.dedup_comp PolyRaw.id) PolyRaw.id

private theorem polyNe : PolyRaw (fun z : ℕ × ℕ => decide (z.1 ≠ z.2)) := by
  refine (PolyRaw.natEq.ite (PolyRaw.const false) (PolyRaw.const true)).congr fun z => ?_
  simp

/-! ### Instance and certificate checks -/

private def well (i : AcyclicPartitionInstance) : Bool :=
  decide (i.2.1.length = i.1) && i.2.1.all (fun x => decide (x = 1)) &&
    decide (i.2.2.1.map fun a => (a.1, a.2.1)).Nodup &&
    i.2.2.1.all (fun a => decide (a.1 < i.1) && decide (a.2.1 < i.1) &&
      decide (a.1 ≠ a.2.1) && decide (a.2.2 = 1)) &&
    decide (0 < i.2.2.2.1) && decide (0 < i.2.2.2.2)

private theorem well_iff : well i = true ↔ WellFormed i := by
  simp only [well, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]
  constructor
  · rintro ⟨hl, hw, hd, ha, hb, hk⟩
    refine ⟨⟨hl, fun x hx => by rw [hw x hx]; decide, hd, ?_, hb, hk⟩, hw,
      fun a hm => (ha a hm).2.2.2⟩
    intro a hm
    obtain ⟨hu, hv, hn, he⟩ := ha a hm
    exact ⟨hu, hv, hn, by rw [he]; decide⟩
  · rintro ⟨⟨hl, -, hd, ha, hb, hk⟩, hw, he⟩
    refine ⟨hl, hw, hd, ?_, hb, hk⟩
    intro a hm
    obtain ⟨hu, hv, hn, -⟩ := ha a hm
    exact ⟨hu, hv, hn, he a hm⟩

private theorem polyWell : PolyRaw well := by
  have n : PolyRaw (fun i : AcyclicPartitionInstance => i.1) := PolyRaw.fst
  have w : PolyRaw (fun i : AcyclicPartitionInstance => i.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have t : PolyRaw (fun i : AcyclicPartitionInstance => i.2.2) := PolyRaw.snd.comp PolyRaw.snd
  have es := t.comp PolyRaw.fst
  have u := (PolyRaw.snd (α := AcyclicPartitionInstance) (β := Arc)).comp PolyRaw.fst
  have r := (PolyRaw.snd (α := AcyclicPartitionInstance) (β := Arc)).comp PolyRaw.snd
  have v := r.comp PolyRaw.fst
  have m := (PolyRaw.fst (β := Arc)).comp n
  have ends := es.listMap (f := fun _ a => (a.1, a.2.1)) (u.pair v)
  unfold well
  repeat' apply PolyRaw.boolOp Bool.and
  · exact ((w.comp PolyRaw.length).pair n).comp PolyRaw.natEq
  · apply PolyRaw.all_comp w
    exact (PolyRaw.snd.pair (PolyRaw.const 1)).comp PolyRaw.natEq
  · exact ends.comp polyDistinct
  · apply PolyRaw.all_comp es
    repeat' apply PolyRaw.boolOp Bool.and
    · exact (u.pair m).comp PolyRaw.natLt
    · exact (v.pair m).comp PolyRaw.natLt
    · exact (u.pair v).comp polyNe
    · exact ((r.comp PolyRaw.snd).pair (PolyRaw.const 1)).comp PolyRaw.natEq
  · exact ((PolyRaw.const 0).pair ((t.comp PolyRaw.snd).comp PolyRaw.fst)).comp PolyRaw.natLt
  · exact ((PolyRaw.const 0).pair ((t.comp PolyRaw.snd).comp PolyRaw.snd)).comp PolyRaw.natLt

private def check (z : Input) : Bool :=
  let i := z.1
  let l := z.2
  well i && decide (l.length = i.1) &&
    i.2.2.1.all (fun a => decide (l.getD a.1 0 ≤ l.getD a.2.1 0)) &&
    l.all (fun b => decide ((l.filter fun y => decide (y = b)).length ≤ i.2.2.2.1)) &&
    decide ((i.2.2.1.filter fun a => decide (l.getD a.1 0 ≠ l.getD a.2.1 0)).length ≤ i.2.2.2.2)

private theorem check_iff {l : List ℕ} : check (i, l) = true ↔ WellFormed i ∧ Valid i l := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc, well_iff,
    Valid]

private theorem polyCheck : PolyRaw check := by
  have i : PolyRaw (fun z : Input => z.1) := PolyRaw.fst
  have l : PolyRaw (fun z : Input => z.2) := PolyRaw.snd
  have t := (i.comp PolyRaw.snd).comp PolyRaw.snd
  have es := t.comp PolyRaw.fst
  have k := (t.comp PolyRaw.snd).comp PolyRaw.snd
  have b := (t.comp PolyRaw.snd).comp PolyRaw.fst
  have a := PolyRaw.snd (α := Input) (β := Arc)
  have ls := (PolyRaw.fst (β := Arc)).comp l
  have u := ls.getD_comp (a.comp PolyRaw.fst) 0
  have v := ls.getD_comp ((a.comp PolyRaw.snd).comp PolyRaw.fst) 0
  have cut := PolyRaw.filter_comp (p := fun z a => decide (z.2.getD a.1 0 ≠ z.2.getD a.2.1 0))
    es ((u.pair v).comp polyNe)
  have block := PolyRaw.filter_comp (p := fun z y => decide (y = z.2))
    ((PolyRaw.fst (β := ℕ)).comp l)
    ((PolyRaw.snd.pair (PolyRaw.fst.comp PolyRaw.snd)).comp PolyRaw.natEq)
  unfold check
  dsimp only
  iterate 4 apply PolyRaw.boolOp Bool.and
  · exact i.comp polyWell
  · exact ((l.comp PolyRaw.length).pair (i.comp PolyRaw.fst)).comp PolyRaw.natEq
  · apply PolyRaw.all_comp es
    exact (u.pair v).comp BinaryNatArith.natLe_raw
  · apply PolyRaw.all_comp l
    exact ((block.comp PolyRaw.length).pair (PolyRaw.fst.comp b)).comp BinaryNatArith.natLe_raw
  · exact ((cut.comp PolyRaw.length).pair k).comp BinaryNatArith.natLe_raw

/-! ### Decoding the two strings and bounding the witness -/

private def verify (z : List Bool × List Bool) : Bool :=
  (bitDecode (delimit z.1 ++ z.2)).elim false check

private theorem polyVerify : IsPolyTime verify := by
  have pack : PolyRaw (fun z : List Bool × List Bool => delimit z.1 ++ z.2) :=
    (PolyRaw.fst.comp (PolyRaw.of_bits polyDelimit)).append PolyRaw.snd
  have cn := polyCanonical_nat
  have cl := polyCanonical_list cn
  have cp := polyCanonical_prod cn cn
  have ca := polyCanonical_list (polyCanonical_prod cn cp)
  have hc : PolyCanonical Input := polyCanonical_prod
    (polyCanonical_prod cn (polyCanonical_prod cl (polyCanonical_prod ca cp))) cl
  have dn := polyDecodable_nat
  have dl := polyDecodable_list dn
  have dp := polyDecodable_prod dn dn
  have da := polyDecodable_list (polyDecodable_prod dn dp)
  have hd : PolyDecodable Input := polyDecodable_prod
    (polyDecodable_prod dn (polyDecodable_prod dl (polyDecodable_prod da dp))) dl
  exact pack.isPolyTime.comp (PolyRaw.decodeElim hc hd polyCheck false)

private theorem verify_iff (x w : List Bool) : verify (x, w) = true ↔
    ∃ (i : AcyclicPartitionInstance) (l : List ℕ), bitDecode x = some i ∧ bitDecode w = some l ∧
      WellFormed i ∧ Valid i l := by
  simp only [verify, bitDecode_prod (α := AcyclicPartitionInstance) (β := List ℕ),
    undelimit_delimit]
  cases hx : bitDecode (α := AcyclicPartitionInstance) x <;>
    cases hw : bitDecode (α := List ℕ) w <;> simp [check_iff]

/-- **ACYCLIC PARTITION with unit weights and costs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem acyclicPartitionUnitWeights_mem_NP :
    acyclicPartitionUnitWeightsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1), verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := AcyclicPartitionInstance) x with
  | none => simp [acyclicPartitionUnitWeightsDec, hx, verify_iff]
  | some i =>
    simp only [acyclicPartitionUnitWeightsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨l, hl, hsmall⟩ := complete hw hf
      have hn : i.1 ≤ x.length := hw.1.1.symm.le.trans (decoded_middle_list_length_le hx)
      refine ⟨bitEncode l, ?_, (verify_iff _ _).mpr ⟨i, l, hx, bitDecode_bitEncode l, hw, hl⟩⟩
      simpa using bounded_nat_list_encode_length_le l x.length (hl.1.le.trans hn)
        (fun b hm => (hsmall b hm).trans_le hn)
    · rintro ⟨w, -, h⟩
      obtain ⟨j, l, hj, -, hw, hl⟩ := (verify_iff x w).mp h
      obtain rfl := Option.some.inj (hj.symm.trans hx)
      exact ⟨hw, sound hw hl⟩

end MetaMathlibExt.Complexity.NPComplete.AcyclicPartitionUnitWeights
