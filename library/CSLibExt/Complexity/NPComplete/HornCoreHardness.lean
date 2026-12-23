/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.HornCoreDefs
import CSLibExt.Complexity.NPComplete.HornCoreMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup

/-!
# SAT reduces to HORN CORE

Source:
P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*, problem
MAXIMUM HORN CORE (decision version);
D. Kavvadias, C. H. Papadimitriou and M. Sideri, "On Horn envelopes and hypergraph
transversals", Algorithms and Computation (ISAAC 1993), Lecture Notes in Comput. Sci. 762,
Springer (1993), 399-405, doi:10.1007/3-540-57568-5_271;
G. Gogic, C. H. Papadimitriou and M. Sideri, "Incremental recompilation of knowledge",
J. Artificial Intelligence Res. 8 (1998), 23-37, doi:10.1613/jair.380, Theorem 1.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HornCore

open BitstringEncoding ComplexityTheory Cslib.Complexity Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open PolynomialEncoding FrameLoop StreamScan FrameMap
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)

private abbrev Bits := List Bool
private abbrev Columns := List (ℕ × ℕ)

/-! ### Vertex and edge coordinates -/

private def columns (n : ℕ) (es : Columns) : Columns :=
  (List.range n).map (fun i => (i, i)) ++ es

private def incident (i : ℕ) (e : ℕ × ℕ) := decide (i = e.1) || decide (i = e.2)

private def blank (c : Columns) := c.map fun _ => false

private def vertex {n : ℕ} (c : Columns) (u : Fin n) := c.map (incident u.val)

private def target (k n : ℕ) (c : Columns) : HornCoreInstance :=
  (c.length, blank c :: (List.finRange n).map (vertex c), k + 1)

variable {n k : ℕ} {es : Columns} {bits : Bits}

private theorem diagonal (u : Fin n) : (u.val, u.val) ∈ columns n es :=
  List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_range.mpr u.isLt, rfl⟩)

private theorem wellFormed (k n : ℕ) (es : Columns) : WellFormed (target k n (columns n es)) := by
  let c := columns n es
  have inj : Function.Injective (vertex (n := n) c) := by
    intro u v h
    have he := List.map_inj_left.mp h (u.val, u.val) (diagonal u)
    exact Fin.ext (by simpa [incident, eq_comm] using he)
  refine ⟨?_, List.nodup_cons.mpr ⟨?_, (List.nodup_finRange n).map inj⟩, Nat.succ_pos _⟩
  · simp [target, vertex, blank]
  · intro h
    obtain ⟨u, -, he⟩ := List.mem_map.mp h
    have := List.map_inj_left.mp he (u.val, u.val) (diagonal u)
    simp [incident] at this

private theorem shared_iff (hb : bits.length = (pairs n).length) {u v : Fin n} (hne : u ≠ v) :
    (∃ e ∈ columns n (edgesOfBits n bits), incident u e && incident v e) ↔
      (toGraph n bits).Adj u v := by
  have hne' : u.val ≠ v.val := fun h => hne (Fin.ext h)
  constructor
  · rintro ⟨⟨a, b⟩, he, h⟩
    simp only [Bool.and_eq_true, incident, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases List.mem_append.mp he with hd | he
    · obtain ⟨i, -, heq⟩ := List.mem_map.mp hd
      simp only [Prod.mk.injEq] at heq
      omega
    obtain ⟨hab, hb'⟩ := edge_increasing he
    have hadj := (mem_edges hb hab hb').mp he
    rcases (show u.val = a ∧ v.val = b ∨ v.val = a ∧ u.val = b by omega) with h | h
    · exact ⟨hne, by rw [h.1, h.2]; exact hadj⟩
    · exact SimpleGraph.Adj.symm (G := toGraph n bits)
        ⟨hne.symm, by rw [h.1, h.2]; exact hadj⟩
  · intro h
    rcases lt_or_gt_of_ne hne' with huv | hvu
    · exact ⟨_, List.mem_append_right _ ((mem_edges hb huv v.isLt).mpr h.2), by simp [incident]⟩
    · exact ⟨_, List.mem_append_right _ ((mem_edges hb hvu u.isLt).mpr h.symm.2),
        by simp [incident]⟩

-- A meet of different vertex rows loses all private coordinates.
private theorem meet_ne_vertex {u v : Fin n} (hne : u ≠ v) (w : Fin n) :
    let c := columns n es
    List.zipWith Bool.and (vertex c u) (vertex c v) ≠ vertex c w := by
  intro c h
  rw [vertex, vertex, List.zipWith_map, List.zipWith_self] at h
  have he := List.map_inj_left.mp h (w.val, w.val) (diagonal w)
  have hw : u.val = w.val ∧ v.val = w.val := by simpa [incident] using he
  exact hne (Fin.ext (hw.1.trans hw.2.symm))

private theorem meet_eq_blank_iff (hb : bits.length = (pairs n).length) {u v : Fin n}
    (hne : u ≠ v) :
    let c := columns n (edgesOfBits n bits)
    List.zipWith Bool.and (vertex c u) (vertex c v) = blank c ↔ ¬(toGraph n bits).Adj u v := by
  intro c
  rw [vertex, vertex, List.zipWith_map, List.zipWith_self, blank, List.map_inj_left,
    ← shared_iff hb hne]
  simp only [c, not_exists, not_and, Bool.not_eq_true]

private def selected (c : Columns) (s : Finset (Fin n)) :=
  blank c :: ((List.finRange n).filter fun i => i ∈ s).map (vertex c)

private theorem selected_mem {c : Columns} {s : Finset (Fin n)} {x : Bits} :
    x ∈ selected c s ↔ x = blank c ∨ ∃ u ∈ s, vertex c u = x := by
  simp [selected]

private theorem selected_length (c : Columns) (s : Finset (Fin n)) :
    (selected c s).length = s.card + 1 := by
  let vs := (List.finRange n).filter fun i => i ∈ s
  have he : vs.toFinset = s := by ext; simp [vs]
  change (blank c :: vs.map (vertex c)).length = _
  rw [List.length_cons, List.length_map, ← List.toFinset_card_of_nodup
    ((List.nodup_finRange n).filter _), he]

private theorem feasible_iff (hb : bits.length = (pairs n).length) :
    HornCoreFeasible (target k n (columns n (edgesOfBits n bits))) ↔
      ∃ s, (toGraph n bits).IsNIndepSet k s := by
  let c := columns n (edgesOfBits n bits)
  have wf := wellFormed k n (edgesOfBits n bits)
  constructor
  · rintro ⟨T, hT, hmodel, hsize⟩
    have closed := (exists_isHornModelSet_iff (fun x hx => wf.1 x (hT.subset hx))).mp hmodel
    let s := Finset.univ.filter fun u : Fin n => vertex c u ∈ T
    have mem (u : Fin n) : u ∈ s ↔ vertex c u ∈ T := by simp [s]
    have hsub : T ⊆ selected c s := by
      intro x hx
      apply selected_mem.mpr
      rcases List.mem_cons.mp (hT.subset hx) with h | h
      · exact .inl h
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp h
      exact .inr ⟨u, (mem u).mpr hx, rfl⟩
    have hle := (wf.2.1.sublist hT).length_le_of_subset hsub
    rw [selected_length] at hle
    obtain ⟨r, hrs, hr⟩ := Finset.exists_subset_card_eq (Nat.le_of_succ_le_succ (hsize.trans hle))
    refine ⟨r, ?_, hr⟩
    intro u hu v hv hne
    have ht := closed _ ((mem u).mp (hrs hu)) _ ((mem v).mp (hrs hv))
    rcases selected_mem.mp (hsub ht) with he | ⟨w, -, he⟩
    · exact (meet_eq_blank_iff hb hne).mp he
    · exact (meet_ne_vertex hne w he.symm).elim
  · rintro ⟨s, hind, hcard⟩
    have hsub : (selected c s).Sublist (target k n c).2.1 :=
      (List.filter_sublist.map _).cons_cons _
    refine ⟨selected c s, hsub, ?_, by rw [selected_length, hcard]; exact le_rfl⟩
    apply (exists_isHornModelSet_iff fun x hx => wf.1 x (hsub.subset hx)).mpr
    intro x hx y hy
    have hz : blank c ∈ selected c s := .head _
    rcases selected_mem.mp hx with rfl | ⟨u, hu, rfl⟩ <;>
      rcases selected_mem.mp hy with rfl | ⟨v, hv, rfl⟩
    · simpa [List.zipWith_self] using hz
    · simpa only [blank, vertex, List.zipWith_map, List.zipWith_self, Bool.false_and] using hz
    · simpa only [blank, vertex, List.zipWith_map, List.zipWith_self, Bool.and_false] using hz
    · by_cases he : u = v
      · subst v
        simpa [List.zipWith_self] using hx
      rw [(meet_eq_blank_iff hb he).mpr (hind hu hv he)]
      exact hz

/-! ### Encoding the incidence table -/

private def cell (i : ℕ) (p : Bits) : Bool :=
  decide (i = Computability.decodeNat (firstFrame p)) ||
  decide (i = Computability.decodeNat (afterFrame p))

private def writeRow (c : Bits) (i : ℕ) : Bits :=
  (List.range (frameMarks c).length).map fun j => cell i (frameAt (bitEncode j) c)

private def emit (r : Bits) := delimit (bitEncode r)

private def writeTable (k n : ℕ) (c : Bits) : Bits :=
  let d := (frameMarks c).length
  let rows := emit (List.replicate d false) ++
    (List.range n).flatMap fun i => emit (writeRow c i)
  delimit (bitEncode d) ++ (delimit rows ++ bitEncode (k + 1))

private theorem marks_length (c : Columns) : (frameMarks (bitEncode c)).length = c.length := by
  change (frameMarks ((c.map bitEncode).map delimit).flatten).length = _
  rw [frameMarks_frames, List.length_replicate, List.length_map]

private theorem writeRow_eq (c : Columns) (i : ℕ) :
    writeRow (bitEncode c) i = c.map (incident i) := by
  rw [writeRow, marks_length]
  apply List.ext_getElem (by simp)
  intro j _ hj
  have hj' : j < c.length := by simpa using hj
  have hp : frameAt (bitEncode j) (bitEncode c) = bitEncode c[j] := by
    have hc : undelimitBlocks (bitEncode c) = some (c.map bitEncode) :=
      undelimitBlocks_flatten_delimit _
    simp only [frameAt, hc, BinaryNatEncoding.bitEncode_nat, Computability.decode_encodeNat,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj',
      Option.map_some, Option.getD_some]
  rw [List.getElem_map, List.getElem_range, hp, List.getElem_map]
  have he : bitEncode c[j] = delimit (bitEncode c[j].1) ++ bitEncode c[j].2 := rfl
  simp only [cell, he, firstFrame_delimit, afterFrame_delimit, BinaryNatEncoding.bitEncode_nat,
    Computability.decode_encodeNat, incident]

private theorem writeTable_eq (k n : ℕ) (c : Columns) :
    writeTable k n (bitEncode c) = bitEncode (target k n c) := by
  have vr : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp
  have rows : (List.finRange n).map (vertex c) = (List.range n).map (writeRow (bitEncode c)) := by
    rw [← vr, List.map_map]
    simp only [Function.comp_def, writeRow_eq]
    rfl
  change writeTable k n (bitEncode c) = delimit (bitEncode c.length) ++
    (delimit (bitEncode (blank c :: (List.finRange n).map (vertex c))) ++ bitEncode (k + 1))
  rw [writeTable, marks_length, rows, DenseSAT.Converter.bitEncode_eq_flatMap (_ :: _),
    List.flatMap_cons, List.flatMap_map, blank, List.map_const']
  rfl

private theorem polyRow {c : Bits → Bits} {i : Bits → ℕ} (hc : IsPolyTime c) (hi : PolyCount i) :
    IsPolyTime fun x => writeRow (c x) (i x) := by
  have hm : IsPolyTime frameMarks := polyScan _ _ _
  simp only [writeRow, List.map_eq_flatMap]
  apply polyFlatMapRange (PolyCount.length (hc.comp hm))
  have hp := polyFrameAt (PolyCount.length polyFirstFrame).binary (polyAfterFrame.comp hc)
  have hu := polyAfterFrame.comp hi.binary
  have h := IsPolyTime.combine Bool.or (polyNatEq hu (hp.comp polyFirstFrame))
    (polyNatEq hu (hp.comp polyAfterFrame))
  simpa only [Function.comp_def, BinaryNatEncoding.bitEncode_nat, Computability.decode_encodeNat,
    cell] using! polyBit h

private theorem polyTable {k n : Bits → ℕ} {c : Bits → Bits}
    (hk : PolyCount k) (hn : PolyCount n) (hc : IsPolyTime c) :
    IsPolyTime fun x => writeTable (k x) (n x) (c x) := by
  have hm : IsPolyTime frameMarks := polyScan _ _ _
  have hd := PolyCount.length (hc.comp hm)
  have out {r : Bits → Bits} (hr : IsPolyTime r) : IsPolyTime fun x => emit (r x) :=
    (hr.comp polyEncode).comp polyDelimit
  have rows := polyFlatMapRange (f := fun x i => emit (writeRow (c x) i)) hn
    (out (polyRow (polyAfterFrame.comp hc) (PolyCount.length polyFirstFrame)))
  exact polyPack hd.binary (polyPack (polyAppend (out hd) rows) (hk.add (PolyCount.const 1)).binary)

/-! ### Reading Karp graph instances -/

-- Skip either zero or one unary field, then copy the next field up to its separator.
private def fieldStep : Option Bool → Bool → Option Bool × Bits
  | some true, b => (some b, [])
  | some false, true => (some false, [true])
  | _, _ => (none, [])

private def countField (skip : Bool) (x : Bits) :=
  (scan fieldStep (fun _ => []) (some skip) x).length

private theorem countField_eq (k n : ℕ) (b : Bits) :
    countField false (encodeKG k n b) = k ∧ countField true (encodeKG k n b) = n := by
  have done (r : Bits) : scan fieldStep (fun _ => []) none r = [] := by
    induction r <;> simp [scan, fieldStep, *]
  have copy (j : ℕ) (r : Bits) :
      scan fieldStep (fun _ => []) (some false) (List.replicate j true ++ false :: r) =
        List.replicate j true := by
    induction j <;> simp [List.replicate_succ, scan, fieldStep, *]
  have skip (j : ℕ) (r : Bits) :
      scan fieldStep (fun _ => []) (some true) (List.replicate j true ++ false :: r) =
        scan fieldStep (fun _ => []) (some false) r := by
    induction j <;> simp [List.replicate_succ, scan, fieldStep, *]
  simp only [countField, encodeKG, copy, skip, List.length_replicate, and_self]

private def writeColumns (n : ℕ) (edges : Bits) :=
  ((List.range n).flatMap fun i => delimit (delimit (bitEncode i) ++ bitEncode i)) ++ edges

private theorem writeColumns_eq (n : ℕ) (es : Columns) :
    writeColumns n (bitEncode es) = bitEncode (columns n es) := by
  simp only [columns, DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_append,
    List.flatMap_map, writeColumns]
  rfl

private def convert (x y : Bits) : Bits :=
  let n := countField true x
  if y.isEmpty then [] else writeTable (countField false x) n
    (writeColumns n (firstFrame (afterFrame y)))

private def reduce (x : Bits) := convert x (cliqueToDensest x)

private theorem polyReduce : IsPolyTime reduce := by
  have hy := Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction.isPolyTime_cliqueToDensest
  have count (b : Bool) : PolyCount (countField b) :=
    PolyCount.length (polyScan fieldStep (fun _ => []) (some b))
  have hj := (PolyCount.length polyFirstFrame).binary
  have diag := polyFlatMapRange (f := fun _ i => delimit (delimit (bitEncode i) ++ bitEncode i))
    (count true) ((polyPack hj hj).comp polyDelimit)
  have hc := polyAppend diag ((hy.comp polyAfterFrame).comp polyFirstFrame)
  exact polyIte (hy.comp polyIsEmpty) (polyConst []) (polyTable (count false) (count true) hc)

private theorem correct (x : Bits) : indSetDec x = hornCoreDec (reduce x) := by
  have reject : hornCoreDec [] = false := rfl
  unfold indSetDec reduce cliqueToDensest
  cases hx : decodeKG x with
  | none => rw [kgDec_of_decodeKG_eq_none hx]; rfl
  | some t =>
    obtain ⟨k, n, b⟩ := t
    rw [decodeKG_eq_some_iff] at hx
    subst x
    apply Bool.eq_iff_iff.mpr
    rw [kgDec_encodeKG_eq_true]
    by_cases hb : b.length = (pairs n).length
    · have fields (es : Columns) : bitEncode (n, es, k, k.choose 2) =
          delimit (bitEncode n) ++ (delimit (bitEncode es) ++ bitEncode (k, k.choose 2)) := rfl
      have ne : (delimit (bitEncode n)).isEmpty = false := by cases bitEncode n <;> rfl
      obtain ⟨hk, hn⟩ := countField_eq k n b
      simp only [hb, true_and, ite_true, convert, fields,
        List.isEmpty_append, ne, Bool.false_and, Bool.false_eq_true, ite_false, hk, hn,
        firstFrame_delimit, afterFrame_delimit, writeColumns_eq, writeTable_eq, hornCoreDec,
        bitDecode_bitEncode, decide_eq_true_eq, wellFormed]
      exact (feasible_iff hb).symm
    · simp [hb, convert, reject]

/-- **SAT reduces to HORN CORE.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Crescenzi and Kann, MAXIMUM HORN CORE; Kavvadias,
Papadimitriou and Sideri (1993); Gogic, Papadimitriou and Sideri (1998), Theorem 1. -/
public theorem satDec_polyManyOneRed_hornCore :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec hornCoreDec :=
  (satDec_polyManyOneRed_cliqueDec.trans cliqueDec_polyManyOneRed_indSetDec).trans
    ⟨reduce, polyReduce, correct⟩

end MetaMathlibExt.Complexity.NPComplete.HornCore
