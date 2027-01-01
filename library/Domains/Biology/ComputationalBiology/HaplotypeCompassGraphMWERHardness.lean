/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMWERDefs
import CSLibExt.Complexity.NPComplete.SimpleMaxCutDegreeThreeHardness
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith

/-!
# SAT reduces to minimum weighted edge removal on compass graphs
-/

namespace WantedExt.Biology.ComputationalBiology.HaplotypeCompassGraphWanted

open Domains.Biology.ComputationalBiology.HaplotypeCompassGraph
open MetaMathlibExt BitstringEncoding Complexity.NPComplete
open MinimumErrorCorrection (MinimumErrorCorrectionInstance)
open MaxCut (MaxCutInstance MaxCutFeasible)
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.Karp
open SimpleGraph Finset

private abbrev Edges := List (ℕ × ℕ)

private def ends (E : Edges) := E.map Prod.fst ++ E.map Prod.snd

-- Vertex labels are binary. Index columns by ranks among endpoint occurrences, not by
-- every vertex below the input bound. The spare column also makes `col` total for empty E.
private def rankIn (V : List ℕ) (x : ℕ) := (V.filter fun y => decide (y < x)).length

private def width (E : Edges) := (ends E).length + 1

private def col (E : Edges) (x : ℕ) : Fin (width E) :=
  ⟨rankIn (ends E) x, Nat.lt_succ_of_le (List.length_filter_le _ _)⟩

private def link (E : Edges) (e : ℕ × ℕ) := s(col E e.1, col E e.2)

private def fragment (E : Edges) (e : ℕ × ℕ) :=
  (List.range (width E)).map fun k =>
    if k = rankIn (ends E) e.1 then 0 else if k = rankIn (ends E) e.2 then 1 else 2

private def inst (E : Edges) (K : ℕ) : MinimumErrorCorrectionInstance :=
  (width E, E.map (fragment E), E.length - K)

private abbrev mat (E : Edges) : Fin (E.map (fragment E)).length → Fin (width E) → Option Bool :=
  matrixOf (inst E 0)

private def convertCut (i : MaxCutInstance) : MinimumErrorCorrectionInstance :=
  if i.2.1.length < i.2.2 then (1, [[]], 0) else inst i.2.1 i.2.2

open PolyRaw in
private theorem polyEnds : PolyRaw ends := by
  have hl : PolyRaw (fun E : Edges => E.map Prod.fst) :=
    listMap (f := fun _ (e : ℕ × ℕ) => e.1) PolyRaw.id (comp snd fst)
  have hr : PolyRaw (fun E : Edges => E.map Prod.snd) :=
    listMap (f := fun _ (e : ℕ × ℕ) => e.2) PolyRaw.id (comp snd snd)
  exact hl.append hr

open PolyRaw in
private theorem polyRank : PolyRaw (fun p : List ℕ × ℕ => rankIn p.1 p.2) := by
  have h : PolyRaw (fun p : List ℕ × ℕ =>
      p.1.flatMap fun y => if decide (y < p.2) then [y] else []) :=
    listFlatMap (f := fun p y => if decide (y < p.2) then [y] else []) fst
      (PolyRaw.ite ((snd.pair (fst.comp snd)).comp natLt) snd.singleton nil)
  refine (h.comp PolyRaw.length).congr ?_
  rintro ⟨V, x⟩
  unfold rankIn
  dsimp only
  apply congrArg List.length
  induction V with
  | nil => rfl
  | cons y V ih =>
    rw [List.flatMap_cons, ih]
    by_cases hlt : y < x <;> simp [hlt]

open PolyRaw in
private theorem polyRows : PolyRaw (fun E : Edges => E.map (fragment E)) := by
  have hRange : PolyRaw (fun p : Edges × (ℕ × ℕ) => List.range (width p.1)) :=
    ((PolyRaw.const 0).cons (fst.comp polyEnds)).comp rangeLength
  have hV : PolyRaw (fun p : (Edges × (ℕ × ℕ)) × ℕ => ends p.1.1) :=
    (fst.comp fst).comp polyEnds
  have hU : PolyRaw (fun p : (Edges × (ℕ × ℕ)) × ℕ => rankIn (ends p.1.1) p.1.2.1) :=
    (hV.pair ((fst.comp snd).comp fst)).comp polyRank
  have hW : PolyRaw (fun p : (Edges × (ℕ × ℕ)) × ℕ => rankIn (ends p.1.1) p.1.2.2) :=
    (hV.pair ((fst.comp snd).comp snd)).comp polyRank
  refine listMap (f := fragment) PolyRaw.id ?_
  refine listMap (f := fun p k => if k = rankIn (ends p.1) p.2.1 then 0
    else if k = rankIn (ends p.1) p.2.2 then 1 else 2) hRange ?_
  exact (PolyRaw.ite ((snd.pair hU).comp natEq) (PolyRaw.const 0)
    (PolyRaw.ite ((snd.pair hW).comp natEq) (PolyRaw.const 1) (PolyRaw.const 2))).congr
      fun p => by simp

open PolyRaw in
private theorem polyConvertCut : PolyRaw convertCut := by
  have hE : PolyRaw (fun i : MaxCutInstance => i.2.1) := snd.comp fst
  have hK : PolyRaw (fun i : MaxCutInstance => i.2.2) := snd.comp snd
  have hPair := (hE.comp PolyRaw.length).pair hK
  have hw := ((hE.comp polyEnds).comp PolyRaw.length).comp succ
  have hi : PolyRaw (fun i : MaxCutInstance => inst i.2.1 i.2.2) :=
    hw.pair ((hE.comp polyRows).pair (hPair.comp BinaryNatArith.natSub_raw))
  exact (PolyRaw.ite (hPair.comp natLt) (PolyRaw.const (1, [[]], 0)) hi).congr
    fun i => by simp [convertCut]

variable {n K : ℕ} {E : Edges}

private theorem rank_lt {V : List ℕ} {a b : ℕ} (ha : a ∈ V) (hab : a < b) :
    rankIn V a < rankIn V b := by
  have h := List.countP_lt_length_iff (l := V.filter fun y => decide (y < b))
    (p := fun y => decide (y < a)) |>.mpr ⟨a, by simp [ha, hab], by simp⟩
  rw [List.countP_eq_length_filter, List.filter_filter] at h
  have heq : (fun y => decide (y < a) && decide (y < b)) = fun y => decide (y < a) := by
    funext y
    by_cases hy : y < a
    · simp [hy, hy.trans hab]
    · simp [hy]
  rw [heq] at h
  exact h

private theorem col_inj {a b : ℕ} (ha : a ∈ ends E) (hb : b ∈ ends E)
    (h : col E a = col E b) : a = b := by
  have he : rankIn (ends E) a = rankIn (ends E) b := congrArg Fin.val h
  exact (lt_trichotomy a b).elim (fun hl => absurd he (rank_lt ha hl).ne)
    fun heq => heq.resolve_right fun hl => (rank_lt hb hl).ne he.symm

private theorem endpoints {e : ℕ × ℕ} (he : e ∈ E) : e.1 ∈ ends E ∧ e.2 ∈ ends E :=
  ⟨List.mem_append_left _ (List.mem_map_of_mem he),
    List.mem_append_right _ (List.mem_map_of_mem he)⟩

private theorem cols_ne (hw : MaxCut.WellFormed (n, E, K)) {e : ℕ × ℕ} (he : e ∈ E) :
    col E e.1 ≠ col E e.2 :=
  fun h => (hw.2 e he).2.2.1 (col_inj (endpoints he).1 (endpoints he).2 h)

private theorem link_inj (hw : MaxCut.WellFormed (n, E, K)) :
    Set.InjOn (link E) (↑E.toFinset : Set (ℕ × ℕ)) := by
  intro e he f hf h
  have he' := List.mem_toFinset.mp he
  have hf' := List.mem_toFinset.mp hf
  obtain ⟨hu, hv⟩ := endpoints he'
  obtain ⟨hx, hy⟩ := endpoints hf'
  rcases Sym2.eq_iff.mp h with h' | h'
  · exact Prod.ext (col_inj hu hx h'.1) (col_inj hv hy h'.2)
  · have heq : (e.2, e.1) = f := Prod.ext (col_inj hv hx h'.2) (col_inj hu hy h'.1)
    exact absurd (heq.symm ▸ hf' : (e.2, e.1) ∈ E) (hw.2 e he').2.2.2

private theorem wellFormed_inst (E : Edges) (K : ℕ) :
    MinimumErrorCorrection.WellFormed (inst E K) := by
  intro r hr
  obtain ⟨e, -, rfl⟩ := List.mem_map.mp hr
  refine ⟨by simp [inst, fragment], fun x hx => ?_⟩
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx
  split_ifs <;> decide

private abbrev Row (E : Edges) := Fin (E.map (fragment E)).length

private def rowEdge (E : Edges) (r : Row E) := E.get ⟨r.val, by simpa using r.isLt⟩

private theorem row_mem (r : Row E) : rowEdge E r ∈ E := List.get_mem _ _

private theorem row_exists {e : ℕ × ℕ} (he : e ∈ E) : ∃ r : Row E, rowEdge E r = e := by
  obtain ⟨i, hi⟩ := List.get_of_mem he
  exact ⟨⟨i.val, by simp⟩, hi⟩

private theorem entry_eq (r : Row E) (k : Fin (width E)) :
    mat E r k = if k = col E (rowEdge E r).1 then some false
      else if k = col E (rowEdge E r).2 then some true else none := by
  change entryOfCode (((E.map (fragment E)).get r).getD k 2) = _
  rw [List.get_eq_getElem, List.getElem_map]
  change entryOfCode ((fragment E (rowEdge E r)).getD k 2) = _
  unfold fragment
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
  simp only [Fin.ext_iff, col]
  split_ifs <;> rfl

private theorem covered (r : Row E) (k : Fin (width E)) :
    mat E r k ≠ none ↔ k ∈ link E (rowEdge E r) := by
  rw [entry_eq, link, Sym2.mem_iff]
  split_ifs <;> simp_all

private theorem mem_compass (hw : MaxCut.WellFormed (n, E, K)) (d : Sym2 (Fin (width E))) :
    d ∈ (compassGraph (mat E)).edgeSet ↔ ∃ e ∈ E, link E e = d := by
  constructor
  · refine Sym2.ind (fun k l h => ?_) d
    obtain ⟨hne, r, hk, hl⟩ := (mem_edgeSet _).mp h
    exact ⟨_, row_mem r, (Sym2.mem_and_mem_iff hne).mp
      ⟨(covered r k).mp hk, (covered r l).mp hl⟩⟩
  · rintro ⟨e, he, rfl⟩
    obtain ⟨r, rfl⟩ := row_exists he
    exact ⟨cols_ne hw he, r, (covered r _).mpr (Sym2.mem_mk_left _ _),
      (covered r _).mpr (Sym2.mem_mk_right _ _)⟩

private theorem weight_link (hw : MaxCut.WellFormed (n, E, K)) {e : ℕ × ℕ} (he : e ∈ E) :
    edgeWeight (mat E) (link E e) = -1 := by
  have hne := cols_ne hw he
  obtain ⟨r, hr⟩ := row_exists he
  have unique (s : Row E) (a b : Bool) :
      mat E s (col E e.1) = some a ∧ mat E s (col E e.2) = some b ↔
        s = r ∧ a = false ∧ b = true := by
    constructor
    · rintro ⟨ha, hb⟩
      have hl : link E (rowEdge E s) = link E e := (Sym2.mem_and_mem_iff hne).mp
        ⟨(covered s _).mp (by simp [ha]), (covered s _).mp (by simp [hb])⟩
      have hs : rowEdge E s = rowEdge E r := (link_inj hw (List.mem_toFinset.mpr (row_mem s))
        (List.mem_toFinset.mpr he) hl).trans hr.symm
      have hi := congrArg Fin.val (hw.1.get_inj_iff.mp hs)
      have heq : s = r := Fin.ext hi
      subst s
      exact ⟨rfl, by simpa [entry_eq, hr] using ha,
        by simpa [entry_eq, hr, hne.symm] using hb⟩
    · rintro ⟨rfl, rfl, rfl⟩
      simp [entry_eq, hr, hne.symm]
  have count (a b : Bool) : pairCount (mat E) (col E e.1) (col E e.2) a b =
      if a = false ∧ b = true then 1 else 0 := by
    unfold pairCount
    split_ifs with h
    · refine card_eq_one.mpr ⟨r, ?_⟩
      ext i
      rw [mem_filter, mem_singleton]
      exact ⟨fun hi => ((unique i a b).mp hi.2).1,
        fun hi => ⟨mem_univ _, (unique i a b).mpr ⟨hi, h⟩⟩⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      exact fun i _ hi => h ((unique i a b).mp hi).2
  change weight (mat E) (col E e.1) (col E e.2) = -1
  simp [weight, count]

private theorem cut_iff (hw : MaxCut.WellFormed (n, E, K)) :
    MaxCutFeasible (n, E, K) ↔ ∃ p : Fin (width E) → Bool,
      ∃ C : Edges, C.Sublist E ∧ K ≤ C.length ∧ ∀ e ∈ C, p (col E e.1) ≠ p (col E e.2) := by
  classical
  constructor
  · rintro ⟨S, -, C, hC, hK, hc⟩
    let p := fun k => decide (∃ x ∈ ends E, col E x = k ∧ x ∈ S)
    have hp (a : ℕ) (ha : a ∈ ends E) : p (col E a) = true ↔ a ∈ S := by
      simp only [p, decide_eq_true_eq]
      exact ⟨fun ⟨x, hx, h, hs⟩ => col_inj hx ha h ▸ hs, fun h => ⟨a, ha, rfl, h⟩⟩
    refine ⟨p, C, hC, hK, fun e he heq => ?_⟩
    obtain ⟨hu, hv⟩ := endpoints (hC.subset he)
    have hiff := hp e.1 hu
    rw [heq, hp _ hv] at hiff
    rcases hc e he with h | h
    · exact h.2 (hiff.mpr h.1)
    · exact h.1 (hiff.mp h.2)
  · rintro ⟨p, C, hC, hK, hc⟩
    refine ⟨(range n).filter (fun a => p (col E a)), fun _ h => mem_range.mp (mem_filter.mp h).1,
      C, hC, hK, fun e he => ?_⟩
    obtain ⟨hu, hv, -⟩ := hw.2 e (hC.subset he)
    have hne := hc e he
    simp only [mem_filter, mem_range, hu, hv, true_and]
    revert hne
    cases p (col E e.1) <;> cases p (col E e.2) <;> simp

private theorem compass_weight (hw : MaxCut.WellFormed (n, E, K))
    {d : Sym2 (Fin (width E))} (hd : d ∈ (compassGraph (mat E)).edgeSet) :
    edgeWeight (mat E) d = -1 := by
  obtain ⟨e, he, rfl⟩ := (mem_compass hw d).mp hd
  exact weight_link hw he

private theorem removal_cost (hw : MaxCut.WellFormed (n, E, K))
    {R : Finset (Sym2 (Fin (width E)))} (hr : (↑R : Set _) ⊆ (compassGraph (mat E)).edgeSet) :
    ∑ d ∈ R, |edgeWeight (mat E) d| = (R.card : ℤ) := by
  calc
    _ = ∑ _d ∈ R, (1 : ℤ) := sum_congr rfl fun d hd => by simp [compass_weight hw (hr hd)]
    _ = _ := by simp

private theorem consistent_iff (hw : MaxCut.WellFormed (n, E, K))
    (R : Finset (Sym2 (Fin (width E)))) :
    (∀ u (c : ((compassGraph (mat E)).deleteEdges ↑R).Walk u u), c.IsCycle →
      ¬ IsConflicting (mat E) c) ↔
    ∃ p : Fin (width E) → Bool, ∀ e ∈ E, link E e ∉ R → p (col E e.1) ≠ p (col E e.2) := by
  let H := (compassGraph (mat E)).deleteEdges ↑R
  have hw' {k l} (h : H.Adj k l) : weight (mat E) k l = -1 :=
    compass_weight hw ((mem_edgeSet _).mpr (deleteEdges_adj.mp h).1)
  have hn : ∀ ⦃k l⦄, H.Adj k l → weight (mat E) k l ≠ 0 := by
    intro k l h
    rw [hw' h]
    decide
  rw [forall_not_isConflicting_iff_exists_phasing _ hn]
  refine exists_congr fun p => ?_
  have agree {k l} (h : H.Adj k l) :
      majorityPhase (mat E) k l = some (p k == p l) ↔ p k ≠ p l := by
    rw [majorityPhase, hw' h]
    cases p k <;> cases p l <;> decide
  constructor
  · intro hp e he out
    have ha : H.Adj (col E e.1) (col E e.2) := deleteEdges_adj.mpr
      ⟨(mem_edgeSet _).mp ((mem_compass hw _).mpr ⟨e, he, rfl⟩), out⟩
    exact (agree ha).mp (hp ha)
  · intro hp k l h
    apply (agree h).mpr
    obtain ⟨ha, out⟩ := deleteEdges_adj.mp h
    obtain ⟨e, he, heq⟩ := (mem_compass hw _).mp ((mem_edgeSet _).mpr ha)
    have hne := hp e he (by rw [heq]; exact out)
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne
    · exact hne.symm

private theorem complement_card (hw : MaxCut.WellFormed (n, E, K)) {C : Edges}
    (hC : C.Sublist E) : (E.toFinset \ C.toFinset).card = E.length - C.length := by
  have hs : C.toFinset ⊆ E.toFinset := fun _ h =>
    List.mem_toFinset.mpr (hC.subset (List.mem_toFinset.mp h))
  rw [card_sdiff_of_subset hs, List.toFinset_card_of_nodup hw.1,
    List.toFinset_card_of_nodup (hC.nodup hw.1)]

private theorem feasible_iff (hw : MaxCut.WellFormed (n, E, K)) (hk : K ≤ E.length) :
    MaxCutFeasible (n, E, K) ↔ IsMWERFeasible (mat E) (E.length - K) := by
  rw [cut_iff hw]
  constructor
  · rintro ⟨p, C, hC, hK, hc⟩
    let R := (E.toFinset \ C.toFinset).image (link E)
    have hr : (↑R : Set _) ⊆ (compassGraph (mat E)).edgeSet := by
      intro d hd
      obtain ⟨e, he, rfl⟩ := mem_image.mp hd
      exact (mem_compass hw _).mpr ⟨e, List.mem_toFinset.mp (mem_sdiff.mp he).1, rfl⟩
    refine ⟨R, hr, ?_, (consistent_iff hw R).mpr ⟨p, fun e he out => hc e ?_⟩⟩
    · rw [removal_cost hw hr, Int.ofNat_le]
      exact card_image_le.trans ((complement_card hw hC).le.trans (Nat.sub_le_sub_left hK _))
    · by_contra h
      exact out (mem_image_of_mem _ (mem_sdiff.mpr
        ⟨List.mem_toFinset.mpr he, fun h' => h (List.mem_toFinset.mp h')⟩))
  · rintro ⟨R, hr, hcost, hcycles⟩
    rw [removal_cost hw hr, Int.ofNat_le] at hcost
    obtain ⟨p, hp⟩ := (consistent_iff hw R).mp hcycles
    let C := E.filter fun e => decide (link E e ∉ R)
    have hC : C.Sublist E := List.filter_sublist
    refine ⟨p, C, hC, ?_, fun e he => ?_⟩
    · have hle : (E.toFinset \ C.toFinset).card ≤ R.card := by
        refine card_le_card_of_injOn (link E) ?_ ((link_inj hw).mono ?_)
        · intro e he
          obtain ⟨heE, heC⟩ := mem_sdiff.mp he
          by_contra h
          exact heC (List.mem_toFinset.mpr (List.mem_filter.mpr
            ⟨List.mem_toFinset.mp heE, decide_eq_true h⟩))
        · exact fun _ he => (mem_sdiff.mp he).1
      rw [complement_card hw hC] at hle
      omega
    · obtain ⟨heE, hn⟩ := List.mem_filter.mp he
      exact hp e heE (of_decide_eq_true hn)

open SimpleMaxCutDegreeThree in
private theorem convertCut_correct (i : MaxCutInstance)
    (hi : SimpleMaxCutDegreeThree.WellFormed i) :
    simpleMaxCutDegreeThreeDec (bitEncode i) = mwerDec (bitEncode (convertCut i)) := by
  rcases i with ⟨n, E, K⟩
  rw [Bool.eq_iff_iff]
  simp only [simpleMaxCutDegreeThreeDec, mwerDec, bitDecode_bitEncode, decide_eq_true_eq]
  rw [and_iff_right hi, SimpleMaxCutDegreeThreeFeasible]
  by_cases hk : E.length < K
  · have no : ¬ MaxCutFeasible (n, E, K) := by
      rintro ⟨_, _, _, hsub, hlen, -⟩
      exact hk.not_ge (hlen.trans hsub.length_le)
    simp [convertCut, hk, no, MinimumErrorCorrection.WellFormed]
  · have heq : convertCut (n, E, K) = inst E K := by simp [convertCut, hk]
    rw [heq, and_iff_right (wellFormed_inst E K)]
    exact feasible_iff hi.1 (le_of_not_gt hk)

open SimpleMaxCutDegreeThree SimpleMaxCutDegreeThree.Internal in
private theorem col_correct (n : ℕ) (es : Edges) (hn : 0 < n)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = mwerDec (bitEncode (convertCut (targetInstance n es))) :=
  (target_correct hn hb).trans (convertCut_correct _ (wellFormed_target hn hb))

open SimpleMaxCutDegreeThree in
/-- **SAT reduces to MWER.** The reduction is polynomial-time and preserves the decision on every
bitstring.

Source: D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent
shared tracts, Bioinformatics 29 (2013), i352–i360, Section 3.1, Theorem 2 (reduction from
removing the fewest edges of a graph to make it bipartite). -/
public theorem satDec_polyManyOneRed_mwer :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec mwerDec := by
  obtain ⟨F, hF, henc⟩ := polyConvertCut
  refine ⟨F ∘ convF ∘ reduceCol, (isPolyTime_reduceCol.comp polyConvF).comp hF, fun x => ?_⟩
  rw [satDec_eq_col3Dec_reduceCol]
  simp only [Function.comp_apply, reduceCol]
  cases h : Cslib.CookLevin.decodeCNF x with
  | none =>
    simp only [noCol, convF_encodeE, henc]
    exact col_correct _ _ (by decide) (by decide)
  | some φ =>
    simp only [toCol, convF_encodeE, henc]
    have hg := colGood_colSt φ
    exact col_correct _ _ (by have := hg.three_le; omega)
      (fun e he => hg.em_lt e (List.mem_reverse.1 he))

end WantedExt.Biology.ComputationalBiology.HaplotypeCompassGraphWanted
