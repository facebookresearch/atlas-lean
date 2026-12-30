/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GridGraphHamiltonianCircuitDefs
public import Mathlib.Combinatorics.SimpleGraph.Finite
import CSLibExt.Complexity.NPComplete.GeometricTravelingSalesmanDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import MathlibExt.Combinatorics.SimpleGraph.HamiltonianCycle
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Perm.Subperm

/-!
# Hamiltonian circuits in grid graphs of maximum degree three belong to NP

A witness reorders the input frames into a tour, so it needs no more bits than the input.
The verifier compares integer points, not their possibly nonunique encodings. A point violates
the degree bound exactly when all four unit displacements occur among its neighbours.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitGridGraphsMaxDegreeThree

open GridGraphHamiltonianCircuit (GridGraphHamiltonianCircuitInstance toHamiltonianInstance
  site gridEdges)

@[expose] public section

open Classical in
/-- Well-formedness of an instance: a well-formed HAMILTONIAN CIRCUIT IN GRID GRAPHS instance
(pairwise distinct points) whose grid graph has every vertex of degree at most 3. -/
def WellFormed (i : GridGraphHamiltonianCircuitInstance) : Prop :=
  GridGraphHamiltonianCircuit.WellFormed i ∧
    ∀ v, (HamiltonianCycleUndirected.Graph (toHamiltonianInstance i)).degree v ≤ 3

open Classical in
/-- HAMILTONIAN CIRCUIT IN GRID GRAPHS OF MAXIMUM DEGREE 3 as a decision problem over bitstrings. -/
noncomputable def hamiltonianCircuitGridGraphsMaxDegreeThreeDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := GridGraphHamiltonianCircuitInstance) x with
  | some i => decide (WellFormed i ∧ HamiltonianCycleUndirected.HamiltonianCycleUndirectedFeasible
      (toHamiltonianInstance i))
  | none => false

end

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyFromRaw polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open HamiltonianCycleUndirected (Graph)
open GeometricTravelingSalesman (point toInt)

private abbrev Bits := List Bool
private abbrev Pt := ℤ × ℤ
private abbrev Inst := GridGraphHamiltonianCircuitInstance

private def dirs : List Pt := [(1, 0), (-1, 0), (0, 1), (0, -1)]
private def Near (a b : Pt) : Prop := a - b ∈ dirs
private def Subcubic (ps : List Pt) : Prop :=
  ∀ a ∈ ps, ¬∀ d ∈ dirs, ∃ b ∈ ps, a - b = d

private def Tour : List Pt → Prop
  | [] => False
  | a :: l => ((a :: l) ++ [a]).IsChain Near

/-! ### The grid graph on positions, labelled by integer points -/

private def pos (i : Inst) (u : Fin i.length) : Pt := point (i.get u)

private theorem positions (i : Inst) : (List.finRange i.length).map (pos i) = i.map point := by
  rw [show pos i = point ∘ i.get from rfl, ← List.map_map, List.map_get_finRange]

private theorem mem_points (i : Inst) (a : Pt) : a ∈ i.map point ↔ ∃ u, pos i u = a := by
  rw [← positions]
  simp [List.mem_map]

private theorem nodup_iff (i : Inst) :
    GridGraphHamiltonianCircuit.WellFormed i ↔ (i.map point).Nodup := by
  let f : Pt → StatMech.Lattice.Site 2 := fun a => ![a.1, a.2]
  have hf : Function.Injective f := fun _ _ h =>
    Prod.ext (congrFun h 0) (congrFun h 1)
  rw [GridGraphHamiltonianCircuit.WellFormed, show site = f ∘ point from rfl, ← List.map_map]
  exact ⟨List.Nodup.of_map f, fun h => h.map hf⟩

private theorem adj_iff (i : Inst) (u v : Fin i.length) :
    (Graph (toHamiltonianInstance i)).Adj u v ↔ Near (pos i u) (pos i v) := by
  let L := StatMech.Lattice.hypercubicLattice 2
  have edge (a b : Fin i.length) : (a.val, b.val) ∈ gridEdges i ↔
      a.val < b.val ∧ L.Adj (site (i.get a)) (site (i.get b)) := by
    simp [gridEdges, List.mem_flatMap, List.mem_filter, a.isLt, b.isLt, L]
  change u ≠ v ∧ ((u.val, v.val) ∈ gridEdges i ∨ (v.val, u.val) ∈ gridEdges i) ↔ _
  rw [edge, edge, L.adj_comm (site (i.get v))]
  have h : L.Adj (site (i.get u)) (site (i.get v)) ↔ Near (pos i u) (pos i v) := by
    rw [StatMech.Lattice.hypercubicLattice_adj, Fin.sum_univ_two]
    change (pos i u - pos i v).1.natAbs + (pos i u - pos i v).2.natAbs = 1 ↔ _
    simp only [Near, dirs, List.mem_cons, List.not_mem_nil, or_false, Prod.ext_iff]
    omega
  rw [← h]
  by_cases huv : u = v
  · subst v; simp
  · have := Fin.val_ne_of_ne huv
    exact ⟨fun h => h.2.elim And.right And.right, fun h =>
      ⟨huv, (lt_or_gt_of_ne this).imp (And.intro · h) (And.intro · h)⟩⟩

private theorem wellFormed_iff (i : Inst) :
    WellFormed i ↔ (i.map point).Nodup ∧ Subcubic (i.map point) := by
  classical
  rw [WellFormed, nodup_iff]
  apply and_congr_right
  intro hd
  have hinj : Function.Injective (pos i) := by
    rw [← positions, List.nodup_map_iff_inj_on (List.nodup_finRange _)] at hd
    exact fun a b => hd a (List.mem_finRange _) b (List.mem_finRange _)
  have deg (v : Fin i.length) : (Graph (toHamiltonianInstance i)).degree v ≤ 3 ↔
      ¬∀ d ∈ dirs, ∃ b ∈ i.map point, pos i v - b = d := by
    let N := (Graph (toHamiltonianInstance i)).neighborFinset v
    let S := N.image fun u => pos i v - pos i u
    have hc : S.card = (Graph (toHamiltonianInstance i)).degree v :=
      (Finset.card_image_of_injective N (sub_right_injective.comp hinj)).trans
        (SimpleGraph.card_neighborFinset_eq_degree _ _)
    have hs : S ⊆ dirs.toFinset := by
      intro d hm
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hm
      exact List.mem_toFinset.mpr ((adj_iff i v u).mp
        ((SimpleGraph.mem_neighborFinset _ _ _).mp hu))
    have full : dirs.toFinset ⊆ S ↔ ∀ d ∈ dirs, ∃ b ∈ i.map point, pos i v - b = d := by
      constructor
      · intro h d hd
        obtain ⟨u, -, he⟩ := Finset.mem_image.mp (h (List.mem_toFinset.mpr hd))
        exact ⟨_, (mem_points i _).mpr ⟨u, rfl⟩, he⟩
      · intro h d hd
        obtain ⟨b, hb, he⟩ := h d (List.mem_toFinset.mp hd)
        obtain ⟨u, rfl⟩ := (mem_points i b).mp hb
        refine Finset.mem_image.mpr ⟨u, ?_, he⟩
        apply (SimpleGraph.mem_neighborFinset _ _ _).mpr
        rw [adj_iff, Near, he]
        exact List.mem_toFinset.mp hd
    rw [← hc, ← full]
    have h4 : dirs.toFinset.card = 4 := by decide
    constructor
    · intro h hsub
      have := Finset.card_le_card hsub
      omega
    · intro h
      have := Finset.card_lt_card (show S ⊂ dirs.toFinset from ⟨hs, h⟩)
      omega
  constructor
  · intro h a ha
    obtain ⟨v, rfl⟩ := (mem_points i a).mp ha
    exact (deg v).mp (h v)
  · intro h v
    exact (deg v).mpr (h _ ((mem_points i _).mpr ⟨v, rfl⟩))

private theorem lift_perm {α : Type} {f : α → Pt} {xs : List α} {ps : List Pt}
    (h : ps.Perm (xs.map f)) : ∃ ys : List α, ps = ys.map f ∧ ys.Perm xs := by
  change Relation.Comp (· = List.map f ·) List.Perm ps xs
  rwa [List.eq_map_comp_perm]

private theorem tour_iff {i : Inst} (hn : 3 ≤ i.length) :
    (Graph (toHamiltonianInstance i)).IsHamiltonian ↔
      ∃ ps, ps.Perm (i.map point) ∧ Tour ps := by
  classical
  let G : SimpleGraph (Fin i.length) := Graph (toHamiltonianInstance i)
  change G.IsHamiltonian ↔ _
  rw [← positions]
  constructor
  · intro hG
    obtain ⟨z, p, hp⟩ := hG (by rw [Fintype.card_fin]; omega)
    have hh := hp.isHamiltonian_dropLast
    have hperm : p.dropLast.support.Perm (List.finRange i.length) :=
      (List.perm_ext_iff_of_nodup hh.isPath.support_nodup (List.nodup_finRange _)).mpr
        fun v => iff_of_true (hh.mem_support v) (List.mem_finRange v)
    refine ⟨_, hperm.map (pos i), ?_⟩
    have hc := List.isChain_map_of_isChain (S := Near) (pos i) (fun a b => (adj_iff i a b).mp)
      p.isChain_adj_support
    rw [← SimpleGraph.Walk.support_dropLast_concat hp.not_nil, List.map_append] at hc
    have he := p.dropLast.head_support
    cases hs : p.dropLast.support with
    | nil => exact (p.dropLast.support_ne_nil hs).elim
    | cons a l =>
      have ha : a = z := by simpa [hs] using he
      rw [hs, ← ha] at hc
      exact hc
  · rintro ⟨ps, hperm, ht⟩
    obtain ⟨l, rfl, hl⟩ := lift_perm hperm
    cases l with
    | nil => exact (show False from ht).elim
    | cons a l =>
      have ht' : (((a :: l) ++ [a]).map (pos i)).IsChain Near := by
        rw [List.map_append]
        exact ht
      have htail := (List.perm_append_singleton a l).trans hl
      apply SimpleGraph.IsHamiltonian.of_cyclic_list _ ((a :: l) ++ [a]) (by simp)
      · simp
      · exact List.isChain_of_isChain_map (pos i) (fun u v => (adj_iff i u v).mpr) ht'
      · exact htail.nodup_iff.mpr (List.nodup_finRange _)
      · exact fun v => htail.mem_iff.mpr (List.mem_finRange v)
      · simpa only [List.length_append, List.length_singleton, Nat.add_sub_cancel,
          hl.length_eq, List.length_finRange] using hn

/-! ### Checking the four directions and the cyclic order on raw frames -/

private def rawCoord (s : Bits) : ℤ := toInt (decodeNat (firstFrame s), decodeNat (afterFrame s))

private def rawPt (s : Bits) : Pt := (rawCoord (firstFrame s), rawCoord (afterFrame s))

private theorem map_rawPt {bs : List Bits} {i : Inst} (hm : bs.mapM bitDecode = some i) :
    bs.map rawPt = i.map point := by
  have coord {s : Bits} {a : ℕ × ℕ} (h : bitDecode s = some a) : rawCoord s = toInt a := by
    obtain ⟨hl, hr⟩ := decode_pair_fields h
    exact congrArg toInt (Prod.ext (Option.some.inj hl) (Option.some.inj hr))
  rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  apply (List.mapM_eq_some_iff_forall₂.mp hm).imp
  intro b a h
  obtain ⟨hx, hy⟩ := decode_pair_fields h
  exact Prod.ext (coord hx) (coord hy)

-- Cross-add the two parts of each coordinate and the fixed displacement. This also works
-- when the positive and negative parts are both nonzero.
private theorem polyCoordDiff (z : ℤ) {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => decide (rawCoord (f s) - rawCoord (g s) = z) := by
  have a := polyEncodeAdd (hf.comp polyFirstFrame) (hg.comp polyAfterFrame)
  have b := polyEncodeAdd (hf.comp polyAfterFrame) (hg.comp polyFirstFrame)
  convert polyNatEq (polyEncodeAdd a (polyConst (encodeNat (-z).toNat)))
    (polyEncodeAdd b (polyConst (encodeNat z.toNat))) using 2 with s
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  simp only [decode_encodeNat, rawCoord, toInt, Function.comp_apply]
  omega

private theorem polyPointDiff (d : Pt) {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => decide (rawPt (f s) - rawPt (g s) = d) := by
  convert combine Bool.and
    (polyCoordDiff d.1 (hf.comp polyFirstFrame) (hg.comp polyFirstFrame))
    (polyCoordDiff d.2 (hf.comp polyAfterFrame) (hg.comp polyAfterFrame)) using 2 with s
  simp [rawPt, Prod.ext_iff]

private def displaced (d : Pt) (a b : Bits) : Bool := decide (rawPt a - rawPt b = d)

-- Check each suffix for a second occurrence of its head. Beyond the last frame the suffix
-- is empty, so using the input bit length as an upper bound adds no constraints.
private def repeats (x : Bits) : Bool := anyF (displaced 0) (firstFrame x) (afterFrame x)

private def distinct (x : Bits) : Bool :=
  (List.range x.length).all fun k => !repeats (afterFrame^[k] x)

private theorem polyDistinct : IsPolyTime distinct := by
  have hid : IsPolyTime (fun x : Bits => x) := KeyTheorems.PHCollapse.polyDecode
    KeyTheorems.PHCollapse.polyEncode
  have hs := polyCountIterate polyAfterFrame length_afterFrame_le
    (PolyCount.length polyFirstFrame) polyAfterFrame
  have hr : IsPolyTime repeats := polyAnyF (P := displaced 0)
    (polyPointDiff 0 polyFirstFrame polyAfterFrame) polyFirstFrame polyAfterFrame
  have ht := Cslib.Complexity.PolynomialEncoding.polyFlatMapRange
    (f := fun x k => if repeats (afterFrame^[k] x) then [true] else []) (PolyCount.length hid)
    (polyIte (hs.comp hr) (polyConst [true]) (polyConst []))
  convert ht.comp polyIsEmpty using 1
  funext x
  rw [Bool.eq_iff_iff]
  simp [distinct, List.isEmpty_iff, Function.comp_apply]

private theorem distinct_decode {x : Bits} {i : Inst} (hx : bitDecode x = some i) :
    distinct x = true ↔ (i.map point).Nodup := by
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  have scan (n : ℕ) (l : List Bits) (h : l.length ≤ n) :
      ((List.range n).all fun k => !repeats (afterFrame^[k] (l.map delimit).flatten)) = true ↔
        (l.map rawPt).Nodup := by
    induction n generalizing l with
    | zero => simp [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)]
    | succ n ih =>
      rw [List.range_succ_eq_map]
      simp only [List.all_cons, Function.iterate_zero_apply, List.all_map, Function.comp_def,
        Function.iterate_succ_apply, Bool.and_eq_true, Bool.not_eq_true']
      cases l with
      | nil =>
        have e : repeats [] = false := rfl
        simpa only [List.map_nil, List.flatten_nil, afterFrame_nil, e, true_and] using
          ih [] (by simp)
      | cons b l =>
        simp only [List.map_cons, List.flatten_cons, afterFrame_delimit, ih l (by simpa using h),
          List.nodup_cons]
        apply and_congr_left'
        rw [repeats, firstFrame_delimit, afterFrame_delimit, anyF, undelimitBlocks_flatten_delimit]
        simp only [List.any_eq_false, displaced, decide_eq_true_iff, sub_eq_zero,
          List.mem_map, not_exists, not_and]
        exact forall_congr' fun _ => imp_congr_right fun _ => ne_comm
  rw [← map_rawPt hm, distinct]
  simpa only [blocks_decode_sound hb] using scan x.length bs (blocks_length_le hb)

private def lowDegree (x a : Bits) : Bool := !(dirs.all fun d => anyF (displaced d) a x)

private def neighbours (_ a b : Bits) : Bool := dirs.any fun d => displaced d a b

private def around (w : Bits) : Bool :=
  all2 neighbours [] w (afterFrame w ++ delimit (firstFrame w))

private def verify (q : Bits × Bits) : Bool :=
  let x := q.1
  let w := q.2
  (bitDecode (α := Inst) x).isSome && (bitDecode (α := Inst) w).isSome &&
    frameLt (bitEncode 2) x && distinct x && allF lowDegree x x &&
    all2 (fun _ _ _ => true) [] x w && allF (fun c a => anyF (displaced 0) a c) w x && around w

private theorem polyVerify : IsPolyTime verify := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := f.comp hu
  have hw := g.comp hu
  have hp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hi := polyDecodable_list (polyDecodable_prod hp hp)
  have hd (d : Pt) : IsPolyTime fun s => displaced d (firstFrame s) (afterFrame s) :=
    polyPointDiff d f g
  have hdeg : IsPolyTime fun s => lowDegree (firstFrame s) (afterFrame s) := by
    have h (d : Pt) := polyAnyF (hd d) g f
    simp only [lowDegree, dirs, List.all_cons, List.all_nil, Bool.and_true]
    exact polyNotB (combine Bool.and (h _) (combine Bool.and (h _)
      (combine Bool.and (h _) (h _))))
  have he : IsPolyTime fun s => neighbours (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
    have h (d : Pt) := polyPointDiff d (g.comp f) (g.comp g)
    simp only [neighbours, dirs, List.any_cons, List.any_nil, Bool.or_false]
    exact combine Bool.or (h _) (combine Bool.or (h _) (combine Bool.or (h _) (h _)))
  have h₁ := combine Bool.and (combine Bool.and (hi _ hx) (hi _ hw))
    (polyFrameLt (polyConst (bitEncode 2)) hx)
  have h₂ := combine Bool.and (combine Bool.and h₁ (hx.comp polyDistinct)) (polyAllF hdeg hx hx)
  have h₃ := polyAll2 (P := fun _ _ _ => true) ((polyConst []).comp polyIsEmpty)
    (polyConst []) hx hw
  have h₄ := polyAllF (P := fun c a => anyF (displaced 0) a c) (polyAnyF (hd 0) g f) hw hx
  have h₅ := polyAll2 he (polyConst []) hw (polyAppend (hw.comp g) ((hw.comp f).comp polyDelimit))
  apply polyFromRaw (combine Bool.and (combine Bool.and (combine Bool.and h₂ h₃) h₄) h₅)
  rintro ⟨x, w⟩
  simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify, around]

/-! ### Decoding and correctness -/

private theorem around_iff {w : Bits} {ws : List Bits} (hw : undelimitBlocks w = some ws) :
    around w = true ↔ Tour (ws.map rawPt) := by
  rw [blocks_decode_sound hw]
  cases ws with
  | nil => exact iff_of_false (by decide) id
  | cons a l =>
    have rot : afterFrame ((a :: l).map delimit).flatten ++
        delimit (firstFrame ((a :: l).map delimit).flatten) = ((l ++ [a]).map delimit).flatten := by
      simp
    rw [around, rot, all2_frames]
    change _ ↔ ((rawPt a :: l.map rawPt) ++ [rawPt a]).IsChain Near
    rw [List.isChain_cons_append_singleton_iff_forall₂]
    change _ ↔ List.Forall₂ Near ((a :: l).map rawPt) (l.map rawPt ++ [rawPt a])
    rw [← List.map_singleton, ← List.map_append, List.forall₂_map_left_iff,
      List.forall₂_map_right_iff, List.forall₂_iff_zip, Bool.and_eq_true, decide_eq_true_iff,
      List.all_eq_true]
    apply and_congr_right'
    simp [Prod.forall, neighbours, displaced, Near]

private theorem verify_iff {x w : Bits} {i : Inst} (hx : bitDecode x = some i)
    {ws : List Bits} (hw : undelimitBlocks w = some ws) (hd : (bitDecode (α := Inst) w).isSome) :
    verify (x, w) = true ↔ 3 ≤ i.length ∧ WellFormed i ∧
      (ws.map rawPt).Perm (i.map point) ∧ Tour (ws.map rawPt) := by
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  have hp := map_rawPt hm
  have hdeg : allF lowDegree x x = true ↔ Subcubic (i.map point) := by
    rw [← hp]
    simp [allF, hb, lowDegree, anyF, displaced, Subcubic, List.mem_map]
  have hcov : allF (fun c a => anyF (displaced 0) a c) w x = true ↔
      i.map point ⊆ ws.map rawPt := by
    rw [← hp]
    have h (a b : Bits) : displaced 0 a b = true ↔ rawPt b = rawPt a := by
      rw [displaced, decide_eq_true_iff, sub_eq_zero, eq_comm]
    simp [allF, hb, anyF, hw, h, List.subset_def, List.mem_map]
  have heq : all2 (fun _ _ _ => true) [] x w = true ↔
      (i.map point).length = (ws.map rawPt).length := by
    rw [← hp]
    simp [all2, hb, hw]
  have hn : frameLt (bitEncode 2) x = true ↔ 3 ≤ i.length := by
    rw [frameLt_decode hx, decide_eq_true_iff]
    rfl
  simp only [verify, hx, hd, Option.isSome_some, Bool.and_eq_true, true_and, hn,
    distinct_decode hx, hdeg, heq, hcov, around_iff hw, wellFormed_iff, and_assoc]
  refine and_congr_right' (and_congr_right fun hnd => and_congr_right' ?_)
  exact ⟨fun ⟨hl, hc, ht⟩ => ⟨((hnd.subperm hc).perm_of_length_le hl.ge).symm, ht⟩,
    fun ⟨hp, ht⟩ => ⟨hp.symm.length_eq, hp.symm.subset, ht⟩⟩

/-- **HAMILTONIAN CIRCUIT IN GRID GRAPHS OF MAXIMUM DEGREE 3 belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem hamiltonianCircuitGridGraphsMaxDegreeThree_mem_NP :
    hamiltonianCircuitGridGraphsMaxDegreeThreeDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.X, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [hamiltonianCircuitGridGraphsMaxDegreeThreeDec, hx, verify]
  | some i =>
    simp only [hamiltonianCircuitGridGraphsMaxDegreeThreeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hi, hn, hG⟩
      obtain ⟨ps, hp, ht⟩ := (tour_iff (i := i) hn).mp hG
      obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
      rw [← map_rawPt hm] at hp
      obtain ⟨ws, rfl, hws⟩ := lift_perm hp
      let w := (ws.map delimit).flatten
      have hw : undelimitBlocks w = some ws := undelimitBlocks_flatten_delimit ws
      have hd : (bitDecode (α := Inst) w).isSome := by
        have h : (bitDecode (α := Inst) x).isSome := by simp [hx]
        rw [decode_list_isSome, allF, hb] at h
        rw [decode_list_isSome, allF, hw]
        exact hws.all_eq.trans h
      refine ⟨w, ?_, (verify_iff hx hw hd).mpr ⟨hn, hi, ?_, ht⟩⟩
      · rw [Polynomial.eval_X, blocks_decode_sound hb]
        exact (hws.map delimit).flatten.length_eq.le
      · rw [← map_rawPt hm]
        exact hws.map rawPt
    · rintro ⟨w, -, hv⟩
      cases hj : bitDecode (α := Inst) w with
      | none => simp [verify, hj] at hv
      | some j =>
        obtain ⟨ws, hw, -⟩ := Option.bind_eq_some_iff.mp hj
        obtain ⟨hn, hi, hp, ht⟩ := (verify_iff hx hw (by simp [hj])).mp hv
        exact ⟨hi, hn, (tour_iff hn).mpr ⟨_, hp, ht⟩⟩

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitGridGraphsMaxDegreeThree
