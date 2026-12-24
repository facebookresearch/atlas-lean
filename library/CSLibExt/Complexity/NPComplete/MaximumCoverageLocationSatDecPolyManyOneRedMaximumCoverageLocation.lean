/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MaximumCoverageLocationDefs
import CSLibExt.Complexity.NPComplete.DominatingSetSplitGraphs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# SAT reduces to MAXIMUM COVERAGE LOCATION ON A NETWORK

This module proves `satDec_polyManyOneRed_maximumCoverageLocation`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumCoverageLocation

section Helpers

open BitstringEncoding
open Cslib.Complexity Cslib.Complexity.Karp

private abbrev network (n : ℕ) (es : List (ℕ × ℕ)) (k : ℕ) :
    MaximumCoverageLocationInstance :=
  (n, es.map (fun e => (e.1, e.2, 1)), List.replicate n (1, 3, 2), k, n)

private theorem network_graph (n : ℕ) (es : List (ℕ × ℕ)) (k : ℕ) :
    Graph (network n es k) = edgeGraph n es := by
  simp [Graph, network, Function.comp_def]

private theorem network_wellFormed {n k : ℕ} {es : List (ℕ × ℕ)}
    (h : DominatingSet.WellFormed (n, es, k)) : WellFormed (network n es k) := by
  rcases h with ⟨hd, he⟩
  refine ⟨⟨by simpa [Function.comp_def] using hd, ?_⟩, by simp, ?_⟩
  · intro e hm
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    simpa [network] using he p hp
  · simp

private theorem network_gain (n : ℕ) (es : List (ℕ × ℕ)) (k : ℕ) (v : Fin n) :
    gain (network n es k) v = 1 := by
  simp [gain, network, v.isLt]

private theorem network_radius (n : ℕ) (es : List (ℕ × ℕ)) (k : ℕ) (v : Fin n) :
    radius (network n es k) v = 3 / 2 := by
  simp [radius, network, v.isLt]

private theorem unit_find (es : List (ℕ × ℕ)) (s : Sym2 ℕ)
    (h : ∃ e ∈ es, s = s(e.1, e.2)) :
    (((es.map fun e => (e.1, e.2, 1)).find? fun e => s = s(e.1, e.2.1)).map
      fun e => e.2.2).getD 0 = 1 := by
  induction es with
  | nil => simp at h
  | cons e es ih =>
    by_cases he : s = s(e.1, e.2)
    · simp [he]
    · have ht : ∃ p ∈ es, s = s(p.1, p.2) := by
        obtain ⟨p, hp, hs⟩ := h
        rcases List.mem_cons.mp hp with rfl | hp
        · exact False.elim (he hs)
        · exact ⟨p, hp, hs⟩
      simpa [he] using ih ht

private theorem network_edge {n k : ℕ} {es : List (ℕ × ℕ)} {u v : Fin n}
    (h : (Graph (network n es k)).Adj u v) :
    edgeLength (network n es k) s(u, v) = 1 := by
  rw [network_graph, edgeGraph, SimpleGraph.fromRel_adj] at h
  apply unit_find
  rcases h.2 with h | h
  · exact ⟨(u.val, v.val), h, rfl⟩
  · exact ⟨(v.val, u.val), h, Sym2.eq_swap⟩

private theorem network_walk {n k : ℕ} {es : List (ℕ × ℕ)} {u v : Fin n}
    (w : (Graph (network n es k)).Walk u v) :
    walkLength (network n es k) w = w.length := by
  induction w with
  | nil => rfl
  | cons h w ih => simp [walkLength, SimpleGraph.Walk.edges_cons, network_edge h, Nat.add_comm,
      show (w.edges.map (edgeLength (network n es k))).sum = w.length from ih]

private theorem short_walk {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (h : w.length ≤ 1) : u = v ∨ G.Adj u v := by
  cases w with
  | nil => exact Or.inl rfl
  | cons ha w =>
    have hz : w.length = 0 := by simp only [SimpleGraph.Walk.length_cons] at h; omega
    have he := (SimpleGraph.Walk.length_eq_zero_iff.mp hz).eq
    exact Or.inr (he ▸ ha)

private theorem zero_walk {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (h : w.length = 0) : u = v :=
  (SimpleGraph.Walk.length_eq_zero_iff.mp h).eq

private noncomputable def roundPoint {n : ℕ} (x : Fin n × Fin n × ℝ) : Fin n :=
  if x.2.2 ≤ 1 / 2 then x.1 else x.2.1

private theorem length_le_one (m : ℕ) (h : (m : ℝ) < 2) : m ≤ 1 := by
  have hm : m < 2 := by exact_mod_cast h
  omega

private theorem round_covers {n k : ℕ} {es : List (ℕ × ℕ)} {v : Fin n}
    {x : Fin n × Fin n × ℝ} (hx : OnGraph (network n es k) x)
    (hv : DistLT (network n es k) v x (radius (network n es k) v)) :
    v = roundPoint x ∨ (Graph (network n es k)).Adj v (roundPoint x) := by
  rw [network_radius] at hv
  rcases hx with ⟨hab, ht⟩ | ⟨ha, ht, hl⟩
  · have hr : roundPoint x = x.1 := by simp [roundPoint, ht]
    rw [hr]
    rcases hv with ⟨w, hw⟩ | ⟨w, hw⟩
    · rw [network_walk, ht] at hw
      exact short_walk w (length_le_one _ (by linarith))
    · have he : 0 ≤ (edgeLength (network n es k) s(x.1, x.2.1) : ℝ) := Nat.cast_nonneg _
      rw [network_walk, ht] at hw
      have hw' : w.length ≤ 1 := by
        have : (w.length : ℝ) < 2 := by linarith
        exact length_le_one _ this
      simpa [hab] using short_walk w hw'
  · rw [network_edge ha] at hl
    have he := network_edge ha
    by_cases ht' : x.2.2 ≤ 1 / 2
    · simp only [roundPoint, ht', ↓reduceIte]
      rcases hv with ⟨w, hw⟩ | ⟨w, hw⟩
      · rw [network_walk] at hw
        exact short_walk w (by
          have : (w.length : ℝ) < 2 := by linarith
          exact length_le_one _ this)
      · rw [network_walk, he] at hw
        have hz : w.length = 0 := by
          have : (w.length : ℝ) < 1 := by linarith
          have : w.length < 1 := by exact_mod_cast this
          omega
        exact Or.inr ((zero_walk w hz).symm ▸ ha.symm)
    · simp only [roundPoint, ht', ↓reduceIte]
      rcases hv with ⟨w, hw⟩ | ⟨w, hw⟩
      · rw [network_walk] at hw
        have hz : w.length = 0 := by
          have : (w.length : ℝ) < 1 := by linarith
          have : w.length < 1 := by exact_mod_cast this
          omega
        exact Or.inr ((zero_walk w hz).symm ▸ ha)
      · rw [network_walk, he] at hw
        exact short_walk w (by
          have : (w.length : ℝ) < 2 := by norm_num at hl; linarith
          exact length_le_one _ this)

private theorem vertex_covers {n k : ℕ} {es : List (ℕ × ℕ)} {u v : Fin n}
    (h : v = u ∨ (Graph (network n es k)).Adj v u) :
    DistLT (network n es k) v (u, u, 0) (radius (network n es k) v) := by
  rw [network_radius]
  apply Or.inl
  rcases h with rfl | ha
  · exact ⟨.nil, by norm_num [walkLength]⟩
  · exact ⟨.cons ha .nil, by rw [network_walk]; norm_num⟩

private theorem network_feasible (n : ℕ) (es : List (ℕ × ℕ)) (k : ℕ) :
    MaximumCoverageLocationFeasible (network n es k) ↔
      DominatingSet.DominatingSetFeasible (n, es, k) := by
  classical
  have all_covered (P : Finset (Fin n × Fin n × ℝ)) :
      n ≤ ∑ v with ∃ x ∈ P, DistLT (network n es k) v x (radius (network n es k) v),
        gain (network n es k) v ↔
      ∀ v, ∃ x ∈ P, DistLT (network n es k) v x (radius (network n es k) v) := by
    simp only [network_gain, Finset.sum_const, smul_eq_mul, mul_one]
    constructor
    · intro h v
      have hcard : (Finset.univ : Finset (Fin n)).card ≤
          (Finset.univ.filter (fun v => ∃ x ∈ P,
            DistLT (network n es k) v x (radius (network n es k) v))).card := by
        simpa using h
      have he : Finset.univ.filter (fun v => ∃ x ∈ P,
          DistLT (network n es k) v x (radius (network n es k) v)) = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard
      have hm := Finset.mem_univ v
      rw [← he] at hm
      exact (Finset.mem_filter.mp hm).2
    · intro h
      have he : Finset.univ.filter (fun v => ∃ x ∈ P,
          DistLT (network n es k) v x (radius (network n es k) v)) = Finset.univ := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (h v)
      rw [he]
      simp
  constructor
  · rintro ⟨P, hp, hx, hg⟩
    refine ⟨P.image roundPoint, Finset.card_image_le.trans hp, ?_⟩
    intro v
    obtain ⟨x, hm, hv⟩ := (all_covered P).mp hg v
    have hr := round_covers (hx x hm) hv
    have hi := Finset.mem_image_of_mem roundPoint hm
    rcases hr with he | ha
    · exact Or.inl (he.symm ▸ hi)
    · exact Or.inr ⟨roundPoint x, hi, by simpa [network_graph, DominatingSet.Graph]
        using ha.symm⟩
  · rintro ⟨S, hs, hd⟩
    let point (v : Fin n) : Fin n × Fin n × ℝ := (v, v, 0)
    refine ⟨S.image point, Finset.card_image_le.trans hs, ?_, (all_covered _).mpr ?_⟩
    · intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      exact Or.inl ⟨rfl, rfl⟩
    · intro v
      rcases hd v with hv | ⟨u, hu, ha⟩
      · exact ⟨point v, Finset.mem_image_of_mem point hv, vertex_covers (Or.inl rfl)⟩
      · exact ⟨point u, Finset.mem_image_of_mem point hu, vertex_covers (Or.inr (by
          simpa [network_graph, DominatingSet.Graph] using ha.symm))⟩

open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)
open Computability

private def lengthStep : Option Bool → Bool → Option Bool × List Bool
  | none, b => (none, [true, b])
  | some false, b => (if b then some true else none, [b])
  | some true, b => (some false, [b])

private def lengthFinish (_ : Option Bool) : List Bool := false :: encodeNat 1

private theorem length_scan (p r : List Bool) :
    scan lengthStep lengthFinish (some false) (delimit p ++ r) =
      delimit p ++ (delimit r ++ encodeNat 1) := by
  have tail (r : List Bool) : scan lengthStep lengthFinish none r =
      delimit r ++ encodeNat 1 := by
    induction r with
    | nil => rfl
    | cons b r ih => simp [scan, lengthStep, delimit, ih]
  induction p with
  | nil => simp [scan, lengthStep, delimit, tail]
  | cons b p ih => simp [scan, lengthStep, delimit, ih]

private def lengthEdges : List Bool → List Bool :=
  frameMap lengthStep lengthFinish (some false)

private theorem encode_pair_nat (e : ℕ × ℕ) :
    bitEncode e = delimit (bitEncode e.1) ++ bitEncode e.2 := by
  cases e
  rfl

private theorem encode_triple_nat (a b c : ℕ) :
    bitEncode (a, b, c) = delimit (bitEncode a) ++ (delimit (bitEncode b) ++ bitEncode c) := rfl

private theorem lengthEdges_encode (es : List (ℕ × ℕ)) :
    lengthEdges (bitEncode es) = bitEncode (es.map fun e => (e.1, e.2, 1)) := by
  change frameMap lengthStep lengthFinish (some false)
    ((es.map bitEncode).map delimit).flatten = _
  rw [frameMap_frames]
  congr 1
  simp only [List.map_map]
  apply List.map_congr_left
  intro e _he
  simpa only [Function.comp_def, encode_pair_nat, encode_triple_nat,
    BinaryNatEncoding.bitEncode_nat] using
    congrArg delimit (length_scan (bitEncode e.1) (bitEncode e.2))

private def customers (n m : ℕ) : List Bool :=
  (List.range m).flatMap fun i => if i < n then delimit (bitEncode ((1, 3, 2) : ℕ × ℕ × ℕ))
    else []

private theorem encode_replicate_succ (m : ℕ) (c : ℕ × ℕ × ℕ) :
    bitEncode (List.replicate (m + 1) c) =
      bitEncode (List.replicate m c) ++ delimit (bitEncode c) := by
  change (((List.replicate (m + 1) c).map bitEncode).map delimit).flatten = _
  rw [List.replicate_succ', List.map_append, List.map_append, List.flatten_append]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  rfl

private theorem customers_eq (n m : ℕ) (h : n ≤ m) :
    customers n m = bitEncode (List.replicate n ((1, 3, 2) : ℕ × ℕ × ℕ)) := by
  induction m generalizing n with
  | zero =>
    have hn : n = 0 := by omega
    subst n
    rfl
  | succ m ih =>
    by_cases hn : n ≤ m
    · rw [customers, List.range_succ, List.flatMap_append]
      simp only [List.flatMap_cons, List.flatMap_nil, not_lt.mpr hn, ↓reduceIte,
        List.append_nil]
      exact ih n hn
    · have hn' : n = m + 1 := by omega
      subst n
      have hall : customers (m + 1) m = customers m m := by
        apply congrArg List.flatten
        apply List.map_congr_left
        intro i hi
        have hi' := List.mem_range.mp hi
        simp [hi', Nat.lt_succ_of_lt hi']
      rw [customers, List.range_succ, List.flatMap_append]
      change customers (m + 1) m ++ _ = _
      rw [hall, ih m le_rfl]
      simp only [Nat.lt_succ_self, ↓reduceIte, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      rw [encode_replicate_succ]


private def convertNetwork (x : List Bool) : List Bool :=
  if x.isEmpty || (firstFrame x).isEmpty then [] else
    delimit (firstFrame x) ++
      (delimit (lengthEdges (firstFrame (afterFrame x))) ++
      (delimit (customers (decodeNat (firstFrame x)) (2 * x.length + 1)) ++
      (delimit (afterFrame (afterFrame x)) ++ firstFrame x)))

private theorem first_delimit (s : List Bool) : firstFrame (delimit s) = s := by
  simpa using firstFrame_delimit s []

private theorem poly_lengthCode : IsPolyTime fun x : List Bool => encodeNat x.length := by
  have h := CardinalitySubsetSum.polyFramedLength.comp polyFirstFrame
  simpa only [Function.comp_def, first_delimit] using h

private theorem poly_convertNetwork : IsPolyTime convertNetwork := by
  have hc : IsPolyTime fun x : List Bool =>
      customers (decodeNat (firstFrame x)) (2 * x.length + 1) := by
    have ht : IsPolyTime fun s : List Bool =>
        if (firstFrame s).length < decodeNat (afterFrame s) then
          delimit (bitEncode ((1, 3, 2) : ℕ × ℕ × ℕ)) else [] := by
      have hi := polyFirstFrame.comp poly_lengthCode
      simpa using polyIte (polyNatLt hi polyAfterFrame)
        (polyConst (delimit (bitEncode ((1, 3, 2) : ℕ × ℕ × ℕ)))) (polyConst [])
    have h := polyTabulate (f := fun i c => if i.length < decodeNat c then
      delimit (bitEncode ((1, 3, 2) : ℕ × ℕ × ℕ)) else [])
      (polySize (2 * Polynomial.X + 1)) polyFirstFrame ht
    simpa [customers] using h
  have he := (polyAfterFrame.comp polyFirstFrame).comp (polyFrameMap lengthStep lengthFinish
    (some false))
  have hk := polyAfterFrame.comp polyAfterFrame
  have hb := polyPack polyFirstFrame (polyPack he (polyPack hc (polyPack hk polyFirstFrame)))
  have hg : IsPolyTime fun x : List Bool => x.isEmpty || (firstFrame x).isEmpty :=
    MetaMathlibExt.ComplexityTheory.IsPolyTime.combine (fun a b => a || b) polyIsEmpty
      (polyFirstFrame.comp polyIsEmpty)
  exact polyIte hg (polyConst []) hb

private theorem convertNetwork_encode {n k : ℕ} {es : List (ℕ × ℕ)} (hn : 0 < n)
    (hb : n ≤ 2 * (bitEncode ((n, es, k) : DominatingSet.DominatingSetInstance)).length + 1) :
    convertNetwork (bitEncode ((n, es, k) : DominatingSet.DominatingSetInstance)) =
      bitEncode (network n es k) := by
  have hz : (encodeNat n).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]
    intro he
    have hd := congrArg decodeNat he
    simp only [decode_encodeNat, show decodeNat ([] : List Bool) = 0 from rfl] at hd
    omega
  have hx : (bitEncode ((n, es, k) : DominatingSet.DominatingSetInstance)).isEmpty = false := by
    change (delimit (encodeNat n) ++ _).isEmpty = false
    cases encodeNat n <;> rfl
  have hfirst : firstFrame (bitEncode ((n, es, k) : DominatingSet.DominatingSetInstance)) =
      encodeNat n := firstFrame_delimit _ _
  have hedges : firstFrame (afterFrame (bitEncode
      ((n, es, k) : DominatingSet.DominatingSetInstance))) = bitEncode es := by
    change firstFrame (afterFrame (delimit (encodeNat n) ++
      (delimit (bitEncode es) ++ encodeNat k))) = _
    simp
  have hbudget : afterFrame (afterFrame (bitEncode
      ((n, es, k) : DominatingSet.DominatingSetInstance))) = encodeNat k := by
    change afterFrame (afterFrame (delimit (encodeNat n) ++
      (delimit (bitEncode es) ++ encodeNat k))) = _
    simp
  simp only [convertNetwork, hx, hfirst, hz, Bool.false_or, Bool.false_eq_true, ite_false,
    hedges, hbudget, decode_encodeNat, lengthEdges_encode, customers_eq n _ hb]
  rfl

private theorem encoded_edges_bound (n k : ℕ) (es : List (ℕ × ℕ)) :
    es.length ≤ (bitEncode ((n, es, k) : DominatingSet.DominatingSetInstance)).length := by
  have h := length_le_length_flatten_delimit (es.map bitEncode)
  simp only [List.length_map] at h
  change es.length ≤ (delimit (bitEncode n) ++
    (delimit (((es.map bitEncode).map delimit).flatten) ++ bitEncode k)).length
  simp only [List.length_append, length_delimit]
  omega

private theorem build_length {n : ℕ} {bs : List Bool}
    (h : bs.length = (pairs n).length) :
    (DominatingSetSplitGraphs.Reduction.build n bs).1 ≤
      2 * (DominatingSetSplitGraphs.Reduction.build n bs).2.length + 1 := by
  have lower (ps : List DominatingSetSplitGraphs.Reduction.Entry) : ps.length ≤
      (ps.foldr (fun p a => DominatingSetSplitGraphs.Reduction.add a p) (n, [])).2.length := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      let a := ps.foldr (fun p a => DominatingSetSplitGraphs.Reduction.add a p) (n, [])
      change ps.length ≤ a.2.length at ih
      change ps.length + 1 ≤ (if p.2 then
        (a.1 + 1, (p.1.2, a.1) :: (p.1.1, a.1) :: p.1 :: a.2) else
        (a.1, p.1 :: a.2)).2.length
      split <;> simp only [List.length_cons] <;> omega
  have hn : n ≤ (pairs n).length + 1 := by
    cases n with
    | zero => omega
    | succ n => rw [length_pairs_succ]; omega
  have hi := (DominatingSetSplitGraphs.Reduction.good_build h).hi
  have hl := lower ((pairs n).zip bs)
  rw [List.length_zip, h, min_self] at hi hl
  change (pairs n).length ≤ (DominatingSetSplitGraphs.Reduction.build n bs).2.length at hl
  omega

private theorem build_wellFormed {n k : ℕ} {bs : List Bool}
    (h : bs.length = (pairs n).length) (hk : 0 < k) (hkn : k ≤ n) :
    DominatingSetSplitGraphs.WellFormed
      ((DominatingSetSplitGraphs.Reduction.build n bs).1,
        (DominatingSetSplitGraphs.Reduction.build n bs).2, k) := by
  classical
  let a := DominatingSetSplitGraphs.Reduction.build n bs
  have g := DominatingSetSplitGraphs.Reduction.good_build h
  have ha (u v : Fin a.1) : (DominatingSet.Graph (a.1, a.2, k)).Adj u v ↔
      u ≠ v ∧ ((u.val, v.val) ∈ a.2 ∨ (v.val, u.val) ∈ a.2) :=
    SimpleGraph.fromRel_adj _ _ _
  refine ⟨⟨g.nodup, ?_⟩, ?_, hk, hkn.trans g.lo⟩
  · intro e he
    obtain ⟨_, huv, hv⟩ := g.ends e he
    exact ⟨huv.trans hv, hv, huv.ne, fun hr => huv.not_gt (g.ends _ hr).2.1⟩
  · refine ⟨Finset.univ.filter (fun v : Fin a.1 => v.val < n), ?_, ?_⟩
    · intro u hu v hv hne
      have hu' := (Finset.mem_filter.mp hu).2
      have hv' := (Finset.mem_filter.mp hv).2
      rw [ha, g.low _ _ hv', g.low _ _ hu', List.map_fst_zip h.ge,
        mem_pairs, mem_pairs]
      exact ⟨hne, (lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).imp
        (fun hlt => ⟨hlt, hv'⟩) (fun hlt => ⟨hlt, hu'⟩)⟩
    · intro u hu v hv _ hadj
      have hu' : ¬ u.val < n := by simpa using hu
      have hv' : ¬ v.val < n := by simpa using hv
      rcases (ha u v).mp hadj with ⟨_, he | he⟩
      · exact hu' (g.ends _ he).1
      · exact hv' (g.ends _ he).1

private theorem convertNetwork_correct {n k : ℕ} {es : List (ℕ × ℕ)}
    (hw : DominatingSetSplitGraphs.WellFormed (n, es, k))
    (hb : n ≤ 2 * (bitEncode ((n, es, k) : DominatingSet.DominatingSetInstance)).length + 1) :
    DominatingSetSplitGraphs.dominatingSetSplitGraphsDec (bitEncode
      ((n, es, k) : DominatingSet.DominatingSetInstance)) =
    maximumCoverageLocationDec (convertNetwork (bitEncode
      ((n, es, k) : DominatingSet.DominatingSetInstance))) := by
  rw [convertNetwork_encode (hw.2.2.1.trans_le hw.2.2.2) hb]
  simp only [DominatingSetSplitGraphs.dominatingSetSplitGraphsDec,
    maximumCoverageLocationDec, bitDecode_bitEncode]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, hw, true_and, network_wellFormed hw.1, network_feasible]

private theorem convertNetwork_zero :
    convertNetwork (bitEncode ((0, [], 1) : DominatingSet.DominatingSetInstance)) = [] := by
  simp [convertNetwork, show encodeNat 0 = [] from rfl,
    show bitEncode ((0, [], 1) : DominatingSet.DominatingSetInstance) =
    delimit (encodeNat 0) ++ bitEncode (([], 1) : List (ℕ × ℕ) × ℕ) from rfl]

private theorem convertNetwork_nil : convertNetwork [] = [] := by
  simp [convertNetwork]

private theorem bounded_correct (k n : ℕ) (bs : List Bool) (hkn : k ≤ n) :
    DominatingSetSplitGraphs.dominatingSetSplitGraphsDec
      (DominatingSetSplitGraphs.Reduction.convert (encodeKG k n bs)) =
    maximumCoverageLocationDec (convertNetwork
      (DominatingSetSplitGraphs.Reduction.convert (encodeKG k n bs))) := by
  have hn : maximumCoverageLocationDec [] = false := rfl
  have hd : DominatingSetSplitGraphs.dominatingSetSplitGraphsDec [] = false := rfl
  by_cases hb : bs.length = (pairs n).length
  · have hp : Cslib.Complexity.DensestKSubgraph.Internal.CliquePrepare.parse
        (encodeKG k n bs) = some (k, n, bs) := by
      simp [Cslib.Complexity.DensestKSubgraph.Internal.CliquePrepare.parse, hb]
    rw [DominatingSetSplitGraphs.Reduction.convert, hp]
    unfold DominatingSetSplitGraphs.Reduction.output
    by_cases hk : k = 0
    · simp only [hk, ↓reduceIte]
      by_cases he : true ∈ bs
      · simp [he, convertNetwork_nil, hn, hd]
      · simp only [he, ↓reduceIte, DominatingSetSplitGraphs.Reduction.yes]
        apply convertNetwork_correct
        · refine ⟨⟨List.nodup_nil, by simp⟩, ⟨∅, by simp, ?_⟩, by decide, le_rfl⟩
          intro u _ v _ h
          exact False.elim (h (Subsingleton.elim _ _))
        · omega
    · simp only [hk, ↓reduceIte]
      apply convertNetwork_correct (build_wellFormed hb (Nat.pos_of_ne_zero hk) hkn)
      exact (build_length hb).trans (by
        have := encoded_edges_bound (DominatingSetSplitGraphs.Reduction.build n bs).1 k
          (DominatingSetSplitGraphs.Reduction.build n bs).2
        omega)
  · simp [DominatingSetSplitGraphs.Reduction.convert,
      Cslib.Complexity.DensestKSubgraph.Internal.CliquePrepare.parse, hb, Option.filter,
      convertNetwork_nil, hn, hd]

private theorem reduction_correct (x : List Bool) :
    indSetDec x = maximumCoverageLocationDec
      (convertNetwork (DominatingSetSplitGraphs.Reduction.convert (isToVc x))) := by
  classical
  rw [DominatingSetSplitGraphs.Reduction.correct]
  have fallback : DominatingSetSplitGraphs.dominatingSetSplitGraphsDec
      (DominatingSetSplitGraphs.Reduction.convert noKG) =
    maximumCoverageLocationDec
      (convertNetwork (DominatingSetSplitGraphs.Reduction.convert noKG)) := by
    change DominatingSetSplitGraphs.dominatingSetSplitGraphsDec
      (bitEncode ((0, [], 1) : DominatingSet.DominatingSetInstance)) =
        maximumCoverageLocationDec (convertNetwork
          (bitEncode ((0, [], 1) : DominatingSet.DominatingSetInstance)))
    rw [convertNetwork_zero]
    change decide (DominatingSetSplitGraphs.WellFormed (0, [], 1) ∧ _) = false
    simp [DominatingSetSplitGraphs.WellFormed]
  unfold isToVc
  split
  · split
    · exact bounded_correct _ _ _ (Nat.sub_le _ _)
    · exact fallback
  · exact fallback

end Helpers

/-- **SAT reduces to MAXIMUM COVERAGE LOCATION ON A NETWORK.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Megiddo, Zemel, and Hakimi (1983). -/
public theorem satDec_polyManyOneRed_maximumCoverageLocation :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec maximumCoverageLocationDec
    := by
  apply (Cslib.Complexity.Karp.satDec_polyManyOneRed_cliqueDec.trans
    Cslib.Complexity.Karp.cliqueDec_polyManyOneRed_indSetDec).trans
  exact ⟨convertNetwork ∘ DominatingSetSplitGraphs.Reduction.convert ∘
    Cslib.Complexity.Karp.isToVc,
    (Cslib.Complexity.Karp.isPolyTime_isToVc.comp
      DominatingSetSplitGraphs.Reduction.poly_convert).comp poly_convertNetwork,
    reduction_correct⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumCoverageLocation
