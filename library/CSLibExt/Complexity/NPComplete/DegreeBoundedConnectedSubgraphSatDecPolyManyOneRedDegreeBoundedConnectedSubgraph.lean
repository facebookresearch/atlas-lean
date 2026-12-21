/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DegreeBoundedConnectedSubgraphDefs
import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# SAT reduces to degree-bounded connected subgraph

Compose the SAT reduction to undirected Hamiltonian path with the following graph reduction.
Set the degree bound to two and the edge threshold to one. A Hamiltonian path supplies the
selected edges. Conversely, in a connected graph of maximum degree two, a longest simple path
visits every vertex. The one-vertex path maps to a fixed graph with one edge.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DegreeBoundedConnectedSubgraph

open SimpleGraph
open Cslib.Complexity
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyUndelimitIsSome)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Computability (decodeNat encodeNat)

private theorem degree_path_le (n : ℕ) (i : Fin n) : (pathGraph n).degree i ≤ 2 := by
  have hsub : ((pathGraph n).neighborFinset i).image Fin.val ⊆
      ({i.val - 1, i.val + 1} : Finset ℕ) := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    have ha := pathGraph_adj.mp ((mem_neighborFinset _ _ _).mp hk)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [← card_neighborFinset_eq_degree,
    ← Finset.card_image_of_injective _ Fin.val_injective]
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

private theorem edgeGraph_select {n : ℕ} {es : List (ℕ × ℕ)} {H : SimpleGraph (Fin n)}
    (hH : H ≤ edgeGraph n es) :
    ∃ fs : List (ℕ × ℕ), fs.Sublist es ∧ edgeGraph n fs = H := by
  classical
  let keep (a : ℕ × ℕ) := decide (∃ u v : Fin n, (u.val, v.val) = a ∧ H.Adj u v)
  refine ⟨es.filter keep, List.filter_sublist, ?_⟩
  ext u v
  rw [edgeGraph, fromRel_adj]
  constructor
  · rintro ⟨_, huv | hvu⟩
    · obtain ⟨a, b, h, hab⟩ := of_decide_eq_true (List.mem_filter.mp huv).2
      have ha : a = u := Fin.ext (congrArg Prod.fst h)
      have hb : b = v := Fin.ext (congrArg Prod.snd h)
      simpa only [ha, hb] using hab
    · obtain ⟨a, b, h, hab⟩ := of_decide_eq_true (List.mem_filter.mp hvu).2
      have ha : a = v := Fin.ext (congrArg Prod.fst h)
      have hb : b = u := Fin.ext (congrArg Prod.snd h)
      simpa only [ha, hb] using hab.symm
  · intro huv
    have h := (fromRel_adj _ _ _).mp (hH huv)
    refine ⟨huv.ne, h.2.imp (fun he => List.mem_filter.mpr ⟨he, ?_⟩)
      (fun he => List.mem_filter.mpr ⟨he, ?_⟩)⟩
    · exact decide_eq_true ⟨u, v, rfl, huv⟩
    · exact decide_eq_true ⟨v, u, rfl, huv.symm⟩

private theorem span_from_order {n : ℕ} {es : List (ℕ × ℕ)} (hn : 2 ≤ n)
    (h : HamiltonianPathUndirected.HamiltonianPathUndirectedFeasible (n, es)) :
    DegreeBoundedConnectedSubgraphFeasible (n, es, 2, 1) := by
  classical
  obtain ⟨p, hp, hlen, hmem, hstep⟩ := h
  let e : Fin n ≃ Fin n := (finCongr hlen).symm.trans
    (Equiv.ofBijective p.get ⟨List.nodup_iff_injective_get.mp hp, fun v => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (hmem v)
      exact ⟨⟨i, hi⟩, rfl⟩⟩)
  let I := Iso.map e (pathGraph n)
  have hstep' (i j : Fin n) (hij : i.val + 1 = j.val) :
      (edgeGraph n es).Adj (e i) (e j) := by
    obtain ⟨i, hi⟩ := i
    obtain ⟨j, hj⟩ := j
    change i + 1 = j at hij
    subst j
    exact hstep i (by omega)
  have hle : (pathGraph n).map e ≤ edgeGraph n es := by
    intro u v hadj
    obtain ⟨i, rfl⟩ := e.surjective u
    obtain ⟨j, rfl⟩ := e.surjective v
    have hij : (pathGraph n).Adj i j := I.map_adj_iff.mp hadj
    exact (pathGraph_adj.mp hij).elim (hstep' i j) (fun h => (hstep' j i h).symm)
  obtain ⟨fs, hsub, heq⟩ := edgeGraph_select hle
  have hadj : (edgeGraph n fs).Adj (e ⟨0, by omega⟩) (e ⟨1, by omega⟩) := by
    rw [heq]
    exact I.map_adj_iff.mpr (pathGraph_adj.mpr (Or.inl rfl))
  have hpos : 1 ≤ fs.length := by
    cases fs with
    | nil => simp [edgeGraph, fromRel_adj] at hadj
    | cons => simp
  refine ⟨fs, hsub, hpos, ?_, ?_⟩
  · rw [heq]
    exact I.connected_iff.mp (connected_pathGraph.mpr (by omega))
  · intro v
    obtain ⟨i, rfl⟩ := e.surjective v
    have degree_eq_card (G : SimpleGraph (Fin n)) (w : Fin n)
        [Fintype (G.neighborSet w)] : G.degree w = Nat.card (G.neighborSet w) := by
      rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
    have hcard : Nat.card ↑((pathGraph n).neighborSet i) ≤ 2 := by
      rw [← degree_eq_card]
      exact degree_path_le n i
    rw [degree_eq_card, heq]
    exact (Nat.card_congr (I.mapNeighborSet i)).symm.le.trans hcard

private theorem adjacent_three {n : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    {v a b c : Fin n} (ha : H.Adj v a) (hb : H.Adj v b) (hc : H.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ H.degree v := by
  have hsub : ({a, b, c} : Finset (Fin n)) ⊆ H.neighborFinset v := by
    simp [Finset.insert_subset_iff, ha, hb, hc]
  have hcard := Finset.card_triple_eq_three_iff.mpr ⟨hab, hac, hbc⟩
  simpa only [hcard, card_neighborFinset_eq_degree] using Finset.card_le_card hsub

private theorem ordered_of_connected {n : ℕ} {H : SimpleGraph (Fin n)}
    [DecidableRel H.Adj] (hc : H.Connected) (hd : ∀ v, H.degree v ≤ 2) :
    ∃ p : List (Fin n), p.Nodup ∧ p.length = n ∧ (∀ v, v ∈ p) ∧
      ∀ j (hj : j + 1 < p.length), H.Adj (p[j]'(by omega)) (p[j + 1]'hj) := by
  classical
  let instLocalAuto1 := hc.nonempty
  obtain ⟨s, t, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length H
  have close (x y : Fin n) (hx : x ∈ p.support) (hxy : H.Adj x y) : y ∈ p.support := by
    by_contra hy
    have hs : x ≠ s := by
      rintro rfl
      exact (Nat.not_succ_le_self _) (hmax _ _ (.cons hxy.symm p) (hp.cons hy))
    have ht : x ≠ t := by
      rintro rfl
      have hlong := hmax _ _ (p.concat hxy) (hp.concat hy hxy)
      rw [Walk.length_concat] at hlong
      omega
    obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    have hlo : j ≠ 0 := fun h => hs (h ▸ p.getVert_zero)
    have hhi : j ≠ p.length := fun h => ht (h ▸ p.getVert_length)
    let a := p.getVert (j - 1)
    let b := p.getVert (j + 1)
    have hprev : H.Adj (p.getVert j) a := by
      have h := p.adj_getVert_succ (i := j - 1) (by omega)
      have he : j - 1 + 1 = j := by omega
      simpa only [he] using h.symm
    have hnext : H.Adj (p.getVert j) b := p.adj_getVert_succ (by omega)
    have hab : a ≠ b := by
      intro he
      have hleft : j - 1 ≤ p.length := by omega
      have hright : j + 1 ≤ p.length := by omega
      have he' := hp.getVert_injOn hleft hright he
      omega
    have hay : a ≠ y := fun h => hy (h ▸ p.getVert_mem_support (j - 1))
    have hby : b ≠ y := fun h => hy (h ▸ p.getVert_mem_support (j + 1))
    have hthree := adjacent_three hprev hnext hxy hab hay hby
    exact (by omega : ¬3 ≤ 2) (hthree.trans (hd _))
  have hall (x : Fin n) : x ∈ p.support := by
    have reach := (reachable_iff_reflTransGen s x).mp (hc s x)
    induction reach with
    | refl => exact p.start_mem_support
    | tail _ hxy ih => exact close _ _ ih hxy
  have hlen : p.support.length = n := by
    have he : p.support.toFinset = Finset.univ := Finset.eq_univ_of_forall
      (fun v => List.mem_toFinset.mpr (hall v))
    simpa [List.toFinset_card_of_nodup hp.support_nodup] using congrArg Finset.card he
  refine ⟨p.support, hp.support_nodup, hlen, hall, fun j hj => ?_⟩
  simpa only [Walk.support_getElem_eq_getVert] using
    p.adj_getVert_succ (i := j) (by rw [Walk.length_support] at hj; omega)

private theorem acceptance_iff (n : ℕ) (es : List (ℕ × ℕ)) :
    (HamiltonianPathUndirected.WellFormed (n, es) ∧
      HamiltonianPathUndirected.HamiltonianPathUndirectedFeasible (n, es)) ↔
    (n = 1 ∧ es = []) ∨ (WellFormed (n, es, 2, 1) ∧
      DegreeBoundedConnectedSubgraphFeasible (n, es, 2, 1)) := by
  classical
  constructor
  · rintro ⟨hw, hp⟩
    have hn : 0 < n := hw.1
    by_cases h : n = 1
    · subst n
      left
      refine ⟨rfl, List.eq_nil_iff_forall_not_mem.mpr fun e he => ?_⟩
      obtain ⟨ha, hb, hne, _⟩ := hw.2.2 e he
      exact hne (by dsimp at ha hb; omega)
    · have h2 : 2 ≤ n := by omega
      have hf := span_from_order h2 hp
      have he : 1 ≤ es.length := by
        obtain ⟨fs, hs, hk, _, _⟩ := hf
        exact hk.trans hs.length_le
      exact Or.inr ⟨⟨hw.2, h2, Nat.one_pos, he⟩, hf⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hw, hf⟩)
    · refine ⟨by simp [HamiltonianPathUndirected.WellFormed], [0], by simp, rfl, ?_, ?_⟩
      · intro v
        exact List.mem_singleton.mpr (Subsingleton.elim _ _)
      · intro j hj
        simp at hj
    · obtain ⟨fs, hsub, _, hc, hd⟩ := hf
      have hn : 2 ≤ n := hw.2.1
      obtain ⟨p, hp, hlen, hmem, ha⟩ := ordered_of_connected hc hd
      refine ⟨⟨by dsimp; omega, hw.1⟩, p, hp, hlen, hmem, fun j hj => ?_⟩
      have hj' := (fromRel_adj _ _ _).mp (ha j hj)
      exact (fromRel_adj _ _ _).mpr
        ⟨hj'.1, hj'.2.imp (fun he => hsub.subset he) (fun he => hsub.subset he)⟩

private def fixedYes : DegreeBoundedConnectedSubgraphInstance := (2, [(0, 1)], 2, 1)

private theorem fixedYes_accepted : degreeBoundedConnectedSubgraphDec (bitEncode fixedYes) =
    true := by
  classical
  rw [degreeBoundedConnectedSubgraphDec, bitDecode_bitEncode, decide_eq_true_eq]
  apply Or.resolve_left ((acceptance_iff 2 [(0, 1)]).mp ?_) (by simp)
  refine ⟨by simp [HamiltonianPathUndirected.WellFormed], [0, 1], by decide, rfl, ?_, ?_⟩
  · intro v
    fin_cases v <;> decide
  · intro j hj
    have h : j = 0 := by simpa using hj
    subst j
    apply (fromRel_adj _ _ _).mpr
    change (0 : Fin 2) ≠ 1 ∧ ((0, 1) ∈ [(0, 1)] ∨ (1, 0) ∈ [(0, 1)])
    decide

private def singletonCode (p r : List Bool) : Bool :=
  decide (decodeNat p = 1) && r.isEmpty

private def addBounds (x : List Bool) : List Bool :=
  if (undelimit x).isSome then
    if singletonCode (firstFrame x) (afterFrame x) then bitEncode fixedYes
    else delimit (firstFrame x) ++ (delimit (afterFrame x) ++ bitEncode ((2, 1) : ℕ × ℕ))
  else []

private theorem addBounds_poly : IsPolyTime addBounds := by
  unfold addBounds singletonCode
  refine polyIte polyUndelimitIsSome (polyIte ?_ (polyConst _) ?_) (polyConst _)
  · have h := polyNatEq polyFirstFrame (polyConst (encodeNat 1))
    simpa only [Computability.decode_encodeNat, Function.comp_apply] using
      MetaMathlibExt.ComplexityTheory.IsPolyTime.combine (· && ·) h
        (polyAfterFrame.comp polyIsEmpty)
  · exact polyPack polyFirstFrame (polyPack polyAfterFrame (polyConst _))

private theorem addBounds_correct (x : List Bool) :
    HamiltonianPathUndirected.hamiltonianPathUndirectedDec x =
      degreeBoundedConnectedSubgraphDec (addBounds x) := by
  classical
  cases hx : undelimit x with
  | none =>
    simp [HamiltonianPathUndirected.hamiltonianPathUndirectedDec, addBounds, hx,
      degreeBoundedConnectedSubgraphDec, bitDecode_prod_eq, undelimit]
  | some pr =>
    obtain ⟨p, r⟩ := pr
    obtain rfl := (Cslib.CookLevin.undelimit_eq_some_iff x p r).mp hx
    have hnat : bitDecode (α := ℕ) p = some (decodeNat p) := rfl
    simp only [addBounds, undelimit_delimit, Option.isSome_some, ite_true, firstFrame_delimit,
      afterFrame_delimit]
    by_cases h : singletonCode p r = true
    · obtain ⟨hp, hr⟩ : decodeNat p = 1 ∧ r = [] := by simpa [singletonCode] using h
      have hempty : bitDecode (α := List (ℕ × ℕ)) [] = some [] := rfl
      rw [ite_eq_left h, fixedYes_accepted]
      simp only [HamiltonianPathUndirected.hamiltonianPathUndirectedDec, bitDecode_prod_eq,
        undelimit_delimit, hnat, hr, hp, hempty, Option.bind_some, Option.map_some,
        decide_eq_true_eq]
      exact (acceptance_iff 1 []).mpr (Or.inl ⟨rfl, rfl⟩)
    · rw [ite_eq_right h, HamiltonianPathUndirected.hamiltonianPathUndirectedDec,
        degreeBoundedConnectedSubgraphDec]
      have htail : bitDecode (α := List (ℕ × ℕ) × ℕ × ℕ)
          (delimit r ++ bitEncode ((2, 1) : ℕ × ℕ)) =
          (bitDecode (α := List (ℕ × ℕ)) r).map (fun es => (es, 2, 1)) := by
        rw [bitDecode_prod_eq, undelimit_delimit, Option.bind_some, bitDecode_bitEncode]
        cases bitDecode (α := List (ℕ × ℕ)) r <;> rfl
      rw [bitDecode_prod_eq (β := List (ℕ × ℕ)), bitDecode_prod_eq (β := List (ℕ × ℕ) × ℕ × ℕ)]
      simp only [undelimit_delimit, hnat, Option.bind_some, htail]
      cases he : bitDecode (α := List (ℕ × ℕ)) r with
      | none => rfl
      | some es =>
        simp only [Option.map_some]
        rw [Bool.eq_iff_iff]
        simp only [decide_eq_true_eq]
        refine (acceptance_iff _ _).trans (or_iff_right_of_imp fun ⟨hp, hr⟩ => ?_)
        subst es
        have hnil : r = [] := by
          have he' : (undelimitBlocks r).bind (List.mapM (bitDecode (α := ℕ × ℕ))) =
              some [] := he
          obtain ⟨bs, hb', hm⟩ := Option.bind_eq_some_iff.mp he'
          cases List.mapM_eq_some_iff_forall₂.mp hm
          exact Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb'
        exact (h (by simp [singletonCode, hp, hnil])).elim

/-- **SAT reduces to DEGREE-BOUNDED CONNECTED SUBGRAPH.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT26]; Yannakakis (1978),
Theorem 9; Yannakakis (1981). -/
public theorem satDec_polyManyOneRed_degreeBoundedConnectedSubgraph :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec degreeBoundedConnectedSubgraphDec := by
  exact PolyManyOneRed.trans
    HamiltonianPathUndirected.satDec_polyManyOneRed_hamiltonianPathUndirected
    ⟨addBounds, addBounds_poly, addBounds_correct⟩

end MetaMathlibExt.Complexity.NPComplete.DegreeBoundedConnectedSubgraph
