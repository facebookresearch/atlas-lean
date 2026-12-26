/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BandwidthTreesMaxDegreeThreeDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Color
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.NPComplete.TreeMinorContainmentMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Tactic.Linarith

/-!
# BANDWIDTH for trees of maximum degree 3 belongs to NP

This module proves `bandwidthTreesMaxDegreeThree_mem_NP` for BANDWIDTH restricted to trees in
which no vertex has degree exceeding `3`, defined in
`CSLibExt.Complexity.NPComplete.BandwidthTreesMaxDegreeThreeDefs`. Membership in NP is derived
here; the references below are credited for the problem statement only.

Certificate: a pair `(C, R)` of a GRAPH COLORING certificate `C` for the instance `(n, E, n)` of
`GraphColoring.Verification.ok`, and a list `R` of vertex records
`(v, p, p + K, d, u, L)`, one for each vertex `v < n` in increasing order of `v`: the position `p`
of `v` in the ordering, the sum `p + K`, a depth `d`, a vertex `u` adjacent to `v` (ignored for
`v = 0`), and a list `L` of at most three edges of `E` containing every edge with endpoint `v`.

## References

* [M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979) (problem GT40, BANDWIDTH)][garey1979computers]
  (not read; unverified).
* [M. R. Garey, R. L. Graham, D. S. Johnson and D. E. Knuth, *Complexity results for bandwidth
  minimization*, SIAM Journal on Applied Mathematics 34(3) (1978),
  477-495][garey1978complexity] (not read; unverified).
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.BandwidthTreesMaxDegreeThree

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MaximumLeafSpanningTree (ascending ascending_iff mem_of_pairwise gcInst gcCheck_eq
  frameCountEq_cons_nil pairEqRaw pairEqRaw_eq inListRaw keyLtRaw decode_shift
  length_encode_list_le)
open MaximumWeightConnectedSubgraph (polyNatAdd size_decodeNat_le)
open Bandwidth (BandwidthInstance)

/-! ### The check on decoded certificates -/

-- A vertex record `(v, p, s, d, u, L)`: vertex, position, `p + K`, depth, neighbor towards the
-- vertex `0`, and the edges with endpoint `v`.
private abbrev Rec := ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ)

private abbrev Cert := List (ℕ × ℕ) × List Rec

-- The edge `f` joins the vertex of `ρ` to its neighbor towards `0`.
private def joins (ρ : Rec) (f : ℕ × ℕ) : Bool :=
  decide (f.1 = ρ.1) && decide (f.2 = ρ.2.2.2.2.1) ||
    decide (f.1 = ρ.2.2.2.2.1) && decide (f.2 = ρ.1)

-- The record `σ` belongs to the neighbor of `ρ` and has smaller depth.
private def lower (ρ σ : Rec) : Bool :=
  decide (σ.1 = ρ.2.2.2.2.1) && decide (σ.2.2.2.1 < ρ.2.2.2.1)

-- The vertex of `ρ` is `0`, or it has an edge to a vertex of smaller depth.
private def rooted (E : List (ℕ × ℕ)) (R : List Rec) (ρ : Rec) : Bool :=
  decide (ρ.1 = 0) || (E.any (joins ρ) && R.any (lower ρ))

-- At most three listed edges, and every edge with endpoint `v` is listed.
private def slotted (E : List (ℕ × ℕ)) (ρ : Rec) : Bool :=
  !decide (3 < ρ.2.2.2.2.2.length) &&
    E.all fun e => !(decide (e.1 = ρ.1) || decide (e.2 = ρ.1)) ||
      ρ.2.2.2.2.2.any fun f => decide (e = f)

-- Equal positions only for equal vertices.
private def apart (ρ σ : Rec) : Bool := !decide (ρ.2.1 = σ.2.1) || decide (ρ.1 = σ.1)

-- For an edge `(v, w)`, the positions differ by at most `K`, read off the stored sums.
private def near (E : List (ℕ × ℕ)) (ρ σ : Rec) : Bool :=
  !(E.any fun f => decide (ρ.1 = f.1) && decide (σ.1 = f.2)) ||
    !decide (σ.2.2.1 < ρ.2.1) && !decide (ρ.2.2.1 < σ.2.1)

private def check (i : BandwidthInstance) (c : Cert) : Bool :=
  GraphColoring.Verification.ok i.1 i.1 i.2.1 c.1 && decide (i.2.1.length + 1 = i.1) &&
    decide (c.2.length = i.1) && ascending (·.1) c.2 (i.1, 0, 0, 0, 0, []) &&
    c.2.all (fun ρ => decide (ρ.2.1 < i.1)) &&
    c.2.all (fun ρ => decide (ρ.2.1 + i.2.2 = ρ.2.2.1)) &&
    c.2.all (fun ρ => c.2.all (apart ρ)) && c.2.all (rooted i.2.1 c.2) &&
    c.2.all (fun ρ => c.2.all (near i.2.1 ρ)) && c.2.all (slotted i.2.1) &&
    !decide (i.2.2 = 0) && !decide (i.1 < i.2.2)

/-! ### Graph facts for simple edge lists -/

-- The edges of the graph correspond to the entries of a simple edge list.
private theorem card_edgeSet {i : BandwidthInstance} (h : Bandwidth.WellFormed i) :
    Nat.card (Graph i).edgeSet = i.2.1.length :=
  TreeMinorContainment.card_edgeSet_edgeGraph h.1 h.2

-- The other endpoint of an edge with endpoint `v`.
private def other (v : ℕ) (e : ℕ × ℕ) : ℕ := if e.1 = v then e.2 else e.1

open Classical in
-- Every neighbor of `v` is the other endpoint of a listed edge with endpoint `v`.
private theorem degree_le {i : BandwidthInstance} (v : Fin i.1) {L : List (ℕ × ℕ)}
    (hL : ∀ e ∈ i.2.1, (e.1 = v.val ∨ e.2 = v.val) → e ∈ L) :
    (Graph i).degree v ≤ L.length := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  calc ((Graph i).neighborFinset v).card =
        (((Graph i).neighborFinset v).map Fin.valEmbedding).card := by simp
    _ ≤ (L.map (other v)).toFinset.card := by
      apply Finset.card_le_card
      intro a ha
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp ha
      have hadj : (Graph i).Adj v w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
      have hne : v.val ≠ w.val := fun h => hadj.1 (Fin.ext h)
      simp only [List.mem_toFinset, List.mem_map, Fin.valEmbedding_apply]
      rcases hadj.2 with h | h
      · exact ⟨_, hL _ h (.inl rfl), by simp [other]⟩
      · exact ⟨_, hL _ h (.inr rfl), by simp [other, Ne.symm hne]⟩
    _ ≤ (L.map (other v)).length := List.toFinset_card_le _
    _ = L.length := List.length_map _

open Classical in
-- On a simple edge list, distinct edges with endpoint `v` have distinct other endpoints, each a
-- neighbor of `v`.
private theorem length_le_degree {i : BandwidthInstance} (h : Bandwidth.WellFormed i)
    (v : Fin i.1) :
    (i.2.1.filter fun e => decide (e.1 = v.val) || decide (e.2 = v.val)).length ≤
      (Graph i).degree v := by
  classical
  obtain ⟨hnd, hE⟩ := h
  set L := i.2.1.filter fun e => decide (e.1 = v.val) || decide (e.2 = v.val)
  have hmem : ∀ e ∈ L, e ∈ i.2.1 ∧ (e.1 = v.val ∨ e.2 = v.val) := by
    intro e he
    simpa [L] using he
  have hinj : (L.map (other v)).Nodup := by
    refine (hnd.filter _).map_on fun e he f hf hef => ?_
    obtain ⟨he₁, he₂⟩ := hmem e he
    obtain ⟨hf₁, hf₂⟩ := hmem f hf
    have hev := (hE e he₁).2.2.1
    have hfv := (hE f hf₁).2.2.1
    unfold other at hef
    rcases he₂ with he₂ | he₂ <;> rcases hf₂ with hf₂ | hf₂
    · simp only [he₂, hf₂, ite_true] at hef
      exact Prod.ext (he₂.trans hf₂.symm) hef
    · have : f.1 ≠ v.val := fun h => hfv (h.trans hf₂.symm)
      simp only [he₂, ite_true, this, ite_false] at hef
      exact absurd (show (f.2, f.1) ∈ i.2.1 by rw [hf₂, ← he₂, ← hef]; exact he₁)
        (hE f hf₁).2.2.2
    · have : e.1 ≠ v.val := fun h => hev (h.trans he₂.symm)
      simp only [hf₂, ite_true, this, ite_false] at hef
      exact absurd (show (e.2, e.1) ∈ i.2.1 by rw [he₂, ← hf₂, hef]; exact hf₁)
        (hE e he₁).2.2.2
    · have h₁ : e.1 ≠ v.val := fun h => hev (h.trans he₂.symm)
      have h₂ : f.1 ≠ v.val := fun h => hfv (h.trans hf₂.symm)
      simp only [h₁, h₂, ite_false] at hef
      exact Prod.ext hef (he₂.trans hf₂.symm)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← List.length_map (f := other v),
    ← List.toFinset_card_of_nodup hinj]
  calc (L.map (other v)).toFinset.card ≤
        (((Graph i).neighborFinset v).map Fin.valEmbedding).card := by
        apply Finset.card_le_card
        intro a ha
        simp only [List.mem_toFinset, List.mem_map] at ha
        obtain ⟨e, he, rfl⟩ := ha
        obtain ⟨he₁, he₂⟩ := hmem e he
        obtain ⟨hu, hw, hne, -⟩ := hE e he₁
        simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Fin.valEmbedding_apply]
        rcases he₂ with he₂ | he₂
        · refine ⟨⟨e.2, hw⟩, ⟨fun h => hne (he₂.trans (congrArg Fin.val h)), .inl ?_⟩, ?_⟩
          · simpa [← he₂] using he₁
          · simp [other, he₂]
        · have h₁ : e.1 ≠ v.val := fun h => hne (h.trans he₂.symm)
          refine ⟨⟨e.1, hu⟩, ⟨fun h => h₁ (congrArg Fin.val h).symm, .inr ?_⟩, ?_⟩
          · simpa [← he₂] using he₁
          · simp [other, h₁]
    _ = ((Graph i).neighborFinset v).card := by simp

/-! ### Soundness -/

-- `n` strictly increasing numbers below `n` are `0, …, n - 1`.
private theorem keys_eq {R : List Rec} {n : ℕ}
    (hasc : ascending (·.1) R (n, 0, 0, 0, 0, []) = true) (hlen : R.length = n) :
    R.map (·.1) = List.range n := by
  obtain ⟨-, hp, hb⟩ := ascending_iff.mp hasc
  have hsub : R.map (·.1) ⊆ List.range n := fun a ha => by
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp ha
    exact List.mem_range.mpr (hb ρ hρ)
  have hperm := (List.subperm_of_subset (hp.imp ne_of_lt) hsub).perm_of_length_le
    (by simp [hlen])
  exact hperm.eq_of_pairwise (fun a b _ _ h₁ h₂ => absurd (h₁.trans h₂) (lt_irrefl a)) hp
    List.pairwise_lt_range

-- The record at index `v` is the record of the vertex `v`.
private theorem vertex_getElem {R : List Rec} {n : ℕ} (hk : R.map (·.1) = List.range n)
    {v : ℕ} (hv : v < R.length) : R[v].1 = v := by
  have hn : R.length = n := by simpa using congrArg List.length hk
  have h := congrArg (fun l : List ℕ => l[v]?) hk
  simp only [List.getElem?_map, List.getElem?_eq_getElem hv, Option.map_some,
    List.getElem?_range (hn ▸ hv)] at h
  exact Option.some.inj h

-- An injective map `Fin n → Fin n` is the position map of a permutation of `0, …, n - 1`.
private theorem layout {n : ℕ} (pos : Fin n → Fin n) (hinj : Function.Injective pos) :
    ∃ perm : List ℕ, perm.Perm (List.range n) ∧ ∀ v : Fin n, perm.idxOf v.val = (pos v).val := by
  let e := Equiv.ofBijective pos ⟨hinj, Finite.surjective_of_injective hinj⟩
  let perm := List.ofFn fun j : Fin n => (e.symm j).val
  have hnd : perm.Nodup :=
    List.nodup_ofFn.mpr (Fin.val_injective.comp e.symm.injective)
  refine ⟨perm, ?_, fun v => ?_⟩
  · have hsub : perm ⊆ List.range n := fun a ha => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      exact List.mem_range.mpr (e.symm j).isLt
    exact (List.subperm_of_subset hnd hsub).perm_of_length_le (by simp [perm])
  · have hlt : (pos v).val < perm.length := by simp [perm]
    have hget : perm[(pos v).val] = v.val := by
      simp only [perm, List.getElem_ofFn]
      exact congrArg Fin.val (e.symm_apply_apply v)
    rw [← hget, hnd.idxOf_getElem]

-- A passing certificate gives a well-formed feasible instance.
private theorem sound {i : BandwidthInstance} {c : Cert} (h : check i c = true) :
    WellFormed i ∧ Bandwidth.BandwidthFeasible i := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨C, R⟩ := c
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hC, hE⟩, hR⟩, hasc⟩, hpos⟩, hsum⟩, hapart⟩, hroot⟩, hnear⟩, hslot⟩, hK0⟩,
    hKn⟩ := h
  have hbw : Bandwidth.WellFormed (n, E, K) := (GraphColoring.Verification.sound hC).1
  have hk := keys_eq hasc hR
  let rec_ (v : Fin n) : Rec := R[v.val]'(hR ▸ v.isLt)
  have mem (v : Fin n) : rec_ v ∈ R := List.getElem_mem _
  have vert (v : Fin n) : (rec_ v).1 = v.val := vertex_getElem hk _
  -- Positions form an injective map.
  let pos (v : Fin n) : Fin n := ⟨(rec_ v).2.1, hpos _ (mem v)⟩
  have hinj : Function.Injective pos := by
    intro a b hab
    have h := hapart _ (mem a) _ (mem b)
    simp only [apart, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at h
    rcases h with h | h
    · exact absurd (congrArg Fin.val hab) h
    · exact Fin.ext ((vert a).symm.trans (h.trans (vert b)))
  have hn : 0 < n := by omega
  -- Every vertex reaches `0` along records of decreasing depth.
  have reach : ∀ d, ∀ v : Fin n, (rec_ v).2.2.2.1 = d →
      (Graph (n, E, K)).Reachable ⟨0, hn⟩ v := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro v hd
      have h := hroot _ (mem v)
      simp only [rooted, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
        List.any_eq_true] at h
      rcases h with h0 | ⟨⟨f, hf, hj⟩, σ, hσ, hl⟩
      · rw [show v = ⟨0, hn⟩ from Fin.ext ((vert v).symm.trans h0)]
      · obtain ⟨j, hj', rfl⟩ := List.mem_iff_getElem.mp hσ
        simp only [lower, Bool.and_eq_true, decide_eq_true_eq] at hl
        have hjv := vertex_getElem hk hj'
        let w : Fin n := ⟨j, hR ▸ hj'⟩
        have hw : rec_ w = R[j] := rfl
        have hrw : (Graph (n, E, K)).Reachable ⟨0, hn⟩ w :=
          ih _ (hd ▸ hl.2) w (by rw [hw])
        have hfE := hbw.2 f hf
        simp only [joins, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hj
        have hadj : (Graph (n, E, K)).Adj w v := by
          change w ≠ v ∧ ((w.val, v.val) ∈ E ∨ (v.val, w.val) ∈ E)
          have hwv : w.val = (rec_ v).2.2.2.2.1 := hjv.symm.trans hl.1
          rcases hj with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
          · have he : f = (v.val, w.val) := Prod.ext (h₁.trans (vert v)) (h₂.trans hwv.symm)
            refine ⟨fun h => hfE.2.2.1 ?_, .inr (he ▸ hf)⟩
            rw [he, h]
          · have he : f = (w.val, v.val) := Prod.ext (h₁.trans hwv.symm) (h₂.trans (vert v))
            refine ⟨fun h => hfE.2.2.1 ?_, .inl (he ▸ hf)⟩
            rw [he, h]
        exact hrw.trans hadj.reachable
  have hconn : (Graph (n, E, K)).Connected := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact ⟨fun u v => (reach _ u rfl).symm.trans (reach _ v rfl)⟩
  refine ⟨⟨hbw, ?_, fun v => ?_, Nat.pos_of_ne_zero hK0, Nat.le_of_not_lt hKn⟩, ?_⟩
  · refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, ?_⟩
    rw [card_edgeSet hbw, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact hE
  · have h := hslot _ (mem v)
    simp only [slotted, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      List.all_eq_true, Bool.or_eq_true, Bool.or_eq_false_iff, decide_eq_true_eq,
      List.any_eq_true] at h
    obtain ⟨hl, hcov⟩ := h
    refine (degree_le v fun e he hev => ?_).trans (Nat.le_of_not_lt hl)
    rcases hcov e he with h | ⟨f, hf, rfl⟩
    · rw [vert v] at h
      exact absurd hev (by tauto)
    · exact hf
  · obtain ⟨perm, hperm, hidx⟩ := layout pos hinj
    refine ⟨perm, hperm, fun e he => ?_⟩
    obtain ⟨ha, hb, -⟩ := hbw.2 e he
    let a : Fin n := ⟨e.1, ha⟩
    let b : Fin n := ⟨e.2, hb⟩
    have h := hnear _ (mem a) _ (mem b)
    simp only [near, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
      decide_eq_false_iff_not, List.any_eq_false, decide_eq_true_eq, not_and] at h
    have hsa := hsum _ (mem a)
    have hsb := hsum _ (mem b)
    change Nat.dist (perm.idxOf a.val) (perm.idxOf b.val) ≤ K
    rw [hidx a, hidx b]
    change Nat.dist (rec_ a).2.1 (rec_ b).2.1 ≤ K
    rcases h with h | ⟨h₁, h₂⟩
    · exact absurd (vert b) (h e he (vert a))
    · simp only [Nat.dist]
      omega

/-! ### Completeness -/

-- The certificate of a feasible tree: positions from the ordering, depths from the vertex `0`,
-- and the edges at each vertex.
private theorem complete {i : BandwidthInstance} (hw : WellFormed i)
    (hf : Bandwidth.BandwidthFeasible i) :
    ∃ c : Cert, check i c = true ∧ c.1.length = i.2.1.length ∧
      (∀ x ∈ c.1, x.1 < 2 * i.2.1.length ∧ x.2 < 2 * i.2.1.length) ∧ c.2.length = i.1 ∧
      ∀ ρ ∈ c.2, ρ.1 < 2 * i.1 ∧ ρ.2.1 < 2 * i.1 ∧ ρ.2.2.1 < 2 * i.1 ∧ ρ.2.2.2.1 < 2 * i.1 ∧
        ρ.2.2.2.2.1 < 2 * i.1 ∧ ρ.2.2.2.2.2.length ≤ 3 ∧
        ∀ f ∈ ρ.2.2.2.2.2, f.1 < 2 * i.1 ∧ f.2 < 2 * i.1 := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hbw, htree, hdeg, hK0, hKn⟩ := hw
  obtain ⟨perm, hperm, hdist⟩ := hf
  dsimp only at hK0 hKn hdist ⊢
  have hcard := SimpleGraph.isTree_iff_connected_and_card.mp htree
  have hE : E.length + 1 = n := by
    have h := hcard.2
    rwa [card_edgeSet hbw, Nat.card_eq_fintype_card, Fintype.card_fin] at h
  have hn : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set G := Graph (n, E, K)
  let root : Fin n := ⟨0, hn⟩
  have hpar : ∀ v : Fin n, v ≠ root → ∃ p, G.Adj v p ∧ G.dist root p + 1 = G.dist root v :=
    fun v hv => SimpleGraph.exists_parent hcard.1 hv
  choose! par hpadj hpdist using hpar
  have mem (v : Fin n) : v.val ∈ perm := hperm.mem_iff.mpr (List.mem_range.mpr v.isLt)
  have idx_lt (v : Fin n) : perm.idxOf v.val < n := by
    simpa only [hperm.length_eq, List.length_range] using List.idxOf_lt_length_of_mem (mem v)
  let mk (v : Fin n) : Rec := (v.val, perm.idxOf v.val, perm.idxOf v.val + K,
    G.dist root v, (par v).val, E.filter fun e => decide (e.1 = v.val) || decide (e.2 = v.val))
  let R := List.ofFn mk
  have hkeys : R.map (·.1) = List.range n :=
    List.ext_getElem (by simp [R]) fun j h₁ h₂ => by simp [R, mk]
  have hgc : GraphColoring.GraphColoringFeasible (n, E, n) := by
    simpa [GraphColoring.GraphColoringFeasible] using
      (GraphColoring.Graph (n, E, n)).colorable_of_fintype
  obtain ⟨C, hC, hClen, hCb⟩ := GraphColoring.Verification.complete (K := n) hbw hgc
  refine ⟨(C, R), ?_, hClen, hCb, by simp [R], ?_⟩
  · simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hC, hE⟩, by simp [R]⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, by omega⟩,
      by omega⟩
    · refine ascending_iff.mpr ⟨?_, ?_, ?_⟩
      · intro h
        have := congrArg List.length hkeys
        simp [R, h] at this
        omega
      · rw [hkeys]
        exact List.pairwise_lt_range
      · intro ρ hρ
        obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hρ
        exact v.isLt
    · intro ρ hρ
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hρ
      exact idx_lt v
    · intro ρ hρ
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hρ
      rfl
    · intro ρ hρ σ hσ
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hρ
      obtain ⟨w, rfl⟩ := List.mem_ofFn.mp hσ
      simp only [apart, mk, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq]
      by_cases h : perm.idxOf v.val = perm.idxOf w.val
      · exact .inr ((List.idxOf_inj (mem v)).mp h)
      · exact .inl h
    · intro ρ hρ
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hρ
      simp only [rooted, mk, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
        List.any_eq_true]
      by_cases hv : v = root
      · exact .inl (congrArg Fin.val hv)
      · right
        have hadj := hpadj v hv
        refine ⟨?_, mk (par v), List.mem_ofFn.mpr ⟨_, rfl⟩, ?_⟩
        · rcases hadj.2 with h | h
          · exact ⟨_, h, by simp [joins]⟩
          · exact ⟨_, h, by simp [joins]⟩
        · simp only [lower, mk, Bool.and_eq_true, decide_eq_true_eq, true_and]
          have := hpdist v hv
          omega
    · intro ρ hρ σ hσ
      obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hρ
      obtain ⟨b, rfl⟩ := List.mem_ofFn.mp hσ
      simp only [near, mk, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
        decide_eq_false_iff_not, List.any_eq_false, decide_eq_true_eq, not_and, not_lt]
      by_cases hab : ∃ f ∈ E, a.val = f.1 ∧ b.val = f.2
      · obtain ⟨f, hf, h₁, h₂⟩ := hab
        have hd := hdist f hf
        rw [← h₁, ← h₂] at hd
        simp only [Nat.dist] at hd
        exact .inr ⟨by omega, by omega⟩
      · exact .inl fun f hf h₁ h₂ => hab ⟨f, hf, h₁, h₂⟩
    · intro ρ hρ
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hρ
      simp only [slotted, mk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        not_lt, List.all_eq_true, Bool.or_eq_true, Bool.or_eq_false_iff, decide_eq_true_eq,
        List.any_eq_true]
      refine ⟨(length_le_degree hbw v).trans (hdeg v), fun e he => ?_⟩
      by_cases hev : e.1 = v.val ∨ e.2 = v.val
      · exact .inr ⟨e, by simpa [he] using hev, rfl⟩
      · exact .inl (not_or.mp hev)
  · intro ρ hρ
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hρ
    have hd := MaximumLeafSpanningTree.dist_lt_of_connected hcard.1 root v
    refine ⟨by simp only [mk]; omega, by simp only [mk]; have := idx_lt v; omega,
      by simp only [mk]; have := idx_lt v; omega, by simp only [mk]; omega,
      by simp only [mk]; have := (par v).isLt; omega,
      (length_le_degree hbw v).trans (hdeg v), fun f hf => ?_⟩
    have hfE : f ∈ E := (List.mem_filter.mp hf).1
    have := hbw.2 f hfE
    omega

/-! ### The check on raw bit strings -/

-- The six fields of a raw vertex record.
private def rv (ρ : List Bool) : List Bool := firstFrame ρ
private def rp (ρ : List Bool) : List Bool := firstFrame (afterFrame ρ)
private def rs (ρ : List Bool) : List Bool := firstFrame (afterFrame (afterFrame ρ))
private def rd (ρ : List Bool) : List Bool := firstFrame (afterFrame (afterFrame (afterFrame ρ)))
private def ru (ρ : List Bool) : List Bool :=
  firstFrame (afterFrame (afterFrame (afterFrame (afterFrame ρ))))
private def rL (ρ : List Bool) : List Bool :=
  afterFrame (afterFrame (afterFrame (afterFrame (afterFrame ρ))))

-- `joins`, read on a raw record `ρ` and a raw edge `f`.
private def joinsRaw (ρ f : List Bool) : Bool :=
  decide (decodeNat (firstFrame f) = decodeNat (rv ρ)) &&
      decide (decodeNat (afterFrame f) = decodeNat (ru ρ)) ||
    decide (decodeNat (firstFrame f) = decodeNat (ru ρ)) &&
      decide (decodeNat (afterFrame f) = decodeNat (rv ρ))

-- `lower`, read on two raw records.
private def lowerRaw (ρ σ : List Bool) : Bool :=
  decide (decodeNat (rv σ) = decodeNat (ru ρ)) && decide (decodeNat (rd σ) < decodeNat (rd ρ))

-- `rooted`, read on `delimit E ++ R` and a raw record.
private def rootedRaw (c ρ : List Bool) : Bool :=
  (rv ρ).isEmpty || (anyF joinsRaw ρ (firstFrame c) && anyF lowerRaw ρ (afterFrame c))

-- One edge of `slotted`, read on a raw record and a raw edge.
private def slotEdgeRaw (ρ e : List Bool) : Bool :=
  !(decide (decodeNat (firstFrame e) = decodeNat (rv ρ)) ||
      decide (decodeNat (afterFrame e) = decodeNat (rv ρ))) || inListRaw (rL ρ) e

-- `slotted`, read on raw `E` and a raw record.
private def slottedRaw (E ρ : List Bool) : Bool :=
  !frameLt (encodeNat 3) (rL ρ) && allF slotEdgeRaw ρ E

-- `apart`, read on two raw records.
private def apartRaw (ρ σ : List Bool) : Bool :=
  !decide (decodeNat (rp ρ) = decodeNat (rp σ)) || decide (decodeNat (rv ρ) = decodeNat (rv σ))

private def apartRowRaw (R ρ : List Bool) : Bool := allF apartRaw ρ R

-- `near`, read on `delimit E ++ ρ` and a raw record `σ`.
private def nearPairRaw (c σ : List Bool) : Bool :=
  !inListRaw (firstFrame c) (delimit (rv (afterFrame c)) ++ rv σ) ||
    !decide (decodeNat (rs σ) < decodeNat (rp (afterFrame c))) &&
      !decide (decodeNat (rs (afterFrame c)) < decodeNat (rp σ))

-- All pairs of `near` for one record, read on `delimit E ++ R` and the record.
private def nearRowRaw (c ρ : List Bool) : Bool :=
  allF nearPairRaw (delimit (firstFrame c) ++ ρ) (afterFrame c)

private def posRaw (N ρ : List Bool) : Bool := decide (decodeNat (rp ρ) < decodeNat N)

private def sumRaw (K ρ : List Bool) : Bool :=
  decide (decodeNat (rp ρ) + decodeNat K = decodeNat (rs ρ))

-- The raw record `(n, 0, 0, 0, 0, [])` placed after the last record.
private def tailZeros : List Bool :=
  delimit [] ++ (delimit [] ++ (delimit [] ++ (delimit [] ++ [])))

private def sentinelRec (N : List Bool) : List Bool := delimit N ++ tailZeros

-- The check on the raw fields `N`, `E`, `K` of an instance and `C`, `R` of a certificate.
private def checkFields (N E K C R : List Bool) : Bool :=
  GraphColoring.Verification.gcCheck (gcInst N E) C && frameCountEq N (delimit [] ++ E) &&
    frameCountEq N R && all2 keyLtRaw [] R (afterFrame R ++ delimit (sentinelRec N)) &&
    allF posRaw N R && allF sumRaw K R && allF apartRowRaw R R &&
    allF rootedRaw (delimit E ++ R) R && allF nearRowRaw (delimit E ++ R) R &&
    allF slottedRaw E R && !K.isEmpty && !decide (decodeNat N < decodeNat K)

private def checkRaw (x w : List Bool) : Bool :=
  checkFields (firstFrame x) (firstFrame (afterFrame x)) (afterFrame (afterFrame x))
    (firstFrame w) (afterFrame w)

-- The verifier: the instance and the certificate decode, and the check passes.
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := BandwidthInstance) q.1).isSome && (bitDecode (α := Cert) q.2).isSome &&
    checkRaw q.1 q.2

/-! ### The raw check reads the decoded check -/

private theorem fields {ρw : List Bool} {ρ : Rec} (h : bitDecode ρw = some ρ) :
    decodeNat (rv ρw) = ρ.1 ∧ decodeNat (rp ρw) = ρ.2.1 ∧ decodeNat (rs ρw) = ρ.2.2.1 ∧
      decodeNat (rd ρw) = ρ.2.2.2.1 ∧ decodeNat (ru ρw) = ρ.2.2.2.2.1 ∧
      bitDecode (rL ρw) = some ρ.2.2.2.2.2 := by
  obtain ⟨v, p, t, d, u, L⟩ := ρ
  obtain ⟨h₁, h⟩ := decode_pair_fields h
  obtain ⟨h₂, h⟩ := decode_pair_fields h
  obtain ⟨h₃, h⟩ := decode_pair_fields h
  obtain ⟨h₄, h⟩ := decode_pair_fields h
  obtain ⟨h₅, h₆⟩ := decode_pair_fields h
  exact ⟨Option.some.inj h₁, Option.some.inj h₂, Option.some.inj h₃, Option.some.inj h₄,
    Option.some.inj h₅, h₆⟩

private theorem edge_fields {fw : List Bool} {f : ℕ × ℕ} (h : bitDecode fw = some f) :
    decodeNat (firstFrame fw) = f.1 ∧ decodeNat (afterFrame fw) = f.2 := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  exact ⟨Option.some.inj h₁, Option.some.inj h₂⟩

private theorem decode_sentinelRec (N : List Bool) :
    bitDecode (α := Rec) (sentinelRec N) = some (decodeNat N, 0, 0, 0, 0, []) := by
  simp only [sentinelRec, tailZeros, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
    undelimit_delimit, Option.bind_some]
  rfl

private theorem joinsRaw_eq {ρw fw : List Bool} {ρ : Rec} {f : ℕ × ℕ}
    (hρ : bitDecode ρw = some ρ) (hf : bitDecode fw = some f) : joinsRaw ρw fw = joins ρ f := by
  obtain ⟨h₁, -, -, -, h₅, -⟩ := fields hρ
  obtain ⟨g₁, g₂⟩ := edge_fields hf
  simp only [joinsRaw, joins, h₁, h₅, g₁, g₂]

private theorem lowerRaw_eq {ρw σw : List Bool} {ρ σ : Rec} (hρ : bitDecode ρw = some ρ)
    (hσ : bitDecode σw = some σ) : lowerRaw ρw σw = lower ρ σ := by
  obtain ⟨-, -, -, h₄, h₅, -⟩ := fields hρ
  obtain ⟨g₁, -, -, g₄, -, -⟩ := fields hσ
  simp only [lowerRaw, lower, h₄, h₅, g₁, g₄]

private theorem rootedRaw_eq {Ew Rw ρw : List Bool} {E : List (ℕ × ℕ)} {R : List Rec} {ρ : Rec}
    (hE : bitDecode Ew = some E) (hR : bitDecode Rw = some R) (hρ : bitDecode ρw = some ρ) :
    rootedRaw (delimit Ew ++ Rw) ρw = rooted E R ρ := by
  have hv := (fields hρ).1
  have hempty : (rv ρw).isEmpty = decide (ρ.1 = 0) := by
    rw [← hv, Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq, decodeNat_eq_zero_iff]
  simp only [rootedRaw, rooted, firstFrame_delimit, afterFrame_delimit, hempty]
  rw [anyF_decode hE fun f p hf => joinsRaw_eq hρ hf,
    anyF_decode hR fun σ b hσ => lowerRaw_eq hρ hσ]

private theorem slottedRaw_eq {Ew ρw : List Bool} {E : List (ℕ × ℕ)} {ρ : Rec}
    (hE : bitDecode Ew = some E) (hρ : bitDecode ρw = some ρ) :
    slottedRaw Ew ρw = slotted E ρ := by
  obtain ⟨h₁, -, -, -, -, hL⟩ := fields hρ
  simp only [slottedRaw, slotted, frameLt_decode hL, decode_encodeNat]
  congr 1
  refine allF_decode hE fun e p he => ?_
  obtain ⟨g₁, g₂⟩ := edge_fields he
  simp only [slotEdgeRaw, g₁, g₂, h₁, inListRaw]
  rw [anyF_decode hL fun f q hf => pairEqRaw_eq he hf]

private theorem apartRowRaw_eq {Rw ρw : List Bool} {R : List Rec} {ρ : Rec}
    (hR : bitDecode Rw = some R) (hρ : bitDecode ρw = some ρ) :
    apartRowRaw Rw ρw = R.all (apart ρ) := by
  obtain ⟨h₁, h₂, -⟩ := fields hρ
  refine allF_decode hR fun σw σ hσ => ?_
  obtain ⟨g₁, g₂, -⟩ := fields hσ
  simp only [apartRaw, apart, h₁, h₂, g₁, g₂]

private theorem nearRowRaw_eq {Ew Rw ρw : List Bool} {E : List (ℕ × ℕ)} {R : List Rec} {ρ : Rec}
    (hE : bitDecode Ew = some E) (hR : bitDecode Rw = some R) (hρ : bitDecode ρw = some ρ) :
    nearRowRaw (delimit Ew ++ Rw) ρw = R.all (near E ρ) := by
  obtain ⟨h₁, h₂, h₃, -⟩ := fields hρ
  simp only [nearRowRaw, firstFrame_delimit, afterFrame_delimit]
  refine allF_decode hR fun σw σ hσ => ?_
  obtain ⟨g₁, g₂, g₃, -⟩ := fields hσ
  simp only [nearPairRaw, firstFrame_delimit, afterFrame_delimit, inListRaw, near, h₂, h₃, g₂,
    g₃]
  congr 2
  refine anyF_decode hE fun fw f hf => ?_
  obtain ⟨k₁, k₂⟩ := edge_fields hf
  simp only [pairEqRaw, firstFrame_delimit, afterFrame_delimit, h₁, g₁, k₁, k₂]

private theorem checkFields_eq {N Ew Kw Cw Rw : List Bool} {n K : ℕ} {E C : List (ℕ × ℕ)}
    {R : List Rec} (hN : bitDecode (α := ℕ) N = some n) (hE : bitDecode Ew = some E)
    (hK : bitDecode (α := ℕ) Kw = some K) (hC : bitDecode Cw = some C)
    (hR : bitDecode Rw = some R) :
    checkFields N Ew Kw Cw Rw = check (n, E, K) (C, R) := by
  have hn := Option.some.inj hN
  have hk := Option.some.inj hK
  have hKe : Kw.isEmpty = decide (K = 0) := by
    rw [← hk, Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq, decodeNat_eq_zero_iff]
  simp only [checkFields, check, gcCheck_eq hN hE hC, frameCountEq_cons_nil hE,
    frameCountEq_decode hR, hKe, hn, hk]
  rw [all2_decode (Q := fun a b : Rec => decide (a.1 < b.1)) hR
      (decode_shift hR (decode_sentinelRec N)) fun ρw σw a b ha hb => by
      simp only [keyLtRaw]
      exact congrArg₂ (fun a b => decide (a < b)) (fields ha).1 (fields hb).1,
    allF_decode (Q := fun ρ : Rec => decide (ρ.2.1 < n)) hR fun ρw ρ hρ => by
      simp only [posRaw, (fields hρ).2.1, hn],
    allF_decode (Q := fun ρ : Rec => decide (ρ.2.1 + K = ρ.2.2.1)) hR fun ρw ρ hρ => by
      simp only [sumRaw, (fields hρ).2.1, (fields hρ).2.2.1, hk],
    allF_decode hR fun ρw ρ hρ => apartRowRaw_eq hR hρ,
    allF_decode hR fun ρw ρ hρ => rootedRaw_eq hE hR hρ,
    allF_decode hR fun ρw ρ hρ => nearRowRaw_eq hE hR hρ,
    allF_decode hR fun ρw ρ hρ => slottedRaw_eq hE hρ, hn]
  rfl

private theorem checkRaw_eq {x w : List Bool} {i : BandwidthInstance} {c : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : checkRaw x w = check i c := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨C, R⟩ := c
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hx₁
  obtain ⟨hC, hR⟩ := decode_pair_fields hw
  exact checkFields_eq hN hE hK hC hR

/-! ### The verifier is polynomial-time -/

private theorem polyRv {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun s => rv (g s) := hg.comp polyFirstFrame

private theorem polyRp {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun s => rp (g s) := (hg.comp polyAfterFrame).comp polyFirstFrame

private theorem polyRs {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun s => rs (g s) :=
  ((hg.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame

private theorem polyRd {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun s => rd (g s) :=
  (((hg.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame

private theorem polyRu {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun s => ru (g s) :=
  ((((hg.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame).comp
    polyAfterFrame).comp polyFirstFrame

private theorem polyRL {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun s => rL (g s) :=
  ((((hg.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame).comp
    polyAfterFrame).comp polyAfterFrame

private theorem polyCheckFields {N E K C R : List Bool → List Bool}
    (hN : IsPolyTime N) (hE : IsPolyTime E) (hK : IsPolyTime K) (hC : IsPolyTime C)
    (hR : IsPolyTime R) :
    IsPolyTime fun s => checkFields (N s) (E s) (K s) (C s) (R s) := by
  have ff := polyFirstFrame
  have af := polyAfterFrame
  have dl := Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit
  have app := @Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend
  have cst := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst
  have peq : IsPolyTime fun s => pairEqRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (ff.comp ff) (af.comp ff)) (polyNatEq (ff.comp af) (af.comp af))
  have hJoins : IsPolyTime fun s => joinsRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (af.comp ff) (polyRv ff)) (polyNatEq (af.comp af) (polyRu ff)))
      (combine Bool.and (polyNatEq (af.comp ff) (polyRu ff)) (polyNatEq (af.comp af) (polyRv ff)))
  have hLower : IsPolyTime fun s => lowerRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (polyRv af) (polyRu ff)) (polyNatLt (polyRd af) (polyRd ff))
  have hRooted : IsPolyTime fun s => rootedRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or ((polyRv af).comp polyIsEmpty)
      (combine Bool.and (polyAnyF hJoins af (ff.comp ff)) (polyAnyF hLower af (ff.comp af)))
  have hSlotEdge : IsPolyTime fun s => slotEdgeRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (polyNotB (combine Bool.or (polyNatEq (af.comp ff) (polyRv ff))
        (polyNatEq (af.comp af) (polyRv ff))))
      (polyAnyF peq af (polyRL ff))
  have hSlotted : IsPolyTime fun s => slottedRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNotB (polyFrameLt (cst (encodeNat 3)) (polyRL af)))
      (polyAllF hSlotEdge af ff)
  have hApart : IsPolyTime fun s => apartRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatEq (polyRp ff) (polyRp af)))
      (polyNatEq (polyRv ff) (polyRv af))
  have hApartRow : IsPolyTime fun s => apartRowRaw (firstFrame s) (afterFrame s) :=
    polyAllF hApart af ff
  have hNearPair : IsPolyTime fun s => nearPairRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (polyNotB (polyAnyF peq (polyPack (polyRv (ff.comp af)) (polyRv af)) (ff.comp ff)))
      (combine Bool.and (polyNotB (polyNatLt (polyRs af) (polyRp (ff.comp af))))
        (polyNotB (polyNatLt (polyRs (ff.comp af)) (polyRp af))))
  have hNearRow : IsPolyTime fun s => nearRowRaw (firstFrame s) (afterFrame s) :=
    polyAllF hNearPair (polyPack (ff.comp ff) af) (ff.comp af)
  have hPos : IsPolyTime fun s => posRaw (firstFrame s) (afterFrame s) :=
    polyNatLt (polyRp af) ff
  have hSum : IsPolyTime fun s => sumRaw (firstFrame s) (afterFrame s) :=
    polyNatAdd (polyRp af) ff (polyRs af)
  have klt : IsPolyTime fun s => keyLtRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatLt ((af.comp ff).comp ff) ((af.comp af).comp ff)
  have gcp := GraphColoring.Verification.isPolyTime_gcCheck
  have gc₁ := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair
    (app (app (hN.comp dl) (hE.comp dl)) hN) hC).comp gcp
  have cntE := polyFrameCountEq hN (app (cst (delimit [])) hE)
  have cntR := polyFrameCountEq hN hR
  have asc := polyAll2 klt (cst []) hR
    (app (hR.comp af) ((app (hN.comp dl) (cst tailZeros)).comp dl))
  have pos₁ := polyAllF hPos hN hR
  have sum₁ := polyAllF hSum hK hR
  have apart₁ := polyAllF hApartRow hR hR
  have root₁ := polyAllF hRooted (app (hE.comp dl) hR) hR
  have near₁ := polyAllF hNearRow (app (hE.comp dl) hR) hR
  have slot₁ := polyAllF hSlotted hE hR
  have k₀ := polyNotB (hK.comp polyIsEmpty)
  have kₙ := polyNotB (polyNatLt hN hK)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and (combine Bool.and (combine Bool.and gc₁ cntE) cntR) asc) pos₁) sum₁)
        apart₁) root₁) near₁) slot₁) k₀) kₙ

private theorem polyVerify : IsPolyTime verify := by
  have ff := polyFirstFrame
  have af := polyAfterFrame
  have unf : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have inX := ff.comp unf
  have inW := af.comp unf
  have dpair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have dinst : PolyDecodable BandwidthInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list dpair)
      polyDecodable_nat)
  have dcert : PolyDecodable Cert :=
    polyDecodable_prod (polyDecodable_list dpair) (polyDecodable_list
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
          (polyDecodable_prod polyDecodable_nat (polyDecodable_list dpair)))))))
  have raw := polyCheckFields (inX.comp ff) ((inX.comp af).comp ff) ((inX.comp af).comp af)
    (inW.comp ff) (inW.comp af)
  have h := combine Bool.and (combine Bool.and (dinst _ inX) (dcert _ inW)) raw
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  rcases q with ⟨x, w⟩
  have henc : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [henc, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify, checkRaw]

/-! ### Certificate length -/

private theorem length_encode_rec_le (ρ : Rec) {M : ℕ} (h₁ : ρ.1 < M) (h₂ : ρ.2.1 < M)
    (h₃ : ρ.2.2.1 < M) (h₄ : ρ.2.2.2.1 < M) (h₅ : ρ.2.2.2.2.1 < M)
    (h₆ : ρ.2.2.2.2.2.length ≤ 3) (h₇ : ∀ f ∈ ρ.2.2.2.2.2, f.1 < M ∧ f.2 < M) :
    (bitEncode ρ).length ≤ 34 * M + 14 := by
  have sz : ∀ a : ℕ, a < M → a.size ≤ M := fun a ha =>
    Nat.size_le.2 (ha.trans Nat.lt_two_pow_self)
  have hL : (bitEncode ρ.2.2.2.2.2).length ≤ ρ.2.2.2.2.2.length * (2 * (4 * M + 1) + 1) :=
    length_encode_list_le _ fun f hf => by
      have := BinaryNatEncoding.bitEncode_pair_nat_length_le f
      have := sz _ (h₇ f hf).1
      have := sz _ (h₇ f hf).2
      omega
  change (delimit (bitEncode ρ.1) ++ (delimit (bitEncode ρ.2.1) ++ (delimit (bitEncode ρ.2.2.1) ++
    (delimit (bitEncode ρ.2.2.2.1) ++ (delimit (bitEncode ρ.2.2.2.2.1) ++
      bitEncode ρ.2.2.2.2.2))))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have s₁ := sz _ h₁
  have s₂ := sz _ h₂
  have s₃ := sz _ h₃
  have s₄ := sz _ h₄
  have s₅ := sz _ h₅
  have : ρ.2.2.2.2.2.length * (2 * (4 * M + 1) + 1) ≤ 3 * (2 * (4 * M + 1) + 1) :=
    Nat.mul_le_mul_right _ h₆
  omega

private theorem cert_short {x : List Bool} {n K : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, E, K)) {c : Cert} (hc₁ : c.1.length = E.length)
    (hcb : ∀ y ∈ c.1, y.1 < 2 * E.length ∧ y.2 < 2 * E.length) (hn : E.length + 1 = n)
    (hR : c.2.length = n) (hρ : ∀ ρ ∈ c.2, (bitEncode ρ).length ≤ 34 * (2 * n) + 14) :
    (bitEncode c).length ≤ (Polynomial.C 400 * (Polynomial.X + 1) ^ 2).eval x.length := by
  have hE : E.length ≤ x.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
  have h₁ := GraphColoring.Verification.witness_length_le c.1 (2 * E.length) hcb
  have h₂ := length_encode_list_le c.2 hρ
  change (delimit (bitEncode c.1) ++ bitEncode c.2).length ≤ _
  simp only [List.length_append, length_delimit, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  rw [hc₁] at h₁
  rw [hR] at h₂
  have hn' : n ≤ x.length + 1 := by omega
  nlinarith

/-- **BANDWIDTH for trees of maximum degree 3 belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
theorem bandwidthTreesMaxDegreeThree_mem_NP :
    bandwidthTreesMaxDegreeThreeDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 400 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := BandwidthInstance) x with
  | none => simp [bandwidthTreesMaxDegreeThreeDec, hx, verify]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [bandwidthTreesMaxDegreeThreeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      have hE : E.length + 1 = n := by
        have h := (SimpleGraph.isTree_iff_connected_and_card.mp hw.2.1).2
        rwa [card_edgeSet hw.1, Nat.card_eq_fintype_card, Fintype.card_fin] at h
      obtain ⟨c, hc, hc₁, hcb, hR, hρ⟩ := complete hw hf
      refine ⟨bitEncode c, cert_short hx hc₁ hcb hE hR fun ρ h => ?_, ?_⟩
      · obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hρ ρ h
        exact length_encode_rec_le ρ h₁ h₂ h₃ h₄ h₅ h₆ h₇
      · simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and,
          checkRaw_eq hx (bitDecode_bitEncode c), hc]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at hv
      | some c =>
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and,
          checkRaw_eq hx hw] at hv
        exact sound hv

end MetaMathlibExt.Complexity.NPComplete.BandwidthTreesMaxDegreeThree
