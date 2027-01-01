/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DirectedBandwidthRootedTreesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.Perm.Subperm

/-!
# DIRECTED BANDWIDTH for rooted directed trees with out-degree at most 2 belongs to NP

For a well-formed rooted tree instance `(n, A, K)`, the underlying simple graph is a tree on
`Fin n` whose edges correspond bijectively to the arcs of `A`, so `n = |A| + 1`. A certificate is a
list `perm` of natural numbers, meant as the order of the vertices in a numbering of bandwidth at
most `K`: vertex `v` has position `perm.idxOf v`.

The verifier decodes the instance and the certificate and checks:

* `0 < K ≤ n` and `|A| + 1 = n`;
* `perm` has length `n` and contains each of `0, ..., n - 1`, so it is a permutation of them;
* every arc `(u, v) ∈ A` has endpoints below `n`, and the position of `v` is larger than that of
  `u`, by at most `K`, which gives acyclicity, no self-loops, no opposite arcs, and feasibility;
* the targets of the arcs are pairwise distinct (hence `A.Nodup` and in-degree at most 1), and every
  vertex in `perm` has position 0 or is the target of an arc, which gives connectedness by strong
  induction on the position;
* no three arcs with the same source have pairwise distinct targets (out-degree at most 2).

A yes-instance whose canonical encoding has length `m` has an accepted certificate of encoded
length at most `m * (2 * m + 1)`.

Source:
* Problem and NP-completeness: M. R. Garey and D. S. Johnson, *Computers and Intractability: A
  Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT41] DIRECTED
  BANDWIDTH, p. 200 (not read; unverified); M. R. Garey, R. L. Graham, D. S. Johnson, and
  D. E. Knuth, "Complexity results for bandwidth minimization", SIAM Journal on Applied
  Mathematics 34 (1978), 477-495, doi:10.1137/0134037, Section 9 (not read; unverified).
* NP-membership verifier and proof: derived here (`edges_card` adapts the `Set.ncard_congr`
  edge-set bijection pattern of `IsomorphicSpanningTreeFullBinaryMemNP.lean` to
  `Digraph.toSimpleGraphInclusive`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.DirectedBandwidthRootedTrees

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DirectedBandwidth (DirectedBandwidthInstance)
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The check on a decoded instance and certificate -/

-- The conditions listed in the overview, for the instance `i` and the vertex order `p`.
private abbrev Valid (i : DirectedBandwidthInstance) (p : List ℕ) : Prop :=
  (0 < i.2.2 ∧ i.2.2 ≤ i.1 ∧ i.2.1.length + 1 = i.1) ∧
  (p.length = i.1 ∧ ∀ j ∈ List.range p.length, j ∈ p) ∧
  (∀ a ∈ i.2.1, a.1 < i.1 ∧ a.2 < i.1 ∧
    p.idxOf a.1 < p.idxOf a.2 ∧ p.idxOf a.2 ≤ p.idxOf a.1 + i.2.2) ∧
  ((i.2.1.map Prod.snd).Nodup ∧ ∀ v ∈ p, p.idxOf v = 0 ∨ ∃ a ∈ i.2.1, a.2 = v) ∧
  ∀ a ∈ i.2.1, ∀ b ∈ i.2.1, ∀ c ∈ i.2.1,
    ¬ a.1 = b.1 ∨ ¬ a.1 = c.1 ∨ a.2 = b.2 ∨ a.2 = c.2 ∨ b.2 = c.2

/-! ### Soundness and completeness -/

private theorem edges_card {i : DirectedBandwidthInstance} (hnd : i.2.1.Nodup)
    (hb : ∀ a ∈ i.2.1, a.1 < i.1 ∧ a.2 < i.1 ∧ a.1 ≠ a.2)
    (hasym : ∀ a ∈ i.2.1, (a.2, a.1) ∉ i.2.1) :
    Nat.card (Graph i).toSimpleGraphInclusive.edgeSet = i.2.1.length := by
  classical
  obtain ⟨n, A, K⟩ := i
  dsimp only at hnd hb hasym ⊢
  have hbf (a : ℕ × ℕ) (ha : a ∈ A.toFinset) := hb a (List.mem_toFinset.mp ha)
  rw [Nat.card_coe_set_eq, ← List.toFinset_card_of_nodup hnd, ← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun a ha =>
    s((⟨a.1, (hbf a ha).1⟩ : Fin n), (⟨a.2, (hbf a ha).2.1⟩ : Fin n))) ?_ ?_ ?_
  · intro a ha
    rw [SimpleGraph.mem_edgeSet]
    exact ⟨fun h => (hbf a ha).2.2 (congrArg Fin.val h), Or.inl (List.mem_toFinset.mp ha)⟩
  · intro a b ha hb' h
    simp only [Sym2.eq_iff, Fin.mk.injEq] at h
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Prod.ext h₁ h₂
    · exact False.elim (hasym a (List.mem_toFinset.mp ha)
        (by rw [h₁, h₂]; exact List.mem_toFinset.mp hb'))
  · rintro ⟨u, v⟩ h
    rw [SimpleGraph.mem_edgeSet] at h
    rcases h.2 with h | h
    · exact ⟨(u.val, v.val), List.mem_toFinset.mpr h, rfl⟩
    · exact ⟨(v.val, u.val), List.mem_toFinset.mpr h, Sym2.eq_swap⟩

private theorem sound {i : DirectedBandwidthInstance} {p : List ℕ} (h : Valid i p) :
    WellFormed i ∧ DirectedBandwidth.DirectedBandwidthFeasible i := by
  obtain ⟨n, A, K⟩ := i
  obtain ⟨⟨hK, hKn, hA⟩, ⟨hlen, hsub⟩, harc, ⟨hsnd, hcover⟩, hout⟩ := h
  dsimp only at hK hKn hA hlen hsub harc hsnd hcover hout
  have hperm : p.Perm (List.range n) :=
    ((List.subperm_of_subset List.nodup_range (hlen ▸ hsub)).perm_of_length_le
      (by simp [hlen])).symm
  have hmem (v : Fin n) : v.val ∈ p := hperm.mem_iff.mpr (List.mem_range.mpr v.isLt)
  have hrange : ∀ a ∈ A, a.1 < n ∧ a.2 < n ∧ a.1 ≠ a.2 := fun a ha =>
    ⟨(harc a ha).1, (harc a ha).2.1, fun he => (harc a ha).2.2.1.ne (congrArg p.idxOf he)⟩
  have hacyc : ∀ v, ¬ Relation.TransGen (fun u w => (u, w) ∈ A) v v := by
    intro v hv
    have := hv.lift (p := (· < ·)) p.idxOf fun u w huw => (harc (u, w) huw).2.2.1
    rw [Relation.transGen_eq_self] at this
    exact lt_irrefl _ this
  have hasym : ∀ a ∈ A, (a.2, a.1) ∉ A := fun a ha hrev =>
    hacyc a.1 (Relation.TransGen.tail (Relation.TransGen.single ha) hrev)
  have hn : 0 < n := hK.trans_le hKn
  have hp0 : 0 < p.length := hlen.symm ▸ hn
  let r : Fin n := ⟨p[0], List.mem_range.mp (hperm.subset (List.getElem_mem hp0))⟩
  have hreach : ∀ k (v : Fin n), p.idxOf v.val = k →
      (Graph (n, A, K)).toSimpleGraphInclusive.Reachable r v := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v hv
      rcases hcover v (hmem v) with h0 | ⟨a, ha, hav⟩
      · have : r = v := Fin.ext <| by
          simpa only [h0] using List.getElem_idxOf (List.idxOf_lt_length_of_mem (hmem v))
        exact this ▸ SimpleGraph.Reachable.refl r
      · refine (ih _ (hv ▸ hav ▸ (harc a ha).2.2.1) ⟨a.1, (hrange a ha).1⟩ rfl).trans
          (SimpleGraph.Adj.reachable ⟨fun he => ?_, Or.inl ?_⟩)
        · exact (hrange a ha).2.2 ((congrArg Fin.val he).trans hav.symm)
        · change (a.1, v.val) ∈ A
          rwa [← hav]
  have : Nonempty (Fin n) := ⟨r⟩
  have hANodup : A.Nodup := List.Nodup.of_map Prod.snd hsnd
  refine ⟨⟨⟨⟨hANodup, hrange⟩, hacyc, hK, hKn⟩, SimpleGraph.isTree_iff_connected_and_card.mpr
    ⟨SimpleGraph.Connected.mk fun u v => (hreach _ u rfl).symm.trans (hreach _ v rfl), ?_⟩,
    fun v => ⟨?_, ?_⟩⟩, p, hperm, fun a ha => ⟨(harc a ha).2.2.1, ?_⟩⟩
  · rw [edges_card hANodup hrange hasym, hA, Nat.card_fin]
  · refine Finset.card_le_one.mpr fun u hu w hw => ?_
    exact congrArg Prod.fst (List.inj_on_of_nodup_map hsnd (Finset.mem_filter.mp hu).2
      (Finset.mem_filter.mp hw).2 rfl)
  · by_contra hgt
    obtain ⟨w₁, hw₁, w₂, hw₂, w₃, hw₃, h12, h13, h23⟩ := Finset.two_lt_card.mp (not_le.mp hgt)
    have h3 := hout _ (Finset.mem_filter.mp hw₁).2 _ (Finset.mem_filter.mp hw₂).2 _
      (Finset.mem_filter.mp hw₃).2
    simp [h12, h13, h23] at h3
  · have := (harc a ha).2.2.2
    dsimp only
    omega

private theorem complete {i : DirectedBandwidthInstance} (hw : WellFormed i)
    (hf : DirectedBandwidth.DirectedBandwidthFeasible i) :
    ∃ p, Valid i p ∧
      (bitEncode p).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  obtain ⟨n, A, K⟩ := i
  obtain ⟨⟨⟨hANodup, hrange⟩, hacyc, hK, hKn⟩, htree, hdeg⟩ := hw
  obtain ⟨p, hperm, hbw⟩ := hf
  dsimp only at hANodup hrange hacyc hK hKn htree hdeg hperm hbw
  have hlen : p.length = n := hperm.length_eq.trans List.length_range
  have hA : A.length + 1 = n := by
    have ht := (SimpleGraph.isTree_iff_connected_and_card.mp htree).2
    rwa [Nat.card_fin, edges_card hANodup hrange fun a ha hrev =>
      hacyc a.1 (Relation.TransGen.tail (Relation.TransGen.single ha) hrev)] at ht
  have hsnd : (A.map Prod.snd).Nodup := by
    refine (List.nodup_map_iff_inj_on hANodup).mpr fun a ha b hb hab => ?_
    refine Prod.ext (Finset.card_le_one.mp (hdeg a.2).1 _ ?_ _ ?_) hab
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hrange a ha).1, ha⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hrange b hb).1, hab ▸ hb⟩
  -- The first vertex is the target of no arc, so the targets are all the other vertices.
  have hcover : ∀ v ∈ p, p.idxOf v = 0 ∨ ∃ a ∈ A, a.2 = v := by
    intro v hv
    have hs : A.map Prod.snd ⊆ p.tail := by
      intro w hw
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hw
      have hm := hperm.mem_iff.mpr (List.mem_range.mpr (hrange a ha).2.1)
      have hlt := (hbw a ha).1
      cases p with
      | nil => simp at hm
      | cons x t =>
        refine (List.mem_cons.mp hm).resolve_left fun he => ?_
        simp [he] at hlt
    have ht := (List.subperm_of_subset hsnd hs).perm_of_length_le (by simp; omega)
    cases p with
    | nil => simp at hv
    | cons x t =>
      rcases List.mem_cons.mp hv with rfl | hv
      · exact Or.inl List.idxOf_cons_self
      · exact Or.inr (List.mem_map.mp (ht.mem_iff.mpr hv))
  refine ⟨p, ⟨⟨hK, hKn, hA⟩, ⟨hlen, fun j hj => hperm.mem_iff.mpr (hlen ▸ hj)⟩, fun a ha => ?_,
    ⟨hsnd, hcover⟩, fun a ha b hb c hc => ?_⟩, ?_⟩
  · have := hbw a ha
    exact ⟨(hrange a ha).1, (hrange a ha).2.1, this.1, by dsimp only; omega⟩
  · by_contra! h
    obtain ⟨hab, hac, h12, h13, h23⟩ := h
    refine (hdeg a.1).2.not_gt (Finset.two_lt_card.mpr ⟨a.2, ?_, b.2, ?_, c.2, ?_, h12, h13, h23⟩)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hrange a ha).2.1, ha⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hrange b hb).2.1, hab ▸ hb⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hrange c hc).2.1, hac ▸ hc⟩
  · have hAl := PolyRaw.length_le_encode_list A
    have hn : n ≤ (bitEncode (n, A, K)).length := by
      simp only [PolyRaw.length_encode_prod]
      omega
    exact bounded_nat_list_encode_length_le p _ (hlen.trans_le hn) fun v hv =>
      (List.mem_range.mp (hperm.subset hv)).trans_le hn

/-! ### Membership in NP -/

attribute [local fun_prop] PolyRaw.le in
/-- **DIRECTED BANDWIDTH belongs to NP for rooted directed trees with maximum in-degree 1 and
maximum out-degree at most 2.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem directedBandwidthRootedTrees_mem_NP :
    directedBandwidthRootedTreesDec ∈ Cslib.Complexity.NP := by
  have test : PolyRaw fun z : DirectedBandwidthInstance × List ℕ => decide (Valid z.1 z.2) := by
    simp only [Valid, ← List.dedup_eq_self, ↓List.decide_forall_mem, ↓List.decide_exists_mem,
      Bool.decide_and, Bool.decide_or, decide_not]
    fun_prop
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ DirectedBandwidth.DirectedBandwidthFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_list cn) (polyDecodable_list dn) (fun x => ?_) test
    (fun _ _ h => sound (of_decide_eq_true h)) (Polynomial.X * (2 * Polynomial.X + 1)) ?_
  · unfold directedBandwidthRootedTreesDec
    cases bitDecode (α := DirectedBandwidthInstance) x <;> simp
  · rintro i ⟨hw, hf⟩
    obtain ⟨p, hp, hlen⟩ := complete hw hf
    exact ⟨p, decide_eq_true hp, by simpa using hlen⟩

end MetaMathlibExt.Complexity.NPComplete.DirectedBandwidthRootedTrees
