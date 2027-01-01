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
import CSLibExt.Complexity.NPComplete.TreeMinorContainmentMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# BANDWIDTH for trees of maximum degree 3 belongs to NP

This module proves `bandwidthTreesMaxDegreeThree_mem_NP` for BANDWIDTH restricted to trees in
which no vertex has degree exceeding `3`, defined in
`CSLibExt.Complexity.NPComplete.BandwidthTreesMaxDegreeThreeDefs`. Membership in NP is derived
here; the references below are credited for the problem statement only.

A certificate for the instance `(n, E, K)` is a pair `(l, D)` of lists of natural numbers: `l` is
meant as an ordering of the vertices `0, …, n - 1`, and the entry of `D` at position `v` as a depth
of the vertex `v`. The check asks that `E` is a simple edge list on `n` vertices with `n - 1`
entries, that `0 < K ≤ n`, that `l` lists each vertex exactly once, that every vertex has at most
three neighbors and, unless it is `0`, a neighbor of smaller depth, and that the ends of each edge
are at most `K` apart in `l`.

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

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Bandwidth (BandwidthInstance)

/-! ### The check on decoded certificates -/

-- An ordering of the vertices, and a depth for each vertex.
private abbrev Cert := List ℕ × List ℕ

-- The edge list `E` contains `(v, w)` or `(w, v)`.
private def joined (E : List (ℕ × ℕ)) (v w : ℕ) : Bool :=
  decide ((v, w) ∈ E) || decide ((w, v) ∈ E)

-- The edge list `E` has no repeated entry, and its entries are pairs of distinct numbers below `n`
-- whose reverses are not in `E`.
private def simple (n : ℕ) (E : List (ℕ × ℕ)) : Bool :=
  decide (E.dedup = E) && E.all fun e =>
    decide (e.1 < n) && decide (e.2 < n) && !decide (e.1 = e.2) && !decide ((e.2, e.1) ∈ E)

-- At most three entries of the ordering are joined to `v`, and, unless `v = 0`, one of them has
-- smaller depth than `v`. A depth missing from the certificate counts as `0`.
private def vertexOk (E : List (ℕ × ℕ)) (c : Cert) (v : ℕ) : Bool :=
  decide ((c.1.filter (joined E v)).length ≤ 3) &&
    (decide (v = 0) || c.1.any fun w => joined E v w && decide (c.2.getD w 0 < c.2.getD v 0))

private def check (i : BandwidthInstance) (c : Cert) : Bool :=
  simple i.1 i.2.1 && decide (i.2.1.length + 1 = i.1) && decide (0 < i.2.2) &&
    decide (i.2.2 ≤ i.1) && decide (c.1.dedup = c.1) && decide (c.1.length = i.1) &&
    c.1.all (fun v => decide (v < i.1) && vertexOk i.2.1 c v) &&
    i.2.1.all fun e => decide (Nat.dist (c.1.idxOf e.1) (c.1.idxOf e.2) ≤ i.2.2)

attribute [local fun_prop] PolyRaw.le in
private theorem polyRaw_check : PolyRaw fun z : BandwidthInstance × Cert => check z.1 z.2 := by
  unfold check simple vertexOk joined Nat.dist
  fun_prop

/-! ### Reading the check on the graph -/

private theorem simple_iff {i : BandwidthInstance} :
    simple i.1 i.2.1 = true ↔ Bandwidth.WellFormed i := by
  simp [simple, Bandwidth.WellFormed, List.dedup_eq_self, and_assoc]

-- For a well-formed instance `(n, E, K)` and vertices below `n`, `joined` is adjacency.
private theorem joined_iff {i : BandwidthInstance} (h : Bandwidth.WellFormed i) {v w : Fin i.1} :
    joined i.2.1 v w = true ↔ (Graph i).Adj v w := by
  simp only [joined, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨fun hj => ⟨?_, hj⟩, fun ha => ha.2⟩
  rintro rfl
  exact hj.elim (fun hv => (h.2 _ hv).2.2.1 rfl) fun hv => (h.2 _ hv).2.2.1 rfl

open Classical in
-- For a well-formed instance and an ordering `l` of its vertices, the degree of `v` is the number
-- of entries of `l` joined to `v`.
private theorem degree_eq {i : BandwidthInstance} (h : Bandwidth.WellFormed i) {l : List ℕ}
    (hl : l.Perm (List.range i.1)) (v : Fin i.1) :
    (Graph i).degree v = (l.filter (joined i.2.1 v)).length := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_map Fin.valEmbedding,
    ← List.toFinset_card_of_nodup ((hl.nodup_iff.mpr List.nodup_range).filter _)]
  congr 1
  ext a
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Fin.valEmbedding_apply,
    List.mem_toFinset, List.mem_filter, hl.mem_iff, List.mem_range]
  exact ⟨fun ⟨w, hw, ha⟩ => ha ▸ ⟨w.isLt, (joined_iff h).mpr hw⟩,
    fun ⟨ha, hj⟩ => ⟨⟨a, ha⟩, (joined_iff h).mp hj, rfl⟩⟩

-- The graph of a well-formed instance `(n, E, K)` is a tree exactly when it is connected and
-- `|E| + 1 = n`.
private theorem isTree_iff {i : BandwidthInstance} (h : Bandwidth.WellFormed i) :
    (Graph i).IsTree ↔ (Graph i).Connected ∧ i.2.1.length + 1 = i.1 := by
  rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_fin,
    show Nat.card (Graph i).edgeSet = i.2.1.length from
      TreeMinorContainment.card_edgeSet_edgeGraph h.1 h.2]

/-! ### Soundness -/

-- An accepted certificate gives a well-formed feasible instance.
private theorem sound {i : BandwidthInstance} {c : Cert} (h : check i c = true) :
    WellFormed i ∧ Bandwidth.BandwidthFeasible i := by
  classical
  simp only [check, vertexOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.any_eq_true, simple_iff, List.dedup_eq_self] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hbw, hE⟩, hK⟩, hKn⟩, hnd⟩, hlen⟩, hv⟩, hdist⟩ := h
  have hperm : c.1.Perm (List.range i.1) :=
    (List.subperm_of_subset hnd fun v h => List.mem_range.mpr (hv v h).1).perm_of_length_le
      (by simp [hlen])
  have mem (v : Fin i.1) : v.val ∈ c.1 := hperm.mem_iff.mpr (List.mem_range.mpr v.isLt)
  let root : Fin i.1 := ⟨0, by omega⟩
  -- Every vertex reaches `0` through vertices of decreasing depth.
  have reach : ∀ d, ∀ v : Fin i.1, c.2.getD v 0 = d → (Graph i).Reachable root v := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro v hd
      rcases (hv v (mem v)).2.2 with h0 | ⟨w, hw, hj, hlt⟩
      · rw [show v = root from Fin.ext h0]
      · exact (ih _ (hd ▸ hlt) ⟨w, (hv w hw).1⟩ rfl).trans
          ((joined_iff (w := ⟨w, (hv w hw).1⟩) hbw).mp hj).symm.reachable
  have : Nonempty (Fin i.1) := ⟨root⟩
  exact ⟨⟨hbw, (isTree_iff hbw).mpr ⟨⟨fun u v => (reach _ u rfl).symm.trans (reach _ v rfl)⟩, hE⟩,
    fun v => (degree_eq hbw hperm v).trans_le (hv v (mem v)).2.1, hK, hKn⟩, c.1, hperm, hdist⟩

/-! ### Completeness -/

-- A list of `n` numbers below `n` has an encoding of length at most `n (2 n + 1)`.
private theorem length_encode_le {l : List ℕ} {n : ℕ} (hl : l.length = n) (h : ∀ v ∈ l, v < n) :
    (bitEncode l).length ≤ n * (2 * n + 1) :=
  hl ▸ PolyRaw.length_encode_list_le l l.length fun v hv => by
    rw [BinaryNatEncoding.length_bitEncode, Nat.size_le]
    exact (hl ▸ h v hv).trans Nat.lt_two_pow_self

-- A well-formed feasible instance has an accepted certificate, of encoded length at most
-- `10 (s + 1) ^ 2` for `s` the encoded length of the instance: the ordering, and the distances
-- from the vertex `0`.
private theorem complete {i : BandwidthInstance} (hw : WellFormed i)
    (hf : Bandwidth.BandwidthFeasible i) :
    ∃ c : Cert, check i c = true ∧ (bitEncode c).length ≤ 10 * ((bitEncode i).length + 1) ^ 2 := by
  classical
  obtain ⟨hbw, htree, hdeg, hK, hKn⟩ := hw
  obtain ⟨l, hperm, hdist⟩ := hf
  obtain ⟨hconn, hE⟩ := (isTree_iff hbw).mp htree
  have hlen : l.length = i.1 := by simpa using hperm.length_eq
  have hlt (v : ℕ) (h : v ∈ l) : v < i.1 := List.mem_range.mp (hperm.mem_iff.mp h)
  let root : Fin i.1 := ⟨0, by omega⟩
  let D := List.ofFn fun v => (Graph i).dist root v
  have hD (v : Fin i.1) : D.getD v 0 = (Graph i).dist root v := by simp [D]
  refine ⟨(l, D), ?_, ?_⟩
  · simp only [check, vertexOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.all_eq_true, List.any_eq_true, simple_iff, List.dedup_eq_self]
    refine ⟨⟨⟨⟨⟨⟨⟨hbw, hE⟩, hK⟩, hKn⟩, hperm.nodup_iff.mpr List.nodup_range⟩, hlen⟩,
      fun v hv => ⟨hlt v hv, ?_, ?_⟩⟩, hdist⟩
    · exact (degree_eq hbw hperm ⟨v, hlt v hv⟩).symm.trans_le (hdeg _)
    · by_cases h0 : v = 0
      · exact .inl h0
      · obtain ⟨w, hadj, hd⟩ := SimpleGraph.exists_parent hconn
          (s := root) (v := ⟨v, hlt v hv⟩) fun h => h0 (congrArg Fin.val h)
        refine .inr ⟨w, hperm.mem_iff.mpr (List.mem_range.mpr w.isLt),
          (joined_iff hbw).mpr hadj, ?_⟩
        rw [hD w, hD ⟨v, hlt v hv⟩]
        omega
  · have h₁ := length_encode_le hlen hlt
    have h₂ : (bitEncode D).length ≤ i.1 * (2 * i.1 + 1) :=
      length_encode_le (by simp [D]) fun d hd => by
        obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hd
        obtain ⟨p, hp, hpd⟩ := hconn.exists_path_of_dist root v
        simpa [hpd] using hp.length_lt
    have h₃ : i.1 ≤ (bitEncode i).length + 1 := by
      have := PolyRaw.length_le_encode_list i.2.1
      have := PolyRaw.length_encode_fst_le i.2
      have := PolyRaw.length_encode_snd_le i
      omega
    rw [PolyRaw.length_encode_prod]
    nlinarith

/-- **BANDWIDTH for trees of maximum degree 3 belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
theorem bandwidthTreesMaxDegreeThree_mem_NP :
    bandwidthTreesMaxDegreeThreeDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_prod (polyCanonical_list cn) (polyCanonical_list cn))
    (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_list dn))
    (P := fun i => WellFormed i ∧ Bandwidth.BandwidthFeasible i) (fun x => ?_) polyRaw_check
    (fun _ _ => sound) (Polynomial.C 10 * (Polynomial.X + 1) ^ 2) fun i hi => ?_
  · unfold bandwidthTreesMaxDegreeThreeDec
    cases bitDecode (α := BandwidthInstance) x <;> simp
  · simpa using complete hi.1 hi.2

end MetaMathlibExt.Complexity.NPComplete.BandwidthTreesMaxDegreeThree
