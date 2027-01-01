/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TreewidthCubicDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TreewidthRankedBags
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# TREEWIDTH OF CUBIC GRAPHS belongs to NP

For an instance `(n, E, K)`, the verifier checks that `E` is a simple edge list on the `n`
vertices and that the certificate lists one row `(u, d, a, b, c, B)` per vertex, in order.
Each row gives a rank `d`, three distinct neighbours `a`, `b`, `c` of `u` accounting for all its
neighbours, and a list `B` of at most `K` entries. Each edge must lie in the bag of one endpoint,
and `B` must be empty or contained in the bag of a row of smaller rank. A row's bag consists of
its vertex and the vertices listed in `B`.

These checks establish cubicity and treewidth at most `K` (`treewidthAtMost_of_rankedBags`).
Conversely, for a well-formed cubic graph of treewidth at most `K`, `TreewidthAtMost.rankedBags`
gives ranks and bags for an accepted certificate. Since every vertex occurs in an edge, `n` is at
most twice the number of edges, so this witness has polynomial encoded length even though `n` is
written in binary. `mem_NP_of_polyRaw` handles decoding the instance and certificate.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthCubic

open Treewidth MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The check on decoded certificates -/

/-- A row `(u, d, a, b, c, B)`: a vertex `u`, its rank `d`, its neighbours `a`, `b` and `c`, and
the earlier vertices `B` of its bag. -/
private abbrev VertexRow := ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ

/-- The numbers `u` and `v` differ and an entry of `E` joins them, in either orientation. -/
private def joins (E : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  !decide (u = v) &&
    (E.any (fun e => decide ((u, v) = e)) || E.any (fun e => decide ((v, u) = e)))

/-- The test of row `r` against row `s`: if the vertex of `s` is adjacent to that of `r`, it is
one of the neighbours listed in `r`, and it lies in the bag of `r` or the vertex of `r` lies in
that of `s`. -/
private def pairOk (E : List (ℕ × ℕ)) (r s : VertexRow) : Bool :=
  !joins E r.1 s.1 ||
    (decide (s.1 = r.2.2.1) || decide (s.1 = r.2.2.2.1) || decide (s.1 = r.2.2.2.2.1)) &&
      (r.2.2.2.2.2.contains s.1 || s.2.2.2.2.2.contains r.1)

/-- The rank of row `p` is smaller than that of row `r`, and every earlier vertex of `r` is the
vertex of `p` or an earlier vertex of `p`. -/
private def parentOk (r p : VertexRow) : Bool :=
  decide (p.2.1 < r.2.1) && r.2.2.2.2.2.all fun x => decide (x = p.1) || p.2.2.2.2.2.contains x

/-- The check of a row `r` against the bound `k`, the edges `E` and the rows `R`. -/
private def rowOk (k : ℕ) (E : List (ℕ × ℕ)) (R : List VertexRow) (r : VertexRow) : Bool :=
  !decide (k < r.2.2.2.2.2.length) && !decide (r.2.2.1 = r.2.2.2.1) &&
    !decide (r.2.2.1 = r.2.2.2.2.1) && !decide (r.2.2.2.1 = r.2.2.2.2.1) &&
    joins E r.1 r.2.2.1 && joins E r.1 r.2.2.2.1 && joins E r.1 r.2.2.2.2.1 &&
    R.all (pairOk E r) && (decide (r.2.2.2.2.2.length = 0) || R.any (parentOk r))

/-- Check the edge list, the row count, the vertex order and every row of the certificate.
The range is computed from the supplied list length, not the binary vertex count. -/
private def check (i : TreewidthInstance) (R : List VertexRow) : Bool :=
  letI : Decidable (WellFormed i) := by unfold WellFormed; infer_instance
  decide (WellFormed i) && decide (R.length = i.1) &&
    decide (R.map Prod.fst = List.range R.length) && R.all (rowOk i.2.2 i.2.1 R)

variable {n k : ℕ} {E : List (ℕ × ℕ)}

private theorem joins_iff_adj (u v : Fin n) :
    joins E u v = true ↔ (Graph (n, E, k)).Adj u v := by
  simp [joins, Graph, Cslib.Complexity.Karp.edgeGraph, Fin.ext_iff]

/-- A number that `E` joins to another is a vertex of a well-formed instance. -/
private theorem lt_of_joins (hw : WellFormed (n, E, k)) {u v : ℕ} (h : joins E u v = true) :
    v < n := by
  simp only [joins, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  rcases h.2 with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
  · exact (hw.2 _ he).2.1
  · exact (hw.2 _ he).1

/-- **Soundness.** A passing certificate gives a well-formed instance whose graph has treewidth
at most `k`. -/
private theorem sound {R : List VertexRow} (h : check (n, E, k) R = true) :
    CubicWellFormed (n, E, k) ∧ TreewidthFeasible (n, E, k) := by
  classical
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hw, hlen⟩, hkeys⟩, hrows⟩ := h
  rw [hlen] at hkeys
  have hlt (p : VertexRow) (hp : p ∈ R) : p.1 < n := by
    rw [← List.mem_range, ← hkeys]
    exact List.mem_map_of_mem hp
  have hcov (v : Fin n) : ∃ r ∈ R, r.1 = v.val := by
    apply List.mem_map.mp
    rw [hkeys]
    exact List.mem_range.mpr v.isLt
  choose row hrow hkey using hcov
  have hnodup : (R.map Prod.fst).Nodup := by rw [hkeys]; exact List.nodup_range
  have hrowOf (p : VertexRow) (hp : p ∈ R) : row ⟨p.1, hlt p hp⟩ = p :=
    List.inj_on_of_nodup_map hnodup (hrow _) hp (hkey _)
  have spec (v : Fin n) := hrows (row v) (hrow v)
  simp only [rowOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true, List.any_eq_true, hkey, not_lt] at spec
  refine ⟨⟨hw, ?_⟩, ?_⟩
  · intro v
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, hab⟩, hac⟩, hbc⟩, ja⟩, jb⟩, jc⟩, hp⟩, -⟩ := spec v
    have hmem (w : Fin n) : (Graph (n, E, k)).Adj v w ↔
        w = ⟨_, lt_of_joins hw ja⟩ ∨ w = ⟨_, lt_of_joins hw jb⟩ ∨ w = ⟨_, lt_of_joins hw jc⟩ := by
      rw [← joins_iff_adj]
      simp only [Fin.ext_iff]
      refine ⟨fun hj => ?_, fun hw' => ?_⟩
      · have h := hp (row w) (hrow w)
        simp only [pairOk, hkey, hj, Bool.not_true, Bool.false_or, Bool.and_eq_true,
          Bool.or_eq_true, decide_eq_true_eq, or_assoc] at h
        exact h.1
      · rcases hw' with h | h | h <;> rw [h] <;> assumption
    change Finset.card _ = 3
    rw [Finset.card_eq_three]
    refine ⟨⟨_, lt_of_joins hw ja⟩, ⟨_, lt_of_joins hw jb⟩, ⟨_, lt_of_joins hw jc⟩,
      fun h => hab (congrArg Fin.val h), fun h => hac (congrArg Fin.val h),
      fun h => hbc (congrArg Fin.val h), Finset.ext fun w => ?_⟩
    rw [SimpleGraph.mem_neighborFinset, hmem]
    simp
  · let B (v : Fin n) : Finset (Fin n) := Finset.univ.filter fun w => w.val ∈ (row v).2.2.2.2.2
    have hB (v w : Fin n) : w ∈ B v ↔ w.val ∈ (row v).2.2.2.2.2 := by simp [B]
    refine treewidthAtMost_of_rankedBags (fun v => (row v).2.1) B (fun v => ?_)
      (fun u v huv => ?_) (fun v => ?_)
    · obtain ⟨⟨⟨⟨⟨⟨⟨⟨hk, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := spec v
      calc (B v).card ≤ (row v).2.2.2.2.2.toFinset.card :=
            Finset.card_le_card_of_injOn Fin.val
              (fun w hw => List.mem_toFinset.mpr ((hB v w).mp hw)) Fin.val_injective.injOn
        _ ≤ (row v).2.2.2.2.2.length := List.toFinset_card_le _
        _ ≤ k := hk
    · obtain ⟨⟨-, hp⟩, -⟩ := spec u
      have h := hp (row v) (hrow v)
      simp only [pairOk, hkey, (joins_iff_adj u v).mpr huv, Bool.not_true, Bool.false_or,
        Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at h
      exact h.2.imp (hB u v).mpr (hB v u).mpr
    · obtain ⟨-, hpar⟩ := spec v
      rcases hpar with h0 | ⟨p, hp, hpo⟩
      · left
        ext w
        simp [hB, List.length_eq_zero_iff.mp h0]
      · right
        simp only [parentOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          Bool.or_eq_true, List.contains_iff_mem] at hpo
        refine ⟨⟨p.1, hlt p hp⟩, ?_, fun w hw => ?_⟩
        · change (row ⟨p.1, hlt p hp⟩).2.1 < (row v).2.1
          rw [hrowOf p hp]
          exact hpo.1
        · rcases hpo.2 _ ((hB v w).mp hw) with h | h
          · exact Finset.mem_insert.mpr (Or.inl (Fin.ext h))
          · refine Finset.mem_insert.mpr (Or.inr ((hB _ w).mpr ?_))
            rw [hrowOf p hp]
            exact h

/-- **Completeness.** A well-formed cubic instance of treewidth at most `k` has a passing
certificate of at most `11 (m + 1)³` bits, where `m` is the canonical instance encoding length. -/
private theorem complete (hw : CubicWellFormed (n, E, k)) (hf : TreewidthFeasible (n, E, k)) :
    ∃ R : List VertexRow, check (n, E, k) R = true ∧
      (bitEncode R).length ≤ 11 * ((bitEncode (n, E, k)).length + 1) ^ 3 := by
  classical
  obtain ⟨hwf, hreg⟩ := hw
  obtain ⟨d, B, hd, hBk, hedge, hpar⟩ := TreewidthAtMost.rankedBags hf
  have three (u : Fin n) : ∃ a b c : Fin n, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∀ w, (Graph (n, E, k)).Adj u w ↔ w = a ∨ w = b ∨ w = c := by
    obtain ⟨a, b, c, hab, hac, hbc, hs⟩ := Finset.card_eq_three.mp (hreg u)
    refine ⟨a, b, c, hab, hac, hbc, fun w => ?_⟩
    rw [← SimpleGraph.mem_neighborFinset, hs]
    simp
  choose a b c hab hac hbc hadj using three
  let L (u : Fin n) : List ℕ := (B u).toList.map Fin.val
  let row (u : Fin n) : VertexRow := (u.val, d u, (a u).val, (b u).val, (c u).val, L u)
  let R := (List.finRange n).map row
  have hR (u : Fin n) : row u ∈ R := List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩
  have hlen : R.length = n := by simp [R]
  have hL (u w : Fin n) : w.val ∈ L u ↔ w ∈ B u := by simp [L, Fin.val_inj]
  have hj (u w : Fin n) (h : w = a u ∨ w = b u ∨ w = c u) : joins E u w = true :=
    (joins_iff_adj (k := k) u w).mpr ((hadj u w).mpr h)
  refine ⟨R, ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨hwf, hlen⟩, ?_⟩, ?_⟩
    · rw [hlen, List.map_map]
      exact List.map_coe_finRange_eq_range
    · intro r hr
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp hr
      simp only [rowOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true, List.any_eq_true, not_lt]
      refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, fun h => hab u (Fin.ext h)⟩, fun h => hac u (Fin.ext h)⟩,
        fun h => hbc u (Fin.ext h)⟩, hj u _ (Or.inl rfl)⟩, hj u _ (Or.inr (Or.inl rfl))⟩,
        hj u _ (Or.inr (Or.inr rfl))⟩, ?_⟩, ?_⟩
      · simpa [row, L] using hBk u
      · intro s hs
        obtain ⟨w, -, rfl⟩ := List.mem_map.mp hs
        simp only [pairOk, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
          decide_eq_true_eq, List.contains_iff_mem]
        by_cases hjw : joins E u w = true
        · right
          have hadj' := (joins_iff_adj (k := k) u w).mp hjw
          refine ⟨?_, ?_⟩
          · rcases (hadj u w).mp hadj' with h | h | h <;> rw [h] <;> simp [row]
          · rcases hedge u w hadj' with h | h
            · exact Or.inl ((hL u w).mpr h)
            · exact Or.inr ((hL w u).mpr h)
        · exact Or.inl (Bool.eq_false_iff.mpr hjw)
      · rcases hpar u with h0 | ⟨p, hlt, hsub⟩
        · left
          simp [row, L, h0]
        · right
          refine ⟨row p, hR p, ?_⟩
          simp only [parentOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
            Bool.or_eq_true, List.contains_iff_mem]
          refine ⟨hlt, fun y hy => ?_⟩
          change y ∈ (B u).toList.map Fin.val at hy
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
          rcases Finset.mem_insert.mp (hsub (Finset.mem_toList.mp hw)) with h | h
          · exact Or.inl (congrArg Fin.val h)
          · exact Or.inr ((hL p w).mpr h)
  · have hn : n ≤ 2 * E.length := by
      have hsub : List.range n ⊆ E.map Prod.fst ++ E.map Prod.snd := by
        intro v hv
        have h := hj ⟨v, List.mem_range.mp hv⟩ _ (Or.inl rfl)
        simp only [joins, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true,
          decide_eq_true_eq] at h
        rcases h.2 with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
        · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, he, rfl⟩)
        · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, he, rfl⟩)
      simpa [two_mul] using List.nodup_range.length_le_of_subset hsub
    have hn' : n ≤ (bitEncode (n, E, k)).length := by
      simp only [PolyRaw.length_encode_prod]
      have := PolyRaw.length_le_encode_list E
      omega
    have hrow (u : Fin n) : (bitEncode (row u)).length ≤ 2 * n ^ 2 + 11 * n + 5 := by
      have hs (m : ℕ) (hm : m ≤ n) : m.size ≤ n :=
        Nat.size_le.mpr (hm.trans_lt Nat.lt_two_pow_self)
      have hBl := bounded_nat_list_encode_length_le (L u) n
        (by simpa [L] using (B u).card_le_univ) (fun y hy => by
          obtain ⟨w, -, rfl⟩ := List.mem_map.mp hy
          exact w.isLt)
      simp only [row, PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
      nlinarith [hs _ u.isLt.le, hs _ (hd u), hs _ (a u).isLt.le, hs _ (b u).isLt.le,
        hs _ (c u).isLt.le]
    calc
      (bitEncode R).length ≤ R.length * (2 * (2 * n ^ 2 + 11 * n + 5) + 1) := by
        apply PolyRaw.length_encode_list_le
        intro r hr
        obtain ⟨u, -, rfl⟩ := List.mem_map.mp hr
        exact hrow u
      _ ≤ 11 * (n + 1) ^ 3 := by rw [hlen]; nlinarith [Nat.zero_le (n ^ 3)]
      _ ≤ _ := by gcongr

/-- **TREEWIDTH OF CUBIC GRAPHS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem treewidthCubic_mem_NP :
    treewidthCubicDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn (polyCanonical_prod cn
      (polyCanonical_prod cn (polyCanonical_prod cn (polyCanonical_list cn)))))))
    (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn (polyDecodable_prod dn
      (polyDecodable_prod dn (polyDecodable_prod dn (polyDecodable_list dn)))))))
    (P := fun i => CubicWellFormed i ∧ TreewidthFeasible i) (fun x => ?_)
    (V := fun z => check z.1 z.2) ?_ (fun ⟨_, _, _⟩ _ h => sound h)
    (Polynomial.C 11 * (Polynomial.X + 1) ^ 3) ?_
  · unfold treewidthCubicDec
    cases bitDecode (α := TreewidthInstance) x <;> simp
  · unfold check rowOk pairOk parentOk joins
    simp only [WellFormed, ← List.dedup_eq_self, Bool.decide_and, List.decide_forall_mem,
      ne_eq, decide_not, List.contains_eq_mem]
    fun_prop
  · rintro ⟨n, E, k⟩ ⟨hw, hf⟩
    obtain ⟨R, hR, hb⟩ := complete hw hf
    exact ⟨R, hR, by simpa using hb⟩

end MetaMathlibExt.Complexity.NPComplete.TreewidthCubic
