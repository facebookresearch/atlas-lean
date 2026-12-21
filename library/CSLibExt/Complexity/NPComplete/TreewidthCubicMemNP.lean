/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TreewidthCubicDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.TreewidthRankedBags
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# TREEWIDTH OF CUBIC GRAPHS belongs to NP

A certificate for an instance `(n, E, K)` is a pair `(C, R)`: a GRAPH COLORING certificate `C`
and one row `(u, d, a, b, c, B)` per vertex `u`, giving a rank `d`, three neighbours `a`, `b` and
`c` of `u`, and the earlier vertices `B` of the bag of `u` (`TreewidthAtMost.rankedBags`). The
check asks that

* the GRAPH COLORING check `GraphColoring.Verification.ok` accepts `(n, E, n)` with `C`, so the
  edge list is simple (every graph on `n` vertices is `n`-colorable);
* there are `n` rows and their vertices increase strictly, so every vertex has exactly one row;
* in each row, `a`, `b` and `c` are distinct neighbours of `u` and every vertex adjacent to `u`
  is one of them, `B` has at most `K` entries, each edge at `u` lies in the bag of one of its
  endpoints, and `B` is empty or lies in the bag of a row of smaller rank.

The neighbour lists say that the graph is cubic, and the bags give a tree decomposition of width
at most `K` (`treewidthAtMost_of_rankedBags`). A cubic graph has no isolated vertex, so `n` is at
most twice the number of edges and the certificate is polynomial in the input even though `n` is
written in binary. The verifier reads the raw input with the loops over frames of
`Cslib.Complexity.PolynomialEncoding.FrameLoop`, and loops only over supplied lists.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthCubic

open Treewidth MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MaximumLeafSpanningTree (ascending ascending_iff mem_of_pairwise length_encode_list_le
  decode_shift gcInst gcCheck_eq keyLtRaw inListRaw pairEqRaw pairEqRaw_eq)
open ClosureCertificatesRaw (natMemRaw natMemRaw_eq polyNatMemRaw)

/-! ### The check on decoded certificates -/

/-- A row `(u, d, a, b, c, B)`: a vertex `u`, its rank `d`, its neighbours `a`, `b` and `c`, and
the earlier vertices `B` of its bag. -/
private abbrev VertexRow := ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ

/-- A certificate: a GRAPH COLORING certificate and the rows. -/
private abbrev RowCertificate := List (ℕ × ℕ) × List VertexRow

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

/-- The check of a certificate `(C, R)` against an instance `(n, E, k)`. -/
private def check (i : TreewidthInstance) (c : RowCertificate) : Bool :=
  GraphColoring.Verification.ok i.1 i.1 i.2.1 c.1 && decide (c.2.length = i.1) &&
    (decide (i.1 = 0) || ascending Prod.fst c.2 (i.1, 0, 0, 0, 0, [])) &&
    c.2.all (rowOk i.2.2 i.2.1 c.2)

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
private theorem sound {c : RowCertificate} (h : check (n, E, k) c = true) :
    CubicWellFormed (n, E, k) ∧ TreewidthFeasible (n, E, k) := by
  classical
  obtain ⟨C, R⟩ := c
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hgc, hlen⟩, hasc⟩, hrows⟩ := h
  have hw : WellFormed (n, E, k) := (GraphColoring.Verification.sound hgc).1
  have keys : (R.map Prod.fst).Pairwise (· < ·) ∧ ∀ r ∈ R, r.1 < n := by
    rcases hasc with h0 | ha
    · rw [h0, List.length_eq_zero_iff] at hlen
      simp [hlen]
    · simpa using (ascending_iff.mp ha).2
  have hcov (v : Fin n) : ∃ r ∈ R, r.1 = v.val := by
    refine List.mem_map.mp (mem_of_pairwise keys.1 ?_ (by simpa using hlen) v.isLt)
    intro a ha
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    exact keys.2 r hr
  choose row hrow hkey using hcov
  have hrowOf (p : VertexRow) (hp : p ∈ R) : row ⟨p.1, keys.2 p hp⟩ = p :=
    List.inj_on_of_nodup_map (keys.1.imp ne_of_lt) (hrow _) hp (hkey _)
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
        refine ⟨⟨p.1, keys.2 p hp⟩, ?_, fun w hw => ?_⟩
        · change (row ⟨p.1, keys.2 p hp⟩).2.1 < (row v).2.1
          rw [hrowOf p hp]
          exact hpo.1
        · rcases hpo.2 _ ((hB v w).mp hw) with h | h
          · exact Finset.mem_insert.mpr (Or.inl (Fin.ext h))
          · refine Finset.mem_insert.mpr (Or.inr ((hB _ w).mpr ?_))
            rw [hrowOf p hp]
            exact h

/-- **Completeness.** A well-formed instance of treewidth at most `k` has a passing certificate
of at most `200 (|x| + 1)³` bits on an encoding `x`. -/
private theorem complete {x : List Bool}
    (hx : bitDecode x = some ((n, E, k) : TreewidthInstance))
    (hw : CubicWellFormed (n, E, k)) (hf : TreewidthFeasible (n, E, k)) :
    ∃ c : RowCertificate, check (n, E, k) c = true ∧
      (bitEncode c).length ≤ 200 * (x.length + 1) ^ 3 := by
  classical
  obtain ⟨hwf, hreg⟩ := hw
  have hcol : GraphColoring.GraphColoringFeasible (n, E, n) := by
    simpa [GraphColoring.GraphColoringFeasible, GraphColoring.Graph] using
      (Cslib.Complexity.Karp.edgeGraph n E).colorable_of_fintype
  obtain ⟨C, hC, hClen, hCb⟩ := GraphColoring.Verification.complete (K := n) hwf hcol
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
  refine ⟨(C, R), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨hC, hlen⟩, ?_⟩, ?_⟩
    · by_cases h0 : n = 0
      · exact Or.inl h0
      refine Or.inr (ascending_iff.mpr ⟨fun e => h0 (hlen.symm.trans (by rw [e]; rfl)), ?_, ?_⟩)
      · change (R.map Prod.fst).Pairwise (· < ·)
        rw [List.pairwise_map, List.pairwise_map]
        exact List.pairwise_lt_finRange n
      · intro r hr
        obtain ⟨u, -, rfl⟩ := List.mem_map.mp hr
        exact u.isLt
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
  · have hE : E.length ≤ x.length :=
      Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
    have hn : n ≤ 2 * E.length := by
      have hsub : List.range n ⊆ E.map Prod.fst ++ E.map Prod.snd := by
        intro v hv
        have h := hj ⟨v, List.mem_range.mp hv⟩ _ (Or.inl rfl)
        simp only [joins, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true,
          decide_eq_true_eq] at h
        rcases h.2 with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
        · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, he, rfl⟩)
        · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, he, rfl⟩)
      simpa [two_mul] using List.nodup_range.length_le_of_subset hsub
    have hrow (u : Fin n) : (bitEncode (row u)).length ≤ 2 * n ^ 2 + 11 * n + 5 := by
      have hs (m : ℕ) (hm : m ≤ n) : m.size ≤ n :=
        Nat.size_le.mpr (hm.trans_lt Nat.lt_two_pow_self)
      have hBl := Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le (L u) n
        (by simpa [L] using (B u).card_le_univ) (fun y hy => by
          obtain ⟨w, -, rfl⟩ := List.mem_map.mp hy
          exact w.isLt)
      have h₁ := hs _ u.isLt.le
      have h₂ := hs _ (hd u)
      have h₃ := hs _ (a u).isLt.le
      have h₄ := hs _ (b u).isLt.le
      have h₅ := hs _ (c u).isLt.le
      change (delimit (bitEncode u.val) ++ (delimit (bitEncode (d u)) ++
        (delimit (bitEncode (a u).val) ++ (delimit (bitEncode (b u).val) ++
          (delimit (bitEncode (c u).val) ++ bitEncode (L u)))))).length ≤ _
      simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
      nlinarith
    have hRb : (bitEncode R).length ≤ n * (2 * (2 * n ^ 2 + 11 * n + 5) + 1) := by
      have h := length_encode_list_le R (B := 2 * n ^ 2 + 11 * n + 5) fun r hr => by
        obtain ⟨u, -, rfl⟩ := List.mem_map.mp hr
        exact hrow u
      rwa [hlen] at h
    have hCe := GraphColoring.Verification.witness_length_le C (2 * E.length) hCb
    rw [hClen] at hCe
    change (delimit (bitEncode C) ++ bitEncode R).length ≤ _
    rw [List.length_append, length_delimit]
    have hn' : n ≤ 2 * x.length := hn.trans (by omega)
    have b₁ : E.length * (6 * (2 * E.length) + 3) ≤ x.length * (6 * (2 * x.length) + 3) := by
      gcongr
    have b₂ : n * (2 * (2 * n ^ 2 + 11 * n + 5) + 1) ≤
        (2 * x.length) * (2 * (2 * (2 * x.length) ^ 2 + 11 * (2 * x.length) + 5) + 1) := by
      gcongr
    nlinarith [Nat.zero_le (x.length ^ 3), Nat.zero_le (x.length ^ 2)]

/-! ### The check on raw bit strings -/

/-- Drop the first `j` frames of a raw bit string. -/
private def skip : ℕ → List Bool → List Bool
  | 0, s => s
  | j + 1, s => skip j (afterFrame s)

/-- `joins` on a raw edge list `E` and raw numbers `u` and `v`. -/
private def joinsRaw (E u v : List Bool) : Bool :=
  !decide (decodeNat u = decodeNat v) &&
    (inListRaw E (delimit u ++ v) || inListRaw E (delimit v ++ u))

/-- `pairOk` read on `delimit (delimit E ++ ρ) ++ σ`, for raw rows `ρ` and `σ`. -/
private def pairOkRaw (c σ : List Bool) : Bool :=
  !joinsRaw (firstFrame c) (firstFrame (skip 1 c)) (firstFrame σ) ||
    (decide (decodeNat (firstFrame σ) = decodeNat (firstFrame (skip 3 c))) ||
        decide (decodeNat (firstFrame σ) = decodeNat (firstFrame (skip 4 c))) ||
        decide (decodeNat (firstFrame σ) = decodeNat (firstFrame (skip 5 c)))) &&
      (natMemRaw (skip 6 c) (firstFrame σ) || natMemRaw (skip 5 σ) (firstFrame (skip 1 c)))

/-- A raw number `x` is the vertex of the raw row `π` or lies in its bag, read on
`delimit π ++ x`. -/
private def elemRaw (π x : List Bool) : Bool :=
  decide (decodeNat x = decodeNat (firstFrame π)) || natMemRaw (skip 5 π) x

/-- `parentOk` read on `delimit ρ ++ π`, for raw rows `ρ` and `π`. -/
private def parentOkRaw (ρ π : List Bool) : Bool :=
  decide (decodeNat (firstFrame (skip 1 π)) < decodeNat (firstFrame (skip 1 ρ))) &&
    allF elemRaw π (skip 5 ρ)

/-- `rowOk` read on `delimit (delimit K ++ (delimit E ++ R)) ++ ρ`, for a raw row `ρ`. -/
private def rowOkRaw (c ρ : List Bool) : Bool :=
  !frameLt (firstFrame c) (skip 5 ρ) &&
    !decide (decodeNat (firstFrame (skip 2 ρ)) = decodeNat (firstFrame (skip 3 ρ))) &&
    !decide (decodeNat (firstFrame (skip 2 ρ)) = decodeNat (firstFrame (skip 4 ρ))) &&
    !decide (decodeNat (firstFrame (skip 3 ρ)) = decodeNat (firstFrame (skip 4 ρ))) &&
    joinsRaw (firstFrame (skip 1 c)) (firstFrame ρ) (firstFrame (skip 2 ρ)) &&
    joinsRaw (firstFrame (skip 1 c)) (firstFrame ρ) (firstFrame (skip 3 ρ)) &&
    joinsRaw (firstFrame (skip 1 c)) (firstFrame ρ) (firstFrame (skip 4 ρ)) &&
    allF pairOkRaw (delimit (firstFrame (skip 1 c)) ++ ρ) (skip 2 c) &&
    (frameCountEq [] (skip 5 ρ) || anyF parentOkRaw ρ (skip 2 c))

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def rowsCheckRaw (x w : List Bool) : Bool :=
  GraphColoring.Verification.gcCheck (gcInst (firstFrame x) (firstFrame (afterFrame x)))
      (firstFrame w) &&
    frameCountEq (firstFrame x) (afterFrame w) &&
    ((firstFrame x).isEmpty || all2 keyLtRaw [] (afterFrame w)
      (afterFrame (afterFrame w) ++ delimit (delimit (firstFrame x) ++
        bitEncode ((0, 0, 0, 0, []) : ℕ × ℕ × ℕ × ℕ × List ℕ)))) &&
    allF rowOkRaw (delimit (afterFrame (afterFrame x)) ++
      (delimit (firstFrame (afterFrame x)) ++ afterFrame w)) (afterFrame w)

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def rowsVerify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := TreewidthInstance) q.1).isSome && (bitDecode (α := RowCertificate) q.2).isSome &&
    rowsCheckRaw q.1 q.2

/-! ### The raw check reads the decoded certificate -/

private theorem decode_row {ρ : List Bool} {r : VertexRow} (h : bitDecode ρ = some r) :
    decodeNat (firstFrame ρ) = r.1 ∧ decodeNat (firstFrame (skip 1 ρ)) = r.2.1 ∧
      decodeNat (firstFrame (skip 2 ρ)) = r.2.2.1 ∧
      decodeNat (firstFrame (skip 3 ρ)) = r.2.2.2.1 ∧
      decodeNat (firstFrame (skip 4 ρ)) = r.2.2.2.2.1 ∧
      bitDecode (skip 5 ρ) = some r.2.2.2.2.2 := by
  obtain ⟨u, d, a, b, c, l⟩ := r
  obtain ⟨h₀, h₁⟩ := decode_pair_fields h
  obtain ⟨h₂, h₃⟩ := decode_pair_fields h₁
  obtain ⟨h₄, h₅⟩ := decode_pair_fields h₃
  obtain ⟨h₆, h₇⟩ := decode_pair_fields h₅
  obtain ⟨h₈, h₉⟩ := decode_pair_fields h₇
  exact ⟨Option.some.inj h₀, Option.some.inj h₂, Option.some.inj h₄, Option.some.inj h₆,
    Option.some.inj h₈, h₉⟩

private theorem joinsRaw_eq {Ew : List Bool} (hE : bitDecode Ew = some E) (u v : List Bool) :
    joinsRaw Ew u v = joins E (decodeNat u) (decodeNat v) := by
  have hp (p q : List Bool) :
      bitDecode (α := ℕ × ℕ) (delimit p ++ q) = some (decodeNat p, decodeNat q) := by
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
    rfl
  simp only [joinsRaw, joins, inListRaw,
    anyF_decode (Q := fun e => decide ((decodeNat u, decodeNat v) = e)) hE
      fun f q hf => pairEqRaw_eq (hp u v) hf,
    anyF_decode (Q := fun e => decide ((decodeNat v, decodeNat u) = e)) hE
      fun f q hf => pairEqRaw_eq (hp v u) hf]

private theorem pairOkRaw_eq {Ew ρ σ : List Bool} {r s : VertexRow} (hE : bitDecode Ew = some E)
    (hρ : bitDecode ρ = some r) (hσ : bitDecode σ = some s) :
    pairOkRaw (delimit Ew ++ ρ) σ = pairOk E r s := by
  obtain ⟨r₀, -, r₂, r₃, r₄, r₅⟩ := decode_row hρ
  obtain ⟨s₀, -, -, -, -, s₅⟩ := decode_row hσ
  simp only [skip] at r₂ r₃ r₄ r₅ s₅
  simp only [pairOkRaw, pairOk, skip, firstFrame_delimit, afterFrame_delimit, joinsRaw_eq hE,
    natMemRaw_eq r₅, natMemRaw_eq s₅, r₀, r₂, r₃, r₄, s₀]

private theorem parentOkRaw_eq {ρ π : List Bool} {r p : VertexRow} (hρ : bitDecode ρ = some r)
    (hπ : bitDecode π = some p) : parentOkRaw ρ π = parentOk r p := by
  obtain ⟨-, r₁, -, -, -, r₅⟩ := decode_row hρ
  obtain ⟨p₀, p₁, -, -, -, p₅⟩ := decode_row hπ
  simp only [skip] at r₁ r₅ p₁ p₅
  have he : ∀ xw x, bitDecode (α := ℕ) xw = some x →
      elemRaw π xw = (decide (x = p.1) || p.2.2.2.2.2.contains x) := by
    intro xw x hx
    simp only [elemRaw, skip, natMemRaw_eq p₅, p₀, (Option.some.inj hx : decodeNat xw = x)]
  simp only [parentOkRaw, parentOk, skip, r₁, p₁, allF_decode (P := elemRaw) (c := π) r₅ he]

private theorem rowOkRaw_eq {Kw Ew Rw ρ : List Bool} {R : List VertexRow} {r : VertexRow}
    (hK : decodeNat Kw = k) (hE : bitDecode Ew = some E) (hR : bitDecode Rw = some R)
    (hρ : bitDecode ρ = some r) :
    rowOkRaw (delimit Kw ++ (delimit Ew ++ Rw)) ρ = rowOk k E R r := by
  obtain ⟨r₀, -, r₂, r₃, r₄, r₅⟩ := decode_row hρ
  simp only [skip] at r₂ r₃ r₄ r₅
  have h0 : decodeNat [] = 0 := (decodeNat_eq_zero_iff _).mpr rfl
  simp only [rowOkRaw, rowOk, skip, firstFrame_delimit, afterFrame_delimit, frameLt_decode r₅,
    frameCountEq_decode r₅, h0, hK, joinsRaw_eq hE, r₀, r₂, r₃, r₄,
    allF_decode (Q := pairOk E r) hR fun σ s hσ => pairOkRaw_eq hE hρ hσ,
    anyF_decode (Q := parentOk r) hR fun π p hπ => parentOkRaw_eq hρ hπ]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem rowsCheckRaw_eq {x w : List Bool} {i : TreewidthInstance} {c : RowCertificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : rowsCheckRaw x w = check i c := by
  obtain ⟨n, E, k⟩ := i
  obtain ⟨C, R⟩ := c
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hx₁
  obtain ⟨hC, hR⟩ := decode_pair_fields hw
  have hn : decodeNat (firstFrame x) = n := Option.some.inj hN
  have hk : decodeNat (afterFrame (afterFrame x)) = k := Option.some.inj hK
  have hs : bitDecode (α := VertexRow) (delimit (firstFrame x) ++
      bitEncode ((0, 0, 0, 0, []) : ℕ × ℕ × ℕ × ℕ × List ℕ)) = some (n, 0, 0, 0, 0, []) := by
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
    simp [hN]
  have hempty : (firstFrame x).isEmpty = decide (n = 0) := by
    rw [← hn, Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq, decodeNat_eq_zero_iff]
  simp only [rowsCheckRaw, check, ascending, gcCheck_eq hN hE hC, frameCountEq_decode hR, hn,
    hempty,
    all2_decode (P := keyLtRaw) (c := []) (Q := fun a b : VertexRow => decide (a.1 < b.1)) hR
      (decode_shift hR hs) fun ρ σ a b hρ hσ => by
        simp only [keyLtRaw, Option.some.inj (decode_pair_fields hρ).1,
          Option.some.inj (decode_pair_fields hσ).1],
    allF_decode (Q := rowOk k E R) hR fun ρ r hρ => rowOkRaw_eq hk hE hR hρ]

/-! ### The verifier is polynomial-time -/

private theorem polySkip : ∀ j, IsPolyTime fun s => skip j s
  | 0 => isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst
  | j + 1 => polyAfterFrame.comp (polySkip j)

private theorem polyJoins {Ew U V : List Bool → List Bool} (hE : IsPolyTime Ew)
    (hU : IsPolyTime U) (hV : IsPolyTime V) : IsPolyTime fun s => joinsRaw (Ew s) (U s) (V s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hD := Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit
  have hApp := @Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend
  have hPair : IsPolyTime fun s => pairEqRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (hF.comp hF) (hA.comp hF)) (polyNatEq (hF.comp hA) (hA.comp hA))
  exact combine Bool.and (polyNotB (polyNatEq hU hV))
    (combine Bool.or (polyAnyF hPair (hApp (hU.comp hD) hV) hE)
      (polyAnyF hPair (hApp (hV.comp hD) hU) hE))

private theorem polyPairCheckRaw : IsPolyTime fun s => pairOkRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have fld (j : ℕ) : IsPolyTime fun s => firstFrame (skip j (firstFrame s)) :=
    (hF.comp (polySkip j)).comp hF
  have hu : IsPolyTime fun s => firstFrame (afterFrame s) := hA.comp hF
  exact combine Bool.or (polyNotB (polyJoins (hF.comp hF) (fld 1) hu))
    (combine Bool.and
      (combine Bool.or (combine Bool.or (polyNatEq hu (fld 3)) (polyNatEq hu (fld 4)))
        (polyNatEq hu (fld 5)))
      (combine Bool.or (polyNatMemRaw (hF.comp (polySkip 6)) hu)
        (polyNatMemRaw (hA.comp (polySkip 5)) (fld 1))))

private theorem polyParentOkRaw :
    IsPolyTime fun s => parentOkRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hElem : IsPolyTime fun s => elemRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq hA (hF.comp hF)) (polyNatMemRaw (hF.comp (polySkip 5)) hA)
  exact combine Bool.and
    (polyNatLt ((hA.comp (polySkip 1)).comp hF) ((hF.comp (polySkip 1)).comp hF))
    (polyAllF hElem hA (hF.comp (polySkip 5)))

private theorem polyRowOkRaw : IsPolyTime fun s => rowOkRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hD := Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit
  have hApp := @Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend
  have fld (j : ℕ) : IsPolyTime fun s => firstFrame (skip j (afterFrame s)) :=
    (hA.comp (polySkip j)).comp hF
  have hE : IsPolyTime fun s => firstFrame (skip 1 (firstFrame s)) :=
    (hF.comp (polySkip 1)).comp hF
  have hR : IsPolyTime fun s => skip 2 (firstFrame s) := hF.comp (polySkip 2)
  have hB : IsPolyTime fun s => skip 5 (afterFrame s) := hA.comp (polySkip 5)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (polyNotB (polyFrameLt (hF.comp hF) hB))
      (polyNotB (polyNatEq (fld 2) (fld 3))))
      (polyNotB (polyNatEq (fld 2) (fld 4))))
      (polyNotB (polyNatEq (fld 3) (fld 4))))
      (polyJoins hE (hA.comp hF) (fld 2)))
      (polyJoins hE (hA.comp hF) (fld 3)))
      (polyJoins hE (hA.comp hF) (fld 4)))
      (polyAllF polyPairCheckRaw (hApp (hE.comp hD) hA) hR))
    (combine Bool.or (polyFrameCountEq
      (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) hB)
      (polyAnyF polyParentOkRaw hA hR))

private theorem polyRowsCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => rowsCheckRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hD := Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit
  have hApp := @Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend
  have hConst := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst
  have hN := hX.comp hF
  have hE := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  have hR := hW.comp hA
  have hKey : IsPolyTime fun s => keyLtRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatLt ((hA.comp hF).comp hF) ((hA.comp hA).comp hF)
  have hgc := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair
    (hApp (hApp (hN.comp hD) (hE.comp hD)) hN) (hW.comp hF)).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have hasc := polyAll2 hKey (hConst []) hR
    (hApp (hR.comp hA) ((hApp (hN.comp hD) (hConst (bitEncode
      ((0, 0, 0, 0, []) : ℕ × ℕ × ℕ × ℕ × List ℕ)))).comp hD))
  exact combine Bool.and (combine Bool.and (combine Bool.and hgc (polyFrameCountEq hN hR))
      (combine Bool.or (hN.comp polyIsEmpty) hasc))
    (polyAllF polyRowOkRaw (hApp (hK.comp hD) (hApp (hE.comp hD) hR)) hR)

private theorem polyRowsVerify : IsPolyTime rowsVerify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hn := polyDecodable_nat
  have hpair := polyDecodable_prod hn hn
  have hinst : PolyDecodable TreewidthInstance :=
    polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list hpair) hn)
  have hrow : PolyDecodable VertexRow := polyDecodable_prod hn (polyDecodable_prod hn
    (polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_prod hn
      (polyDecodable_list hn)))))
  have hcert : PolyDecodable RowCertificate :=
    polyDecodable_prod (polyDecodable_list hpair) (polyDecodable_list hrow)
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyRowsCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, rowsVerify]

/-- **TREEWIDTH OF CUBIC GRAPHS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem treewidthCubic_mem_NP :
    treewidthCubicDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 200 * (Polynomial.X + 1) ^ 3, rowsVerify, polyRowsVerify, fun x => ?_⟩
  cases hx : bitDecode (α := TreewidthInstance) x with
  | none => simp [treewidthCubicDec, hx, rowsVerify]
  | some i =>
    obtain ⟨n, E, k⟩ := i
    simp only [treewidthCubicDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hlen⟩ := complete hx hw hf
      refine ⟨bitEncode c, by simpa using hlen, ?_⟩
      simp only [rowsVerify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
      rw [rowsCheckRaw_eq hx (bitDecode_bitEncode c)]
      exact hc
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := RowCertificate) w with
      | none => simp [rowsVerify, hw] at hv
      | some c =>
        simp only [rowsVerify, hx, hw, Option.isSome_some, Bool.true_and] at hv
        rw [rowsCheckRaw_eq hx hw] at hv
        exact sound hv

end MetaMathlibExt.Complexity.NPComplete.TreewidthCubic
