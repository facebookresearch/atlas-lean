/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MatchingWithConflictPairsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# MATCHING WITH CONFLICT PAIRS belongs to NP

A certificate for an instance `(n, E, C, K)` has two parts.

The first part is a certificate of GRAPH COLORING for the instance `(n, E, n)`, read by the
verifier `GraphColoring.Verification.gcCheck`. Some certificate passes it exactly when `(n, E, n)`
is a well-formed GRAPH COLORING instance whose graph is `n`-colorable
(`GraphColoring.Verification.graphColoringDec_iff`). Every graph on `n` vertices is
`n`-colorable, so some first part passes exactly when the edge list `E` satisfies the conditions
that `WellFormed` asks of `n` and `E`.

The second part is a pair of lists `U` and `W`, read as the edges `(U[j], W[j])`. The check
`check` asks that `U` and `W` have the same length `K`, that each `(U[j], W[j])` is listed in `E`,
that the `2K` entries of `U` and `W` are pairwise distinct, that each conflict pair consists of
two different listed edges, and that each conflict pair has an edge that, as an unordered pair of
ends, is none of the edges `{U[j], W[j]}`. A matching with at least `K` edges that contains no
conflict pair has a submatching with exactly `K` edges that contains no conflict pair, so the
certificate lists exactly `K` edges.

* `check_sound`, `check_complete`: when `E` satisfies the conditions that `WellFormed` asks of `n`
  and `E`, a passing second part gives a well-formed, feasible instance; a well-formed, feasible
  instance passes the second part that lists `K` edges of a feasible matching, each written as
  `E` lists it (`list_of_feasible`).
* `verify`: the check on bit strings. It reads the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop`, tests that the entries of `U` and `W`
  are pairwise distinct with `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck` after
  normalizing them, and runs `gcCheck` on the first part (`polyVerify`); `checkRaw_eq` relates its
  reading of the second part to `check`.
* `length_certificate_le`: a certificate whose first part is within GRAPH COLORING's bound
  `15 (|y| + 1)²`, where `y` is the encoding of `(n, E, n)` that `reduce` builds from an encoding
  `x` of the instance, and whose second part lists `K` edges of a feasible matching of a
  well-formed instance, has at most `130 (|x| + 1)²` bits.
* `matchingWithConflictPairs_mem_NP`: MATCHING WITH CONFLICT PAIRS belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MatchingWithConflictPairs

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

/-! ### The check on decoded instances -/

/-- The pair `p` equals the pair `k`. -/
private def pairEq (k p : ℕ × ℕ) : Bool := decide (p.1 = k.1) && decide (p.2 = k.2)

/-- The edge with ends `k.1` and `k.2` is the edge with ends `u` and `w`. -/
private def sameEdge (k : ℕ × ℕ) (u w : ℕ) : Bool :=
  (decide (k.1 = u) && decide (k.2 = w)) || (decide (k.1 = w) && decide (k.2 = u))

private theorem pairEq_iff (k p : ℕ × ℕ) : pairEq k p = true ↔ p = k := by
  obtain ⟨a, b⟩ := k
  obtain ⟨c, d⟩ := p
  simp [pairEq]

private theorem sameEdge_iff (k : ℕ × ℕ) (u w : ℕ) :
    sameEdge k u w = true ↔ s(k.1, k.2) = s(u, w) := by
  simp only [sameEdge, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Sym2.eq_iff]

/-- The check of the matching part `(U, W)` of a certificate against a decoded instance
`(n, E, C, K)`: `U` and `W` have the same length, each `(U[j], W[j])` is listed in `E`, the
entries of `U ++ W` are pairwise distinct, `U` has `K` entries, each conflict pair consists of two
different listed edges, and for each conflict pair one of its two edges is no edge
`{U[j], W[j]}`. -/
private def check (i : MatchingWithConflictPairsInstance) (U W : List ℕ) : Bool :=
  (decide (U.length = W.length) && (U.zip W).all fun p => i.2.1.any (pairEq (p.1, p.2))) &&
    decide (U ++ W).Nodup && decide (U.length = i.2.2.2) &&
    i.2.2.1.all (fun c => i.2.1.any (pairEq c.1) && i.2.1.any (pairEq c.2) && !pairEq c.1 c.2) &&
    i.2.2.1.all fun c =>
      (decide (U.length = W.length) && (U.zip W).all fun p => !sameEdge c.1 p.1 p.2) ||
        (decide (U.length = W.length) && (U.zip W).all fun p => !sameEdge c.2 p.1 p.2)

/-- A list `L` of listed edges whose first and second ends are `2 |L|` distinct vertices, with
`K ≤ |L|`, and that misses one edge of each conflict pair, gives a feasible instance when the
edge list is well formed. -/
private theorem feasible_of_list {i : MatchingWithConflictPairsInstance}
    (hw : GraphColoring.WellFormed (i.1, i.2.1, i.1)) {L : List (ℕ × ℕ)}
    (hL : ∀ p ∈ L, p ∈ i.2.1) (hnd : (L.map Prod.fst ++ L.map Prod.snd).Nodup)
    (hK : i.2.2.2 ≤ L.length)
    (hfree : ∀ c ∈ i.2.2.1, (∀ p ∈ L, s(c.1.1, c.1.2) ≠ s(p.1, p.2)) ∨
      ∀ p ∈ L, s(c.2.1, c.2.2) ≠ s(p.1, p.2)) :
    MatchingWithConflictPairsFeasible i := by
  obtain ⟨n, E, C, K⟩ := i
  dsimp only at hw hL hK hfree ⊢
  obtain ⟨-, hE⟩ := hw
  rw [List.nodup_append] at hnd
  obtain ⟨hnd₁, hnd₂, hdisj⟩ := hnd
  have inj₁ := List.inj_on_of_nodup_map hnd₁
  have inj₂ := List.inj_on_of_nodup_map hnd₂
  have hLnd : L.Nodup := List.Nodup.of_map _ hnd₁
  have hdisj' : ∀ p ∈ L, ∀ q ∈ L, p.1 ≠ q.2 := fun p hp q hq =>
    hdisj _ (List.mem_map_of_mem hp) _ (List.mem_map_of_mem hq)
  have hlt : ∀ p ∈ L, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2 := fun p hp =>
    ⟨(hE p (hL p hp)).1, (hE p (hL p hp)).2.1, (hE p (hL p hp)).2.2.1⟩
  let M : (Graph (n, E, C, K)).Subgraph :=
    { verts := {v | ∃ p ∈ L, (v : ℕ) = p.1 ∨ (v : ℕ) = p.2}
      Adj := fun a b => ∃ p ∈ L, ((a : ℕ) = p.1 ∧ (b : ℕ) = p.2) ∨ ((a : ℕ) = p.2 ∧ (b : ℕ) = p.1)
      adj_sub := by
        rintro a b ⟨p, hp, h | h⟩
        · refine ⟨fun hab => (hlt p hp).2.2 ?_, Or.inl ?_⟩
          · rw [← h.1, ← h.2, hab]
          · change ((a : ℕ), (b : ℕ)) ∈ E
            rw [h.1, h.2]
            exact hL p hp
        · refine ⟨fun hab => (hlt p hp).2.2 ?_, Or.inr ?_⟩
          · rw [← h.1, ← h.2, hab]
          · change ((b : ℕ), (a : ℕ)) ∈ E
            rw [h.1, h.2]
            exact hL p hp
      edge_vert := by
        rintro a b ⟨p, hp, h | h⟩
        · exact ⟨p, hp, Or.inl h.1⟩
        · exact ⟨p, hp, Or.inr h.1⟩
      symm := ⟨fun a b ⟨p, hp, h⟩ => ⟨p, hp, Or.imp And.symm And.symm h.symm⟩⟩ }
  have uniq : ∀ {v a b : Fin n}, M.Adj v a → M.Adj v b → a = b := by
    rintro v a b ⟨p, hp, hpa⟩ ⟨q, hq, hqb⟩
    apply Fin.ext
    rcases hpa with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases hqb with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
    · obtain rfl := inj₁ hp hq (h₁.symm.trans h₃)
      rw [h₂, h₄]
    · exact absurd (h₁.symm.trans h₃) (hdisj' p hp q hq)
    · exact absurd (h₃.symm.trans h₁) (hdisj' q hq p hp)
    · obtain rfl := inj₂ hp hq (h₁.symm.trans h₃)
      rw [h₂, h₄]
  refine ⟨M, ?_, ?_, ?_⟩
  · rintro v ⟨p, hp, hv | hv⟩
    · exact ⟨⟨p.2, (hlt p hp).2.1⟩, ⟨p, hp, Or.inl ⟨hv, rfl⟩⟩, fun w hw =>
        uniq hw ⟨p, hp, Or.inl ⟨hv, rfl⟩⟩⟩
    · exact ⟨⟨p.1, (hlt p hp).1⟩, ⟨p, hp, Or.inr ⟨hv, rfl⟩⟩, fun w hw =>
        uniq hw ⟨p, hp, Or.inr ⟨hv, rfl⟩⟩⟩
  · let f : ℕ × ℕ → Sym2 ℕ := fun p => s(p.1, p.2)
    have hsub : (↑(L.map f).toFinset : Set (Sym2 ℕ)) ⊆ Sym2.map Fin.val '' M.edgeSet := by
      intro z hz
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hz
      obtain ⟨p, hp, rfl⟩ := hz
      exact ⟨s(⟨p.1, (hlt p hp).1⟩, ⟨p.2, (hlt p hp).2.1⟩),
        SimpleGraph.Subgraph.mem_edgeSet.mpr ⟨p, hp, Or.inl ⟨rfl, rfl⟩⟩, Sym2.map_mk _ _ _⟩
    have hnodup : (L.map f).Nodup := by
      refine hLnd.map_on fun p hp q hq hpq => ?_
      rcases Sym2.eq_iff.mp hpq with ⟨h₁, -⟩ | ⟨h₁, -⟩
      · exact inj₁ hp hq h₁
      · exact absurd h₁ (hdisj' p hp q hq)
    calc K ≤ L.length := hK
      _ = (L.map f).toFinset.card := by rw [List.toFinset_card_of_nodup hnodup, List.length_map]
      _ = (↑(L.map f).toFinset : Set (Sym2 ℕ)).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ (Sym2.map Fin.val '' M.edgeSet).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = M.edgeSet.ncard := Set.ncard_image_of_injective _ (Sym2.map.injective Fin.val_injective)
  · rintro c hc ⟨h₁, h₂⟩
    have back : ∀ z ∈ Sym2.map Fin.val '' M.edgeSet, ∃ p ∈ L, z = s(p.1, p.2) := by
      rintro z ⟨y, hy, rfl⟩
      induction y using Sym2.ind with
      | h a b =>
        obtain ⟨p, hp, h | h⟩ := SimpleGraph.Subgraph.mem_edgeSet.mp hy
        · exact ⟨p, hp, by rw [Sym2.map_mk, h.1, h.2]⟩
        · exact ⟨p, hp, by rw [Sym2.map_mk, h.1, h.2, Sym2.eq_swap]⟩
    obtain ⟨p, hp, hp'⟩ := back _ h₁
    obtain ⟨q, hq, hq'⟩ := back _ h₂
    rcases hfree c hc with h | h
    · exact h p hp hp'
    · exact h q hq hq'

/-- A feasible well-formed instance has a list of `K` listed edges whose first and second ends are
`2K` distinct vertices and that misses one edge of each conflict pair. -/
private theorem list_of_feasible {i : MatchingWithConflictPairsInstance} (hw : WellFormed i)
    (hf : MatchingWithConflictPairsFeasible i) :
    ∃ L : List (ℕ × ℕ), L.length = i.2.2.2 ∧ (∀ p ∈ L, p ∈ i.2.1) ∧
      (L.map Prod.fst ++ L.map Prod.snd).Nodup ∧
      ∀ c ∈ i.2.2.1, (∀ p ∈ L, s(c.1.1, c.1.2) ≠ s(p.1, p.2)) ∨
        ∀ p ∈ L, s(c.2.1, c.2.2) ≠ s(p.1, p.2) := by
  classical
  obtain ⟨n, E, C, K⟩ := i
  obtain ⟨⟨hEnd, hE⟩, -⟩ := hw
  obtain ⟨M, hM, hK, hC⟩ := hf
  dsimp only at hEnd hE hK hC ⊢
  set img := Sym2.map Fin.val '' M.edgeSet with himg
  set L₀ := E.filter fun e => decide (s(e.1, e.2) ∈ img) with hL₀
  have hmem₀ : ∀ {e}, e ∈ L₀ ↔ e ∈ E ∧ s(e.1, e.2) ∈ img := by simp [L₀]
  -- An edge of `img` is an adjacency of `M` with its ends in the given order.
  have hadj : ∀ {x y : ℕ}, s(x, y) ∈ img →
      ∃ a b : Fin n, (a : ℕ) = x ∧ (b : ℕ) = y ∧ M.Adj a b := by
    rintro x y ⟨z, hz, hzxy⟩
    induction z using Sym2.ind with
    | h a b =>
      rw [Sym2.map_mk, Sym2.eq_iff] at hzxy
      rw [SimpleGraph.Subgraph.mem_edgeSet] at hz
      rcases hzxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨a, b, rfl, rfl, hz⟩
      · exact ⟨b, a, rfl, rfl, hz.symm⟩
  have uniq : ∀ {v a b : Fin n}, M.Adj v a → M.Adj v b → a = b := fun h₁ h₂ =>
    (hM (M.edge_vert h₁)).unique h₁ h₂
  have hcount : K ≤ L₀.length := by
    let f : ℕ × ℕ → Sym2 ℕ := fun p => s(p.1, p.2)
    have hsub : img ⊆ ↑(L₀.map f).toFinset := by
      rintro z ⟨y, hy, rfl⟩
      induction y using Sym2.ind with
      | h a b =>
        have hab := M.adj_sub (SimpleGraph.Subgraph.mem_edgeSet.mp hy)
        simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hab
        simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map]
        rcases hab.2 with h | h
        · exact ⟨((a : ℕ), (b : ℕ)), hmem₀.mpr ⟨h, s(a, b), hy, rfl⟩, rfl⟩
        · refine ⟨((b : ℕ), (a : ℕ)), hmem₀.mpr ⟨h, s(a, b), hy, ?_⟩, ?_⟩
          · simp [Sym2.eq_swap]
          · simp [f, Sym2.eq_swap]
    calc K ≤ M.edgeSet.ncard := hK
      _ = img.ncard := (Set.ncard_image_of_injective _ (Sym2.map.injective Fin.val_injective)).symm
      _ ≤ (↑(L₀.map f).toFinset : Set (Sym2 ℕ)).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = (L₀.map f).toFinset.card := Set.ncard_coe_finset _
      _ ≤ (L₀.map f).length := List.toFinset_card_le _
      _ = L₀.length := List.length_map _
  have hLmem : ∀ p ∈ L₀.take K, p ∈ E ∧ s(p.1, p.2) ∈ img := fun p hp =>
    hmem₀.mp (List.mem_of_mem_take hp)
  refine ⟨L₀.take K, ?_, fun p hp => (hLmem p hp).1, ?_, ?_⟩
  · rw [List.length_take]
    omega
  · have hLnd : (L₀.take K).Nodup :=
      hEnd.sublist ((List.take_sublist _ _).trans List.filter_sublist)
    rw [List.nodup_append]
    refine ⟨hLnd.map_on ?_, hLnd.map_on ?_, ?_⟩
    · intro p hp q hq hpq
      obtain ⟨a, b, ha, hb, hab⟩ := hadj (hLmem p hp).2
      obtain ⟨a', b', ha', hb', hab'⟩ := hadj (hLmem q hq).2
      obtain rfl : a = a' := Fin.ext (by rw [ha, ha', hpq])
      obtain rfl := uniq hab hab'
      exact Prod.ext hpq (hb.symm.trans hb')
    · intro p hp q hq hpq
      obtain ⟨a, b, ha, hb, hab⟩ := hadj (hLmem p hp).2
      obtain ⟨a', b', ha', hb', hab'⟩ := hadj (hLmem q hq).2
      obtain rfl : b = b' := Fin.ext (by rw [hb, hb', hpq])
      obtain rfl := uniq hab.symm hab'.symm
      exact Prod.ext (ha.symm.trans ha') hpq
    · intro x hx y hy hxy
      simp only [List.mem_map] at hx hy
      obtain ⟨p, hp, rfl⟩ := hx
      obtain ⟨q, hq, rfl⟩ := hy
      obtain ⟨a, b, ha, hb, hab⟩ := hadj (hLmem p hp).2
      obtain ⟨a', b', ha', hb', hab'⟩ := hadj (hLmem q hq).2
      obtain rfl : b' = a := Fin.ext (by rw [hb', ha, hxy])
      obtain rfl := uniq hab hab'.symm
      apply (hE q (hLmem q hq).1).2.2.2
      have hqp : (q.2, q.1) = p := Prod.ext (by rw [← hxy]) (by rw [← ha', hb])
      rw [hqp]
      exact (hLmem p hp).1
  · intro c hc
    by_cases h₁ : s(c.1.1, c.1.2) ∈ img
    · right
      intro p hp hcp
      exact hC c hc ⟨h₁, by rw [hcp]; exact (hLmem p hp).2⟩
    · left
      intro p hp hcp
      exact h₁ (by rw [hcp]; exact (hLmem p hp).2)

/-- **Soundness.** A passing matching part gives a well-formed, feasible instance when the edge
list is well formed. -/
private theorem check_sound {i : MatchingWithConflictPairsInstance} {U W : List ℕ}
    (hg : GraphColoring.WellFormed (i.1, i.2.1, i.1)) (h : check i U W = true) :
    WellFormed i ∧ MatchingWithConflictPairsFeasible i := by
  obtain ⟨n, E, C, K⟩ := i
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, Bool.not_eq_true', pairEq_iff] at h
  obtain ⟨⟨⟨⟨⟨hlen, hin⟩, hnd⟩, hK⟩, hC⟩, hfree⟩ := h
  have h₁ : (U.zip W).map Prod.fst = U := List.map_fst_zip hlen.le
  have h₂ : (U.zip W).map Prod.snd = W := List.map_snd_zip hlen.ge
  refine ⟨⟨hg, fun c hc => ?_⟩, feasible_of_list hg (L := U.zip W) (fun p hp => ?_) ?_ ?_ ?_⟩
  · obtain ⟨⟨⟨e, he, rfl⟩, ⟨e', he', rfl⟩⟩, hne⟩ := hC c hc
    exact ⟨he, he', fun h => by simp [pairEq, h] at hne⟩
  · obtain ⟨e, he, rfl⟩ := hin p hp
    exact he
  · rw [h₁, h₂]
    exact hnd
  · dsimp only
    rw [List.length_zip, ← hlen, Nat.min_self, hK]
  · intro c hc
    rcases hfree c hc with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inl fun p hp hcp => by
        have := h p hp
        rw [← Bool.not_eq_true, sameEdge_iff] at this
        exact this hcp
    · exact Or.inr fun p hp hcp => by
        have := h p hp
        rw [← Bool.not_eq_true, sameEdge_iff] at this
        exact this hcp

/-- **Completeness.** A list of `K` listed edges whose first and second ends are `2K` distinct
vertices and that misses one edge of each conflict pair passes as the matching part, when the
conflict pairs are well formed. -/
private theorem check_complete {i : MatchingWithConflictPairsInstance} (hw : WellFormed i)
    {L : List (ℕ × ℕ)} (hK : L.length = i.2.2.2) (hE : ∀ p ∈ L, p ∈ i.2.1)
    (hnd : (L.map Prod.fst ++ L.map Prod.snd).Nodup)
    (hfree : ∀ c ∈ i.2.2.1, (∀ p ∈ L, s(c.1.1, c.1.2) ≠ s(p.1, p.2)) ∨
      ∀ p ∈ L, s(c.2.1, c.2.2) ≠ s(p.1, p.2)) :
    check i (L.map Prod.fst) (L.map Prod.snd) = true := by
  obtain ⟨n, E, C, K⟩ := i
  obtain ⟨-, hC⟩ := hw
  dsimp only at hK hE hfree hC
  have hz : (L.map Prod.fst).zip (L.map Prod.snd) = L := by
    rw [← List.unzip_fst, ← List.unzip_snd, List.zip_unzip]
  simp only [check, hz, List.length_map, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.any_eq_true, Bool.not_eq_true', pairEq_iff, true_and, hnd, hK,
    and_true]
  refine ⟨⟨fun p hp => ⟨p, hE p hp, rfl⟩, fun c hc => ?_⟩, fun c hc => ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hC c hc
    refine ⟨⟨⟨c.1, h₁, rfl⟩, ⟨c.2, h₂, rfl⟩⟩, ?_⟩
    simpa [pairEq, Prod.ext_iff] using fun h₄ h₅ => h₃ (Prod.ext h₄ h₅).symm
  · rcases hfree c hc with h | h
    · refine Or.inl fun p hp => ?_
      rw [← Bool.not_eq_true, sameEdge_iff]
      exact h p hp
    · refine Or.inr fun p hp => ?_
      rw [← Bool.not_eq_true, sameEdge_iff]
      exact h p hp

/-! ### The check on raw bit strings -/

/-- A pair `p` with the values of the pair `k`, read on `delimit k ++ p`. -/
private def pairEqRaw (k p : List Bool) : Bool :=
  decide (decodeNat (firstFrame p) = decodeNat (firstFrame k)) &&
    decide (decodeNat (afterFrame p) = decodeNat (afterFrame k))

/-- The edge `(u, w)` is listed in the edge list `e`, read on `delimit e ++ delimit u ++ w`. -/
private def inEdgesRaw (e u w : List Bool) : Bool :=
  anyF pairEqRaw (delimit u ++ w) e

/-- A conflict pair `c` consists of two different edges listed in `e`, read on `delimit e ++ c`. -/
private def conflictOkRaw (e c : List Bool) : Bool :=
  anyF pairEqRaw (firstFrame c) e && anyF pairEqRaw (afterFrame c) e &&
    !pairEqRaw (firstFrame c) (afterFrame c)

/-- The edge `k` is not the edge with ends `u` and `w`, read on `delimit k ++ delimit u ++ w`. -/
private def offEdgeRaw (k u w : List Bool) : Bool :=
  !((decide (decodeNat (firstFrame k) = decodeNat u) &&
      decide (decodeNat (afterFrame k) = decodeNat w)) ||
    (decide (decodeNat (firstFrame k) = decodeNat w) &&
      decide (decodeNat (afterFrame k) = decodeNat u)))

/-- One of the two edges of a conflict pair `c` is no edge of the matching part `m`, read on
`delimit m ++ c`. -/
private def conflictFreeRaw (m c : List Bool) : Bool :=
  all2 offEdgeRaw (firstFrame c) (firstFrame m) (afterFrame m) ||
    all2 offEdgeRaw (afterFrame c) (firstFrame m) (afterFrame m)

-- The finite-state scan that normalizes one binary payload (`normalizeNat`); the k-ANONYMITY
-- membership module has the same scan as a private helper.
private def normStep (_ : Option Bool) (b : Bool) : Option Bool × List Bool := (some b, [b])

private def normFinish (q : Option Bool) : List Bool := if q = some false then [true] else []

/-- The check on a raw instance `x` and a raw matching part `m`. -/
private def checkRaw (x m : List Bool) : Bool :=
  all2 inEdgesRaw (firstFrame (afterFrame x)) (firstFrame m) (afterFrame m) &&
    Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck false
      (Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap normStep normFinish none
        (firstFrame m ++ afterFrame m)) [true, true] &&
    frameCountEq (afterFrame (afterFrame (afterFrame x))) (firstFrame m) &&
    allF conflictOkRaw (firstFrame (afterFrame x)) (firstFrame (afterFrame (afterFrame x))) &&
    allF conflictFreeRaw m (firstFrame (afterFrame (afterFrame x)))

-- Reading a certificate part with the GRAPH COLORING verifier, as here, is also how CUT COVER's
-- membership proof uses it; this glue stays private to each proof.

/-- The GRAPH COLORING instance `(n, E, n)` of a raw instance `x`. -/
private def reduce (x : List Bool) : List Bool :=
  delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x)

/-- **The verifier.** The instance and the matching part decode, the first part of the certificate
passes the GRAPH COLORING check for `(n, E, n)`, and the matching part passes the check. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MatchingWithConflictPairsInstance) q.1).isSome &&
    (bitDecode (α := List ℕ × List ℕ) (afterFrame q.2)).isSome &&
    GraphColoring.Verification.gcCheck (reduce q.1) (firstFrame q.2) &&
    checkRaw q.1 (afterFrame q.2)

/-! ### The raw check reads the decoded instance -/

private theorem pairEqRaw_eq (k p : List Bool) {v : ℕ × ℕ} (hp : bitDecode p = some v) :
    pairEqRaw k p = pairEq (decodeNat (firstFrame k), decodeNat (afterFrame k)) v := by
  obtain ⟨v₁, v₂⟩ := v
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hp
  have e₁ : decodeNat (firstFrame p) = v₁ := Option.some.inj h₁
  have e₂ : decodeNat (afterFrame p) = v₂ := Option.some.inj h₂
  simp only [pairEqRaw, pairEq, e₁, e₂]

private theorem inEdgesRaw_eq {e : List Bool} {E : List (ℕ × ℕ)} (he : bitDecode e = some E)
    (u w : List Bool) : inEdgesRaw e u w = E.any (pairEq (decodeNat u, decodeNat w)) := by
  rw [inEdgesRaw, anyF_decode he]
  intro p v hp
  rw [pairEqRaw_eq _ p hp, firstFrame_delimit, afterFrame_delimit]

private theorem conflictOkRaw_eq {e c : List Bool} {E : List (ℕ × ℕ)}
    {cv : (ℕ × ℕ) × (ℕ × ℕ)} (he : bitDecode e = some E) (hc : bitDecode c = some cv) :
    conflictOkRaw e c = (E.any (pairEq cv.1) && E.any (pairEq cv.2) && !pairEq cv.1 cv.2) := by
  obtain ⟨⟨a, b⟩, ⟨a', b'⟩⟩ := cv
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hc
  obtain ⟨h₁₁, h₁₂⟩ := decode_pair_fields h₁
  have e₁ : decodeNat (firstFrame (firstFrame c)) = a := Option.some.inj h₁₁
  have e₂ : decodeNat (afterFrame (firstFrame c)) = b := Option.some.inj h₁₂
  obtain ⟨h₂₁, h₂₂⟩ := decode_pair_fields h₂
  have e₃ : decodeNat (firstFrame (afterFrame c)) = a' := Option.some.inj h₂₁
  have e₄ : decodeNat (afterFrame (afterFrame c)) = b' := Option.some.inj h₂₂
  rw [conflictOkRaw, anyF_decode he (Q := pairEq (a, b)) fun p v hp => by
      rw [pairEqRaw_eq _ p hp, e₁, e₂],
    anyF_decode he (Q := pairEq (a', b')) fun p v hp => by rw [pairEqRaw_eq _ p hp, e₃, e₄],
    pairEqRaw_eq _ _ h₂, e₁, e₂]

private theorem offEdgeRaw_eq {k : List Bool} {kv : ℕ × ℕ} (hk : bitDecode k = some kv)
    (u w : List Bool) : offEdgeRaw k u w = !sameEdge kv (decodeNat u) (decodeNat w) := by
  obtain ⟨k₁, k₂⟩ := kv
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hk
  have e₁ : decodeNat (firstFrame k) = k₁ := Option.some.inj h₁
  have e₂ : decodeNat (afterFrame k) = k₂ := Option.some.inj h₂
  simp only [offEdgeRaw, sameEdge, e₁, e₂]

private theorem conflictFreeRaw_eq {m c : List Bool} {U W : List ℕ}
    {cv : (ℕ × ℕ) × (ℕ × ℕ)} (hm : bitDecode m = some (U, W)) (hc : bitDecode c = some cv) :
    conflictFreeRaw m c =
      ((decide (U.length = W.length) && (U.zip W).all fun p => !sameEdge cv.1 p.1 p.2) ||
        (decide (U.length = W.length) && (U.zip W).all fun p => !sameEdge cv.2 p.1 p.2)) := by
  obtain ⟨c₁, c₂⟩ := cv
  obtain ⟨hU, hW⟩ := decode_pair_fields hm
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hc
  rw [conflictFreeRaw,
    all2_decode hU hW (Q := fun a b => !sameEdge c₁ a b) fun u w a b hu hw => by
      rw [offEdgeRaw_eq h₁, (Option.some.inj hu : decodeNat u = a),
        (Option.some.inj hw : decodeNat w = b)],
    all2_decode hU hW (Q := fun a b => !sameEdge c₂ a b) fun u w a b hu hw => by
      rw [offEdgeRaw_eq h₂, (Option.some.inj hu : decodeNat u = a),
        (Option.some.inj hw : decodeNat w = b)]]

private theorem scan_norm_aux (p : List Bool) (q : Option Bool) :
    Cslib.Complexity.PolynomialEncoding.StreamScan.scan normStep normFinish q p =
      p ++ normFinish (p.getLast?.or q) := by
  induction p generalizing q with
  | nil => rfl
  | cons b p ih =>
    simp only [Cslib.Complexity.PolynomialEncoding.StreamScan.scan, normStep, ih,
      List.cons_append]
    cases p <;> simp [List.getLast?_cons]

private theorem scan_norm (p : List Bool) :
    Cslib.Complexity.PolynomialEncoding.StreamScan.scan normStep normFinish none p =
      Cslib.Complexity.FramedCNF.normalizeNat p := by
  rw [scan_norm_aux, Cslib.Complexity.FramedCNF.normalizeNat]
  cases h : p.getLast? with
  | none => simp [normFinish]
  | some b => cases b <;> simp [normFinish]

/-- On decoded lists `U` and `W`, the multiplicity check on the normalized entries of `U ++ W`
says that they are pairwise distinct. -/
private theorem countCheck_eq {u w : List Bool} {U W : List ℕ}
    (hu : bitDecode (α := List ℕ) u = some U) (hw : bitDecode (α := List ℕ) w = some W) :
    Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck false
      (Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap normStep normFinish none (u ++ w))
      [true, true] = decide (U ++ W).Nodup := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at hu hw
  obtain ⟨us, hus, rfl⟩ := Option.map_eq_some_iff.mp hu
  obtain ⟨ws, hws, rfl⟩ := Option.map_eq_some_iff.mp hw
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hus,
    Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hws, ← List.flatten_append,
    ← List.map_append, Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap_frames]
  have hl : ((us ++ ws).map fun p =>
      delimit (Cslib.Complexity.PolynomialEncoding.StreamScan.scan normStep normFinish none p)) =
      (((us ++ ws).map decodeNat).map encodeNat).map delimit := by
    simp [scan_norm, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, Function.comp_def]
  have hinj : Function.Injective encodeNat := fun a b h => by
    simpa only [decode_encodeNat] using congrArg decodeNat h
  rw [hl, ← List.map_append]
  simp only [Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck,
    undelimitBlocks_flatten_delimit]
  generalize (us ++ ws).map decodeNat = V
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff, ← List.nodup_map_iff hinj,
    List.nodup_iff_count_le_one]
  constructor
  · intro h a
    by_cases ha : a ∈ V.map encodeNat
    · have := h a ha
      simp only [List.length_cons, List.length_nil, beq_iff_eq, decide_eq_false_iff_not,
        not_le] at this
      omega
    · rw [List.count_eq_zero_of_not_mem ha]
      omega
  · intro h a _
    have := h a
    simp only [List.length_cons, List.length_nil, beq_iff_eq, decide_eq_false_iff_not, not_le]
    omega

/-- On a decoded instance `(n, E, C, K)`, `reduce` gives an encoding of the GRAPH COLORING
instance `(n, E, n)`. -/
private theorem decode_reduce {x : List Bool} {i : MatchingWithConflictPairsInstance}
    (hx : bitDecode x = some i) :
    bitDecode (α := GraphColoring.GraphColoringInstance) (reduce x) = some (i.1, i.2.1, i.1) := by
  have pair : ∀ {α β : Type} [BitstringEncoding α] [BitstringEncoding β] {p r : List Bool}
      {a : α} {b : β}, bitDecode p = some a → bitDecode r = some b →
        bitDecode (α := α × β) (delimit p ++ r) = some (a, b) := by
    intro α β _ _ p r a b hp hr
    have hs := decode_pair_isSome (α := α) (β := β) (delimit p ++ r)
    rw [undelimit_delimit, firstFrame_delimit, afterFrame_delimit, hp, hr] at hs
    obtain ⟨⟨a', b'⟩, h⟩ := Option.isSome_iff_exists.mp (by simpa using hs)
    obtain ⟨ha, hb⟩ := decode_pair_fields h
    rw [firstFrame_delimit, hp, Option.some.injEq] at ha
    rw [afterFrame_delimit, hr, Option.some.injEq] at hb
    rw [h, ha, hb]
  obtain ⟨n, E, C, K⟩ := i
  obtain ⟨hN, hR⟩ := decode_pair_fields hx
  obtain ⟨hE, -⟩ := decode_pair_fields hR
  exact pair hN (pair hE hN)

/-- On a decoded instance and matching part, the raw check is the check. -/
private theorem checkRaw_eq {x m : List Bool} {i : MatchingWithConflictPairsInstance}
    {U W : List ℕ} (hx : bitDecode x = some i) (hm : bitDecode m = some (U, W)) :
    checkRaw x m = check i U W := by
  obtain ⟨n, E, C, K⟩ := i
  obtain ⟨-, hR⟩ := decode_pair_fields hx
  obtain ⟨hE, hR'⟩ := decode_pair_fields hR
  obtain ⟨hC, hK⟩ := decode_pair_fields hR'
  obtain ⟨hU, hW⟩ := decode_pair_fields hm
  have eK : decodeNat (afterFrame (afterFrame (afterFrame x))) = K := Option.some.inj hK
  rw [checkRaw, check,
    all2_decode hU hW (Q := fun a b => E.any (pairEq (a, b))) fun u w a b hu hw => by
      rw [inEdgesRaw_eq hE, (Option.some.inj hu : decodeNat u = a),
        (Option.some.inj hw : decodeNat w = b)],
    countCheck_eq hU hW, frameCountEq_decode hU, eK,
    allF_decode hC fun c cv hc => conflictOkRaw_eq hE hc,
    allF_decode hC fun c cv hc => conflictFreeRaw_eq hm hc]

private theorem verify_of_decode_none {x : List Bool}
    (hx : bitDecode (α := MatchingWithConflictPairsInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X M : List Bool → List Bool} (hX : IsPolyTime X)
    (hM : IsPolyTime M) : IsPolyTime fun s => checkRaw (X s) (M s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hPair : IsPolyTime fun s => pairEqRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF)) (polyNatEq (hA.comp hA) (hF.comp hA))
  have hIn : IsPolyTime fun s =>
      inEdgesRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyAnyF hPair (polyPack (hA.comp hF) (hA.comp hA)) hF
  have hOk : IsPolyTime fun s => conflictOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyAnyF hPair (hA.comp hF) hF)
      (polyAnyF hPair (hA.comp hA) hF)) (polyNotB (hA.comp hPair))
  have hOff : IsPolyTime fun s =>
      offEdgeRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyNotB (combine Bool.or
      (combine Bool.and (polyNatEq (hF.comp hF) (hA.comp hF)) (polyNatEq (hF.comp hA) (hA.comp hA)))
      (combine Bool.and (polyNatEq (hF.comp hF) (hA.comp hA))
        (polyNatEq (hF.comp hA) (hA.comp hF))))
  have hFree : IsPolyTime fun s => conflictFreeRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyAll2 hOff (hA.comp hF) (hF.comp hF) (hF.comp hA))
      (polyAll2 hOff (hA.comp hA) (hF.comp hF) (hF.comp hA))
  have hE := (hX.comp hA).comp hF
  have hC := ((hX.comp hA).comp hA).comp hF
  have hK := ((hX.comp hA).comp hA).comp hA
  have hU := hM.comp hF
  have hW := hM.comp hA
  have hCount := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair
    ((Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend hU hW).comp
      (Cslib.Complexity.PolynomialEncoding.FrameMap.polyFrameMap normStep normFinish none))
    (polyConst [true, true])).comp
    (Cslib.Complexity.PolynomialEncoding.FrameCount.isPolyTime_countCheck false)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyAll2 hIn hE hU hW) hCount) (polyFrameCountEq hK hU)) (polyAllF hOk hE hC))
    (polyAllF hFree hM hC)

private theorem polyReduce : IsPolyTime reduce :=
  polyPack polyFirstFrame (polyPack (polyAfterFrame.comp polyFirstFrame) polyFirstFrame)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable MatchingWithConflictPairsInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat))) polyDecodable_nat))
  have hcert : PolyDecodable (List ℕ × List ℕ) :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_list polyDecodable_nat)
  have hgc := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair (hX.comp polyReduce)
    (hW.comp polyFirstFrame)).comp GraphColoring.Verification.isPolyTime_gcCheck
  have h := combine Bool.and (combine Bool.and (combine Bool.and (hinst _ hX)
    (hcert _ (hW.comp polyAfterFrame))) hgc) (polyCheckRaw hX (hW.comp polyAfterFrame))
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem length_reduce_le {x : List Bool} {i : MatchingWithConflictPairsInstance}
    (hx : bitDecode x = some i) : (reduce x).length ≤ 2 * x.length := by
  obtain ⟨n, E, C, K⟩ := i
  obtain ⟨Np, r₁, rfl, -, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Ep, r₂, rfl, -, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  simp only [reduce, firstFrame_delimit, afterFrame_delimit, List.length_append, length_delimit]
  omega

/-- **The certificate is short.** A certificate whose first part passes GRAPH COLORING's length
bound, and whose matching part lists `K` distinct listed edges of a well-formed instance, has at
most `130 (|x| + 1)²` bits on an encoding `x`. -/
private theorem length_certificate_le {x : List Bool} {i : MatchingWithConflictPairsInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) {L : List (ℕ × ℕ)}
    (hK : L.length = i.2.2.2) (hE : ∀ p ∈ L, p ∈ i.2.1)
    (hnd : (L.map Prod.fst ++ L.map Prod.snd).Nodup) {w₁ : List Bool}
    (hw₁ : w₁.length ≤ GraphColoring.Verification.witnessBound.eval (reduce x).length) :
    (delimit w₁ ++ bitEncode (L.map Prod.fst, L.map Prod.snd)).length ≤
      (Polynomial.C 130 * (Polynomial.X + 1) ^ 2).eval x.length := by
  obtain ⟨n, E, C, K⟩ := i
  obtain ⟨⟨-, hEw⟩, -⟩ := hw
  dsimp only at hK hE hEw
  rw [GraphColoring.Verification.eval_witnessBound] at hw₁
  have hR := length_reduce_le hx
  have hLnd : L.Nodup := List.Nodup.of_map _ (List.nodup_append.mp hnd).1
  have hKE : K ≤ E.length := hK ▸ (hLnd.subperm fun p hp => hE p hp).length_le
  have hEx : E.length ≤ x.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
  obtain ⟨Np, r, rfl, hNp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  have hn : n.size ≤ Np.length + 1 := by
    have e : decodeNat Np = n := Option.some.inj hNp
    rw [← e, ← MetaMathlibExt.BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le Np
  have h₁ := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le (L.map Prod.fst) n.size
    fun a ha => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      exact Nat.size_le_size (hEw p (hE p hp)).1.le
  have h₂ := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le (L.map Prod.snd) n.size
    fun a ha => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      exact Nat.size_le_size (hEw p (hE p hp)).2.1.le
  rw [List.length_map, hK] at h₁ h₂
  have he : bitEncode (L.map Prod.fst, L.map Prod.snd) =
      delimit (bitEncode (L.map Prod.fst)) ++ bitEncode (L.map Prod.snd) := rfl
  have hNpX : Np.length ≤ (delimit Np ++ r).length := by
    simp only [List.length_append, length_delimit]
    omega
  have hlen : (delimit w₁ ++ bitEncode (L.map Prod.fst, L.map Prod.snd)).length =
      2 * w₁.length + 1 +
        (2 * (bitEncode (L.map Prod.fst)).length + 1 + (bitEncode (L.map Prod.snd)).length) := by
    simp only [he, List.length_append, length_delimit]
  rw [hlen]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  generalize (delimit Np ++ r).length = X at *
  generalize (reduce (delimit Np ++ r)).length = R at *
  have hm : K * (2 * n.size + 1) ≤ X * (2 * X + 3) := Nat.mul_le_mul (by omega) (by omega)
  have hr : (R + 1) ^ 2 ≤ (2 * X + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  nlinarith

/-- **MATCHING WITH CONFLICT PAIRS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem matchingWithConflictPairs_mem_NP :
    matchingWithConflictPairsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 130 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MatchingWithConflictPairsInstance) x with
  | none =>
    simp [matchingWithConflictPairsDec, hx, verify_of_decode_none hx]
  | some i =>
    simp only [matchingWithConflictPairsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨L, hLK, hLE, hLnd, hLfree⟩ := list_of_feasible hw hf
      have hgc : GraphColoring.graphColoringDec (reduce x) = true := by
        simp only [GraphColoring.graphColoringDec, decode_reduce hx, decide_eq_true_eq]
        exact ⟨hw.1, by simpa [GraphColoring.GraphColoringFeasible] using
          (GraphColoring.Graph (i.1, i.2.1, i.1)).colorable_of_fintype⟩
      obtain ⟨w₁, hw₁, hc₁⟩ :=
        (GraphColoring.Verification.graphColoringDec_iff (reduce x)).mp hgc
      refine ⟨delimit w₁ ++ bitEncode (L.map Prod.fst, L.map Prod.snd),
        length_certificate_le hx hw hLK hLE hLnd hw₁, ?_⟩
      have hd : bitDecode (bitEncode (L.map Prod.fst, L.map Prod.snd)) =
          some (L.map Prod.fst, L.map Prod.snd) := bitDecode_bitEncode _
      simp only [verify, firstFrame_delimit, afterFrame_delimit, hx, hd, Option.isSome_some, hc₁,
        Bool.true_and, checkRaw_eq hx hd]
      exact check_complete hw hLK hLE hLnd hLfree
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true, hx, Option.isSome_some, true_and] at hv
      obtain ⟨⟨hm, hgc⟩, hc⟩ := hv
      obtain ⟨⟨U, W⟩, hUW⟩ := Option.isSome_iff_exists.mp hm
      rw [checkRaw_eq hx hUW] at hc
      refine check_sound ?_ hc
      cases hw₁ : bitDecode (α := List (ℕ × ℕ)) (firstFrame w) with
      | none => simp [GraphColoring.Verification.gcCheck, decode_reduce hx, hw₁] at hgc
      | some cs =>
        have hok : GraphColoring.Verification.ok i.1 i.1 i.2.1 cs = true := by
          simpa [GraphColoring.Verification.gcCheck, decode_reduce hx, hw₁] using hgc
        exact (GraphColoring.Verification.sound hok).1

end MetaMathlibExt.Complexity.NPComplete.MatchingWithConflictPairs
