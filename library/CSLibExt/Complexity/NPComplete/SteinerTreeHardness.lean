/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.SteinerTreeDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ConnectedDominatingSetHardness
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# SAT reduces to STEINER TREE

This module proves `satDec_polyManyOneRed_steinerTree`: SAT reduces to STEINER TREE.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SteinerTree

open BitstringEncoding ComplexityTheory Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open ConnectedDominatingSet (ConnectedDominatingSetInstance ConnectedDominatingSetFeasible
  connectedDominatingSetDec)

/-! ### The instance -/

-- The edges of the graph with weight `1`, then edges of weight `k` from the terminal `n + x` to
-- the vertex `x` and to the neighbours of `x`.
private def edges (n k : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  es.map (fun e => (e.1, e.2, 1)) ++ ((List.range n).map (fun x => (n + x, x, k)) ++
    (es.map (fun e => (n + e.1, e.2, k)) ++ es.map (fun e => (n + e.2, e.1, k))))

-- The instance on `2n` vertices with the terminals `n, …, 2n - 1` and the budget `(n + 1)k - 1`.
private def build (n k : ℕ) (es : List (ℕ × ℕ)) : SteinerTreeInstance :=
  (n + n, edges n k es, (List.range n).map (n + ·), n * k + k - 1)

private theorem mem_edges {n k : ℕ} {es : List (ℕ × ℕ)} {e : ℕ × ℕ × ℕ} :
    e ∈ edges n k es ↔ (∃ f ∈ es, (f.1, f.2, 1) = e) ∨ (∃ x < n, (n + x, x, k) = e) ∨
      (∃ f ∈ es, (n + f.1, f.2, k) = e) ∨ (∃ f ∈ es, (n + f.2, f.1, k) = e) := by
  simp only [edges, List.mem_append, List.mem_map, List.mem_range]

-- On a simple edge list, an edge is an edge of the graph of weight `1`, or an edge of weight `k`
-- from a terminal to the vertex it copies or to one of its neighbours.
private theorem kind {n k : ℕ} {es : List (ℕ × ℕ)}
    (hw : ∀ f ∈ es, f.1 < n ∧ f.2 < n ∧ f.1 ≠ f.2 ∧ (f.2, f.1) ∉ es) {e : ℕ × ℕ × ℕ}
    (he : e ∈ edges n k es) :
    (e.1 < n ∧ e.2.1 < n ∧ e.2.2 = 1 ∧ (e.1, e.2.1) ∈ es) ∨
      (n ≤ e.1 ∧ e.1 < n + n ∧ e.2.1 < n ∧ e.2.2 = k ∧
        (e.2.1 = e.1 - n ∨ (e.1 - n, e.2.1) ∈ es ∨ (e.2.1, e.1 - n) ∈ es)) := by
  rcases mem_edges.1 he with ⟨f, hf, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩
  · obtain ⟨h1, h2, -, -⟩ := hw f hf
    exact Or.inl ⟨h1, h2, rfl, hf⟩
  · refine Or.inr ⟨by simp, by simp only; omega, hx, rfl, Or.inl (by simp)⟩
  · obtain ⟨h1, h2, -, -⟩ := hw f hf
    refine Or.inr ⟨by simp, by simp only; omega, h2, rfl, Or.inr (Or.inl ?_)⟩
    simpa using hf
  · obtain ⟨h1, h2, -, -⟩ := hw f hf
    refine Or.inr ⟨by simp, by simp only; omega, h1, rfl, Or.inr (Or.inr ?_)⟩
    simpa using hf

/-! ### Well-formedness -/

private theorem wellFormed_build {n k : ℕ} {es : List (ℕ × ℕ)} (hk : 1 ≤ k) (hnd : es.Nodup)
    (hw : ∀ f ∈ es, f.1 < n ∧ f.2 < n ∧ f.1 ≠ f.2 ∧ (f.2, f.1) ∉ es) :
    WellFormed (build n k es) := by
  refine ⟨?_, fun e he => ?_, fun e₁ he₁ e₂ he₂ h => ?_, ?_, fun t ht => ?_⟩
  · change (edges n k es).Nodup
    have hA : (es.map fun e : ℕ × ℕ => (e.1, e.2, 1)).Nodup :=
      hnd.map fun a b h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1
    have hB : ((List.range n).map fun x => (n + x, x, k)).Nodup :=
      List.nodup_range.map fun a b h => by simp only [Prod.mk.injEq] at h; exact h.2.1
    have hC : (es.map fun e : ℕ × ℕ => (n + e.1, e.2, k)).Nodup :=
      hnd.map fun a b h => by simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) h.2.1
    have hD : (es.map fun e : ℕ × ℕ => (n + e.2, e.1, k)).Nodup :=
      hnd.map fun a b h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 (by omega)
    refine List.nodup_append.2 ⟨hA, List.nodup_append.2 ⟨hB, List.nodup_append.2 ⟨hC, hD, ?_⟩,
      ?_⟩, ?_⟩
    · simp only [List.mem_map]
      rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ h
      simp only [Prod.mk.injEq] at h
      have e : g = (f.2, f.1) := Prod.ext (by omega) (by omega)
      exact (hw f hf).2.2.2 (e ▸ hg)
    · simp only [List.mem_map, List.mem_append, List.mem_range]
      rintro _ ⟨x, hx, rfl⟩ _ (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩) h <;>
        simp only [Prod.mk.injEq] at h <;> exact (hw g hg).2.2.1 (by omega)
    · simp only [List.mem_map, List.mem_append, List.mem_range]
      rintro _ ⟨f, hf, rfl⟩ _ (⟨x, hx, rfl⟩ | ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩) h <;>
        simp only [Prod.mk.injEq] at h <;> have := (hw f hf).1 <;> omega
  · rcases kind hw he with ⟨a1, a2, a3, a4⟩ | ⟨b1, b2, b3, b4, -⟩
    · exact ⟨by simp only [build]; omega, by simp only [build]; omega, (hw _ a4).2.2.1, by omega⟩
    · exact ⟨b2, by simp only [build]; omega, by omega, by omega⟩
  · rcases kind hw he₁ with ⟨a1, a2, a3, a4⟩ | ⟨b1, b2, b3, b4, -⟩ <;>
      rcases kind hw he₂ with ⟨c1, c2, c3, c4⟩ | ⟨d1, d2, d3, d4, -⟩
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 (Prod.ext h2 (a3.trans c3.symm))
      · rw [← h2, ← h1] at c4
        exact absurd c4 (hw _ a4).2.2.2
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 (Prod.ext h2 (b4.trans d4.symm))
      · omega
  · exact List.nodup_range.map fun a b h => Nat.add_left_cancel h
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht
    rw [List.mem_range] at hx
    change n + x < n + n
    omega

private theorem cdsWellFormed {n k : ℕ} {es : List (ℕ × ℕ)} (h : WellFormed (build n k es)) :
    es.Nodup ∧ ∀ f ∈ es, f.1 < n ∧ f.2 < n ∧ f.1 ≠ f.2 ∧ (f.2, f.1) ∉ es := by
  obtain ⟨hnd, hr, hu, -, -⟩ := h
  have hnd' : (edges n k es).Nodup := hnd
  have hr' : ∀ e ∈ edges n k es, e.1 < n + n ∧ e.2.1 < n + n ∧ e.1 ≠ e.2.1 ∧ 0 < e.2.2 := hr
  have mem1 : ∀ f ∈ es, ((f.1, f.2, 1) : ℕ × ℕ × ℕ) ∈ edges n k es := fun f hf =>
    mem_edges.2 (Or.inl ⟨f, hf, rfl⟩)
  have mem3 : ∀ f ∈ es, ((n + f.1, f.2, k) : ℕ × ℕ × ℕ) ∈ edges n k es := fun f hf =>
    mem_edges.2 (Or.inr (Or.inr (Or.inl ⟨f, hf, rfl⟩)))
  have mem4 : ∀ f ∈ es, ((n + f.2, f.1, k) : ℕ × ℕ × ℕ) ∈ edges n k es := fun f hf =>
    mem_edges.2 (Or.inr (Or.inr (Or.inr ⟨f, hf, rfl⟩)))
  refine ⟨(List.nodup_append.1 hnd').1.of_map _, fun f hf => ⟨?_, ?_, (hr' _ (mem1 f hf)).2.2.1,
    fun hrev => ?_⟩⟩
  · have := (hr' _ (mem3 f hf)).1
    simp only at this
    omega
  · have := (hr' _ (mem4 f hf)).1
    simp only at this
    omega
  · have := hu _ (mem1 f hf) _ (mem1 _ hrev) (Or.inr ⟨rfl, rfl⟩)
    simp only [Prod.mk.injEq] at this
    exact (hr' _ (mem1 f hf)).2.2.1 this.1

/-! ### Instances without a connected dominating set of the required size -/

-- With the bound `0` or no vertices, there is no connected dominating set. With more than
-- `2|E| + 1` vertices there are at least two, and some vertex lies on no edge. That isolated
-- vertex has no neighbour to dominate it, so it lies in the set; another vertex is in the set or
-- dominated by one, which is not the isolated vertex; and a connected set holding both would give
-- the isolated vertex a neighbour.
private theorem not_feasible {n k : ℕ} {es : List (ℕ × ℕ)}
    (h : k = 0 ∨ n = 0 ∨ 2 * es.length + 1 < n) :
    ¬ ConnectedDominatingSetFeasible (n, es, k) := by
  classical
  change ¬ ∃ S : Finset (Fin n), S.card ≤ k ∧ (∀ v, v ∈ S ∨ ∃ u ∈ S, (edgeGraph n es).Adj u v) ∧
    ((edgeGraph n es).induce (S : Set (Fin n))).Connected
  rintro ⟨S, hSk, hdom, hconn⟩
  obtain ⟨⟨s, hs⟩⟩ := hconn.nonempty
  rcases h with h | h | h
  · have : S = ∅ := Finset.card_eq_zero.1 (by omega)
    simp [this] at hs
  · exact absurd s.isLt (by omega)
  · -- a vertex not on any edge
    obtain ⟨v, hv, hvn⟩ : ∃ v < n, v ∉ (es.flatMap fun e => [e.1, e.2]).toFinset := by
      by_contra! H
      have hsub : Finset.range n ⊆ (es.flatMap fun e => [e.1, e.2]).toFinset :=
        fun v hv => H v (Finset.mem_range.1 hv)
      have h1 := Finset.card_le_card hsub
      have h2 := List.toFinset_card_le (es.flatMap fun e => [e.1, e.2])
      have h3 : (es.flatMap fun e => [e.1, e.2]).length = 2 * es.length := by
        rw [List.length_flatMap]
        simp [Nat.mul_comm]
      rw [Finset.card_range] at h1
      omega
    have hiso : ∀ w, ¬ (edgeGraph n es).Adj ⟨v, hv⟩ w := by
      intro w hw
      obtain ⟨-, h1 | h1⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hw
      · exact hvn (List.mem_toFinset.2 (List.mem_flatMap.2 ⟨_, h1, by simp⟩))
      · exact hvn (List.mem_toFinset.2 (List.mem_flatMap.2 ⟨_, h1, by simp⟩))
    have hvS : (⟨v, hv⟩ : Fin n) ∈ S :=
      (hdom _).resolve_right fun ⟨u, _, hu⟩ => hiso u hu.symm
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
    obtain ⟨w, hw⟩ := exists_ne (⟨v, hv⟩ : Fin n)
    obtain ⟨u, huS, huv⟩ : ∃ u ∈ S, u ≠ ⟨v, hv⟩ := by
      rcases hdom w with hwS | ⟨u, huS, huw⟩
      · exact ⟨w, hwS, hw⟩
      · exact ⟨u, huS, fun h => hiso w (h ▸ huw)⟩
    obtain ⟨p⟩ := hconn.preconnected ⟨⟨v, hv⟩, hvS⟩ ⟨u, huS⟩
    exact hiso _ (p.adj_snd (p.not_nil_of_ne fun h => huv (Subtype.ext_iff.1 h).symm))

/-! ### From a connected dominating set to a Steiner tree -/

private theorem steiner_of_cds {n k : ℕ} {es : List (ℕ × ℕ)} (hk : 1 ≤ k) (hnd : es.Nodup)
    (hw : ∀ f ∈ es, f.1 < n ∧ f.2 < n ∧ f.1 ≠ f.2 ∧ (f.2, f.1) ∉ es)
    (h : ConnectedDominatingSetFeasible (n, es, k)) : SteinerTreeFeasible (build n k es) := by
  classical
  change ∃ S : Finset (Fin n), S.card ≤ k ∧ (∀ v, v ∈ S ∨ ∃ u ∈ S, (edgeGraph n es).Adj u v) ∧
    ((edgeGraph n es).induce (S : Set (Fin n))).Connected at h
  obtain ⟨S, hSk, hdom, hconn⟩ := h
  obtain ⟨T, hTle, hT⟩ := hconn.exists_isTree_le
  have hd : ∀ x : Fin n, ∃ y ∈ S, y = x ∨ (edgeGraph n es).Adj y x := fun x =>
    (hdom x).elim (fun hx => ⟨x, hx, Or.inl rfl⟩) fun ⟨u, hu, hux⟩ => ⟨u, hu, Or.inr hux⟩
  choose d hdS hdx using hd
  have hW := wellFormed_build hk hnd hw
  -- The tree edges with weight `1`, and an edge of weight `k` from each terminal to the
  -- dominator of its vertex.
  have hlt : ∀ x : Fin n, (x : ℕ) < n + n := fun x => Nat.lt_add_right n x.isLt
  have hlt' : ∀ x : Fin n, n + (x : ℕ) < n + n := fun x => Nat.add_lt_add_left x.isLt n
  let P : ℕ × ℕ × ℕ → Prop := fun e =>
    (∃ a b : (S : Set (Fin n)), T.Adj a b ∧ e = (((a : Fin n) : ℕ), ((b : Fin n) : ℕ), 1)) ∨
      ∃ x : Fin n, e = (n + (x : ℕ), ((d x : Fin n) : ℕ), k)
  let Tl := (edges n k es).filter fun e => decide (P e)
  have hmem : ∀ e, e ∈ Tl ↔ e ∈ edges n k es ∧ P e := fun e => by
    simp only [Tl, List.mem_filter, decide_eq_true_eq]
  have hTl : Tl.Nodup := (show (edges n k es).Nodup from hW.1).filter _
  let Tt := Tl.filter fun e => decide (n ≤ e.1)
  let To := Tl.filter fun e => !decide (n ≤ e.1)
  -- An edge from a terminal is the edge to the dominator.
  have hTt : ∀ e ∈ Tt, ∃ x : Fin n, e = (n + (x : ℕ), ((d x : Fin n) : ℕ), k) := by
    intro e he
    obtain ⟨he, hne⟩ := List.mem_filter.1 he
    rcases ((hmem e).1 he).2 with ⟨a, b, -, rfl⟩ | h
    · have := (a : Fin n).isLt
      simp at hne
      omega
    · exact h
  have hTo : ∀ e ∈ To, ∃ a b : (S : Set (Fin n)), T.Adj a b ∧
      e = (((a : Fin n) : ℕ), ((b : Fin n) : ℕ), 1) := by
    intro e he
    obtain ⟨he, hne⟩ := List.mem_filter.1 he
    rcases ((hmem e).1 he).2 with h | ⟨x, rfl⟩
    · exact h
    · simp at hne
  -- At most one edge per terminal.
  have hTtlen : Tt.length ≤ n := by
    have hnd' : (Tt.map Prod.fst).Nodup := by
      refine List.Nodup.map_on (fun e he e' he' hee => ?_) (hTl.filter _)
      obtain ⟨x, rfl⟩ := hTt e he
      obtain ⟨x', rfl⟩ := hTt e' he'
      obtain rfl : x = x' := Fin.ext (by simp only at hee; omega)
      rfl
    have hsub : (Tt.map Prod.fst).toFinset ⊆ Finset.Ico n (n + n) := by
      intro t ht
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ht)
      obtain ⟨x, rfl⟩ := hTt e he
      have := x.isLt
      simp only [Finset.mem_Ico]
      omega
    calc Tt.length = (Tt.map Prod.fst).toFinset.card := by
          rw [List.toFinset_card_of_nodup hnd', List.length_map]
      _ ≤ (Finset.Ico n (n + n)).card := Finset.card_le_card hsub
      _ = n := by simp
  -- The edges of weight `1` are the tree edges.
  have hTolen : To.length + 1 ≤ S.card := by
    have hcard := hT.card_edgeFinset
    simp only [Finset.coe_sort_coe, Fintype.card_coe] at hcard
    let g : ℕ × ℕ × ℕ → Sym2 ℕ := fun e => s(e.1, e.2.1)
    have hnd' : (To.map g).Nodup := by
      refine List.Nodup.map_on (fun e he e' he' hee => ?_) (hTl.filter _)
      have h1 := ((hmem e).1 (List.mem_filter.1 he).1).1
      have h2 := ((hmem e').1 (List.mem_filter.1 he').1).1
      exact hW.2.2.1 e h1 e' h2 (Sym2.eq_iff.1 hee)
    have hsub : (To.map g).toFinset ⊆
        T.edgeFinset.image (Sym2.map fun v : (S : Set (Fin n)) => ((v : Fin n) : ℕ)) := by
      intro s hs
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hs)
      obtain ⟨a, b, hab, rfl⟩ := hTo e he
      exact Finset.mem_image.2 ⟨s(a, b), SimpleGraph.mem_edgeFinset.2 hab, rfl⟩
    calc To.length + 1 = (To.map g).toFinset.card + 1 := by
          rw [List.toFinset_card_of_nodup hnd', List.length_map]
      _ ≤ (T.edgeFinset.image _).card + 1 := by gcongr
      _ ≤ T.edgeFinset.card + 1 := by gcongr; exact Finset.card_image_le
      _ = S.card := hcard
  -- The weight.
  have hweight : (Tl.map fun e => e.2.2).sum ≤ n * k + k - 1 := by
    have hsplit := ((List.filter_append_perm (fun e => decide (n ≤ e.1)) Tl).map
      fun e => e.2.2).sum_eq
    rw [List.map_append, List.sum_append] at hsplit
    have h1 : (Tt.map fun e => e.2.2) = List.replicate Tt.length k := by
      rw [List.map_congr_left (g := fun _ => k) fun e he => by
        obtain ⟨x, rfl⟩ := hTt e he; rfl]
      exact List.map_const'
    have h2 : (To.map fun e => e.2.2) = List.replicate To.length 1 := by
      rw [List.map_congr_left (g := fun _ => 1) fun e he => by
        obtain ⟨a, b, -, rfl⟩ := hTo e he; rfl]
      exact List.map_const'
    change (Tt.map fun e => e.2.2).sum + (To.map fun e => e.2.2).sum = _ at hsplit
    rw [h1, h2, List.sum_replicate, List.sum_replicate, smul_eq_mul, smul_eq_mul, mul_one]
      at hsplit
    rw [← hsplit]
    have := Nat.mul_le_mul_right k hTtlen
    omega
  -- The graph of the chosen edges.
  set H := edgeGraph (n + n) (Tl.map fun e => (e.1, e.2.1)) with hH
  have hadj : ∀ e ∈ Tl, ∀ (h₁ : e.1 < n + n) (h₂ : e.2.1 < n + n), e.1 ≠ e.2.1 →
      H.Adj ⟨e.1, h₁⟩ ⟨e.2.1, h₂⟩ := fun e he h₁ h₂ hne =>
    (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun h => hne (Fin.val_eq_of_eq h),
      Or.inl (List.mem_map.2 ⟨e, he, rfl⟩)⟩
  have hterm : ∀ x : Fin n, H.Adj ⟨n + x, hlt' x⟩ ⟨d x, hlt (d x)⟩ := by
    intro x
    have hmem' : ((n + (x : ℕ), ((d x : Fin n) : ℕ), k) : ℕ × ℕ × ℕ) ∈ edges n k es := by
      rcases hdx x with h | h
      · exact mem_edges.2 (Or.inr (Or.inl ⟨x, x.isLt, by rw [h]⟩))
      · obtain ⟨-, h | h⟩ := (SimpleGraph.fromRel_adj _ _ _).1 h
        · exact mem_edges.2 (Or.inr (Or.inr (Or.inr ⟨_, h, rfl⟩)))
        · exact mem_edges.2 (Or.inr (Or.inr (Or.inl ⟨_, h, rfl⟩)))
    exact hadj _ ((hmem _).2 ⟨hmem', Or.inr ⟨x, rfl⟩⟩) _ _ (by have := (d x).isLt; simp only; omega)
  have horig : ∀ a b : (S : Set (Fin n)), T.Adj a b →
      H.Adj ⟨((a : Fin n) : ℕ), hlt _⟩ ⟨((b : Fin n) : ℕ), hlt _⟩ := by
    intro a b hab
    have hab' : (edgeGraph n es).Adj (a : Fin n) (b : Fin n) := hTle hab
    obtain ⟨hne, h | h⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hab'
    · have h1 : ((((a : Fin n) : ℕ), ((b : Fin n) : ℕ), 1) : ℕ × ℕ × ℕ) ∈ Tl :=
        (hmem _).2 ⟨mem_edges.2 (Or.inl ⟨_, h, rfl⟩), Or.inl ⟨a, b, hab, rfl⟩⟩
      exact hadj _ h1 (hlt _) (hlt _) fun h' => hne (Fin.ext h')
    · have h1 : ((((b : Fin n) : ℕ), ((a : Fin n) : ℕ), 1) : ℕ × ℕ × ℕ) ∈ Tl :=
        (hmem _).2 ⟨mem_edges.2 (Or.inl ⟨_, h, rfl⟩), Or.inl ⟨b, a, hab.symm, rfl⟩⟩
      exact (hadj _ h1 (hlt _) (hlt _) fun h' => hne (Fin.ext h'.symm)).symm
  let φ : T →g H := ⟨fun v => ⟨((v : Fin n) : ℕ), hlt _⟩, fun {a b} hab => horig a b hab⟩
  refine ⟨Tl, List.filter_sublist, hweight, fun t ht => ?_, fun a ha ha' b hb hb' => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht
    rw [List.mem_range] at hx
    change n + x < n + n
    omega
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
    rw [List.mem_range] at hx hy
    have h3 : T.Reachable ⟨d ⟨x, hx⟩, hdS _⟩ ⟨d ⟨y, hy⟩, hdS _⟩ := hT.connected.preconnected _ _
    exact (hterm ⟨x, hx⟩).reachable.trans ((h3.map φ).trans (hterm ⟨y, hy⟩).reachable.symm)

/-! ### From a Steiner tree to a connected dominating set -/

private theorem cds_of_steiner {n k : ℕ} {es : List (ℕ × ℕ)} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hw : ∀ f ∈ es, f.1 < n ∧ f.2 < n ∧ f.1 ≠ f.2 ∧ (f.2, f.1) ∉ es)
    (h : SteinerTreeFeasible (build n k es)) : ConnectedDominatingSetFeasible (n, es, k) := by
  classical
  change ∃ S : Finset (Fin n), S.card ≤ k ∧ (∀ v, v ∈ S ∨ ∃ u ∈ S, (edgeGraph n es).Adj u v) ∧
    ((edgeGraph n es).induce (S : Set (Fin n))).Connected
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · refine ⟨{⟨0, hn⟩}, by simpa using hk, fun v => Or.inl ?_, ?_⟩
    · exact Finset.mem_singleton.2 (Fin.ext (by have := v.isLt; simp only; omega))
    · have : Nonempty (({⟨0, hn⟩} : Finset (Fin n)) : Set (Fin n)) := ⟨⟨⟨0, hn⟩, by simp⟩⟩
      refine ⟨fun x y => ?_⟩
      have hx := x.2
      have hy := y.2
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
      obtain rfl : x = y := Subtype.ext (hx.trans hy.symm)
      exact SimpleGraph.Reachable.refl _
  obtain ⟨T, hsub, hwt, -, hreach⟩ := h
  have hT : ∀ e ∈ T, e ∈ edges n k es := fun e he => hsub.subset he
  have hwt' : (T.map fun e => e.2.2).sum ≤ n * k + k - 1 := hwt
  set H := edgeGraph (n + n) (T.map fun e => (e.1, e.2.1)) with hH
  have hlt : ∀ x : Fin n, (x : ℕ) < n + n := fun x => Nat.lt_add_right n x.isLt
  have hlt' : ∀ x : Fin n, n + (x : ℕ) < n + n := fun x => Nat.add_lt_add_left x.isLt n
  have hreach' : ∀ x y : Fin n, H.Reachable ⟨n + x, hlt' x⟩ ⟨n + y, hlt' y⟩ := fun x y =>
    hreach (n + x) (List.mem_map.2 ⟨x, List.mem_range.2 x.isLt, rfl⟩) (hlt' x)
      (n + y) (List.mem_map.2 ⟨y, List.mem_range.2 y.isLt, rfl⟩) (hlt' y)
  -- The edges at a terminal are edges from it.
  have hadj_term : ∀ z w : Fin (n + n), n ≤ (z : ℕ) → H.Adj z w →
      (((z : ℕ), (w : ℕ), k) : ℕ × ℕ × ℕ) ∈ T := by
    intro z w hz hzw
    obtain ⟨-, h1 | h1⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hzw
    · obtain ⟨e, he, hee⟩ := List.mem_map.1 h1
      simp only [Prod.mk.injEq] at hee
      rcases kind hw (hT e he) with ⟨a1, -⟩ | ⟨-, -, -, b4, -⟩
      · omega
      · have : e = ((z : ℕ), (w : ℕ), k) := Prod.ext hee.1 (Prod.ext hee.2 b4)
        exact this ▸ he
    · obtain ⟨e, he, hee⟩ := List.mem_map.1 h1
      simp only [Prod.mk.injEq] at hee
      rcases kind hw (hT e he) with ⟨-, a2, -⟩ | ⟨-, -, b3, -⟩ <;> omega
  have hpar : ∀ x : Fin n, ∃ y : Fin n, ((n + x, (y : ℕ), k) : ℕ × ℕ × ℕ) ∈ T := by
    intro x
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn2
    obtain ⟨y, hyx⟩ := exists_ne x
    obtain ⟨p⟩ := hreach' x y
    have hadj := p.adj_snd (p.not_nil_of_ne fun h => hyx (Fin.ext (by
      have := congrArg Fin.val h; simp only at this; omega)).symm)
    have hmem := hadj_term _ _ (by simp) hadj
    rcases kind hw (hT _ hmem) with ⟨a1, -⟩ | ⟨-, -, b3, -⟩
    · simp at a1
    · exact ⟨⟨_, b3⟩, hmem⟩
  choose par hpar using hpar
  -- Counting edges.
  let Tt := T.filter fun e => decide (n ≤ e.1)
  let To := T.filter fun e => !decide (n ≤ e.1)
  have hTt_w : ∀ e ∈ Tt, e.2.2 = k := by
    intro e he
    obtain ⟨he, hne⟩ := List.mem_filter.1 he
    rcases kind hw (hT e he) with ⟨a1, -⟩ | ⟨-, -, -, b4, -⟩
    · simp at hne; omega
    · exact b4
  have hTo_w : ∀ e ∈ To, e.2.2 = 1 := by
    intro e he
    obtain ⟨he, hne⟩ := List.mem_filter.1 he
    rcases kind hw (hT e he) with ⟨-, -, a3, -⟩ | ⟨b1, -⟩
    · exact a3
    · simp at hne; omega
  have hsum : Tt.length * k + To.length ≤ n * k + k - 1 := by
    have hsplit := ((List.filter_append_perm (fun e => decide (n ≤ e.1)) T).map
      fun e => e.2.2).sum_eq
    rw [List.map_append, List.sum_append] at hsplit
    change (Tt.map fun e => e.2.2).sum + (To.map fun e => e.2.2).sum = _ at hsplit
    rw [List.map_congr_left (g := fun _ => k) hTt_w, List.map_congr_left (g := fun _ => 1) hTo_w,
      List.map_const', List.map_const', List.sum_replicate, List.sum_replicate, smul_eq_mul,
      smul_eq_mul, mul_one] at hsplit
    omega
  have hcover : Finset.Ico n (n + n) ⊆ (Tt.map Prod.fst).toFinset := by
    intro t ht
    rw [Finset.mem_Ico] at ht
    rw [List.mem_toFinset]
    refine List.mem_map.2 ⟨(n + (t - n), (par ⟨t - n, by omega⟩ : ℕ), k),
      List.mem_filter.2 ⟨hpar ⟨t - n, by omega⟩, by simp⟩, by simp only; omega⟩
  have hTt_ge : n ≤ Tt.length := by
    calc n = (Finset.Ico n (n + n)).card := by simp
      _ ≤ _ := Finset.card_le_card hcover
      _ ≤ (Tt.map Prod.fst).length := List.toFinset_card_le _
      _ = Tt.length := List.length_map _
  have hTt_len : Tt.length = n := by
    refine le_antisymm (by_contra fun hc => ?_) hTt_ge
    have := Nat.mul_le_mul_right k (show n + 1 ≤ Tt.length by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hTo_len : To.length + 1 ≤ k := by
    rw [hTt_len] at hsum
    omega
  have hTt_nodup : (Tt.map Prod.fst).Nodup := by
    apply List.nodup_iff_length_dedup_eq.2
    have h1 := Finset.card_le_card hcover
    have h2 := List.toFinset_card_le (Tt.map Prod.fst)
    simp only [Nat.card_Ico, Nat.add_sub_cancel, List.length_map] at h1 h2
    change (Tt.map Prod.fst).toFinset.card = _
    rw [List.length_map]
    omega
  -- A terminal has one neighbour.
  have huniq : ∀ z w w' : Fin (n + n), n ≤ (z : ℕ) → H.Adj z w → H.Adj z w' → w = w' := by
    intro z w w' hz h1 h2
    have := List.inj_on_of_nodup_map hTt_nodup
      (List.mem_filter.2 ⟨hadj_term z w hz h1, by simpa using hz⟩)
      (List.mem_filter.2 ⟨hadj_term z w' hz h2, by simpa using hz⟩) rfl
    simp only [Prod.mk.injEq] at this
    exact Fin.ext this.2.1
  -- The graph of the edges of weight `1`.
  set H₀ := edgeGraph n (To.map fun e => (e.1, e.2.1)) with hH₀
  have hH₀G : H₀ ≤ edgeGraph n es := by
    intro a b hab
    obtain ⟨hne, h1 | h1⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hab
    · obtain ⟨e, he, hee⟩ := List.mem_map.1 h1
      obtain ⟨he, hne'⟩ := List.mem_filter.1 he
      rcases kind hw (hT e he) with ⟨-, -, -, a4⟩ | ⟨b1, -⟩
      · exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, Or.inl (hee ▸ a4)⟩
      · simp at hne'; omega
    · obtain ⟨e, he, hee⟩ := List.mem_map.1 h1
      obtain ⟨he, hne'⟩ := List.mem_filter.1 he
      rcases kind hw (hT e he) with ⟨-, -, -, a4⟩ | ⟨b1, -⟩
      · exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, Or.inr (hee ▸ a4)⟩
      · simp at hne'; omega
  have hHH₀ : ∀ (a b : Fin (n + n)) (ha : (a : ℕ) < n) (hb : (b : ℕ) < n), H.Adj a b →
      H₀.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b ha hb hab
    obtain ⟨hne, h1 | h1⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hab
    · obtain ⟨e, he, hee⟩ := List.mem_map.1 h1
      refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun h => hne (Fin.ext (Fin.mk.inj_iff.1 h)),
        Or.inl (List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, ?_⟩, hee⟩)⟩
      simp only [Prod.mk.injEq] at hee
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, not_le]
      omega
    · obtain ⟨e, he, hee⟩ := List.mem_map.1 h1
      refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun h => hne (Fin.ext (Fin.mk.inj_iff.1 h)),
        Or.inr (List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, ?_⟩, hee⟩)⟩
      simp only [Prod.mk.injEq] at hee
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, not_le]
      omega
  -- A path between vertices of the graph does not pass through a terminal.
  have hpath : ∀ {a b : Fin (n + n)} (p : H.Walk a b), p.IsPath → ∀ (ha : (a : ℕ) < n)
      (hb : (b : ℕ) < n), H₀.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b p
    induction p with
    | nil => intro _ ha hb; exact SimpleGraph.Reachable.refl _
    | @cons a z b h q ih =>
      intro hp ha hb
      rw [SimpleGraph.Walk.cons_isPath_iff] at hp
      by_cases hz : (z : ℕ) < n
      · exact (hHH₀ a z ha hz h).reachable.trans (ih hp.1 hz hb)
      · exfalso
        cases q with
        | nil => exact hz hb
        | cons h' q' =>
          have := huniq _ _ _ (by omega) h.symm h'
          exact hp.2 (by rw [this]; simp)
  have hreach_par : ∀ x : Fin n, H₀.Reachable (par x) (par ⟨0, by omega⟩) := by
    intro x
    have hpx : ∀ y : Fin n, H.Adj ⟨n + y, hlt' y⟩ ⟨par y, hlt (par y)⟩ := fun y =>
      (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun h => by
        have h1 := Fin.mk.inj_iff.1 h; have := (par y).isLt; omega,
        Or.inl (List.mem_map.2 ⟨_, hpar y, rfl⟩)⟩
    obtain ⟨p⟩ := (hpx x).reachable.symm.trans ((hreach' x ⟨0, by omega⟩).trans
      (hpx ⟨0, by omega⟩).reachable)
    exact hpath p.bypass p.bypass_isPath (par x).isLt (par ⟨0, by omega⟩).isLt
  -- The vertices reachable from a dominator by edges of weight `1`.
  let C : Finset (Fin n) := Finset.univ.filter fun v => H₀.Reachable (par ⟨0, by omega⟩) v
  have hmemC : ∀ v, v ∈ C ↔ H₀.Reachable (par ⟨0, by omega⟩) v := fun v => by
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
  have hparC : ∀ x, par x ∈ C := fun x => (hmemC _).2 (hreach_par x).symm
  have hdomC : ∀ v, v ∈ C ∨ ∃ u ∈ C, (edgeGraph n es).Adj u v := by
    intro v
    rcases kind hw (hT _ (hpar v)) with ⟨a1, -⟩ | ⟨-, -, -, -, h | h | h⟩
    · simp at a1
    · left
      have hv : par v = v := Fin.ext (by simpa using h)
      exact hv ▸ hparC v
    · right
      simp only [Nat.add_sub_cancel_left] at h
      exact ⟨par v, hparC v, (SimpleGraph.fromRel_adj _ _ _).2
        ⟨fun h' => (hw _ h).2.2.1 (Fin.val_eq_of_eq h').symm, Or.inr h⟩⟩
    · right
      simp only [Nat.add_sub_cancel_left] at h
      exact ⟨par v, hparC v, (SimpleGraph.fromRel_adj _ _ _).2
        ⟨fun h' => (hw _ h).2.2.1 (Fin.val_eq_of_eq h'), Or.inl h⟩⟩
  have hwalkC : ∀ {a b : Fin n} (p : H₀.Walk a b) (ha : a ∈ C), ∃ hb : b ∈ C,
      (H₀.induce (C : Set (Fin n))).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b p
    induction p with
    | nil => intro ha; exact ⟨ha, SimpleGraph.Reachable.refl _⟩
    | @cons a z b h q ih =>
      intro ha
      have hz : z ∈ C := (hmemC _).2 (((hmemC _).1 ha).trans h.reachable)
      obtain ⟨hb, hr⟩ := ih hz
      exact ⟨hb, (SimpleGraph.Adj.reachable
        (show (H₀.induce (C : Set (Fin n))).Adj ⟨a, ha⟩ ⟨z, hz⟩ from h)).trans hr⟩
  have hconnC : (H₀.induce (C : Set (Fin n))).Connected := by
    have : Nonempty (C : Set (Fin n)) := ⟨⟨_, hparC ⟨0, by omega⟩⟩⟩
    refine ⟨fun u w => ?_⟩
    obtain ⟨pu⟩ := (hmemC _).1 u.2
    obtain ⟨pw⟩ := (hmemC _).1 w.2
    obtain ⟨_, ru⟩ := hwalkC pu (hparC ⟨0, by omega⟩)
    obtain ⟨_, rw'⟩ := hwalkC pw (hparC ⟨0, by omega⟩)
    exact ru.symm.trans rw'
  -- At most `k` vertices.
  have hcardC : C.card ≤ k := by
    have h1 := hconnC.card_vert_le_card_edgeSet_add_one
    have h2 : Nat.card (H₀.induce (C : Set (Fin n))).edgeSet ≤ Nat.card H₀.edgeSet :=
      Nat.card_le_card_of_injective _ (SimpleGraph.Embedding.induce _).mapEdgeSet.injective
    have h3 : Nat.card H₀.edgeSet ≤ To.length := by
      let g : ℕ × ℕ → Sym2 (Fin n) := fun e =>
        if h : e.1 < n ∧ e.2 < n then s(⟨e.1, h.1⟩, ⟨e.2, h.2⟩) else s(⟨0, hn⟩, ⟨0, hn⟩)
      have hg : ∀ (a b : Fin n), g ((a : ℕ), (b : ℕ)) = s(a, b) := fun a b => by
        simp [g, a.isLt, b.isLt]
      have hsub : H₀.edgeSet ⊆ ↑(((To.map fun e => (e.1, e.2.1)).map g).toFinset) := by
        intro s hs
        induction s using Sym2.ind with
        | h a b =>
          rw [SimpleGraph.mem_edgeSet] at hs
          obtain ⟨-, h1 | h1⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hs
          · rw [Finset.mem_coe, List.mem_toFinset]
            exact List.mem_map.2 ⟨_, h1, hg a b⟩
          · rw [Finset.mem_coe, List.mem_toFinset]
            exact List.mem_map.2 ⟨_, h1, (hg b a).trans Sym2.eq_swap⟩
      calc Nat.card H₀.edgeSet = H₀.edgeSet.ncard := Nat.card_coe_set_eq _
        _ ≤ (↑(((To.map fun e => (e.1, e.2.1)).map g).toFinset) : Set (Sym2 (Fin n))).ncard :=
          Set.ncard_le_ncard hsub
        _ = (((To.map fun e => (e.1, e.2.1)).map g).toFinset).card := Set.ncard_coe_finset _
        _ ≤ ((To.map fun e => (e.1, e.2.1)).map g).length := List.toFinset_card_le _
        _ = To.length := by simp
    have h4 : Nat.card (C : Set (Fin n)) = C.card := by simp
    omega
  exact ⟨C, hcardC, hdomC, SimpleGraph.Connected.mono (fun a b hab => hH₀G hab) hconnC⟩

/-! ### The reduction from CONNECTED DOMINATING SET -/

-- For `k ≥ 1`, a graph on `n ≥ 1` vertices has a connected dominating set of at most `k` vertices
-- exactly when the terminals of `build` are connected by edges of total weight at most
-- `(n + 1)k - 1` (`steiner_of_cds` and `cds_of_steiner`).
private theorem cds_iff {n k : ℕ} {es : List (ℕ × ℕ)} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (ConnectedDominatingSet.WellFormed (n, es, k) ∧ ConnectedDominatingSetFeasible (n, es, k)) ↔
      (WellFormed (build n k es) ∧ SteinerTreeFeasible (build n k es)) := by
  constructor
  · rintro ⟨⟨hnd, hw⟩, h⟩
    exact ⟨wellFormed_build hk hnd hw, steiner_of_cds hk hnd hw h⟩
  · rintro ⟨hW, h⟩
    obtain ⟨hnd, hw⟩ := cdsWellFormed hW
    exact ⟨⟨hnd, hw⟩, cds_of_steiner hk hn hw h⟩

-- Instances with the bound `0`, no vertices, or more than `2|E| + 1` vertices have no connected
-- dominating set (`not_feasible`) and go to a malformed instance; the others go to `build`. The
-- vertex count is written in binary, so this bound keeps the `2n` vertices of `build` polynomial
-- in the input length.
private def toSteinerInstance (i : ConnectedDominatingSetInstance) : SteinerTreeInstance :=
  if decide (i.2.2 = 0) || decide (i.1 = 0) || decide (2 * i.2.1.length + 1 < i.1) then
    (0, [], [0], 0)
  else build i.1 i.2.2 i.2.1

private theorem steinerTreeDec_malformed :
    steinerTreeDec (bitEncode ((0, [], [0], 0) : SteinerTreeInstance)) = false := by
  simp [steinerTreeDec, WellFormed]

private theorem connectedDominatingSetDec_eq (i : ConnectedDominatingSetInstance) :
    connectedDominatingSetDec (bitEncode i) = steinerTreeDec (bitEncode (toSteinerInstance i)) := by
  obtain ⟨n, es, k⟩ := i
  unfold toSteinerInstance
  by_cases hg : k = 0 ∨ n = 0 ∨ 2 * es.length + 1 < n
  · have hg' : (decide (k = 0) || decide (n = 0) || decide (2 * es.length + 1 < n)) = true := by
      simpa [Bool.or_eq_true, decide_eq_true_eq, or_assoc] using hg
    simp only [hg', ↓reduceIte, steinerTreeDec_malformed]
    simp only [connectedDominatingSetDec, bitDecode_bitEncode, decide_eq_false_iff_not, not_and]
    exact fun _ => not_feasible hg
  · have hg' : (decide (k = 0) || decide (n = 0) || decide (2 * es.length + 1 < n)) = false := by
      simpa [Bool.or_eq_false_iff, decide_eq_false_iff_not, or_assoc, and_assoc] using hg
    simp only [not_or, not_lt] at hg
    simp only [hg', Bool.false_eq_true, ↓reduceIte]
    simp only [connectedDominatingSetDec, steinerTreeDec, bitDecode_bitEncode]
    have key := cds_iff (es := es) (Nat.pos_of_ne_zero hg.1) (Nat.pos_of_ne_zero hg.2.1)
    exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using key)

-- The reduction from CONNECTED DOMINATING SET on bit strings. Placed after the reductions from
-- SAT to VERTEX COVER and from VERTEX COVER to CONNECTED DOMINATING SET, it gives the reduction
-- from SAT to STEINER TREE.
private def reduce (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := ConnectedDominatingSetInstance) x).elim (0, [], [0], 0)
    toSteinerInstance)

private theorem reduce_correct (x : List Bool) :
    connectedDominatingSetDec x = steinerTreeDec (reduce x) := by
  unfold reduce
  cases hx : bitDecode (α := ConnectedDominatingSetInstance) x with
  | none =>
    rw [Option.elim_none, steinerTreeDec_malformed]
    simp [connectedDominatingSetDec, hx]
  | some i =>
    rw [Option.elim_some, ← connectedDominatingSetDec_eq]
    simp [connectedDominatingSetDec, hx]

/-! ### Polynomial time -/

private theorem polyRaw_toSteinerInstance : PolyRaw toSteinerInstance := by
  have hn : PolyRaw fun i : ConnectedDominatingSetInstance => i.1 := PolyRaw.fst
  have hes : PolyRaw fun i : ConnectedDominatingSetInstance => i.2.1 :=
    PolyRaw.snd.comp PolyRaw.fst
  have hk : PolyRaw fun i : ConnectedDominatingSetInstance => i.2.2 :=
    PolyRaw.snd.comp PolyRaw.snd
  have hadd : PolyRaw fun p : ℕ × ℕ => p.1 + p.2 := BinaryNatArith.natAdd_raw
  have hmul : PolyRaw fun p : ℕ × ℕ => p.1 * p.2 := BinaryNatArith.natMul_raw
  have hsub : PolyRaw fun p : ℕ × ℕ => p.1 - p.2 := BinaryNatArith.natSub_raw
  have hlen : PolyRaw fun i : ConnectedDominatingSetInstance => 2 * i.2.1.length + 1 :=
    (((PolyRaw.pair (hes.comp PolyRaw.length) (hes.comp PolyRaw.length)).comp hadd).comp
      PolyRaw.succ).congr fun i => by simp only; ring
  have hguard : PolyRaw fun i : ConnectedDominatingSetInstance =>
      decide (i.2.2 = 0) || decide (i.1 = 0) || decide (2 * i.2.1.length + 1 < i.1) :=
    PolyRaw.boolOp (· || ·) (PolyRaw.boolOp (· || ·)
      ((PolyRaw.pair hk (PolyRaw.const 0)).comp PolyRaw.natEq)
      ((PolyRaw.pair hn (PolyRaw.const 0)).comp PolyRaw.natEq))
      ((PolyRaw.pair hlen hn).comp PolyRaw.natLt)
  -- The vertex count, bounded by `2|E| + 1` so that its range has polynomial length.
  have hm : PolyRaw fun i : ConnectedDominatingSetInstance => min i.1 (2 * i.2.1.length + 1) :=
    (PolyRaw.ite ((PolyRaw.pair hn hlen).comp PolyRaw.natLt) hn hlen).congr fun i => by
      by_cases h : i.1 < 2 * i.2.1.length + 1
      · simp [h, Nat.min_eq_left h.le]
      · simp [h, Nat.min_eq_right (Nat.le_of_not_lt h)]
  have hr : PolyRaw fun i : ConnectedDominatingSetInstance =>
      List.range (min i.1 (2 * i.2.1.length + 1)) :=
    PolyRaw.range hm (Polynomial.C 2 * Polynomial.X + Polynomial.C 1) fun i => by
      have h1 := PolyRaw.length_le_encode_list i.2.1
      simp only [PolyRaw.encode_prod, List.length_append, length_delimit, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
  have hnfst : PolyRaw fun p : ConnectedDominatingSetInstance × ℕ => p.1.1 :=
    PolyRaw.fst.comp PolyRaw.fst
  have hkfst : PolyRaw fun p : ConnectedDominatingSetInstance × ℕ => p.1.2.2 :=
    PolyRaw.fst.comp hk
  have hnfst' : PolyRaw fun p : ConnectedDominatingSetInstance × (ℕ × ℕ) => p.1.1 :=
    PolyRaw.fst.comp PolyRaw.fst
  have hkfst' : PolyRaw fun p : ConnectedDominatingSetInstance × (ℕ × ℕ) => p.1.2.2 :=
    PolyRaw.fst.comp hk
  have he1 : PolyRaw fun p : ConnectedDominatingSetInstance × (ℕ × ℕ) => p.2.1 :=
    PolyRaw.snd.comp PolyRaw.fst
  have he2 : PolyRaw fun p : ConnectedDominatingSetInstance × (ℕ × ℕ) => p.2.2 :=
    PolyRaw.snd.comp PolyRaw.snd
  have hA : PolyRaw fun i : ConnectedDominatingSetInstance =>
      i.2.1.map fun e => ((e.1, e.2, 1) : ℕ × ℕ × ℕ) :=
    PolyRaw.listMap (f := fun _ e => (e.1, e.2, 1)) hes
      (PolyRaw.pair he1 (PolyRaw.pair he2 (PolyRaw.const 1)))
  have hB : PolyRaw fun i : ConnectedDominatingSetInstance =>
      (List.range (min i.1 (2 * i.2.1.length + 1))).map fun x =>
        ((i.1 + x, x, i.2.2) : ℕ × ℕ × ℕ) :=
    PolyRaw.listMap (f := fun i x => (i.1 + x, x, i.2.2)) hr
      (PolyRaw.pair ((PolyRaw.pair hnfst PolyRaw.snd).comp hadd)
        (PolyRaw.pair PolyRaw.snd hkfst))
  have hC : PolyRaw fun i : ConnectedDominatingSetInstance =>
      i.2.1.map fun e => ((i.1 + e.1, e.2, i.2.2) : ℕ × ℕ × ℕ) :=
    PolyRaw.listMap (f := fun i e => (i.1 + e.1, e.2, i.2.2)) hes
      (PolyRaw.pair ((PolyRaw.pair hnfst' he1).comp hadd) (PolyRaw.pair he2 hkfst'))
  have hD : PolyRaw fun i : ConnectedDominatingSetInstance =>
      i.2.1.map fun e => ((i.1 + e.2, e.1, i.2.2) : ℕ × ℕ × ℕ) :=
    PolyRaw.listMap (f := fun i e => (i.1 + e.2, e.1, i.2.2)) hes
      (PolyRaw.pair ((PolyRaw.pair hnfst' he2).comp hadd) (PolyRaw.pair he1 hkfst'))
  have hR : PolyRaw fun i : ConnectedDominatingSetInstance =>
      (List.range (min i.1 (2 * i.2.1.length + 1))).map fun x => i.1 + x :=
    PolyRaw.listMap (f := fun i x => i.1 + x) hr ((PolyRaw.pair hnfst PolyRaw.snd).comp hadd)
  have hK : PolyRaw fun i : ConnectedDominatingSetInstance => i.1 * i.2.2 + i.2.2 - 1 :=
    (PolyRaw.pair ((PolyRaw.pair ((PolyRaw.pair hn hk).comp hmul) hk).comp hadd)
      (PolyRaw.const 1)).comp hsub
  have hbuild := PolyRaw.pair ((PolyRaw.pair hn hn).comp hadd)
    (PolyRaw.pair (PolyRaw.append hA (PolyRaw.append hB (PolyRaw.append hC hD)))
      (PolyRaw.pair hR hK))
  refine (PolyRaw.ite hguard (PolyRaw.const ((0, [], [0], 0) : SteinerTreeInstance))
    hbuild).congr fun i => ?_
  unfold toSteinerInstance
  split_ifs with hg
  · rfl
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hg
    rw [Nat.min_eq_left hg.2]
    rfl

private theorem polyReduce : IsPolyTime reduce := by
  have hc : PolyCanonical ConnectedDominatingSetInstance :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
      polyCanonical_nat)
  have hd : PolyDecodable ConnectedDominatingSetInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)
  exact (PolyRaw.decodeElim hc hd polyRaw_toSteinerInstance (0, [], [0], 0)).comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

/-- **SAT reduces to STEINER TREE.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), STEINER TREE IN GRAPHS; R. M. Karp, "Reducibility among combinatorial
problems" (1972). -/
public theorem satDec_polyManyOneRed_steinerTree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec steinerTreeDec :=
  satDec_polyManyOneRed_cliqueDec.trans <| cliqueDec_polyManyOneRed_indSetDec.trans <|
    indSetDec_polyManyOneRed_vertexCoverDec.trans <|
      ConnectedDominatingSet.vertexCoverDec_polyManyOneRed_connectedDominatingSet.trans
        ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.SteinerTree
