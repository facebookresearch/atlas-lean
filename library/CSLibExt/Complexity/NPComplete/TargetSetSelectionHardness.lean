/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.Clique
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TargetSetSelectionDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.Karp.CliqueCorrect
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Combinatorics.SimpleGraph.VertexCover

/-!
# INDEPENDENT SET reduces to TARGET SET SELECTION

This module proves `indSetDec_polyManyOneRed_targetSetSelection`: INDEPENDENT SET reduces to
TARGET SET SELECTION.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TargetSetSelection

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
  (edgesOfBits cliqueToDensest edge_increasing edges_sublist mem_edges)

/-! ### The hub construction -/

-- INDEPENDENT SET reduces to VERTEX COVER, so it suffices to reduce VERTEX COVER to TARGET SET
-- SELECTION. A new vertex `m`, the hub, is joined to the `m` vertices of the graph. The hub's
-- threshold `m + 1` exceeds its degree, so it lies in every target set; every other vertex gets
-- its degree as its threshold, so it becomes active only once all its neighbours are active.

-- The neighbours of `v` along an edge list, one for each incident edge.
private def nbrs (es : List (ℕ × ℕ)) (v : ℕ) : List ℕ :=
  es.flatMap fun e => (if e.1 = v then [e.2] else []) ++ (if e.2 = v then [e.1] else [])

private def hubEdges (m : ℕ) : List (ℕ × ℕ) :=
  (List.range m).map fun v => (v, m)

private def thresholds (m : ℕ) (es : List (ℕ × ℕ)) : List ℕ :=
  (List.range m).map (fun v => (nbrs es v).length + 1) ++ [m + 1]

-- The instance for `m` vertices, the edge list `es` and the cover size `k`: budget `k + 1`.
private def hubInstance (m : ℕ) (es : List (ℕ × ℕ)) (k : ℕ) : TargetSetSelectionInstance :=
  (m + 1, es ++ hubEdges m, thresholds m es, k + 1)

private theorem mem_piece {a b v w : ℕ} :
    w ∈ (if a = v then [b] else []) ++ (if b = v then [a] else []) ↔
      (a = v ∧ w = b) ∨ (b = v ∧ w = a) := by
  by_cases ha : a = v <;> by_cases hb : b = v <;> simp [ha, hb]

private theorem mem_nbrs {es : List (ℕ × ℕ)} {v w : ℕ} :
    w ∈ nbrs es v ↔ (v, w) ∈ es ∨ (w, v) ∈ es := by
  simp only [nbrs, List.mem_flatMap, mem_piece]
  constructor
  · rintro ⟨⟨a, b⟩, he, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · exact Or.inl he
    · exact Or.inr he
  · rintro (h | h)
    · exact ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, h, Or.inr ⟨rfl, rfl⟩⟩

private theorem nodup_nbrs {es : List (ℕ × ℕ)} (hes : es.Nodup) (hinc : ∀ e ∈ es, e.1 < e.2)
    (v : ℕ) : (nbrs es v).Nodup := by
  rw [nbrs, List.nodup_flatMap]
  refine ⟨fun e he => ?_, List.Pairwise.imp_of_mem (fun {e e'} he he' hne => ?_) hes⟩
  · have := hinc e he
    by_cases h1 : e.1 = v <;> by_cases h2 : e.2 = v <;> simp [h1, h2]
    omega
  · change List.Disjoint _ _
    rw [List.disjoint_left]
    intro w hw hw'
    rw [mem_piece] at hw hw'
    have h₁ := hinc e he
    have h₂ := hinc e' he'
    apply hne
    rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases hw' with ⟨_, _⟩ | ⟨_, _⟩ <;>
      exact Prod.ext (by omega) (by omega)

-- Adjacency in the graph with the hub, for a vertex `v` of the original graph.
private theorem adj_hub_iff {m : ℕ} {es : List (ℕ × ℕ)} (hinc : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < m)
    {v w : Fin (m + 1)} (hv : (v : ℕ) < m) :
    (Karp.edgeGraph (m + 1) (es ++ hubEdges m)).Adj v w ↔ (w : ℕ) ∈ nbrs es v ∨ (w : ℕ) = m := by
  rw [Karp.edgeGraph, SimpleGraph.fromRel_adj, mem_nbrs]
  simp only [List.mem_append, hubEdges, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨-, (h | ⟨u, -, -, h⟩) | (h | ⟨u, -, -, h⟩)⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inr h.symm
    · exact Or.inl (Or.inr h)
    · omega
  · rintro ((h | h) | h)
    · refine ⟨fun hvw => ?_, Or.inl (Or.inl h)⟩
      have := (hinc _ h).1
      subst hvw
      simp at this
    · refine ⟨fun hvw => ?_, Or.inr (Or.inl h)⟩
      have := (hinc _ h).1
      subst hvw
      simp at this
    · exact ⟨fun hvw => by subst hvw; omega, Or.inl (Or.inr ⟨v, hv, rfl, h.symm⟩)⟩

-- A vertex of the original graph has its threshold as its degree in the graph with the hub.
private theorem ncard_neighborSet_hub {m : ℕ} {es : List (ℕ × ℕ)} (hes : es.Nodup)
    (hinc : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < m) {v : Fin (m + 1)} (hv : (v : ℕ) < m) :
    ((Karp.edgeGraph (m + 1) (es ++ hubEdges m)).neighborSet v).ncard =
      (nbrs es v).length + 1 := by
  have hset : (Karp.edgeGraph (m + 1) (es ++ hubEdges m)).neighborSet v =
      Fin.val ⁻¹' ((nbrs es v ++ [m]).toFinset : Set ℕ) := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, adj_hub_iff hinc hv, Set.mem_preimage,
      List.coe_toFinset, Set.mem_ofPred_eq, List.mem_append, List.mem_singleton]
  have hm : m ∉ nbrs es v := fun h => by
    rcases mem_nbrs.mp h with h | h <;> have := hinc _ h <;> simp at this; omega
  have hnd : (nbrs es v ++ [m]).Nodup :=
    List.nodup_append.mpr ⟨nodup_nbrs hes (fun e he => (hinc e he).1) v, List.nodup_singleton m,
      fun a ha b hb => by rw [List.mem_singleton] at hb; subst hb; exact fun h => hm (h ▸ ha)⟩
  rw [hset, Set.ncard_preimage_of_injective_subset_range Fin.val_injective, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup hnd, List.length_append, List.length_singleton]
  intro w hw
  simp only [List.coe_toFinset, Set.mem_ofPred_eq, List.mem_append, List.mem_singleton,
    mem_nbrs] at hw
  refine ⟨⟨w, ?_⟩, rfl⟩
  rcases hw with (h | h) | rfl
  · have := hinc _ h
    simp at this
    omega
  · have := hinc _ h
    simp at this
    omega
  · omega

/-! ### Target sets -/

section TargetSets

variable {m k : ℕ} {es : List (ℕ × ℕ)}

private theorem threshold_hub_of_lt {v : Fin (m + 1)} (hv : (v : ℕ) < m) :
    threshold (hubInstance m es k) v = (nbrs es v).length + 1 := by
  simp [threshold, hubInstance, thresholds, List.getD_eq_getElem?_getD,
    List.getElem?_append_left, hv]

private theorem threshold_hub_last : threshold (hubInstance m es k) (Fin.last m) = m + 1 := by
  simp [threshold, hubInstance, thresholds, List.getD_eq_getElem?_getD,
    ]

-- A vertex whose threshold is its degree becomes active exactly once all its neighbours are.
private theorem activated_succ_iff {i : TargetSetSelectionInstance} {S : Set (Fin i.1)} {r : ℕ}
    {v : Fin i.1} (hthr : threshold i v = ((Graph i).neighborSet v).ncard) :
    v ∈ activated i S (r + 1) ↔
      v ∈ activated i S r ∨ (Graph i).neighborSet v ⊆ activated i S r := by
  change v ∈ activated i S r ∨
    threshold i v ≤ ((Graph i).neighborSet v ∩ activated i S r).ncard ↔ _
  rw [hthr]
  refine or_congr Iff.rfl ⟨fun h => ?_, fun h => by rw [Set.inter_eq_left.mpr h]⟩
  rw [← Set.eq_of_subset_of_ncard_le Set.inter_subset_left h]
  exact Set.inter_subset_right

private theorem activated_mono {i : TargetSetSelectionInstance} (S : Set (Fin i.1)) {r s : ℕ}
    (h : r ≤ s) : activated i S r ⊆ activated i S s := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans Set.subset_union_left

private theorem threshold_hub_eq (hes : es.Nodup) (hinc : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < m)
    {v : Fin (m + 1)} (hv : (v : ℕ) < m) :
    threshold (hubInstance m es k) v = ((Graph (hubInstance m es k)).neighborSet v).ncard := by
  rw [threshold_hub_of_lt hv]
  exact (ncard_neighborSet_hub hes hinc hv).symm

-- No vertex has more neighbours than the other vertices.
private theorem ncard_neighborSet_inter_le {i : TargetSetSelectionInstance} (v : Fin i.1)
    (A : Set (Fin i.1)) : ((Graph i).neighborSet v ∩ A).ncard ≤ i.1 - 1 := by
  calc _ ≤ ((Set.univ : Set (Fin i.1)) \ {v}).ncard :=
        Set.ncard_le_ncard fun w hw => ⟨Set.mem_univ w, fun hw' => by
          obtain rfl := Set.mem_singleton_iff.mp hw'
          exact (Graph i).irrefl hw.1⟩
    _ = i.1 - 1 := by
        rw [Set.ncard_sdiff_singleton_of_mem (Set.mem_univ _), Set.ncard_univ,
          Nat.card_eq_fintype_card, Fintype.card_fin]

-- The hub is active only when it is in the starting set.
private theorem last_not_mem_activated {S : Set (Fin (m + 1))} (hS : Fin.last m ∉ S) (r : ℕ) :
    Fin.last m ∉ activated (hubInstance m es k) S r := by
  induction r with
  | zero => exact hS
  | succ r ih =>
    intro h
    have h' : Fin.last m ∈ activated (hubInstance m es k) S r ∨
        threshold (hubInstance m es k) (Fin.last m) ≤
          ((Graph (hubInstance m es k)).neighborSet (Fin.last m) ∩
            activated (hubInstance m es k) S r).ncard := h
    rcases h' with h' | h'
    · exact ih h'
    · rw [threshold_hub_last] at h'
      have hle : _ ≤ m + 1 - 1 := ncard_neighborSet_inter_le (i := hubInstance m es k)
        (Fin.last m) (activated (hubInstance m es k) S r)
      omega

-- The ends of an edge that both lie outside the starting set never become active.
private theorem not_mem_activated_of_adj (hes : es.Nodup) (hinc : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < m)
    {S : Set (Fin (m + 1))} {a b : Fin (m + 1)} (ha : (a : ℕ) < m) (hb : (b : ℕ) < m)
    (hab : (Graph (hubInstance m es k)).Adj a b) (haS : a ∉ S) (hbS : b ∉ S) (r : ℕ) :
    a ∉ activated (hubInstance m es k) S r ∧ b ∉ activated (hubInstance m es k) S r := by
  induction r with
  | zero => exact ⟨haS, hbS⟩
  | succ r ih =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases (activated_succ_iff (threshold_hub_eq hes hinc ha)).mp h with h | hsub
      · exact ih.1 h
      · exact ih.2 (hsub hab)
    · rcases (activated_succ_iff (threshold_hub_eq hes hinc hb)).mp h with h | hsub
      · exact ih.2 h
      · exact ih.1 (hsub hab.symm)

-- A starting set activates every vertex exactly when it contains the hub and an end of every
-- edge of `es`.
private theorem activated_eq_univ_iff (hes : es.Nodup) (hinc : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < m)
    (S : Set (Fin (m + 1))) :
    activated (hubInstance m es k) S (m + 1) = Set.univ ↔
      Fin.last m ∈ S ∧ ∀ a b : Fin (m + 1), ((a : ℕ), (b : ℕ)) ∈ es → a ∈ S ∨ b ∈ S := by
  constructor
  · intro h
    have hlast : Fin.last m ∈ S := by
      by_contra hS
      exact last_not_mem_activated hS (m + 1) (h ▸ Set.mem_univ _)
    refine ⟨hlast, fun a b he => ?_⟩
    by_contra hcov
    push Not at hcov
    have hab := (hinc _ he)
    simp only at hab
    have hadj : (Graph (hubInstance m es k)).Adj a b :=
      (adj_hub_iff hinc (by omega)).mpr (Or.inl (mem_nbrs.mpr (Or.inl he)))
    exact (not_mem_activated_of_adj hes hinc (by omega) hab.2 hadj hcov.1 hcov.2 (m + 1)).1
      (h ▸ Set.mem_univ _)
  · rintro ⟨hlast, hcov⟩
    refine Set.eq_univ_of_forall fun v => ?_
    -- Every vertex is active after one round.
    have h1 : v ∈ activated (hubInstance m es k) S 1 := by
      by_cases hvS : v ∈ S
      · exact Or.inl hvS
      have hv : (v : ℕ) < m := by
        by_contra hge
        refine hvS ((show v = Fin.last m from Fin.ext ?_) ▸ hlast)
        have : (v : ℕ) < m + 1 := v.2
        simp only [Fin.val_last]
        omega
      refine (activated_succ_iff (threshold_hub_eq hes hinc hv)).mpr (Or.inr fun w hw => ?_)
      rcases (adj_hub_iff hinc hv).mp hw with h | h
      · rcases mem_nbrs.mp h with h | h
        · exact (hcov v w h).resolve_left hvS
        · exact (hcov w v h).resolve_right hvS
      · exact (show w = Fin.last m from Fin.ext (h.trans (Fin.val_last m).symm)) ▸ hlast
    exact activated_mono (i := hubInstance m es k) S (by omega : 1 ≤ m + 1) h1

end TargetSets

/-! ### Well-formedness and the cover question -/

private theorem wellFormed_hubInstance {m k : ℕ} {es : List (ℕ × ℕ)} (hes : es.Nodup)
    (hinc : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < m) (hk : k ≤ m) : WellFormed (hubInstance m es k) := by
  have hhub : ∀ e ∈ hubEdges m, e.1 < m ∧ e.2 = m := by
    intro e he
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
    exact ⟨List.mem_range.mp hu, rfl⟩
  refine ⟨⟨List.nodup_append.mpr ⟨hes, ?_, fun a ha b hb hab => ?_⟩, fun e he => ?_⟩, by
    simp [hubInstance, thresholds], fun t ht => ?_, Nat.succ_pos k, by
    simp only [hubInstance]; omega⟩
  · exact (List.nodup_range).map fun a b h => (Prod.mk.inj h).1
  · subst hab
    have := (hinc a ha).2
    have := (hhub a hb).2
    omega
  · change e ∈ es ++ hubEdges m at he
    change e.1 < m + 1 ∧ e.2 < m + 1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es ++ hubEdges m
    rw [List.mem_append] at he ⊢
    rcases he with he | he
    · have := hinc e he
      refine ⟨by omega, by omega, by omega, ?_⟩
      rintro (h | h)
      · have := (hinc _ h).1
        simp at this
        omega
      · have := (hhub _ h).2
        simp at this
        omega
    · have := hhub e he
      refine ⟨by omega, by omega, by omega, ?_⟩
      rintro (h | h)
      · have := hinc _ h
        simp at this
        omega
      · have := (hhub _ h).1
        simp at this
        omega
  · change t ∈ thresholds m es at ht
    simp only [thresholds, List.mem_append, List.mem_map, List.mem_singleton] at ht
    rcases ht with ⟨_, _, rfl⟩ | rfl <;> omega

-- For `k ≤ n`, the instance built from the edges listed by the pair bits has a target set of at
-- most `k + 1` vertices exactly when the graph has a vertex cover of exactly `k` vertices.
private theorem feasible_hubInstance_iff {n k : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) (hk : k ≤ n) :
    TargetSetSelectionFeasible (hubInstance n (edgesOfBits n bits) k) ↔
      ∃ s : Finset (Fin n), s.card = k ∧ (toGraph n bits).IsVertexCover (s : Set (Fin n)) := by
  have hes := (pairs_nodup n).sublist (edges_sublist n bits)
  have hinc : ∀ e ∈ edgesOfBits n bits, e.1 < e.2 ∧ e.2 < n := fun e he => edge_increasing he
  change (∃ S : Finset (Fin (n + 1)), S.card ≤ k + 1 ∧
    activated (hubInstance n (edgesOfBits n bits) k) (S : Set (Fin (n + 1))) (n + 1) =
      Set.univ) ↔ _
  constructor
  · rintro ⟨S, hS, hact⟩
    obtain ⟨hlast, hcov⟩ := (activated_eq_univ_iff hes hinc _).mp hact
    -- The vertices of the graph in `S`, padded to `k` vertices.
    let T : Finset (Fin n) := Finset.univ.filter fun v => v.castSucc ∈ S
    have hT : T.card ≤ k := by
      have hsub : T.map Fin.castSuccEmb ⊆ S.erase (Fin.last n) := fun v hv => by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
        exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last u, (Finset.mem_filter.mp hu).2⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_map, Finset.card_erase_of_mem hlast] at this
      omega
    obtain ⟨s, hTs, -, hs⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ T) hT
      (by simpa using hk)
    have key (a b : Fin n) (hab : (a : ℕ) < b) (hbit : adjBits n bits a b = true) :
        a ∈ s ∨ b ∈ s := by
      rcases hcov a.castSucc b.castSucc (by simpa using (mem_edges hb hab b.2).mpr hbit) with h | h
      · exact Or.inl (hTs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      · exact Or.inr (hTs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    refine ⟨s, hs, fun a b hab => ?_⟩
    rcases Nat.lt_or_gt_of_ne fun h => hab.1 (Fin.ext h) with h | h
    · exact key a b h hab.2
    · exact (key b a h (by rw [adjBits, min_comm, max_comm]; exact hab.2)).symm
  · rintro ⟨s, hs, hcov⟩
    refine ⟨insert (Fin.last n) (s.map Fin.castSuccEmb), ?_, ?_⟩
    · calc _ ≤ (s.map Fin.castSuccEmb).card + 1 := Finset.card_insert_le _ _
        _ = k + 1 := by rw [Finset.card_map, hs]
    refine (activated_eq_univ_iff hes hinc _).mpr ⟨by simp, fun a b he => ?_⟩
    obtain ⟨h1, h2⟩ := hinc _ he
    simp only at h1 h2
    have hadj : (toGraph n bits).Adj ⟨a, by omega⟩ ⟨b, h2⟩ :=
      ⟨fun h => absurd (congrArg Fin.val h) (Nat.ne_of_lt h1), (mem_edges hb h1 h2).mp he⟩
    rcases hcov hadj with h | h
    · refine Or.inl (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨_, h, Fin.ext rfl⟩))
    · refine Or.inr (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨_, h, Fin.ext rfl⟩))

/-! ### The reduction -/

-- The output of the CLIQUE-to-DENSEST-k-SUBGRAPH conversion: vertex count, edge list, `k`, and a
-- number not used here.
private abbrev Parsed := ℕ × List (ℕ × ℕ) × ℕ × ℕ

-- Input that does not parse is read as cover size 1 on no vertex, a no-instance.
private def unparsed : Parsed := (0, [], 1, 0)

private def parse (x : List Bool) : Parsed :=
  (bitDecode (α := Parsed) (cliqueToDensest x)).elim unparsed fun p => p

-- A parsed instance `(n, es, k, _)` with `k ≤ n` goes to the hub instance; the input `x` is kept
-- because its length bounds the binary vertex count `n` of valid input, and the per-vertex lists
-- of the output have length `min n |x|`. For `k > n` no vertex cover has `k` vertices, and the
-- output has budget 0, so it is not well formed.
private def tssOf (q : Parsed × List Bool) : TargetSetSelectionInstance :=
  if q.1.1 < q.1.2.2.1 then (0, [], [], 0)
  else hubInstance (min q.1.1 q.2.length) q.1.2.1 q.1.2.2.1

private def reduce (x : List Bool) : List Bool := bitEncode (tssOf (parse x, x))

private theorem polyTssOf : PolyRaw tssOf := by
  have hn : PolyRaw (fun q : Parsed × List Bool => q.1.1) := PolyRaw.comp PolyRaw.fst PolyRaw.fst
  have hes : PolyRaw (fun q : Parsed × List Bool => q.1.2.1) :=
    PolyRaw.comp (g := fun p : Parsed => p.2.1) PolyRaw.fst (PolyRaw.comp PolyRaw.snd PolyRaw.fst)
  have hk : PolyRaw (fun q : Parsed × List Bool => q.1.2.2.1) :=
    PolyRaw.comp (g := fun p : Parsed => p.2.2.1) PolyRaw.fst
      (PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.snd) PolyRaw.fst)
  have hlen : PolyRaw (fun q : Parsed × List Bool => q.2.length) :=
    PolyRaw.comp PolyRaw.snd PolyRaw.length
  have hm : PolyRaw (fun q : Parsed × List Bool => min q.1.1 q.2.length) :=
    (PolyRaw.ite (PolyRaw.comp (PolyRaw.pair hn hlen) PolyRaw.natLt) hn hlen).congr fun q => by
      simp only [decide_eq_true_eq]
      split_ifs with h <;> omega
  have hrange : PolyRaw (fun q : Parsed × List Bool => List.range (min q.1.1 q.2.length)) :=
    PolyRaw.range hm Polynomial.X fun q => by
      simp only [Polynomial.eval_X]
      calc min q.1.1 q.2.length ≤ q.2.length := min_le_right _ _
        _ ≤ (bitEncode q.2).length := PolyRaw.length_le_encode_list q.2
        _ ≤ (bitEncode q).length := by
            rw [show bitEncode q = _ from PolyRaw.encode_pair q.1 q.2, List.length_append]
            omega
  have hhub : PolyRaw (fun q : Parsed × List Bool => hubEdges (min q.1.1 q.2.length)) :=
    PolyRaw.listMap (h := fun q : Parsed × List Bool => List.range (min q.1.1 q.2.length))
      (f := fun (q : Parsed × List Bool) (v : ℕ) => (v, min q.1.1 q.2.length)) hrange
      (PolyRaw.pair PolyRaw.snd (PolyRaw.comp PolyRaw.fst hm))
  -- The neighbours of `p.2` along the edge list of `p.1`.
  have hpiece : PolyRaw (fun r : ((Parsed × List Bool) × ℕ) × (ℕ × ℕ) =>
      (if r.2.1 = r.1.2 then [r.2.2] else []) ++ (if r.2.2 = r.1.2 then [r.2.1] else [])) := by
    have hv : PolyRaw (fun r : ((Parsed × List Bool) × ℕ) × (ℕ × ℕ) => r.1.2) :=
      PolyRaw.comp PolyRaw.fst PolyRaw.snd
    have ha : PolyRaw (fun r : ((Parsed × List Bool) × ℕ) × (ℕ × ℕ) => r.2.1) :=
      PolyRaw.comp PolyRaw.snd PolyRaw.fst
    have hb : PolyRaw (fun r : ((Parsed × List Bool) × ℕ) × (ℕ × ℕ) => r.2.2) :=
      PolyRaw.comp PolyRaw.snd PolyRaw.snd
    refine (PolyRaw.append
      (PolyRaw.ite (PolyRaw.comp (PolyRaw.pair ha hv) PolyRaw.natEq) (PolyRaw.singleton hb)
        PolyRaw.nil)
      (PolyRaw.ite (PolyRaw.comp (PolyRaw.pair hb hv) PolyRaw.natEq) (PolyRaw.singleton ha)
        PolyRaw.nil)).congr fun r => ?_
    simp only [decide_eq_true_eq]
  have hnbrs : PolyRaw (fun p : (Parsed × List Bool) × ℕ => nbrs p.1.1.2.1 p.2) :=
    PolyRaw.listFlatMap (h := fun p : (Parsed × List Bool) × ℕ => p.1.1.2.1)
      (f := fun (p : (Parsed × List Bool) × ℕ) (e : ℕ × ℕ) =>
        (if e.1 = p.2 then [e.2] else []) ++ (if e.2 = p.2 then [e.1] else []))
      (PolyRaw.comp (f := fun p : (Parsed × List Bool) × ℕ => p.1) PolyRaw.fst hes) hpiece
  have hthr : PolyRaw (fun q : Parsed × List Bool => thresholds (min q.1.1 q.2.length) q.1.2.1) :=
    PolyRaw.append
      (PolyRaw.listMap (h := fun q : Parsed × List Bool => List.range (min q.1.1 q.2.length))
        (f := fun (q : Parsed × List Bool) (v : ℕ) => (nbrs q.1.2.1 v).length + 1) hrange
        (PolyRaw.comp (PolyRaw.comp hnbrs PolyRaw.length) PolyRaw.succ))
      (PolyRaw.singleton (PolyRaw.comp hm PolyRaw.succ))
  have hinst : PolyRaw (fun q : Parsed × List Bool =>
      hubInstance (min q.1.1 q.2.length) q.1.2.1 q.1.2.2.1) :=
    PolyRaw.pair (PolyRaw.comp hm PolyRaw.succ)
      (PolyRaw.pair (PolyRaw.append hes hhub) (PolyRaw.pair hthr (PolyRaw.comp hk PolyRaw.succ)))
  refine (PolyRaw.ite (PolyRaw.comp (PolyRaw.pair hn hk) PolyRaw.natLt)
    (PolyRaw.const ((0, [], [], 0) : TargetSetSelectionInstance)) hinst).congr fun q => ?_
  simp only [tssOf, decide_eq_true_eq]

private theorem polyParse : PolyRaw parse := by
  have hc : PolyCanonical Parsed := by
    refine polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list ?_) ?_) <;>
      exact polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hd : FrameLoop.PolyDecodable Parsed := by
    refine FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
      (FrameLoop.polyDecodable_prod (FrameLoop.polyDecodable_list ?_) ?_) <;>
      exact FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat
  exact PolyRaw.iff_isPolyTime.mpr
    (Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction.isPolyTime_cliqueToDensest.comp
      (PolyRaw.decodeElim hc hd PolyRaw.id unparsed))

private theorem polyReduce : IsPolyTime reduce :=
  (PolyRaw.comp (PolyRaw.pair polyParse PolyRaw.id) polyTssOf).isPolyTime.comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

private theorem zero_rejected :
    targetSetSelectionDec (bitEncode ((0, [], [], 0) : TargetSetSelectionInstance)) = false := by
  have h : ¬ WellFormed ((0, [], [], 0) : TargetSetSelectionInstance) := fun h =>
    absurd h.2.2.2.1 (lt_irrefl 0)
  simp only [targetSetSelectionDec, bitDecode_bitEncode, h, false_and, decide_false]

-- Input that the conversion does not parse goes to a no-instance.
private theorem reduce_eq_of_unparsed {x : List Bool} (hx : cliqueToDensest x = []) :
    targetSetSelectionDec (reduce x) = false := by
  have hp : parse x = unparsed := by
    rw [parse, hx]
    rfl
  rw [reduce, hp]
  exact zero_rejected

private theorem reduce_correct (x : List Bool) :
    vertexCoverDec x = targetSetSelectionDec (reduce x) := by
  rcases hx : decodeKG x with _ | ⟨k, n, bits⟩
  · rw [reduce_eq_of_unparsed (by simp [cliqueToDensest, hx])]
    exact kgDec_of_decodeKG_eq_none hx
  obtain rfl := decodeKG_eq_some_iff.mp hx
  by_cases hb : bits.length = (pairs n).length
  · have hp : parse (encodeKG k n bits) = (n, edgesOfBits n bits, k, k.choose 2) := by
      rw [parse, show cliqueToDensest (encodeKG k n bits) =
        bitEncode (n, edgesOfBits n bits, k, k.choose 2) by simp [cliqueToDensest, hb],
        bitDecode_bitEncode]
      rfl
    have hlen : min n (encodeKG k n bits).length = n := by
      simp [encodeKG]
      omega
    refine Bool.eq_iff_iff.mpr ?_
    rw [vertexCoverDec, kgDec_encodeKG_eq_true, and_iff_right hb, reduce, hp]
    simp only [tssOf, hlen]
    split_ifs with hkn
    · rw [zero_rejected]
      refine iff_of_false ?_ (by simp)
      rintro ⟨s, hs, -⟩
      have := s.card_le_univ
      simp only [Fintype.card_fin] at this
      omega
    · have hes := (pairs_nodup n).sublist (edges_sublist n bits)
      simp only [targetSetSelectionDec, bitDecode_bitEncode, decide_eq_true_eq]
      rw [and_iff_right (wellFormed_hubInstance hes (fun e he => edge_increasing he) (by omega)),
        feasible_hubInstance_iff hb (by omega)]
  · rw [reduce_eq_of_unparsed (by simp [cliqueToDensest, hb])]
    exact Bool.eq_false_iff.mpr fun h => hb (kgDec_encodeKG_eq_true.mp h).1

/-- **INDEPENDENT SET reduces to TARGET SET SELECTION.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Dreyer and Roberts (2009); Chen (2009); Kynčl, Lidický and
Vyskočil (2017). -/
public theorem indSetDec_polyManyOneRed_targetSetSelection :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.indSetDec targetSetSelectionDec :=
  indSetDec_polyManyOneRed_vertexCoverDec.trans ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.TargetSetSelection
