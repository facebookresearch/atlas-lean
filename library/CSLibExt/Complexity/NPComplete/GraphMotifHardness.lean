/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GraphMotifDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.List.GetD

/-!
# SAT reduces to GRAPH MOTIF

Compose the reductions in `Cslib.Complexity.Karp` from SAT to exact-size VERTEX-COVER with a
reduction from exact-size VERTEX-COVER to GRAPH MOTIF (derived here).

Given a graph on `n` vertices with `m` edges and target cover size `k`, form a graph on
`1 + n + m` vertices: a root `0` of color `0`, one vertex `1 + v` of color `1` for each original
vertex `v` joined to the root, and one vertex `1 + n + j` of unique color `2 + j` for each edge
`j` joined to the shifted endpoints of that edge. The motif asks for color `0` once, color `1`
with multiplicity `k`, and each color `2 + j` once. Any connected occurrence contains the root,
all `m` edge vertices, and `k` original vertices; connectivity forces each edge vertex to have a
chosen endpoint, so the chosen original vertices form an exact `k`-vertex cover, and conversely
every `k`-vertex cover yields a connected occurrence of the motif. Degenerate cases (`n = 0`,
`k = 0`, `k > n`, or no edges) are handled uniformly without special branches.

The polynomial-time encoder uses the pair-bit to edge-list converter `cliqueToDensest`, finite
scans on the unary header of the VERTEX-COVER instance, and a padded frame-by-frame emitter
built with `IsPolyTime.iterate` and `FrameLoop.polyEncodeAdd`. The padded bounded-iteration
pattern adapts `CSLibExt.Complexity.NPComplete.BicliqueEdgeCoverHardness`, the `cliqueToDensest`
plus unary-header scan layout adapts `CSLibExt.Complexity.NPComplete.TotalDominatingSet`, and
`mem_edgesOfBits` closely adapts `mem_edges` in
`CSLibExt/Computability/Complexity/DensestKSubgraph/Internal/Hardness/Correct.lean` (lines 45-69).

## References

- For the underlying NP-hardness of GRAPH MOTIF: [M. R. Fellows, G. Fertin, D. Hermelin and
  S. Vialette, *Upper and lower bounds for finding connected motifs in vertex-colored
  graphs*][fellows2011upper] (not read; unverified).
- For the underlying NP-hardness of GRAPH MOTIF: [V. Lacroix, C. G. Fernandes and M.-F. Sagot,
  *Motif search in graphs: application to metabolic networks*][lacroix2006motif]
  (not read; unverified).
- [V. Lacroix, C. G. Fernandes and M.-F. Sagot, *Reaction Motifs in Metabolic Networks*
  (§3.1, Proposition 1, pp. 184-186)][lacroix2005reaction] proves NP-completeness of the decision
  version on trees by reduction from EXACT COVER BY 3-SETS.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GraphMotif

open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal (markedEdges)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect (edgesOfBits cliqueToDensest)
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

/-! ### The VERTEX-COVER to GRAPH MOTIF construction -/

private def spokes (n : ℕ) : List (ℕ × ℕ) :=
  (List.range' 1 n).map (0, ·)

private def links : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | _, [] => []
  | i, e :: es => (e.1 + 1, i) :: (e.2 + 1, i) :: links (i + 1) es

private def colorList (a m : ℕ) : List ℕ :=
  0 :: (List.replicate a 1 ++ List.range' 2 m)

private def target (k n : ℕ) (es : List (ℕ × ℕ)) : GraphMotifInstance :=
  (1 + n + es.length, spokes n ++ links (1 + n) es,
    colorList n es.length, colorList k es.length)

private theorem mem_spokes {a b n : ℕ} :
    (a, b) ∈ spokes n ↔ a = 0 ∧ 1 ≤ b ∧ b < 1 + n := by
  simp only [spokes, List.mem_map, List.mem_range', one_mul, eq_comm, Prod.mk.injEq,
    exists_eq_right_right']
  constructor
  · rintro ⟨⟨j, hj, rfl⟩, rfl⟩; omega
  · rintro ⟨rfl, h1, h2⟩; exact ⟨⟨b - 1, by omega, by omega⟩, rfl⟩

private theorem mem_links {a b i : ℕ} {es : List (ℕ × ℕ)} :
    (a, b) ∈ links i es ↔ ∃ j, ∃ h : j < es.length, b = i + j ∧
      (a = es[j].1 + 1 ∨ a = es[j].2 + 1) := by
  induction es generalizing i with
  | nil => simp [links]
  | cons e es ih =>
    simp only [links, List.mem_cons, Prod.mk.injEq, ih]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨j, hj, rfl, ha⟩)
      · exact ⟨0, by simp, rfl, Or.inl rfl⟩
      · exact ⟨0, by simp, rfl, Or.inr rfl⟩
      · exact ⟨j + 1, by simpa using hj, by omega, ha⟩
    · rintro ⟨_ | j, hj, rfl, ha⟩
      · exact ha.elim (fun h => Or.inl ⟨h, rfl⟩) (fun h => Or.inr (Or.inl ⟨h, rfl⟩))
      · exact Or.inr (Or.inr ⟨j, by simpa using hj, by omega, ha⟩)

private theorem links_nodup (i : ℕ) (es : List (ℕ × ℕ)) (h : ∀ e ∈ es, e.1 < e.2) :
    (links i es).Nodup := by
  induction es generalizing i with
  | nil => simp [links]
  | cons e es ih =>
    have he := h e (by simp)
    have hn (u : ℕ) : (u, i) ∉ links (i + 1) es := by
      rw [mem_links]; rintro ⟨j, _, hj, _⟩; omega
    simp [links, hn, he.ne, ih (i + 1) (fun a ha => h a (by simp [ha]))]

private theorem link_bounds {n a b : ℕ} {es : List (ℕ × ℕ)}
    (h : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) (hm : (a, b) ∈ links (1 + n) es) :
    1 ≤ a ∧ a < 1 + n ∧ 1 + n ≤ b ∧ b < 1 + n + es.length := by
  obtain ⟨j, hj, rfl, ha⟩ := mem_links.mp hm
  have := h _ (List.getElem_mem hj)
  omega

private theorem wellFormed_target {k n : ℕ} {es : List (ℕ × ℕ)}
    (h : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) : WellFormed (target k n es) := by
  have bounds (a b : ℕ) (hm : (a, b) ∈ spokes n ++ links (1 + n) es) :
      a < b ∧ b < 1 + n + es.length := by
    rcases List.mem_append.mp hm with hs | hl
    · have := mem_spokes.mp hs; omega
    · have := link_bounds h hl; omega
  refine ⟨⟨?_, ?_⟩, by simp [target, colorList]; omega⟩
  · change (spokes n ++ links (1 + n) es).Nodup
    rw [List.nodup_append]
    refine ⟨(List.nodup_range' (s := 1) (n := n) 1).map (fun _ _ he => (Prod.mk.inj he).2),
      links_nodup _ _ (fun e he => (h e he).1), ?_⟩
    rintro ⟨a, b⟩ hs _ hl rfl
    have := mem_spokes.mp hs
    have := link_bounds h hl
    omega
  · rintro ⟨a, b⟩ hm
    obtain ⟨hab, hb⟩ := bounds a b hm
    exact ⟨hab.trans hb, hb, hab.ne, fun hr => hab.not_gt (bounds b a hr).1⟩

/-! ### Colors and multiplicities -/

private theorem color_target {k n : ℕ} {es : List (ℕ × ℕ)} (v : Fin (target k n es).1) :
    color (target k n es) v =
      if v.val = 0 then 0 else if v.val < 1 + n then 1 else 2 + (v.val - (1 + n)) := by
  rcases v with ⟨m, hm⟩
  change m < 1 + n + es.length at hm
  unfold color target colorList
  have hlen : m < (0 :: (List.replicate n 1 ++ List.range' 2 es.length)).length := by
    simp; omega
  rw [List.getD_eq_getElem _ _ hlen]
  cases m with
  | zero => simp
  | succ r =>
    simp only [List.getElem_cons_succ, Nat.succ_ne_zero, ite_false]
    by_cases hr : r < n
    · rw [ite_eq_left (by omega : r + 1 < 1 + n), List.getElem_append_left (by simp [hr]),
        List.getElem_replicate]
    · rw [ite_eq_right (by omega : ¬ r + 1 < 1 + n), List.getElem_append_right (by simp; omega)]
      simp only [List.length_replicate, List.getElem_range', one_mul]
      omega

private theorem count_colorList (a m c : ℕ) :
    (colorList a m).count c =
      if c = 0 then 1 else if c = 1 then a else if c < 2 + m then 1 else 0 := by
  unfold colorList
  rw [List.count_cons, List.count_append, List.count_replicate]
  have hr : (List.range' 2 m).count c = if 2 ≤ c ∧ c < 2 + m then 1 else 0 := by
    rw [List.Nodup.count (List.nodup_range' 1)]
    simp only [List.mem_range', one_mul]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; obtain ⟨i, hi, rfl⟩ := h1; omega
    · exfalso; exact h1 ⟨c - 2, by omega, by omega⟩
    · rfl
  rw [hr]
  simp only [beq_iff_eq]
  split_ifs <;> omega

/-! ### Correctness of the combinatorial reduction -/

-- Closely adapted from the private lemma `mem_edges` in
-- `CSLibExt/Computability/Complexity/DensestKSubgraph/Internal/Hardness/Correct.lean` (lines
-- 45-69), bundling the pair-order bounds into the equivalence.
private theorem mem_edgesOfBits {n u v : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) :
    (u, v) ∈ edgesOfBits n bits ↔ u < v ∧ v < n ∧ adjBits n bits u v = true := by
  have hkeys : ((pairs n).zip bits).map Prod.fst = pairs n := List.map_fst_zip hb.ge
  have hlu (b : Bool) (huv : u < v) (he : ((u, v), b) ∈ (pairs n).zip bits) :
      adjBits n bits u v = b := by
    rw [adjBits, min_eq_left huv.le, max_eq_right huv.le,
      KGVerify.lookup_of_mem (by rw [hkeys]; exact pairs_nodup n) he]
    rfl
  simp only [edgesOfBits, markedEdges, List.mem_filterMap]
  constructor
  · rintro ⟨⟨p, b⟩, he, hb'⟩
    cases b with
    | false => exact False.elim (by cases hb')
    | true =>
      obtain rfl : p = (u, v) := Option.some.inj hb'
      obtain ⟨huv, hv⟩ := mem_pairs.mp (List.of_mem_zip he).1
      exact ⟨huv, hv, hlu true huv he⟩
  · rintro ⟨huv, hv, ha⟩
    have hm : (u, v) ∈ ((pairs n).zip bits).map Prod.fst := by
      rw [hkeys]; exact mem_pairs.mpr ⟨huv, hv⟩
    obtain ⟨⟨p, b⟩, he, rfl : p = (u, v)⟩ := List.mem_map.mp hm
    have hbt : b = true := (hlu b huv he).symm.trans ha
    subst b
    exact ⟨((u, v), true), he, rfl⟩

private theorem cover_iff {k n : ℕ} {bits : List Bool}
    (hl : bits.length = (pairs n).length) :
    (∃ s : Finset (Fin n), s.card = k ∧ (toGraph n bits).IsVertexCover (s : Set (Fin n))) ↔
      GraphMotifFeasible (target k n (edgesOfBits n bits)) := by
  classical
  let es := edgesOfBits n bits
  have hb : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n := fun e he => by
    obtain ⟨h1, h2, -⟩ := (mem_edgesOfBits hl).mp he
    exact ⟨h1, h2⟩
  let root : Fin (target k n es).1 := ⟨0, by dsimp [target]; omega⟩
  let vEmb : Fin n ↪ Fin (target k n es).1 :=
    ⟨fun u => ⟨u.val + 1, by dsimp [target]; omega⟩,
      fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let eEmb : Fin es.length ↪ Fin (target k n es).1 :=
    ⟨fun j => ⟨1 + n + j.val, by dsimp [target]; omega⟩,
      fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hvVal (u : Fin n) : (vEmb u).val = u.val + 1 := rfl
  have heVal (j : Fin es.length) : (eEmb j).val = 1 + n + j.val := rfl
  have hcount (S : Finset (Fin (target k n es).1)) (c : ℕ) :
      Multiset.count c (S.val.map (color (target k n es))) =
        (S.filter fun v => color (target k n es) v = c).card := by
    rw [Multiset.count_map]
    simp only [Finset.card_def, Finset.filter_val, eq_comm]
  constructor
  · rintro ⟨s, hsc, hcov⟩
    let S : Finset (Fin (target k n es).1) := insert root (s.map vEmb ∪ Finset.univ.map eEmb)
    have hroot : root ∈ S := Finset.mem_insert_self _ _
    have hmem_v (u : Fin n) : vEmb u ∈ S ↔ u ∈ s := by
      simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_map, Finset.mem_univ,
        true_and]
      constructor
      · rintro (h | ⟨u', hu', he⟩ | ⟨j, he⟩)
        · have := congrArg Fin.val h; rw [hvVal] at this; dsimp [root] at this; omega
        · exact vEmb.injective he ▸ hu'
        · have := congrArg Fin.val he; rw [hvVal, heVal] at this; omega
      · exact fun hu => Or.inr (Or.inl ⟨u, hu, rfl⟩)
    have hmem_e (j : Fin es.length) : eEmb j ∈ S :=
      Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_map_of_mem _ (Finset.mem_univ j)))
    have hspoke (u : Fin n) (hu : u ∈ s) :
        ((Graph (target k n es)).induce (S : Set (Fin (target k n es).1))).Adj
          ⟨root, hroot⟩ ⟨vEmb u, (hmem_v u).mpr hu⟩ := by
      rw [SimpleGraph.induce_adj]
      refine (SimpleGraph.fromRel_adj _ _ _).mpr ⟨fun h => by
        have := congrArg Fin.val h; rw [hvVal] at this; dsimp [root] at this; omega, .inl ?_⟩
      exact List.mem_append_left _ (mem_spokes.mpr
        ⟨rfl, by rw [hvVal]; omega, by rw [hvVal]; omega⟩)
    refine ⟨S, ?_, ?_⟩
    · rw [SimpleGraph.connected_iff]
      have reach (x : S) :
          ((Graph (target k n es)).induce (S : Set (Fin (target k n es).1))).Reachable
            ⟨root, hroot⟩ x := by
        rcases x with ⟨v, hv⟩
        simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_map, Finset.mem_univ,
          true_and] at hv
        rcases hv with rfl | ⟨u, hu, rfl⟩ | ⟨j, rfl⟩
        · exact SimpleGraph.Reachable.refl _
        · exact (hspoke u hu).reachable
        · obtain ⟨huv, hv2, hadj⟩ := (mem_edgesOfBits hl).mp (List.getElem_mem j.isLt)
          have hg : (toGraph n bits).Adj ⟨es[j.val].1, huv.trans hv2⟩ ⟨es[j.val].2, hv2⟩ :=
            ⟨fun h => huv.ne (congrArg Fin.val h), hadj⟩
          have step (u : Fin n) (hu : u ∈ s)
              (hu' : u.val = es[j.val].1 ∨ u.val = es[j.val].2) :
              ((Graph (target k n es)).induce (S : Set (Fin (target k n es).1))).Reachable
                ⟨root, hroot⟩ ⟨eEmb j, hmem_e j⟩ := by
            refine (hspoke u hu).reachable.trans (SimpleGraph.Adj.reachable ?_)
            rw [SimpleGraph.induce_adj]
            refine (SimpleGraph.fromRel_adj _ _ _).mpr ⟨fun h => by
              have := congrArg Fin.val h; rw [hvVal, heVal] at this; omega, .inl ?_⟩
            exact List.mem_append_right _ (mem_links.mpr
              ⟨j.val, j.isLt, by rw [heVal], by rw [hvVal]; omega⟩)
          exact (hcov hg).elim (fun h => step _ h (.inl rfl)) (fun h => step _ h (.inr rfl))
      exact ⟨fun x y => (reach x).symm.trans (reach y), ⟨⟨root, hroot⟩⟩⟩
    · ext c
      rw [hcount, Multiset.coe_count]
      change (S.filter fun v => color (target k n es) v = c).card =
        (colorList k es.length).count c
      rw [count_colorList]
      by_cases hc0 : c = 0
      · subst hc0
        have hf : (S.filter fun v => color (target k n es) v = 0) = {root} := by
          ext v; simp only [Finset.mem_filter, Finset.mem_singleton, color_target]
          constructor
          · rintro ⟨-, h⟩
            by_cases h0 : v.val = 0
            · exact Fin.ext h0
            · by_cases h1 : v.val < 1 + n <;> simp [h0, h1] at h
          · rintro rfl; exact ⟨hroot, by simp [root]⟩
        simp [hf]
      · by_cases hc1 : c = 1
        · subst hc1
          have hf : (S.filter fun v => color (target k n es) v = 1) = s.map vEmb := by
            ext v; simp only [Finset.mem_filter, Finset.mem_map, color_target]
            constructor
            · rintro ⟨hv, h⟩
              by_cases h0 : v.val = 0
              · simp [h0] at h
              · by_cases h1 : v.val < 1 + n
                · refine ⟨⟨v.val - 1, by omega⟩, (hmem_v _).mp ?_,
                    Fin.ext (by rw [hvVal]; dsimp; omega)⟩
                  exact (show vEmb ⟨v.val - 1, by omega⟩ = v from
                    Fin.ext (by rw [hvVal]; dsimp; omega)).symm ▸ hv
                · simp [h0, h1] at h; omega
            · rintro ⟨u, hu, rfl⟩
              have := u.isLt
              exact ⟨(hmem_v u).mpr hu, by rw [hvVal]; split_ifs <;> omega⟩
          simp [hf, hsc]
        · by_cases hcm : c < 2 + es.length
          · let j : Fin es.length := ⟨c - 2, by omega⟩
            have hf : (S.filter fun v => color (target k n es) v = c) = {eEmb j} := by
              ext v; simp only [Finset.mem_filter, Finset.mem_singleton, color_target]
              constructor
              · rintro ⟨-, h⟩
                by_cases h0 : v.val = 0
                · simp [h0] at h; omega
                · by_cases h1 : v.val < 1 + n
                  · simp [h0, h1] at h; omega
                  · simp [h0, h1] at h; exact Fin.ext (by rw [heVal]; dsimp [j]; omega)
              · rintro rfl
                exact ⟨hmem_e j, by rw [heVal]; dsimp [j]; split_ifs <;> omega⟩
            simp [hc0, hc1, hcm, hf]
          · have hf : (S.filter fun v => color (target k n es) v = c) = ∅ := by
              ext v; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and,
                color_target]
              intro _; have := v.isLt; change v.val < 1 + n + es.length at this
              split_ifs <;> omega
            simp [hc0, hc1, hcm, hf]
  · rintro ⟨S, hconn, hmap⟩
    have hc (c : ℕ) : (S.filter fun v => color (target k n es) v = c).card =
        (colorList k es.length).count c := by
      rw [← hcount, hmap, Multiset.coe_count]
      rfl
    have hroot : root ∈ S := by
      have h0 := hc 0
      rw [count_colorList] at h0
      simp only [ite_true] at h0
      obtain ⟨v, hv⟩ := Finset.card_pos.mp
        (by omega : 0 < (S.filter fun v => color (target k n es) v = 0).card)
      obtain ⟨hvS, hv0⟩ := Finset.mem_filter.mp hv
      rw [color_target] at hv0
      by_cases h0' : v.val = 0
      · exact (show v = root from Fin.ext h0') ▸ hvS
      · by_cases h1' : v.val < 1 + n <;> simp [h0', h1'] at hv0
    let s : Finset (Fin n) := S.preimage vEmb vEmb.injective.injOn
    have hsc : s.card = k := by
      have h1 := hc 1
      rw [count_colorList] at h1
      simp only [Nat.one_ne_zero, ite_false, ite_true] at h1
      have hf : s.map vEmb = S.filter fun v => color (target k n es) v = 1 := by
        ext v
        simp only [Finset.mem_map, Finset.mem_preimage, Finset.mem_filter, s, color_target]
        constructor
        · rintro ⟨u, hu, rfl⟩
          have := u.isLt
          exact ⟨hu, by rw [hvVal]; split_ifs <;> omega⟩
        · rintro ⟨hv, h⟩
          by_cases h0 : v.val = 0
          · simp [h0] at h
          · by_cases h1' : v.val < 1 + n
            · refine ⟨⟨v.val - 1, by omega⟩, ?_, Fin.ext (by rw [hvVal]; dsimp; omega)⟩
              exact (show vEmb ⟨v.val - 1, by omega⟩ = v from
                Fin.ext (by rw [hvVal]; dsimp; omega)).symm ▸ hv
            · simp [h0, h1'] at h; omega
      rw [← Finset.card_map vEmb, hf, h1]
    have hmem_e (j : Fin es.length) : eEmb j ∈ S := by
      have hj := hc (2 + j.val)
      rw [count_colorList] at hj
      have hpos : 0 < (S.filter fun v => color (target k n es) v = 2 + j.val).card := by
        rw [hj]; split_ifs <;> omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      obtain ⟨hvS, hvj⟩ := Finset.mem_filter.mp hv
      rw [color_target] at hvj
      by_cases h0 : v.val = 0
      · simp [h0] at hvj; omega
      · by_cases h1 : v.val < 1 + n
        · simp [h0, h1] at hvj; omega
        · simp [h0, h1] at hvj; exact (show v = eEmb j from Fin.ext (by rw [heVal]; omega)) ▸ hvS
    refine ⟨s, hsc, ?_⟩
    have hit (x y : Fin n) (hxy : x.val < y.val) (ha : adjBits n bits x y = true) :
        x ∈ s ∨ y ∈ s := by
      have he : (x.val, y.val) ∈ es := (mem_edgesOfBits hl).mpr ⟨hxy, y.isLt, ha⟩
      obtain ⟨j, hj, hj'⟩ := List.mem_iff_getElem.mp he
      let ej : Fin (target k n es).1 := eEmb ⟨j, hj⟩
      have hej : ej.val = 1 + n + j := rfl
      have hne : (⟨ej, hmem_e ⟨j, hj⟩⟩ : S) ≠ ⟨root, hroot⟩ := by
        intro h
        have := congrArg (fun z : S => z.val.val) h
        dsimp [root] at this
        rw [hej] at this
        omega
      obtain ⟨p⟩ := hconn.preconnected ⟨ej, hmem_e ⟨j, hj⟩⟩ ⟨root, hroot⟩
      generalize ha' : (⟨ej, hmem_e ⟨j, hj⟩⟩ : S) = a at p
      generalize hb' : (⟨root, hroot⟩ : S) = b at p
      cases p with
      | nil => exact (hne (ha'.trans hb'.symm)).elim
      | @cons _ w _ hadj _ =>
        subst ha'
        rw [SimpleGraph.induce_adj] at hadj
        obtain ⟨-, hm | hm⟩ := (SimpleGraph.fromRel_adj _ _ _).mp hadj
        · rcases List.mem_append.mp hm with hs | hl'
          · have := mem_spokes.mp hs; rw [hej] at this; omega
          · have := link_bounds hb hl'; rw [hej] at this; omega
        · rcases List.mem_append.mp hm with hs | hl'
          · have := mem_spokes.mp hs; rw [hej] at this; omega
          · obtain ⟨i, _, hi, ha''⟩ := mem_links.mp hl'
            rw [hej] at hi
            have hij : i = j := by omega
            subst i
            rw [hj'] at ha''
            rcases ha'' with hw | hw
            · left
              exact Finset.mem_preimage.mpr
                ((show vEmb x = w.val from Fin.ext (by rw [hvVal, hw])).symm ▸ w.property)
            · right
              exact Finset.mem_preimage.mpr
                ((show vEmb y = w.val from Fin.ext (by rw [hvVal, hw])).symm ▸ w.property)
    intro x y ha
    rcases lt_or_gt_of_ne (fun h => ha.1 (Fin.ext h)) with h | h
    · exact hit x y h ha.2
    · exact (hit y x h (by rw [adjBits_comm]; exact ha.2)).symm

/-! ### Polynomial-time encoding of the target instance -/

open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (polyConst polyDecode polyEncode polyLengthLe polySize)
open Computability (encodeNat decodeNat)

-- Finite-state scan reading either the first (`second = false`) or second (`second = true`)
-- unary field of `encodeKG k n bits`, emitting `out` for each `true` bit in that field.
private def fieldStep (second : Bool) (out : List Bool) :
    Option Bool → Bool → Option Bool × List Bool
  | none, _ => (none, [])
  | some false, true => (some false, if second then [] else out)
  | some false, false => (if second then some true else none, [])
  | some true, true => (some true, out)
  | some true, false => (none, [])

private def fieldScan (second : Bool) (out : List Bool) : List Bool → List Bool :=
  scan (fieldStep second out) (fun _ => []) (some false)

private theorem fieldScan_encodeKG (second : Bool) (out : List Bool) (k n : ℕ) (bits : List Bool) :
    fieldScan second out (encodeKG k n bits) =
      (List.replicate (if second then n else k) out).flatten := by
  have done (r : List Bool) : scan (fieldStep second out) (fun _ => []) none r = [] := by
    induction r <;> simp [scan, fieldStep, *]
  have count (m : ℕ) (r : List Bool) :
      scan (fieldStep second out) (fun _ => []) (some true) (List.replicate m true ++ false :: r) =
        (List.replicate m out).flatten := by
    induction m with
    | zero => exact done r
    | succ m ih => simp [List.replicate_succ, scan, fieldStep, ih]
  induction k with
  | zero =>
    cases second
    · simp [fieldScan, encodeKG, scan, fieldStep, done]
    · simp [fieldScan, encodeKG, scan, fieldStep, count]
  | succ k ih =>
    cases second
    · simp only [fieldScan, encodeKG, List.replicate_succ, List.cons_append, scan, fieldStep,
        Bool.false_eq_true, ite_false, List.flatten_cons] at ih ⊢
      exact congrArg (out ++ ·) ih
    · simp only [fieldScan, encodeKG, List.replicate_succ, List.cons_append, scan, fieldStep,
        ite_true, List.nil_append] at ih ⊢
      exact ih

-- Padded frame-by-frame emitter: each step consumes one nonempty frame from `xs`, increments the
-- binary counter `i`, and appends `f p i` to `acc`. Because every consumed frame has length at
-- least `3` while `encodeNat (i + 1)` grows by at most `1`, `w = delimit i ++ xs` strictly shrinks
-- on every valid step, so recomputed linear-quadratic padding pays for the appended chunk without
-- increasing total state length.
private def packState (c d : ℕ) (w acc : List Bool) : List Bool :=
  delimit w ++ (delimit (List.replicate (w.length * (c * w.length + d)) false) ++ acc)

private def nextW (w : List Bool) : List Bool :=
  delimit (encodeNat (decodeNat (firstFrame w) + 1)) ++ afterFrame (afterFrame w)

private def loopStep (c d : ℕ) (g : List Bool → List Bool) (s : List Bool) : List Bool :=
  let w := firstFrame s
  if (afterFrame w).isEmpty then s
  else
    let nxt := packState c d (nextW w) (afterFrame (afterFrame s) ++ g w)
    if decide (nxt.length ≤ s.length) then nxt else s

private theorem polyLoopStep (c d : ℕ) {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime (loopStep c d g) := by
  have hid : IsPolyTime (fun s : List Bool => s) := polyDecode polyEncode
  have hnext : IsPolyTime nextW :=
    polyPack (polyEncodeAdd polyFirstFrame (polyConst [true])) (polyAfterFrame.comp polyAfterFrame)
  have hpad : IsPolyTime (fun w : List Bool =>
      List.replicate (w.length * (c * w.length + d)) false) := by
    convert polySize (Polynomial.X * (Polynomial.C c * Polynomial.X + Polynomial.C d))
      using 2 with w
    simp [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X]
  have hw := polyFirstFrame.comp hnext
  have hnxt : IsPolyTime (fun s =>
      packState c d (nextW (firstFrame s)) (afterFrame (afterFrame s) ++ g (firstFrame s))) :=
    polyPack hw (polyPack (hw.comp hpad)
      (polyAppend (polyAfterFrame.comp polyAfterFrame) (polyFirstFrame.comp hg)))
  exact polyIte ((polyFirstFrame.comp polyAfterFrame).comp polyIsEmpty) hid
    (polyIte ((polyPair hid hnxt).comp polyLengthLe) hnxt hid)

private def collect (f : List Bool → List Bool → List Bool) : List (List Bool) → ℕ → List Bool
  | [], _ => []
  | p :: ps, i => f p (encodeNat i) ++ collect f ps (i + 1)

private theorem run_loop (c d : ℕ) (f : List Bool → List Bool → List Bool)
    (hq : ∀ w : List Bool, (f (firstFrame (afterFrame w)) (firstFrame w)).length ≤ c * w.length + d)
    (ps : List (List Bool)) (hp : ∀ p ∈ ps, 1 ≤ p.length) (i : ℕ) (acc : List Bool) (t : ℕ)
    (ht : ps.length ≤ t) :
    let g := fun w : List Bool => f (firstFrame (afterFrame w)) (firstFrame w)
    let res := (loopStep c d g)^[t]
      (packState c d (delimit (encodeNat i) ++ (ps.map delimit).flatten) acc)
    firstFrame (firstFrame res) = encodeNat (i + ps.length) ∧
      afterFrame (afterFrame res) = acc ++ collect f ps i := by
  intro g
  have hdec (m : ℕ) : decodeNat (encodeNat m) = m := Option.some.inj (bitDecode_bitEncode m)
  induction ps generalizing i acc t with
  | nil =>
    have hfix : loopStep c d g (packState c d (delimit (encodeNat i) ++ []) acc) =
        packState c d (delimit (encodeNat i) ++ []) acc := by
      unfold loopStep
      dsimp only
      rw [show firstFrame (packState c d (delimit (encodeNat i) ++ []) acc) =
        delimit (encodeNat i) ++ [] from firstFrame_delimit _ _, afterFrame_delimit]
      rfl
    rw [List.map_nil, List.flatten_nil, Function.iterate_fixed hfix]
    simp only [packState, firstFrame_delimit, afterFrame_delimit, List.length_nil, Nat.add_zero,
      collect]
    simp
  | cons p ps ih =>
    cases t with
    | zero => simp at ht
    | succ t =>
      let w := delimit (encodeNat i) ++ (delimit p ++ (ps.map delimit).flatten)
      let w' := delimit (encodeNat (i + 1)) ++ (ps.map delimit).flatten
      have hp1 : 1 ≤ p.length := hp p List.mem_cons_self
      have hne : (afterFrame w).isEmpty = false := by
        rw [show afterFrame w = delimit p ++ (ps.map delimit).flatten from afterFrame_delimit _ _]
        cases p <;> simp [delimit]
      have hnw : nextW w = w' := by
        simp [nextW, w, w', hdec]
      have hgw : g w = f p (encodeNat i) := by
        simp [g, w]
      have hsize : (i + 1).size ≤ i.size + 1 := by
        rw [Nat.size_le, pow_succ]
        have := Nat.lt_size_self i
        have := Nat.one_le_two_pow (n := i.size)
        omega
      have hwlt : w'.length + 1 ≤ w.length := by
        simp only [w, w', List.length_append, length_delimit,
          MetaMathlibExt.BinaryNatEncoding.length_encodeNat]
        omega
      have hplen : (packState c d w' (acc ++ g w)).length ≤ (packState c d w acc).length := by
        have hlen (u r : List Bool) : (packState c d u r).length =
            2 * u.length + 1 + (2 * (u.length * (c * u.length + d)) + 1 + r.length) := by
          simp [packState]
        have hmul : w'.length * (c * w'.length + d) + (c * w.length + d) ≤
            w.length * (c * w.length + d) := by
          have h1 : c * w'.length + d ≤ c * w.length + d := by
            exact Nat.add_le_add_right (Nat.mul_le_mul_left c (by omega)) d
          have h2 : (w'.length + 1) * (c * w.length + d) ≤ w.length * (c * w.length + d) :=
            Nat.mul_le_mul_right _ hwlt
          have h3 : w'.length * (c * w'.length + d) ≤ w'.length * (c * w.length + d) :=
            Nat.mul_le_mul_left _ h1
          rw [Nat.add_mul, one_mul] at h2
          omega
        have hgb : (g w).length ≤ c * w.length + d := hq w
        have hga : (acc ++ g w).length = acc.length + (g w).length := List.length_append
        rw [hlen w' _, hlen w _, hga]
        omega
      have hstep : loopStep c d g (packState c d w acc) =
          packState c d w' (acc ++ f p (encodeNat i)) := by
        have h1 : firstFrame (packState c d w acc) = w := firstFrame_delimit _ _
        have h2 : afterFrame (afterFrame (packState c d w acc)) = acc := by
          simp [packState]
        unfold loopStep
        dsimp only
        rw [h1, hne, ite_eq_right Bool.false_ne_true, hnw, h2, ite_eq_left (decide_eq_true hplen),
          hgw]
      rw [List.map_cons, List.flatten_cons, Function.iterate_succ_apply, show
        packState c d (delimit (encodeNat i) ++ (delimit p ++ (ps.map delimit).flatten)) acc =
          packState c d w acc from rfl, hstep]
      have hrec := ih (fun x hx => hp x (List.mem_cons_of_mem p hx)) (i + 1)
        (acc ++ f p (encodeNat i)) t (by simpa using ht)
      simpa only [w', List.length_cons, collect, List.append_assoc,
        show i + 1 + ps.length = i + (ps.length + 1) by omega] using hrec

private def frameEmit (c d : ℕ) (g : List Bool → List Bool) (i₀ xs : List Bool) : List Bool :=
  let s₀ := packState c d (delimit i₀ ++ xs) []
  let res := (loopStep c d g)^[(bitEncode s₀).length + 1] s₀
  delimit (firstFrame (firstFrame res)) ++ afterFrame (afterFrame res)

private theorem polyFrameEmit (c d : ℕ) {g : List Bool → List Bool} (hg : IsPolyTime g)
    (i₀ : List Bool) : IsPolyTime (frameEmit c d g i₀) := by
  have hid : IsPolyTime (fun s : List Bool => s) := polyDecode polyEncode
  have hpad : IsPolyTime (fun w : List Bool =>
      List.replicate (w.length * (c * w.length + d)) false) := by
    convert polySize (Polynomial.X * (Polynomial.C c * Polynomial.X + Polynomial.C d))
      using 2 with w
    simp [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X]
  have hw := polyPack (polyConst i₀) hid
  have hinit : IsPolyTime (fun xs => packState c d (delimit i₀ ++ xs) []) :=
    polyPack hw (polyPack (hw.comp hpad) (polyConst []))
  have hit := (polyLoopStep c d hg).iterate 0 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold loopStep
    dsimp only
    split
    · omega
    · split
      · rename_i h
        rw [decide_eq_true_eq] at h
        omega
      · omega)
  exact (hinit.comp hit).comp
    (polyPack (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame))

private theorem frameEmit_eq (c d : ℕ) (f : List Bool → List Bool → List Bool)
    (hq : ∀ w : List Bool, (f (firstFrame (afterFrame w)) (firstFrame w)).length ≤ c * w.length + d)
    (i : ℕ) (ps : List (List Bool)) (hp : ∀ p ∈ ps, 1 ≤ p.length) :
    frameEmit c d (fun w => f (firstFrame (afterFrame w)) (firstFrame w)) (encodeNat i)
      (ps.map delimit).flatten = delimit (encodeNat (i + ps.length)) ++ collect f ps i := by
  have hplen : ∀ l : List (List Bool), l.length ≤ (l.map delimit).flatten.length := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih =>
      rw [List.map_cons, List.flatten_cons, List.length_append, length_delimit, List.length_cons]
      omega
  have hrun := run_loop c d f hq ps hp i []
    ((bitEncode (packState c d (delimit (encodeNat i) ++ (ps.map delimit).flatten) [])).length + 1)
    (by
      have := hplen ps
      simp only [length_bitEncode_bits, packState, List.length_append, length_delimit]
      omega)
  simpa only [frameEmit, List.nil_append] using congrArg₂ (fun a b => delimit a ++ b) hrun.1 hrun.2

/-! ### Instantiating the emitter for edges and edge colors -/

private def edgeChunk (p i : List Bool) : List Bool :=
  if (afterFrame p).isEmpty then delimit (delimit [] ++ i)
  else
    delimit (delimit (encodeNat (decodeNat (firstFrame p) + 1)) ++ i) ++
      delimit (delimit (encodeNat (decodeNat (afterFrame p) + 1)) ++ i)

private theorem polyEdgeChunk :
    IsPolyTime fun w : List Bool => edgeChunk (firstFrame (afterFrame w)) (firstFrame w) := by
  have hp := polyAfterFrame.comp polyFirstFrame
  have hi := polyFirstFrame
  have inc1 := polyEncodeAdd (hp.comp polyFirstFrame) (polyConst [true])
  have inc2 := polyEncodeAdd (hp.comp polyAfterFrame) (polyConst [true])
  exact polyIte ((hp.comp polyAfterFrame).comp polyIsEmpty)
    ((polyPack (polyConst []) hi).comp polyDelimit)
    (polyAppend ((polyPack inc1 hi).comp polyDelimit) ((polyPack inc2 hi).comp polyDelimit))

private theorem hqEdge (w : List Bool) :
    (edgeChunk (firstFrame (afterFrame w)) (firstFrame w)).length ≤ 2 * w.length + 22 := by
  have hinc (u : List Bool) : (encodeNat (decodeNat u + 1)).length ≤ u.length + 2 := by
    have h1 := Cslib.Complexity.FramedCNF.length_normalizeNat_le u
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      MetaMathlibExt.BinaryNatEncoding.length_encodeNat] at h1
    rw [MetaMathlibExt.BinaryNatEncoding.length_encodeNat]
    have h2 : (decodeNat u + 1).size ≤ (decodeNat u).size + 1 := by
      rw [Nat.size_le, pow_succ]
      have := Nat.lt_size_self (decodeNat u)
      have := Nat.one_le_two_pow (n := (decodeNat u).size)
      omega
    omega
  have hw := length_frames w
  have ha := length_frames (afterFrame w)
  have hp := length_frames (firstFrame (afterFrame w))
  have h1 := hinc (firstFrame (firstFrame (afterFrame w)))
  have h2 := hinc (afterFrame (firstFrame (afterFrame w)))
  unfold edgeChunk
  split <;> simp only [List.length_append, length_delimit, List.length_nil] <;> omega

private theorem collect_edges (n : ℕ) (es : List (ℕ × ℕ)) (h : ∀ e ∈ es, 0 < e.2) :
    collect edgeChunk (List.replicate n [false] ++ es.map bitEncode) 1 =
      bitEncode (spokes n ++ links (1 + n) es) := by
  have hdec (m : ℕ) : decodeNat (encodeNat m) = m := Option.some.inj (bitDecode_bitEncode m)
  have hlinks (i : ℕ) (ls : List (ℕ × ℕ)) (hl : ∀ e ∈ ls, 0 < e.2) :
      collect edgeChunk (ls.map bitEncode) i = bitEncode (links i ls) := by
    induction ls generalizing i with
    | nil => rfl
    | cons e ls ih =>
      have hne : (encodeNat e.2).isEmpty = false := by
        have hpos := hl e List.mem_cons_self
        have he0 : encodeNat e.2 ≠ [] := by
          intro hz
          have := congrArg decodeNat hz
          rw [hdec] at this
          have h0 : decodeNat [] = 0 := rfl
          omega
        exact List.isEmpty_eq_false_iff.mpr he0
      have hchunk : edgeChunk (bitEncode e) (encodeNat i) =
          delimit (bitEncode (e.1 + 1, i)) ++ delimit (bitEncode (e.2 + 1, i)) := by
        change edgeChunk (delimit (encodeNat e.1) ++ encodeNat e.2) (encodeNat i) = _
        simp only [edgeChunk, firstFrame_delimit, afterFrame_delimit, hne, Bool.false_eq_true,
          ite_false, hdec]
        rfl
      rw [List.map_cons, collect, hchunk, ih (i + 1) (fun a ha => hl a (List.mem_cons_of_mem _ ha)),
        links, bitEncode_cons, bitEncode_cons, List.append_assoc]
  have hspokes (i m : ℕ) (ls : List (ℕ × ℕ)) (hl : ∀ e ∈ ls, 0 < e.2) :
      collect edgeChunk (List.replicate m [false] ++ ls.map bitEncode) i =
        bitEncode ((List.range' i m).map (0, ·) ++ links (i + m) ls) := by
    induction m generalizing i with
    | zero => simpa using hlinks i ls hl
    | succ m ih =>
      have hc : edgeChunk [false] (encodeNat i) = delimit (bitEncode (0, i)) := rfl
      rw [List.replicate_succ, List.cons_append, collect, hc, ih (i + 1),
        List.range'_succ, List.map_cons, List.cons_append, bitEncode_cons,
        show i + 1 + m = i + (m + 1) by omega]
  exact hspokes 1 n es h

private theorem collect_range (i m : ℕ) (ps : List (List Bool)) (hm : ps.length = m) :
    collect (fun _ c => delimit c) ps i = bitEncode (List.range' i m) := by
  induction ps generalizing i m with
  | nil =>
    cases hm
    rfl
  | cons p ps ih =>
    cases hm
    rw [collect, List.length_cons, List.range'_succ, bitEncode_cons]
    exact congrArg (delimit (encodeNat i) ++ ·) (ih (i + 1) ps.length rfl)

private def convertGraph (x : List Bool) : List Bool :=
  let d := cliqueToDensest x
  let es := firstFrame (afterFrame d)
  let g := frameEmit 2 22 (fun w => edgeChunk (firstFrame (afterFrame w)) (firstFrame w))
    (encodeNat 1) (fieldScan true [true, false, false] x ++ es)
  let r := frameEmit 1 1 (fun w => delimit (firstFrame w)) (encodeNat 2) es
  if d.isEmpty then []
  else
    delimit (firstFrame g) ++
      (delimit (afterFrame g) ++
        (delimit (false :: (fieldScan true [true, true, false] x ++ afterFrame r)) ++
          (false :: (fieldScan false [true, true, false] x ++ afterFrame r))))

private theorem polyConvertGraph : IsPolyTime convertGraph := by
  have hd := Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction.isPolyTime_cliqueToDensest
  have hes := (hd.comp polyAfterFrame).comp polyFirstFrame
  have hmk : IsPolyTime (fieldScan true [true, false, false]) := polyScan _ _ _
  have h1N : IsPolyTime (fieldScan true [true, true, false]) := polyScan _ _ _
  have h1K : IsPolyTime (fieldScan false [true, true, false]) := polyScan _ _ _
  have hg := (polyAppend hmk hes).comp (polyFrameEmit 2 22 polyEdgeChunk (encodeNat 1))
  have hr := hes.comp (polyFrameEmit 1 1 (polyFirstFrame.comp polyDelimit) (encodeNat 2))
  have hcol := polyAppend (polyConst [false]) (polyAppend h1N (hr.comp polyAfterFrame))
  have hmot := polyAppend (polyConst [false]) (polyAppend h1K (hr.comp polyAfterFrame))
  convert polyIte (hd.comp polyIsEmpty) (polyConst [])
    (polyPack (hg.comp polyFirstFrame) (polyPack (hg.comp polyAfterFrame) (polyPack hcol hmot)))
    using 1
  funext x
  simp only [convertGraph, Function.comp_apply, Function.comp_def, List.singleton_append]

private theorem convert_valid (k n : ℕ) (bits : List Bool) (hl : bits.length = (pairs n).length) :
    convertGraph (encodeKG k n bits) = bitEncode (target k n (edgesOfBits n bits)) := by
  let es := edgesOfBits n bits
  let tailBits := delimit (bitEncode es) ++ (delimit (encodeNat k) ++ encodeNat (k.choose 2))
  have hd : cliqueToDensest (encodeKG k n bits) = delimit (encodeNat n) ++ tailBits := by
    rw [cliqueToDensest, decodeKG_encodeKG]
    simp only [hl, ite_true]
    rfl
  have hne : (delimit (encodeNat n) ++ tailBits).isEmpty = false := by cases encodeNat n <;> rfl
  have hpos : ∀ e ∈ es, 0 < e.2 := fun e he => by
    obtain ⟨h1, -, -⟩ := (mem_edgesOfBits hl).mp he
    omega
  have hp_es : ∀ p ∈ es.map bitEncode, 1 ≤ p.length := by
    intro p hp
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hp
    change 1 ≤ (delimit (encodeNat e.1) ++ encodeNat e.2).length
    simp only [List.length_append, length_delimit]
    omega
  have hp_all : ∀ p ∈ List.replicate n [false] ++ es.map bitEncode, 1 ≤ p.length := by
    intro p hp
    rcases List.mem_append.mp hp with hm | hm
    · rw [(List.mem_replicate.mp hm).2]; simp
    · exact hp_es p hm
  have hmk : fieldScan true [true, false, false] (encodeKG k n bits) =
      ((List.replicate n [false]).map delimit).flatten := by
    rw [fieldScan_encodeKG]
    simp [delimit]
  have hrep (a : ℕ) : (List.replicate a [true, true, false]).flatten =
      bitEncode (List.replicate a (1 : ℕ)) := by
    induction a with
    | zero => rfl
    | succ a ih =>
      rw [List.replicate_succ, List.flatten_cons, ih, List.replicate_succ, bitEncode_cons]
      rfl
  have hcol (a : ℕ) :
      false :: ((List.replicate a [true, true, false]).flatten ++
        bitEncode (List.range' 2 es.length)) = bitEncode (colorList a es.length) := by
    rw [hrep, colorList, bitEncode_cons]
    simp only [bitEncode_eq_flatMap, List.flatMap_append]
    rfl
  have he_flat : bitEncode es = ((es.map bitEncode).map delimit).flatten := rfl
  have hg : frameEmit 2 22 (fun w => edgeChunk (firstFrame (afterFrame w)) (firstFrame w))
      (encodeNat 1) (fieldScan true [true, false, false] (encodeKG k n bits) ++ bitEncode es) =
      delimit (encodeNat (1 + n + es.length)) ++ bitEncode (spokes n ++ links (1 + n) es) := by
    rw [hmk, he_flat, ← List.flatten_append, ← List.map_append,
      frameEmit_eq 2 22 edgeChunk hqEdge 1 _ hp_all, collect_edges n es hpos]
    simp [Nat.add_assoc]
  have hr : frameEmit 1 1 (fun w => delimit (firstFrame w)) (encodeNat 2) (bitEncode es) =
      delimit (encodeNat (2 + es.length)) ++ bitEncode (List.range' 2 es.length) := by
    have hqRange (w : List Bool) : (delimit (firstFrame w)).length ≤ 1 * w.length + 1 := by
      have := length_frames w
      rw [length_delimit]
      omega
    rw [he_flat, frameEmit_eq 1 1 (fun _ c => delimit c) hqRange 2 _ hp_es,
      collect_range 2 es.length _ (List.length_map _)]
    simp
  unfold convertGraph
  dsimp only
  rw [hd, hne, ite_eq_right Bool.false_ne_true]
  simp only [tailBits, firstFrame_delimit, afterFrame_delimit]
  rw [hg, hr]
  simp only [firstFrame_delimit, afterFrame_delimit, fieldScan_encodeKG, ite_true,
    Bool.false_eq_true, ite_false, hcol]
  rfl

private theorem convert_correct (x : List Bool) :
    vertexCoverDec x = graphMotifDec (convertGraph x) := by
  have hfalse : graphMotifDec [] = false := rfl
  have reject (hd : cliqueToDensest x = []) : graphMotifDec (convertGraph x) = false := by
    rw [convertGraph, hd]; exact hfalse
  cases hx : decodeKG x with
  | none =>
    rw [reject (by rw [cliqueToDensest, hx])]
    exact kgDec_of_decodeKG_eq_none hx
  | some v =>
    obtain ⟨k, n, bits⟩ := v
    rw [decodeKG_eq_some_iff] at hx
    subst x
    by_cases hl : bits.length = (pairs n).length
    · rw [convert_valid k n bits hl]
      apply Bool.eq_iff_iff.mpr
      rw [vertexCoverDec, kgDec_encodeKG_eq_true, and_iff_right hl]
      simp only [graphMotifDec, bitDecode_bitEncode, decide_eq_true_eq]
      have hb : ∀ e ∈ edgesOfBits n bits, e.1 < e.2 ∧ e.2 < n := fun e he => by
        obtain ⟨h1, h2, -⟩ := (mem_edgesOfBits hl).mp he
        exact ⟨h1, h2⟩
      rw [and_iff_right (wellFormed_target hb)]
      exact cover_iff hl
    · rw [reject (by simp only [cliqueToDensest, decodeKG_encodeKG, hl, ite_false])]
      rw [vertexCoverDec, Bool.eq_false_iff, ne_eq, kgDec_encodeKG_eq_true]
      exact fun h => hl h.1

/-- **SAT reduces to GRAPH MOTIF.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Fellows, Fertin, Hermelin and Vialette (2011); Lacroix,
Fernandes and Sagot (2006). -/
public theorem satDec_polyManyOneRed_graphMotif :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec graphMotifDec :=
  ((satDec_polyManyOneRed_cliqueDec.trans cliqueDec_polyManyOneRed_indSetDec).trans
    indSetDec_polyManyOneRed_vertexCoverDec).trans
    ⟨convertGraph, polyConvertGraph, convert_correct⟩

end MetaMathlibExt.Complexity.NPComplete.GraphMotif
