/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesLineGraphsDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ThreeColorabilityLineGraphsMemNP
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Data.List.Enum

/-!
# SAT reduces to PARTITION INTO CLIQUES for line graphs

The reduction preserves the decision on all bit strings, including malformed encodings.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesLineGraphs

open PartitionIntoCliques (PartitionIntoCliquesInstance Graph PartitionIntoCliquesFeasible)
open ThreeColorabilityLineGraphs (Same Meet to_lineGraph)
open BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open Cslib.Complexity.PolynomialEncoding

/-! ### The line graph of a subdivided graph -/

private abbrev Edge := ℕ × ℕ
-- (0, v) is the old vertex v; (1, i) and (2, i) are the new vertices on the path replacing edge i.
private abbrev Vertex := ℕ × ℕ
private abbrev RootEdge := Vertex × Vertex
-- The vertex count, the edges, the cover size and an unused number.
private abbrev Input := ℕ × List Edge × ℕ × ℕ

-- The middle edge of the path, then its two ends.
private def path (p : Edge × ℕ) : List RootEdge :=
  [((1, p.2), (2, p.2)), ((1, p.2), (0, p.1.1)), ((2, p.2), (0, p.1.2))]

private def root (es : List Edge) : List RootEdge := es.zipIdx.flatMap path

-- Distinct edges are adjacent in the line graph when they share an endpoint.
private def touch (a b : RootEdge) : Bool :=
  (decide (a.1 = b.1) || decide (a.1 = b.2)) || (decide (a.2 = b.1) || decide (a.2 = b.2))

private def emit (a b : RootEdge × ℕ) : List Edge :=
  if decide (a.2 < b.2) && touch a.1 b.1 then [(a.2, b.2)] else []

-- The line graph of a list of edges, with the positions in the list as vertices.
private def lineEdges (xs : List RootEdge) : List Edge :=
  xs.zipIdx.flatMap fun a => xs.zipIdx.flatMap (emit a)

private def target (es : List Edge) (k : ℕ) : PartitionIntoCliquesInstance :=
  ((root es).length, lineEdges (root es), es.length + k)

private def Covers (es : List Edge) (k : ℕ) : Prop :=
  ∃ s : Finset ℕ, s.card ≤ k ∧ ∀ e ∈ es, e.1 ∈ s ∨ e.2 ∈ s

private theorem indexed_nodup {α β : Type} (xs : List α) (f : α × ℕ → List β)
    (key : β → ℕ) (hn : ∀ a, (f a).Nodup) (hk : ∀ a, ∀ b ∈ f a, key b = a.2) :
    (xs.zipIdx.flatMap f).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun a _ => hn a, ?_⟩
  have h : xs.zipIdx.Pairwise (fun a b => a.2 ≠ b.2) :=
    List.pairwise_map.mp (List.nodup_zipIdx_map_snd xs)
  apply h.imp
  intro a b hab x hx hy
  exact hab ((hk a x hx).symm.trans (hk b x hy))

private theorem root_nodup (es : List Edge) : (root es).Nodup := by
  refine indexed_nodup es path (fun e => e.1.2) (fun a => by simp [path]) fun a b hb => ?_
  simp only [path, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;> rfl

private theorem mem_root {es : List Edge} {e : RootEdge} : e ∈ root es ↔
    ∃ i : Fin es.length, e = ((1, i.val), (2, i.val)) ∨ e = ((1, i.val), (0, (es.get i).1)) ∨
      e = ((2, i.val), (0, (es.get i).2)) := by
  simp only [root, List.mem_flatMap, List.exists_mem_zipIdx', path, List.mem_cons,
    List.not_mem_nil, or_false, Fin.exists_iff, List.get_eq_getElem]

private theorem touch_iff {a b : RootEdge} : touch a b = true ↔ Meet a b := by
  simp [touch, Meet, or_assoc]

private theorem mem_emit {a b : RootEdge × ℕ} {e : Edge} :
    e ∈ emit a b ↔ (a.2 < b.2 ∧ Meet a.1 b.1) ∧ e = (a.2, b.2) := by
  simp [emit, touch_iff]

private theorem mem_lineEdges {xs : List RootEdge} {e : Edge} : e ∈ lineEdges xs ↔
    ∃ i j : Fin xs.length, (i.val < j.val ∧ Meet (xs.get i) (xs.get j)) ∧
      e = (i.val, j.val) := by
  simp only [lineEdges, List.mem_flatMap, List.exists_mem_zipIdx', mem_emit, Fin.exists_iff,
    List.get_eq_getElem]

private theorem lineEdges_simple (xs : List RootEdge) :
    (lineEdges xs).Nodup ∧ ∀ e ∈ lineEdges xs, e.1 < xs.length ∧ e.2 < xs.length ∧
      e.1 ≠ e.2 ∧ (e.2, e.1) ∉ lineEdges xs := by
  constructor
  · apply indexed_nodup xs _ Prod.fst
    · intro a
      apply indexed_nodup xs _ Prod.snd
      · intro b; unfold emit; split <;> simp
      · intro b e he; rw [(mem_emit.mp he).2]
    · intro a e he
      obtain ⟨b, -, hb⟩ := List.mem_flatMap.mp he
      rw [(mem_emit.mp hb).2]
  · intro e he
    obtain ⟨i, j, ⟨h, -⟩, rfl⟩ := mem_lineEdges.mp he
    refine ⟨i.isLt, j.isLt, h.ne, ?_⟩
    intro hr
    obtain ⟨u, v, ⟨huv, -⟩, he⟩ := mem_lineEdges.mp hr
    simp only [Prod.mk.injEq] at he
    omega

private theorem target_adj {es : List Edge} {k : ℕ} (u v : Fin (root es).length) (h : u ≠ v) :
    (Graph (target es k)).Adj u v ↔ Meet ((root es).get u) ((root es).get v) := by
  have symm {a b : RootEdge} : Meet a b → Meet b a := by unfold Meet; tauto
  change (edgeGraph _ (lineEdges (root es))).Adj u v ↔ _
  rw [edgeGraph, SimpleGraph.fromRel_adj, and_iff_right h, mem_lineEdges, mem_lineEdges]
  simp only [Prod.mk.injEq, ← Fin.ext_iff]
  constructor
  · rintro (⟨i, j, ⟨-, hm⟩, rfl, rfl⟩ | ⟨i, j, ⟨-, hm⟩, rfl, rfl⟩)
    · exact hm
    · exact symm hm
  · intro hm
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with ht | ht
    · exact Or.inl ⟨u, v, ⟨ht, hm⟩, rfl, rfl⟩
    · exact Or.inr ⟨v, u, ⟨ht, symm hm⟩, rfl, rfl⟩

private theorem target_isLineGraph (es : List Edge) (k : ℕ) :
    MetaMathlibExt.SimpleGraph.IsLineGraph (Graph (target es k)) := by
  refine to_lineGraph (p := (root es).get)
    ⟨fun v => ?_, fun u v h => ⟨?_, (target_adj u v h).symm⟩⟩
  · obtain ⟨i, hi⟩ := mem_root.mp ((root es).get_mem v)
    rcases hi with hi | hi | hi <;> rw [hi] <;> simp
  · have hn := (List.nodup_iff_injective_get.mp (root_nodup es)).ne h
    obtain ⟨i, hi⟩ := mem_root.mp ((root es).get_mem u)
    obtain ⟨j, hj⟩ := mem_root.mp ((root es).get_mem v)
    rcases hi with hi | hi | hi <;> rcases hj with hj | hj | hj <;>
      rw [hi, hj] at hn ⊢ <;> simp [Same] at hn ⊢ <;> grind

/-! ### Clique partitions and vertex covers -/

-- An end at a vertex of the cover gets the color of that vertex, any other edge that of its path.
private def paint (s : Finset ℕ) (e : RootEdge) : ℕ × ℕ :=
  if e.2.1 = 0 ∧ e.2.2 ∈ s then (1, e.2.2) else (0, e.1.2)

private theorem meet_of_paint {es : List Edge} {s : Finset ℕ}
    (hc : ∀ e ∈ es, e.1 ∈ s ∨ e.2 ∈ s) {a b : RootEdge} (ha : a ∈ root es) (hb : b ∈ root es)
    (h : paint s a = paint s b) : Meet a b := by
  obtain ⟨i, hi⟩ := mem_root.mp ha
  obtain ⟨j, hj⟩ := mem_root.mp hb
  have hcover := hc (es.get i) (es.get_mem i)
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    simp [paint, Meet] at h ⊢ <;> grind [Fin.ext_iff]

private theorem feasible_of_covers {es : List Edge} {k : ℕ} (hc : Covers es k) :
    PartitionIntoCliquesFeasible (target es k) := by
  obtain ⟨s, hs, hc⟩ := hc
  let pool := ((Finset.range es.length).image (Prod.mk 0)) ∪ s.image (Prod.mk 1)
  have hp {a : RootEdge} (ha : a ∈ root es) : paint s a ∈ pool := by
    apply Finset.mem_union.mpr
    unfold paint
    split
    · rename_i h
      exact Or.inr (Finset.mem_image_of_mem _ h.2)
    · left
      apply Finset.mem_image_of_mem
      obtain ⟨i, hi⟩ := mem_root.mp ha
      rcases hi with rfl | rfl | rfl <;> exact Finset.mem_range.mpr i.isLt
  let color (v : Fin (root es).length) : ↥pool := ⟨_, hp ((root es).get_mem v)⟩
  refine ⟨pool.card, ?_, fun v => pool.equivFin (color v), ?_⟩
  · exact (Finset.card_union_le _ _).trans (Nat.add_le_add
      (Finset.card_image_le.trans (Finset.card_range _).le) (Finset.card_image_le.trans hs))
  · intro j u hu v hv hne
    apply (target_adj u v hne).mpr
    apply meet_of_paint hc ((root es).get_mem u) ((root es).get_mem v)
    change pool.equivFin (color u) = j at hu
    change pool.equivFin (color v) = j at hv
    exact congrArg Subtype.val (pool.equivFin.injective (hu.trans hv.symm))

private theorem covers_of_feasible {es : List Edge} {k : ℕ} (hne : ∀ e ∈ es, e.1 ≠ e.2)
    (hf : PartitionIntoCliquesFeasible (target es k)) : Covers es k := by
  classical
  obtain ⟨b, hb, c, hc⟩ := hf
  change b ≤ es.length + k at hb
  let r := (root es).get
  have same {u v : Fin (root es).length} (h : c u = c v) : Meet (r u) (r v) := by
    by_cases e : u = v
    · exact e ▸ Or.inl rfl
    · exact (target_adj (k := k) u v e).mp (hc (c v) h rfl e)
  choose mid hm using fun i : Fin es.length => List.mem_iff_get.mp
    ((mem_root (es := es) (e := ((1, i.val), (2, i.val)))).mpr ⟨i, Or.inl rfl⟩)
  let used := Finset.univ.image (fun i => c (mid i))
  have inj : Function.Injective (fun i => c (mid i)) := by
    intro i j h
    have hl := same h
    unfold r at hl
    rw [hm, hm] at hl
    simpa [Meet, Fin.ext_iff] using hl
  have hsize : used.card = es.length := by
    simp only [used, Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]
  -- Each remaining color is confined to ends at a single old vertex.
  let label (j : Fin b) := if h : ∃ v, c v = j then (r h.choose).2.2 else 0
  let rest := Finset.univ \ used
  have isEnd {v : Fin (root es).length} (hv : c v ∉ used) : ∃ i : Fin es.length,
      r v = ((1, i.val), (0, (es.get i).1)) ∨ r v = ((2, i.val), (0, (es.get i).2)) := by
    obtain ⟨i, hi | hi⟩ := mem_root.mp ((root es).get_mem v)
    · have he := List.nodup_iff_injective_get.mp (root_nodup es) (hi.trans (hm i).symm)
      subst v
      exact (hv (Finset.mem_image_of_mem _ (Finset.mem_univ i))).elim
    · exact ⟨i, hi⟩
  have take {v : Fin (root es).length} (hv : c v ∉ used) : (r v).2.2 ∈ rest.image label := by
    have hex : ∃ u, c u = c v := ⟨v, rfl⟩
    refine Finset.mem_image.mpr ⟨c v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩, ?_⟩
    unfold label
    rw [dite_eq_left hex]
    have hl := same hex.choose_spec
    obtain ⟨i, hi⟩ := isEnd (hex.choose_spec.symm ▸ hv)
    obtain ⟨j, hj⟩ := isEnd hv
    rcases hi with hi | hi <;> rcases hj with hj | hj <;> rw [hi, hj] at hl ⊢ <;>
      simp [Meet] at hl ⊢ <;> grind [Fin.ext_iff]
  refine ⟨rest.image label, Finset.card_image_le.trans ?_, ?_⟩
  · unfold rest
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hsize, Finset.card_univ,
      Fintype.card_fin]
    omega
  · intro e he
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
    obtain ⟨u, hu⟩ := List.mem_iff_get.mp ((mem_root (es := es)
      (e := ((1, i.val), (0, (es.get i).1)))).mpr ⟨i, Or.inr (Or.inl rfl)⟩)
    obtain ⟨v, hv⟩ := List.mem_iff_get.mp ((mem_root (es := es)
      (e := ((2, i.val), (0, (es.get i).2)))).mpr ⟨i, Or.inr (Or.inr rfl)⟩)
    by_cases h : c u ∈ used
    · right
      suffices c v ∉ used by simpa only [r, hv] using take this
      intro h'
      obtain ⟨a, -, ha⟩ := Finset.mem_image.mp h
      obtain ⟨d, -, hd⟩ := Finset.mem_image.mp h'
      have h₁ := same ha
      have h₂ := same hd
      unfold r at h₁ h₂
      rw [hm, hu] at h₁
      rw [hm, hv] at h₂
      have ad : a = d := by apply Fin.ext; simp [Meet] at h₁ h₂; omega
      subst d
      have hl := same (ha.symm.trans hd)
      unfold r at hl
      rw [hu, hv] at hl
      exact hne _ he (by simpa [Meet] using hl)
    · left; simpa only [r, hu] using take h

private theorem target_iff {es : List Edge} {k : ℕ} (hm : 0 < es.length) (hk : k ≤ es.length)
    (hne : ∀ e ∈ es, e.1 ≠ e.2) :
    partitionIntoCliquesLineGraphsDec (bitEncode (target es k)) = true ↔ Covers es k := by
  have hlen : (root es).length = 3 * es.length := by
    simp [root, List.length_flatMap, path, List.map_const', Nat.mul_comm]
  have hw : WellFormed (target es k) :=
    ⟨⟨lineEdges_simple _, by change 0 < es.length + k; omega,
      by change es.length + k ≤ (root es).length; omega⟩, target_isLineGraph es k⟩
  simp only [partitionIntoCliquesLineGraphsDec, bitDecode_bitEncode, decide_eq_true_eq,
    and_iff_right hw]
  exact ⟨covers_of_feasible hne, feasible_of_covers⟩

/-! ### Converting the parsed VERTEX COVER instance -/

-- Labels that are not vertices are harmless: drop them, then pad the cover to k vertices.
private theorem exact_cover_iff {n k : ℕ} {bits : List Bool} (hb : bits.length = (pairs n).length) :
    (∃ s : Finset (Fin n), s.card = k ∧ (toGraph n bits).IsVertexCover (s : Set (Fin n))) ↔
      k ≤ n ∧ Covers (edgesOfBits n bits) k := by
  have trace (s : Finset ℕ) : (toGraph n bits).IsVertexCover (Fin.val ⁻¹' (s : Set ℕ)) ↔
      ∀ e ∈ edgesOfBits n bits, e.1 ∈ s ∨ e.2 ∈ s := by
    constructor
    · intro h e he
      obtain ⟨lt, hn⟩ := edge_increasing he
      exact h (v := ⟨e.1, lt.trans hn⟩) (w := ⟨e.2, hn⟩)
        ⟨Fin.ne_of_val_ne lt.ne, (mem_edges hb lt hn).mp he⟩
    · intro h u v huv
      wlog lt : u < v generalizing u v
      · exact (this huv.symm ((not_lt.mp lt).lt_of_ne huv.ne')).symm
      · exact h _ ((mem_edges hb lt v.isLt).mpr huv.2)
  constructor
  · rintro ⟨s, rfl, hs⟩
    exact ⟨by simpa using s.card_le_univ, s.map Fin.valEmbedding, (s.card_map _).le,
      (trace _).mp (by simpa [Set.preimage_image_eq _ Fin.val_injective] using hs)⟩
  · rintro ⟨hk, s, hs, hc⟩
    have small : (Fin.val ⁻¹' (s : Set ℕ) : Set (Fin n)).encard ≤ k := by
      rw [← Fin.val_injective.encard_image]
      refine (Set.encard_le_encard (Set.image_preimage_subset _ _)).trans ?_
      simpa using hs
    obtain ⟨t, ht, hc⟩ := SimpleGraph.exists_of_le_vertexCoverNum k
      (((trace s).mpr hc).vertexCoverNum_le.trans small) (by simpa using hk)
    lift t to Finset (Fin n) using t.toFinite
    exact ⟨t, by simpa using ht, hc⟩

-- A single edge has a cover with one vertex, but none without vertices.
private def answer (b : Bool) : PartitionIntoCliquesInstance := target [(0, 1)] b.toNat

private theorem answer_eq (b : Bool) :
    partitionIntoCliquesLineGraphsDec (bitEncode (answer b)) = b := by
  rw [Bool.eq_iff_iff, answer, target_iff (by decide) (by cases b <;> decide) (by simp)]
  cases b
  · simp [Covers]
  · exact iff_of_true ⟨{0}, by simp⟩ rfl

-- No cover has k > n vertices. If k ≤ n is at least the number of edges, one endpoint of each edge
-- gives a cover. So the answer outside the range of the gadget is whether k ≤ n.
private def convert : Input → PartitionIntoCliquesInstance
  | (n, es, k, _) => if decide (k ≤ n) && decide (k < es.length) then target es k
    else answer (decide (k ≤ n))

private theorem convert_iff {n k t : ℕ} {es : List Edge} (hne : ∀ e ∈ es, e.1 ≠ e.2) :
    partitionIntoCliquesLineGraphsDec (bitEncode (convert (n, es, k, t))) = true ↔
      k ≤ n ∧ Covers es k := by
  simp only [convert, Bool.and_eq_true, decide_eq_true_eq]
  split_ifs with h
  · rw [and_iff_right h.1]
    exact target_iff (Nat.zero_lt_of_lt h.2) h.2.le hne
  · rw [answer_eq, decide_eq_true_eq]
    refine ⟨fun hk => ⟨hk, (es.map Prod.fst).toFinset, ?_, fun e he => ?_⟩, And.left⟩
    · exact (List.toFinset_card_le _).trans (by simpa using fun hm => h ⟨hk, hm⟩)
    · exact Or.inl (List.mem_toFinset.mpr (List.mem_map_of_mem he))

-- The parser cliqueToDensest writes an encoded Input, or the empty string on a malformed encoding.
private def reduce (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (cliqueToDensest x)).elim (answer false) convert)

private theorem reduce_correct (x : List Bool) :
    vertexCoverDec x = partitionIntoCliquesLineGraphsDec (reduce x) := by
  have empty : bitDecode (α := Input) [] = none := rfl
  unfold reduce cliqueToDensest
  cases hx : decodeKG x with
  | none => exact (kgDec_of_decodeKG_eq_none hx).trans (answer_eq false).symm
  | some p =>
    obtain ⟨k, n, bits⟩ := p
    obtain rfl := decodeKG_eq_some_iff.mp hx
    rw [Bool.eq_iff_iff, vertexCoverDec, kgDec_encodeKG_eq_true]
    by_cases h : bits.length = (pairs n).length
    · simp only [h, ↓reduceIte, true_and, bitDecode_bitEncode, Option.elim_some]
      rw [exact_cover_iff h, convert_iff fun _ he => (edge_increasing he).1.ne]
    · simp [h, empty, answer_eq]

/-! ### Polynomial time -/

private theorem polyRoot : PolyRaw root := by
  have tag (c : ℕ) {f : Edge × ℕ → ℕ} (hf : PolyRaw f) : PolyRaw (fun p => (c, f p)) :=
    (PolyRaw.const c).pair hf
  have left := tag 1 PolyRaw.snd
  have right := tag 2 PolyRaw.snd
  have step : PolyRaw path := (left.pair right).cons
    ((left.pair (tag 0 (PolyRaw.fst.comp .fst))).cons
      (right.pair (tag 0 (PolyRaw.fst.comp .snd))).singleton)
  exact PolyRaw.listFlatMapIdx (h := fun es : List Edge => es) (f := fun _ => path)
    PolyRaw.id (PolyRaw.snd.comp step)

private theorem polyTouch : PolyRaw (fun p : RootEdge × RootEdge => touch p.1 p.2) := by
  have same {f g : RootEdge × RootEdge → Vertex} (hf : PolyRaw f) (hg : PolyRaw g) :
      PolyRaw (fun p => decide (f p = g p)) :=
    (PolyRaw.boolOp Bool.and (((hf.comp .fst).pair (hg.comp .fst)).comp .natEq)
      (((hf.comp .snd).pair (hg.comp .snd)).comp .natEq)).congr fun p => by simp [Prod.ext_iff]
  have a₁ := (PolyRaw.fst (α := RootEdge) (β := RootEdge)).comp .fst
  have a₂ := (PolyRaw.fst (α := RootEdge) (β := RootEdge)).comp .snd
  have b₁ := (PolyRaw.snd (α := RootEdge) (β := RootEdge)).comp .fst
  have b₂ := (PolyRaw.snd (α := RootEdge) (β := RootEdge)).comp .snd
  exact (PolyRaw.boolOp Bool.or (same a₁ b₁) (same a₁ b₂)).boolOp Bool.or
    ((same a₂ b₁).boolOp Bool.or (same a₂ b₂))

private theorem polyLineEdges : PolyRaw lineEdges := by
  have h : PolyRaw (fun p : (RootEdge × ℕ) × (RootEdge × ℕ) => emit p.1 p.2) := by
    have ij : PolyRaw (fun p : (RootEdge × ℕ) × (RootEdge × ℕ) => (p.1.2, p.2.2)) :=
      (PolyRaw.fst.comp PolyRaw.snd).pair (PolyRaw.snd.comp PolyRaw.snd)
    have ab : PolyRaw (fun p : (RootEdge × ℕ) × (RootEdge × ℕ) => (p.1.1, p.2.1)) :=
      (PolyRaw.fst.comp PolyRaw.fst).pair (PolyRaw.snd.comp PolyRaw.fst)
    exact PolyRaw.ite (PolyRaw.boolOp Bool.and (ij.comp PolyRaw.natLt) (ab.comp polyTouch))
      ij.singleton PolyRaw.nil
  apply PolyRaw.listFlatMapIdx (h := fun xs : List RootEdge => xs)
    (f := fun xs a => xs.zipIdx.flatMap (emit a)) PolyRaw.id
  exact PolyRaw.listFlatMapIdx (h := fun p : List RootEdge × (RootEdge × ℕ) => p.1)
    (f := fun p => emit p.2) PolyRaw.fst
    (((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd).comp h)

private theorem polyConvert : PolyRaw convert := by
  have es : PolyRaw (fun p : Input => p.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have k : PolyRaw (fun p : Input => p.2.2.1) := (PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.fst
  have m := es.comp PolyRaw.length
  have r := es.comp polyRoot
  have small : PolyRaw (fun p : Input => decide (p.2.2.1 ≤ p.1)) :=
    (k.pair PolyRaw.fst).comp BinaryNatArith.natLe_raw
  have bound : PolyRaw (fun p : Input => p.2.1.length + p.2.2.1) :=
    (m.pair k).comp BinaryNatArith.natAdd_raw
  have fixed : PolyRaw answer := (PolyRaw.id.ite (.const (answer true))
    (.const (answer false))).congr fun b => by cases b <;> rfl
  exact (small.boolOp Bool.and ((k.pair m).comp .natLt)).ite
    ((r.comp .length).pair ((r.comp polyLineEdges).pair bound)) (small.comp fixed)

private theorem polyReduce : IsPolyTime reduce := by
  refine (isPolyTime_cliqueToDensest.comp (PolyRaw.decodeElim ?_ ?_ polyConvert _)).comp
    KeyTheorems.PHCollapse.polyEncode
  · apply_rules [polyCanonical_prod, polyCanonical_list, polyCanonical_nat]
  · apply_rules [FrameLoop.polyDecodable_prod, FrameLoop.polyDecodable_list,
      FrameLoop.polyDecodable_nat]

/-- **SAT reduces to PARTITION INTO CLIQUES for line graphs.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT15], comment; Johnson,
NP-completeness column (1985), Table 1; Munaro (2017). -/
public theorem satDec_polyManyOneRed_partitionIntoCliquesLineGraphs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec partitionIntoCliquesLineGraphsDec :=
  ((satDec_polyManyOneRed_cliqueDec.trans cliqueDec_polyManyOneRed_indSetDec).trans
    indSetDec_polyManyOneRed_vertexCoverDec).trans ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesLineGraphs
