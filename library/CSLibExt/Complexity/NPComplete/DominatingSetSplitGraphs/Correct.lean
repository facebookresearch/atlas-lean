/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.DominatingSetSplitGraphsDefs
public import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.SubsetSumCorrect

/-!
# From vertex covers to domination on split graphs

Make the original vertices a clique. For each edge, add an independent vertex adjacent to
its two endpoints. A dominating set can replace such a vertex by either of its endpoints.
The budget zero case is handled separately, since an empty cover need not dominate the clique.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetSplitGraphs.Reduction

open Cslib.Complexity.Karp Cslib.Complexity.DensestKSubgraph.Internal
open MetaMathlibExt.BitstringEncoding DominatingSet

/-- A pair of original vertices, annotated with its input adjacency bit. -/
abbrev Entry := (ℕ × ℕ) × Bool

/-- The next free vertex number and the edges written so far. -/
abbrev Acc := ℕ × List (ℕ × ℕ)

/-- Emit the clique edge and, for a true bit, both incidences of a fresh vertex. -/
def add (a : Acc) (p : Entry) : Acc :=
  let es := p.1 :: a.2
  if p.2 then (a.1 + 1, (p.1.2, a.1) :: (p.1.1, a.1) :: es) else (a.1, es)

/-- Build the incidence graph by traversing the pair tape from right to left. -/
def build (n : ℕ) (bs : List Bool) : Acc :=
  ((pairs n).zip bs).foldr (fun p a => add a p) (n, [])

/-- The original vertices are numbered below `n`. Each new vertex has exactly the two
incoming edges specified by its tag, and the tags cover precisely the true entries. -/
structure Good (n : ℕ) (ps : List Entry) (a : Acc) : Prop where
  lo : n ≤ a.1
  hi : a.1 ≤ n + ps.length
  size : a.2.length ≤ 3 * ps.length
  nodup : a.2.Nodup
  ends : ∀ e ∈ a.2, e.1 < n ∧ e.1 < e.2 ∧ e.2 < a.1
  low : ∀ i j, j < n → ((i, j) ∈ a.2 ↔ (i, j) ∈ ps.map Prod.fst)
  tags : ∃ f : ℕ → ℕ × ℕ,
    (∀ w, n ≤ w → w < a.1 → (f w, true) ∈ ps ∧
      ∀ u, (u, w) ∈ a.2 ↔ u = (f w).1 ∨ u = (f w).2) ∧
    ∀ p, (p, true) ∈ ps → ∃ w, n ≤ w ∧ w < a.1 ∧ f w = p

private theorem good_fold (n : ℕ) (ps : List Entry) (hd : (ps.map Prod.fst).Nodup)
    (hp : ∀ p ∈ ps.map Prod.fst, p.1 < p.2 ∧ p.2 < n) :
    Good n ps (ps.foldr (fun p a => add a p) (n, [])) := by
  induction ps with
  | nil =>
    exact ⟨le_rfl, le_rfl, le_rfl, .nil, by simp, by simp, ⟨fun _ => (0, 0), by simp, by simp⟩⟩
  | cons p ps ih =>
    obtain ⟨⟨i, j⟩, b⟩ := p
    rw [List.map_cons, List.nodup_cons] at hd
    obtain ⟨hij, hj⟩ : i < j ∧ j < n := hp (i, j) (by simp)
    have h := ih hd.2 (fun p h => hp p (List.mem_cons_of_mem _ h))
    let a := ps.foldr (fun p a => add a p) (n, [])
    change Good n ps a at h
    have hne : (i, j) ∉ a.2 := mt (h.low i j hj).mp hd.1
    have hfresh (u : ℕ) : (u, a.1) ∉ a.2 := fun hm => (h.ends _ hm).2.2.false
    obtain ⟨f, hf, hsurj⟩ := h.tags
    have hlo := h.lo
    have hhi := h.hi
    have hsize := h.size
    rw [List.foldr_cons]
    change Good n _ (add a ((i, j), b))
    cases b
    · change Good n _ (a.1, (i, j) :: a.2)
      refine ⟨hlo, ?_, ?_, List.nodup_cons.mpr ⟨hne, h.nodup⟩, ?_, ?_, ⟨f, ?_, ?_⟩⟩
      · simp only [List.length_cons]; omega
      · simp only [List.length_cons]; omega
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact ⟨hij.trans hj, hij, hj.trans_le hlo⟩
        · exact h.ends _ he
      · intro u v hv; simp [h.low u v hv]
      · intro w hw hw'
        obtain ⟨hm, he⟩ := hf w hw hw'
        exact ⟨List.mem_cons_of_mem _ hm, fun u => by simp [he u, show w ≠ j by omega]⟩
      · intro p hm; exact hsurj p (by simpa using hm)
    · change Good n _ (a.1 + 1, (j, a.1) :: (i, a.1) :: (i, j) :: a.2)
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ⟨Function.update f a.1 (i, j), ?_, ?_⟩⟩
      · simp only [List.length_cons]; omega
      · simp only [List.length_cons]; omega
      · simp [h.nodup, hne, hfresh, hij.ne', (hj.trans_le hlo).ne']
      · intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | rfl | rfl | he
        · exact ⟨hj, hj.trans_le hlo, Nat.lt_succ_self _⟩
        · exact ⟨hij.trans hj, (hij.trans hj).trans_le hlo, Nat.lt_succ_self _⟩
        · exact ⟨hij.trans hj, hij, Nat.lt_succ_of_lt (hj.trans_le hlo)⟩
        · exact ⟨(h.ends e he).1, (h.ends e he).2.1, Nat.lt_succ_of_lt (h.ends e he).2.2⟩
      · intro u v hv; simp [h.low u v hv, show v ≠ a.1 by omega]
      · intro w hw hw'
        by_cases heq : w = a.1
        · subst w
          simp [hfresh, (hj.trans_le hlo).ne', or_comm]
        · obtain ⟨hm, he⟩ := hf w hw (by omega)
          rw [Function.update_of_ne heq]
          exact ⟨List.mem_cons_of_mem _ hm, fun u => by simp [he u, heq, show w ≠ j by omega]⟩
      · intro p hm
        rcases List.mem_cons.mp hm with hnew | hold
        · exact ⟨a.1, hlo, Nat.lt_succ_self _, by simp [Prod.mk.inj hnew |>.1]⟩
        · obtain ⟨w, hw, hw', rfl⟩ := hsurj p hold
          exact ⟨w, hw, Nat.lt_succ_of_lt hw', Function.update_of_ne hw'.ne _ _⟩

/-- Shape and size guarantees of the graph built from a complete matrix. -/
theorem good_build {n : ℕ} {bs : List Bool} (h : bs.length = (pairs n).length) :
    Good n ((pairs n).zip bs) (build n bs) := by
  apply good_fold <;> rw [List.map_fst_zip h.ge]
  · exact pairs_nodup n
  · exact fun _ hm => mem_pairs.mp hm

private theorem cover_iff {n : ℕ} {bs : List Bool} (h : bs.length = (pairs n).length)
    (s : Finset (Fin n)) : (toGraph n bs).IsVertexCover (s : Set (Fin n)) ↔
      ∀ p, (p, true) ∈ (pairs n).zip bs → p.1 ∈ s.image Fin.val ∨ p.2 ∈ s.image Fin.val := by
  rw [isVertexCover_toGraph_iff h (S := s.image Fin.val) (by intro i; simp [Fin.val_inj])]
  constructor
  · intro hc p hm
    obtain ⟨q, hq, he⟩ := List.mem_iff_getElem.mp hm
    rw [List.getElem_zip, Prod.mk.injEq] at he
    rw [← he.1]
    exact hc q _ (by rw [List.getD_eq_getElem bs false (by simpa [h] using hq), he.2])
  · intro hc q hq hb
    rw [List.getD_eq_getElem bs false (by omega)] at hb
    apply hc
    exact List.mem_iff_getElem.mpr ⟨q, by simpa [h] using hq, by rw [List.getElem_zip, hb]⟩

private theorem positive {k n : ℕ} {bs : List Bool} (h : bs.length = (pairs n).length)
    (hk : 0 < k) (hkn : k ≤ n) {a : Acc} (g : Good n ((pairs n).zip bs) a) :
    (∃ s : Finset (Fin n), s.card = k ∧ (toGraph n bs).IsVertexCover (s : Set (Fin n))) ↔
      WellFormed (a.1, a.2, k) ∧ DominatingSetFeasible (a.1, a.2, k) := by
  have adj (x y : Fin a.1) : (Graph (a.1, a.2, k)).Adj x y ↔
      x ≠ y ∧ ((x.val, y.val) ∈ a.2 ∨ (y.val, x.val) ∈ a.2) := SimpleGraph.fromRel_adj _ _ _
  have clique (x y : Fin a.1) (hx : x.val < n) (hy : y.val < n) (hne : x ≠ y) :
      (Graph (a.1, a.2, k)).Adj x y := by
    rw [adj, g.low _ _ hy, g.low _ _ hx, List.map_fst_zip h.ge, mem_pairs, mem_pairs]
    exact ⟨hne, (lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).imp (And.intro · hy) (And.intro · hx)⟩
  obtain ⟨f, hf, hs⟩ := g.tags
  constructor
  · rintro ⟨s, hcard, hc⟩
    refine ⟨⟨⟨g.nodup, ?_⟩, ?_, hk, hkn.trans g.lo⟩, ?_⟩
    · intro e he
      obtain ⟨_, he', hb⟩ := g.ends e he
      exact ⟨he'.trans hb, hb, he'.ne, fun hr => he'.not_gt (g.ends _ hr).2.1⟩
    · refine ⟨Finset.univ.filter (fun v : Fin a.1 => v.val < n), ?_, ?_⟩
      · intro x hx y hy; exact clique x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
      · intro x hx y hy _ ha
        simp only [Finset.mem_coe, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
          true_and] at hx hy
        exact ((adj x y).mp ha).2.elim (fun hm => hx (g.ends _ hm).1)
          (fun hm => hy (g.ends _ hm).1)
    · let e : Fin n → Fin a.1 := Fin.castLE g.lo
      refine ⟨s.image e, Finset.card_image_le.trans hcard.le, fun v => ?_⟩
      by_cases hv : v.val < n
      · obtain ⟨u, hu⟩ := Finset.card_pos.mp (hk.trans_eq hcard.symm)
        have hm := Finset.mem_image_of_mem e hu
        by_cases he : e u = v
        · exact Or.inl (he ▸ hm)
        · exact Or.inr ⟨e u, hm, clique _ _ u.isLt hv he⟩
      · obtain ⟨hm, ht⟩ := hf v (le_of_not_gt hv) v.isLt
        obtain ⟨u, hu, he⟩ : ∃ u ∈ s, u.val = (f v).1 ∨ u.val = (f v).2 := by
          rcases (cover_iff h s).mp hc _ hm with h₁ | h₂
          · obtain ⟨u, hu, he⟩ := Finset.mem_image.mp h₁; exact ⟨u, hu, .inl he⟩
          · obtain ⟨u, hu, he⟩ := Finset.mem_image.mp h₂; exact ⟨u, hu, .inr he⟩
        exact Or.inr ⟨e u, Finset.mem_image_of_mem e hu, (adj _ _).mpr
          ⟨fun h' => hv (h' ▸ (show (e u).val < n from u.isLt)), .inl ((ht _).mpr he)⟩⟩
  · rintro ⟨-, S, hS, hd⟩
    let proj (v : Fin a.1) : ℕ := if v.val < n then v.val else (f v).1
    let s := Finset.univ.filter (fun x : Fin n => x.val ∈ S.image proj)
    have hsub : s.image Fin.val ⊆ S.image proj := by
      intro x hx; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hu).2
    have hcard : s.card ≤ k := by
      rw [← Finset.card_image_of_injective s Fin.val_injective]
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hS)
    obtain ⟨t, hst, ht⟩ := Finset.exists_superset_card_eq hcard (by simpa using hkn)
    refine ⟨t, ht, (cover_iff h t).mpr ?_⟩
    intro p hp
    obtain ⟨w, hw, hw', he⟩ := hs p hp
    obtain ⟨hp₁, hp₂⟩ := mem_pairs.mp (List.of_mem_zip hp).1
    have lift (x : ℕ) (hx : x < n) (hm : x ∈ S.image proj) : x ∈ t.image Fin.val :=
      Finset.mem_image.mpr ⟨⟨x, hx⟩, hst (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩), rfl⟩
    let v : Fin a.1 := ⟨w, hw'⟩
    rcases hd v with hv | ⟨u, hu, ha⟩
    · exact .inl (lift _ (hp₁.trans hp₂) (Finset.mem_image.mpr
        ⟨v, hv, by simp [proj, v, not_lt.mpr hw, he]⟩))
    · have hm : (u.val, w) ∈ a.2 := ((adj u v).mp ha).2.resolve_right
        (fun hr => hw.not_gt (g.ends _ hr).1)
      have hu' := (g.ends _ hm).1
      have huS : u.val ∈ S.image proj := Finset.mem_image.mpr ⟨u, hu, by simp [proj, hu']⟩
      have huP := ((hf w hw hw').2 u).mp hm
      rw [he] at huP
      have hmS := lift _ hu' huS
      rcases huP with eq | eq
      · exact Or.inl (eq ▸ hmS)
      · exact Or.inr (eq ▸ hmS)

/-- A singleton graph with budget one, used for an edgeless graph with budget zero. -/
def yes : List Bool := bitEncode ((1, [], 1) : DominatingSetInstance)

private theorem yes_ok : dominatingSetSplitGraphsDec yes = true := by
  simp only [yes, dominatingSetSplitGraphsDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨⟨.nil, by simp⟩, ⟨∅, by simp, ?_⟩, by decide, le_rfl⟩,
    ⟨Finset.univ, by simp, fun v => Or.inl (Finset.mem_univ _)⟩⟩
  intro u _ v _ h
  exact False.elim (h (Subsingleton.elim _ _))

/-- On a parsed input, test for an empty edge set at zero budget. Otherwise encode the
split graph and retain the input budget. -/
def output (k n : ℕ) (bs : List Bool) : List Bool :=
  if k = 0 then (if true ∈ bs then [] else yes)
  else bitEncode ((build n bs).1, (build n bs).2, k)

/-- Convert a Karp matrix to the canonical split graph encoding, rejecting parse failures. -/
def convert (x : List Bool) : List Bool :=
  match CliquePrepare.parse x with
  | some (k, n, bs) => output k n bs
  | none => []

private theorem zero_iff {n : ℕ} {bs : List Bool} (h : bs.length = (pairs n).length) :
    (∃ s : Finset (Fin n), s.card = 0 ∧ (toGraph n bs).IsVertexCover (s : Set (Fin n))) ↔
      true ∉ bs := by
  simp only [Finset.card_eq_zero, exists_eq_left, cover_iff h, Finset.image_empty,
    Finset.notMem_empty, or_self, imp_false]
  constructor
  · intro hall hm
    rw [← List.map_snd_zip (l₁ := pairs n) h.le] at hm
    obtain ⟨⟨p, b⟩, he, rfl : b = true⟩ := List.mem_map.mp hm
    exact hall p he
  · intro hn p hm; exact hn (List.of_mem_zip hm).2

private theorem validBudget (k n : ℕ) (bs : List Bool) (hkn : k ≤ n) :
    vertexCoverDec (encodeKG k n bs) = dominatingSetSplitGraphsDec (convert (encodeKG k n bs)) := by
  rw [Bool.eq_iff_iff, vertexCoverDec, kgDec_encodeKG_eq_true]
  have bad : dominatingSetSplitGraphsDec [] = false := rfl
  by_cases h : bs.length = (pairs n).length
  · have hp : CliquePrepare.parse (encodeKG k n bs) = some (k, n, bs) := by
      simp [CliquePrepare.parse, h]
    simp only [convert, hp, and_iff_right h, output]
    by_cases hz : k = 0
    · subst k
      rw [zero_iff h]
      by_cases hm : true ∈ bs <;> simp [hm, yes_ok, bad]
    · simp only [hz, ↓reduceIte, dominatingSetSplitGraphsDec, bitDecode_bitEncode,
        decide_eq_true_eq]
      exact positive h (Nat.pos_of_ne_zero hz) hkn (good_build h)
  · simp [h, convert, CliquePrepare.parse, Option.filter, bad]

/-- The independent-set converter gives a budget at most `n` on its ordinary branch.
Its fallback has `k = 1` and `n = 0`, so the split instance fails the budget bound. -/
theorem correct (x : List Bool) :
    indSetDec x = dominatingSetSplitGraphsDec (convert (isToVc x)) := by
  have fallback : vertexCoverDec noKG = dominatingSetSplitGraphsDec (convert noKG) := by
    rw [vertexCoverDec_noKG, eq_comm, Bool.eq_false_iff]
    change dominatingSetSplitGraphsDec (bitEncode ((0, [], 1) : DominatingSetInstance)) ≠ true
    simp [dominatingSetSplitGraphsDec, WellFormed]
  rw [indSetDec_eq_vertexCoverDec_isToVc, isToVc]
  split
  · split
    · exact validBudget _ _ _ (Nat.sub_le _ _)
    · exact fallback
  · exact fallback

end MetaMathlibExt.Complexity.NPComplete.DominatingSetSplitGraphs.Reduction
