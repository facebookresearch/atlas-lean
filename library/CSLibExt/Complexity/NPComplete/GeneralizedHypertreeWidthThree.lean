/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.GeneralizedHypertreeWidthThreeDefs
import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Combinatorics.SimpleGraph.TreeHelly
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# SAT reduces to generalized hypertree width at most three

We reduce SAT through monotone 3-SAT. A satisfying assignment gives a path decomposition
with one bag for each clause position. Conversely, two cliques force endpoint bags in any
decomposition of width at most three. Paired markers locate the clauses in order on the path
between these bags. Repeating the formula ensures that one copy has a fixed assignment.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GeneralizedHypertreeWidthThree

open Cslib.Logic.LegacyPL
open SimpleGraph

private def Covers (E : List (List ℕ)) (B : Set ℕ) : Prop :=
  ∃ C : Finset (List ℕ), C.card ≤ 3 ∧ (∀ e ∈ C, e ∈ E) ∧
    ∀ x ∈ B, ∃ e ∈ C, x ∈ e

/-- A decomposition with bags of natural-number labels and covering rows from the input list. -/
private structure RowDecomposition (E : List (List ℕ)) where
  size : ℕ
  graph : SimpleGraph (Fin size)
  tree : graph.IsTree
  bag : Fin size → Set ℕ
  edge : ∀ e ∈ E, ∃ u, ∀ x ∈ e, x ∈ bag u
  connected : ∀ x, (graph.induce {u | x ∈ bag u}).Preconnected
  cover : ∀ u, Covers E (bag u)

private theorem feasible_iff_rows (i : GeneralizedHypertreeWidthThreeInstance)
    (hw : WellFormed i) : GeneralizedHypertreeWidthThreeFeasible i ↔
      Nonempty (RowDecomposition i.2) := by
  classical
  constructor
  · rintro ⟨N, T, B, L, ht, he, hc, hb, hl⟩
    let b (u : Fin N) : Set ℕ := {x | ∃ z ∈ B u, (z : Fin i.1).val = x}
    refine ⟨⟨N, T, ht, b, ?_, ?_, ?_⟩⟩
    · intro e h
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp h
      obtain ⟨u, hu⟩ := he j
      refine ⟨u, fun x hx => ?_⟩
      let v : Fin i.1 := ⟨x, hw _ h _ hx⟩
      have hv : v ∈ edgeSet i j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
      exact ⟨v, hu hv, rfl⟩
    · intro x
      by_cases hx : x < i.1
      · have eq : {u | x ∈ b u} = {u | (⟨x, hx⟩ : Fin i.1) ∈ B u} := by
          ext u
          exact ⟨fun ⟨z, hz, heq⟩ => (Fin.ext heq : z = ⟨x, hx⟩) ▸ hz,
            fun hu => ⟨⟨x, hx⟩, hu, rfl⟩⟩
        rw [eq]
        exact hc ⟨x, hx⟩
      · intro u _
        obtain ⟨z, _, heq⟩ := u.property
        exact (hx (heq ▸ z.isLt)).elim
    · intro u
      refine ⟨(L u).image i.2.get, Finset.card_image_le.trans (hl u),
        fun e he' => ?_, ?_⟩
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he'
        exact List.get_mem _ j
      · rintro x ⟨z, hz, rfl⟩
        obtain ⟨j, hj, hx⟩ := Finset.mem_biUnion.mp (hb u hz)
        exact ⟨_, Finset.mem_image_of_mem _ hj, by simpa [edgeSet] using hx⟩
  · rintro ⟨D⟩
    let B (u : Fin D.size) : Finset (Fin i.1) :=
      Finset.univ.filter fun v => v.val ∈ D.bag u
    have hd (u : Fin D.size) : ∃ L : Finset (Fin i.2.length), L.card ≤ 3 ∧
        B u ⊆ L.biUnion (edgeSet i) := by
      obtain ⟨C, hsize, hrows, hC⟩ := D.cover u
      let idx (e : C) : Fin i.2.length := (List.mem_iff_get.mp (hrows e e.property)).choose
      have hidx (e : C) : i.2.get (idx e) = e :=
        (List.mem_iff_get.mp (hrows e e.property)).choose_spec
      refine ⟨C.attach.image idx, Finset.card_image_le.trans (by simpa using hsize), ?_⟩
      intro v hv
      obtain ⟨e, he, hve⟩ := hC v (Finset.mem_filter.mp hv).2
      exact Finset.mem_biUnion.mpr
        ⟨idx ⟨e, he⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ _),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hidx]⟩⟩
    choose L hL using hd
    refine ⟨D.size, D.graph, B, L, D.tree, ?_, ?_, fun u => (hL u).2, fun u => (hL u).1⟩
    · intro e
      obtain ⟨u, hu⟩ := D.edge _ (List.get_mem _ e)
      exact ⟨u, fun v hv => by simpa [B] using hu v (by simpa [edgeSet] using hv)⟩
    · intro v
      have eq : {u | v ∈ B u} = {u | v.val ∈ D.bag u} := by
        ext u
        simp [B]
      rw [eq]
      exact D.connected v.val

private abbrev Input := MonotoneThreeSat.MonotoneThreeSatInstance

-- Use occurrences to bound the number of copies. The declared variable count is binary
-- and can be much larger than the input length.
private def variableLabels (i : Input) : List ℕ :=
  i.2.flatten.map Prod.fst

-- At each endpoint a fresh literal allows both labels of every input variable in the bag.
private def clauses (i : Input) : CNF :=
  [[(i.1, true)]] ++ (List.replicate ((variableLabels i).length + 1) i.2).flatten ++ [[(i.1, true)]]

private def slots (i : Input) : List ℕ :=
  List.range (clauses i).length

private def lastSlot (i : Input) : ℕ :=
  (clauses i).length - 1

-- Kind 0 tags the clauses. Kinds 1 to 3 are anchors, 4 and 5 mark clause positions,
-- and 6 and 7 represent the two truth values of a variable.
private def label (kind index : ℕ) : ℕ :=
  8 * index + kind

private def labels (kind : ℕ) (indices : List ℕ) : List ℕ :=
  indices.map (label kind)

private theorem label_eq {a b x y : ℕ} (ha : a < 8) (hb : b < 8) :
    label a x = label b y ↔ a = b ∧ x = y := by unfold label; omega

private theorem mem_labels {a b x : ℕ} {xs : List ℕ} (ha : a < 8) (hb : b < 8) :
    label a x ∈ labels b xs ↔ a = b ∧ x ∈ xs := by
  simp only [labels, List.mem_map, label_eq hb ha]
  constructor
  · rintro ⟨y, hy, rfl, rfl⟩
    exact ⟨rfl, hy⟩
  · rintro ⟨rfl, hx⟩
    exact ⟨x, hx, rfl, rfl⟩

private def anchor (kind : ℕ) : List ℕ :=
  labels kind (List.range 7)

private def shared (i : Input) : List ℕ :=
  labels 0 (slots i) ++ (anchor 1 ++ (anchor 2 ++ anchor 3))

private def leftClique (i : Input) : List ℕ :=
  shared i ++ (labels 4 (slots i) ++ labels 6 (variableLabels i))

private def rightClique (i : Input) : List ℕ :=
  shared i ++ (labels 5 (slots i) ++ labels 7 (variableLabels i))

private def leftRow (i : Input) (k : ℕ) (lit : ℕ × Bool) : List ℕ :=
  anchor 1 ++ (labels 0 ((slots i).filter fun j => decide (j ≠ k)) ++
    (labels 4 ((slots i).filter fun j => decide (k ≤ j)) ++
      labels 6 ((variableLabels i).filter fun x => lit.2 || decide (x ≠ lit.1))))

private def rightRow (i : Input) (k : ℕ) (lit : ℕ × Bool) : List ℕ :=
  anchor 2 ++ ([label 0 k] ++ (labels 5 ((slots i).filter fun j => decide (j ≤ k)) ++
    labels 7 ((variableLabels i).filter fun x => !lit.2 || decide (x ≠ lit.1))))

private def pairs (xs : List ℕ) : List (List ℕ) :=
  xs.flatMap fun x => xs.map fun y => [x, y]

private def rows (i : Input) : List (List ℕ) :=
  [anchor 3] ++ (((clauses i).zipIdx.flatMap fun q =>
    q.1.flatMap fun lit => [leftRow i q.2 lit, rightRow i q.2 lit]) ++
    (pairs (leftClique i) ++ (pairs (rightClique i) ++
      ((slots i).map (fun k => [label 4 k, label 5 k]) ++
        (variableLabels i).map (fun x => [label 6 x, label 7 x])))))

private def instanceOf (i : Input) : GeneralizedHypertreeWidthThreeInstance :=
  (8 * (i.1 + (clauses i).length + 7), rows i)

private theorem lastSlot_lt (i : Input) : lastSlot i < (clauses i).length := by
  have : 0 < (clauses i).length := by simp [clauses]
  unfold lastSlot
  omega

private theorem mem_rows (i : Input) (e : List ℕ) :
    e ∈ rows i ↔ e = anchor 3 ∨
      (∃ c k l, (clauses i)[k]? = some c ∧ l ∈ c ∧
        (e = leftRow i k l ∨ e = rightRow i k l)) ∨
      (∃ x ∈ leftClique i, ∃ y ∈ leftClique i, e = [x, y]) ∨
      (∃ x ∈ rightClique i, ∃ y ∈ rightClique i, e = [x, y]) ∨
      (∃ k ∈ slots i, e = [label 4 k, label 5 k]) ∨
      (∃ x ∈ variableLabels i, e = [label 6 x, label 7 x]) := by
  simp only [rows, pairs, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro (h | ⟨⟨c, k⟩, hk, l, hl, he⟩ | ⟨x, hx, y, hy, he⟩ |
      ⟨x, hx, y, hy, he⟩ | ⟨k, hk, he⟩ | ⟨x, hx, he⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨c, k, l, hk, hl, he⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨x, hx, y, hy, he.symm⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨x, hx, y, hy, he.symm⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, he.symm⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨x, hx, he.symm⟩))))
  · rintro (h | ⟨c, k, l, hk, hl, he⟩ | ⟨x, hx, y, hy, he⟩ |
      ⟨x, hx, y, hy, he⟩ | ⟨k, hk, he⟩ | ⟨x, hx, he⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨(c, k), hk, l, hl, he⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨x, hx, y, hy, he.symm⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨x, hx, y, hy, he.symm⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, he.symm⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨x, hx, he.symm⟩))))

private theorem leftRow_subset (i : Input) {k l} : ∀ x ∈ leftRow i k l, x ∈ leftClique i := by
  simp only [leftRow, leftClique, shared, List.mem_append, labels, List.mem_map, List.mem_filter]
  grind

private theorem rightRow_subset (i : Input) {c k l}
    (h : (clauses i)[k]? = some c) : ∀ x ∈ rightRow i k l, x ∈ rightClique i := by
  have hk := (List.getElem?_eq_some_iff.mp h).1
  simp only [rightRow, rightClique, shared, List.mem_append, labels, List.mem_map,
    List.mem_singleton, List.mem_filter]
  grind [slots]

private theorem instanceOf_wellFormed {i : Input} (wf : MonotoneThreeSat.WellFormed i) :
    WellFormed (instanceOf i) := by
  have hv : ∀ x ∈ variableLabels i, x < i.1 := by
    simp only [variableLabels, List.mem_map, List.mem_flatten]
    rintro _ ⟨l, ⟨c, hc, hl⟩, rfl⟩
    exact (wf c hc).2.1 l hl
  have hlabels (a : ℕ) (ha : a < 8) (xs : List ℕ)
      (hh : ∀ x ∈ xs, x < i.1 + (clauses i).length + 7) :
      ∀ x ∈ labels a xs, x < (instanceOf i).1 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have := hh y hy
    simp only [label, instanceOf]
    omega
  have hs : ∀ x ∈ shared i, x < (instanceOf i).1 := by
    simp only [shared, List.mem_append]
    rintro x (h | h | h | h)
    · exact hlabels 0 (by decide) _ (fun k hk => by simp [slots] at hk; omega) x h
    · exact hlabels 1 (by decide) _ (fun k hk => by simp at hk; omega) x h
    · exact hlabels 2 (by decide) _ (fun k hk => by simp at hk; omega) x h
    · exact hlabels 3 (by decide) _ (fun k hk => by simp at hk; omega) x h
  have hm (a : ℕ) (ha : a < 8) : ∀ x ∈ labels a (slots i), x < (instanceOf i).1 :=
    hlabels _ ha _ (fun k hk => by simp [slots] at hk; omega)
  have hvar (a : ℕ) (ha : a < 8) : ∀ x ∈ labels a (variableLabels i), x < (instanceOf i).1 :=
    hlabels _ ha _ (fun k hk => by have := hv k hk; omega)
  have hleft : ∀ x ∈ leftClique i, x < (instanceOf i).1 := by
    simp only [leftClique, List.mem_append]
    rintro x (h | h | h)
    · exact hs x h
    · exact hm 4 (by decide) x h
    · exact hvar 6 (by decide) x h
  have hright : ∀ x ∈ rightClique i, x < (instanceOf i).1 := by
    simp only [rightClique, List.mem_append]
    rintro x (h | h | h)
    · exact hs x h
    · exact hm 5 (by decide) x h
    · exact hvar 7 (by decide) x h
  intro e he x hx
  rcases (mem_rows i e).mp he with
    rfl | ⟨c, k, l, hk, hl, rfl | rfl⟩ | ⟨u, hu, v, hv', rfl⟩ |
      ⟨u, hu, v, hv', rfl⟩ | ⟨k, hk, rfl⟩ | ⟨j, hj, rfl⟩
  · exact hs x (by simp [shared, hx])
  · exact hleft x (leftRow_subset i x hx)
  · exact hright x (rightRow_subset i hk x hx)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hleft _ hu
    · exact hleft _ hv'
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hright _ hu
    · exact hright _ hv'
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hm 4 (by decide) _ (List.mem_map_of_mem hk)
    · exact hm 5 (by decide) _ (List.mem_map_of_mem hk)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hvar 6 (by decide) _ (List.mem_map_of_mem hj)
    · exact hvar 7 (by decide) _ (List.mem_map_of_mem hj)

attribute [local simp] label_eq mem_labels

private def Left (i : Input) (e : List ℕ) : Prop :=
  ∃ c k l, (clauses i)[k]? = some c ∧ l ∈ c ∧ e = leftRow i k l

private def Right (i : Input) (e : List ℕ) : Prop :=
  ∃ c k l, (clauses i)[k]? = some c ∧ l ∈ c ∧ e = rightRow i k l

-- Three pairs cover at most six vertices. Each seven-vertex anchor thus forces its own
-- large edge. The tag missing from the left edge fixes the clause of the right edge.
private theorem row_cover_forces (i : Input) {B : Set ℕ} (hc : Covers (rows i) B)
    (hs : ∀ x ∈ shared i, x ∈ B) :
    ∃ c k l l', (clauses i)[k]? = some c ∧ l ∈ c ∧ l' ∈ c ∧
      ∀ x ∈ B, x ∈ leftRow i k l ∨ x ∈ rightRow i k l' ∨ x ∈ anchor 3 := by
  classical
  obtain ⟨C, hC, hr, hcover⟩ := hc
  have large (k : ℕ) (P : List ℕ → Prop)
      (hm : ∀ e ∈ C, ¬P e → ∀ x ∈ anchor k, x ∈ e → e.length ≤ 2)
      (hk : ∀ x ∈ anchor k, x ∈ B) : ∃ e ∈ C, P e := by
    by_contra! h
    let A := (anchor k).toFinset
    have ha : A.card = 7 := by
      have hz : Function.Injective (label k) := by intro x y; unfold label; omega
      rw [List.toFinset_card_of_nodup]
      · simp [anchor, labels]
      · exact (List.nodup_range).map hz
    let U := C.biUnion (fun e => A ∩ e.toFinset)
    have hAU : A ⊆ U := by
      intro x hx
      obtain ⟨e, he, hxe⟩ := hcover x (hk x (List.mem_toFinset.mp hx))
      exact Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_inter.mpr ⟨hx, List.mem_toFinset.mpr hxe⟩⟩
    have hu : U.card ≤ C.card * 2 := by
      apply Finset.card_biUnion_le_card_mul
      intro e he
      by_cases hne : (A ∩ e.toFinset).Nonempty
      · obtain ⟨x, hx⟩ := hne
        obtain ⟨hxA, hxe⟩ := Finset.mem_inter.mp hx
        exact (Finset.card_le_card Finset.inter_subset_right).trans
          ((List.toFinset_card_le e).trans (hm e he (h e he) x
            (List.mem_toFinset.mp hxA) (List.mem_toFinset.mp hxe)))
      · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
    have := (Finset.card_le_card hAU).trans hu
    omega
  have hleft : ∃ e ∈ C, Left i e := by
    apply large 1
    · intro e he hp x hx hxe
      rcases (mem_rows i e).mp (hr e he) with
        rfl | ⟨c, k, l, hk, hl, rfl | rfl⟩ | ⟨_, _, _, _, rfl⟩ |
          ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
        simp [anchor] at hxe
      · exact (hp ⟨c, k, l, hk, hl, rfl⟩).elim
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
        simp [rightRow, anchor] at hxe
      all_goals simp
    · intro x hx
      exact hs x (by simp [shared, hx])
  have hright : ∃ e ∈ C, Right i e := by
    apply large 2
    · intro e he hp x hx hxe
      rcases (mem_rows i e).mp (hr e he) with
        rfl | ⟨c, k, l, hk, hl, rfl | rfl⟩ | ⟨_, _, _, _, rfl⟩ |
          ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
        simp [anchor] at hxe
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
        simp [leftRow, anchor] at hxe
      · exact (hp ⟨c, k, l, hk, hl, rfl⟩).elim
      all_goals simp
    · intro x hx
      exact hs x (by simp [shared, hx])
  have hthird : anchor 3 ∈ C := by
    obtain ⟨e, he, rfl⟩ : ∃ e ∈ C, e = anchor 3 := by
      apply large 3
      · intro e he hp x hx hxe
        rcases (mem_rows i e).mp (hr e he) with
          rfl | ⟨c, k, l, hk, hl, rfl | rfl⟩ | ⟨_, _, _, _, rfl⟩ |
            ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
        · exact (hp rfl).elim
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
          simp [leftRow, anchor] at hxe
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
          simp [rightRow, anchor] at hxe
        all_goals simp
      · intro x hx
        exact hs x (by simp [shared, hx])
    exact he
  obtain ⟨_, hL, c, k, l, hkl, hl, rfl⟩ := hleft
  obtain ⟨_, hR, d, j, l', hjl, hl', rfl⟩ := hright
  have hmemL : label 1 0 ∈ leftRow i k l := by simp [leftRow, anchor]
  have hmemR : label 2 0 ∈ rightRow i j l' := by simp [rightRow, anchor]
  have hneLR : leftRow i k l ≠ rightRow i j l' := by
    intro he
    rw [he] at hmemL
    simp [rightRow, anchor] at hmemL
  have hneLC : leftRow i k l ≠ anchor 3 := by
    intro he
    rw [he] at hmemL
    simp [anchor] at hmemL
  have hneRC : rightRow i j l' ≠ anchor 3 := by
    intro he
    rw [he] at hmemR
    simp [anchor] at hmemR
  have hsub : {leftRow i k l, rightRow i j l', anchor 3} ⊆ C := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> assumption
  have hcard : ({leftRow i k l, rightRow i j l', anchor 3} : Finset (List ℕ)).card = 3 := by
    simp [Finset.card_insert_of_notMem, hneLR, hneLC, hneRC]
  have hEq := Finset.eq_of_subset_of_card_le hsub (by simpa [hcard] using hC)
  have hB (x : ℕ) (hx : x ∈ B) :
      x ∈ leftRow i k l ∨ x ∈ rightRow i j l' ∨ x ∈ anchor 3 := by
    obtain ⟨e, he, hx⟩ := hcover x hx
    rw [← hEq] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> tauto
  have hk : k ∈ slots i := List.mem_range.mpr (List.getElem?_eq_some_iff.mp hkl).1
  have htag := hB (label 0 k) (hs _ (by simp [shared, hk]))
  have hkj : k = j := by
    simpa [leftRow, rightRow, anchor] using htag
  subst j
  have hcd : c = d := Option.some.inj (hkl.symm.trans hjl)
  subst d
  exact ⟨c, k, l, l', hkl, hl, hl', hB⟩

private theorem marker_slot {i : Input} {k j : ℕ} {l l' : ℕ × Bool} {B : Set ℕ}
    (h : ∀ x ∈ B, x ∈ leftRow i k l ∨ x ∈ rightRow i k l' ∨ x ∈ anchor 3)
    (h4 : label 4 j ∈ B) (h5 : label 5 j ∈ B) : j = k := by
  have hlow : j ∈ slots i ∧ k ≤ j := by simpa [leftRow, rightRow, anchor] using h _ h4
  have hhigh : j ∈ slots i ∧ j ≤ k := by simpa [leftRow, rightRow, anchor] using h _ h5
  exact le_antisymm hhigh.2 hlow.2

private theorem clique_in_bag {E : List (List ℕ)} (D : RowDecomposition E)
    (Q : List ℕ) (hQ : ∀ x ∈ Q, ∀ y ∈ Q, [x, y] ∈ E) :
    ∃ u, ∀ x ∈ Q, x ∈ D.bag u := by
  classical
  let S (x : ℕ) : Set (Fin D.size) := {u | x ∈ D.bag u}
  have nonempty (x : ℕ) (hx : x ∈ Q) : (S x).Nonempty := by
    obtain ⟨u, hu⟩ := D.edge _ (hQ x hx x hx)
    exact ⟨u, hu _ (by simp)⟩
  obtain ⟨u, hu⟩ := D.tree.exists_forall_mem_of_pairwise_inter_nonempty (Q.toFinset.image S)
    (by
      intro R hR
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hR
      obtain ⟨u, hu⟩ := nonempty x (List.mem_toFinset.mp hx)
      exact { preconnected := D.connected x, nonempty := ⟨⟨u, hu⟩⟩ })
    (by
      intro R hR U hU
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hR
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hU
      obtain ⟨u, hu⟩ := D.edge _ (hQ x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy))
      exact ⟨u, hu x (by simp), hu y (by simp)⟩)
  exact ⟨u, fun x hx => hu _ (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hx))⟩

-- The two vertex subtrees meet because their pair is an edge. Helly gives a meeting
-- point on the path itself, even if the bag witnessing that edge is off the path.
private theorem common_on_path {E : List (List ℕ)} (D : RowDecomposition E)
    {a b : Fin D.size} (p : D.graph.Walk a b) {x y : ℕ}
    (ha : x ∈ D.bag a) (hb : y ∈ D.bag b) (he : [x, y] ∈ E) :
    ∃ u ∈ p.support, x ∈ D.bag u ∧ y ∈ D.bag u := by
  classical
  let A : Set (Fin D.size) := {u | x ∈ D.bag u}
  let B : Set (Fin D.size) := {u | y ∈ D.bag u}
  let P : Set (Fin D.size) := {u | u ∈ p.support}
  have hA : (D.graph.induce A).Connected :=
    { preconnected := D.connected x, nonempty := ⟨⟨a, ha⟩⟩ }
  have hB : (D.graph.induce B).Connected :=
    { preconnected := D.connected y, nonempty := ⟨⟨b, hb⟩⟩ }
  have hP : (D.graph.induce P).Connected := by
    change (D.graph.induce {u | u ∈ p.support}).Connected
    rw [← p.verts_toSubgraph]
    exact (Subgraph.connected_iff'.mp p.toSubgraph_connected).mono
      (fun _ _ h => p.toSubgraph.adj_sub h)
  obtain ⟨w, hw⟩ := D.edge _ he
  have ab : (A ∩ B).Nonempty := ⟨w, hw x (by simp), hw y (by simp)⟩
  have ap : (A ∩ P).Nonempty := ⟨a, ha, p.start_mem_support⟩
  have bp : (B ∩ P).Nonempty := ⟨b, hb, p.end_mem_support⟩
  obtain ⟨u, hu⟩ := D.tree.exists_forall_mem_of_pairwise_inter_nonempty {A, B, P}
    (by
      intro S hS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl | rfl <;> assumption)
    (by
      intro S hS R hR
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS hR
      rcases hS with rfl | rfl | rfl <;> rcases hR with rfl | rfl | rfl
      · exact ⟨a, ha, ha⟩
      · exact ab
      · exact ap
      · simpa only [Set.inter_comm] using ab
      · exact ⟨b, hb, hb⟩
      · exact bp
      · simpa only [Set.inter_comm] using ap
      · simpa only [Set.inter_comm] using bp
      · exact ⟨a, p.start_mem_support, p.start_mem_support⟩)
  exact ⟨u, hu P (by simp), hu A (by simp), hu B (by simp)⟩

private theorem bag_of_path {E : List (List ℕ)} (D : RowDecomposition E)
    {a b u : Fin D.size} {p : D.graph.Walk a b}
    (hp : p.IsPath) (hu : u ∈ p.support) {x : ℕ}
    (ha : x ∈ D.bag a) (hb : x ∈ D.bag b) : x ∈ D.bag u := by
  have hc : (D.graph.induce {v | x ∈ D.bag v}).Connected :=
    { preconnected := D.connected x, nonempty := ⟨⟨a, ha⟩⟩ }
  exact mem_of_path_of_connected_induce D.tree.isAcyclic hc ha hb hp hu

private theorem one_of_on_path {E : List (List ℕ)} (D : RowDecomposition E)
    {a b u : Fin D.size} {p : D.graph.Walk a b} (hp : p.IsPath) (hu : u ∈ p.support)
    {x y : ℕ} (ha : x ∈ D.bag a) (hb : y ∈ D.bag b) (he : [x, y] ∈ E) :
    x ∈ D.bag u ∨ y ∈ D.bag u := by
  obtain ⟨w, hw, hx, hy⟩ := common_on_path D p ha hb he
  have hs := (Walk.mem_support_append_iff (p.takeUntil w hw) (p.dropUntil w hw)).mp
    ((p.take_spec hw).symm ▸ hu)
  exact hs.imp (fun h => bag_of_path D (hp.takeUntil hw) h ha hx)
    (fun h => bag_of_path D (hp.dropUntil hw) h hy hb)

private theorem support_prefix {V : Type} [DecidableEq V] {G : SimpleGraph V} {a b u v : V}
    (p : G.Walk a b) (hu : u ∈ p.support) (hv : v ∈ p.support)
    (h : p.support.idxOf u ≤ p.support.idxOf v) :
    u ∈ (p.takeUntil v hv).support := by
  rw [Walk.takeUntil_eq_take, Walk.support_copy, Walk.support_take]
  have hm : p.support.idxOf u < p.support.length := List.idxOf_lt_length_of_mem hu
  have he : p.support[p.support.idxOf u] = u := List.getElem_idxOf hm
  apply List.mem_iff_getElem.mpr
  refine ⟨p.support.idxOf u, ?_, ?_⟩
  · simp only [List.length_take]
    omega
  · simp [he]

private theorem connected_path_bags {n : ℕ} (P : Fin n → Prop)
    (hP : ∀ a b c, a ≤ c → c ≤ b → P a → P b → P c) :
    ((pathGraph n).induce {k | P k}).Preconnected := by
  have aux (d : ℕ) : ∀ a b : {k : Fin n // P k}, a.val ≤ b.val → b.val.val - a.val.val = d →
      ((pathGraph n).induce {k | P k}).Reachable a b := by
    induction d with
    | zero =>
        intro a b hab hd
        have he : a = b := Subtype.ext (Fin.ext (by omega))
        subst b
        exact ⟨Walk.nil⟩
    | succ d ih =>
        intro a b hab hd
        let c : Fin n := ⟨a.val.val + 1, by have := b.val.isLt; omega⟩
        have hc : a.val ≤ c ∧ c ≤ b.val := by
          change a.val.val ≤ a.val.val + 1 ∧ a.val.val + 1 ≤ b.val.val
          omega
        let c' : {k : Fin n // P k} := ⟨c, hP _ _ _ hc.1 hc.2 a.property b.property⟩
        have hstep : ((pathGraph n).induce {k | P k}).Adj a c' :=
          pathGraph_adj.mpr (Or.inl rfl)
        exact hstep.reachable.trans (ih c' b hc.2 (by dsimp [c', c]; omega))
  intro a b
  by_cases h : a.val ≤ b.val
  · exact aux _ a b h rfl
  · exact (aux _ b a (le_of_not_ge h) rfl).symm

private theorem literal_mem_variables {i : Input} {c : CNFClause} (hc : c ∈ i.2)
    {l : ℕ × Bool} (hl : l ∈ c) : l.1 ∈ variableLabels i :=
  List.mem_map_of_mem (List.mem_flatten.mpr ⟨c, hc, hl⟩)

private def pathBag (i : Input) (σ : ℕ → Bool) (k : ℕ) : Set ℕ :=
  {x | x ∈ shared i ∨
    (∃ j ∈ slots i, k ≤ j ∧ x = label 4 j) ∨
    (∃ j ∈ slots i, j ≤ k ∧ x = label 5 j) ∨
    (∃ j ∈ variableLabels i, (k = 0 ∨ σ j = true) ∧ x = label 6 j) ∨
    (∃ j ∈ variableLabels i, (k = lastSlot i ∨ σ j = false) ∧ x = label 7 j)}

private theorem pathBag_convex (i : Input) (σ : ℕ → Bool) {a b c : ℕ}
    (hac : a ≤ c) (hcb : c ≤ b) (hb : b < (clauses i).length) {x : ℕ}
    (ha' : x ∈ pathBag i σ a) (hb' : x ∈ pathBag i σ b) :
    x ∈ pathBag i σ c := by
  change _ ∨ _ ∨ _ ∨ _ ∨ _
  rcases ha' with hx | ⟨j, hj, haj, rfl⟩ | ⟨j, hj, hja, rfl⟩ |
     ⟨j, hj, hσ, rfl⟩ | ⟨j, hj, hσ, rfl⟩
  · exact Or.inl hx
  · have hbj : b ≤ j := by simpa [pathBag, shared, anchor, hj] using hb'
    exact Or.inr (Or.inl ⟨j, hj, hcb.trans hbj, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨j, hj, hja.trans hac, rfl⟩))
  · have hbσ : b = 0 ∨ σ j = true := by simpa [pathBag, shared, anchor, hj] using hb'
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj,
      hbσ.imp (fun h => by omega) id, rfl⟩)))
  · have hlast := lastSlot_lt i
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hj,
      hσ.imp (fun h => by unfold lastSlot at h ⊢; omega) id, rfl⟩)))

private theorem clauses_length (i : Input) :
    (clauses i).length = 1 + ((variableLabels i).length + 1) * i.2.length + 1 := by
  simp [clauses, List.length_flatten, List.map_replicate, List.sum_replicate,
    Nat.add_comm]

private theorem clause_in_copy (i : Input) {r j : ℕ}
    (hr : r < (variableLabels i).length + 1) (hj : j < i.2.length) :
    (clauses i)[1 + r * i.2.length + j]? = i.2[j]? := by
  have aux (F : CNF) (s r j : ℕ) (hr : r < s) (hj : j < F.length) :
      ((List.replicate s F).flatten ++ [[(i.1, true)]])[r * F.length + j]? = F[j]? := by
    induction s generalizing r with
    | zero => omega
    | succ s ih =>
        cases r with
        | zero => simp [List.replicate_succ, List.getElem?_append_left hj, List.append_assoc]
        | succ r =>
            simp only [List.replicate_succ, List.flatten_cons, List.append_assoc]
            rw [List.getElem?_append_right (by rw [Nat.succ_mul]; omega)]
            rw [Nat.succ_mul]
            rw [show r * F.length + F.length + j - F.length = r * F.length + j by omega]
            exact ih r (by omega)
  simp only [clauses, List.singleton_append, Nat.add_assoc]
  rw [show 1 + (r * i.2.length + j) = (r * i.2.length + j) + 1 by omega]
  simpa using aux i.2 ((variableLabels i).length + 1) r j hr hj

private theorem last_clause (i : Input) :
    (clauses i)[lastSlot i]? = some [(i.1, true)] := by
  let F := [[(i.1, true)]] ++ (List.replicate ((variableLabels i).length + 1) i.2).flatten
  have he : clauses i = F ++ [[(i.1, true)]] := by simp [clauses, F]
  have h : lastSlot i = F.length := by simp [lastSlot, he]
  simp [h, he]

private theorem leftClique_in_pathBag (i : Input) (σ : ℕ → Bool) :
    ∀ x ∈ leftClique i, x ∈ pathBag i σ 0 := by
  intro x hx
  simp only [leftClique, List.mem_append] at hx
  rcases hx with hx | hx | hx
  · exact Or.inl hx
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact Or.inr (Or.inl ⟨j, hj, Nat.zero_le _, rfl⟩)
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, Or.inl rfl, rfl⟩)))

private theorem rightClique_in_pathBag (i : Input) (σ : ℕ → Bool) :
    ∀ x ∈ rightClique i, x ∈ pathBag i σ (lastSlot i) := by
  intro x hx
  simp only [rightClique, List.mem_append] at hx
  rcases hx with hx | hx | hx
  · exact Or.inl hx
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    have hj' := List.mem_range.mp hj
    exact Or.inr (Or.inr (Or.inl ⟨j, hj, by unfold lastSlot; omega, rfl⟩))
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hj, Or.inl rfl, rfl⟩)))

private theorem rows_of_satisfies {i : Input} (wf : MonotoneThreeSat.WellFormed i)
    {σ : ℕ → Bool} (hσ : i.2.Satisfies σ) : Nonempty (RowDecomposition (rows i)) := by
  classical
  have hv (x : ℕ) (hx : x ∈ variableLabels i) : x < i.1 := by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
    obtain ⟨c, hc, hcl⟩ := List.mem_flatten.mp hl
    exact (wf c hc).2.1 _ hcl
  have hn : 0 < (clauses i).length := by rw [clauses_length]; omega
  let first : Fin (clauses i).length := ⟨0, hn⟩
  let last : Fin (clauses i).length := ⟨lastSlot i, lastSlot_lt i⟩
  refine ⟨⟨(clauses i).length, pathGraph _, isTree_pathGraph.mpr (by omega),
    fun k => pathBag i σ k.val, ?_, ?_, ?_⟩⟩
  · intro e he
    rcases (mem_rows i e).mp he with
      rfl | ⟨c, k, l, hk, hl, rfl | rfl⟩ | ⟨x, hx, y, hy, rfl⟩ |
        ⟨x, hx, y, hy, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨x, hx, rfl⟩
    · exact ⟨first, fun x hx => Or.inl (by simp [shared, hx])⟩
    · exact ⟨first, fun x hx => leftClique_in_pathBag i σ _ (leftRow_subset i _ hx)⟩
    · exact ⟨last, fun x hx => rightClique_in_pathBag i σ _ (rightRow_subset i hk _ hx)⟩
    · refine ⟨first, fun z hz => leftClique_in_pathBag i σ z ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> assumption
    · refine ⟨last, fun z hz => rightClique_in_pathBag i σ z ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> assumption
    · refine ⟨⟨k, List.mem_range.mp hk⟩, fun z hz => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact Or.inr (Or.inl ⟨k, hk, le_rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨k, hk, le_rfl, rfl⟩))
    · cases h : σ x
      · refine ⟨first, fun z hz => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨x, hx, Or.inl rfl, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨x, hx, Or.inr h, rfl⟩)))
      · refine ⟨last, fun z hz => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨x, hx, Or.inr h, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨x, hx, Or.inl rfl, rfl⟩)))
  · intro x
    exact connected_path_bags (fun k => x ∈ pathBag i σ k.val)
      (fun a b c ha hb => pathBag_convex i σ ha hb b.isLt)
  · intro k
    let c := (clauses i).get k
    have hc : (clauses i)[k.val]? = some c := List.getElem?_eq_getElem k.isLt
    have hs (x : ℕ) (hx : x ∈ variableLabels i) {l : ℕ × Bool} (hl : l ∈ c)
        (h : l.1 = x) : (k.val ≠ 0 ∧ k.val ≠ lastSlot i) := by
      have hne := (hv x hx).ne
      constructor
      · intro hk
        have : c = [(i.1, true)] := by simpa [hk, clauses] using hc.symm
        simp only [this, List.mem_singleton] at hl
        exact hne (h.symm.trans (congrArg Prod.fst hl))
      · intro hk
        have : c = [(i.1, true)] := Option.some.inj (hc.symm.trans (hk ▸ last_clause i))
        simp only [this, List.mem_singleton] at hl
        exact hne (h.symm.trans (congrArg Prod.fst hl))
    have hchoose : ∃ l ∈ c, l.1 = i.1 ∨ σ l.1 = l.2 := by
      have hmem : c ∈ clauses i := List.get_mem _ k
      have hcases : c = [(i.1, true)] ∨ c ∈ i.2 := by
        simpa [clauses, List.mem_flatten, List.mem_replicate, or_assoc, or_comm, or_left_comm]
          using hmem
      rcases hcases with h | hmem
      · exact ⟨(i.1, true), by simp [h], Or.inl rfl⟩
      · obtain ⟨l, hl, ha⟩ := CNFClause.satisfies_def.mp (hσ c hmem)
        exact ⟨l, hl, Or.inr ha⟩
    obtain ⟨l, hl, hLit⟩ := hchoose
    let C : Finset (List ℕ) := {leftRow i k l, rightRow i k l, anchor 3}
    have hcard : C.card ≤ 3 := by
      calc
        _ ≤ ({rightRow i k l, anchor 3} : Finset (List ℕ)).card + 1 :=
          Finset.card_insert_le _ _
        _ ≤ _ := by
          have hh := Finset.card_insert_le (rightRow i k l) ({anchor 3} : Finset (List ℕ))
          simp only [Finset.card_singleton] at hh
          omega
    refine ⟨C, hcard, ?_, ?_⟩
    · intro e he
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at he
      apply (mem_rows i e).mpr
      rcases he with rfl | rfl | rfl
      · exact Or.inr (Or.inl ⟨c, k, l, hc, hl, Or.inl rfl⟩)
      · exact Or.inr (Or.inl ⟨c, k, l, hc, hl, Or.inr rfl⟩)
      · exact Or.inl rfl
    · suffices ∀ x ∈ pathBag i σ k.val,
          x ∈ leftRow i k l ∨ x ∈ rightRow i k l ∨ x ∈ anchor 3 by
        intro x hx
        rcases this x hx with h | h | h
        · exact ⟨_, by simp [C], h⟩
        · exact ⟨_, by simp [C], h⟩
        · exact ⟨_, by simp [C], h⟩
      intro x hx
      rcases hx with h | ⟨j, hj, hjk, rfl⟩ | ⟨j, hj, hjk, rfl⟩ |
        ⟨j, hj, hσj, rfl⟩ | ⟨j, hj, hσj, rfl⟩
      · simp only [shared, List.mem_append] at h
        rcases h with h | h | h | h
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
          by_cases he : j = k.val
          · exact Or.inr (Or.inl (by simp [rightRow, he]))
          · exact Or.inl (by simp [leftRow, hj, he])
        · exact Or.inl (by simp [leftRow, h])
        · exact Or.inr (Or.inl (by simp [rightRow, h]))
        · exact Or.inr (Or.inr h)
      · exact Or.inl (by simp [leftRow, hj, hjk])
      · exact Or.inr (Or.inl (by simp [rightRow, hj, hjk]))
      · refine Or.inl ?_
        suffices l.2 = true ∨ j ≠ l.1 by simpa [leftRow, anchor, hj]
        by_cases he : j = l.1
        · have hh := (hs j hj hl he.symm).1
          have hsat := hLit.resolve_left (fun hj' => (hv j hj).ne (he.trans hj'))
          exact Or.inl (hsat.symm.trans (he ▸ hσj.resolve_left hh))
        · exact Or.inr he
      · refine Or.inr (Or.inl ?_)
        suffices l.2 = false ∨ j ≠ l.1 by simpa [rightRow, anchor, hj]
        by_cases he : j = l.1
        · have hh := (hs j hj hl he.symm).2
          have hsat := hLit.resolve_left (fun hj' => (hv j hj).ne (he.trans hj'))
          exact Or.inl (hsat.symm.trans (he ▸ hσj.resolve_left hh))
        · exact Or.inr he

private theorem stable_step {α : Type} (S : ℕ → Finset α)
    (hS : ∀ i j, i ≤ j → S j ⊆ S i) (n : ℕ) (hn : (S 0).card ≤ n) :
    ∃ r < n + 1, S r = S (r + 1) := by
  classical
  by_contra! h
  have hlt (i : ℕ) (hi : i < n + 1) : (S (i + 1)).card < (S i).card :=
    Finset.card_lt_card ((Finset.ssubset_iff_subset_ne).mpr
      ⟨hS _ _ (by omega), Ne.symm (h i hi)⟩)
  have hsum (i : ℕ) (hi : i ≤ n + 1) : (S i).card + i ≤ (S 0).card := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := ih (by omega)
      have hi' := hlt i (by omega)
      omega
  have := hsum (n + 1) le_rfl
  omega

private theorem satisfies_of_rows {i : Input} (wf : MonotoneThreeSat.WellFormed i)
    (D : RowDecomposition (rows i)) : ∃ σ : ℕ → Bool, i.2.Satisfies σ := by
  classical
  obtain ⟨a, ha⟩ := clique_in_bag D (leftClique i)
    (fun x hx y hy => (mem_rows i _).mpr (Or.inr (Or.inr (Or.inl ⟨x, hx, y, hy, rfl⟩))))
  obtain ⟨b, hb⟩ := clique_in_bag D (rightClique i)
    (fun x hx y hy => (mem_rows i _).mpr
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, hx, y, hy, rfl⟩)))))
  obtain ⟨p, hp⟩ := D.tree.connected.exists_isPath a b
  have shared_path {u : Fin D.size} (hu : u ∈ p.support) : ∀ x ∈ shared i, x ∈ D.bag u :=
    fun x hx => bag_of_path D hp hu (ha _ (by simp [leftClique, hx]))
      (hb _ (by simp [rightClique, hx]))
  have mark (k : Fin (clauses i).length) :
      ∃ u ∈ p.support, label 4 k.val ∈ D.bag u ∧ label 5 k.val ∈ D.bag u := by
    have hk : k.val ∈ slots i := List.mem_range.mpr k.isLt
    exact common_on_path D p (ha _ (by simp [leftClique, hk]))
      (hb _ (by simp [rightClique, hk]))
      ((mem_rows i _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, rfl⟩))))))
  choose u hpath hmark using mark
  have info (k : Fin (clauses i).length) :
      ∃ l ∈ (clauses i).get k, ∃ l' ∈ (clauses i).get k,
        ∀ x ∈ D.bag (u k), x ∈ leftRow i k l ∨ x ∈ rightRow i k l' ∨ x ∈ anchor 3 := by
    obtain ⟨c, j, l, l', hj, hl, hl', hB⟩ :=
      row_cover_forces i (D.cover (u k)) (shared_path (hpath k))
    have hjk := marker_slot hB (hmark k).1 (hmark k).2
    subst j
    have hce : c = (clauses i).get k :=
      Option.some.inj (hj.symm.trans (List.getElem?_eq_getElem k.isLt))
    subst c
    exact ⟨l, hl, l', hl', hB⟩
  choose l hl l' hl' hB using info
  have order (k j : Fin (clauses i).length) (hkj : k ≤ j) :
      p.support.idxOf (u k) ≤ p.support.idxOf (u j) := by
    by_contra! hn
    have hne : k ≠ j := by
      intro he
      subst j
      omega
    have hjk : k < j := lt_of_le_of_ne hkj hne
    have hjpre := support_prefix p (hpath j) (hpath k) hn.le
    have hk : k.val ∈ slots i := List.mem_range.mpr k.isLt
    have hm : label 4 k.val ∈ D.bag (u j) :=
      bag_of_path D (hp.takeUntil (hpath k)) hjpre (ha _ (by simp [leftClique, hk])) (hmark k).1
    have hh := hB j _ hm
    simp [leftRow, rightRow, anchor, hk, not_le_of_gt hjk] at hh
  have one (k : Fin (clauses i).length) (x : ℕ) (hx : x ∈ variableLabels i) :
      label 6 x ∈ D.bag (u k) ∨ label 7 x ∈ D.bag (u k) :=
    one_of_on_path D hp (hpath k)
      (ha _ (by simp [leftClique, hx])) (hb _ (by simp [rightClique, hx]))
      ((mem_rows i _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨x, hx, rfl⟩))))))
  -- A variable can lose its left label only once along the path. Across more copies
  -- than variables there must be a whole copy in which the set stays fixed.
  let S (k : Fin (clauses i).length) : Finset ℕ :=
    (variableLabels i).toFinset.filter fun x => label 6 x ∈ D.bag (u k)
  have hS (k j : Fin (clauses i).length) (hkj : k ≤ j) : S j ⊆ S k := by
    intro x hx
    obtain ⟨hv, hmem⟩ := Finset.mem_filter.mp hx
    have hvar := List.mem_toFinset.mp hv
    exact Finset.mem_filter.mpr ⟨hv, bag_of_path D (hp.takeUntil (hpath j))
      (support_prefix p (hpath k) (hpath j) (order k j hkj))
      (ha _ (by simp [leftClique, hvar])) hmem⟩
  let start (r : ℕ) : Fin (clauses i).length :=
    ⟨min (lastSlot i) (1 + r * i.2.length), (min_le_left _ _).trans_lt (lastSlot_lt i)⟩
  have start_val {r : ℕ} (hr : r ≤ (variableLabels i).length + 1) :
      (start r).val = 1 + r * i.2.length := by
    have hh := Nat.mul_le_mul_right i.2.length hr
    apply min_eq_right
    unfold lastSlot
    rw [clauses_length]
    omega
  obtain ⟨r, hr, hstable⟩ := stable_step (fun r => S (start r))
    (fun r r' h => hS _ _ (by
      change min _ (1 + r * i.2.length) ≤ min _ (1 + r' * i.2.length)
      exact min_le_min le_rfl (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)))
    (variableLabels i).length
    ((Finset.card_filter_le _ _).trans (List.toFinset_card_le _))
  let σ (x : ℕ) : Bool := decide (x ∈ S (start r))
  refine ⟨σ, ?_⟩
  intro c hc
  obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hc
  have hmul : r * i.2.length + i.2.length ≤ ((variableLabels i).length + 1) * i.2.length := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right i.2.length (Nat.succ_le_of_lt hr)
  let k : Fin (clauses i).length := ⟨1 + r * i.2.length + j, by rw [clauses_length]; omega⟩
  have hc' : (clauses i).get k = c := by
    have hh := clause_in_copy i hr hj
    rw [List.getElem?_eq_getElem hj, hget] at hh
    exact Option.some.inj ((List.getElem?_eq_getElem k.isLt).symm.trans hh)
  have hstart : start r ≤ k := by
    change (start r).val ≤ 1 + r * i.2.length + j
    rw [start_val hr.le]
    omega
  have hstop : k ≤ start (r + 1) := by
    change 1 + r * i.2.length + j ≤ (start (r + 1)).val
    rw [start_val (by omega), Nat.succ_mul]
    omega
  have eq : S k = S (start r) :=
    Finset.Subset.antisymm (hS _ _ hstart) (hstable ▸ hS _ _ hstop)
  rw [CNFClause.satisfies_def]
  rcases (wf c hc).2.2 with hpos | hneg
  · have hmem : l' k ∈ c := hc' ▸ hl' k
    have hsign := hpos (l' k) hmem
    have hx := literal_mem_variables hc hmem
    have hn : label 7 (l' k).1 ∉ D.bag (u k) := by
      intro h
      have hh := hB k _ h
      simp [leftRow, rightRow, anchor, hsign] at hh
    have hm := (one k (l' k).1 hx).resolve_right hn
    exact ⟨l' k, hmem, by simpa [σ, hsign, ← eq, S, hx] using hm⟩
  · have hmem : l k ∈ c := hc' ▸ hl k
    have hsign := hneg (l k) hmem
    have hn : label 6 (l k).1 ∉ D.bag (u k) := by
      intro h
      have hh := hB k _ h
      simp [leftRow, rightRow, anchor, hsign] at hh
    exact ⟨l k, hmem, by simp [σ, hsign, ← eq, S, hn]⟩

private theorem rows_correct {i : Input} (wf : MonotoneThreeSat.WellFormed i) :
    GeneralizedHypertreeWidthThreeFeasible (instanceOf i) ↔
      MonotoneThreeSat.MonotoneThreeSatFeasible i := by
  rw [feasible_iff_rows _ (instanceOf_wellFormed wf)]
  constructor
  · rintro ⟨D⟩
    obtain ⟨σ, hσ⟩ := satisfies_of_rows wf D
    refine ⟨(List.range i.1).map σ, by simp, ?_⟩
    intro c hc
    obtain ⟨l, hl, hv⟩ := (CNFClause.satisfies_def.mp (hσ c hc))
    have hx := (wf c hc).2.1 l hl
    refine CNFClause.satisfies_def.mpr ⟨l, hl, ?_⟩
    have h : l.1 < (List.range i.1).length := by simpa using hx
    simpa [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h] using hv
  · rintro ⟨a, _, ha⟩
    exact rows_of_satisfies wf ha

open BitstringEncoding Cslib.Complexity.PolynomialEncoding

private theorem poly_filter {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → List β} {p : α → β → Bool}
    (hf : PolyRaw f) (hp : PolyRaw (fun q : α × β => p q.1 q.2)) :
    PolyRaw (fun x => (f x).filter (p x)) := by
  refine (PolyRaw.listFlatMap (f := fun x y => if p x y then [y] else [])
    hf (PolyRaw.ite hp (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil)).congr ?_
  intro x
  rw [← List.filterMap_eq_filter, List.filterMap_eq_flatMap_toList]
  congr 1
  funext y
  by_cases h : p x y <;> simp [h]

private theorem poly_all {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → List β} {p : α → β → Bool}
    (hf : PolyRaw f) (hp : PolyRaw (fun q : α × β => p q.1 q.2)) :
    PolyRaw (fun x => (f x).all (p x)) := by
  have hbad := poly_filter (p := fun x y => !p x y) hf (PolyRaw.boolOp (fun a _ => !a) hp hp)
  refine ((PolyRaw.pair (hbad.comp PolyRaw.length) (PolyRaw.const 0)).comp PolyRaw.natEq).congr ?_
  intro x
  apply Bool.eq_iff_iff.mpr
  simp [List.length_eq_zero_iff, List.filter_eq_nil_iff, List.all_eq_true]

private theorem poly_variables : PolyRaw variableLabels :=
  PolyRaw.listMap (h := fun i : Input => i.2.flatten) (f := fun _ l => l.1)
    (PolyRaw.snd.comp PolyRaw.flatten) (PolyRaw.snd.comp PolyRaw.fst)

private theorem poly_clauses : PolyRaw clauses := by
  have hfirst : PolyRaw (fun i : Input => [[(i.1, true)]]) :=
    PolyRaw.singleton (PolyRaw.singleton (PolyRaw.pair PolyRaw.fst (PolyRaw.const true)))
  have hcopy := PolyRaw.listFlatMap (f := fun (i : Input) (_ : ℕ) => i.2)
    (PolyRaw.append poly_variables (PolyRaw.const [0])) (PolyRaw.fst.comp PolyRaw.snd)
  refine (PolyRaw.append hfirst (PolyRaw.append hcopy hfirst)).congr ?_
  intro i
  simp [clauses, List.flatMap_def, List.map_const', List.replicate_succ', List.append_assoc]

private theorem poly_slots : PolyRaw slots := poly_clauses.comp PolyRaw.rangeLength

private theorem poly_label {α : Type} [BitstringEncoding α] (k : ℕ) {f : α → ℕ} (hf : PolyRaw f) :
    PolyRaw (fun x => label k (f x)) :=
  PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 8) hf) (PolyRaw.const k)

private theorem poly_labels {α : Type} [BitstringEncoding α] (k : ℕ)
    {f : α → List ℕ} (hf : PolyRaw f) :
    PolyRaw (fun x => labels k (f x)) :=
  PolyRaw.listMap (f := fun _ j => label k j) hf (poly_label k PolyRaw.snd)

private theorem poly_shared : PolyRaw shared :=
  PolyRaw.append (poly_labels 0 poly_slots)
    (PolyRaw.const (anchor 1 ++ (anchor 2 ++ anchor 3)))

private theorem poly_leftClique : PolyRaw leftClique :=
  PolyRaw.append poly_shared
    (PolyRaw.append (poly_labels 4 poly_slots) (poly_labels 6 poly_variables))

private theorem poly_rightClique : PolyRaw rightClique :=
  PolyRaw.append poly_shared
    (PolyRaw.append (poly_labels 5 poly_slots) (poly_labels 7 poly_variables))

private abbrev RowInput := Input × (ℕ × (ℕ × Bool))

private theorem poly_leftRow : PolyRaw (fun q : RowInput => leftRow q.1 q.2.1 q.2.2) := by
  have hk : PolyRaw (fun q : RowInput × ℕ => q.1.2.1) :=
    PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.fst)
  have hl : PolyRaw (fun q : RowInput × ℕ => q.1.2.2.1) :=
    PolyRaw.fst.comp (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst))
  have hs : PolyRaw (fun q : RowInput × ℕ => q.1.2.2.2) :=
    PolyRaw.fst.comp (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.snd))
  have htag := (PolyRaw.pair PolyRaw.snd hk).comp PolyRaw.natEq
  have hmark := (PolyRaw.pair PolyRaw.snd hk).comp PolyRaw.natLt
  have hvar := (PolyRaw.pair PolyRaw.snd hl).comp PolyRaw.natEq
  have hp := poly_filter (p := fun (q : RowInput) j => !decide (j = q.2.1))
    (PolyRaw.fst.comp poly_slots) (PolyRaw.boolOp (fun b _ => !b) htag htag)
  have hm := poly_filter (p := fun (q : RowInput) j => !decide (j < q.2.1))
    (PolyRaw.fst.comp poly_slots) (PolyRaw.boolOp (fun b _ => !b) hmark hmark)
  have hv := poly_filter (p := fun (q : RowInput) j => q.2.2.2 || !decide (j = q.2.2.1))
    (PolyRaw.fst.comp poly_variables) (PolyRaw.boolOp (fun a b => a || !b) hs hvar)
  exact (PolyRaw.append (PolyRaw.const (anchor 1))
    (PolyRaw.append (poly_labels 0 hp)
      (PolyRaw.append (poly_labels 4 hm) (poly_labels 6 hv)))).congr
      (fun q => by simp only [leftRow, ← decide_not, Nat.not_lt, ne_eq])

private theorem poly_rightRow : PolyRaw (fun q : RowInput => rightRow q.1 q.2.1 q.2.2) := by
  have hk : PolyRaw (fun q : RowInput × ℕ => q.1.2.1) :=
    PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.fst)
  have hl : PolyRaw (fun q : RowInput × ℕ => q.1.2.2.1) :=
    PolyRaw.fst.comp (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst))
  have hs : PolyRaw (fun q : RowInput × ℕ => q.1.2.2.2) :=
    PolyRaw.fst.comp (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.snd))
  have hmark := (PolyRaw.pair hk PolyRaw.snd).comp PolyRaw.natLt
  have hvar := (PolyRaw.pair PolyRaw.snd hl).comp PolyRaw.natEq
  have ht := PolyRaw.singleton (poly_label 0 (PolyRaw.snd.comp PolyRaw.fst :
    PolyRaw (fun q : RowInput => q.2.1)))
  have hm := poly_filter (p := fun (q : RowInput) j => !decide (q.2.1 < j))
    (PolyRaw.fst.comp poly_slots) (PolyRaw.boolOp (fun b _ => !b) hmark hmark)
  have hv := poly_filter (p := fun (q : RowInput) j => !q.2.2.2 || !decide (j = q.2.2.1))
    (PolyRaw.fst.comp poly_variables) (PolyRaw.boolOp (fun a b => !a || !b) hs hvar)
  exact (PolyRaw.append (PolyRaw.const (anchor 2))
    (PolyRaw.append ht (PolyRaw.append (poly_labels 5 hm) (poly_labels 7 hv)))).congr
      (fun q => by simp only [rightRow, ← decide_not, Nat.not_lt, ne_eq])

private theorem poly_pairs : PolyRaw pairs :=
  PolyRaw.listFlatMap (h := fun l : List ℕ => l) (f := fun l x => l.map fun y => [x, y])
    PolyRaw.id (PolyRaw.listMap (h := fun q : List ℕ × ℕ => q.1)
      (f := fun q y => [q.2, y]) PolyRaw.fst
      (PolyRaw.cons (PolyRaw.fst.comp PolyRaw.snd) (PolyRaw.singleton PolyRaw.snd)))

private theorem poly_rows : PolyRaw rows := by
  have hrows : PolyRaw (fun q : (Input × (CNFClause × ℕ)) × (ℕ × Bool) =>
      [leftRow q.1.1 q.1.2.2 q.2, rightRow q.1.1 q.1.2.2 q.2]) := by
    have h : PolyRaw (fun q : (Input × (CNFClause × ℕ)) × (ℕ × Bool) =>
        (q.1.1, q.1.2.2, q.2)) :=
      PolyRaw.pair (PolyRaw.fst.comp PolyRaw.fst)
        (PolyRaw.pair (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.snd)) PolyRaw.snd)
    exact PolyRaw.cons (h.comp poly_leftRow) (PolyRaw.singleton (h.comp poly_rightRow))
  have hlarge := PolyRaw.listFlatMap
    (h := fun i : Input => (clauses i).zipIdx)
    (f := fun i q => q.1.flatMap fun l => [leftRow i q.2 l, rightRow i q.2 l])
    (poly_clauses.comp PolyRaw.zipIdx)
    (PolyRaw.listFlatMap (h := fun q : Input × (CNFClause × ℕ) => q.2.1)
      (f := fun q l => [leftRow q.1 q.2.2 l, rightRow q.1 q.2.2 l])
      (PolyRaw.snd.comp PolyRaw.fst) hrows)
  have hsmall (a b : ℕ) {f : Input → List ℕ} (hf : PolyRaw f) :
      PolyRaw (fun i => (f i).map fun j => [label a j, label b j]) :=
    PolyRaw.listMap (f := fun _ j => [label a j, label b j]) hf
      (PolyRaw.cons (poly_label a PolyRaw.snd) (PolyRaw.singleton (poly_label b PolyRaw.snd)))
  exact PolyRaw.append (PolyRaw.const [anchor 3]) (PolyRaw.append hlarge
    (PolyRaw.append (poly_leftClique.comp poly_pairs) (PolyRaw.append (poly_rightClique.comp
      poly_pairs) (PolyRaw.append (hsmall 4 5 poly_slots) (hsmall 6 7 poly_variables)))))

private theorem poly_instanceOf : PolyRaw instanceOf :=
  PolyRaw.pair (PolyRaw.natMul (PolyRaw.const 8)
    (PolyRaw.natAdd (PolyRaw.natAdd PolyRaw.fst (poly_clauses.comp PolyRaw.length))
      (PolyRaw.const 7))) poly_rows

private def valid (i : Input) : Bool :=
  i.2.all fun c => (decide (c.length = 3) &&
    (c.all fun l => decide (l.1 < i.1))) &&
    ((c.all Prod.snd) || (c.all fun l => !l.2))

private theorem valid_iff (i : Input) : valid i = true ↔ MonotoneThreeSat.WellFormed i := by
  simp [valid, MonotoneThreeSat.WellFormed, List.all_eq_true, and_assoc]

private theorem poly_valid : PolyRaw valid := by
  let α := Input × CNFClause
  let β := α × (ℕ × Bool)
  have hlen : PolyRaw (fun q : α => decide (q.2.length = 3)) :=
    (PolyRaw.pair (PolyRaw.snd.comp PolyRaw.length) (PolyRaw.const 3)).comp PolyRaw.natEq
  have hl : PolyRaw (fun q : β => decide (q.2.1 < q.1.1.1)) :=
    (PolyRaw.pair (PolyRaw.snd.comp PolyRaw.fst)
      (PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.fst))).comp PolyRaw.natLt
  have hs : PolyRaw (fun q : β => q.2.2) := PolyRaw.snd.comp PolyRaw.snd
  have hv := poly_all (f := fun q : α => q.2) (p := fun q l => decide (l.1 < q.1.1)) PolyRaw.snd hl
  have hp := poly_all (f := fun q : α => q.2) (p := fun _ l => l.2) PolyRaw.snd hs
  have hn := poly_all (f := fun q : α => q.2) (p := fun _ l => !l.2)
    PolyRaw.snd (PolyRaw.boolOp (fun b _ => !b) hs hs)
  exact poly_all (f := fun i : Input => i.2)
    (p := fun i c => (decide (c.length = 3) &&
      (c.all fun l => decide (l.1 < i.1))) && ((c.all Prod.snd) || (c.all fun l => !l.2)))
    PolyRaw.snd (PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·) hlen hv)
      (PolyRaw.boolOp (· || ·) hp hn))

private def rejected : GeneralizedHypertreeWidthThreeInstance := (0, [[0]])

private def checkedInstance (i : Input) : GeneralizedHypertreeWidthThreeInstance :=
  if valid i then instanceOf i else rejected

private def reduction (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := Input) x).elim rejected checkedInstance)

private theorem poly_reduction : Cslib.Complexity.IsPolyTime reduction :=
  (PolyRaw.decodeElim
    (polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_list
      (polyCanonical_prod polyCanonical_nat polyCanonical_bool))))
    (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_list
      (FrameLoop.polyDecodable_list
        (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_bool))))
    (PolyRaw.ite poly_valid poly_instanceOf (PolyRaw.const rejected)) rejected).comp
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

private theorem reduction_correct (x : List Bool) :
    MonotoneThreeSat.monotoneThreeSatDec x = generalizedHypertreeWidthThreeDec (reduction x) := by
  have hno : ¬ WellFormed rejected := fun h =>
    Nat.lt_irrefl 0 (h [0] (by simp [rejected]) 0 (by simp))
  cases hx : bitDecode (α := Input) x with
  | none =>
    simp [MonotoneThreeSat.monotoneThreeSatDec, generalizedHypertreeWidthThreeDec, reduction,
      hx, bitDecode_bitEncode, hno]
  | some i =>
    by_cases hw : MonotoneThreeSat.WellFormed i
    · have hv := (valid_iff i).mpr hw
      simp only [MonotoneThreeSat.monotoneThreeSatDec, generalizedHypertreeWidthThreeDec,
        reduction, hx, Option.elim_some, checkedInstance, hv, ite_true, bitDecode_bitEncode]
      exact decide_eq_decide.mpr (by simp [hw, instanceOf_wellFormed hw, rows_correct hw])
    · have hv : valid i = false := Bool.eq_false_iff.mpr (mt (valid_iff i).mp hw)
      simp [MonotoneThreeSat.monotoneThreeSatDec, generalizedHypertreeWidthThreeDec, reduction,
        checkedInstance, hx, bitDecode_bitEncode, hv, hw, hno]

/-- **SAT reduces to GENERALIZED HYPERTREE WIDTH AT MOST 3.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Gottlob, Miklós and Schwentick (2009); Fischl, Gottlob and
Pichler (2018), Section 1. -/
public theorem satDec_polyManyOneRed_generalizedHypertreeWidthThree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec generalizedHypertreeWidthThreeDec := by
  exact (MonotoneThreeSat.monotoneThreeSat_npComplete.2 _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
      ⟨reduction, poly_reduction, reduction_correct⟩

end MetaMathlibExt.Complexity.NPComplete.GeneralizedHypertreeWidthThree
