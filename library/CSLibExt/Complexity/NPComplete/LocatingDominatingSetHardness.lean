/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.LocatingDominatingSetDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import Mathlib.Data.Finset.Fin
import Mathlib.Data.List.Sigma

/-!
# SAT reduces to LOCATING-DOMINATING SET

We start with the loopless edge lists produced by the SAT-to-3-COLOR reduction. Replace each
vertex by a triangle of colors, linking like colors across each edge. A cover of two vertices
per triangle leaves out exactly one color at each vertex, giving a proper coloring.

To test this cover, every choice and every edge occurrence gets a port with its own marker and
a leaf on the marker. A selected marker identifies the block but not the port versus the leaf.
A common extra marker distinguishes choice ports from their leaves; for an edge port, a selected
endpoint must do so. Conversely, after reserving one selection per marker-leaf pair, each
uncovered edge must spend an extra selection in its own block, which can pay for an endpoint.

The construction here works even with repeated source edges. To compute the output bits we
iterate a polynomial-time step on a padded string, emitting one block per index. The padding
allows a variable number of bits per block without increasing the state length.
-/

namespace MetaMathlibExt.Complexity.NPComplete.LocatingDominatingSet

open Cslib.Complexity.Karp
open MetaMathlibExt.BitstringEncoding

private abbrev Edges := List (ℕ × ℕ)

/-! ### From colorings to covers -/

private def triangle (i : ℕ) : Edges :=
  [(3 * i, 3 * i + 1), (3 * i, 3 * i + 2), (3 * i + 1, 3 * i + 2)]

private def links (e : ℕ × ℕ) : Edges :=
  [(3 * e.1, 3 * e.2), (3 * e.1 + 1, 3 * e.2 + 1), (3 * e.1 + 2, 3 * e.2 + 2)]

private def tests (n : ℕ) (es : Edges) : Edges :=
  (List.range n).flatMap triangle ++ es.flatMap links

private def Valid (m : ℕ) (ts : Edges) : Prop :=
  ∀ e ∈ ts, e.1 < m ∧ e.2 < m ∧ e.1 ≠ e.2

private def HasCover (m k : ℕ) (ts : Edges) : Prop :=
  ∃ C : Finset ℕ, C ⊆ Finset.range m ∧ C.card ≤ k ∧ ∀ e ∈ ts, e.1 ∈ C ∨ e.2 ∈ C

private theorem tests_valid {n : ℕ} {es : Edges} (h : Valid n es) :
    Valid (3 * n) (tests n es) := by
  rintro ⟨x, y⟩ hxy
  simp only [tests, List.mem_append, List.mem_flatMap, List.mem_range] at hxy
  rcases hxy with ⟨i, hi, he⟩ | ⟨e, he, hxy⟩
  · simp only [triangle, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
    dsimp only
    omega
  · have := h e he
    simp only [links, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hxy
    dsimp only
    omega

private theorem cover_of_coloring {n : ℕ} {es : Edges} (h : Valid n es)
    {c : ℕ → Fin 3} (hc : ColProper c es) : HasCover (3 * n) (2 * n) (tests n es) := by
  let f (i : ℕ) := 3 * i + (c i).val
  have hf : Function.Injective f := by
    intro i j he
    unfold f at he
    omega
  let D := (Finset.range n).image f
  have hd : D ⊆ Finset.range (3 * n) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    simp only [Finset.mem_range, f] at hi ⊢
    omega
  refine ⟨Finset.range (3 * n) \ D, Finset.sdiff_subset, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset hd, Finset.card_range, Finset.card_image_of_injective _ hf,
      Finset.card_range]
    omega
  intro e he
  obtain ⟨hx, hy, hne⟩ := tests_valid h e he
  simp only [Finset.mem_sdiff, Finset.mem_range, hx, hy, true_and]
  by_contra! hn
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hn.1
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hn.2
  unfold f at hi hj
  rcases List.mem_append.mp he with h₁ | h₂
  · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp h₁
    have hbounds : 3 * v ≤ e.1 ∧ e.1 < 3 * v + 3 ∧ 3 * v ≤ e.2 ∧ e.2 < 3 * v + 3 := by
      simp only [triangle, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl <;> dsimp only <;> omega
    have hij : i = j := by omega
    subst j
    omega
  · obtain ⟨a, ha, hv⟩ := List.mem_flatMap.mp h₂
    apply hc a ha
    have hb : 3 * a.1 ≤ e.1 ∧ e.1 < 3 * a.1 + 3 ∧ 3 * a.2 ≤ e.2 ∧ e.2 < 3 * a.2 + 3 ∧
        e.1 + 3 * a.2 = e.2 + 3 * a.1 := by
      simp only [links, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl <;> dsimp only <;> omega
    have ha₁ : a.1 = i := by omega
    have ha₂ : a.2 = j := by omega
    rw [ha₁, ha₂]
    exact Fin.ext (by omega)

private theorem coloring_of_cover {n : ℕ} {es : Edges} (h : Valid n es)
    (hc : HasCover (3 * n) (2 * n) (tests n es)) : ∃ c, ColProper c es := by
  obtain ⟨C, hC, hk, he⟩ := hc
  let D := Finset.range (3 * n) \ C
  have hd (x : ℕ) (hx : x ∈ D) : x < 3 * n ∧ x ∉ C := by
    simpa [D] using hx
  have hinj : Set.InjOn (fun x => x / 3) (D : Set ℕ) := by
    intro x hx y hy hxy
    obtain ⟨h₁, h₂⟩ := hd x hx
    obtain ⟨h₃, h₄⟩ := hd y hy
    let i := x / 3
    have hi : i ∈ List.range n := List.mem_range.mpr (by unfold i; omega)
    have ht (a) (ha : a ∈ triangle i) := he a
      (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, hi, ha⟩))
    have h01 := ht (3 * i, 3 * i + 1) (by simp [triangle])
    have h02 := ht (3 * i, 3 * i + 2) (by simp [triangle])
    have h12 := ht (3 * i + 1, 3 * i + 2) (by simp [triangle])
    dsimp only at h01 h02 h12 hxy
    have hx' : x = 3 * i ∨ x = 3 * i + 1 ∨ x = 3 * i + 2 := by unfold i; omega
    have hy' : y = 3 * i ∨ y = 3 * i + 1 ∨ y = 3 * i + 2 := by unfold i; omega
    grind
  have hi : D.image (· / 3) = Finset.range n := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      have := hd x hx
      exact Finset.mem_range.mpr (by omega)
    · rw [Finset.card_image_of_injOn hinj, Finset.card_range, Finset.card_sdiff_of_subset hC,
        Finset.card_range]
      omega
  have pick (i : ℕ) : ∃ a : Fin 3, i < n → 3 * i + a.val ∉ C := by
    by_cases hlt : i < n
    · obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp (hi.symm ▸ Finset.mem_range.mpr hlt :
        i ∈ D.image (· / 3))
      refine ⟨⟨x % 3, by omega⟩, fun _ => ?_⟩
      rw [show 3 * i + (⟨x % 3, by omega⟩ : Fin 3).val = x by dsimp only; omega]
      exact (hd x hx).2
    · exact ⟨0, fun h => (hlt h).elim⟩
  choose c hmiss using pick
  refine ⟨c, fun e hem heq => ?_⟩
  obtain ⟨hu, hv, -⟩ := h e hem
  have hm (a : Fin 3) : (3 * e.1 + a.val, 3 * e.2 + a.val) ∈ links e := by
    simp only [links, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
    omega
  have hh := he _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, hem, hm (c e.1)⟩))
  exact (hmiss _ hv) (heq ▸ hh.resolve_left (hmiss _ hu))

/-! ### A private marker for each port -/

private def mark (j : ℕ) := 3 * j
private def leaf (j : ℕ) := 3 * j + 1
private def port (i : ℕ) := 3 * i + 2

private def wires (j : ℕ) (e : ℕ × ℕ) : Edges :=
  [(port j, port e.1), (port j, port e.2)]

-- Marker zero is common to all choice ports. The others belong to individual ports.
private def edges (m : ℕ) (ts : Edges) : Edges :=
  (List.range (m + ts.length + 1)).map (fun j => (leaf j, mark j)) ++
  (List.range (m + ts.length)).map (fun i => (mark (i + 1), port i)) ++
  (List.range m).map (fun i => (port i, mark 0)) ++
  ts.zipIdx.flatMap (fun p => wires (m + p.2) p.1)

private def target (m k : ℕ) (ts : Edges) : LocatingDominatingSetInstance :=
  (3 * (m + ts.length) + 2, edges m ts, m + ts.length + 1 + k)

private theorem mem_edges {m x y : ℕ} {ts : Edges} :
    (x, y) ∈ edges m ts ↔
      (∃ j ≤ m + ts.length, x = leaf j ∧ y = mark j) ∨
      (∃ i < m + ts.length, x = mark (i + 1) ∧ y = port i) ∨
      (∃ i < m, x = port i ∧ y = mark 0) ∨
      ∃ i e, ts[i]? = some e ∧ x = port (m + i) ∧ (y = port e.1 ∨ y = port e.2) := by
  simp only [edges, List.mem_append, List.mem_map, List.mem_range, Nat.lt_succ_iff,
    Prod.mk.injEq, List.mem_flatMap, Prod.exists, List.mem_zipIdx_iff_getElem?,
    wires, List.mem_cons, List.not_mem_nil, or_false]
  grind

private theorem descending {m : ℕ} {ts : Edges} (h : Valid m ts) {x y : ℕ}
    (hxy : (x, y) ∈ edges m ts) : y < x ∧ x < 3 * (m + ts.length) + 2 := by
  rcases mem_edges.mp hxy with ⟨j, hj, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ |
    ⟨i, e, he, rfl, hy⟩
  · unfold leaf mark; omega
  · unfold mark port; omega
  · unfold mark port; omega
  · have := h e (List.mem_of_getElem? he)
    obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.mp he
    rcases hy with rfl | rfl <;> unfold port <;> omega

private theorem wires_nodup {m : ℕ} {ts : Edges} (h : Valid m ts) :
    (ts.zipIdx.flatMap fun p => wires (m + p.2) p.1).Nodup := by
  rw [List.nodup_flatMap]
  constructor
  · rintro ⟨e, i⟩ hi
    have := (h e (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hi))).2.2
    simp [wires, port, this]
  · have hn := List.nodup_zipIdx_map_snd ts
    rw [List.Nodup, List.pairwise_map] at hn
    apply hn.imp
    rintro ⟨e, i⟩ ⟨f, j⟩ hij
    dsimp only at hij
    apply List.disjoint_left.mpr
    rintro ⟨x, y⟩ hx hy
    simp only [wires, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, port] at hx hy
    omega

private theorem edges_nodup {m : ℕ} {ts : Edges} (h : Valid m ts) : (edges m ts).Nodup := by
  unfold edges
  rw [List.nodup_append, List.nodup_append, List.nodup_append]
  refine ⟨⟨⟨List.nodup_range.map ?_, List.nodup_range.map ?_, ?_⟩,
    List.nodup_range.map ?_, ?_⟩, wires_nodup h, ?_⟩
  · intro i j hij; simpa [leaf, mark] using hij
  · intro i j hij; simpa [port, mark] using hij
  · intro a ha b hb heq
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
    simp only [Prod.mk.injEq, leaf, mark, port] at heq
    omega
  · intro i j hij; simpa [port] using hij
  · intro a ha b hb heq
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
    simp only [List.mem_append, List.mem_map] at ha
    rcases ha with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩ <;>
      simp only [Prod.mk.injEq, leaf, mark, port] at heq <;> omega
  · intro a ha b hb heq
    obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hb
    simp only [List.mem_append, List.mem_map] at ha
    simp only [wires, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases ha with (⟨j, _, rfl⟩ | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩ <;>
      rcases hp with rfl | rfl <;> simp only [Prod.mk.injEq, leaf, mark, port] at heq <;> omega

private theorem target_wellFormed {m : ℕ} {ts : Edges} (h : Valid m ts) (k : ℕ) :
    WellFormed (target m k ts) := by
  refine ⟨edges_nodup h, ?_⟩
  rintro ⟨x, y⟩ he
  obtain ⟨hy, hx⟩ := descending h he
  exact ⟨hx, hy.trans hx, ne_of_gt hy, fun he' => hy.asymm (descending h he').1⟩

private def Touch (m : ℕ) (ts : Edges) (x y : ℕ) : Prop :=
  (x, y) ∈ edges m ts ∨ (y, x) ∈ edges m ts

private theorem touch_symm {m x y : ℕ} {ts : Edges} : Touch m ts x y ↔ Touch m ts y x := or_comm

private theorem adj_iff {m k : ℕ} {ts : Edges} (h : Valid m ts)
    (x y : Fin (target m k ts).1) : (Graph (target m k ts)).Adj x y ↔ Touch m ts x y := by
  rw [Graph, edgeGraph, SimpleGraph.fromRel_adj]
  refine ⟨And.right, fun ht => ⟨?_, ht⟩⟩
  rintro rfl
  exact (descending h (ht.elim id id)).1.false

private theorem touch_leaf {m j x : ℕ} {ts : Edges} (hj : j ≤ m + ts.length) :
    Touch m ts (leaf j) x ↔ x = mark j := by
  constructor
  · rintro (he | he) <;>
      rcases mem_edges.mp he with ⟨a, _, ha, hb⟩ | ⟨a, _, ha, hb⟩ | ⟨a, _, ha, hb⟩ |
        ⟨i, e, _, ha, hb⟩ <;> simp only [leaf, mark, port] at ha hb ⊢ <;> omega
  · rintro rfl
    exact Or.inl (mem_edges.mpr (.inl ⟨j, hj, rfl, rfl⟩))

private theorem touch_mark {m i x : ℕ} {ts : Edges} (hi : i < m + ts.length) :
    Touch m ts (mark (i + 1)) x ↔ x = leaf (i + 1) ∨ x = port i := by
  constructor
  · rintro (he | he) <;>
      rcases mem_edges.mp he with ⟨a, _, ha, hb⟩ | ⟨a, _, ha, hb⟩ | ⟨a, _, ha, hb⟩ |
        ⟨j, e, _, ha, hb⟩ <;> simp only [leaf, mark, port] at ha hb ⊢ <;> omega
  · rintro (rfl | rfl)
    · exact Or.inr (mem_edges.mpr (.inl ⟨_, hi, rfl, rfl⟩))
    · exact Or.inl (mem_edges.mpr (.inr (.inl ⟨_, hi, rfl, rfl⟩)))

private theorem touch_test {m i x : ℕ} {ts : Edges} {e : ℕ × ℕ} (h : Valid m ts)
    (he : ts[i]? = some e) : Touch m ts (port (m + i)) x ↔
      x = mark (m + i + 1) ∨ x = port e.1 ∨ x = port e.2 := by
  constructor
  · rintro (hx | hx) <;>
      rcases mem_edges.mp hx with ⟨a, ha, hx, hy⟩ | ⟨a, ha, hx, hy⟩ | ⟨a, ha, hx, hy⟩ |
        ⟨j, f, hf, hx, hy⟩ <;> simp only [leaf, mark, port] at hx hy ⊢ <;> try omega
    · have hij : i = j := by omega
      subst j
      rw [he] at hf
      cases hf
      omega
    · have := h f (List.mem_of_getElem? hf)
      omega
  · rintro (rfl | hx)
    · have hi := (List.getElem?_eq_some_iff.mp he).choose
      exact touch_symm.mpr ((touch_mark (by omega)).mpr (.inr rfl))
    · exact Or.inl (mem_edges.mpr (.inr (.inr (.inr ⟨i, e, he, rfl, hx⟩))))

-- Work on natural-number labels, restricting all witnesses to the vertex range.
private def Located (m : ℕ) (ts : Edges) (S : Finset ℕ) : Prop :=
  (∀ x < 3 * (m + ts.length) + 2, x ∉ S → ∃ y ∈ S, Touch m ts x y) ∧
  ∀ x < 3 * (m + ts.length) + 2, ∀ y < 3 * (m + ts.length) + 2, x ∉ S → y ∉ S →
    (∀ z ∈ S, Touch m ts x z ↔ Touch m ts y z) → x = y

private theorem feasible_iff {m k : ℕ} {ts : Edges} (h : Valid m ts) :
    LocatingDominatingSetFeasible (target m k ts) ↔
      ∃ S : Finset ℕ, (∀ x ∈ S, x < 3 * (m + ts.length) + 2) ∧
        S.card ≤ m + ts.length + 1 + k ∧ Located m ts S := by
  let I := target m k ts
  constructor
  · rintro ⟨D, hk, hdom, hsep⟩
    let S := D.image Fin.val
    have hm (v : Fin I.1) : v.val ∈ S ↔ v ∈ D := by
      rw [Finset.mem_image]
      exact ⟨fun ⟨a, ha, heq⟩ => Fin.ext heq ▸ ha, fun hv => ⟨v, hv, rfl⟩⟩
    refine ⟨S, ?_, Finset.card_image_le.trans hk, ?_, ?_⟩
    · intro x hx
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
      exact v.isLt
    · intro x hx hn
      let v : Fin I.1 := ⟨x, hx⟩
      obtain ⟨u, hu, hadj⟩ := (hdom v).resolve_left (fun hv => hn ((hm v).mpr hv))
      exact ⟨u.val, (hm u).mpr hu, (adj_iff h _ _).mp hadj.symm⟩
    · intro x hx y hy hnx hny heq
      let u : Fin I.1 := ⟨x, hx⟩
      let v : Fin I.1 := ⟨y, hy⟩
      by_contra hne
      apply hsep u v (fun hu => hnx ((hm u).mpr hu)) (fun hv => hny ((hm v).mpr hv))
        (fun huv => hne (congrArg Fin.val huv))
      ext z
      simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, Finset.mem_coe, adj_iff h]
      exact and_congr_left fun hz => heq z.val ((hm z).mpr hz)
  · rintro ⟨S, hb, hk, hd, hs⟩
    change ∀ x ∈ S, x < (target m k ts).1 at hb
    refine ⟨S.attachFin hb, (Finset.card_attachFin S hb).le.trans hk, ?_, ?_⟩
    · intro x
      by_cases hx : x.val ∈ S
      · exact Or.inl ((Finset.mem_attachFin hb).mpr hx)
      obtain ⟨y, hy, ht⟩ := hd x.val x.isLt hx
      exact Or.inr ⟨⟨y, hb _ hy⟩, (Finset.mem_attachFin hb).mpr hy,
        ((adj_iff h _ _).mpr ht).symm⟩
    · intro x y hx hy hne heq
      apply hne
      apply Fin.ext
      apply hs x.val x.isLt y.val y.isLt (mt (Finset.mem_attachFin hb).mpr hx)
        (mt (Finset.mem_attachFin hb).mpr hy)
      intro z hz
      let w : Fin I.1 := ⟨z, hb z hz⟩
      have hw : w ∈ S.attachFin hb := (Finset.mem_attachFin hb).mpr hz
      have hh := Set.ext_iff.mp heq w
      simpa only [Set.mem_inter_iff, Finset.mem_coe, hw, and_true, SimpleGraph.mem_neighborSet,
        adj_iff h] using hh

private theorem located_of_cover {m k : ℕ} {ts : Edges} (h : Valid m ts)
    (hc : HasCover m k ts) : LocatingDominatingSetFeasible (target m k ts) := by
  obtain ⟨C, hC, hk, hhit⟩ := hc
  let b := m + ts.length
  let S := (Finset.range (b + 1)).image mark ∪ C.image port
  have hm (j : ℕ) (hj : j ≤ b) : mark j ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩)
  have classify (x : ℕ) (hx : x < 3 * b + 2) (hn : x ∉ S) :
      (∃ j ≤ b, x = leaf j) ∨ ∃ i < b, x = port i := by
    by_cases h0 : x % 3 = 0
    · exfalso
      apply hn
      rw [show x = mark (x / 3) by unfold mark; omega]
      exact hm _ (by omega)
    by_cases h1 : x % 3 = 1
    · exact .inl ⟨x / 3, by omega, by unfold leaf; omega⟩
    · exact .inr ⟨x / 3, by omega, by unfold port; omega⟩
  -- Every port sees something besides its marker: marker zero or a chosen endpoint.
  have extra (i : ℕ) (hi : i < b) : ∃ z ∈ S, Touch m ts (port i) z ∧ z ≠ mark (i + 1) := by
    by_cases hlt : i < m
    · exact ⟨mark 0, hm _ (Nat.zero_le _), .inl (mem_edges.mpr (.inr (.inr (.inl
        ⟨i, hlt, rfl, rfl⟩)))), by unfold mark; omega⟩
    have hi' : i - m < ts.length := by unfold b at hi; omega
    let e := ts[i - m]
    have he : ts[i - m]? = some e := List.getElem?_eq_getElem hi'
    obtain ⟨a, ha, ha'⟩ : ∃ a ∈ C, a = e.1 ∨ a = e.2 := by
      rcases hhit e (List.mem_of_getElem? he) with hl | hr
      · exact ⟨_, hl, .inl rfl⟩
      · exact ⟨_, hr, .inr rfl⟩
    refine ⟨port a, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩), ?_,
      by unfold port mark; omega⟩
    have hh := (touch_test (x := port a) h he).mpr (by rcases ha' with rfl | rfl <;> simp)
    rwa [Nat.add_sub_of_le (by omega : m ≤ i)] at hh
  have unique (i x : ℕ) (hi : i < b) (heq : ∀ z ∈ S, Touch m ts (port i) z ↔ Touch m ts x z) :
      port i = x := by
    have ht := (heq _ (hm (i + 1) hi)).mp (touch_symm.mpr ((touch_mark hi).mpr (.inr rfl)))
    rcases (touch_mark hi).mp (touch_symm.mp ht) with rfl | rfl
    · obtain ⟨z, hz, ht', hn⟩ := extra i hi
      exact (hn ((touch_leaf hi).mp ((heq z hz).mp ht'))).elim
    · rfl
  apply (feasible_iff h).mpr
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hl | hr
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hl
      simp only [Finset.mem_range, b] at hj
      unfold mark
      omega
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
      have := Finset.mem_range.mp (hC hi)
      unfold port
      omega
  · exact (Finset.card_union_le _ _).trans (Nat.add_le_add
      (Finset.card_image_le.trans (Finset.card_range _).le) (Finset.card_image_le.trans hk))
  · intro x hx hn
    rcases classify x hx hn with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩
    · exact ⟨mark j, hm j hj, (touch_leaf hj).mpr rfl⟩
    · exact ⟨mark (i + 1), hm _ hi, touch_symm.mpr ((touch_mark hi).mpr (.inr rfl))⟩
  · intro x hx y hy hnx hny heq
    rcases classify x hx hnx with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩
    · rcases classify y hy hny with ⟨l, hl, rfl⟩ | ⟨i, hi, rfl⟩
      · have hh := (touch_leaf hl).mp ((heq _ (hm _ hj)).mp ((touch_leaf hj).mpr rfl))
        unfold mark at hh
        unfold leaf
        omega
      · exact (unique i _ hi fun z hz => (heq z hz).symm).symm
    · exact unique i y hi heq

-- When neither endpoint is selected, the test port and its leaf see the same selected
-- neighbors, so at least one must be selected. If the port is not selected, domination
-- of the port also forces its marker.
private theorem test_cost {m i : ℕ} {ts : Edges} {S : Finset ℕ} {e : ℕ × ℕ}
    (h : Valid m ts) (hs : Located m ts S) (he : ts[i]? = some e)
    (hu : port e.1 ∉ S) (hv : port e.2 ∉ S) :
    port (m + i) ∈ S ∨ (mark (m + i + 1) ∈ S ∧ leaf (m + i + 1) ∈ S) := by
  have hi := (List.getElem?_eq_some_iff.mp he).choose
  by_cases hp : port (m + i) ∈ S
  · exact .inl hp
  have hn (z) (hz : z ∈ S) : Touch m ts (port (m + i)) z ↔ z = mark (m + i + 1) := by
    rw [touch_test h he]
    exact or_iff_left (by rintro (rfl | rfl) <;> contradiction)
  obtain ⟨w, hw, hw'⟩ := hs.1 _ (by unfold port; omega) hp
  refine .inr ⟨(hn w hw).mp hw' ▸ hw, ?_⟩
  by_contra hl
  have := hs.2 _ (by unfold port; omega) _ (by unfold leaf; omega) hp hl
    (fun z hz => (hn z hz).trans (touch_leaf (by omega)).symm)
  unfold port leaf at this
  omega

private theorem cover_of_located {m k : ℕ} {ts : Edges} (h : Valid m ts)
    (hf : LocatingDominatingSetFeasible (target m k ts)) : HasCover m k ts := by
  obtain ⟨S, -, hk, hs⟩ := (feasible_iff h).mp hf
  let r (j : ℕ) := if mark j ∈ S then mark j else leaf j
  let R := (Finset.range (m + ts.length + 1)).image r
  have hr : R ⊆ S := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    have hle : j ≤ m + ts.length := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    unfold r
    split
    · assumption
    · rename_i hnot
      by_contra hl
      obtain ⟨z, hz, ht⟩ := hs.1 _ (by unfold leaf; omega) hl
      exact hnot ((touch_leaf hle).mp ht ▸ hz)
  have hinj : Function.Injective r := by
    intro i j heq
    unfold r mark leaf at heq
    split_ifs at heq <;> omega
  have hcard : (S \ R).card ≤ k := by
    rw [Finset.card_sdiff_of_subset hr, Finset.card_image_of_injective _ hinj, Finset.card_range]
    omega
  -- A spare choice port pays for that choice. A spare test port or its leaf pays for the
  -- first endpoint of its edge occurrence. Ignore anything outside the choice range.
  let pay (x : ℕ) :=
    let a := (x - 2) / 3
    if a < m then a else (ts[a - m]?.getD (0, 0)).1
  let C := ((S \ R).image pay).filter (· < m)
  have pays (x a : ℕ) (hx : x ∈ S) (hn : x ∉ R) (ha : a < m) (heq : pay x = a) : a ∈ C :=
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, hn⟩, heq⟩, ha⟩
  have hp (i : ℕ) : port i ∉ R := by
    intro hi
    obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hi
    unfold r mark leaf port at heq
    split at heq <;> omega
  have chosen (a : ℕ) (ha : a < m) (hmem : port a ∈ S) : a ∈ C := by
    apply pays _ _ hmem (hp _) ha
    simp [pay, port, ha]
  refine ⟨C, fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2,
    (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans hcard), ?_⟩
  intro e hem
  obtain ⟨hu, hv, -⟩ := h e hem
  by_cases h₁ : port e.1 ∈ S
  · exact Or.inl (chosen _ hu h₁)
  by_cases h₂ : port e.2 ∈ S
  · exact Or.inr (chosen _ hv h₂)
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hem
  have hi' : ts[i]? = some e := (List.getElem?_eq_getElem hi).trans (congrArg some he)
  have project (x : ℕ) (hx : (x - 2) / 3 = m + i) : pay x = e.1 := by
    simp [pay, hx, hi']
  left
  rcases test_cost h hs hi' h₁ h₂ with ht | ⟨hm, hl⟩
  · exact pays _ _ ht (hp _) hu (project _ (by unfold port; omega))
  · refine pays _ _ hl ?_ hu (project _ (by unfold leaf; omega))
    intro hbad
    obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hbad
    have hj : j = m + i + 1 := by
      unfold r mark leaf at heq
      split at heq <;> omega
    subst j
    simp only [r, ite_eq_left hm] at heq
    unfold leaf mark at heq
    omega

private theorem correct {n : ℕ} {es : Edges} (h : Valid n es) :
    col3Dec (encodeE n es) = locatingDominatingSetDec
      (bitEncode (target (3 * n) (2 * n) (tests n es))) := by
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, colorable_iff_exists_colProper h]
  simp only [locatingDominatingSetDec, bitDecode_bitEncode, decide_eq_true_eq,
    target_wellFormed (tests_valid h), true_and]
  constructor
  · rintro ⟨-, c, hc⟩
    exact located_of_cover (tests_valid h) (cover_of_coloring h hc)
  · exact fun hf => ⟨fun e he => ⟨(h e he).1, (h e he).2.1⟩,
      coloring_of_cover h (cover_of_located (tests_valid h) hf)⟩

/-! ### A polynomial-time loop emitting a string for each indexed edge -/

open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.ZipXor (isPolyTime_zipWith_xor)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

private abbrev Bits := List Bool
private def unary (i : ℕ) := List.replicate i false
private def frame (i : ℕ) := delimit (unary i)
private def pairFrames (e : ℕ × ℕ) := frame e.1 ++ frame e.2
private def rows (es : Edges) := es.flatMap pairFrames
private def input (i : ℕ) (es : Edges) := frame i ++ rows es

private theorem rows_cons (e : ℕ × ℕ) (es : Edges) :
    rows (e :: es) = frame e.1 ++ (frame e.2 ++ rows es) := by
  simp [rows, pairFrames, List.append_assoc]

private theorem rows_length (es : Edges) : es.length ≤ (rows es).length := by
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [rows_cons]
    simp only [frame, length_delimit, List.length_append, List.length_cons]
    omega

-- Write into a fixed capacity by zipping with zero bits. On a short enough payload this
-- only affects its padding. On arbitrary inputs it keeps iteration non-expanding.
private def fit (n : ℕ) (p : Bits) := List.zipWith xor (p ++ unary n) (unary n)

private theorem fit_length (n : ℕ) (p : Bits) : (fit n p).length = n := by
  simp [fit, unary]

private theorem fit_eq {n : ℕ} (p : Bits) (h : p.length ≤ n) :
    fit n p = p ++ unary (n - p.length) := by
  have hz (x : Bits) : List.zipWith xor x (unary x.length) = x := by
    induction x with
    | nil => rfl
    | cons b x ih =>
      change xor b false :: List.zipWith xor x (unary x.length) = _
      simp [ih]
  have hs : unary n = unary p.length ++ unary (n - p.length) := by
    simp [unary, List.replicate_append_replicate, Nat.add_sub_of_le h]
  change List.zipWith xor (p ++ unary n) (unary n) = _
  conv_lhs => arg 3; rw [hs]
  rw [List.zipWith_append (by simp [unary]), hz]
  simp [unary, List.zipWith_replicate]

-- The unpadded part consists of three fields: index, unread pairs, result so far.
private def state (i : ℕ) (es : Edges) (out : Bits) :=
  frame i ++ (delimit (rows es) ++ delimit out)

private def readOut (z : Bits) := firstFrame (afterFrame (afterFrame z))

private def step (f : Bits → Bits) (z : Bits) : Bits :=
  let i := firstFrame z
  let r := firstFrame (afterFrame z)
  if r.isEmpty then z else
    fit z.length (delimit (false :: i) ++ (delimit (afterFrame (afterFrame r)) ++
      delimit (readOut z ++ f (delimit i ++ r))))

private theorem polyStep {f : Bits → Bits} (hf : IsPolyTime f) : IsPolyTime (step f) := by
  have hI : IsPolyTime (fun z : Bits => z) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hu : IsPolyTime (fun z : Bits => unary z.length) := by
    simpa only [Polynomial.eval_X, unary] using polySize Polynomial.X
  have hr := polyAfterFrame.comp polyFirstFrame
  have ho := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have hw := polyPack (polyAppend (polyConst [false]) polyFirstFrame)
    (polyPack ((hr.comp polyAfterFrame).comp polyAfterFrame)
      ((polyAppend ho ((polyPack polyFirstFrame hr).comp hf)).comp polyDelimit))
  exact polyIte (hr.comp polyIsEmpty) hI
    ((polyPair (polyAppend hw hu) hu).comp isPolyTime_zipWith_xor)

private def emit (g : ℕ → ℕ × ℕ → Bits) (i : ℕ) (es : Edges) : Bits :=
  es.zipIdx.flatMap fun p => g (i + p.2) p.1

private theorem emit_cons (g : ℕ → ℕ × ℕ → Bits) (i : ℕ) (e : ℕ × ℕ) (es : Edges) :
    emit g i (e :: es) = g i e ++ emit g (i + 1) es := by
  simp only [emit, List.zipIdx_cons, List.flatMap_cons, Nat.add_zero]
  rw [List.zipIdx_succ, List.flatMap_map]
  simp [Nat.add_assoc, Nat.add_comm 1]

private theorem step_cons (f : Bits → Bits) (i : ℕ) (e : ℕ × ℕ) (es : Edges) (out pad : Bits) :
    step f (state i (e :: es) out ++ pad) =
      fit (state i (e :: es) out ++ pad).length
        (state (i + 1) es (out ++ f (input i (e :: es)))) := by
  have hn : (rows (e :: es)).isEmpty = false := by
    have := rows_length (e :: es)
    cases h : rows (e :: es)
    · rw [h] at this; simp at this
    · rfl
  have hd : afterFrame (afterFrame (rows (e :: es))) = rows es := by
    rw [rows_cons, frame, frame, afterFrame_delimit, afterFrame_delimit]
  simp only [step, state, frame, readOut, List.append_assoc, firstFrame_delimit,
    afterFrame_delimit, hn, Bool.false_eq_true, ↓reduceIte, hd, input, unary,
    List.replicate_succ]

-- The framed index grows by two bits when a pair of frames (at least two bits) is consumed.
-- Thus the input to `f` stays within `B`; reserve twice its output bound per remaining row.
private theorem loop {f : Bits → Bits} {g : ℕ → ℕ × ℕ → Bits}
    (hf : ∀ i e es, f (input i (e :: es)) = g i e) (B L : ℕ)
    (hb : ∀ x : Bits, x.length ≤ B → (f x).length ≤ L) (es : Edges)
    (i t : ℕ) (out pad : Bits) (hi : (input i es).length ≤ B)
    (ht : es.length ≤ t) (hp : es.length * (2 * L) ≤ pad.length) :
    readOut ((step f)^[t] (state i es out ++ pad)) = out ++ emit g i es := by
  induction es generalizing i t out pad with
  | nil =>
    have hfix : step f (state i [] out ++ pad) = state i [] out ++ pad := by
      simp [step, state, frame, rows, List.append_assoc]
    rw [Function.iterate_fixed hfix]
    simp [readOut, state, frame, List.append_assoc, emit]
  | cons e es ih =>
    cases t with
    | zero => simp at ht
    | succ t =>
      have hf' := hb _ hi
      have hi' : (input (i + 1) es).length ≤ B := by
        simp only [input, rows_cons, frame, length_delimit, unary, List.length_replicate,
          List.length_append] at hi ⊢
        omega
      have room : (state (i + 1) es (out ++ f (input i (e :: es)))).length +
          es.length * (2 * L) ≤ (state i (e :: es) out ++ pad).length := by
        rw [List.length_cons, Nat.succ_mul] at hp
        simp only [state, rows_cons, frame, length_delimit, unary, List.length_replicate,
          List.length_append]
        omega
      rw [Function.iterate_succ_apply, step_cons, fit_eq _ (by omega), ih _ _ _ _ hi'
        (Nat.le_of_succ_le_succ ht) (by rw [unary, List.length_replicate]; omega)]
      rw [hf, List.append_assoc, emit_cons]

-- A single step can read the index and the next pair, independently of the remaining pairs.
private def CanEmit (g : ℕ → ℕ × ℕ → Bits) : Prop :=
  ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ i e es, f (input i (e :: es)) = g i e

private theorem polyEmit {g : ℕ → ℕ × ℕ → Bits} (hg : CanEmit g) :
    ∃ F : Bits → Bits, IsPolyTime F ∧ ∀ i es, F (input i es) = emit g i es := by
  obtain ⟨f, hf, hg⟩ := hg
  obtain ⟨q, hq⟩ := hf.length_bound
  let p := Polynomial.X * (Polynomial.C 2 * q)
  let init := fun x : Bits => delimit (firstFrame x) ++ (delimit (afterFrame x) ++
    (delimit [] ++ unary (p.eval x.length)))
  have hinit : IsPolyTime init := polyPack polyFirstFrame (polyPack polyAfterFrame
    (polyAppend (polyConst (delimit [])) (polySize p)))
  have hit := (polyStep hf).iterate 0 fun z => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    dsimp only [step]
    split <;> simp [fit_length]
  have ho : IsPolyTime readOut := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  refine ⟨_, (hinit.comp hit).comp ho, fun i es => ?_⟩
  let x := input i es
  have hstart : init (input i es) = state i es [] ++ unary (p.eval x.length) := by
    simp [init, x, input, frame, state, List.append_assoc]
  simp only [Function.comp_apply, hstart]
  have hx : es.length ≤ x.length := by
    simp only [x, input, List.length_append]
    have := rows_length es
    omega
  apply loop hg x.length (q.eval x.length)
    (fun y hy => (hq y).trans (TM2Composition.eval_mono q hy)) es i _ [] _ le_rfl
  · rw [length_bitEncode_bits]
    have := rows_length es
    simp only [state, List.length_append, length_delimit]
    omega
  · simp only [unary, List.length_replicate, p, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C]
    exact Nat.mul_le_mul_right _ hx

/-! ### Compiling the edge templates -/

private theorem polyRange {f : ℕ → Bits} (h : CanEmit (fun i _ => f i)) :
    ∃ F : Bits → Bits, IsPolyTime F ∧ ∀ n, F (unary n) = (List.range n).flatMap f := by
  obtain ⟨G, hG, hg⟩ := polyEmit h
  have twice : IsPolyTime (fun z : Bits => unary (z.length + z.length)) := by
    convert polySize (Polynomial.X + Polynomial.X) using 2 with z
    simp [unary]
  refine ⟨_, (polyAppend (polyConst (frame 0)) twice).comp hG, fun n => ?_⟩
  let es : Edges := List.replicate n (0, 0)
  have hr : unary (n + n) = rows es := by
    unfold es
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show n + 1 + (n + 1) = n + n + 1 + 1 by omega, List.replicate_succ, rows_cons, ← ih]
      simp [frame, unary, List.replicate_succ, delimit]
  change G (frame 0 ++ unary ((unary n).length + (unary n).length)) = _
  rw [show (unary n).length = n by simp [unary], hr]
  rw [show frame 0 ++ rows es = input 0 es from rfl, hg]
  have hi := List.zipIdx_map_snd 0 es
  rw [show es.length = n by simp [es], ← List.range_eq_range'] at hi
  rw [← hi, List.flatMap_map]
  simp [emit]

private theorem polyUnary {f : Bits → Bits} (hf : IsPolyTime f) (a b : ℕ) :
    IsPolyTime (fun x => unary (a * (f x).length + b)) := by
  convert hf.comp (polySize (Polynomial.C a * Polynomial.X + Polynomial.C b)) using 2 with x
  simp [unary]

private theorem polyBinary {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun x => bitEncode (f x).length) := by
  have h := (hf.comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame
  convert h using 2 with x
  simp only [Function.comp_apply, BinaryNatEncoding.bitEncode_nat]
  simpa only [List.append_nil] using (firstFrame_delimit (Computability.encodeNat (f x).length)
    []).symm

-- Unary counts let each template compute vertex labels by affine transformations. `pair`
-- writes two such counts into the intermediate stream; `edge` writes a final binary entry.
private def CanCount (a : ℕ → ℕ × ℕ → ℕ) : Prop := CanEmit (fun i e => unary (a i e))

private theorem countIndex : CanCount (fun i _ => i) :=
  ⟨_, polyFirstFrame, by intros; simp [input, frame]⟩

private theorem countLeft : CanCount (fun _ e => e.1) :=
  ⟨_, polyAfterFrame.comp polyFirstFrame, by intros; simp [input, rows_cons, frame]⟩

private theorem countRight : CanCount (fun _ e => e.2) :=
  ⟨_, (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame,
    by intros; simp [input, rows_cons, frame]⟩

private theorem CanCount.affine {a : ℕ → ℕ × ℕ → ℕ} (ha : CanCount a) (b c : ℕ) :
    CanCount (fun i e => b * a i e + c) := by
  obtain ⟨f, hf, he⟩ := ha
  exact ⟨_, polyUnary hf b c, by intros; simp [he, unary]⟩

private theorem CanEmit.append {a b : ℕ → ℕ × ℕ → Bits} (ha : CanEmit a) (hb : CanEmit b) :
    CanEmit (fun i e => a i e ++ b i e) := by
  obtain ⟨f, hf, h₁⟩ := ha
  obtain ⟨g, hg, h₂⟩ := hb
  exact ⟨_, polyAppend hf hg, by intros; rw [h₁, h₂]⟩

private theorem CanCount.pair {a b : ℕ → ℕ × ℕ → ℕ} (ha : CanCount a) (hb : CanCount b) :
    CanEmit (fun i e => pairFrames (a i e, b i e)) := by
  obtain ⟨f, hf, h₁⟩ := ha
  obtain ⟨g, hg, h₂⟩ := hb
  exact ⟨_, polyPack hf (hg.comp polyDelimit), by intros; simp [h₁, h₂, pairFrames, frame]⟩

private def entry (e : ℕ × ℕ) := delimit (bitEncode e)

private theorem CanCount.edge {a b : ℕ → ℕ × ℕ → ℕ} (ha : CanCount a) (hb : CanCount b) :
    CanEmit (fun i e => entry (a i e, b i e)) := by
  obtain ⟨f, hf, h₁⟩ := ha
  obtain ⟨g, hg, h₂⟩ := hb
  refine ⟨_, (polyPack (polyBinary hf) (polyBinary hg)).comp polyDelimit, ?_⟩
  intro i e es
  simp only [Function.comp_apply, h₁, h₂, unary, List.length_replicate]
  rfl

private theorem polyTests : ∃ F : Bits → Bits, IsPolyTime F ∧
    ∀ n es, F (input n es) = rows (tests n es) := by
  have ht : CanEmit (fun i _ => rows (triangle i)) := by
    let t := countIndex.affine 3
    simpa only [rows, triangle, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Nat.add_zero] using
      ((t 0).pair (t 1)).append (((t 0).pair (t 2)).append ((t 1).pair (t 2)))
  have hl : CanEmit (fun _ e => rows (links e)) := by
    let wire (d : ℕ) := (countLeft.affine 3 d).pair (countRight.affine 3 d)
    simpa only [rows, links, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Nat.add_zero] using
      (wire 0).append ((wire 1).append (wire 2))
  obtain ⟨T, hT, ht'⟩ := polyRange (f := fun i => rows (triangle i)) ht
  obtain ⟨L, hL, hl'⟩ := polyEmit hl
  refine ⟨_, polyAppend (polyFirstFrame.comp hT) hL, fun n es => ?_⟩
  simp only [Function.comp_apply, hl', show firstFrame (input n es) = unary n from
    firstFrame_delimit _ _, ht', emit]
  have hw := congrArg (List.flatMap fun e => rows (links e)) (List.zipIdx_map_fst 0 es)
  rw [List.flatMap_map] at hw
  rw [hw]
  simp only [rows, tests, List.flatMap_append, List.flatMap_assoc]

private theorem polyCountRows : ∃ F : Bits → Bits, IsPolyTime F ∧
    ∀ es, F (rows es) = unary es.length := by
  have h : CanEmit (fun _ _ => [false]) := ⟨_, polyConst [false], by intros; rfl⟩
  obtain ⟨G, hG, hg⟩ := polyEmit h
  have hI : IsPolyTime (fun z : Bits => z) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, (polyAppend (polyConst (frame 0)) hI).comp hG, fun es => ?_⟩
  change G (input 0 es) = _
  rw [hg]
  simp [emit, unary, List.flatMap_def, List.map_const']

private theorem polyGraph : ∃ F : Bits → Bits, IsPolyTime F ∧
    ∀ n es, F (input n es) = bitEncode (target (3 * n) (2 * n) (tests n es)) := by
  have hmark : CanCount (fun j _ => mark j) := countIndex.affine 3 0
  have hleaf : CanCount (fun j _ => leaf j) := countIndex.affine 3 1
  have hport : CanCount (fun i _ => port i) := countIndex.affine 3 2
  have hnext : CanCount (fun i _ => mark (i + 1)) := by
    simpa only [mark, Nat.mul_succ] using countIndex.affine 3 3
  have hzero : CanCount (fun _ _ => mark 0) := ⟨_, polyConst [], by intros; rfl⟩
  obtain ⟨A, hA, ha⟩ := polyRange (f := fun j => entry (leaf j, mark j)) (hleaf.edge hmark)
  obtain ⟨B, hB, hb⟩ := polyRange (f := fun i => entry (mark (i + 1), port i)) (hnext.edge hport)
  obtain ⟨C, hC, hc⟩ := polyRange (f := fun i => entry (port i, mark 0)) (hport.edge hzero)
  have hw : CanEmit (fun i e => (wires i e).flatMap entry) := by
    simpa only [wires, List.flatMap_cons, List.flatMap_nil, List.append_nil, port] using
      (hport.edge (countLeft.affine 3 2)).append (hport.edge (countRight.affine 3 2))
  obtain ⟨W, hW, hw'⟩ := polyEmit hw
  obtain ⟨T, hT, ht⟩ := polyTests
  obtain ⟨R, hR, hr⟩ := polyCountRows
  let size := fun x : Bits => unary (3 * (firstFrame x).length + 0)
  have hm : IsPolyTime size := polyUnary polyFirstFrame 3 0
  let blocks := fun x => size x ++ R (T x)
  have hd : IsPolyTime blocks := polyAppend hm (hT.comp hR)
  have hE := polyAppend (polyAppend (polyAppend ((polyUnary hd 1 1).comp hA) (hd.comp hB))
    (hm.comp hC)) ((polyPack hm hT).comp hW)
  have hK := polyBinary (polyAppend (polyAppend hd (polyConst [false]))
    (polyUnary polyFirstFrame 2 0))
  refine ⟨_, polyPack (polyBinary (polyUnary hd 3 2)) (polyPack hE hK), fun n es => ?_⟩
  have hsize : size (input n es) = unary (3 * n) := by simp [size, input, frame, unary]
  have hblocks : blocks (input n es) = unary (3 * n + (tests n es).length) := by
    simp only [blocks, hsize, ht, hr, unary, List.replicate_append_replicate]
  have hlen (i : ℕ) : (unary i).length = i := List.length_replicate
  simp only [Function.comp_apply, hsize, hblocks, ht, hlen, one_mul, ha, hb, hc,
    show firstFrame (input n es) = unary n from firstFrame_delimit _ _, Nat.add_zero,
    List.length_append, List.length_cons, List.length_nil,
    show delimit (unary (3 * n)) ++ rows (tests n es) = input (3 * n) (tests n es) from rfl, hw']
  have hbits (m k : ℕ) (ts : Edges) : bitEncode (target m k ts) =
      delimit (bitEncode (3 * (m + ts.length) + 2)) ++
        (delimit (bitEncode (edges m ts)) ++ bitEncode (m + ts.length + 1 + k)) := rfl
  rw [hbits, bitEncode_eq_flatMap]
  simp only [edges, List.flatMap_append, List.flatMap_map, List.flatMap_assoc, emit, entry]
  rfl

/-! ### From the unary 3-COLOR encoding to the canonical instance encoding -/

private def reframe := scan (fun (_ : Unit) b => ((), if b then [true, false] else [false]))
  (fun _ => []) ()

private theorem reframe_num (n : ℕ) (xs : Bits) :
    reframe (List.replicate n true ++ false :: xs) = frame n ++ reframe xs := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change true :: false :: reframe (List.replicate n true ++ false :: xs) = _
    rw [ih]
    simp [frame, unary, List.replicate_succ, delimit]

private theorem reframe_graph (n : ℕ) (es : Edges) : reframe (encodeE n es) = input n es := by
  rw [encodeE_eq, reframe_num, input]
  congr 1
  induction es with
  | nil => rfl
  | cons e es ih =>
    have h : edgeBits (e :: es) = List.replicate e.1 true ++ false ::
        (List.replicate e.2 true ++ false :: edgeBits es) := by simp [edgeBits]
    rw [h, reframe_num, reframe_num, ih, rows_cons]

/-- **SAT reduces to LOCATING-DOMINATING SET.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Charon, Hudry and Lobstein (2003). -/
public theorem satDec_polyManyOneRed_locatingDominatingSet :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec locatingDominatingSetDec := by
  obtain ⟨F, hF, hgraph⟩ := polyGraph
  have hr : IsPolyTime reframe := polyScan _ _ _
  refine ⟨_, (isPolyTime_reduceCol.comp hr).comp hF, fun x => ?_⟩
  obtain ⟨n, es, he, h⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, he, reframe_graph,
    hgraph, correct h]

end MetaMathlibExt.Complexity.NPComplete.LocatingDominatingSet
