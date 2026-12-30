/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.UniformSparsestCutDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Data.List.ProdSigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to UNIFORM SPARSEST CUT

Use the CLIQUE reduction and its conversion to DENSEST k-SUBGRAPH. Replace each vertex by
an equally large clique, and add two larger anchor cliques. Splitting any clique costs more
than the entire cut budget. Each variable block has `w` links to each anchor; the anchors also
have `w` links to each other. A sparse cut must separate the anchors, so these links contribute
exactly `(n + 1) * w`. The anchor sizes make the cut balanced exactly when `k` variable blocks
join the first anchor. After contracting the cliques, each input edge makes a triangle with the
first anchor. Its cost is two unless both ends join that anchor, when the cost is zero.

For `m` edges and an induced-edge target `t`, the sparsity bound is
`((n + 1) * w + 2 * m - 2 * t) / (half * l)^2`, where `half * l` is half the output order
and `l` is the size of a variable block. One block of imbalance reduces the denominator by at
least `l^2`. Taking `w > 2 * m * half^2` makes this loss too large even if every triangle is free.

Source: the construction from the edge list and the proof are derived here. The CLIQUE
composition follows `CSLibExt.Complexity.NPComplete.MinimumKCutHardness`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UniformSparsestCut

open BitstringEncoding ComplexityTheory Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open DensestKSubgraph (DensestKSubgraphFeasible)

private abbrev Edge := ℕ × ℕ
private abbrev Edges := List Edge

-- The variable blocks come first, followed by the two anchors. `a` and `b` are their starts.
private structure Layout where
  n : ℕ
  k : ℕ
  w : ℕ
  l : ℕ

namespace Layout

private def a (p : Layout) := p.n * p.l
private def left (p : Layout) := (2 * p.n + 3) * p.l
private def b (p : Layout) := p.a + p.left
private def right (p : Layout) := (p.n + 2 * p.k + 3) * p.l
private def total (p : Layout) := p.b + p.right
private def half (p : Layout) := 2 * p.n + p.k + 3
private def base (p : Layout) := (p.n + 1) * p.w
private def budget (p : Layout) (m t : ℕ) := p.base + 2 * m - 2 * t

private theorem total_eq (p : Layout) : p.total = 2 * (p.half * p.l) := by
  unfold total b a left right half
  ring

private theorem left_eq (p : Layout) : p.left + p.k * p.l = p.half * p.l := by
  unfold left half
  ring

private theorem sizes (p : Layout) : p.l ≤ p.left ∧ p.l ≤ p.right := by
  exact ⟨Nat.le_mul_of_pos_left _ (by omega), Nat.le_mul_of_pos_left _ (by omega)⟩

-- `m` is the number of edges and `t` the required number induced by the chosen vertices.
private structure Fits (p : Layout) (m t : ℕ) : Prop where
  wide : 2 * m * (p.half * p.half) < p.w
  pos : 2 * t < p.w
  room : p.w + p.n ≤ p.l
  large : p.base + 2 * m + 1 < p.l

private def clique (o d : ℕ) : Edges :=
  (((List.range d) ×ˢ (List.range d)).filter fun e => decide (e.1 < e.2)).map
    fun e => (o + e.1, o + e.2)

private def fan (u o w : ℕ) : Edges := (List.range w).map fun i => (u, o + i)

private def block (p : Layout) (i : ℕ) : Edges :=
  clique (i * p.l) p.l ++ fan (i * p.l) p.a p.w ++ fan (i * p.l) p.b p.w

private def anchors (p : Layout) : Edges :=
  clique p.a p.left ++ fan p.a p.b p.w ++ clique p.b p.right

-- Port `w + v` at the first anchor is reserved for links to neighbors of `v`.
private def triangle (p : Layout) (e : Edge) : Edges :=
  [(e.1 * p.l, e.2 * p.l), (e.1 * p.l, p.a + p.w + e.2), (e.2 * p.l, p.a + p.w + e.1)]

private def edges (p : Layout) (es : Edges) : Edges :=
  (List.range p.n).flatMap p.block ++ p.anchors ++ es.flatMap p.triangle

private def target (p : Layout) (es : Edges) (t : ℕ) : UniformSparsestCutInstance :=
  (p.total, p.edges es, p.budget es.length t, (p.half * p.l) * (p.half * p.l))

/-! ### Simplicity of the output graph -/

private theorem mem_clique {o d x y : ℕ} :
    (x, y) ∈ clique o d ↔ o ≤ x ∧ x < y ∧ y < o + d := by
  simp only [clique, List.mem_map, List.mem_filter, Prod.exists, List.mem_product,
    List.mem_range, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨i, j, h, h'⟩
    omega
  · intro h
    exact ⟨x - o, y - o, by omega⟩

private theorem clique_nodup (o d : ℕ) : (clique o d).Nodup := by
  apply List.Nodup.map _ (((List.nodup_range).product List.nodup_range).filter _)
  rintro ⟨u, v⟩ ⟨x, y⟩ h
  simpa using h

private theorem mem_fan {u o w x y : ℕ} :
    (x, y) ∈ fan u o w ↔ x = u ∧ o ≤ y ∧ y < o + w := by
  simp only [fan, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, h⟩
    omega
  · intro h
    exact ⟨y - o, by omega⟩

private theorem fan_nodup (u o w : ℕ) : (fan u o w).Nodup := by
  apply List.Nodup.map _ List.nodup_range
  intro i j h
  simpa using h

variable {p : Layout} {es : Edges} {t m : ℕ}

private theorem limit {i : ℕ} (hi : i < p.n) : i * p.l + p.l ≤ p.a := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ hi

private theorem block_spec (h : p.Fits m t) {i : ℕ} (hi : i < p.n) :
    (p.block i).Nodup ∧ ∀ e ∈ p.block i, i * p.l ≤ e.1 ∧ e.1 < i * p.l + p.l ∧
      e.1 < e.2 ∧ (e.2 < i * p.l + p.l ∨ (p.a ≤ e.2 ∧ e.2 < p.a + p.w) ∨
        (p.b ≤ e.2 ∧ e.2 < p.b + p.w)) := by
  have hl := limit hi
  have ha : p.a + p.l ≤ p.b := Nat.add_le_add_left p.sizes.1 _
  have hw := h.room
  have := h.large
  simp only [block, List.nodup_append, clique_nodup, fan_nodup, true_and]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨x, y⟩ hx _ hy rfl
    rw [mem_clique] at hx
    rw [mem_fan] at hy
    omega
  · rintro ⟨x, y⟩ hx _ hy rfl
    rw [List.mem_append, mem_clique, mem_fan] at hx
    rw [mem_fan] at hy
    omega
  · rintro ⟨x, y⟩ he
    simp only [List.mem_append, mem_clique, mem_fan] at he
    dsimp
    omega

private theorem anchors_spec (h : p.Fits m t) : p.anchors.Nodup ∧
    ∀ e ∈ p.anchors, p.a ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < p.total := by
  have hab : p.b = p.a + p.left := rfl
  have ht : p.total = p.b + p.right := rfl
  have := h.room
  have := h.large
  have := p.sizes
  simp only [anchors, List.nodup_append, clique_nodup, fan_nodup, true_and]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨x, y⟩ hx _ hy rfl
    rw [mem_clique] at hx
    rw [mem_fan] at hy
    omega
  · rintro ⟨x, y⟩ hx _ hy rfl
    rw [List.mem_append, mem_clique, mem_fan] at hx
    rw [mem_clique] at hy
    omega
  · rintro ⟨x, y⟩ he
    simp only [List.mem_append, mem_clique, mem_fan] at he
    dsimp
    omega

private theorem tri_bounds (h : p.Fits m t) {u v : ℕ} (he : (u, v) ∈ pairs p.n) :
    u < v ∧ v < p.n ∧ u * p.l + p.l ≤ v * p.l ∧ v * p.l < p.a ∧
      p.a + p.w + v < p.b := by
  obtain ⟨hu, hv⟩ := mem_pairs.mp he
  have h₁ := limit hv
  have h₂ : p.a + p.l ≤ p.b := Nat.add_le_add_left p.sizes.1 _
  have := h.large
  have := h.room
  exact ⟨hu, hv, by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hu, by omega, by omega⟩

private theorem triangles_nodup (h : p.Fits m t) (he : es.Sublist (pairs p.n)) :
    (es.flatMap p.triangle).Nodup := by
  have hl : 0 < p.l := by have := h.large; omega
  have inj : Function.Injective (fun i => i * p.l) := mul_left_injective₀ hl.ne'
  rw [List.nodup_flatMap]
  constructor
  · rintro ⟨u, v⟩ huv
    have := tri_bounds h (he.subset huv)
    simp [triangle]
    omega
  · apply ((pairs_nodup _).sublist he).pairwise_of_forall_ne
    rintro ⟨u, v⟩ huv ⟨i, j⟩ hij hn e he₁ he₂
    have := tri_bounds h (he.subset huv)
    have := tri_bounds h (he.subset hij)
    have cancel (x y : ℕ) : x * p.l = y * p.l ↔ x = y := inj.eq_iff
    simp only [triangle, List.mem_cons, List.not_mem_nil, or_false] at he₁ he₂
    apply hn
    rcases he₁ with rfl | rfl | rfl <;>
      simp only [Prod.mk.injEq, Nat.add_left_cancel_iff, cancel] at he₂ ⊢ <;> omega

private theorem graph_good (h : p.Fits m t) (he : es.Sublist (pairs p.n)) :
    (p.edges es).Nodup ∧ ∀ e ∈ p.edges es, e.1 < e.2 ∧ e.2 < p.total := by
  have hab : p.a + p.l ≤ p.b := Nat.add_le_add_left p.sizes.1 _
  have ht : p.b + p.l ≤ p.total := Nat.add_le_add_left p.sizes.2 _
  have := h.large
  have := h.room
  obtain ⟨hna, ha⟩ := anchors_spec h
  have hb : ((List.range p.n).flatMap p.block).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun i hi => (block_spec h (List.mem_range.mp hi)).1,
      List.nodup_range.pairwise_of_forall_ne ?_⟩
    rintro i hi j hj hn e h₁ h₂
    have := (block_spec h (List.mem_range.mp hi)).2 _ h₁
    have := (block_spec h (List.mem_range.mp hj)).2 _ h₂
    rcases lt_or_gt_of_ne hn with hij | hij <;>
      have := Nat.mul_le_mul_right p.l hij <;> rw [Nat.succ_mul] at this <;> omega
  have ht' (e : Edge) (hx : e ∈ es.flatMap p.triangle) :
      e.1 < p.a ∧ e.1 < e.2 ∧ e.2 < p.b ∧
        (e.1 + p.l ≤ e.2 ∧ e.2 < p.a ∨ p.a + p.w ≤ e.2) := by
    obtain ⟨⟨u, v⟩, huv, h'⟩ := List.mem_flatMap.mp hx
    have := tri_bounds h (he.subset huv)
    simp only [triangle, List.mem_cons, List.not_mem_nil, or_false] at h'
    rcases h' with rfl | rfl | rfl <;> dsimp <;> omega
  unfold edges
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨⟨hb, hna, ?_⟩, triangles_nodup h he, ?_⟩, ?_⟩
  · rintro e hx _ hy rfl
    obtain ⟨i, hi, hi'⟩ := List.mem_flatMap.mp hx
    have := (block_spec h (List.mem_range.mp hi)).2 _ hi'
    have := limit (List.mem_range.mp hi) (p := p)
    have := ha _ hy
    omega
  · rintro e hx _ hy rfl
    have := ht' e hy
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨i, hi, hi'⟩ := List.mem_flatMap.mp hx
      have := (block_spec h (List.mem_range.mp hi)).2 _ hi'
      have := limit (List.mem_range.mp hi) (p := p)
      omega
    · have := ha _ hx
      omega
  · intro e hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · obtain ⟨i, hi, hi'⟩ := List.mem_flatMap.mp hx
      have := (block_spec h (List.mem_range.mp hi)).2 _ hi'
      have := limit (List.mem_range.mp hi) (p := p)
      omega
    · exact (ha _ hx).2
    · have := ht' e hx
      omega

/-! ### Cuts and the cost of splitting a block -/

private abbrev Paint := ℕ → Bool
private def crosses (f : Paint) (e : Edge) := f e.1 != f e.2
private def marked (f : Paint) (n : ℕ) := (List.range n).countP f
private def within (g : Paint) (e : Edge) := g e.1 && g e.2

private theorem marked_eq (f : Paint) (n : ℕ) :
    marked f n = ((Finset.range n).filter fun i => f i = true).card := by
  rw [marked, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (List.nodup_range.filter _), List.toFinset_filter,
    List.toFinset_range]

private theorem marked_mem {S : Finset ℕ} {n : ℕ} (hs : ∀ i ∈ S, i < n) :
    marked (fun i => decide (i ∈ S)) n = S.card := by
  rw [marked_eq]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
  exact and_iff_right_of_imp (hs i)

private theorem cut_count (I : UniformSparsestCutInstance) (S : Finset ℕ) (f : Paint)
    (hf : ∀ i < I.1, f i = true ↔ i ∈ S)
    (he : ∀ e ∈ I.2.1, e.1 < e.2 ∧ e.2 < I.1) :
    cutSize I S = I.2.1.countP (crosses f) := by
  rw [cutSize, ← List.countP_eq_length_filter]
  apply List.countP_congr
  intro e h
  obtain ⟨hu, hv⟩ := he e h
  simp only [decide_eq_true_eq, ← hf _ (hu.trans hv), ← hf _ hv, crosses]
  cases f e.1 <;> cases f e.2 <;> simp

private def Solid (f : Paint) (o d : ℕ) (c : Bool) := ∀ i < d, f (o + i) = c

-- If vertex `o + j` is opposite `o`, each of the remaining vertices has a crossing
-- edge to one of them, in addition to the crossing edge from `o` to `o + j`.
private theorem solid_of_small {f : Paint} {o d : ℕ}
    (h : (clique o d).countP (crosses f) + 1 < d) : Solid f o d (f o) := by
  intro j hj
  by_contra hj'
  let edge (i : ℕ) : Edge :=
    if f (o + (i + 1)) = f o then
      if i + 1 < j then (o + (i + 1), o + j) else (o + j, o + (i + 1))
    else (o, o + (i + 1))
  have hj0 : j ≠ 0 := by rintro rfl; simp at hj'
  have hle : (Finset.range (d - 1)).card ≤ ((clique o d).filter (crosses f)).toFinset.card := by
    apply Finset.card_le_card_of_injOn edge
    · intro i hi
      have h₁ := Finset.mem_range.mp hi
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter]
      unfold edge
      split_ifs with hc hl
      · exact ⟨mem_clique.mpr (by omega), by simp [crosses, hc, Ne.symm hj']⟩
      · have hn : i + 1 ≠ j := by rintro rfl; contradiction
        exact ⟨mem_clique.mpr (by omega), by simp [crosses, hc, hj']⟩
      · exact ⟨mem_clique.mpr (by omega), by simp [crosses, Ne.symm hc]⟩
    · intro i _ k _ he
      unfold edge at he
      split_ifs at he <;> simp only [Prod.mk.injEq] at he <;> omega
  rw [Finset.card_range] at hle
  rw [List.countP_eq_length_filter] at h
  have := hle.trans (List.toFinset_card_le _)
  omega

private theorem Solid.cost {f : Paint} {o d : ℕ} {c : Bool} (h : Solid f o d c) :
    (clique o d).countP (crosses f) = 0 := by
  apply List.countP_eq_zero.mpr
  rintro ⟨x, y⟩ he
  obtain ⟨hx, hxy, hy⟩ := mem_clique.mp he
  have hc (v : ℕ) (hv : o ≤ v) (hl : v < o + d) : f v = c := by
    simpa [Nat.add_sub_of_le hv] using h (v - o) (by omega)
  simp [crosses, hc x hx (by omega), hc y (by omega) hy]

private theorem Solid.size {f : Paint} {o d : ℕ} {c : Bool} (h : Solid f o d c) :
    marked f (o + d) = marked f o + if c then d else 0 := by
  rw [marked, List.range_add, List.countP_append, List.countP_map]
  congr 1
  cases c
  · exact List.countP_eq_zero.mpr fun i hi => by simp [h i (List.mem_range.mp hi)]
  · simpa only [List.length_range, ↓reduceIte] using (List.countP_eq_length
      (p := f ∘ fun i => o + i) (l := List.range d)).mpr (fun i hi => h i (List.mem_range.mp hi))

private theorem Solid.fan {f : Paint} {o d w : ℕ} {c : Bool} (h : Solid f o d c)
    (hw : w ≤ d) (u : ℕ) :
    (Layout.fan u o w).countP (crosses f) = if f u = c then 0 else w := by
  rw [Layout.fan, List.countP_map]
  by_cases he : f u = c
  · rw [ite_eq_left he]
    exact List.countP_eq_zero.mpr fun i hi => by
      simp [crosses, h i ((List.mem_range.mp hi).trans_le hw), he]
  · rw [ite_eq_right he]
    simpa only [List.length_range] using (List.countP_eq_length
      (p := crosses f ∘ fun i => (u, o + i)) (l := List.range w)).mpr (fun i hi => by
        simp [crosses, h i ((List.mem_range.mp hi).trans_le hw), he])

private structure Whole (p : Layout) (f g : Paint) (c : Bool) : Prop where
  vars : ∀ i < p.n, Solid f (i * p.l) p.l (g i)
  first : Solid f p.a p.left c
  second : Solid f p.b p.right false

variable {f g : Paint} {c : Bool}

private theorem whole_of_small (h : p.Fits es.length t) (hb : f p.b = false)
    (hs : (p.edges es).countP (crosses f) ≤ p.budget es.length t) :
    p.Whole f (fun i => f (i * p.l)) (f p.a) := by
  have := h.large
  have := p.sizes
  simp only [edges, anchors, List.countP_append, budget] at hs
  refine ⟨fun i hi => ?_, solid_of_small (by omega), ?_⟩
  · have sub : [i].Sublist (List.range p.n) := List.singleton_sublist.mpr (List.mem_range.mpr hi)
    have hle := (sub.flatMap p.block).countP_le (p := crosses f)
    simp only [List.flatMap_singleton, block, List.countP_append] at hle
    exact solid_of_small (by omega)
  · exact hb ▸ (solid_of_small (f := f) (o := p.b) (d := p.right) (by omega))

private theorem Whole.size (hc : p.Whole f g c) :
    marked f p.total = marked g p.n * p.l + if c then p.left else 0 := by
  have h (i : ℕ) (hi : i ≤ p.n) : marked f (i * p.l) = marked g i * p.l := by
    induction i with
    | zero => simp [marked]
    | succ i ih =>
      rw [Nat.succ_mul, (hc.vars i hi).size, ih (by omega)]
      simp only [marked, List.range_succ, List.countP_append]
      cases he : g i <;> simp [he, Nat.succ_mul]
  rw [total, hc.second.size, b, hc.first.size, a, h _ le_rfl]
  simp

private theorem Whole.links (hc : p.Whole f g c) (h : p.Fits m t) :
    ((List.range p.n).flatMap p.block ++ p.anchors).countP (crosses f) =
      if c then p.base else marked g p.n * (p.w + p.w) := by
  have := h.large
  have := h.room
  have := p.sizes
  have h₁ := hc.first.fan (w := p.w) (by omega)
  have h₂ := hc.second.fan (w := p.w) (by omega)
  have blocks (i : ℕ) (hi : i ≤ p.n) :
      ((List.range i).flatMap p.block).countP (crosses f) =
        if c then i * p.w else marked g i * (p.w + p.w) := by
    induction i with
    | zero => simp [marked]
    | succ i ih =>
      have hv : f (i * p.l) = g i := hc.vars i hi 0 (by omega)
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.countP_append,
        ih (by omega), block, List.countP_append, List.countP_append, (hc.vars i hi).cost,
        h₁, h₂, hv]
      simp only [marked, List.range_succ, List.countP_append]
      cases c <;> cases he : g i <;> simp [he, Nat.succ_mul]
  have ha : f p.a = c := hc.first 0 (by omega)
  rw [List.countP_append, blocks _ le_rfl, anchors, List.countP_append, List.countP_append,
    hc.first.cost, hc.second.cost, h₂, ha]
  cases c <;> simp [base, Nat.succ_mul]

private theorem Whole.cost (hc : p.Whole f g true) (h : p.Fits m t)
    (he : es.Sublist (pairs p.n)) :
    (p.edges es).countP (crosses f) + 2 * es.countP (within g) = p.base + 2 * es.length := by
  have := h.large
  have := h.room
  have := p.sizes
  have ht : (es.flatMap p.triangle).countP (crosses f) + 2 * es.countP (within g) =
      2 * es.length := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      have he' := he.subset List.mem_cons_self
      obtain ⟨huv, hv⟩ := mem_pairs.mp (show (e.1, e.2) ∈ pairs p.n from he')
      have hvar (i : ℕ) (hi : i < p.n) : f (i * p.l) = g i := hc.vars i hi 0 (by omega)
      have hport (i : ℕ) (hi : i < p.n) : f (p.a + p.w + i) = true := by
        rw [Nat.add_assoc]
        exact hc.first _ (by omega)
      have step : (p.triangle e).countP (crosses f) + (if within g e then 2 else 0) = 2 := by
        cases hx : g e.1 <;> cases hy : g e.2 <;>
          simp [triangle, crosses, hvar _ (huv.trans hv), hvar _ hv, hport _ (huv.trans hv),
            hport _ hv, within, hx, hy]
      specialize ih ((List.sublist_cons_of_sublist _ (.refl _)).trans he)
      rw [List.flatMap_cons, List.countP_append, List.countP_cons, List.length_cons]
      split_ifs at * <;> omega
  rw [edges, List.countP_append, hc.links h]
  simp only [↓reduceIte]
  omega

private theorem paint (p : Layout) (g : Paint) : ∃ f, p.Whole f g true := by
  refine ⟨fun x => if x < p.a then g (x / p.l) else decide (x < p.b), ?_, ?_, ?_⟩
  · intro i hi j hj
    have := limit hi
    dsimp only
    rw [ite_eq_left (by omega : i * p.l + j < p.a),
      Nat.div_eq_of_lt_le (k := i) (by omega) (by rw [Nat.succ_mul]; omega)]
  · intro j hj
    simp [b, hj]
  · intro j _
    simp [b, show ¬p.a + p.left + j < p.a by omega]

/-! ### A cut meeting the threshold separates the anchors and is balanced -/

private def Cheap (p : Layout) (m t x z : ℕ) : Prop :=
  0 < x ∧ x < p.total ∧ z * (p.half * p.l * (p.half * p.l)) ≤ p.budget m t * (x * (p.total - x))

private theorem gap {x y a d : ℕ} (h : x + y = 2 * a) (hd : x + d ≤ a ∨ a + d ≤ x) :
    x * y + d * d ≤ a * a := by
  rcases hd with hd | hd
  · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hd
    rw [show y = x + 2 * (d + e) by omega, he]
    nlinarith
  · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hd
    rw [he, show a = y + d + e by omega]
    nlinarith

private theorem Fits.bounds (h : p.Fits m t) :
    0 < p.half * p.l ∧ p.w ≤ p.base ∧ 0 < p.budget m t ∧ p.budget m t < p.half * p.w := by
  have hl : 0 < p.l := by have := h.large; omega
  have hq : p.n + 2 ≤ p.half := by unfold half; omega
  have hm := h.wide
  have hw := h.pos
  have hb : p.w ≤ p.base := Nat.le_mul_of_pos_left _ (by omega)
  have := Nat.le_mul_of_pos_right (2 * m) (show 0 < p.half * p.half from
    Nat.mul_pos (by omega) (by omega))
  have ha := Nat.mul_le_mul_right p.w hq
  rw [Nat.succ_mul] at ha
  refine ⟨Nat.mul_pos (by omega) hl, hb, ?_, ?_⟩ <;> unfold budget base <;>
    unfold base at hb <;> omega

variable {x z : ℕ}

private theorem Cheap.le (hc : p.Cheap m t x z) (h : p.Fits m t) : z ≤ p.budget m t := by
  obtain ⟨_, hx, hz⟩ := hc
  have hs : x + (p.total - x) = 2 * (p.half * p.l) := by have := p.total_eq; omega
  have hprod := gap hs (d := 0) (by omega)
  exact Nat.le_of_mul_le_mul_right (hz.trans (Nat.mul_le_mul_left _ (by simpa using hprod)))
    (Nat.mul_pos h.bounds.1 h.bounds.1)

private theorem separate (hc : p.Whole f g c) (h : p.Fits es.length t)
    (hs : p.Cheap es.length t (marked f p.total) ((p.edges es).countP (crosses f))) : c = true := by
  cases c with
  | true => rfl
  | false =>
    obtain ⟨hx, hx', hz⟩ := hs
    have hxg : marked f p.total = marked g p.n * p.l := by simpa using hc.size
    have he : marked g p.n * (p.w + p.w) ≤ (p.edges es).countP (crosses f) := by
      rw [edges, List.countP_append, hc.links h]
      simp
    have hp := Nat.mul_pos hx (Nat.sub_pos_of_lt hx')
    apply False.elim
    apply (not_lt_of_ge hz)
    calc
      _ < p.half * p.w * (marked f p.total * (p.total - marked f p.total)) :=
        Nat.mul_lt_mul_of_pos_right h.bounds.2.2.2 hp
      _ ≤ p.half * p.w * (marked f p.total * (2 * (p.half * p.l))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by have := p.total_eq; omega))
      _ = marked g p.n * (p.w + p.w) * (p.half * p.l * (p.half * p.l)) := by rw [hxg]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ he

private theorem balance (hc : p.Whole f g true) (h : p.Fits m t)
    (hs : p.Cheap m t (marked f p.total) z) (hz : p.base ≤ z) : marked g p.n = p.k := by
  let X := marked f p.total
  let Y := p.total - X
  have hxy : X + Y = 2 * (p.half * p.l) := by
    have := hs.2.1
    have := p.total_eq
    unfold Y X
    omega
  by_contra hn
  have hd : X + p.l ≤ p.half * p.l ∨ p.half * p.l + p.l ≤ X := by
    have h₁ : X = marked g p.n * p.l + p.left := hc.size
    have h₂ := p.left_eq
    rcases lt_or_gt_of_ne hn with h' | h' <;>
      have := Nat.mul_le_mul_right p.l h' <;> rw [Nat.succ_mul] at this <;> omega
  have hgap := gap hxy hd
  have h₁ := Nat.mul_le_mul_left p.base hgap
  have h₂ := Nat.mul_le_mul_left (2 * m) (le_trans (Nat.le_add_right _ _) hgap)
  have h₃ : 2 * m * (p.half * p.l * (p.half * p.l)) < p.base * (p.l * p.l) := by
    have hl : 0 < p.l := by have := h.large; omega
    rw [show 2 * m * (p.half * p.l * (p.half * p.l)) =
      2 * m * (p.half * p.half) * (p.l * p.l) by ring]
    exact Nat.mul_lt_mul_of_pos_right (h.wide.trans_le h.bounds.2.1) (Nat.mul_pos hl hl)
  have h₄ : p.base * (p.half * p.l * (p.half * p.l)) ≤ (p.base + 2 * m) * (X * Y) :=
    (Nat.mul_le_mul_right _ hz).trans (hs.2.2.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
  rw [Nat.mul_add] at h₁
  rw [Nat.add_mul] at h₄
  omega

/-! ### Correctness on increasing edge lists -/

private theorem orient (h : p.Fits es.length t) (he : es.Sublist (pairs p.n))
    (ht : UniformSparsestCutFeasible (p.target es t)) :
    ∃ f, f p.b = false ∧ p.Cheap es.length t (marked f p.total)
      ((p.edges es).countP (crosses f)) := by
  obtain ⟨S, hS, hpos, hlt, hcost⟩ := ht
  let f (i : ℕ) := decide (i ∈ S)
  have hs : marked f p.total = S.card := marked_mem hS
  rw [cut_count _ _ f (by simp [f]) (graph_good h he).2] at hcost
  have cheap : p.Cheap es.length t (marked f p.total) ((p.edges es).countP (crosses f)) := by
    rw [hs]
    exact ⟨hpos, hlt, hcost⟩
  cases hb : f p.b with
  | false => exact ⟨f, hb, cheap⟩
  | true =>
    refine ⟨fun i => !f i, by simp [hb], ?_⟩
    have hflip : (p.edges es).countP (crosses fun i => !f i) =
        (p.edges es).countP (crosses f) := by
      apply List.countP_congr
      intro e _
      simp [crosses]
    have hc : p.total = marked f p.total + marked (fun i => !f i) p.total := by
      simpa [marked] using List.length_eq_countP_add_countP f (l := List.range p.total)
    obtain ⟨hp, hl, hz⟩ := cheap
    refine ⟨by omega, by omega, ?_⟩
    rw [hflip, show p.total - marked (fun i => !f i) p.total = marked f p.total by omega,
      Nat.mul_comm (marked _ _), show marked (fun i => !f i) p.total =
        p.total - marked f p.total by omega]
    exact hz

private def Bisection (p : Layout) (es : Edges) (t : ℕ) : Prop :=
  ∃ f : Paint, 2 * marked f p.total = p.total ∧
    (p.edges es).countP (crosses f) ≤ p.budget es.length t

private theorem feasible_of_bisection (h : p.Fits es.length t) (he : es.Sublist (pairs p.n))
    (hb : p.Bisection es t) : UniformSparsestCutFeasible (p.target es t) := by
  obtain ⟨f, hf, hz⟩ := hb
  let T := (Finset.range p.total).filter fun i => f i = true
  have := h.bounds.1
  have := p.total_eq
  have hT : T.card = p.half * p.l := (marked_eq f p.total).symm.trans (by omega)
  refine ⟨T, fun _ hi => Finset.mem_range.mp (Finset.mem_filter.mp hi).1,
    by omega, show T.card < p.total by omega, ?_⟩
  rw [cut_count _ _ f (fun i hi => by simp [T, show i < p.total from hi]) (graph_good h he).2]
  simp only [target, hT, show p.total - p.half * p.l = p.half * p.l by omega]
  exact Nat.mul_le_mul_right _ hz

private theorem feasible_bounds (h : p.Fits es.length t) (he : es.Sublist (pairs p.n)) :
    (UniformSparsestCutFeasible (p.target es t) → DensestKSubgraphFeasible (p.n, es, p.k, t)) ∧
    (DensestKSubgraphFeasible (p.n, es, p.k, t) → p.Bisection es t) := by
  constructor
  · intro ht
    obtain ⟨f, hb, hs⟩ := orient h he ht
    let g (i : ℕ) := f (i * p.l)
    have hc : p.Whole f g true := by
      have hw := whole_of_small h hb (hs.le h)
      rw [separate hw h hs] at hw
      exact hw
    have hz := hc.cost h he
    have hle : p.base ≤ (p.edges es).countP (crosses f) := by
      have := List.countP_le_length (p := within g) (l := es)
      omega
    have hk := balance hc h hs hle
    refine ⟨(Finset.range p.n).filter fun i => g i = true,
      fun _ hi => Finset.mem_range.mp (Finset.mem_filter.mp hi).1,
      (marked_eq g p.n).symm.trans hk, es.filter (within g), List.filter_sublist, ?_, ?_⟩
    · change t ≤ _
      rw [← List.countP_eq_length_filter]
      have := hs.le h
      unfold budget at this
      have := h.bounds.2.2.1
      unfold budget at this
      omega
    · intro e hmem
      obtain ⟨he', hg⟩ := List.mem_filter.mp hmem
      obtain ⟨hu, hv⟩ := mem_pairs.mp (show (e.1, e.2) ∈ pairs p.n from he.subset he')
      simp only [within, Bool.and_eq_true] at hg
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hu.trans hv), hg.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv, hg.2⟩⟩
  · rintro ⟨S, hS, hk, fs, hfs, ht, hf⟩
    let g (i : ℕ) := decide (i ∈ S)
    have hg : marked g p.n = p.k := (marked_mem hS).trans hk
    have hle : t ≤ es.countP (within g) := by
      have h' : fs.countP (within g) = fs.length := List.countP_eq_length.mpr fun e he' => by
        simp [within, g, (hf e he').1, (hf e he').2]
      exact le_trans ht (h' ▸ hfs.countP_le (p := within g))
    obtain ⟨f, hc⟩ := p.paint g
    refine ⟨f, ?_, ?_⟩
    · rw [hc.size, hg, Nat.add_comm, p.total_eq, ← p.left_eq]
      rfl
    · have := hc.cost h he
      unfold budget
      omega

private theorem feasible (h : p.Fits es.length t) (he : es.Sublist (pairs p.n)) :
    UniformSparsestCutFeasible (p.target es t) ↔ DensestKSubgraphFeasible (p.n, es, p.k, t) :=
  ⟨(feasible_bounds h he).1, fun hd => feasible_of_bisection h he ((feasible_bounds h he).2 hd)⟩

private theorem correct (h : p.Fits es.length t) (he : es.Sublist (pairs p.n)) :
    uniformSparsestCutDec (bitEncode (p.target es t)) = true ↔
      DensestKSubgraphFeasible (p.n, es, p.k, t) := by
  obtain ⟨hn, ho⟩ := graph_good h he
  have hw : WellFormed (p.target es t) := by
    refine ⟨⟨hn, fun e hx => ?_⟩, Nat.mul_pos h.bounds.1 h.bounds.1, h.bounds.2.2.1⟩
    obtain ⟨hu, hv⟩ := ho _ hx
    exact ⟨hu.trans hv, hv, hu.ne, fun hr => hu.not_gt (ho _ hr).1⟩
  simp only [uniformSparsestCutDec, bitDecode_bitEncode, decide_eq_true_eq, hw, true_and,
    feasible h he]

end Layout

/-! ### Polynomial-time construction on binary encodings -/

open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode polyConst)
open Polynomial (X C)

noncomputable section

private abbrev Bits := List Bool
private abbrev Input := DensestKSubgraph.DensestKSubgraphInstance × Bits

-- On a CLIQUE word of length `r`, both unary counts and the number of edges are at most
-- `r`, and the target number of edges is at most `r * r`. The original word is carried as
-- padding so that even arbitrary binary tuples have polynomially bounded loop counts.
private def weight : Polynomial ℕ :=
  C 2 * X * ((C 3 * X + C 3) * (C 3 * X + C 3)) + C 2 * (X * X) + 1

private def width : Polynomial ℕ := (X + 1) * weight + C 3 * X + C 2

private def plan (x : Input) : Layout :=
  ⟨min x.1.1 x.2.length, min x.1.2.2.1 x.2.length, weight.eval x.2.length, width.eval x.2.length⟩

private def produce (x : Input) := (plan x).target x.1.2.1 x.1.2.2.2

private theorem fits_input (n : ℕ) {k : ℕ} {es : Edges} {x : Bits}
    (hk : k ≤ x.length) (hm : es.length ≤ x.length) :
    (plan ((n, es, k, k.choose 2), x)).Fits es.length (k.choose 2) := by
  let p := plan ((n, es, k, k.choose 2), x)
  have hq : p.half ≤ 3 * x.length + 3 := by simp only [Layout.half, p, plan]; omega
  have hw : p.w = 2 * x.length * ((3 * x.length + 3) * (3 * x.length + 3)) +
      2 * (x.length * x.length) + 1 := by simp [p, plan, weight]
  have hl : p.l = (x.length + 1) * p.w + 3 * x.length + 2 := by simp [p, plan, width]
  have h₁ := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm) (Nat.mul_self_le_mul_self hq)
  have h₂ : k.choose 2 ≤ x.length * x.length := by
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul hk (by omega))
  have h₃ : p.n ≤ x.length := min_le_right _ _
  have h₄ : p.base ≤ (x.length + 1) * p.w := Nat.mul_le_mul_right _ (by omega : p.n + 1 ≤ _)
  have := Nat.le_mul_of_pos_left p.w (by omega : 0 < x.length + 1)
  change p.Fits _ _
  constructor <;> omega

section

variable {α : Type} [enc : BitstringEncoding α]

private theorem polyClique {o d : α → ℕ} (ho : PolyRaw o)
    (hd : PolyRaw fun x => List.range (d x)) :
    PolyRaw fun x => Layout.clique (o x) (d x) := by
  have prod : PolyRaw (fun x => (List.range (d x)) ×ˢ (List.range (d x))) := by
    exact hd.listFlatMap (f := fun x i => (List.range (d x)).map fun j => (i, j))
      ((PolyRaw.fst.comp hd).listMap (f := fun q j => (q.2, j))
        ((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd))
  have filt : PolyRaw (fun es : Edges => es.filter fun e => decide (e.1 < e.2)) := by
    have hf : PolyRaw (fun q : Edges × Edge => if decide (q.2.1 < q.2.2) then [q.2] else []) :=
      (PolyRaw.snd.comp PolyRaw.natLt).ite PolyRaw.snd.singleton PolyRaw.nil
    refine (PolyRaw.id.listFlatMap (f := fun _ e => if decide (e.1 < e.2) then [e] else [])
      hf).congr fun es => ?_
    induction es with
    | nil => rfl
    | cons e es ih => by_cases h : e.1 < e.2 <;> simp_all
  exact (prod.comp filt).listMap (f := fun x e => (o x + e.1, o x + e.2))
    (((PolyRaw.fst.comp ho).natAdd PolyRaw.snd_fst).pair
      ((PolyRaw.fst.comp ho).natAdd PolyRaw.snd_snd))

private theorem polyFan {u o w : α → ℕ} (hu : PolyRaw u) (ho : PolyRaw o)
    (hw : PolyRaw fun x => List.range (w x)) :
    PolyRaw fun x => Layout.fan (u x) (o x) (w x) :=
  hw.listMap (f := fun x i => (u x, o x + i))
    ((PolyRaw.fst.comp hu).pair ((PolyRaw.fst.comp ho).natAdd PolyRaw.snd))

end

private theorem polyProduce : PolyRaw produce := by
  have hr : PolyRaw (fun x : Input => x.2.length) := PolyRaw.snd.comp PolyRaw.length
  have cap {v : Input → ℕ} (hv : PolyRaw v) : PolyRaw fun x => min (v x) x.2.length :=
    (hv.natSub (hv.natSub hr)).congr fun _ => by omega
  have hn : PolyRaw (fun x => (plan x).n) := cap (PolyRaw.fst.comp PolyRaw.fst)
  have hk : PolyRaw (fun x => (plan x).k) := cap (PolyRaw.fst.comp
    (PolyRaw.snd_snd.comp PolyRaw.fst))
  have hw : PolyRaw (fun x => (plan x).w) := hr.polyEval weight
  have hl : PolyRaw (fun x => (plan x).l) := hr.polyEval width
  have he : PolyRaw (fun x : Input => x.1.2.1) := PolyRaw.fst.comp PolyRaw.snd_fst
  have ht : PolyRaw (fun x : Input => x.1.2.2.2) := PolyRaw.fst.comp
    (PolyRaw.snd_snd.comp PolyRaw.snd)
  have ha : PolyRaw (fun x => (plan x).a) := hn.natMul hl
  have hL : PolyRaw (fun x => (plan x).left) :=
    (((PolyRaw.const 2).natMul hn).natAdd (PolyRaw.const 3)).natMul hl
  have hb : PolyRaw (fun x => (plan x).b) := ha.natAdd hL
  have hR : PolyRaw (fun x => (plan x).right) :=
    ((hn.natAdd ((PolyRaw.const 2).natMul hk)).natAdd (PolyRaw.const 3)).natMul hl
  have hq : PolyRaw (fun x => (plan x).half * (plan x).l) :=
    ((((PolyRaw.const 2).natMul hn).natAdd hk).natAdd (PolyRaw.const 3)).natMul hl
  have hlen (x : Input) : x.2.length ≤ (bitEncode x).length := by
    have := PolyRaw.length_le_encode_list x.2
    rw [PolyRaw.encode_prod, List.length_append]
    omega
  have rn := hn.range X (fun x => by
    rw [Polynomial.eval_X]
    exact (min_le_right _ _).trans (hlen x))
  have rw' := hw.range weight (fun x => TM2Composition.eval_mono _ (hlen x))
  have rl := hl.range width (fun x => TM2Composition.eval_mono _ (hlen x))
  have sides {v : Input → ℕ} (hv : PolyRaw v)
      (h : ∀ x, v x ≤ (3 * x.2.length + 3) * (plan x).l) : PolyRaw fun x => List.range (v x) := by
    apply hv.range ((C 3 * X + C 3) * width)
    intro x
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    exact (h x).trans (Nat.mul_le_mul (by have := hlen x; omega)
      (TM2Composition.eval_mono _ (hlen x)))
  have rL := sides hL fun x => Nat.mul_le_mul_right _ (by simp only [plan]; omega)
  have rR := sides hR fun x => Nat.mul_le_mul_right _ (by simp only [plan]; omega)
  have blocks : PolyRaw (fun x => (List.range (plan x).n).flatMap (plan x).block) := by
    have hu : PolyRaw (fun q : Input × ℕ => q.2 * (plan q.1).l) :=
      PolyRaw.snd.natMul (PolyRaw.fst.comp hl)
    exact rn.listFlatMap (f := fun x => (plan x).block)
      (((polyClique hu (PolyRaw.fst.comp rl)).append
        (polyFan hu (PolyRaw.fst.comp ha) (PolyRaw.fst.comp rw'))).append
          (polyFan hu (PolyRaw.fst.comp hb) (PolyRaw.fst.comp rw')))
  have anchors := ((polyClique ha rL).append (polyFan ha hb rw')).append (polyClique hb rR)
  have triangles : PolyRaw (fun x : Input => x.1.2.1.flatMap (plan x).triangle) := by
    have hu : PolyRaw (fun q : Input × Edge => q.2.1) := PolyRaw.snd_fst
    have hv : PolyRaw (fun q : Input × Edge => q.2.2) := PolyRaw.snd_snd
    have u := hu.natMul (PolyRaw.fst.comp hl)
    have v := hv.natMul (PolyRaw.fst.comp hl)
    have port := (PolyRaw.fst (β := Edge)).comp (ha.natAdd hw)
    exact he.listFlatMap (f := fun x => (plan x).triangle) ((u.pair v).cons
      ((u.pair (port.natAdd hv)).cons (v.pair (port.natAdd hu)).singleton))
  have cost := (((hn.comp PolyRaw.succ).natMul hw).natAdd
    ((PolyRaw.const 2).natMul (he.comp PolyRaw.length))).natSub ((PolyRaw.const 2).natMul ht)
  exact (hb.natAdd hR).pair (((blocks.append anchors).append triangles).pair
    (cost.pair (hq.natMul hq)))

end

open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)

-- The converter returns the empty word exactly on malformed CLIQUE inputs. Never invoke
-- the raw map on that word: its specification applies only to canonical encodings.
private def reduce (F : Bits → Bits) (x : Bits) : Bits :=
  if (cliqueToDensest x).isEmpty then [] else F (delimit (cliqueToDensest x) ++ bitEncode x)

private theorem reduce_correct {D : DecisionProblem} (hD : D [] = false) {F : Bits → Bits}
    (hF : ∀ a : Input, (plan a).Fits a.1.2.1.length a.1.2.2.2 →
      a.1.2.1.Sublist (pairs (plan a).n) → (D (F (bitEncode a)) = true ↔
        DensestKSubgraphFeasible ((plan a).n, a.1.2.1, (plan a).k, a.1.2.2.2))) (x : Bits) :
    cliqueDec x = D (reduce F x) := by
  have bad (h : cliqueToDensest x = []) : cliqueDec x = D (reduce F x) := by
    rw [cliqueDec_eq_densestKSubgraphDec, reduce, h]
    exact hD.symm
  cases hx : decodeKG x with
  | none => exact bad (by simp [cliqueToDensest, hx])
  | some data =>
    obtain ⟨k, n, bits⟩ := data
    by_cases hb : bits.length = (pairs n).length
    · let es := edgesOfBits n bits
      let y : Input := ((n, es, k, k.choose 2), x)
      have hy : cliqueToDensest x = bitEncode y.1 := by simp [cliqueToDensest, hx, hb, y, es]
      have hne : (bitEncode y.1).isEmpty = false := by
        rw [PolyRaw.encode_prod]
        cases bitEncode y.1.1 <;> rfl
      have he : es.Sublist (pairs n) := edges_sublist n bits
      have hlen : x.length = k + (n + bits.length + 2) := by
        rw [decodeKG_eq_some_iff.mp hx]
        simp [encodeKG]
        omega
      have hn : n ≤ x.length := by omega
      have hk : k ≤ x.length := by omega
      have hm : es.length ≤ x.length := by have := he.length_le; omega
      have hp := fits_input n hk hm
      have eqn : (plan y).n = n := min_eq_left hn
      have eqk : (plan y).k = k := min_eq_left hk
      have hc := hF y hp (show es.Sublist (pairs (plan y).n) by rwa [eqn])
      rw [eqn, eqk] at hc
      rw [reduce, hy, hne, ite_eq_right (by decide : ¬false = true),
        show delimit (bitEncode y.1) ++ bitEncode x = bitEncode y from rfl,
        Bool.eq_iff_iff, hc, feasible_edges_iff hb]
      rw [decodeKG_eq_some_iff.mp hx, cliqueDec, kgDec_encodeKG_eq_true, and_iff_right hb]
    · exact bad (by simp [cliqueToDensest, hx, hb])

/-- **SAT reduces to UNIFORM SPARSEST CUT.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Matula and Shahrokhi (1990); Gupta, Talwar and Witmer
(2013). -/
public theorem satDec_polyManyOneRed_uniformSparsestCut :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec uniformSparsestCutDec := by
  obtain ⟨F, hf, hF⟩ := polyProduce
  have h := isPolyTime_cliqueToDensest
  exact satDec_polyManyOneRed_cliqueDec.trans ⟨reduce F,
    polyIte (h.comp polyIsEmpty) (polyConst []) ((polyPack h polyEncode).comp hf),
    reduce_correct rfl (fun a ha he => by rw [hF]; exact Layout.correct ha he)⟩

/-- **Reductions through the balanced cuts of the sparsest-cut construction.** SAT reduces
to any problem rejecting the empty word for which a polynomial-time map on encoded triples
`(List.range n, es, j)` detects bisections with at most `j` crossing edges. It suffices to
handle budgets below `n` and distinct edges `(u, v)` with `u < v < n`. -/
public theorem satDec_polyManyOneRed_of_bisection {D : DecisionProblem} (hD : D [] = false)
    {F : List Bool → List Bool} (hF : IsPolyTime F)
    (h : ∀ (n : ℕ) (es : List (ℕ × ℕ)) (j : ℕ), j < n → es.Nodup →
      (∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) → (D (F (bitEncode (List.range n, es, j))) = true ↔
        ∃ f : ℕ → Bool, 2 * (List.range n).countP f = n ∧
          es.countP (fun e => f e.1 != f e.2) ≤ j)) :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec D := by
  have hr : PolyRaw (fun a => List.range (produce a).1) := by
    apply (polyProduce.comp PolyRaw.fst).range (C 2 * ((C 3 * X + C 3) * width))
    intro a
    have hlen : a.2.length ≤ (bitEncode a).length := by
      have := PolyRaw.length_le_encode_list a.2
      rw [PolyRaw.encode_prod, List.length_append]
      omega
    change (plan a).total ≤ _
    rw [Layout.total_eq]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by simp only [Layout.half, plan]; omega)
      (TM2Composition.eval_mono width hlen))
  obtain ⟨G, hg, hG⟩ := hr.pair ((polyProduce.comp PolyRaw.snd_fst).pair
    (polyProduce.comp (PolyRaw.snd_snd.comp PolyRaw.fst)))
  have ht := isPolyTime_cliqueToDensest
  refine satDec_polyManyOneRed_cliqueDec.trans ⟨reduce (F ∘ G),
    polyIte (ht.comp polyIsEmpty) (polyConst []) ((polyPack ht polyEncode).comp (hg.comp hF)),
    reduce_correct hD ?_⟩
  intro a ha he
  have hj : (produce a).2.2.1 < (produce a).1 := by
    have := ha.large
    have := (plan a).total_eq
    have := Nat.le_mul_of_pos_left (plan a).l (show 0 < (plan a).half by unfold Layout.half; omega)
    simp only [produce, Layout.target, Layout.budget]
    omega
  obtain ⟨hn, ho⟩ := Layout.graph_good ha he
  rw [Function.comp_apply, hG]
  refine (h _ (produce a).2.1 _ hj hn ho).trans ?_
  exact ⟨fun hb => (Layout.feasible_bounds ha he).1 (Layout.feasible_of_bisection ha he hb),
    (Layout.feasible_bounds ha he).2⟩

end MetaMathlibExt.Complexity.NPComplete.UniformSparsestCut
