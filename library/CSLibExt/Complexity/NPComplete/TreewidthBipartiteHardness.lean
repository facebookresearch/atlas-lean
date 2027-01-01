/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TreewidthBipartiteDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.TreewidthRankedBags
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.PolynomialEncoding.ClampedUnary
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.Fagin.Arith
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Preimage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reducing CLIQUE to treewidth of bipartite graphs

Two large independent sets force two cliques in any completion of small width. Between
these cliques the completed neighborhoods have to be nested. We encode each vertex of the
CLIQUE instance by a row of identical neighborhoods. The number of distinct neighbors of a
set of rows measures the missing edges among them. Ordering a clique first gives the
converse by an explicit sequence of bags.

For `n` input vertices and target `k ≤ n`, put `l = n * (n + 1) + 2`. Each row has
`a = l * (2 * (n - k) + 1)` copies. At the step that introduces row `h`, the bag holds
all copies of rows `h` through `n` and the neighbors of the first `h` rows. Its size is
`(n + 1) * a + l * k² - l * (h - k)²` plus the number of missing edges in the prefix.
Since this last number is less than `l`, only the prefix of size `k` can exceed the
chosen capacity, and it fits exactly when it is a clique.
-/

/-
References for the underlying result, not for the construction here:
H. L. Bodlaender, É. Bonnet, L. Jaffke, D. Knop, P. T. Lima, M. Milanič, S. Ordyniak, S. Pandey
and O. Suchý, Treewidth is NP-complete on cubic graphs, Electronic Journal of Combinatorics
32(3) (2025), #P3.36, doi:10.37236/13205, arXiv:2301.10031, Section 1 (not read; unverified).
H. L. Bodlaender, A tourist guide through treewidth, Acta Cybernetica 11 (1993), 1–21,
Table 1 (not read; unverified).
S. Arnborg, D. G. Corneil and A. Proskurowski, Complexity of finding embeddings in a k-tree,
SIAM Journal on Algebraic and Discrete Methods 8 (1987), doi:10.1137/0608024,
277–284 (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthBipartite

open Treewidth Finset
open MetaMathlibExt.Complexity.KeyTheorems.Fagin.Arith (mul_add_uniq)

/-! ### Width certificates on natural-number labels -/

variable {N K : ℕ} {G : SimpleGraph (Fin N)}

-- A sequence of bags suffices. Assign a vertex to its first occurrence, breaking ties
-- by its label. Isolated vertices need not occur in the sequence.
private theorem of_sequence (P : ℕ → Finset ℕ) (size : ∀ i, #(P i) ≤ K + 1)
    (cover : ∀ x y, G.Adj x y → ∃ i, x.val ∈ P i ∧ y.val ∈ P i)
    (interval : ∀ x i j k, i ≤ j → j ≤ k → x ∈ P i → x ∈ P k → x ∈ P j) :
    TreewidthAtMost G K := by
  classical
  let d (x : Fin N) := if h : ∃ i, x.val ∈ P i then Nat.find h else 0
  have first (x : Fin N) {i} (hi : x.val ∈ P i) : x.val ∈ P (d x) ∧ d x ≤ i := by
    have h : ∃ i, x.val ∈ P i := ⟨i, hi⟩
    simp only [d, dite_eq_left h]
    exact ⟨Nat.find_spec h, Nat.find_min' h hi⟩
  let r (x : Fin N) := d x * N + x.val
  have mono (x y : Fin N) (h : r x ≤ r y) : d x ≤ d y := by
    by_contra! h'
    have := Nat.mul_le_mul_right N h'
    rw [Nat.succ_mul] at this
    unfold r at h
    omega
  have inj (x y : Fin N) (h : r x = r y) : x = y := by
    have he := le_antisymm (mono x y h.le) (mono y x h.ge)
    unfold r at h
    rw [he] at h
    exact Fin.ext (Nat.add_left_cancel h)
  let B (x : Fin N) := univ.filter fun y =>
    x.val ∈ P (d x) ∧ r y < r x ∧ y.val ∈ P (d x)
  have mem (x y) : y ∈ B x ↔ x.val ∈ P (d x) ∧ r y < r x ∧ y.val ∈ P (d x) := by simp [B]
  have earlier (x y : Fin N) {i} (hx : x.val ∈ P i) (hy : y.val ∈ P i)
      (h : r y < r x) : y ∈ B x :=
    (mem x y).mpr ⟨(first x hx).1, h,
      interval _ _ _ _ (mono y x h.le) (first x hx).2 (first y hy).1 hy⟩
  apply treewidthAtMost_of_rankedBags r B
  · intro x
    by_cases h : ∃ i, x.val ∈ P i
    · obtain ⟨_, hi⟩ := h
      have sub : (insert x (B x)).image Fin.val ⊆ P (d x) := by
        intro z hz
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
        rcases mem_insert.mp hy with rfl | hy
        · exact (first _ hi).1
        · exact ((mem _ _).mp hy).2.2
      have hc := (card_le_card sub).trans (size _)
      rw [card_image_of_injective _ Fin.val_injective,
        card_insert_of_notMem (by simp [mem])] at hc
      omega
    · have : B x = ∅ := by simp [B, show ∀ i, x.val ∉ P i by simpa using h]
      simp [this]
  · intro x y h
    obtain ⟨i, hx, hy⟩ := cover x y h
    rcases lt_or_gt_of_ne (mt (inj x y) h.ne) with hlt | hlt
    · exact Or.inr (earlier y x hy hx hlt)
    · exact Or.inl (earlier x y hx hy hlt)
  · intro x
    rcases (B x).eq_empty_or_nonempty with h | h
    · exact Or.inl h
    obtain ⟨p, hp, hmax⟩ := exists_max_image (B x) r h
    obtain ⟨_, hr, hm⟩ := (mem x p).mp hp
    refine Or.inr ⟨p, hr, fun y hy => mem_insert.mpr ?_⟩
    rcases (hmax y hy).eq_or_lt with he | hl
    · exact Or.inl (inj _ _ he)
    · exact Or.inr (earlier p y hm ((mem x y).mp hy).2.2 hl)

-- The completion is reflexive to allow repeated labels in the four-cycle test.
private structure Completion (N K : ℕ) where
  H : ℕ → ℕ → Prop
  symm : ∀ {x y}, H x y → H y x
  bound : ∀ s : Finset ℕ, s ⊆ range N → (∀ x ∈ s, ∀ y ∈ s, H x y) → #s ≤ K + 1
  chord : ∀ {a b c d}, H a b → H b c → H c d → H d a → H a c ∨ H b d

private def touch (B : Fin N → Finset (Fin N)) (x y : Fin N) : Prop :=
  y ∈ insert x (B x) ∨ x ∈ B y

private theorem bag_facts (d : Fin N → ℕ) (B : Fin N → Finset (Fin N))
    (hp : ∀ u, B u = ∅ ∨ ∃ p, d p < d u ∧ B u ⊆ insert p (B p)) (u : Fin N) :
    (∀ v ∈ B u, d v < d u) ∧
      ∀ v ∈ insert u (B u), ∀ w ∈ insert u (B u), touch B v w := by
  induction u using (measure d).wf.induction with
  | h u ih =>
    have small : (∀ v ∈ B u, d v < d u) ∧ ∀ v ∈ B u, ∀ w ∈ B u, touch B v w := by
      rcases hp u with h | ⟨p, h, sub⟩
      · simp [h]
      have prev := ih p h
      refine ⟨?_, fun v hv w hw => prev.2 _ (sub hv) _ (sub hw)⟩
      intro v hv
      rcases mem_insert.mp (sub hv) with rfl | hv
      · exact h
      · exact (prev.1 _ hv).trans h
    refine ⟨small.1, fun v hv w hw => ?_⟩
    rcases mem_insert.mp hv with rfl | hv
    · exact Or.inl hw
    rcases mem_insert.mp hw with rfl | hw
    · exact Or.inr hv
    · exact small.2 _ hv _ hw

private theorem completion (h : TreewidthAtMost G K) :
    ∃ C : Completion N K, ∀ x y, G.Adj x y → C.H x.val y.val := by
  classical
  obtain ⟨d, B, _, hw, he, hp⟩ := h.rankedBags
  have f := bag_facts d B hp
  have top {x y : Fin N} (xy : touch B x y) (hd : d y ≤ d x) : y ∈ insert x (B x) :=
    xy.resolve_right fun bad => (not_lt_of_ge hd) ((f y).1 x bad)
  have symm {x y} (hxy : touch B x y) : touch B y x := by
    unfold touch at *
    simp only [mem_insert] at *
    grind
  have chord {a b c e} (ab : touch B a b) (bc : touch B b c) (ce : touch B c e)
      (ea : touch B e a) : touch B a c ∨ touch B b e := by
    by_cases ma : d b ≤ d a ∧ d e ≤ d a
    · exact Or.inr ((f a).2 _ (top ab ma.1) _ (top (symm ea) ma.2))
    by_cases mc : d b ≤ d c ∧ d e ≤ d c
    · exact Or.inr ((f c).2 _ (top (symm bc) mc.1) _ (top ce mc.2))
    by_cases hb : d e ≤ d b
    · exact Or.inl ((f b).2 _ (top (symm ab) (by omega)) _ (top bc (by omega)))
    · exact Or.inl ((f e).2 _ (top ea (by omega)) _ (top (symm ce) (by omega)))
  let H (x y : ℕ) := ∃ u v : Fin N, u.val = x ∧ v.val = y ∧ touch B u v
  have lift (x y : Fin N) : H x.val y.val ↔ touch B x y := by simp [H, Fin.val_inj]
  refine ⟨⟨H, ?_, ?_, ?_⟩, fun x y e => (lift x y).mpr ?_⟩
  · rintro _ _ ⟨u, v, rfl, rfl, huv⟩
    exact (lift _ _).mpr (symm huv)
  · intro s hs hc
    let t := s.preimage (Fin.val : Fin N → ℕ) Fin.val_injective.injOn
    have ht : #t = #s := by
      have sub : ∀ x ∈ s, x ∈ Set.range (Fin.val : Fin N → ℕ) :=
        fun x hx => ⟨⟨x, mem_range.mp (hs hx)⟩, rfl⟩
      rw [show t = _ from rfl, card_preimage, filter_true_of_mem sub]
    rw [← ht]
    rcases t.eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨x, hx, hmax⟩ := t.exists_max_image d h
    have sub : t ⊆ insert x (B x) := fun y hy =>
      top ((lift x y).mp (hc _ (mem_preimage.mp hx) _ (mem_preimage.mp hy))) (hmax y hy)
    exact (card_le_card sub).trans ((card_insert_le ..).trans (Nat.add_le_add_right (hw x) _))
  · rintro _ _ _ _ ⟨a, b, rfl, rfl, ab⟩ bc ⟨c, e, rfl, rfl, ce⟩ ea
    rw [lift] at bc ea
    rw [lift, lift]
    exact chord ab bc ce ea
  · exact (he _ _ e).imp_left (mem_insert_of_mem ·)

private theorem Completion.guards (C : Completion N K) (s g : Finset ℕ)
    (hg : g ⊆ range N) (big : K + 1 < #g) (h : ∀ x ∈ s, ∀ y ∈ g, C.H x y) :
    ∀ x ∈ s, ∀ y ∈ s, C.H x y := by
  intro x hx y hy
  by_contra hn
  apply big.not_ge (C.bound g hg ?_)
  intro a ha b hb
  exact (C.chord (h x hx a ha) (C.symm (h y hy a ha)) (h y hy b hb)
    (C.symm (h x hx b hb))).resolve_left hn

-- Choose the k smallest rows, keeping a last row to count again in the suffix.
private theorem cut_rows (s : Finset ℕ) (f : ℕ → ℕ) (k : ℕ) (hk : k ≤ #s) :
    ∃ t ⊆ s, #t = k ∧ ∀ i ∈ t, ∀ j ∈ s \ t, f i ≤ f j := by
  induction k with
  | zero => exact ⟨∅, empty_subset _, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨t, ht, he, hc⟩ := ih (by omega)
    have hne : (s \ t).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset ht, he]
      omega
    obtain ⟨u, hu, hmin⟩ := exists_min_image _ f hne
    refine ⟨insert u t, insert_subset (mem_sdiff.mp hu).1 ht, ?_, ?_⟩
    · rw [card_insert_of_notMem (mem_sdiff.mp hu).2, he]
    · intro i hi j hj
      have hj' : j ∈ s \ t := sdiff_subset_sdiff (Subset.refl _) (subset_insert ..) hj
      rcases mem_insert.mp hi with rfl | hi
      · exact hmin j hj'
      · exact hc _ hi _ hj'

/-! ### The guarded incidence graph -/

private structure Grid where
  n : ℕ
  a : ℕ
  r : ℕ
  K : ℕ
  U : ℕ → Finset ℕ

namespace Grid

variable (g : Grid)

private def base := g.r + g.n * g.a
private def count := g.base + (g.K + 2) + (g.K + 2)
private def X := Ico g.base (g.base + (g.K + 2))
private def Y := Ico (g.base + (g.K + 2)) g.count
private def row (i : ℕ) := Ico (g.r + i * g.a) (g.r + (i + 1) * g.a)
private def left (s : Finset ℕ) := s.biUnion g.row
private def right (s : Finset ℕ) := s.biUnion g.U
private def Valid := ∀ i < g.n, g.U i ⊆ range g.r

private theorem row_bounds {i x : ℕ} (hi : i < g.n) (hx : x ∈ g.row i) :
    g.r ≤ x ∧ x < g.base := by
  obtain ⟨h₁, h₂⟩ := mem_Ico.mp hx
  have : (i + 1) * g.a ≤ g.n * g.a := Nat.mul_le_mul_right g.a hi
  unfold base
  omega

private theorem left_size (s : Finset ℕ) : #(g.left s) = #s * g.a := by
  have size (i : ℕ) : #(g.row i) = g.a := by simp [row, Nat.succ_mul, ← Nat.add_assoc]
  have sep (i j : ℕ) (h : i < j) : Disjoint (g.row i) (g.row j) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have : (i + 1) * g.a ≤ j * g.a := Nat.mul_le_mul_right g.a h
    have := (mem_Ico.mp hx).2
    have := (mem_Ico.mp hy).1
    omega
  unfold left
  rw [card_biUnion]
  · simp [size]
  · intro i _ j _ h
    rcases lt_or_gt_of_ne h with h | h
    · exact sep i j h
    · exact (sep j i h).symm

private theorem right_sub (ok : g.Valid) {s : Finset ℕ} (hs : s ⊆ range g.n) :
    g.right s ⊆ range g.r := by
  intro y hy
  obtain ⟨i, hi, hy⟩ := mem_biUnion.mp hy
  exact ok i (mem_range.mp (hs hi)) hy

private def Link (x y : ℕ) : Prop :=
  (∃ i < g.n, x ∈ g.row i ∧ (y ∈ g.X ∨ y ∈ g.U i)) ∨ (x ∈ g.Y ∧ y < g.r)

private def side (x : ℕ) := (g.r ≤ x ∧ x < g.base) ∨ x ∈ g.Y

private theorem bounds (ok : g.Valid) {x y : ℕ} (h : g.Link x y) :
    x < g.count ∧ y < g.count ∧ g.side x ∧ ¬g.side y := by
  rcases h with ⟨i, hi, hx, hy⟩ | ⟨hx, hy⟩
  · have hb := g.row_bounds hi hx
    have hr : g.r ≤ g.base := Nat.le_add_right ..
    have : y ∈ g.X ∨ y < g.r := hy.imp_right fun h => mem_range.mp (ok i hi h)
    simp only [side, X, Y, mem_Ico, count] at this ⊢
    omega
  · have hr : g.r ≤ g.base := Nat.le_add_right ..
    simp only [side, Y, mem_Ico, count] at hx ⊢
    omega

open Classical in
private noncomputable def instanceOf : TreewidthInstance :=
  (g.count, (List.range g.count ×ˢ List.range g.count).filter (fun p => decide (g.Link p.1 p.2)),
    g.K)

private theorem listed (ok : g.Valid) {x y : ℕ} :
    (x, y) ∈ g.instanceOf.2.1 ↔ g.Link x y := by
  simp only [instanceOf, List.mem_filter, List.mem_product, List.mem_range, decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨⟨(g.bounds ok h).1, (g.bounds ok h).2.1⟩, h⟩⟩

private theorem adj {x y : Fin g.count} (ok : g.Valid) :
    (Graph g.instanceOf).Adj x y ↔ g.Link x.val y.val ∨ g.Link y.val x.val := by
  change (Cslib.Complexity.Karp.edgeGraph g.count g.instanceOf.2.1).Adj x y ↔ _
  rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, g.listed ok, g.listed ok]
  refine and_iff_right_of_imp ?_
  rintro h rfl
  have b := g.bounds ok (h.elim id id)
  exact b.2.2.2 b.2.2.1

private theorem wellFormed (ok : g.Valid) : BipartiteWellFormed g.instanceOf := by
  constructor
  · refine ⟨(List.nodup_range.product List.nodup_range).filter _, ?_⟩
    rintro ⟨x, y⟩ h
    obtain ⟨hx, hy, hs, ht⟩ := g.bounds ok ((g.listed ok).mp h)
    exact ⟨hx, hy, fun (e : x = y) => ht (e ▸ hs),
      fun h' => ht (g.bounds ok ((g.listed ok).mp h')).2.2.1⟩
  · apply SimpleGraph.IsBipartiteWith.isBipartite (s := {x | g.side x.val})
      (t := {x | ¬g.side x.val})
    refine ⟨Set.disjoint_left.mpr (fun _ h hn => hn h), ?_⟩
    intro x y h
    rcases (g.adj ok).mp h with h | h
    · exact Or.inl (g.bounds ok h).2.2
    · exact Or.inr (g.bounds ok h).2.2.symm

-- In a completion the two blocks are cliques. Incomparable neighborhoods across
-- the blocks would give a four-cycle without a chord.
private theorem necessary (ok : g.Valid) (ha : 0 < g.a) (h : TreewidthFeasible g.instanceOf)
    {k : ℕ} (hk : k < g.n) :
    ∃ s ⊆ range g.n, #s = k + 1 ∧ (g.n - k) * g.a + #(g.right s) ≤ g.K + 1 := by
  classical
  obtain ⟨C, hc⟩ := completion (N := g.count) (G := Graph g.instanceOf) (K := g.K) h
  have edge {x y} (hl : g.Link x y) : C.H x y := by
    obtain ⟨hx, hy, _⟩ := g.bounds ok hl
    exact hc ⟨x, hx⟩ ⟨y, hy⟩ ((g.adj ok).mpr (Or.inl hl))
  let L := g.left (range g.n)
  let R := range g.r
  have lcl : ∀ x ∈ L, ∀ y ∈ L, C.H x y := by
    apply C.guards L g.X
    · simp only [X, count, subset_iff, mem_Ico, mem_range]
      omega
    · simp [X]
    · intro x hx y hy
      obtain ⟨i, hi, hx⟩ := mem_biUnion.mp hx
      exact edge (Or.inl ⟨i, mem_range.mp hi, hx, Or.inl hy⟩)
  have rcl : ∀ x ∈ R, ∀ y ∈ R, C.H x y := by
    apply C.guards R g.Y
    · exact fun _ hy => mem_range.mpr (mem_Ico.mp hy).2
    · simp [Y, count]
    · exact fun _ hx _ hy => C.symm (edge (Or.inr ⟨hy, mem_range.mp hx⟩))
  let Q (x : ℕ) := R.filter (C.H x)
  have nested {x y} (hx : x ∈ L) (hy : y ∈ L) (hle : #(Q x) ≤ #(Q y)) : Q x ⊆ Q y := by
    intro b hb
    by_contra hnot
    obtain ⟨hr, hxb⟩ := mem_filter.mp hb
    have sub : Q y ⊆ Q x := by
      intro e he
      obtain ⟨he', hye⟩ := mem_filter.mp he
      have ch := C.chord (lcl x hx y hy) hye (rcl e he' b hr) (C.symm hxb)
      exact mem_filter.mpr ⟨he', ch.resolve_right fun hyb => hnot (mem_filter.mpr ⟨hr, hyb⟩)⟩
    exact hnot ((eq_of_subset_of_card_le sub hle).ge hb)
  have pick (i : ℕ) : ∃ x ∈ g.row i, ∀ y ∈ g.row i, #(Q x) ≤ #(Q y) := by
    apply exists_min_image (g.row i) (fun x => #(Q x))
    exact ⟨g.r + i * g.a, mem_Ico.mpr ⟨le_rfl, by rw [Nat.succ_mul]; omega⟩⟩
  choose p hp hmin using pick
  let f (i : ℕ) := #(Q (p i))
  obtain ⟨t, ht, htk, cut⟩ := cut_rows (range g.n) f k (by simp; omega)
  let u := range g.n \ t
  have hu : #u = g.n - k := by rw [show u = _ from rfl, card_sdiff_of_subset ht, card_range, htk]
  obtain ⟨b, hb, low⟩ := exists_min_image u f (card_pos.mp (by omega))
  let s := insert b t
  have hs : s ⊆ range g.n := insert_subset (mem_sdiff.mp hb).1 ht
  have high (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ u) : f i ≤ f j := by
    rcases mem_insert.mp hi with rfl | hi
    · exact low j hj
    · exact cut _ hi _ hj
  have hl {x} (hx : x ∈ g.left u) : x ∈ L ∧ g.r ≤ x ∧ x < g.base := by
    obtain ⟨i, hi, hx⟩ := mem_biUnion.mp hx
    have hi' := (mem_sdiff.mp hi).1
    exact ⟨mem_biUnion.mpr ⟨i, hi', hx⟩, g.row_bounds (mem_range.mp hi') hx⟩
  have hr := g.right_sub ok hs
  have cross {x y} (hx : x ∈ g.left u) (hy : y ∈ g.right s) : C.H x y := by
    obtain ⟨i, hi, hyi⟩ := mem_biUnion.mp hy
    obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hx
    have pi : p i ∈ L := mem_biUnion.mpr ⟨i, hs hi, hp i⟩
    have he : C.H (p i) y := edge (Or.inl ⟨i, mem_range.mp (hs hi), hp i, Or.inr hyi⟩)
    have hle := (high _ hi _ hj).trans (hmin j x hxj)
    exact (mem_filter.mp (nested pi (hl hx).1 hle (mem_filter.mpr ⟨hr hy, he⟩))).2
  have hd : Disjoint (g.left u) (g.right s) :=
    disjoint_left.mpr fun _ hx hy => (mem_range.mp (hr hy)).not_ge (hl hx).2.1
  refine ⟨s, hs, by rw [show s = insert b t from rfl, card_insert_of_notMem
    (mem_sdiff.mp hb).2, htk], ?_⟩
  rw [← hu, ← g.left_size, ← card_union_of_disjoint hd]
  apply C.bound
  · intro x hx
    have : g.r ≤ g.base := Nat.le_add_right ..
    rw [mem_range, count]
    rcases mem_union.mp hx with h | h
    · exact (hl h).2.2.trans_le (by omega)
    · exact (mem_range.mp (hr h)).trans_le (by omega)
  · intro x hx y hy
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact lcl _ (hl hx).1 _ (hl hy).1
    · exact cross hx hy
    · exact C.symm (cross hy hx)
    · exact rcl _ (hr hx) _ (hr hy)

-- Place one guard at a time at each end of the sequence. At an intermediate
-- position the bag consists of the remaining rows and the neighbors seen so far.
private theorem sufficient (ok : g.Valid) (hl : g.n * g.a ≤ g.K) (hr : g.r ≤ g.K)
    (s : Finset ℕ) (hs : s ⊆ range g.n)
    (peak : ∀ t ⊆ range g.n, (#t = #s → t = s) →
      (g.n + 1 - #t) * g.a + #(g.right t) ≤ g.K + 1) : TreewidthFeasible g.instanceOf := by
  let w (i : ℕ) := g.count + (if i ∈ s then i else g.n + i)
  let last := g.count + g.n + g.n
  have time (i) (hi : i < g.n) : g.count ≤ w i ∧ w i < last := by
    unfold w last
    split <;> omega
  let pre (d : ℕ) := (range g.n).filter fun i => w i ≤ d
  let post (d : ℕ) := (range g.n).filter fun i => d ≤ w i
  let A (d : ℕ) := g.left (post d)
  let B (d : ℕ) := if last ≤ d then range g.r else g.right (pre d)
  let F (d : ℕ) := if d ∈ g.X then {d} else (∅ : Finset ℕ)
  let J (d : ℕ) := if last ≤ d ∧ d - last ∈ g.Y then {d - last} else (∅ : Finset ℕ)
  let P (d : ℕ) := A d ∪ B d ∪ F d ∪ J d
  have lm {x d} : x ∈ A d ↔ ∃ i < g.n, d ≤ w i ∧ x ∈ g.row i := by
    simp [A, left, post, and_assoc]
  have rm {x d} : x ∈ B d ↔ (last ≤ d ∧ x < g.r) ∨
      ∃ i < g.n, w i ≤ d ∧ x ∈ g.U i := by
    unfold B
    split
    · rename_i hd
      simp only [hd, true_and, mem_range]
      exact or_iff_left_of_imp (by rintro ⟨i, hi, _, hx⟩; exact mem_range.mp (ok i hi hx)) |>.symm
    · rename_i hd
      simp [hd, right, pre, and_assoc]
  have fm {x d} : x ∈ F d ↔ x ∈ g.X ∧ d = x := by
    unfold F
    split <;> simp only [mem_singleton, notMem_empty] <;> grind
  have jm {x d} : x ∈ J d ↔ x ∈ g.Y ∧ d = last + x := by
    unfold J
    split
    · rename_i h
      rw [mem_singleton]
      exact ⟨fun he => ⟨he.symm ▸ h.2, by omega⟩, fun h => by omega⟩
    · rename_i h
      simp only [notMem_empty, false_iff]
      rintro ⟨hx, rfl⟩
      exact h (by simp [hx])
  have aBound {x d} (h : x ∈ A d) : g.r ≤ x ∧ x < g.base := by
    obtain ⟨i, hi, _, hx⟩ := lm.mp h
    exact g.row_bounds hi hx
  have bBound {x d} (h : x ∈ B d) : x < g.r := by
    rcases rm.mp h with h | ⟨i, hi, _, hx⟩
    · exact h.2
    · exact mem_range.mp (ok i hi hx)
  have together {x y} (h : g.Link x y) : ∃ d, x ∈ P d ∧ y ∈ P d := by
    simp only [P, mem_union, lm, rm, fm, jm]
    rcases h with ⟨i, hi, hx, hy | hy⟩ | ⟨hx, hy⟩
    · have hle : y ≤ w i := by
        have := (time i hi).1
        simp only [X, mem_Ico, count] at hy this
        omega
      exact ⟨y, .inl (.inl (.inl ⟨i, hi, hle, hx⟩)), .inl (.inr ⟨hy, rfl⟩)⟩
    · exact ⟨w i, .inl (.inl (.inl ⟨i, hi, le_rfl, hx⟩)),
        .inl (.inl (.inr (.inr ⟨i, hi, le_rfl, hy⟩)))⟩
    · exact ⟨last + x, .inr ⟨hx, rfl⟩, .inl (.inl (.inr (.inl ⟨by omega, hy⟩)))⟩
  apply of_sequence (N := g.count) (K := g.K) (G := Graph g.instanceOf) P
  · intro d
    by_cases hd : d < g.count
    · have ha : A d = g.left (range g.n) := congrArg g.left
        (filter_true_of_mem fun i hi => hd.le.trans (time i (mem_range.mp hi)).1)
      have hb : B d = ∅ := by
        apply eq_empty_of_forall_notMem
        intro x h
        rcases rm.mp h with h | ⟨i, hi, hw, _⟩
        · unfold last at h; omega
        · have := time i hi; omega
      have hj : J d = ∅ := by simp [J, show ¬last ≤ d by unfold last; omega]
      simp only [P, ha, hb, hj, union_empty]
      apply (card_union_le ..).trans
      rw [left_size, card_range]
      unfold F
      split <;> simp <;> omega
    have hf : F d = ∅ := by
      have : d ∉ g.X := by simp only [X, mem_Ico, count] at hd ⊢; omega
      simp [F, this]
    by_cases he : last ≤ d
    · have ha : A d = ∅ := by
        apply eq_empty_of_forall_notMem
        intro x h
        obtain ⟨i, hi, hdi, _⟩ := lm.mp h
        have := time i hi
        omega
      simp only [P, ha, B, he, ite_true, hf, empty_union, union_empty]
      apply (card_union_le ..).trans
      rw [card_range]
      unfold J
      split <;> simp <;> omega
    have hj : J d = ∅ := by simp [J, he]
    simp only [P, B, ite_eq_right he, hf, hj, union_empty]
    have hp : pre d ⊆ range g.n := filter_subset ..
    have key : #(pre d) = #s → pre d = s := by
      intro eq
      by_cases c : d < g.count + g.n
      · apply eq_of_subset_of_card_le _ eq.ge
        intro i hi
        have hw := (mem_filter.mp hi).2
        by_contra hn
        simp [w, hn] at hw
        omega
      · symm
        apply eq_of_subset_of_card_le _ eq.le
        intro i hi
        have := mem_range.mp (hs hi)
        refine mem_filter.mpr ⟨hs hi, ?_⟩
        simp only [w, hi, ite_true]
        omega
    have hcard : #(post d) ≤ g.n + 1 - #(pre d) := by
      have small : #(post d ∩ pre d) ≤ 1 := by
        rw [card_le_one]
        simp only [post, pre, mem_inter, mem_filter, mem_range, w]
        intro i hi j hj
        split_ifs at * <;> omega
      have hu := card_le_card (union_subset (show post d ⊆ range g.n from filter_subset ..) hp)
      rw [card_range] at hu
      have := card_union_add_card_inter (post d) (pre d)
      omega
    apply (card_union_le ..).trans
    rw [show A d = _ from rfl, left_size]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right g.a hcard) _).trans (peak _ hp key)
  · intro x y h
    rcases (g.adj ok).mp h with h | h
    · exact together h
    · obtain ⟨d, hy, hx⟩ := together h
      exact ⟨d, hx, hy⟩
  · intro x i j k hij hjk hi hk
    have monA {u v} (h : u ≤ v) (hx : x ∈ A v) : x ∈ P u := by
      obtain ⟨a, ha, hl, hx⟩ := lm.mp hx
      exact mem_union_left _ (mem_union_left _ (mem_union_left _ (lm.mpr ⟨a, ha, h.trans hl, hx⟩)))
    have monB {u v} (h : u ≤ v) (hx : x ∈ B u) : x ∈ P v := by
      refine mem_union_left _ (mem_union_left _ (mem_union_right _ (rm.mpr ?_)))
      rcases rm.mp hx with ⟨h₁, h₂⟩ | ⟨a, ha, hl, hx⟩
      · exact .inl ⟨h₁.trans h, h₂⟩
      · exact .inr ⟨a, ha, hl.trans h, hx⟩
    by_cases eq : i = k
    · rwa [show j = i by omega]
    by_cases h : x ∈ A k
    · exact monA hjk h
    by_cases h' : x ∈ B i
    · exact monB hij h'
    simp only [P, mem_union, fm, jm, X, Y, mem_Ico, h, h', or_false, false_or] at hi hk
    have : g.r ≤ g.base := Nat.le_add_right ..
    rcases hi with (hi | hi) | hi
    · have := aBound hi
      rcases hk with (hk | hk) | hk
      · have := bBound hk; omega
      · omega
      · omega
    · rcases hk with (hk | hk) | hk
      · have := bBound hk; omega
      · omega
      · omega
    · rcases hk with (hk | hk) | hk
      · have := bBound hk; omega
      · omega
      · omega

end Grid

/-! ### Ordered pairs and the peak bag size -/

private abbrev Bits := List Bool

open Computability BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.DensestKSubgraph.Internal CliqueCorrect CliqueReduction
open Cslib.Complexity.Karp

private def same (c e : Bits) : Bool :=
  decide (decodeNat (firstFrame c) = decodeNat (firstFrame e)) &&
  decide (decodeNat (afterFrame c) = decodeNat (afterFrame e))

private def hit (es : Bits) (i j : ℕ) := anyF same (delimit (bitEncode i) ++ bitEncode j) es

private def Clique (es : Bits) (s : Finset ℕ) :=
  ∀ i ∈ s, ∀ j ∈ s, i < j → hit es i j = true

-- At most n² missing pairs. One extra layer per pair is reserved for a split token.
private def layers (n : ℕ) := n * (n + 1) + 2
private def copies (n k : ℕ) := layers n * (2 * (n - k) + 1)
private def capacity (n k : ℕ) := (n + 1) * copies n k + layers n * k * k
private def space (n : ℕ) := n * (n + 1) * (layers n + 1)

private abbrev Slot := ℕ × ℕ × ℕ
private def label (n : ℕ) (p : Slot) :=
  (p.1 * (n + 1) + p.2.1) * (layers n + 1) + p.2.2

private def splitLayer (n : ℕ) (es : Bits) (i j t : ℕ) :=
  if t = 0 ∧ i < j ∧ hit es i j = false then layers n else t

private def second (n : ℕ) (es : Bits) (p : Slot) :=
  label n (p.1, p.2.1, splitLayer n es p.1 p.2.1 p.2.2)

private def slots (n : ℕ) (s t : Finset ℕ) := s ×ˢ (t ×ˢ range (layers n))

-- Each row i sees tokens (i,j,t), with j = n giving private tokens, and (j,i,t).
-- At layer zero, split the token for each missing increasing pair.
private def tokens (n : ℕ) (es : Bits) (s : Finset ℕ) :=
  (slots n s (range (n + 1))).image (label n) ∪
    (slots n (range n) s).image (second n es)

private def grid (n k : ℕ) (es : Bits) : Grid :=
  ⟨n, copies n k, space n, capacity n k - 1, fun i => tokens n es {i}⟩

variable {n k : ℕ} {es : Bits} {s : Finset ℕ}

private theorem pack_lt {i j m b : ℕ} (hi : i < m) (hj : j < b) : i * b + j < m * b := by
  have h : (i + 1) * b ≤ m * b := Nat.mul_le_mul_right _ hi
  rw [Nat.succ_mul] at h
  omega

private theorem label_eq {i j t u v z : ℕ} (hj : j ≤ n) (hv : v ≤ n)
    (ht : t ≤ layers n) (hz : z ≤ layers n) (he : label n (i, j, t) = label n (u, v, z)) :
    i = u ∧ j = v ∧ t = z := by
  obtain ⟨h, rfl⟩ := mul_add_uniq (Nat.lt_succ_of_le ht) (Nat.lt_succ_of_le hz) he
  obtain ⟨rfl, rfl⟩ := mul_add_uniq (Nat.lt_succ_of_le hj) (Nat.lt_succ_of_le hv) h
  exact ⟨rfl, rfl, rfl⟩

private theorem layer_le (es : Bits) (i j : ℕ) {t : ℕ} (ht : t < layers n) :
    splitLayer n es i j t ≤ layers n := by unfold splitLayer; split <;> omega

private theorem token_mem {x : ℕ} : x ∈ tokens n es s ↔
    (∃ i ∈ s, ∃ j < n + 1, ∃ t < layers n, label n (i, j, t) = x) ∨
    (∃ i < n, ∃ j ∈ s, ∃ t < layers n, second n es (i, j, t) = x) := by
  simp only [tokens, slots, mem_union, mem_image, Prod.exists, mem_product, mem_range]
  simp only [and_assoc, exists_and_left]

private theorem right_eq (n k : ℕ) (es : Bits) (s : Finset ℕ) :
    (grid n k es).right s = tokens n es s := by
  ext x
  simp only [Grid.right, grid, mem_biUnion, token_mem, mem_singleton]
  grind

private theorem valid (n k : ℕ) (es : Bits) : (grid n k es).Valid := by
  change ∀ i < n, tokens n es {i} ⊆ range (space n)
  intro i hi x hx
  rw [mem_range]
  rcases token_mem.mp hx with ⟨u, hu, j, hj, t, ht, rfl⟩ | ⟨u, hu, j, hj, t, ht, rfl⟩
  · obtain rfl := mem_singleton.mp hu
    exact pack_lt (pack_lt hi hj) (Nat.lt_succ_of_lt ht)
  · obtain rfl := mem_singleton.mp hj
    exact pack_lt (pack_lt hu (Nat.lt_succ_of_lt hi)) (Nat.lt_succ_of_le (layer_le es u j ht))

private def common (n : ℕ) (es : Bits) (s : Finset ℕ) :=
  (slots n s s).filter fun p => splitLayer n es p.1 p.2.1 p.2.2 < layers n

private def missing (n : ℕ) (es : Bits) (s : Finset ℕ) :=
  slots n s s \ common n es s

private theorem missing_lt (es : Bits) (hs : s ⊆ range n) : #(missing n es s) < layers n := by
  have sub : missing n es s ⊆ range n ×ˢ (range n ×ˢ {0}) := by
    rintro ⟨i, j, t⟩ h
    obtain ⟨ht, hnot⟩ := mem_sdiff.mp h
    obtain ⟨hi, hj, ht'⟩ := mem_product.mp ht |>.imp_right mem_product.mp
    have hz : t = 0 := by
      by_contra hn
      exact hnot (mem_filter.mpr ⟨ht, by simpa [splitLayer, hn] using mem_range.mp ht'⟩)
    exact mem_product.mpr ⟨hs hi, mem_product.mpr ⟨hs hj, mem_singleton.mpr hz⟩⟩
  apply lt_of_le_of_lt (card_le_card sub)
  simp [layers, Nat.mul_succ]
  omega

private theorem missing_zero : #(missing n es s) = 0 ↔ Clique es s := by
  rw [card_eq_zero, missing, sdiff_eq_empty_iff_subset]
  constructor
  · intro h i hi j hj hij
    have ht : (i, j, 0) ∈ slots n s s := by simp [slots, hi, hj, layers]
    have hh := (mem_filter.mp (h ht)).2
    by_contra! hn
    simp [splitLayer, hij, hn] at hh
  · intro h
    rintro ⟨i, j, t⟩ ht
    obtain ⟨hi, hj, ht'⟩ := mem_product.mp ht |>.imp_right mem_product.mp
    refine mem_filter.mpr ⟨ht, ?_⟩
    change splitLayer n es i j t < layers n
    unfold splitLayer
    split
    · rename_i he
      have := h i hi j hj he.2.1
      simp [this] at he
    · exact mem_range.mp ht'

private theorem second_inj (es : Bits) (hs : s ⊆ range n) :
    Set.InjOn (second n es) (slots n (range n) s : Set Slot) := by
  rintro ⟨i, j, t⟩ h ⟨u, v, z⟩ h' e
  obtain ⟨_, hj, ht⟩ := mem_product.mp h |>.imp_right mem_product.mp
  obtain ⟨_, hv, hz⟩ := mem_product.mp h' |>.imp_right mem_product.mp
  have ht' : t < layers n := mem_range.mp ht
  have hz' : z < layers n := mem_range.mp hz
  obtain ⟨rfl, rfl, he⟩ := label_eq (i := i) (j := j) (u := u) (v := v)
    (mem_range.mp (hs hj)).le (mem_range.mp (hs hv)).le
    (layer_le es i j ht') (layer_le es u v hz') e
  simp only [Prod.mk.injEq, true_and]
  unfold splitLayer at he
  split_ifs at he <;> omega

-- Both maps are injective on their own domains. Their intersection counts exactly
-- those internal ordered pairs and layers whose tokens were not split.
private theorem token_count (es : Bits) (hs : s ⊆ range n) :
    #(tokens n es s) + layers n * #s * #s =
      layers n * (2 * n + 1) * #s + #(missing n es s) := by
  let A := slots n s (range (n + 1))
  let B := slots n (range n) s
  have ia : Set.InjOn (label n) (A : Set Slot) := by
    rintro ⟨i, j, t⟩ h ⟨u, v, z⟩ h' he
    obtain ⟨_, hj, ht⟩ := mem_product.mp h |>.imp_right mem_product.mp
    obtain ⟨_, hv, hz⟩ := mem_product.mp h' |>.imp_right mem_product.mp
    obtain ⟨rfl, rfl, rfl⟩ := label_eq (Nat.le_of_lt_succ (mem_range.mp hj))
      (Nat.le_of_lt_succ (mem_range.mp hv)) (mem_range.mp ht).le (mem_range.mp hz).le he
    rfl
  have sub : common n es s ⊆ B := by
    intro p hp
    obtain ⟨hi, ht⟩ := mem_product.mp (mem_filter.mp hp).1
    exact mem_product.mpr ⟨hs hi, ht⟩
  have inter : A.image (label n) ∩ B.image (second n es) =
      (common n es s).image (second n es) := by
    ext x
    constructor
    · intro hx
      obtain ⟨ha, hb⟩ := mem_inter.mp hx
      obtain ⟨⟨i, j, t⟩, h, rfl⟩ := mem_image.mp ha
      obtain ⟨⟨u, v, z⟩, h', he⟩ := mem_image.mp hb
      obtain ⟨hi, hj, ht⟩ := mem_product.mp h |>.imp_right mem_product.mp
      obtain ⟨_, hv, hz⟩ := mem_product.mp h' |>.imp_right mem_product.mp
      obtain ⟨rfl, rfl, hz'⟩ := label_eq (i := u) (j := v) (u := i) (v := j) (z := t)
        (mem_range.mp (hs hv)).le
        (Nat.le_of_lt_succ (mem_range.mp hj)) (layer_le es u v (mem_range.mp hz))
        (mem_range.mp ht).le he
      exact mem_image.mpr ⟨(u, v, z), mem_filter.mpr ⟨mem_product.mpr ⟨hi,
        mem_product.mpr ⟨hv, hz⟩⟩, hz'.trans_lt (mem_range.mp ht)⟩, he⟩
    · intro h
      obtain ⟨⟨i, j, t⟩, ht, rfl⟩ := mem_image.mp h
      obtain ⟨h, he⟩ := mem_filter.mp ht
      obtain ⟨hi, hj, _⟩ := mem_product.mp h |>.imp_right mem_product.mp
      exact mem_inter.mpr ⟨mem_image.mpr ⟨(i, j, splitLayer n es i j t),
        mem_product.mpr ⟨hi, mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_lt
          (mem_range.mp (hs hj))), mem_range.mpr he⟩⟩, rfl⟩, mem_image.mpr ⟨_, sub ht, rfl⟩⟩
  have h := card_union_add_card_inter (A.image (label n)) (B.image (second n es))
  rw [inter, card_image_of_injOn ((second_inj es hs).mono (show (common n es s : Set Slot) ⊆ B
    from sub)), card_image_of_injOn ia, card_image_of_injOn (second_inj es hs)] at h
  have h' := card_sdiff_add_card_eq_card (show common n es s ⊆ slots n s s from filter_subset ..)
  change #(tokens n es s) + #(common n es s) = #A + #B at h
  change #(missing n es s) + #(common n es s) = #(slots n s s) at h'
  simp only [A, B, slots, card_product, card_range] at h h'
  linarith only [h, h']

private theorem copies_pos (n k : ℕ) : 0 < copies n k := by
  unfold copies layers
  positivity

private theorem cap_pos (n k : ℕ) : n * copies n k < capacity n k := by
  rw [capacity, Nat.succ_mul]
  have := copies_pos n k
  omega

private theorem space_lt (hk : k ≤ n) : space n < capacity n k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  unfold space capacity copies
  rw [Nat.add_sub_cancel_left]
  have hp : 0 < layers (k + d) := by simp [layers]
  have h : (k + d) * (k + d + 1) < layers (k + d) := by simp [layers]
  linarith only [h, Nat.zero_le (layers (k + d) * d * d), Nat.zero_le (layers (k + d) * d)]

-- The excess over capacity is the number of missing edges minus layers * (k - |s|)².
private theorem peak_iff (hk : k ≤ n) (hs : s ⊆ range n) :
    (n + 1 - #s) * copies n k + #(tokens n es s) ≤ capacity n k ↔ (#s = k → Clique es s) := by
  have hsn := card_le_card hs
  rw [card_range] at hsn
  have base := congrArg (fun d => d * copies n k) (Nat.sub_add_cancel (show #s ≤ n + 1 by omega))
  have hc : copies n k + 2 * layers n * k = layers n * (2 * n + 1) := by
    unfold copies
    linarith only [congrArg (fun d => layers n * d) (Nat.sub_add_cancel hk)]
  have eq : (n + 1 - #s) * copies n k + #(tokens n es s) + layers n * (#s * #s + k * k) =
      capacity n k + #(missing n es s) + layers n * (2 * #s * k) := by
    unfold capacity
    linarith only [base, congrArg (· * #s) hc, token_count es hs]
  by_cases e : #s = k
  · rw [e, show k * k + k * k = 2 * k * k by ring] at eq
    rw [e, imp_iff_right rfl, ← missing_zero (n := n)]
    omega
  · have h : 2 * #s * k + 1 ≤ #s * #s + k * k := by
      rcases lt_or_gt_of_ne e with h | h
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
        rw [hd]
        nlinarith
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
        rw [hd]
        nlinarith
    have := Nat.mul_le_mul_left (layers n) h
    have := missing_lt es hs
    simp only [e, false_implies, iff_true]
    linarith

private theorem grid_correct (hk : k ≤ n) (es : Bits) :
    TreewidthFeasible (grid n k es).instanceOf ↔ ∃ s ⊆ range n, #s = k ∧ Clique es s := by
  have cap : capacity n k - 1 + 1 = capacity n k := by have := cap_pos n k; omega
  constructor
  · intro h
    cases k with
    | zero => exact ⟨∅, empty_subset _, rfl, by simp [Clique]⟩
    | succ k =>
      obtain ⟨s, hs, hcard, bound⟩ := (grid n (k + 1) es).necessary (valid _ _ _) (copies_pos ..) h
        (k := k) hk
      refine ⟨s, hs, hcard, (peak_iff hk hs).mp ?_ hcard⟩
      rw [right_eq] at bound
      change (n - k) * copies n (k + 1) + #(tokens n es s) ≤ capacity n (k + 1) - 1 + 1 at bound
      rw [hcard, Nat.succ_sub_succ_eq_sub, ← cap]
      exact bound
  · rintro ⟨s, hs, hcard, hc⟩
    apply (grid n k es).sufficient (valid _ _ _) _ _ s hs
    · intro t ht h
      rw [right_eq]
      change (n + 1 - #t) * copies n k + #(tokens n es t) ≤ capacity n k - 1 + 1
      rw [cap, peak_iff hk ht]
      intro he
      rwa [h (he.trans hcard.symm)]
    · exact Nat.le_sub_one_of_lt (cap_pos n k)
    · exact Nat.le_sub_one_of_lt (space_lt hk)

/-! ### Testing adjacency and emitting the instance in polynomial time -/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode)

private def Test (P : Bits → Prop) : Prop :=
  ∃ f : Bits → Bool, IsPolyTime f ∧ ∀ x, f x = true ↔ P x

section

variable {a b n k i j t x y : Bits → ℕ} {es : Bits → Bits} {P Q : Bits → Prop}

private theorem liftCount (ha : PolyCount a) : PolyCount (fun z => a (afterFrame z)) :=
  polyAfterFrame.comp ha

private theorem subCount (ha : PolyCount a) (hb : PolyCount b) :
    PolyCount (fun z => a z - b z) := by
  have h := polyCountIterate polyTail (by simp) hb ha
  simpa only [PolyCount, List.tail_iterate, List.drop_replicate] using h

private theorem Test.conj (hp : Test P) (hq : Test Q) : Test (fun z => P z ∧ Q z) := by
  obtain ⟨p, hp, ep⟩ := hp
  obtain ⟨q, hq, eq⟩ := hq
  exact ⟨_, IsPolyTime.combine Bool.and hp hq, fun z => by simp [ep, eq]⟩

private theorem Test.disj (hp : Test P) (hq : Test Q) : Test (fun z => P z ∨ Q z) := by
  obtain ⟨p, hp, ep⟩ := hp
  obtain ⟨q, hq, eq⟩ := hq
  exact ⟨_, IsPolyTime.combine Bool.or hp hq, fun z => by simp [ep, eq]⟩

private theorem eqTest (ha : PolyCount a) (hb : PolyCount b) : Test (fun z => a z = b z) :=
  ⟨_, ha.eq hb, fun _ => decide_eq_true_iff⟩

private theorem leTest (ha : PolyCount a) (hb : PolyCount b) : Test (fun z => a z ≤ b z) :=
  ⟨_, ha.le hb, fun _ => decide_eq_true_iff⟩

private theorem ltTest (ha : PolyCount a) (hb : PolyCount b) : Test (fun z => a z < b z) :=
  leTest (ha.add (.const 1)) hb

private theorem boundedTest (hn : PolyCount n) {p : Bits → ℕ → Prop}
    (hp : Test (fun z => p (afterFrame z) (firstFrame z).length)) :
    Test (fun z => ∃ i < n z, p z i) := by
  obtain ⟨f, hf, ef⟩ := hp
  let arg (z : Bits) (i : ℕ) := delimit (List.replicate i false) ++ z
  let emit (z : Bits) (i : ℕ) := if f (arg z i) then [false] else []
  have h := Cslib.Complexity.PolynomialEncoding.polyFlatMapRange (f := emit) hn
    (polyIte ((polyPack (PolyCount.length polyFirstFrame) polyAfterFrame).comp hf)
      (polyConst [false]) (polyConst []))
  refine ⟨_, polyNotB (h.comp polyIsEmpty), fun z => ?_⟩
  simp [List.flatMap_eq_nil_iff, emit, ef, arg]

private theorem layerCount (hn : PolyCount n) : PolyCount (fun z => layers (n z)) :=
  (hn.mul (hn.add (.const 1))).add (.const 2)

private theorem labelCount (hn : PolyCount n) (hi : PolyCount i) (hj : PolyCount j)
    (ht : PolyCount t) : PolyCount (fun z => label (n z) (i z, j z, t z)) :=
  (((hi.mul (hn.add (.const 1))).add hj).mul ((layerCount hn).add (.const 1))).add ht

private theorem splitCount (hn : PolyCount n) (he : IsPolyTime es) (hi : PolyCount i)
    (hj : PolyCount j) (ht : PolyCount t) :
    PolyCount (fun z => splitLayer (n z) (es z) (i z) (j z) (t z)) := by
  have samePoly : IsPolyTime fun z => same (firstFrame z) (afterFrame z) :=
    IsPolyTime.combine Bool.and
      (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
      (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))
  have miss : Test (fun z => hit (es z) (i z) (j z) = false) :=
    ⟨_, polyNotB (polyAnyF samePoly (polyPack hi.binary hj.binary) he), fun _ => by simp [hit]⟩
  obtain ⟨p, hp, ep⟩ := (eqTest ht (.const 0)).conj ((ltTest hi hj).conj miss)
  unfold PolyCount
  convert polyIte hp (layerCount hn) ht using 2 with z
  simp only [splitLayer, ep]
  split <;> rfl

private theorem tokenTest (hn : PolyCount n) (he : IsPolyTime es) (hi : PolyCount i)
    (hy : PolyCount y) : Test (fun z => y z ∈ tokens (n z) (es z) {i z}) := by
  simp only [token_mem, mem_singleton, exists_eq_left]
  apply Test.disj
  · apply boundedTest (hn.add (.const 1))
    apply boundedTest (layerCount (liftCount hn))
    exact eqTest (labelCount (liftCount (liftCount hn)) (liftCount (liftCount hi))
      (liftCount (PolyCount.length polyFirstFrame)) (PolyCount.length polyFirstFrame))
      (liftCount (liftCount hy))
  · apply boundedTest hn
    apply boundedTest (layerCount (liftCount hn))
    have hn' := liftCount (liftCount hn)
    have hj := liftCount (PolyCount.length polyFirstFrame)
    have hi' := liftCount (liftCount hi)
    have he' := polyAfterFrame.comp (polyAfterFrame.comp he)
    exact eqTest (labelCount hn' hj hi' (splitCount hn' he' hj hi'
      (PolyCount.length polyFirstFrame))) (liftCount (liftCount hy))

private theorem copyCount (hn : PolyCount n) (hk : PolyCount k) :
    PolyCount (fun z => copies (n z) (k z)) :=
  (layerCount hn).mul (((PolyCount.const 2).mul (subCount hn hk)).add (.const 1))

private theorem spaceCount (hn : PolyCount n) : PolyCount (fun z => space (n z)) :=
  (hn.mul (hn.add (.const 1))).mul ((layerCount hn).add (.const 1))

private theorem widthCount (hn : PolyCount n) (hk : PolyCount k) :
    PolyCount (fun z => capacity (n z) (k z) - 1) :=
  subCount (((hn.add (.const 1)).mul (copyCount hn hk)).add (((layerCount hn).mul hk).mul hk))
    (.const 1)

private theorem linkTest (hn : PolyCount n) (hk : PolyCount k) (he : IsPolyTime es)
    (hx : PolyCount x) (hy : PolyCount y) :
    Test (fun z => (grid (n z) (k z) (es z)).Link (x z) (y z)) := by
  have a := copyCount hn hk
  have r := spaceCount hn
  have start := r.add (hn.mul a)
  have guards := (widthCount hn hk).add (.const 2)
  have mid := start.add guards
  simp only [Grid.Link, Grid.row, Grid.X, Grid.Y, mem_Ico]
  apply Test.disj
  · apply boundedTest hn
    have hi := PolyCount.length polyFirstFrame
    have low := (liftCount r).add (hi.mul (liftCount a))
    have high := (liftCount r).add ((hi.add (.const 1)).mul (liftCount a))
    exact ((leTest low (liftCount hx)).conj (ltTest (liftCount hx) high)).conj
      (((leTest (liftCount start) (liftCount hy)).conj (ltTest (liftCount hy) (liftCount mid))).disj
        (tokenTest (liftCount hn) (polyAfterFrame.comp he) hi (liftCount hy)))
  · exact ((leTest mid hx).conj (ltTest hx (mid.add guards))).conj (ltTest hy r)

private theorem gridPoly (hn : PolyCount n) (hk : PolyCount k) (he : IsPolyTime es) :
    IsPolyTime (fun z => bitEncode (grid (n z) (k z) (es z)).instanceOf) := by
  classical
  let g (z : Bits) := grid (n z) (k z) (es z)
  have total : PolyCount (fun z => (g z).count) := by
    have guards := (widthCount hn hk).add (.const 2)
    exact (((spaceCount hn).add (hn.mul (copyCount hn hk))).add guards).add guards
  let emit (z : Bits) (u v : ℕ) := if (g z).Link u v then delimit (bitEncode (u, v)) else []
  have enc (z : Bits) : bitEncode (g z).instanceOf.2.1 =
      (List.range (g z).count).flatMap fun u =>
        (List.range (g z).count).flatMap fun v => emit z u v := by
    let pairs := List.range (g z).count ×ˢ List.range (g z).count
    have eq : pairs.flatMap (fun p => emit z p.1 p.2) =
        (List.range (g z).count).flatMap fun u =>
          (List.range (g z).count).flatMap fun v => emit z u v := by
      simp only [pairs, SProd.sprod, List.product, List.flatMap_assoc, List.flatMap_map]
    rw [← eq]
    change bitEncode (pairs.filter fun p => decide ((g z).Link p.1 p.2)) = _
    induction pairs with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.filter_cons, decide_eq_true_eq, List.flatMap_cons, emit] at *
      split
      · exact congrArg (fun r => delimit (bitEncode p) ++ r) ih
      · exact ih
  have edges : IsPolyTime (fun z => bitEncode (g z).instanceOf.2.1) := by
    simp_rw [enc]
    apply Cslib.Complexity.PolynomialEncoding.polyFlatMapRange total
    apply Cslib.Complexity.PolynomialEncoding.polyFlatMapRange (liftCount total)
    have v := PolyCount.length polyFirstFrame
    have u := liftCount v
    obtain ⟨p, hp, ep⟩ := linkTest (liftCount (liftCount hn)) (liftCount (liftCount hk))
      (polyAfterFrame.comp (polyAfterFrame.comp he)) u v
    convert polyIte hp (polyPack (polyPack u.binary v.binary) (polyConst [])) (polyConst [])
      using 2 with z
    simp only [emit, g, ep, List.append_nil]
    rfl
  exact polyPack total.binary (polyPack edges (widthCount hn hk).binary)

private def clipped (p z : Bits) := min (decodeNat p) z.length

private theorem clippedCount (he : IsPolyTime es) : PolyCount (fun z => clipped (es z) z) := by
  have hi : IsPolyTime (fun z : Bits => z) := polyDecode polyEncode
  have h := ((polyPack he hi).comp isPolyTime_clampedUnary).comp polyTail
  have count := PolyCount.length h
  simpa [Function.comp_def, clampedUnary, undelimit_delimit, clipped] using count

end

-- On correct inputs the two unary headers fit in the input length. The clipping
-- also bounds every loop in the polynomial-time proof on arbitrary strings.
private def num (z : Bits) := clipped (firstFrame (cliqueToDensest z)) z
private def goalSize (z : Bits) :=
  clipped (firstFrame (afterFrame (afterFrame (cliqueToDensest z)))) z
private def sourceEdges (z : Bits) := firstFrame (afterFrame (cliqueToDensest z))

private noncomputable def reduce (z : Bits) :=
  if (cliqueToDensest z).isEmpty then []
  else if goalSize z ≤ num z then bitEncode (grid (num z) (goalSize z) (sourceEdges z)).instanceOf
  else []

private theorem reduce_poly : IsPolyTime reduce := by
  have h := isPolyTime_cliqueToDensest
  have hn : PolyCount num := clippedCount (h.comp polyFirstFrame)
  have hk : PolyCount goalSize :=
    clippedCount (((h.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame)
  have he : IsPolyTime sourceEdges := (h.comp polyAfterFrame).comp polyFirstFrame
  unfold reduce
  simpa only [Function.comp_def, decide_eq_true_eq] using
    polyIte (h.comp polyIsEmpty) (polyConst [])
      (polyIte (hk.le hn) (gridPoly hn hk he) (polyConst []))

private theorem hit_iff (edges : List (ℕ × ℕ)) (i j : ℕ) :
    hit (bitEncode edges) i j = true ↔ (i, j) ∈ edges := by
  unfold hit
  rw [anyF_decode (bitDecode_bitEncode edges) (Q := fun e => decide ((i, j) = e)) ?_]
  · simp
  · rintro b ⟨u, v⟩ h
    obtain ⟨h₁, h₂⟩ := decode_pair_fields h
    change some (decodeNat (firstFrame b)) = some u at h₁
    change some (decodeNat (afterFrame b)) = some v at h₂
    apply Bool.eq_iff_iff.mpr
    simp [same, Option.some.inj h₁, Option.some.inj h₂, BinaryNatEncoding.bitEncode_nat,
      decode_encodeNat]

private theorem read_grid {bits : Bits} (hb : bits.length = (pairs n).length) :
    reduce (encodeKG k n bits) = if k ≤ n then
      bitEncode (grid n k (bitEncode (edgesOfBits n bits))).instanceOf else [] := by
  let z := encodeKG k n bits
  have h : cliqueToDensest z = delimit (bitEncode n) ++
      (delimit (bitEncode (edgesOfBits n bits)) ++
        (delimit (bitEncode k) ++ bitEncode (k.choose 2))) := by
    simp only [z, cliqueToDensest, decodeKG_encodeKG, hb, ite_true]
    rfl
  have hn : n ≤ z.length := by simp [z, encodeKG]; omega
  have hk : k ≤ z.length := by simp [z, encodeKG]
  have he : (cliqueToDensest z).isEmpty = false := by
    rw [h]
    cases bitEncode n <;> rfl
  change reduce z = _
  rw [reduce, he]
  simp only [Bool.false_eq_true, ite_false, goalSize, num, sourceEdges, h, clipped,
    afterFrame_delimit, firstFrame_delimit, BinaryNatEncoding.bitEncode_nat, decode_encodeNat,
    min_eq_left hn, min_eq_left hk]

private theorem correct (z : Bits) : cliqueDec z = treewidthBipartiteDec (reduce z) := by
  have empty : treewidthBipartiteDec [] = false := rfl
  have bad (he : cliqueToDensest z = []) : treewidthBipartiteDec (reduce z) = false := by
    rw [reduce, he]
    exact empty
  cases hz : decodeKG z with
  | none =>
    rw [bad (by simp [cliqueToDensest, hz])]
    exact kgDec_of_decodeKG_eq_none hz
  | some v =>
    obtain ⟨k, n, bits⟩ := v
    apply Bool.eq_iff_iff.mpr
    change kgDec _ _ = true ↔ _
    by_cases hb : bits.length = (pairs n).length
    · rw [decodeKG_eq_some_iff] at hz
      subst z
      rw [kgDec_encodeKG_eq_true, and_iff_right hb, exists_natClique_iff, read_grid hb]
      by_cases hk : k ≤ n
      · rw [ite_eq_left hk, treewidthBipartiteDec, bitDecode_bitEncode]
        simp only [decide_eq_true_eq, and_iff_right ((grid n k _).wellFormed (valid _ _ _)),
          grid_correct hk]
        refine exists_congr fun s => ?_
        have sub : s ⊆ range n ↔ ∀ i ∈ s, i < n := by simp [subset_iff]
        rw [sub]
        apply and_congr_right
        intro hs
        apply and_congr_right
        intro _
        unfold Clique
        exact forall_congr' fun i => forall_congr' fun _ => forall_congr' fun j =>
          forall_congr' fun hj => forall_congr' fun hij =>
            ((hit_iff _ _ _).trans (mem_edges hb hij (hs _ hj))).symm
      · rw [ite_eq_right hk, empty]
        refine iff_of_false ?_ (by decide)
        rintro ⟨s, hs, hc, _⟩
        have := card_le_card (show s ⊆ range n from fun i hi => mem_range.mpr (hs i hi))
        rw [card_range, hc] at this
        exact hk this
    · rw [bad (by simp [cliqueToDensest, hz, hb]), decodeKG_eq_some_iff.mp hz,
        kgDec_encodeKG_eq_true]
      simp [hb]

/-- **SAT reduces to TREEWIDTH OF BIPARTITE GRAPHS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Bodlaender et al. (2025), Section 1; Bodlaender (1993),
Table 1; Arnborg, Corneil and Proskurowski (1987). -/
public theorem satDec_polyManyOneRed_treewidthBipartite :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec treewidthBipartiteDec :=
  satDec_polyManyOneRed_cliqueDec.trans ⟨reduce, reduce_poly, correct⟩

end MetaMathlibExt.Complexity.NPComplete.TreewidthBipartite
