/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# CHROMATIC INDEX of k-regular graphs (fixed k ≥ 3) is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), open problem [OPEN5] CHROMATIC INDEX;
I. Holyer, "The NP-completeness of edge-coloring", SIAM Journal on Computing 10(4) (1981),
718-720, doi:10.1137/0210055 (`k = 3`);
D. Leven and Z. Galil, "NP completeness of finding the chromatic index of regular graphs",
Journal of Algorithms 4(1) (1983), 35-44, doi:10.1016/0196-6774(83)90032-9 (`k ≥ 4`);
restated as Theorem 2 of E. Galby, P. T. Lima, D. Paulusma and B. Ries, "Classifying
k-Edge Colouring for H-free graphs", Information Processing Letters 146 (2019), 39-43,
doi:10.1016/j.ipl.2019.02.006 (arXiv:1810.04379).
-/
module

public import CSLibExt.Complexity.NPComplete.ChromaticIndexRegular
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil

/-!
# SAT reduces to CHROMATIC INDEX of k-regular graphs

This module proves `satDec_polyManyOneRed_chromaticIndexRegular`: for every fixed `k ≥ 3`, SAT
has a polynomial-time many-one reduction to CHROMATIC INDEX of `k`-regular graphs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticIndexRegular

open MetaMathlibExt BitstringEncoding Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding

/-! ### Loopless multigraphs and their edge colorings -/

-- Two edges meet when they share an endpoint.
private def Meet (e f : ℕ × ℕ) : Prop := e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2

-- A `k`-edge-coloring of the multigraph with edge list `es` colors list positions: distinct
-- positions holding meeting edges get distinct colors.
private def MColoring (k : ℕ) (es : List (ℕ × ℕ)) (c : ℕ → ℕ) : Prop :=
  (∀ i < es.length, c i < k) ∧
    ∀ i j (hi : i < es.length) (hj : j < es.length), i ≠ j → Meet es[i] es[j] → c i ≠ c j

-- The degree of `v` in the multigraph: the number of list positions holding an edge at `v`.
private def mdeg (es : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  ((Finset.range es.length).filter fun i =>
    (es.getD i (0, 0)).1 = v ∨ (es.getD i (0, 0)).2 = v).card

-- A loopless `k`-regular multigraph on `n` vertices.
private def MRegular (k n : ℕ) (es : List (ℕ × ℕ)) : Prop :=
  (∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) ∧ ∀ v < n, mdeg es v = k

/-! ### Simplification by copies of `K_{k,k}` minus an edge -/

-- The vertices of the copy for the `i`-th edge: `left n k i a` and `right n k i b` for `a, b < k`.
private def left (n k i a : ℕ) : ℕ := n + 2 * k * i + a

private def right (n k i b : ℕ) : ℕ := n + 2 * k * i + k + b

-- The pairs `(a, b)` with `a, b < k`, except `(0, 0)`.
private def corePairs (k : ℕ) : List (ℕ × ℕ) :=
  ((List.range k).flatMap fun a => (List.range k).map fun b => (a, b)).filter fun ab =>
    ab ≠ (0, 0)

-- The edges replacing the `i`-th edge `(p, q)`: `(p, left 0)`, `(right 0, q)` and the edges of
-- `K_{k,k}` minus `(left 0, right 0)`.
private def block (n k : ℕ) (ei : (ℕ × ℕ) × ℕ) : List (ℕ × ℕ) :=
  (ei.1.1, left n k ei.2 0) :: (right n k ei.2 0, ei.1.2) ::
    (corePairs k).map fun ab => (left n k ei.2 ab.1, right n k ei.2 ab.2)

-- The simple graph replacing a multigraph on `n` vertices.
private def simplify (k : ℕ) (g : ℕ × List (ℕ × ℕ)) : ChromaticIndexRegularInstance :=
  (g.1 + 2 * k * g.2.length, g.2.zipIdx.flatMap (block g.1 k))

/-! #### The entries of the simplified edge list -/

private theorem mem_corePairs {k : ℕ} {ab : ℕ × ℕ} :
    ab ∈ corePairs k ↔ ab.1 < k ∧ ab.2 < k ∧ ab ≠ (0, 0) := by
  obtain ⟨a, b⟩ := ab
  simp only [corePairs, List.mem_filter, List.mem_flatMap, List.mem_range, List.mem_map,
    Prod.mk.injEq, ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨a', ha', b', hb', rfl, rfl⟩, h⟩
    exact ⟨ha', hb', h⟩
  · rintro ⟨ha, hb, h⟩
    exact ⟨⟨a, ha, b, hb, rfl, rfl⟩, h⟩

private theorem mem_block {n k i p q : ℕ} {e : ℕ × ℕ} :
    e ∈ block n k ((p, q), i) ↔ e = (p, left n k i 0) ∨ e = (right n k i 0, q) ∨
      ∃ a b, a < k ∧ b < k ∧ (a, b) ≠ (0, 0) ∧ e = (left n k i a, right n k i b) := by
  simp only [block, List.mem_cons, List.mem_map, mem_corePairs]
  constructor
  · rintro (h | h | ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨a, b, ha, hb, hab, rfl⟩)
  · rintro (h | h | ⟨a, b, ha, hb, hab, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨(a, b), ⟨ha, hb, hab⟩, rfl⟩)

private theorem mem_simplify {k n : ℕ} {es : List (ℕ × ℕ)} {e : ℕ × ℕ} :
    e ∈ (simplify k (n, es)).2 ↔ ∃ i, ∃ h : i < es.length, e ∈ block n k (es[i], i) := by
  simp only [simplify, List.mem_flatMap, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨⟨x, i⟩, hx, he⟩
    obtain ⟨hi, hxi⟩ := List.getElem?_eq_some_iff.mp hx
    exact ⟨i, hi, by simpa only [hxi] using he⟩
  · rintro ⟨i, hi, he⟩
    exact ⟨(es[i], i), List.getElem?_eq_getElem hi, he⟩

-- Block vertices are numbered `n + 2 k i + r` with `r < 2 k`; the number determines `i` and `r`.
private theorem vertex_inj {n k i j a b : ℕ} (ha : a < 2 * k) (hb : b < 2 * k)
    (h : n + 2 * k * i + a = n + 2 * k * j + b) : i = j ∧ a = b := by
  have hk : 0 < 2 * k := by omega
  have h' : 2 * k * i + a = 2 * k * j + b := by omega
  have hi : (2 * k * i + a) / (2 * k) = i := by
    rw [Nat.mul_add_div hk, Nat.div_eq_of_lt ha, add_zero]
  have hj : (2 * k * j + b) / (2 * k) = j := by
    rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hb, add_zero]
  have hij : i = j := by rw [← hi, ← hj, h']
  subst hij
  omega

private theorem left_inj {n k i j a b : ℕ} (ha : a < k) (hb : b < k)
    (h : left n k i a = left n k j b) : i = j ∧ a = b :=
  vertex_inj (by omega) (by omega) h

private theorem right_inj {n k i j a b : ℕ} (ha : a < k) (hb : b < k)
    (h : right n k i a = right n k j b) : i = j ∧ a = b := by
  have h' : n + 2 * k * i + (k + a) = n + 2 * k * j + (k + b) := by
    unfold right at h
    omega
  have := vertex_inj (by omega) (by omega) h'
  omega

private theorem left_ne_right {n k i j a b : ℕ} (ha : a < k) (hb : b < k) :
    left n k i a ≠ right n k j b := by
  intro h
  have h' : n + 2 * k * i + a = n + 2 * k * j + (k + b) := by
    unfold left right at h
    omega
  have := vertex_inj (by omega) (by omega) h'
  omega

private theorem le_left (n k i a : ℕ) : n ≤ left n k i a := by
  unfold left
  omega

private theorem le_right (n k i b : ℕ) : n ≤ right n k i b := by
  unfold right
  omega

private theorem right_lt {n k i b m : ℕ} (hi : i < m) (hb : b < k) :
    right n k i b < n + 2 * k * m := by
  have : 2 * k * (i + 1) ≤ 2 * k * m := Nat.mul_le_mul_left _ hi
  unfold right
  rw [Nat.mul_add, mul_one] at this
  omega

private theorem left_lt {n k i a m : ℕ} (hi : i < m) (ha : a < k) :
    left n k i a < n + 2 * k * m := by
  have := right_lt (n := n) (b := 0) hi (by omega : 0 < k)
  unfold left
  unfold right at this
  omega

private theorem simplify_entry {k n : ℕ} {es : List (ℕ × ℕ)} (hk : 1 ≤ k)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) {e : ℕ × ℕ}
    (he : e ∈ (simplify k (n, es)).2) :
    e.1 < n + 2 * k * es.length ∧ e.2 < n + 2 * k * es.length ∧ e.1 ≠ e.2 ∧
      (e.2, e.1) ∉ (simplify k (n, es)).2 := by
  obtain ⟨i, hi, he⟩ := mem_simplify.mp he
  have hpq := hb _ (List.getElem_mem hi)
  rw [mem_block] at he
  have hk0 : 0 < k := hk
  refine ⟨?_, ?_, ?_, fun hr => ?_⟩
  · rcases he with rfl | rfl | ⟨a, b, ha, hb', -, rfl⟩
    · dsimp only; omega
    · exact right_lt hi hk0
    · exact left_lt hi ha
  · rcases he with rfl | rfl | ⟨a, b, ha, hb', -, rfl⟩
    · exact left_lt hi hk0
    · dsimp only; omega
    · exact right_lt hi hb'
  · rcases he with rfl | rfl | ⟨a, b, ha, hb', -, rfl⟩
    · have := le_left n k i 0
      dsimp only; omega
    · have := le_right n k i 0
      dsimp only; omega
    · exact left_ne_right ha hb'
  · obtain ⟨j, hj, hr⟩ := mem_simplify.mp hr
    obtain ⟨hpj, hqj, -⟩ := hb _ (List.getElem_mem hj)
    obtain ⟨hpi, hqi, -⟩ := hpq
    rw [mem_block] at hr
    rcases he with rfl | rfl | ⟨a, b, ha, hb', -, rfl⟩ <;>
      rcases hr with h | h | ⟨a', b', ha', hb'', -, h⟩ <;> simp only [Prod.mk.injEq] at h
    · have := le_left n k i 0; omega
    · exact left_ne_right hk0 hk0 h.1
    · have := le_right n k j b'; omega
    · exact left_ne_right hk0 hk0 h.2.symm
    · have := le_right n k j 0; omega
    · have := le_left n k j a'; omega
    · have := le_right n k i b; omega
    · have := le_left n k i a; omega
    · exact left_ne_right ha' hb' h.1.symm

-- The indices of `zipIdx` increase.
private theorem pairwise_zipIdx {α : Type} (l : List α) (m : ℕ) :
    (l.zipIdx m).Pairwise fun x y => x.2 < y.2 := by
  induction l generalizing m with
  | nil => exact List.Pairwise.nil
  | cons x l ih =>
    rw [List.zipIdx_cons, List.pairwise_cons]
    exact ⟨fun y hy => by have := (List.mem_zipIdx (x := y.1) (i := y.2) hy).1; omega, ih _⟩

private theorem nodup_corePairs (k : ℕ) : (corePairs k).Nodup := by
  refine List.Nodup.filter _ (List.nodup_flatMap.mpr ⟨fun a _ => ?_, ?_⟩)
  · exact List.Nodup.map (fun b b' h => (Prod.mk.inj h).2) List.nodup_range
  · refine List.Pairwise.imp_of_mem ?_ (List.nodup_range (n := k))
    intro a a' _ _ hne x hx hx'
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b', -, h⟩ := List.mem_map.mp hx'
    exact hne (Prod.mk.inj h).1.symm

private theorem nodup_block {n k i p q : ℕ} (hk : 1 ≤ k) (hp : p < n) :
    (block n k ((p, q), i)).Nodup := by
  have hk0 : 0 < k := hk
  simp only [block, List.nodup_cons, List.mem_cons, List.mem_map, mem_corePairs, not_or]
  refine ⟨⟨fun h => ?_, ?_⟩, ?_, ?_⟩
  · simp only [Prod.mk.injEq] at h
    have := le_right n k i 0; omega
  · rintro ⟨⟨a, b⟩, -, h⟩
    simp only [Prod.mk.injEq] at h
    have := le_left n k i a; omega
  · rintro ⟨⟨a, b⟩, ⟨ha, -, -⟩, h⟩
    simp only [Prod.mk.injEq] at h
    exact left_ne_right ha hk0 h.1
  · refine List.Nodup.map_on ?_ (nodup_corePairs k)
    rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' h
    rw [mem_corePairs] at hab hab'
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨(left_inj hab.1 hab'.1 h.1).2, (right_inj hab.2.1 hab'.2.1 h.2).2⟩

private theorem disjoint_block {n k i j p q p' q' : ℕ} (hk : 1 ≤ k) (hp : p < n)
    (hp' : p' < n) (hij : i ≠ j) :
    (block n k ((p, q), i)).Disjoint (block n k ((p', q'), j)) := by
  have hk0 : 0 < k := hk
  intro e he he'
  rw [mem_block] at he he'
  rcases he with rfl | rfl | ⟨a, b, ha, hb, -, rfl⟩ <;>
    rcases he' with h | h | ⟨a', b', ha', hb', -, h⟩ <;> simp only [Prod.mk.injEq] at h
  · exact hij (left_inj hk0 hk0 h.2).1
  · have := le_right n k j 0; omega
  · have := le_left n k j a'; omega
  · have := le_right n k i 0; omega
  · exact hij (right_inj hk0 hk0 h.1).1
  · exact left_ne_right ha' hk0 h.1.symm
  · have := le_left n k i a; omega
  · exact left_ne_right ha hk0 h.1
  · exact hij (left_inj ha ha' h.1).1

private theorem nodup_simplify {k n : ℕ} {es : List (ℕ × ℕ)} (hk : 1 ≤ k)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) : (simplify k (n, es)).2.Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun x hx => ?_, ?_⟩
  · have := hb x.1 (by
      rw [(List.mem_zipIdx (x := x.1) (i := x.2) hx).2.2]; exact List.getElem_mem _)
    exact nodup_block hk this.1
  · refine List.Pairwise.imp_of_mem ?_ (pairwise_zipIdx es 0)
    intro x y hx hy hxy
    have hx' := hb x.1 (by
      rw [(List.mem_zipIdx (x := x.1) (i := x.2) hx).2.2]; exact List.getElem_mem _)
    have hy' := hb y.1 (by
      rw [(List.mem_zipIdx (x := y.1) (i := y.2) hy).2.2]; exact List.getElem_mem _)
    exact disjoint_block hk hx'.1 hy'.1 (Nat.ne_of_lt hxy)

/-! #### Degrees in the simplified graph -/

-- The degree of `v` in the graph of an edge list is the size of any set of numbers that holds
-- exactly the other endpoints of the entries at `v`.
private theorem degree_eq_card {i : ChromaticIndexRegularInstance}
    (hL : ∀ e ∈ i.2, e.1 < i.1 ∧ e.2 < i.1) (v : Fin i.1) [Fintype ((Graph i).neighborSet v)]
    (S : Finset ℕ) (hS : ∀ w : ℕ, w ∈ S ↔ w ≠ v ∧ (((v : ℕ), w) ∈ i.2 ∨ (w, (v : ℕ)) ∈ i.2)) :
    (Graph i).degree v = S.card := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_map (f := Fin.valEmbedding)]
  congr 1
  ext w
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Fin.valEmbedding_apply, hS]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [Graph, edgeGraph, SimpleGraph.fromRel_adj] at hu
    exact ⟨fun h => hu.1 (Fin.ext h.symm), hu.2⟩
  · rintro ⟨hne, h⟩
    have hw : w < i.1 := by
      rcases h with h | h
      · exact (hL _ h).2
      · exact (hL _ h).1
    refine ⟨⟨w, hw⟩, ?_, rfl⟩
    rw [Graph, edgeGraph, SimpleGraph.fromRel_adj]
    exact ⟨fun h' => hne (congrArg Fin.val h').symm, h⟩

private theorem card_filter_corePair (k a : ℕ) :
    ((Finset.range k).filter fun b => (a, b) ≠ (0, 0)).card = if a = 0 then k - 1 else k := by
  split_ifs with ha
  · subst ha
    have : ((Finset.range k).filter fun b => ((0 : ℕ), b) ≠ (0, 0)) = (Finset.range k).erase 0 := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_range, ne_eq, Prod.mk.injEq, true_and,
        Finset.mem_erase]
      tauto
    rw [this, Finset.card_erase_eq_ite]
    simp only [Finset.mem_range, Finset.card_range]
    split_ifs <;> omega
  · rw [Finset.filter_true_of_mem (fun b _ => by simp [ha]), Finset.card_range]

private theorem card_filter_corePair' (k b : ℕ) :
    ((Finset.range k).filter fun a => (a, b) ≠ (0, 0)).card = if b = 0 then k - 1 else k := by
  have h := card_filter_corePair k b
  rw [← h]
  congr 1
  ext a
  simp only [Finset.mem_filter, ne_eq, Prod.mk.injEq]
  tauto

private theorem degree_simplify {k n : ℕ} {es : List (ℕ × ℕ)} (hk : 1 ≤ k) (h : MRegular k n es)
    (v : Fin (simplify k (n, es)).1)
    [Fintype ((Graph (simplify k (n, es))).neighborSet v)] :
    (Graph (simplify k (n, es))).degree v = k := by
  classical
  have hk0 : 0 < k := hk
  obtain ⟨hb, hdeg⟩ := h
  set L := (simplify k (n, es)).2 with hLdef
  have hL : ∀ e ∈ L, e.1 < n + 2 * k * es.length ∧ e.2 < n + 2 * k * es.length :=
    fun e he => ⟨(simplify_entry hk hb he).1, (simplify_entry hk hb he).2.1⟩
  have hget : ∀ i (hi : i < es.length), es.getD i (0, 0) = es[i] :=
    fun i hi => List.getD_eq_getElem _ _ hi
  have hv := v.isLt
  change (v : ℕ) < n + 2 * k * es.length at hv
  by_cases hvn : (v : ℕ) < n
  · -- An original vertex: one neighbor per position of an edge at `v`.
    let I₁ := (Finset.range es.length).filter fun i => (es.getD i (0, 0)).1 = v
    let I₂ := (Finset.range es.length).filter fun i => (es.getD i (0, 0)).2 = v
    rw [degree_eq_card hL v ((I₁.image fun i => left n k i 0) ∪ (I₂.image fun i => right n k i 0))]
    · rw [Finset.card_union_of_disjoint, Finset.card_image_of_injOn, Finset.card_image_of_injOn]
      · rw [← hdeg v hvn, mdeg, Finset.filter_or, Finset.card_union_of_disjoint]
        refine Finset.disjoint_left.mpr fun i hi₁ hi₂ => ?_
        simp only [Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
        rw [hget i hi₁.1] at hi₁ hi₂
        exact (hb _ (List.getElem_mem hi₁.1)).2.2 (hi₁.2.trans hi₂.2.symm)
      · exact fun i _ j _ hij => (right_inj hk0 hk0 hij).1
      · exact fun i _ j _ hij => (left_inj hk0 hk0 hij).1
      · refine Finset.disjoint_left.mpr fun w hw₁ hw₂ => ?_
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw₁
        obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hw₂
        exact left_ne_right hk0 hk0 hj.symm
    · intro w
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range, I₁, I₂]
      constructor
      · rintro (⟨i, ⟨hi, hiv⟩, rfl⟩ | ⟨i, ⟨hi, hiv⟩, rfl⟩)
        · rw [hget i hi] at hiv
          refine ⟨fun h' => ?_, Or.inl (mem_simplify.mpr ⟨i, hi, mem_block.mpr (Or.inl ?_)⟩)⟩
          · have := le_left n k i 0; omega
          · exact Prod.ext hiv.symm rfl
        · rw [hget i hi] at hiv
          refine ⟨fun h' => ?_,
            Or.inr (mem_simplify.mpr ⟨i, hi, mem_block.mpr (Or.inr (Or.inl ?_))⟩)⟩
          · have := le_right n k i 0; omega
          · exact Prod.ext rfl hiv.symm
      · rintro ⟨-, hw | hw⟩
        · obtain ⟨i, hi, hw⟩ := mem_simplify.mp hw
          rw [mem_block] at hw
          rcases hw with hw | hw | ⟨a, b, ha, hb', -, hw⟩ <;> simp only [Prod.mk.injEq] at hw
          · exact Or.inl ⟨i, ⟨hi, by rw [hget i hi]; exact hw.1.symm⟩, hw.2.symm⟩
          · have := le_right n k i 0; omega
          · have := le_left n k i a; omega
        · obtain ⟨i, hi, hw⟩ := mem_simplify.mp hw
          rw [mem_block] at hw
          rcases hw with hw | hw | ⟨a, b, ha, hb', -, hw⟩ <;> simp only [Prod.mk.injEq] at hw
          · have := le_left n k i 0; omega
          · exact Or.inr ⟨i, ⟨hi, by rw [hget i hi]; exact hw.2.symm⟩, hw.1.symm⟩
          · have := le_right n k i b; omega
  · -- A vertex of a copy of `K_{k,k}` minus an edge.
    have h2k : 0 < 2 * k := by omega
    obtain ⟨i, r, hr, hvr⟩ : ∃ i r, r < 2 * k ∧ (v : ℕ) = n + 2 * k * i + r :=
      ⟨((v : ℕ) - n) / (2 * k), ((v : ℕ) - n) % (2 * k), Nat.mod_lt _ h2k, by
        have := Nat.div_add_mod ((v : ℕ) - n) (2 * k)
        omega⟩
    have hi : i < es.length := by
      by_contra hcon
      have : 2 * k * es.length ≤ 2 * k * i := Nat.mul_le_mul_left _ (by omega)
      omega
    have hpq := hb _ (List.getElem_mem hi)
    by_cases hrk : r < k
    · -- `v = left n k i r`.
      have hvl : (v : ℕ) = left n k i r := hvr
      rw [degree_eq_card hL v ((if r = 0 then {es[i].1} else ∅) ∪
        (((Finset.range k).filter fun b => (r, b) ≠ (0, 0)).image fun b => right n k i b))]
      · rw [Finset.card_union_of_disjoint, Finset.card_image_of_injOn, card_filter_corePair]
        · split_ifs <;> simp only [Finset.card_singleton, Finset.card_empty] <;> omega
        · intro b hb₁ b' hb₂ hbb
          simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hb₁ hb₂
          exact (right_inj hb₁.1 hb₂.1 hbb).2
        · refine Finset.disjoint_left.mpr fun w hw₁ hw₂ => ?_
          split_ifs at hw₁
          · obtain rfl := Finset.mem_singleton.mp hw₁
            obtain ⟨b, -, hb'⟩ := Finset.mem_image.mp hw₂
            have := le_right n k i b; omega
          · simp at hw₁
      · intro w
        rw [hvl]
        constructor
        · intro hw
          rw [Finset.mem_union] at hw
          rcases hw with hw | hw
          · split_ifs at hw with hr0
            · obtain rfl := Finset.mem_singleton.mp hw
              subst hr0
              refine ⟨fun h' => ?_, Or.inr (mem_simplify.mpr ⟨i, hi, mem_block.mpr (Or.inl rfl)⟩)⟩
              have := le_left n k i 0; omega
            · simp at hw
          · obtain ⟨b, hbm, rfl⟩ := Finset.mem_image.mp hw
            simp only [Finset.mem_filter, Finset.mem_range] at hbm
            exact ⟨(left_ne_right hrk hbm.1).symm, Or.inl (mem_simplify.mpr ⟨i, hi,
              mem_block.mpr (Or.inr (Or.inr ⟨r, b, hrk, hbm.1, hbm.2, rfl⟩))⟩)⟩
        · rintro ⟨-, hw | hw⟩
          · obtain ⟨j, hj, hw⟩ := mem_simplify.mp hw
            have hpq' := hb _ (List.getElem_mem hj)
            rw [mem_block] at hw
            rcases hw with hw | hw | ⟨a, b, ha, hb', hab, hw⟩ <;> simp only [Prod.mk.injEq] at hw
            · have := le_left n k i r; omega
            · exact absurd hw.1 (left_ne_right hrk hk0)
            · obtain ⟨rfl, rfl⟩ := left_inj hrk ha hw.1
              refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, ?_, hw.2.symm⟩)
              simp only [Finset.mem_filter, Finset.mem_range]
              exact ⟨hb', hab⟩
          · obtain ⟨j, hj, hw⟩ := mem_simplify.mp hw
            have hpq' := hb _ (List.getElem_mem hj)
            rw [mem_block] at hw
            rcases hw with hw | hw | ⟨a, b, ha, hb', hab, hw⟩ <;> simp only [Prod.mk.injEq] at hw
            · obtain ⟨rfl, rfl⟩ := left_inj hrk hk0 hw.2
              refine Finset.mem_union_left _ ?_
              simp [hw.1]
            · have := le_left n k i r; omega
            · exact absurd hw.2 (left_ne_right hrk hb')
    · -- `v = right n k i (r - k)`.
      have hvl : (v : ℕ) = right n k i (r - k) := by unfold right; omega
      have hrk' : r - k < k := by omega
      rw [degree_eq_card hL v ((if r - k = 0 then {es[i].2} else ∅) ∪
        (((Finset.range k).filter fun a => (a, r - k) ≠ (0, 0)).image fun a => left n k i a))]
      · rw [Finset.card_union_of_disjoint, Finset.card_image_of_injOn, card_filter_corePair']
        · split_ifs <;> simp only [Finset.card_singleton, Finset.card_empty] <;> omega
        · intro a ha₁ a' ha₂ haa
          simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha₁ ha₂
          exact (left_inj ha₁.1 ha₂.1 haa).2
        · refine Finset.disjoint_left.mpr fun w hw₁ hw₂ => ?_
          split_ifs at hw₁
          · obtain rfl := Finset.mem_singleton.mp hw₁
            obtain ⟨a, -, ha'⟩ := Finset.mem_image.mp hw₂
            have := le_left n k i a; omega
          · simp at hw₁
      · intro w
        rw [hvl]
        constructor
        · intro hw
          rw [Finset.mem_union] at hw
          rcases hw with hw | hw
          · split_ifs at hw with hr0
            · obtain rfl := Finset.mem_singleton.mp hw
              rw [hr0]
              refine ⟨fun h' => ?_, Or.inl (mem_simplify.mpr ⟨i, hi,
                mem_block.mpr (Or.inr (Or.inl rfl))⟩)⟩
              have := le_right n k i 0; omega
            · simp at hw
          · obtain ⟨a, ham, rfl⟩ := Finset.mem_image.mp hw
            simp only [Finset.mem_filter, Finset.mem_range] at ham
            exact ⟨left_ne_right ham.1 hrk', Or.inr (mem_simplify.mpr ⟨i, hi,
              mem_block.mpr (Or.inr (Or.inr ⟨a, r - k, ham.1, hrk', ham.2, rfl⟩))⟩)⟩
        · rintro ⟨-, hw | hw⟩
          · obtain ⟨j, hj, hw⟩ := mem_simplify.mp hw
            have hpq' := hb _ (List.getElem_mem hj)
            rw [mem_block] at hw
            rcases hw with hw | hw | ⟨a, b, ha, hb', hab, hw⟩ <;> simp only [Prod.mk.injEq] at hw
            · have := le_right n k i (r - k); omega
            · obtain ⟨rfl, h0⟩ := right_inj hrk' hk0 hw.1
              refine Finset.mem_union_left _ ?_
              simp [h0, hw.2]
            · exact absurd hw.1.symm (left_ne_right ha hrk')
          · obtain ⟨j, hj, hw⟩ := mem_simplify.mp hw
            have hpq' := hb _ (List.getElem_mem hj)
            rw [mem_block] at hw
            rcases hw with hw | hw | ⟨a, b, ha, hb', hab, hw⟩ <;> simp only [Prod.mk.injEq] at hw
            · exact absurd hw.2.symm (left_ne_right hk0 hrk')
            · have := le_right n k i (r - k); omega
            · obtain ⟨rfl, rfl⟩ := right_inj hrk' hb' hw.2
              refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ?_, hw.1.symm⟩)
              simp only [Finset.mem_filter, Finset.mem_range]
              exact ⟨ha, hab⟩

private theorem wellFormed_simplify {k : ℕ} {g : ℕ × List (ℕ × ℕ)} (hk : 1 ≤ k)
    (h : MRegular k g.1 g.2) : WellFormed k (simplify k g) := by
  classical
  obtain ⟨n, es⟩ := g
  refine ⟨⟨nodup_simplify hk h.1, fun e he => simplify_entry hk h.1 he⟩, fun v => ?_⟩
  exact degree_simplify hk h v

/-! #### Edge colorings of a simple edge list -/

-- For a simple edge list, `k`-edge-colorings are colorings of the entries.
private theorem colorable_iff {k : ℕ} {i : ChromaticIndexRegularInstance}
    (hw : i.2.Nodup ∧ ∀ e ∈ i.2, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2) :
    (Graph i).lineGraph.Colorable k ↔ ∃ χ : ℕ × ℕ → ℕ, (∀ e ∈ i.2, χ e < k) ∧
      ∀ e ∈ i.2, ∀ f ∈ i.2, e ≠ f → Meet e f → χ e ≠ χ f := by
  classical
  obtain ⟨-, hL⟩ := hw
  -- The graph edge of an entry.
  have hedge : ∀ e (he : e ∈ i.2),
      s(⟨e.1, (hL e he).1⟩, ⟨e.2, (hL e he).2.1⟩) ∈ (Graph i).edgeSet :=
    fun e he => by
      rw [SimpleGraph.mem_edgeSet, Graph, edgeGraph, SimpleGraph.fromRel_adj]
      exact ⟨fun h => (hL e he).2.2.1 (congrArg Fin.val h), Or.inl he⟩
  -- Two distinct meeting entries give adjacent vertices of the line graph.
  have hadj : ∀ e (he : e ∈ i.2) f (hf : f ∈ i.2), e ≠ f → Meet e f →
      (Graph i).lineGraph.Adj ⟨_, hedge e he⟩ ⟨_, hedge f hf⟩ := by
    intro e he f hf hne hm
    rw [SimpleGraph.lineGraph_adj_iff_exists]
    refine ⟨fun h => ?_, ?_⟩
    · have h' := congrArg Subtype.val h
      simp only [Sym2.eq_iff, Fin.mk.injEq] at h'
      rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hne (Prod.ext h1 h2)
      · exact (hL f hf).2.2.2 (by rw [← h1, ← h2]; exact he)
    · rcases hm with h | h | h | h
      · exact ⟨⟨e.1, (hL e he).1⟩, Sym2.mem_mk_left _ _, by
          rw [show (⟨e.1, (hL e he).1⟩ : Fin i.1) = ⟨f.1, (hL f hf).1⟩ from Fin.ext h]
          exact Sym2.mem_mk_left _ _⟩
      · exact ⟨⟨e.1, (hL e he).1⟩, Sym2.mem_mk_left _ _, by
          rw [show (⟨e.1, (hL e he).1⟩ : Fin i.1) = ⟨f.2, (hL f hf).2.1⟩ from Fin.ext h]
          exact Sym2.mem_mk_right _ _⟩
      · exact ⟨⟨e.2, (hL e he).2.1⟩, Sym2.mem_mk_right _ _, by
          rw [show (⟨e.2, (hL e he).2.1⟩ : Fin i.1) = ⟨f.1, (hL f hf).1⟩ from Fin.ext h]
          exact Sym2.mem_mk_left _ _⟩
      · exact ⟨⟨e.2, (hL e he).2.1⟩, Sym2.mem_mk_right _ _, by
          rw [show (⟨e.2, (hL e he).2.1⟩ : Fin i.1) = ⟨f.2, (hL f hf).2.1⟩ from Fin.ext h]
          exact Sym2.mem_mk_right _ _⟩
  constructor
  · rintro ⟨C⟩
    refine ⟨fun e => if he : e ∈ i.2 then (C ⟨_, hedge e he⟩ : ℕ) else 0, fun e he => ?_,
      fun e he f hf hne hm => ?_⟩
    · simp only [he, dite_true]
      exact (C _).isLt
    · simp only [he, hf, dite_true]
      exact fun h => C.valid (hadj e he f hf hne hm) (Fin.ext h)
  · rintro ⟨χ, hχ, hp⟩
    -- Every graph edge is the edge of an entry.
    have hrep : ∀ E : (Graph i).edgeSet, ∃ e, ∃ he : e ∈ i.2, (E : Sym2 (Fin i.1)) =
        s(⟨e.1, (hL e he).1⟩, ⟨e.2, (hL e he).2.1⟩) := by
      rintro ⟨E, hE⟩
      induction E using Sym2.ind with
      | h u v =>
        rw [SimpleGraph.mem_edgeSet, Graph, edgeGraph, SimpleGraph.fromRel_adj] at hE
        rcases hE.2 with h | h
        · exact ⟨_, h, rfl⟩
        · exact ⟨_, h, Sym2.eq_swap⟩
    choose rep hrepm hrepe using hrep
    refine ⟨SimpleGraph.Coloring.mk (fun E => ⟨χ (rep E), hχ _ (hrepm E)⟩) fun {E F} h => ?_⟩
    intro heq
    have hEF : rep E ≠ rep F := by
      intro h'
      rw [SimpleGraph.lineGraph_adj_iff_exists] at h
      apply h.1
      apply Subtype.ext
      rw [hrepe E, hrepe F]
      simp only [h']
    have hm : Meet (rep E) (rep F) := by
      rw [SimpleGraph.lineGraph_adj_iff_exists] at h
      obtain ⟨-, w, hwE, hwF⟩ := h
      rw [hrepe E] at hwE
      rw [hrepe F] at hwF
      simp only [Sym2.mem_iff, Fin.ext_iff] at hwE hwF
      unfold Meet
      rcases hwE with h1 | h1 <;> rcases hwF with h2 | h2 <;> omega
    exact hp _ (hrepm E) _ (hrepm F) hEF hm (Fin.mk.inj_iff.mp heq)

/-! #### The colorings of a copy of `K_{k,k}` minus an edge -/

-- In a copy of `K_{k,k}` minus the edge `(0, 0)` whose two missing slots carry the colors `α`
-- (at the row vertex `0`) and `β` (at the column vertex `0`), proper colors with values below `k`
-- force `α = β`: count the edges of color `α` by rows and by columns.
private theorem gadget_eq {k α β : ℕ} (col : ℕ → ℕ → ℕ) (hk : 1 ≤ k)
    (hrow : ∀ a < k, ∀ b < k, ∀ b' < k, b ≠ b' →
      (if (a, b) = (0, 0) then α else col a b) ≠ (if (a, b') = (0, 0) then α else col a b'))
    (hcol : ∀ b < k, ∀ a < k, ∀ a' < k, a ≠ a' →
      (if (a, b) = (0, 0) then β else col a b) ≠ (if (a', b) = (0, 0) then β else col a' b))
    (hrv : ∀ a < k, ∀ b < k, (if (a, b) = (0, 0) then α else col a b) < k)
    (hcv : ∀ a < k, ∀ b < k, (if (a, b) = (0, 0) then β else col a b) < k) : α = β := by
  classical
  by_contra hne
  have hk0 : 0 < k := hk
  -- In every row and every column all `k` colors occur.
  have hall : ∀ (g : ℕ → ℕ), (∀ y < k, g y < k) → (∀ y < k, ∀ y' < k, y ≠ y' → g y ≠ g y') →
      ∀ x < k, ∃ y < k, g y = x := by
    intro g hg hinj x hx
    let G : Fin k → Fin k := fun y => ⟨g y, hg y y.isLt⟩
    have hG : Function.Injective G := fun y y' h => by
      by_contra hyy
      exact hinj y y.isLt y' y'.isLt (fun h' => hyy (Fin.ext h')) (congrArg Fin.val h)
    obtain ⟨y, hy⟩ := Finite.injective_iff_surjective.mp hG ⟨x, hx⟩
    exact ⟨y, y.isLt, congrArg Fin.val hy⟩
  have hα : α < k := by simpa using hrv 0 hk0 0 hk0
  let Q := ((Finset.range k) ×ˢ (Finset.range k)).filter fun ab => ab ≠ (0, 0) ∧ col ab.1 ab.2 = α
  have hQ : ∀ {a b}, (a, b) ∈ Q ↔ a < k ∧ b < k ∧ (a, b) ≠ (0, 0) ∧ col a b = α := by
    intro a b
    simp only [Q, Finset.mem_filter, Finset.mem_product, Finset.mem_range, and_assoc]
  have hrow0 : ∀ {b}, (0, b) ∈ Q → False := by
    intro b hb
    obtain ⟨-, hbk, hb0, hbc⟩ := hQ.mp hb
    have hb0' : b ≠ 0 := fun h => hb0 (by rw [h])
    have := hrow 0 hk0 0 hk0 b hbk (Ne.symm hb0')
    simp only [ite_true, show ((0 : ℕ), b) ≠ (0, 0) from hb0, ite_false] at this
    exact this hbc.symm
  -- By rows: one edge of color `α` in each row but row `0`.
  have hfst : Q.image Prod.fst = (Finset.range k).erase 0 := by
    ext a
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_range, Prod.exists, exists_and_right,
      exists_eq_right]
    constructor
    · rintro ⟨b, hb⟩
      refine ⟨fun h => ?_, (hQ.mp hb).1⟩
      subst h
      exact hrow0 hb
    · rintro ⟨ha0, ha⟩
      obtain ⟨b, hb, hbv⟩ := hall (fun b => if (a, b) = (0, 0) then α else col a b)
        (fun b hb => hrv a ha b hb) (fun b hb b' hb' h => hrow a ha b hb b' hb' h) α hα
      have hab : (a, b) ≠ (0, 0) := fun h => ha0 (Prod.mk.inj h).1
      simp only [hab, ite_false] at hbv
      exact ⟨b, hQ.mpr ⟨ha, hb, hab, hbv⟩⟩
  have hfst_inj : Set.InjOn Prod.fst (Q : Set (ℕ × ℕ)) := by
    rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' (h : a = a')
    subst h
    obtain ⟨ha, hb, h0, hc⟩ := hQ.mp hab
    obtain ⟨-, hb', h0', hc'⟩ := hQ.mp hab'
    by_contra hbb
    have hbb' : b ≠ b' := fun h => hbb (by rw [h])
    have := hrow a ha b hb b' hb' hbb'
    simp only [h0, h0', ite_false] at this
    exact this (hc.trans hc'.symm)
  -- By columns: one edge of color `α` in every column, column `0` included since `β ≠ α`.
  have hsnd : Q.image Prod.snd = Finset.range k := by
    ext b
    simp only [Finset.mem_image, Finset.mem_range, Prod.exists, exists_eq_right]
    constructor
    · rintro ⟨a, hab⟩
      exact (hQ.mp hab).2.1
    · intro hb
      obtain ⟨a, ha, hav⟩ := hall (fun a => if (a, b) = (0, 0) then β else col a b)
        (fun a ha => hcv a ha b hb) (fun a ha a' ha' h => hcol b hb a ha a' ha' h) α hα
      by_cases hab : (a, b) = (0, 0)
      · simp only [hab, ite_true] at hav
        exact absurd hav.symm hne
      · simp only [hab, ite_false] at hav
        exact ⟨a, hQ.mpr ⟨ha, hb, hab, hav⟩⟩
  have hsnd_inj : Set.InjOn Prod.snd (Q : Set (ℕ × ℕ)) := by
    rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' (h : b = b')
    subst h
    obtain ⟨ha, hb, h0, hc⟩ := hQ.mp hab
    obtain ⟨ha', -, h0', hc'⟩ := hQ.mp hab'
    by_contra haa
    have haa' : a ≠ a' := fun h => haa (by rw [h])
    have := hcol b hb a ha a' ha' haa'
    simp only [h0, h0', ite_false] at this
    exact this (hc.trans hc'.symm)
  have h1 := Finset.card_image_of_injOn hfst_inj
  have h2 := Finset.card_image_of_injOn hsnd_inj
  rw [hfst, Finset.card_erase_of_mem (by simpa using hk0), Finset.card_range] at h1
  rw [hsnd, Finset.card_range] at h2
  omega

/-! #### Extending a coloring of the multigraph -/

private theorem left_div {n k i a : ℕ} (ha : a < k) : (left n k i a - n) / (2 * k) = i := by
  have : left n k i a - n = 2 * k * i + a := by unfold left; omega
  rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]

private theorem left_mod {n k i a : ℕ} (ha : a < k) : (left n k i a - n) % (2 * k) = a := by
  have : left n k i a - n = a + 2 * k * i := by unfold left; omega
  rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private theorem right_div {n k i b : ℕ} (hb : b < k) : (right n k i b - n) / (2 * k) = i := by
  have : right n k i b - n = 2 * k * i + (k + b) := by unfold right; omega
  rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]

private theorem right_mod {n k i b : ℕ} (hb : b < k) :
    (right n k i b - n) % (2 * k) = k + b := by
  have : right n k i b - n = (k + b) + 2 * k * i := by unfold right; omega
  rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

-- The coloring of the simple graph built from a coloring `c` of the multigraph: both edges
-- replacing the `i`-th edge get `c i`, and the edge `(left a, right b)` of its copy gets
-- `a + b + c i (mod k)`.
private def extend (n k : ℕ) (c : ℕ → ℕ) (e : ℕ × ℕ) : ℕ :=
  if e.2 < n then c ((e.1 - n) / (2 * k))
  else if e.1 < n then c ((e.2 - n) / (2 * k))
  else ((e.1 - n) % (2 * k) + ((e.2 - n) % (2 * k) - k) + c ((e.1 - n) / (2 * k))) % k

private theorem extend_first {n k i p : ℕ} (c : ℕ → ℕ) (hk : 1 ≤ k) (hp : p < n) :
    extend n k c (p, left n k i 0) = c i := by
  have := le_left n k i 0
  simp only [extend, show ¬left n k i 0 < n by omega, hp, ite_false, ite_true, left_div hk]

private theorem extend_second {n k i q : ℕ} (c : ℕ → ℕ) (hk : 1 ≤ k) (hq : q < n) :
    extend n k c (right n k i 0, q) = c i := by
  simp only [extend, hq, ite_true, right_div hk]

private theorem extend_core {n k i a b : ℕ} (c : ℕ → ℕ) (ha : a < k) (hb : b < k) :
    extend n k c (left n k i a, right n k i b) = (a + b + c i) % k := by
  have := le_left n k i a
  have := le_right n k i b
  simp only [extend, show ¬right n k i b < n by omega, show ¬left n k i a < n by omega, ite_false,
    left_mod ha, right_mod hb, left_div ha, Nat.add_sub_cancel_left]

private theorem add_mod_ne {k x y c : ℕ} (hx : x < k) (hy : y < k) (hxy : x ≠ y) :
    (x + c) % k ≠ (y + c) % k := by
  intro h
  have h' := Nat.ModEq.add_right_cancel' c h
  rw [Nat.ModEq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h'
  exact hxy h'

private theorem extend_proper {k n : ℕ} {es : List (ℕ × ℕ)} (hk : 1 ≤ k)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) {c : ℕ → ℕ} (hc : MColoring k es c) :
    (∀ e ∈ (simplify k (n, es)).2, extend n k c e < k) ∧
      ∀ e ∈ (simplify k (n, es)).2, ∀ f ∈ (simplify k (n, es)).2, e ≠ f → Meet e f →
        extend n k c e ≠ extend n k c f := by
  have hk0 : 0 < k := hk
  obtain ⟨hcl, hcp⟩ := hc
  constructor
  · intro e he
    obtain ⟨i, hi, he⟩ := mem_simplify.mp he
    obtain ⟨hp, hq, -⟩ := hb _ (List.getElem_mem hi)
    rw [mem_block] at he
    rcases he with rfl | rfl | ⟨a, b, ha, hb', -, rfl⟩
    · rw [extend_first c hk hp]; exact hcl i hi
    · rw [extend_second c hk hq]; exact hcl i hi
    · rw [extend_core c ha hb']; exact Nat.mod_lt _ hk0
  · intro e he f hf hne hm
    obtain ⟨i, hi, he⟩ := mem_simplify.mp he
    obtain ⟨j, hj, hf⟩ := mem_simplify.mp hf
    obtain ⟨hpi, hqi, hpqi⟩ := hb _ (List.getElem_mem hi)
    obtain ⟨hpj, hqj, hpqj⟩ := hb _ (List.getElem_mem hj)
    have hci := hcl i hi
    -- Distinct edges of the multigraph sharing an endpoint have distinct colors.
    have hmeet : i ≠ j → Meet es[i] es[j] → c i ≠ c j := fun hij hm' => hcp i j hi hj hij hm'
    have hcmod : c i % k = c i := Nat.mod_eq_of_lt hci
    rw [mem_block] at he hf
    unfold Meet at hm
    rcases he with rfl | rfl | ⟨a, b, ha, hb', hab, rfl⟩ <;>
      rcases hf with rfl | rfl | ⟨a', b', ha', hb'', hab', rfl⟩
    · -- two first edges
      rw [extend_first c hk hpi, extend_first c hk hpj]
      have := le_left n k i 0; have := le_left n k j 0
      dsimp only at hm
      rcases hm with h | h | h | h
      · refine hmeet (fun hij => hne ?_) (Or.inl h)
        subst hij; rfl
      · omega
      · omega
      · obtain ⟨rfl, -⟩ := left_inj hk0 hk0 h
        exact absurd rfl hne
    · -- a first edge and a second edge
      rw [extend_first c hk hpi, extend_second c hk hqj]
      have := le_left n k i 0; have := le_right n k j 0
      dsimp only at hm
      rcases hm with h | h | h | h
      · omega
      · refine hmeet (fun hij => ?_) (Or.inr (Or.inl h))
        subst hij; exact hpqi h
      · exact absurd h (left_ne_right hk0 hk0)
      · omega
    · -- a first edge and an edge of a copy
      rw [extend_first c hk hpi, extend_core c ha' hb'']
      have := le_left n k j a'; have := le_right n k j b'
      dsimp only at hm
      rcases hm with h | h | h | h
      · omega
      · omega
      · obtain ⟨rfl, rfl⟩ := left_inj hk0 ha' h
        have hb0 : b' ≠ 0 := fun h0 => hab' (by rw [h0])
        have h1 := add_mod_ne (c := c i) hb'' hk0 hb0
        rw [Nat.zero_add, hcmod] at h1
        rw [Nat.zero_add]
        exact fun h => h1 h.symm
      · exact absurd h (left_ne_right hk0 hb'')
    · -- a second edge and a first edge
      rw [extend_second c hk hqi, extend_first c hk hpj]
      have := le_right n k i 0; have := le_left n k j 0
      dsimp only at hm
      rcases hm with h | h | h | h
      · omega
      · exact absurd h.symm (left_ne_right hk0 hk0)
      · refine hmeet (fun hij => ?_) (Or.inr (Or.inr (Or.inl h)))
        subst hij; exact hpqi h.symm
      · omega
    · -- two second edges
      rw [extend_second c hk hqi, extend_second c hk hqj]
      have := le_right n k i 0; have := le_right n k j 0
      dsimp only at hm
      rcases hm with h | h | h | h
      · obtain ⟨rfl, -⟩ := right_inj hk0 hk0 h
        exact absurd rfl hne
      · omega
      · omega
      · refine hmeet (fun hij => hne ?_) (Or.inr (Or.inr (Or.inr h)))
        subst hij; rfl
    · -- a second edge and an edge of a copy
      rw [extend_second c hk hqi, extend_core c ha' hb'']
      have := le_left n k j a'; have := le_right n k j b'
      dsimp only at hm
      rcases hm with h | h | h | h
      · exact absurd h.symm (left_ne_right ha' hk0)
      · obtain ⟨rfl, rfl⟩ := right_inj hk0 hb'' h
        have ha0 : a' ≠ 0 := fun h0 => hab' (by rw [h0])
        have h1 := add_mod_ne (c := c i) ha' hk0 ha0
        rw [Nat.zero_add, hcmod] at h1
        rw [Nat.add_zero]
        exact fun h => h1 h.symm
      · omega
      · omega
    · -- an edge of a copy and a first edge
      rw [extend_core c ha hb', extend_first c hk hpj]
      have := le_left n k i a; have := le_right n k i b
      dsimp only at hm
      rcases hm with h | h | h | h
      · omega
      · obtain ⟨rfl, rfl⟩ := left_inj ha hk0 h
        have hb0 : b ≠ 0 := fun h0 => hab (by rw [h0])
        rw [show c i = c i % k from hcmod.symm, show 0 + b + c i % k = b + c i % k by omega]
        simpa using add_mod_ne (c := c i % k) hb' hk0 hb0
      · omega
      · exact absurd h.symm (left_ne_right hk0 hb')
    · -- an edge of a copy and a second edge
      rw [extend_core c ha hb', extend_second c hk hqj]
      have := le_left n k i a; have := le_right n k i b
      dsimp only at hm
      rcases hm with h | h | h | h
      · exact absurd h (left_ne_right ha hk0)
      · omega
      · obtain ⟨rfl, rfl⟩ := right_inj hb' hk0 h
        have ha0 : a ≠ 0 := fun h0 => hab (by rw [h0])
        rw [show c i = c i % k from hcmod.symm, show a + 0 + c i % k = a + c i % k by omega]
        simpa using add_mod_ne (c := c i % k) ha hk0 ha0
      · omega
    · -- two edges of copies
      rw [extend_core c ha hb', extend_core c ha' hb'']
      dsimp only at hm
      rcases hm with h | h | h | h
      · obtain ⟨rfl, rfl⟩ := left_inj ha ha' h
        have hbb : b ≠ b' := fun h' => hne (by rw [h'])
        rw [Nat.add_assoc, Nat.add_assoc, Nat.add_comm a, Nat.add_comm a, Nat.add_assoc,
          Nat.add_assoc]
        exact add_mod_ne hb' hb'' hbb
      · exact absurd h (left_ne_right ha hb'')
      · exact absurd h.symm (left_ne_right ha' hb')
      · obtain ⟨rfl, rfl⟩ := right_inj hb' hb'' h
        have haa : a ≠ a' := fun h' => hne (by rw [h'])
        rw [Nat.add_assoc, Nat.add_assoc]
        exact add_mod_ne ha ha' haa

private theorem feasible_simplify_iff {k : ℕ} {g : ℕ × List (ℕ × ℕ)} (hk : 1 ≤ k)
    (h : MRegular k g.1 g.2) :
    ChromaticIndexRegularFeasible k (simplify k g) ↔ ∃ c, MColoring k g.2 c := by
  obtain ⟨n, es⟩ := g
  have hk0 : 0 < k := hk
  obtain ⟨hb, -⟩ := h
  rw [ChromaticIndexRegularFeasible,
    colorable_iff ⟨nodup_simplify hk hb, fun e he => simplify_entry hk hb he⟩]
  constructor
  · rintro ⟨χ, hχ, hp⟩
    have hA : ∀ i (hi : i < es.length), (es[i].1, left n k i 0) ∈ (simplify k (n, es)).2 :=
      fun i hi => mem_simplify.mpr ⟨i, hi, mem_block.mpr (Or.inl rfl)⟩
    have hB : ∀ i (hi : i < es.length), (right n k i 0, es[i].2) ∈ (simplify k (n, es)).2 :=
      fun i hi => mem_simplify.mpr ⟨i, hi, mem_block.mpr (Or.inr (Or.inl rfl))⟩
    have hC : ∀ i (hi : i < es.length) a b, a < k → b < k → (a, b) ≠ (0, 0) →
        (left n k i a, right n k i b) ∈ (simplify k (n, es)).2 :=
      fun i hi a b ha hb' hab =>
        mem_simplify.mpr ⟨i, hi, mem_block.mpr (Or.inr (Or.inr ⟨a, b, ha, hb', hab, rfl⟩))⟩
    -- The two edges replacing an edge of the multigraph get the same color.
    have heq : ∀ i (hi : i < es.length),
        χ (es[i].1, left n k i 0) = χ (right n k i 0, es[i].2) := by
      intro i hi
      obtain ⟨hpi, hqi, -⟩ := hb _ (List.getElem_mem hi)
      have := le_left n k i 0
      have := le_right n k i 0
      refine gadget_eq (fun a b => χ (left n k i a, right n k i b)) hk ?_ ?_ ?_ ?_
      · intro a ha b hb1 b' hb2 hbb
        by_cases h1 : (a, b) = (0, 0) <;> by_cases h2 : (a, b') = (0, 0)
        · exact absurd ((Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm) hbb
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
          simp only [h2, ite_true, ite_false]
          exact hp _ (hA i hi) _ (hC i hi 0 b' ha hb2 h2)
            (fun h' => by simp only [Prod.mk.injEq] at h'; omega) (Or.inr (Or.inr (Or.inl rfl)))
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
          simp only [h1, ite_true, ite_false]
          exact hp _ (hC i hi 0 b ha hb1 h1) _ (hA i hi)
            (fun h' => by simp only [Prod.mk.injEq] at h'; omega) (Or.inr (Or.inl rfl))
        · simp only [h1, h2, ite_false]
          exact hp _ (hC i hi a b ha hb1 h1) _ (hC i hi a b' ha hb2 h2)
            (fun h' => hbb (right_inj hb1 hb2 (Prod.mk.inj h').2).2) (Or.inl rfl)
      · intro b hb1 a ha a' ha' haa
        by_cases h1 : (a, b) = (0, 0) <;> by_cases h2 : (a', b) = (0, 0)
        · exact absurd ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm) haa
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
          simp only [h2, ite_true, ite_false]
          exact hp _ (hB i hi) _ (hC i hi a' 0 ha' hb1 h2)
            (fun h' => left_ne_right ha' hk0 (Prod.mk.inj h').1.symm) (Or.inr (Or.inl rfl))
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
          simp only [h1, ite_true, ite_false]
          exact hp _ (hC i hi a 0 ha hb1 h1) _ (hB i hi)
            (fun h' => left_ne_right ha hk0 (Prod.mk.inj h').1) (Or.inr (Or.inr (Or.inl rfl)))
        · simp only [h1, h2, ite_false]
          exact hp _ (hC i hi a b ha hb1 h1) _ (hC i hi a' b ha' hb1 h2)
            (fun h' => haa (left_inj ha ha' (Prod.mk.inj h').1).2) (Or.inr (Or.inr (Or.inr rfl)))
      · intro a ha b hb1
        split_ifs with h1
        · exact hχ _ (hA i hi)
        · exact hχ _ (hC i hi a b ha hb1 h1)
      · intro a ha b hb1
        split_ifs with h1
        · exact hχ _ (hB i hi)
        · exact hχ _ (hC i hi a b ha hb1 h1)
    refine ⟨fun i => χ ((es.getD i (0, 0)).1, left n k i 0), fun i hi => ?_,
      fun i j hi hj hij hm => ?_⟩
    · simp only [List.getD_eq_getElem _ _ hi]
      exact hχ _ (hA i hi)
    · dsimp only at hi hj hm ⊢
      simp only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
      obtain ⟨hpi, hqi, -⟩ := hb _ (List.getElem_mem hi)
      obtain ⟨hpj, hqj, -⟩ := hb _ (List.getElem_mem hj)
      have := le_left n k i 0
      have := le_right n k i 0
      have := le_left n k j 0
      have := le_right n k j 0
      unfold Meet at hm
      rcases hm with h | h | h | h
      · exact hp _ (hA i hi) _ (hA j hj)
          (fun h' => hij (left_inj hk0 hk0 (Prod.mk.inj h').2).1) (Or.inl h)
      · rw [heq j hj]
        exact hp _ (hA i hi) _ (hB j hj)
          (fun h' => by simp only [Prod.mk.injEq] at h'; omega) (Or.inr (Or.inl h))
      · rw [heq i hi]
        exact hp _ (hB i hi) _ (hA j hj)
          (fun h' => by simp only [Prod.mk.injEq] at h'; omega) (Or.inr (Or.inr (Or.inl h)))
      · rw [heq i hi, heq j hj]
        exact hp _ (hB i hi) _ (hB j hj)
          (fun h' => hij (right_inj hk0 hk0 (Prod.mk.inj h').1).1) (Or.inr (Or.inr (Or.inr h)))
  · rintro ⟨c, hc⟩
    exact ⟨extend n k c, extend_proper hk hb hc⟩

private theorem polyRaw_simplify (k : ℕ) : PolyRaw (simplify k) := by
  -- The block of an edge, from the vertex count `p.1.1`, the edge `p.2.1` and its position `p.2.2`.
  have hblock : PolyRaw (fun p : (ℕ × List (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) => block p.1.1 k p.2) := by
    have hbase : PolyRaw (fun p : (ℕ × List (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) =>
        p.1.1 + 2 * k * p.2.2) :=
      PolyRaw.natAdd (PolyRaw.comp PolyRaw.fst PolyRaw.fst)
        (PolyRaw.natMul (PolyRaw.const (2 * k)) (PolyRaw.comp PolyRaw.snd PolyRaw.snd))
    have he : PolyRaw (fun p : (ℕ × List (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) => p.2.1) :=
      PolyRaw.comp PolyRaw.snd PolyRaw.fst
    have hl0 : PolyRaw (fun p : (ℕ × List (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) =>
        left p.1.1 k p.2.2 0) := (PolyRaw.natAdd hbase (PolyRaw.const 0)).congr fun _ => rfl
    have hr0 : PolyRaw (fun p : (ℕ × List (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) =>
        right p.1.1 k p.2.2 0) :=
      (PolyRaw.natAdd (PolyRaw.natAdd hbase (PolyRaw.const k)) (PolyRaw.const 0)).congr
        fun _ => rfl
    have hcore : PolyRaw (fun p : (ℕ × List (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) =>
        (corePairs k).map fun ab => (left p.1.1 k p.2.2 ab.1, right p.1.1 k p.2.2 ab.2)) := by
      refine PolyRaw.listMap (h := fun _ => corePairs k)
        (f := fun (p : (ℕ × List (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) (ab : ℕ × ℕ) =>
          (left p.1.1 k p.2.2 ab.1, right p.1.1 k p.2.2 ab.2))
        (PolyRaw.const _) ?_
      have hb : PolyRaw (fun q : ((ℕ × List (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ) =>
          q.1.1.1 + 2 * k * q.1.2.2) := PolyRaw.comp PolyRaw.fst hbase
      have ha : PolyRaw (fun q : ((ℕ × List (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ) => q.2.1) :=
        PolyRaw.comp PolyRaw.snd PolyRaw.fst
      have hb' : PolyRaw (fun q : ((ℕ × List (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ) => q.2.2) :=
        PolyRaw.comp PolyRaw.snd PolyRaw.snd
      exact PolyRaw.pair ((PolyRaw.natAdd hb ha).congr fun _ => rfl)
        ((PolyRaw.natAdd (PolyRaw.natAdd hb (PolyRaw.const k)) hb').congr fun _ => rfl)
    exact (PolyRaw.cons (PolyRaw.pair (PolyRaw.comp he PolyRaw.fst) hl0)
      (PolyRaw.cons (PolyRaw.pair hr0 (PolyRaw.comp he PolyRaw.snd)) hcore)).congr fun _ => rfl
  have hn : PolyRaw (fun g : ℕ × List (ℕ × ℕ) => g.1 + 2 * k * g.2.length) :=
    PolyRaw.natAdd PolyRaw.fst
      (PolyRaw.natMul (PolyRaw.const (2 * k)) (PolyRaw.comp PolyRaw.snd PolyRaw.length))
  exact PolyRaw.pair hn (PolyRaw.listFlatMapIdx (h := fun g : ℕ × List (ℕ × ℕ) => g.2)
    (f := fun g ei => block g.1 k ei) PolyRaw.snd hblock)

/-! ### Bundles of parallel edges -/

private abbrev Bag (k : ℕ) := Finset (Fin k)

private def hit {k : ℕ} (s : Bag k) (i : Fin k) : ℕ := if i ∈ s then 1 else 0

private theorem sum_hit {k : ℕ} (s : Bag k) : ∑ i, hit s i = s.card := by
  simp [hit]

private def Triple {k : ℕ} (a b c : Bag k) : Prop :=
  ∀ i, hit a i + hit b i + hit c i = 1

-- The two ports are a bundle of q and one edge, and a bundle of p and one edge. The fifth
-- argument of the relation after the bundle sizes is the color set of the free edge.
private def Switch {k : ℕ} (p q : ℕ) (a r b s g : Bag k) : Prop :=
  a.card = q ∧ r.card = 1 ∧ b.card = p ∧ s.card = 1 ∧ g.card = 1 ∧
  ∃ x y u v w d e f : Bag k,
    x.card = q ∧ y.card = 1 ∧ u.card = q ∧ v.card = 1 ∧ w.card = 1 ∧
    d.card = p ∧ e.card = p ∧ f.card = p + q - 1 ∧
    Triple s x d ∧ Triple x y e ∧ Triple y g f ∧ Triple b u w ∧
    Triple a v d ∧ Triple r u e ∧ Triple v w f

-- One color on the seven remaining vertices of a weighted Petersen graph.
private theorem switch_one (a r b s g x y u v w d e f : ℕ)
    (h₂ : s + x + d = 1) (h₃ : x + y + e = 1) (h₄ : y + g + f = 1)
    (h₆ : b + u + w = 1) (h₇ : a + v + d = 1) (h₈ : r + u + e = 1)
    (h₉ : v + w + f = 1) :
    1 + 2 * (a * r + b * s) ≤ a + r + b + s + g ∧
    (a + r ≤ 1 → b + s ≤ 1 → a + r + b + s ≤ 1 + g ∧
      (a + r + b + s = 1 + g → d + e + f + b + b + s = 1 + g + 4 * d * e * f)) := by
  have hh : a + r + b + s + g + 2 * (x + y + u + v + w + d + e + f) = 7 := by omega
  constructor
  · have ha : a = 0 ∨ a = 1 := by omega
    have hb : b = 0 ∨ b = 1 := by omega
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      simp only [ha, hb, Nat.zero_mul, Nat.one_mul] <;> omega
  intro ha hb
  refine ⟨by omega, fun heq => ?_⟩
  have hd : d = 0 ∨ d = 1 := by omega
  have he : e = 0 ∨ e = 1 := by omega
  have hf : f = 0 ∨ f = 1 := by omega
  rcases hd with hd | hd <;> rcases he with he | he <;> rcases hf with hf | hf <;>
    simp only [hd, he, hf, Nat.mul_zero, Nat.mul_one] <;> omega

private theorem switch_iff {k p q : ℕ} (hk : k = p + q + 1) {a r b s g : Bag k}
    (h : Switch p q a r b s g) : Disjoint b s ↔ ¬Disjoint a r := by
  obtain ⟨ha, hr, hb, hs, hg, x, y, u, v, w, d, e, f, hx, hy, hu, hv, hw, hd, he, hf,
    h₂, h₃, h₄, h₆, h₇, h₈, h₉⟩ := h
  have one := fun i => switch_one _ _ _ _ _ _ _ _ _ _ _ _ _ (h₂ i) (h₃ i) (h₄ i) (h₆ i)
    (h₇ i) (h₈ i) (h₉ i)
  constructor
  · intro hbs har
    have dis : ∀ {A B : Bag k}, Disjoint A B → ∀ i, hit A i + hit B i ≤ 1 := by
      intro A B h i
      by_cases hi : i ∈ A
      · simp [hit, hi, Finset.disjoint_left.mp h hi]
      · simp [hit, hi]; split <;> omega
    have eqs := fun i => (one i).2 (dis har i) (dis hbs i)
    have heq : ∀ i, hit a i + hit r i + hit b i + hit s i = 1 + hit g i := by
      refine fun i => (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
        (fun j _ => (eqs j).1)).mp ?_ i (Finset.mem_univ _)
      simp only [Finset.sum_add_distrib, sum_hit, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
      omega
    have eqn := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => (eqs i).2 (heq i))
    simp only [Finset.sum_add_distrib, sum_hit, hd, he, hf, hb, hs, hg, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, mul_assoc] at eqn
    rw [← Finset.mul_sum] at eqn
    omega
  · intro har
    by_contra hbs
    have hmul : ∀ (A B : Bag k) i, hit A i * hit B i = hit (A ∩ B) i := by
      intro A B i
      by_cases h : i ∈ A <;> simp [hit, h]
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (one i).1)
    simp only [hmul, Finset.sum_add_distrib, ← Finset.mul_sum, sum_hit, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hh
    have h₃ := Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp har)
    have h₄ := Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hbs)
    omega

variable {k : ℕ}

private def Frame (P Q : Bag k) (x y z : Fin k) : Prop :=
  ∀ i, hit P i + hit Q i + hit {x} i + hit {y} i + hit {z} i = 1

private theorem frame_insert {P Q : Bag k} {x y z : Fin k} (h : Frame P Q x y z) :
    (insert x P).card = P.card + 1 ∧ (insert y Q).card = Q.card + 1 ∧
    Triple (insert x P) (insert y Q) {z} ∧
    (insert x (P ∪ Q)).card = P.card + Q.card + 1 ∧ Triple {y} {z} (insert x (P ∪ Q)) := by
  have hx : x ∉ P := by
    intro hm
    have := h x
    simp [hit, hm] at this
    omega
  have hy : y ∉ Q := by
    intro hm
    have := h y
    simp [hit, hm] at this
    omega
  have hq : x ∉ Q := by
    intro hm
    have := h x
    simp [hit, hm] at this
    omega
  have hd : Disjoint P Q := by
    refine Finset.disjoint_left.mpr fun i hi hj => ?_
    have := h i
    simp [hit, hi, hj] at this
    omega
  have hi : ∀ (A : Bag k) (a : Fin k), a ∉ A → ∀ i,
      hit (insert a A) i = hit A i + hit {a} i := by
    intro A a ha i
    by_cases hia : i = a
    · subst i; simp [hit, ha]
    · simp [hit, hia]
  have hx' : x ∉ P ∪ Q := by simp [hx, hq]
  refine ⟨Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem hy, fun i => ?_,
    by rw [Finset.card_insert_of_notMem hx', Finset.card_union_of_disjoint hd], fun i => ?_⟩
  · rw [hi _ _ hx, hi _ _ hy]; have := h i; omega
  · have hu : hit (P ∪ Q) i = hit P i + hit Q i := by
      by_cases hm : i ∈ P
      · simp [hit, hm, Finset.disjoint_left.mp hd hm]
      · simp [hit, hm]
    rw [hi _ _ hx', hu]; have := h i; omega

private theorem padded {p q : ℕ} {P Q : Bag k} (hp : P.card + 1 = p) (hq : Q.card + 1 = q)
    {a r b s g : Fin k} (x y u v w d e f : Fin k)
    (h₂ : Frame P Q d x s) (h₃ : Frame P Q e x y) (h₄ : Frame P Q f y g)
    (h₆ : Frame P Q b u w) (h₇ : Frame P Q d a v) (h₈ : Frame P Q e u r)
    (h₉ : Frame P Q f v w) :
    Switch p q (insert a Q) {r} (insert b P) {s} {g} := by
  obtain ⟨hd, hx, H₂, -⟩ := frame_insert h₂
  obtain ⟨he, -, H₃, -⟩ := frame_insert h₃
  obtain ⟨-, -, -, hf, H₄⟩ := frame_insert h₄
  obtain ⟨hb, hu, H₆, -⟩ := frame_insert h₆
  obtain ⟨-, ha, H₇, -⟩ := frame_insert h₇
  obtain ⟨-, -, H₈, -⟩ := frame_insert h₈
  obtain ⟨-, -, -, -, H₉⟩ := frame_insert h₉
  refine ⟨ha.trans hq, rfl, hb.trans hp, rfl, rfl, insert x Q, {y}, insert u Q, {v}, {w},
    insert d P, insert e P, insert f (P ∪ Q), hx.trans hq, rfl, hu.trans hq, rfl, rfl,
    hd.trans hp, he.trans hp, by omega, fun i => ?_, fun i => ?_, H₄, H₆, fun i => ?_,
    fun i => ?_, H₉⟩
  · have := H₂ i; omega
  · have := H₃ i; omega
  · have := H₇ i; omega
  · have := H₈ i; omega

private theorem switch_distinct {p q : ℕ} {P Q : Bag k} (hp : P.card + 1 = p)
    (hq : Q.card + 1 = q) {x y z t : Fin k} (h : Frame P Q x y z)
    (ht : t = x ∨ t = y ∨ t = z) : Switch p q (insert t Q) {t} (insert x P) {y} {z} := by
  rcases ht with rfl | rfl | rfl
  · apply padded hp hq t y y y z z z t <;> intro i <;> have := h i <;> omega
  · apply padded hp hq z t z z t x x x <;> intro i <;> have := h i <;> omega
  · apply padded hp hq t y y y t x x x <;> intro i <;> have := h i <;> omega

private theorem switch_repeated {p q : ℕ} {P Q : Bag k} (hp : P.card + 1 = p)
    (hq : Q.card + 1 = q) {x y z t : Fin k} (h : Frame P Q x y z)
    (ht : t = x ∨ t = y ∨ t = z) : Switch p q (insert x Q) {y} (insert t P) {t} {z} := by
  rcases ht with rfl | rfl | rfl
  · apply padded hp hq z y z z y y t t <;> intro i <;> have := h i <;> omega
  · apply padded hp hq x t x t z z z x <;> intro i <;> have := h i <;> omega
  · apply padded hp hq x y x t y y t x <;> intro i <;> have := h i <;> omega

private theorem fresh {B : Bag k} (h : B.card < k) : ∃ x : Fin k, x ∉ B := by
  by_contra! hh
  have := Finset.card_le_card (show Finset.univ ⊆ B from fun i _ => hh i)
  simp at this
  omega

private theorem mkFrame {P : Bag k} {x y z : Fin k} (hx : x ∉ P) (hy : y ∉ insert x P)
    (hz : z ∉ insert y (insert x P)) :
    ∃ Q : Bag k, Frame P Q x y z ∧ Q.card + P.card + 3 = k ∧
      (insert z Q)ᶜ = insert y (insert x P) := by
  let T := insert z (insert y (insert x P))
  refine ⟨Tᶜ, ?_, ?_, ?_⟩
  · intro i
    have h : hit Tᶜ i + hit T i = 1 := by
      by_cases hi : i ∈ T <;> simp [hit, hi]
    have ins : ∀ {a : Fin k} {S : Bag k}, a ∉ S → hit (insert a S) i = hit S i + hit {a} i := by
      intro a S ha
      by_cases hi : i = a
      · subst i; simp [hit, ha]
      · simp [hit, hi]
    have hh : hit T i = hit P i + hit {x} i + hit {y} i + hit {z} i := by
      unfold T
      rw [ins hz, ins hy, ins hx]
    rw [hh] at h
    omega
  · rw [Finset.card_compl, Fintype.card_fin]
    have h := Finset.card_le_univ T
    simp only [T, Finset.card_insert_of_notMem hz, Finset.card_insert_of_notMem hy,
      Finset.card_insert_of_notMem hx, Fintype.card_fin] at h ⊢
    omega
  · ext i
    by_cases h : i = z
    · subst i; simp [hz]
    · simp [T, h]

-- Each successive switch has one more edge in its input bundle.
private def Ladder : ℕ → ℕ → Bag k → Bag k → Bag k → Bag k → Prop
  | 0, p, b, s, u, v => ∃ g, Switch p 1 u v b s g
  | n + 1, p, b, s, u, v => ∃ a r g, Switch p (n + 2) a r b s g ∧
      Ladder n (p + 1) aᶜ r u v

private theorem ladder_sound {n p : ℕ} (hk : k = p + n + 2) {b s u v : Bag k}
    (h : Ladder n p b s u v) : Disjoint b s ↔ ¬Disjoint u v := by
  induction n generalizing p b s with
  | zero =>
    obtain ⟨g, hg⟩ := h
    exact switch_iff (by omega) hg
  | succ n ih =>
    obtain ⟨a, r, g, hs, hl⟩ := h
    have h₁ := switch_iff (by omega) hs
    have h₂ := ih (by omega) hl
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hs.2.1
    rw [h₁, ← h₂, hc]
    simp

private theorem ladder_distinct {n p : ℕ} (hk : k = p + n + 2) (hp : 0 < p)
    {b : Bag k} (hb : b.card = p) {s : Fin k} (hs : s ∉ b) (t : Fin k) :
    Ladder n p b {s} {t} {t} := by
  induction n generalizing p b s
  all_goals
    obtain ⟨x, hx, ht⟩ : ∃ x ∈ b, t ∈ b → x = t := by
      by_cases h : t ∈ b
      · exact ⟨t, h, fun _ => rfl⟩
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (hb.symm ▸ hp : 0 < b.card)
      exact ⟨x, hx, fun ht => (h ht).elim⟩
    let P := b.erase x
    have hPx : insert x P = b := Finset.insert_erase hx
    have hP : P.card + 1 = p := by
      rw [← Finset.card_insert_of_notMem (by simp [P] : x ∉ P), hPx, hb]
    obtain ⟨z, hz⟩ := fresh (B := insert s b) (by rw [Finset.card_insert_of_notMem hs]; omega)
    obtain ⟨Q, h, hQ, hc⟩ := mkFrame (P := P) (x := x) (y := s) (z := z)
      (by simp [P]) (by rwa [hPx]) (by rwa [hPx])
    rw [hPx] at hc
  case zero =>
    have h0 : Q = ∅ := Finset.card_eq_zero.mp (by omega)
    have ht' : t = x ∨ t = s ∨ t = z := by
      by_cases htb : t ∈ b
      · exact Or.inl (ht htb).symm
      have htP : t ∉ P := fun hr => htb (Finset.mem_of_mem_erase hr)
      by_contra! hn
      have := h t
      simp [hit, h0, htP, hn.1, hn.2.1, hn.2.2] at this
    refine ⟨{z}, ?_⟩
    simpa only [h0, hPx, Finset.insert_empty] using
      switch_distinct hP (show Q.card + 1 = 1 by omega) h ht'
  case succ n ih =>
    refine ⟨insert z Q, {z}, {z}, ?_, ?_⟩
    · simpa only [hPx] using switch_distinct hP (show Q.card + 1 = n + 2 by omega) h
        (show z = x ∨ z = s ∨ z = z by simp)
    · rw [hc]
      exact ih (by omega) (by omega) (by rw [Finset.card_insert_of_notMem hs, hb]) hz

private theorem ladder_repeated {n p : ℕ} (hk : k = p + n + 2) {P : Bag k}
    (hp : P.card + 1 = p) {s u v : Fin k} (hs : s ∉ P) (hu : u ∉ P) (hv : v ∉ P)
    (huv : u ≠ v) : Ladder n p (insert s P) {s} {u} {v} := by
  induction n generalizing p P with
  | zero =>
    have hv' : v ∉ insert u P := by simp [huv.symm, hv]
    obtain ⟨z, hz⟩ := fresh (B := insert v (insert u P)) (by
      rw [Finset.card_insert_of_notMem hv', Finset.card_insert_of_notMem hu]; omega)
    obtain ⟨Q, h, hQ, -⟩ := mkFrame hu hv' hz
    have h0 : Q = ∅ := Finset.card_eq_zero.mp (by omega)
    have ht : s = u ∨ s = v ∨ s = z := by
      by_contra! hn
      have := h s
      simp [hit, h0, hs, hn.1, hn.2.1, hn.2.2] at this
    refine ⟨{z}, ?_⟩
    simpa only [h0, Finset.insert_empty] using
      switch_repeated hp (show Q.card + 1 = 1 by omega) h ht
  | succ n ih =>
    obtain ⟨c, hc⟩ := fresh (B := insert v (insert u (insert s P))) (by
      have := Finset.card_insert_le v (insert u (insert s P))
      have := Finset.card_insert_le u (insert s P)
      have := Finset.card_insert_le s P
      omega)
    simp only [Finset.mem_insert, not_or] at hc
    have hcs : c ∉ insert s P := by simp [hc.2.2.1, hc.2.2.2]
    obtain ⟨z, hz⟩ := fresh (B := insert c (insert s P)) (by
      rw [Finset.card_insert_of_notMem hcs, Finset.card_insert_of_notMem hs]; omega)
    obtain ⟨Q, h, hQ, hC⟩ := mkFrame hs hcs hz
    have h' : Frame P Q z s c := by intro i; have := h i; omega
    refine ⟨insert z Q, {s}, {c}, switch_repeated hp (by omega) h' (by simp), ?_⟩
    rw [hC, Finset.insert_comm]
    apply ih (by omega) (by rw [Finset.card_insert_of_notMem hc.2.2.2, hp])
    · simp [Ne.symm hc.2.2.1, hs]
    · simp [Ne.symm hc.2.1, hu]
    · simp [Ne.symm hc.1, hv]

private theorem ladder_iff (hk : 3 ≤ k) (x y u v : Fin k) :
    Ladder (k - 3) 1 {x} {y} {u} {v} ↔ (x ≠ y ↔ u = v) := by
  constructor
  · intro h
    simpa using ladder_sound (by omega) h
  · intro h
    by_cases hxy : x = y
    · subst y
      exact ladder_repeated (by omega) (P := ∅) (by simp) (by simp) (by simp) (by simp)
        (fun huv => h.mpr huv rfl)
    · obtain rfl := h.mp hxy
      exact ladder_distinct (by omega) (by omega) (by simp) (by simp [Ne.symm hxy]) _

/-! ### Realizing constraints by wiring up stars -/

variable {k : ℕ} {X Y I J A B : Type}

private abbrev Pin (k : ℕ) (X : Type) := ℕ × (X → Bag k)
private abbrev Rows (A : Type) := Multiset (Multiset A)
private abbrev Label (k : ℕ) (X I : Type) := Pin k X ⊕ (ℕ × I)
private abbrev Value (k : ℕ) := ℕ × Bag k

private def full (s : Multiset (Value k)) : Prop :=
  (∀ p ∈ s, p.2.card = p.1) ∧ ∀ i : Fin k, (s.map fun p => hit p.2 i).sum = 1

private def fits (S : Rows A) (c : A → Value k) : Prop :=
  ∀ s ∈ S, full (s.map c)

private def fill (x : X) (g : I → Bag k) : Label k X I → Value k
  | .inl p => (p.1, p.2 x)
  | .inr p => (p.1, g p.2)

-- An internal label occurs twice (an edge bundle) or once (a free end).
private def Real (w : Multiset (Pin k X)) (R : X → Prop) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (S : Rows (Label k X I)) (u v : Multiset (ℕ × I)),
    ((u + v).map Prod.snd).Nodup ∧
    S.join = w.map Sum.inl + (u + u + v).map Sum.inr ∧
    ∀ x, R x ↔ ∃ g : I → Bag k, fits S (fill x g)

private def port (n : ℕ) (x : X → Bag k) : Multiset (Pin k X) := {(n, x)}

private theorem fits_add {s t : Rows A} {f : A → Value k} :
    fits (s + t) f ↔ fits s f ∧ fits t f := by
  simp only [fits, Multiset.mem_add]
  grind

private theorem fits_map {s : Rows A} {f : A → B} {g : B → Value k} :
    fits (s.map (Multiset.map f)) g ↔ fits s (g ∘ f) := by
  simp [fits, Multiset.map_map]

private theorem Real.congr {w w' : Multiset (Pin k X)} {R R' : X → Prop} (h : Real w R)
    (hw : w = w') (he : ∀ x, R x ↔ R' x) : Real w' R' := by
  rwa [← hw, show R' = R from (funext fun x => propext (he x)).symm]

private theorem Real.pre {w : Multiset (Pin k X)} {R : X → Prop} (h : Real w R) (f : Y → X) :
    Real (w.map fun p => (p.1, p.2 ∘ f)) (fun y => R (f y)) := by
  obtain ⟨I, hI, S, u, v, hu, hs, he⟩ := h
  let F : Label k X I → Label k Y I := Sum.map (fun p => (p.1, p.2 ∘ f)) id
  refine ⟨I, hI, S.map (Multiset.map F), u, v, hu, ?_, fun y => ?_⟩
  · rw [← Multiset.map_join, hs, Multiset.map_add, Multiset.map_map, Multiset.map_map,
      Multiset.map_map]
    rfl
  · dsimp only
    rw [he]
    refine exists_congr fun g => ?_
    rw [fits_map]
    have e : fill y g ∘ F = fill (f y) g := by funext a; cases a <;> rfl
    rw [e]

private theorem Real.and {w w' : Multiset (Pin k X)} {R R' : X → Prop}
    (h : Real w R) (h' : Real w' R') : Real (w + w') (fun x => R x ∧ R' x) := by
  obtain ⟨I, hI, S, u, v, hu, hs, he⟩ := h
  obtain ⟨J, hJ, T, a, b, ha, ht, hf⟩ := h'
  let l : ℕ × I → ℕ × (I ⊕ J) := Prod.map id Sum.inl
  let r : ℕ × J → ℕ × (I ⊕ J) := Prod.map id Sum.inr
  let L : Label k X I → Label k X (I ⊕ J) := Sum.map id l
  let H : Label k X J → Label k X (I ⊕ J) := Sum.map id r
  refine ⟨I ⊕ J, inferInstance, S.map (Multiset.map L) + T.map (Multiset.map H),
    u.map l + a.map r, v.map l + b.map r, ?_, ?_, fun x => ?_⟩
  · rw [add_add_add_comm, ← Multiset.map_add, ← Multiset.map_add, Multiset.map_add,
      Multiset.map_map, Multiset.map_map]
    change ((u + v).map ((Sum.inl : I → I ⊕ J) ∘ Prod.snd) +
      (a + b).map (Sum.inr ∘ Prod.snd)).Nodup
    rw [← Multiset.map_map, ← Multiset.map_map, Multiset.nodup_add]
    refine ⟨hu.map Sum.inl_injective, ha.map Sum.inr_injective, ?_⟩
    simp [Multiset.disjoint_left]
  · rw [Multiset.join_add, ← Multiset.map_join, ← Multiset.map_join, hs, ht]
    simp only [Multiset.map_add, Multiset.map_map]
    change w.map Sum.inl + (u.map (Sum.inr ∘ l) + u.map (Sum.inr ∘ l) + v.map (Sum.inr ∘ l)) +
      (w'.map Sum.inl + (a.map (Sum.inr ∘ r) + a.map (Sum.inr ∘ r) + b.map (Sum.inr ∘ r))) = _
    ac_rfl
  · have eqs : ∀ g : I ⊕ J → Bag k,
        fill x g ∘ L = fill x (g ∘ Sum.inl) ∧ fill x g ∘ H = fill x (g ∘ Sum.inr) := by
      intro g; constructor <;> funext c <;> cases c <;> rfl
    dsimp only
    rw [he, hf]
    simp only [fits_add, fits_map, fun g => (eqs g).1, fun g => (eqs g).2]
    exact ⟨fun ⟨⟨f, hf⟩, ⟨g, hg⟩⟩ => ⟨Sum.elim f g, hf, hg⟩,
      fun ⟨g, h₁, h₂⟩ => ⟨⟨_, h₁⟩, ⟨_, h₂⟩⟩⟩

private theorem star (w : Multiset (Pin k X)) :
    Real w (fun x => full (w.map fun p => (p.1, p.2 x))) := by
  refine ⟨Empty, inferInstance, {w.map Sum.inl}, 0, 0, by simp, by simp, fun x => ?_⟩
  simp only [fits, Multiset.mem_singleton, forall_eq, Multiset.map_map]
  exact ⟨fun h => ⟨Empty.elim, h⟩, fun ⟨_, h⟩ => h⟩

private theorem star3 (a b c : ℕ) (x y z : X → Bag k) :
    Real (port a x + port b y + port c z) (fun t => (x t).card = a ∧ (y t).card = b ∧
      (z t).card = c ∧ Triple (x t) (y t) (z t)) := by
  refine (star _).congr rfl fun t => ?_
  simp [port, full, Triple, add_assoc, and_assoc]

private def liftPin (z : Pin k X) : Pin k (X × Bag k) := (z.1, z.2 ∘ Prod.fst)

private theorem bindPin [Nonempty X] (hk : 0 < k) (n : ℕ) (edge : Bool)
    {w : Multiset (Pin k X)} {R : X → Bag k → Prop}
    (h : Real (w.map liftPin + port n Prod.snd + if edge then port n Prod.snd else 0)
      (fun p => R p.1 p.2)) : Real w (fun x => ∃ y, R x y) := by
  classical
  obtain ⟨I, hI, S, u, v, hu, hs, he⟩ := h
  let l : ℕ × I → ℕ × Option I := Prod.map id some
  let F : Label k (X × Bag k) I → Label k X (Option I) := Sum.elim
    (fun p => if p.2 = Prod.snd then .inr (p.1, none) else .inl (p.1, fun x => p.2 (x, ∅)))
    (fun p => .inr (l p))
  have hl : ∀ p : Pin k X, F (.inl (liftPin p)) = .inl p := by
    intro p
    have hne : p.2 ∘ (Prod.fst : X × Bag k → X) ≠ Prod.snd := by
      intro hh
      let x := Classical.arbitrary X
      have h₁ : p.2 x = ∅ := congrFun hh (x, ∅)
      let i : Fin k := ⟨0, hk⟩
      have h₂ : p.2 x = {i} := congrFun hh (x, {i})
      simp [h₁] at h₂
    simp only [F, liftPin, Sum.elim_inl, ite_eq_right hne]
    rfl
  have hr : F (Sum.inl (n, Prod.snd)) = .inr (n, none) := by simp [F]
  have hj : ∀ (x : X) (g : Option I → Bag k), fits (S.map (Multiset.map F)) (fill x g) ↔
      fits S (fill (x, g none) (g ∘ some)) := by
    intro x g
    rw [fits_map]
    unfold fits
    refine forall_congr' fun s => forall_congr' fun hm => ?_
    apply iff_of_eq
    apply congrArg full
    refine Multiset.map_congr rfl fun a ha => ?_
    have hm' : a ∈ S.join := Multiset.mem_join.mpr ⟨_, hm, ha⟩
    rw [hs] at hm'
    cases a with
    | inr => rfl
    | inl q =>
      have hq : q ∈ w.map liftPin ∨ q = (n, Prod.snd) := by
        cases edge <;> simp [port] at hm' ⊢ <;> grind
      rcases hq with hm | rfl
      · obtain ⟨p, _, rfl⟩ := Multiset.mem_map.mp hm
        rw [Function.comp_apply, hl]; rfl
      · rw [Function.comp_apply, hr]; rfl
  refine ⟨Option I, inferInstance, S.map (Multiset.map F),
    u.map l + (if edge then {(n, none)} else 0),
    v.map l + (if edge then 0 else {(n, none)}), ?_, ?_, fun x => ?_⟩
  · rw [add_add_add_comm, ← Multiset.map_add, Multiset.map_add, Multiset.map_map]
    change ((u + v).map (some ∘ Prod.snd) + _).Nodup
    rw [← Multiset.map_map, Multiset.nodup_add]
    refine ⟨hu.map (Option.some_injective I), ?_, ?_⟩ <;> cases edge <;>
      simp [Multiset.disjoint_left] <;> grind
  · rw [← Multiset.map_join, hs]
    have hfl : F ∘ Sum.inl ∘ liftPin = (Sum.inl : Pin k X → Label k X (Option I)) := funext hl
    have hfr : F ∘ Sum.inr = Sum.inr ∘ l := rfl
    cases edge <;>
      simp only [port, Bool.false_eq_true, ↓reduceIte, Multiset.map_add,
        Multiset.map_singleton, Multiset.map_map, hfl, hfr, hr, add_zero] <;> ac_rfl
  · simp only [hj]
    exact ⟨fun ⟨y, h⟩ => by
      obtain ⟨g, hg⟩ := (he (x, y)).mp h
      exact ⟨fun o => o.elim y g, hg⟩,
      fun ⟨g, h⟩ => ⟨g none, (he (x, g none)).mpr ⟨_, h⟩⟩⟩

private theorem realSwitch [Nonempty X] (hk : 0 < k) (p q : ℕ) (a r b s g : X → Bag k) :
    Real (port q a + port 1 r + port p b + port 1 s + port 1 g)
      (fun t => Switch p q (a t) (r t) (b t) (s t) (g t)) := by
  let P := fun t (x y u v w d e f : Bag k) =>
    ((s t).card = 1 ∧ x.card = q ∧ d.card = p ∧ Triple (s t) x d) ∧
    (x.card = q ∧ y.card = 1 ∧ e.card = p ∧ Triple x y e) ∧
    (y.card = 1 ∧ (g t).card = 1 ∧ f.card = p + q - 1 ∧ Triple y (g t) f) ∧
    ((b t).card = p ∧ u.card = q ∧ w.card = 1 ∧ Triple (b t) u w) ∧
    ((a t).card = q ∧ v.card = 1 ∧ d.card = p ∧ Triple (a t) v d) ∧
    ((r t).card = 1 ∧ u.card = q ∧ e.card = p ∧ Triple (r t) u e) ∧
    (v.card = 1 ∧ w.card = 1 ∧ f.card = p + q - 1 ∧ Triple v w f)
  suffices h : Real (port q a + port 1 r + port p b + port 1 s + port 1 g)
      (fun t => ∃ x y u v w d e f, P t x y u v w d e f) by
    refine h.congr rfl fun t => ?_
    dsimp only [P, Switch]
    constructor
    · rintro ⟨x, y, u, v, w, d, e, f, h⟩
      exact ⟨h.2.2.2.2.1.1, h.2.2.2.2.2.1.1, h.2.2.2.1.1, h.1.1, h.2.2.1.2.1,
        x, y, u, v, w, d, e, f, by grind⟩
    · rintro ⟨_, _, _, _, _, x, y, u, v, w, d, e, f, h⟩
      exact ⟨x, y, u, v, w, d, e, f, by grind⟩
  apply bindPin hk q true
  apply bindPin hk 1 true
  apply bindPin hk q true
  apply bindPin hk 1 true
  apply bindPin hk 1 true
  apply bindPin hk p true
  apply bindPin hk p true
  apply bindPin hk (p + q - 1) true
  let Y := (((((((X × Bag k) × Bag k) × Bag k) × Bag k) × Bag k) × Bag k) × Bag k) × Bag k
  let t := fun i : Y => i.1.1.1.1.1.1.1.1
  let x := fun i : Y => i.1.1.1.1.1.1.1.2
  let y := fun i : Y => i.1.1.1.1.1.1.2
  let u := fun i : Y => i.1.1.1.1.1.2
  let v := fun i : Y => i.1.1.1.1.2
  let w := fun i : Y => i.1.1.1.2
  let d := fun i : Y => i.1.1.2
  let e := fun i : Y => i.1.2
  let f : Y → Bag k := Prod.snd
  have h := (star3 1 q p (s ∘ t) x d).and ((star3 q 1 p x y e).and
    ((star3 1 1 (p + q - 1) y (g ∘ t) f).and ((star3 p q 1 (b ∘ t) u w).and
    ((star3 q 1 p (a ∘ t) v d).and ((star3 1 q p (r ∘ t) u e).and
      (star3 1 1 (p + q - 1) v w f))))))
  refine h.congr ?_ (fun _ => Iff.rfl)
  simp only [Multiset.map_add, port, Multiset.map_singleton, liftPin, ↓reduceIte,
    Function.comp_def, t, x, y, u, v, w, d, e, f, Y]
  classical
  ext z
  simp only [Multiset.count_add]
  omega

private theorem realComplement (p q : ℕ) (a b : X → Bag k) :
    Real (port p a + port q b) (fun t => (a t).card = p ∧ (b t).card = q ∧ b t = (a t)ᶜ) := by
  refine (star _).congr rfl fun t => ?_
  simp only [port, full, Multiset.map_add, Multiset.map_singleton, Multiset.sum_add,
    Multiset.sum_singleton, Multiset.mem_add, Multiset.mem_singleton]
  have he : (∀ i, hit (a t) i + hit (b t) i = 1) ↔ b t = (a t)ᶜ := by
    constructor
    · intro h
      ext i
      specialize h i
      by_cases ha : i ∈ a t <;> by_cases hb : i ∈ b t <;> simp_all [hit]
    · intro h i
      rw [h]
      by_cases ha : i ∈ a t <;> simp [hit, ha]
  rw [he]
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨h _ (Or.inl rfl), h _ (Or.inr rfl), hh⟩
  · rintro ⟨ha, hb, h⟩
    refine ⟨?_, h⟩
    rintro _ (rfl | rfl)
    · exact ha
    · exact hb

private theorem realLadder [Nonempty X] (p n : ℕ) (hk : k = p + n + 2)
    (b s u v : X → Bag k) : Real (port p b + port 1 s + port 1 u + port 1 v)
      (fun t => Ladder n p (b t) (s t) (u t) (v t)) := by
  have hpos : 0 < k := by omega
  induction n generalizing p X with
  | zero =>
    simp only [Ladder]
    apply bindPin hpos 1 false
    refine (realSwitch hpos p 1 (u ∘ Prod.fst) (v ∘ Prod.fst) (b ∘ Prod.fst)
      (s ∘ Prod.fst) Prod.snd).congr ?_ (fun _ => Iff.rfl)
    simp only [Multiset.map_add, port, Multiset.map_singleton, liftPin, Bool.false_eq_true,
      ↓reduceIte, add_zero]
    classical
    ext z
    simp only [Multiset.count_add]
    omega
  | succ n ih =>
    let R := fun t a r g c => Switch p (n + 2) a r (b t) (s t) g ∧
      (a.card = n + 2 ∧ c.card = p + 1 ∧ c = aᶜ) ∧ Ladder n (p + 1) c r (u t) (v t)
    suffices h : Real (port p b + port 1 s + port 1 u + port 1 v)
        (fun t => ∃ a r g c, R t a r g c) by
      refine h.congr rfl fun t => ?_
      simp only [Ladder, R]
      constructor
      · rintro ⟨a, r, g, _, hs, ⟨_, _, rfl⟩, hl⟩
        exact ⟨a, r, g, hs, hl⟩
      · rintro ⟨a, r, g, hs, hl⟩
        refine ⟨a, r, g, aᶜ, hs, ⟨hs.1, ?_, rfl⟩, hl⟩
        rw [Finset.card_compl, Fintype.card_fin, hs.1]; omega
    apply bindPin hpos (n + 2) true
    apply bindPin hpos 1 true
    apply bindPin hpos 1 false
    apply bindPin hpos (p + 1) true
    let Y := (((X × Bag k) × Bag k) × Bag k) × Bag k
    let t := fun i : Y => i.1.1.1.1
    let a := fun i : Y => i.1.1.1.2
    let r := fun i : Y => i.1.1.2
    let g := fun i : Y => i.1.2
    let c : Y → Bag k := Prod.snd
    have h := (realSwitch hpos p (n + 2) a r (b ∘ t) (s ∘ t) g).and
      ((realComplement (n + 2) (p + 1) a c).and (ih (p + 1) (by omega) c r (u ∘ t) (v ∘ t)))
    refine h.congr ?_ (fun _ => Iff.rfl)
    simp only [Multiset.map_add, port, Multiset.map_singleton, liftPin, Bool.false_eq_true,
      ↓reduceIte, add_zero, Function.comp_def, t, a, r, g, c, Y]
    classical
    ext z
    simp only [Multiset.count_add]
    omega

/-! ### Boolean ports -/

private abbrev Signal (k : ℕ) := Bag k × Bag k
private def bit (x : Signal k) : Prop := Disjoint x.1 x.2
private def okSig (x : Signal k) : Prop := x.1.card = 1 ∧ x.2.card = 1
private def wire (x : X → Signal k) := port 1 (fun t => (x t).1) + port 1 (fun t => (x t).2)

private theorem bindSig [Nonempty X] (hk : 0 < k) (edge : Bool)
    {w : Multiset (Pin k X)} {R : X → Signal k → Prop}
    (h : Real (w.map (fun p => (p.1, p.2 ∘ (Prod.fst : X × Signal k → X))) +
      wire Prod.snd + if edge then wire Prod.snd else 0) (fun p => R p.1 p.2)) :
    Real w (fun x => ∃ y, R x y) := by
  simp only [Prod.exists]
  apply bindPin hk 1 edge
  apply bindPin hk 1 edge
  refine (h.pre (fun p : (X × Bag k) × Bag k => (p.1.1, p.1.2, p.2))).congr ?_ (fun _ => Iff.rfl)
  cases edge <;>
    simp only [wire, port, Bool.false_eq_true, ↓reduceIte, add_zero, Multiset.map_add,
      Multiset.map_singleton, Multiset.map_map, Function.comp_def, liftPin,
      show (fun p : (X × Bag k) × Bag k => p.2) = Prod.snd by rfl] <;> ac_rfl

private theorem ladder_ok {n p : ℕ} {b s u v : Bag k} (h : Ladder n p b s u v) :
    b.card = p ∧ s.card = 1 ∧ u.card = 1 ∧ v.card = 1 := by
  induction n generalizing p b s with
  | zero =>
    obtain ⟨g, h⟩ := h
    exact ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1⟩
  | succ n ih =>
    obtain ⟨a, r, g, h, l⟩ := h
    exact ⟨h.2.2.1, h.2.2.2.1, (ih l).2.2⟩

private theorem realNot [Nonempty X] (hk : 3 ≤ k) (x y : X → Signal k) :
    Real (wire x + wire y) (fun t => okSig (x t) ∧ okSig (y t) ∧ (bit (x t) ↔ ¬bit (y t))) := by
  refine (realLadder 1 (k - 3) (by omega : k = 1 + (k - 3) + 2) (fun t => (x t).1)
    (fun t => (x t).2) (fun t => (y t).1) (fun t => (y t).2)).congr ?_ fun t => ?_
  · simp only [wire, add_assoc]
  · constructor
    · intro h
      obtain ⟨ha, hb, hc⟩ := ladder_ok h
      exact ⟨⟨ha, hb⟩, hc, ladder_sound (by omega) h⟩
    · rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩, h⟩
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp ha
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hb
      obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hc
      obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hd
      dsimp only [bit] at h ⊢
      rw [ha, hb, hc, hd, ladder_iff hk]
      simpa [ha, hb, hc, hd] using h

private theorem switch_tap {p q : ℕ} (hk : k = p + q + 1) {a r b s g : Bag k}
    (h : Switch p q a r b s g) (hp : p = 1) (hb : b = s) : Triple a r g := by
  obtain ⟨ha, hr, hb', hs, hg, x, y, u, v, w, d, e, f, hx, hy, hu, hv, hw, hd, he, hf,
    h₂, h₃, h₄, h₆, h₇, h₈, h₉⟩ := h
  subst s
  have hi : ∀ i, 1 ≤ hit a i + hit r i + hit g i := by
    intro i
    have := h₂ i; have := h₃ i; have := h₄ i; have := h₆ i; have := h₇ i
    have := h₈ i; have := h₉ i
    omega
  intro i
  symm
  refine (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun j _ => hi j)).mp ?_ i
    (Finset.mem_univ _)
  simp only [Finset.sum_add_distrib, sum_hit, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]
  omega

-- The first two bits agree, and the third can be true only when both are true.
private def Tap (x y z : Signal k) : Prop :=
  ∃ a r, Switch 1 (k - 2) a r x.1 x.2 z.1 ∧ Switch 1 (k - 2) a r y.1 y.2 z.2

private theorem realTap [Nonempty X] (hk : 3 ≤ k) (x y z : X → Signal k) :
    Real (wire x + wire y + wire z) (fun t => Tap (x t) (y t) (z t)) := by
  have h0 : 0 < k := by omega
  unfold Tap
  apply bindPin h0 (k - 2) true
  apply bindPin h0 1 true
  let part := fun (f g : X → Bag k) (s : X → Bag k) => realSwitch h0 1 (k - 2)
    (fun i : (X × Bag k) × Bag k => i.1.2) Prod.snd (fun i => f i.1.1)
    (fun i => g i.1.1) (fun i => s i.1.1)
  refine ((part (fun t => (x t).1) (fun t => (x t).2) (fun t => (z t).1)).and
    (part (fun t => (y t).1) (fun t => (y t).2) (fun t => (z t).2))).congr ?_ (fun _ => Iff.rfl)
  simp only [wire, Multiset.map_add, port, Multiset.map_singleton, liftPin, ↓reduceIte,
    Function.comp_def]
  classical
  ext i
  simp only [Multiset.count_add]
  omega

private def sig (a b : Fin k) : Signal k := ({a}, {b})

private theorem tap_sound (hk : 3 ≤ k) {x y z : Signal k} (h : Tap x y z) :
    (bit x ↔ bit y) ∧ (bit z → bit x) := by
  obtain ⟨a, r, hx, hy⟩ := h
  have e : k = 1 + (k - 2) + 1 := by omega
  have hxy : bit x ↔ bit y := (switch_iff e hx).trans (switch_iff e hy).symm
  have aux : ∀ t : Signal k, t.1.card = 1 → t.2.card = 1 → ¬bit t → t.1 = t.2 := by
    intro t ha hb
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp ha
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hb
    simp [bit, ha, hb]
  refine ⟨hxy, fun hz => ?_⟩
  by_contra hnx
  have hny := mt hxy.mpr hnx
  have tx := switch_tap e hx rfl (aux x hx.2.2.1 hx.2.2.2.1 hnx)
  have ty := switch_tap e hy rfl (aux y hy.2.2.1 hy.2.2.2.1 hny)
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < z.1.card by rw [hx.2.2.2.2.1]; decide)
  have hn := Finset.disjoint_left.mp hz hi
  have h := tx i
  have h' := ty i
  rw [show hit z.1 i = 1 by simp [hit, hi]] at h
  rw [show hit z.2 i = 0 by simp [hit, hn]] at h'
  omega

private def Fan (x y z : Signal k) := ∃ u v w,
  Tap x u v ∧ Tap y v w ∧ Tap z w u

private theorem fan_sound (hk : 3 ≤ k) {x y z : Signal k} (h : Fan x y z) :
    (bit x ↔ bit y) ∧ (bit y ↔ bit z) := by
  obtain ⟨u, v, w, hx, hy, hz⟩ := h
  have := tap_sound hk hx
  have := tap_sound hk hy
  have := tap_sound hk hz
  tauto

private theorem realFan [Nonempty X] (hk : 3 ≤ k) (x y z : X → Signal k) :
    Real (wire x + wire y + wire z) (fun t => Fan (x t) (y t) (z t)) := by
  have h0 : 0 < k := by omega
  unfold Fan
  apply bindSig h0 true
  apply bindSig h0 true
  apply bindSig h0 true
  let T := ((X × Signal k) × Signal k) × Signal k
  let t := fun p : T => p.1.1.1
  let u := fun p : T => p.1.1.2
  let v := fun p : T => p.1.2
  let w : T → Signal k := Prod.snd
  refine ((realTap hk (x ∘ t) u v).and ((realTap hk (y ∘ t) v w).and
    (realTap hk (z ∘ t) w u))).congr ?_ fun _ => Iff.rfl
  simp only [wire, Multiset.map_add, port, Multiset.map_singleton, ↓reduceIte, Function.comp_def,
    T, t, u, v, w]
  classical
  ext i
  simp only [Multiset.count_add]
  omega

private theorem fan_witness {Q : Bag k} {a b c : Fin k} (h : Frame ∅ Q a b c)
    (hQ : Q.card + 1 = k - 2) :
    Fan (sig a b) (sig c a) (sig b c) ∧ Fan (sig a a) (sig a a) (sig a a) := by
  have hh : ∀ x y z : Fin k, Frame ∅ Q x y z →
      Switch 1 (k - 2) (insert a Q) {a} {x} {y} {z} := by
    intro x y z hxyz
    have ha : a = x ∨ a = y ∨ a = z := by
      by_contra! hn
      have h₁ := h a
      have h₂ := hxyz a
      by_cases hq : a ∈ Q <;> simp [hit, hq, hn.1, hn.2.1, hn.2.2] at h₁ h₂
      omega
    exact switch_distinct rfl hQ hxyz ha
  constructor
  · refine ⟨sig a c, sig c b, sig b a, ⟨insert a Q, {a}, ?_, ?_⟩,
      ⟨insert a Q, {a}, ?_, ?_⟩, ⟨insert a Q, {a}, ?_, ?_⟩⟩ <;>
      apply hh <;> intro i <;> have := h i <;> omega
  · have h' : Frame ∅ Q b c a := by intro i; have := h i; omega
    have he : Switch 1 (k - 2) (insert b Q) {c} {a} {a} {a} :=
      switch_repeated rfl hQ h' (by simp)
    have ht : Tap (sig a a) (sig a a) (sig a a) := ⟨_, _, he, he⟩
    exact ⟨_, _, _, ht, ht, ht⟩

private theorem palette (hk : 3 ≤ k) : ∃ (a b c : Fin k) (Q : Bag k),
    a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ Frame ∅ Q a b c ∧ Q.card + 1 = k - 2 := by
  let a : Fin k := ⟨0, by omega⟩
  let b : Fin k := ⟨1, by omega⟩
  let c : Fin k := ⟨2, by omega⟩
  obtain ⟨Q, hQ, hq, _⟩ := mkFrame (P := ∅) (x := a) (y := b) (z := c)
    (by simp) (by simp [a, b]) (by simp [a, b, c])
  exact ⟨a, b, c, Q, by simp [a, b], by simp [b, c], by simp [c, a], hQ,
    by simp only [Finset.card_empty] at hq; omega⟩

private theorem sig_witness (hk : 3 ≤ k) (p : Prop) : ∃ x : Signal k, okSig x ∧ (bit x ↔ p) := by
  obtain ⟨a, b, _, _, h, _⟩ := palette hk
  by_cases hp : p
  · exact ⟨sig a b, ⟨rfl, rfl⟩, by simp [bit, sig, h, hp]⟩
  · exact ⟨sig a a, ⟨rfl, rfl⟩, by simp [bit, sig, hp]⟩

private theorem realSame [Nonempty X] (hk : 3 ≤ k) (x y : X → Signal k) :
    Real (wire x + wire y) (fun t => okSig (x t) ∧ okSig (y t) ∧ (bit (x t) ↔ bit (y t))) := by
  let B := fun t (z : Signal k) => (okSig (x t) ∧ okSig z ∧ (bit (x t) ↔ ¬bit z)) ∧
    (okSig (y t) ∧ okSig z ∧ (bit (y t) ↔ ¬bit z))
  suffices h : Real (wire x + wire y) (fun t => ∃ z, B t z) by
    refine h.congr rfl fun t => ?_
    constructor
    · rintro ⟨z, ⟨hx, _, h⟩, hy, _, h'⟩
      exact ⟨hx, hy, h.trans h'.symm⟩
    · rintro ⟨hx, hy, he⟩
      obtain ⟨z, hz, hb⟩ := sig_witness hk (¬bit (x t))
      exact ⟨z, ⟨hx, hz, by tauto⟩, hy, hz, by tauto⟩
  apply bindSig (by omega) true
  refine ((realNot hk (x ∘ Prod.fst) Prod.snd).and
    (realNot hk (y ∘ Prod.fst) Prod.snd)).congr ?_ (fun _ => Iff.rfl)
  simp only [wire, port, Multiset.map_add, Multiset.map_singleton, Function.comp_def, ↓reduceIte]
  classical
  ext i
  simp only [Multiset.count_add]
  omega

private theorem realThree [Nonempty X] (hk : 3 ≤ k) (x y z : X → Signal k)
    {R : Signal k → Signal k → Signal k → Prop} {P : Prop → Prop → Prop → Prop}
    (hr : ∀ (Y : Type) [Nonempty Y] (a b c : Y → Signal k),
      Real (wire a + wire b + wire c) (fun t => R (a t) (b t) (c t)))
    (hs : ∀ a b c, R a b c → P (bit a) (bit b) (bit c))
    (hc : ∀ p q r, P p q r → ∃ a b c, R a b c ∧ okSig a ∧ okSig b ∧ okSig c ∧
      (p ↔ bit a) ∧ (q ↔ bit b) ∧ (r ↔ bit c)) :
    Real (wire x + wire y + wire z) (fun t => okSig (x t) ∧ okSig (y t) ∧ okSig (z t) ∧
      P (bit (x t)) (bit (y t)) (bit (z t))) := by
  let B := fun t (a b c : Signal k) => R a b c ∧
    (okSig (x t) ∧ okSig a ∧ (bit (x t) ↔ bit a)) ∧
    (okSig (y t) ∧ okSig b ∧ (bit (y t) ↔ bit b)) ∧
    (okSig (z t) ∧ okSig c ∧ (bit (z t) ↔ bit c))
  suffices h : Real (wire x + wire y + wire z) (fun t => ∃ a b c, B t a b c) by
    refine h.congr rfl fun t => ?_
    constructor
    · rintro ⟨a, b, c, hr, ⟨hx, _, h₁⟩, ⟨hy, _, h₂⟩, hz, _, h₃⟩
      refine ⟨hx, hy, hz, ?_⟩
      rw [h₁, h₂, h₃]
      exact hs _ _ _ hr
    · rintro ⟨hx, hy, hz, h⟩
      obtain ⟨a, b, c, hr, ha, hb, hc, h₁, h₂, h₃⟩ := hc _ _ _ h
      exact ⟨a, b, c, hr, ⟨hx, ha, h₁⟩, ⟨hy, hb, h₂⟩, hz, hc, h₃⟩
  apply bindSig (by omega) true
  apply bindSig (by omega) true
  apply bindSig (by omega) true
  let T := ((X × Signal k) × Signal k) × Signal k
  let t := fun p : T => p.1.1.1
  let a := fun p : T => p.1.1.2
  let b := fun p : T => p.1.2
  let c : T → Signal k := Prod.snd
  refine ((hr T a b c).and ((realSame hk (x ∘ t) a).and ((realSame hk (y ∘ t) b).and
    (realSame hk (z ∘ t) c)))).congr ?_ (fun _ => Iff.rfl)
  simp only [wire, Multiset.map_add, port, Multiset.map_singleton, ↓reduceIte, Function.comp_def,
    T, t, a, b, c]
  classical
  ext i
  simp only [Multiset.count_add]
  omega

private theorem realCopy [Nonempty X] (hk : 3 ≤ k) (x y z : X → Signal k) :
    Real (wire x + wire y + wire z) (fun t => okSig (x t) ∧ okSig (y t) ∧ okSig (z t) ∧
      (bit (x t) ↔ bit (y t)) ∧ (bit (y t) ↔ bit (z t))) := by
  apply realThree (R := Fan) (P := fun a b c => (a ↔ b) ∧ (b ↔ c)) hk x y z
    (fun _ _ => realFan hk) (fun _ _ _ => fan_sound hk)
  intro p q r h
  obtain ⟨a, b, c, Q, hab, hbc, hca, hQ, hq⟩ := palette hk
  obtain ⟨h₁, h₂⟩ := fan_witness hQ hq
  by_cases hp : p
  · have hq := h.1.mp hp
    have hr := h.2.mp hq
    exact ⟨_, _, _, h₁, by simp [okSig, sig, bit, hp, hq, hr, hab, hbc, hca]⟩
  · have hq := mt h.1.mpr hp
    have hr := mt h.2.mpr hq
    exact ⟨_, _, _, h₂, by simp [okSig, sig, bit, hp, hq, hr]⟩

-- The two rows are permutations of the same three colors.
private def Row4 (Q a b c : Bag k) := full ({(k-3, Q)} + {(1, a)} + {(1, b)} + {(1, c)})

private def Turn (x y z : Signal k) := ∃ Q, Row4 Q x.1 y.1 z.1 ∧ Row4 Q x.2 y.2 z.2

private def TurnOK (p q r : Prop) := (p → q ∨ r) ∧ (q → p ∨ r) ∧ (r → p ∨ q)

private theorem row4 {Q a b c : Bag k} : Row4 Q a b c ↔
    Q.card = k - 3 ∧ a.card = 1 ∧ b.card = 1 ∧ c.card = 1 ∧
    ∀ i, hit Q i + hit a i + hit b i + hit c i = 1 := by
  simp [Row4, full, add_assoc, and_assoc]

private theorem turn_sound (x y z : Signal k) (h : Turn x y z) :
    TurnOK (bit x) (bit y) (bit z) := by
  obtain ⟨Q, h₁, h₂⟩ := h
  obtain ⟨-, ha, hb, hc, h₁⟩ := row4.mp h₁
  obtain ⟨-, hd, he, hf, h₂⟩ := row4.mp h₂
  have rep : ∀ t : Signal k, t.1.card = 1 → t.2.card = 1 → ¬bit t → t.1 = t.2 := by
    intro t hu hv
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hu
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hv
    simp [bit, ha, hb]
  have same : ∀ t : Signal k, t.1.card = 1 → bit t → (∀ i, hit t.1 i = hit t.2 i) → False := by
    intro t ht hbit hi
    obtain ⟨i, hi'⟩ := Finset.card_pos.mp (by omega : 0 < t.1.card)
    have hn := Finset.disjoint_left.mp hbit hi'
    simpa [hit, hi', hn] using hi i
  refine ⟨fun hp => ?_, fun hq => ?_, fun hr => ?_⟩
  · by_contra! hn
    rw [rep y hb he hn.1, rep z hc hf hn.2] at h₁
    exact same x ha hp fun i => by have := h₁ i; have := h₂ i; omega
  · by_contra! hn
    rw [rep x ha hd hn.1, rep z hc hf hn.2] at h₁
    exact same y hb hq fun i => by have := h₁ i; have := h₂ i; omega
  · by_contra! hn
    rw [rep x ha hd hn.1, rep y hb he hn.2] at h₁
    exact same z hc hr fun i => by have := h₁ i; have := h₂ i; omega

private theorem turnOK_cases {p q r : Prop} (h : TurnOK p q r) :
    (p ∧ q ∧ r) ∨ (p ∧ q ∧ ¬r) ∨ (p ∧ ¬q ∧ r) ∨ (¬p ∧ q ∧ r) ∨ (¬p ∧ ¬q ∧ ¬r) := by
  unfold TurnOK at h
  tauto

private theorem realTurn [Nonempty X] (hk : 3 ≤ k) (x y z : X → Signal k) :
    Real (wire x + wire y + wire z) (fun t => okSig (x t) ∧ okSig (y t) ∧ okSig (z t) ∧
      TurnOK (bit (x t)) (bit (y t)) (bit (z t))) := by
  refine realThree (R := Turn) (P := TurnOK) hk x y z ?_ turn_sound ?_
  · intro Y hY a b c
    unfold Turn
    apply bindPin (by omega) (k - 3) true
    let aux := fun (f : Signal k → Bag k) => star (port (k - 3) (Prod.snd : Y × Bag k → Bag k) +
      port 1 (fun i => f (a i.1)) + port 1 (fun i => f (b i.1)) + port 1 (fun i => f (c i.1)))
    refine ((aux Prod.fst).and (aux Prod.snd)).congr ?_ fun t => ?_
    · simp only [wire, Multiset.map_add, port, Multiset.map_singleton, ↓reduceIte, liftPin,
        Function.comp_def]
      classical
      ext i
      simp only [Multiset.count_add]
      omega
    · simp only [Row4, port, Multiset.map_add, Multiset.map_singleton]
  · intro p q r ht
    obtain ⟨a, b, c, Q, hab, hbc, hca, hQ, hq⟩ := palette hk
    have aux : ∀ u v w : Fin k, Frame ∅ Q u v w → Row4 Q {u} {v} {w} := by
      intro u v w h
      refine row4.mpr ⟨by omega, rfl, rfl, rfl, fun i => ?_⟩
      simpa [Frame, hit] using h i
    have H := aux a b c hQ
    rcases turnOK_cases ht with
      ⟨hp, hq, hr⟩ | ⟨hp, hq, hr⟩ | ⟨hp, hq, hr⟩ | ⟨hp, hq, hr⟩ | ⟨hp, hq, hr⟩
    · refine ⟨sig a b, sig b c, sig c a, ⟨Q, H, aux b c a ?_⟩, ?_⟩
      · intro i; have := hQ i; omega
      · simp [sig, okSig, bit, hp, hq, hr, hab, hbc, hca]
    · refine ⟨sig a b, sig b a, sig c c, ⟨Q, H, aux b a c ?_⟩, ?_⟩
      · intro i; have := hQ i; omega
      · simp [sig, okSig, bit, hp, hq, hr, hab, Ne.symm hab]
    · refine ⟨sig a c, sig b b, sig c a, ⟨Q, H, aux c b a ?_⟩, ?_⟩
      · intro i; have := hQ i; omega
      · simp [sig, okSig, bit, hp, hq, hr, hca, Ne.symm hca]
    · refine ⟨sig a a, sig b c, sig c b, ⟨Q, H, aux a c b ?_⟩, ?_⟩
      · intro i; have := hQ i; omega
      · simp [sig, okSig, bit, hp, hq, hr, hbc, Ne.symm hbc]
    · exact ⟨sig a a, sig b b, sig c c, ⟨Q, H, H⟩, by simp [sig, okSig, bit, hp, hq, hr]⟩

/-! ### Gates with Boolean semantics -/

private def Gate (w : Multiset (X → Signal k)) (P : X → Prop) :=
  Real (w.bind wire) (fun t => (∀ f ∈ w, okSig (f t)) ∧ P t)

private theorem Gate.congr {w w' : Multiset (X → Signal k)} {P P' : X → Prop} (h : Gate w P)
    (hw : w = w') (hp : ∀ t, P t ↔ P' t) : Gate w' P' := by
  rwa [← hw, show P' = P from (funext fun t => propext (hp t)).symm]

private theorem Gate.and {w v : Multiset (X → Signal k)} {P Q : X → Prop}
    (h : Gate w P) (g : Gate v Q) : Gate (w + v) (fun t => P t ∧ Q t) := by
  unfold Gate at *
  refine (h.and g).congr (Multiset.add_bind _ _ _).symm fun t => ?_
  simp only [Multiset.mem_add]
  grind

private theorem Gate.hide [Nonempty X] (hk : 3 ≤ k) (edge : Bool)
    {w : Multiset (X → Signal k)} {P : X → Prop → Prop}
    (h : Gate (w.map (fun x => x ∘ (Prod.fst : X × Signal k → X)) + {Prod.snd} +
      if edge then {Prod.snd} else 0) (fun i => P i.1 (bit i.2))) :
    Gate w (fun t => ∃ p : Prop, P t p) := by
  unfold Gate at *
  let B := fun t (x : Signal k) => ((∀ f ∈ w, okSig (f t)) ∧ okSig x) ∧ P t (bit x)
  suffices g : Real (w.bind wire) (fun t => ∃ x, B t x) by
    refine g.congr rfl fun t => ?_
    constructor
    · rintro ⟨x, ⟨hw, _⟩, hp⟩
      exact ⟨hw, _, hp⟩
    · rintro ⟨hw, p, hp⟩
      obtain ⟨x, hx, he⟩ := sig_witness hk p
      exact ⟨x, ⟨hw, hx⟩, by rwa [he]⟩
  apply bindSig (by omega) edge
  refine h.congr ?_ fun i => ?_
  · have he : (Multiset.map (fun x => x ∘ (Prod.fst : X × Signal k → X)) w).bind wire =
        (w.bind wire).map (fun p => (p.1, p.2 ∘ Prod.fst)) := by
      clear h B
      induction w using Multiset.induction_on with
      | empty => simp
      | cons a w ih =>
        simp only [Multiset.map_cons, Multiset.cons_bind, Multiset.map_add, ih]
        simp [wire, port, Function.comp_def]
    cases edge <;> simp only [Bool.false_eq_true, ↓reduceIte, Multiset.add_bind, he,
      Multiset.singleton_bind, Multiset.zero_bind]
  · cases edge <;> simp [B, or_imp, and_assoc, forall_and]

private theorem equalGate [Nonempty X] (hk : 3 ≤ k) (x y : X → Signal k) :
    Gate ({x} + {y}) (fun t => bit (x t) ↔ bit (y t)) := by
  unfold Gate
  refine (realSame hk x y).congr (by simp) fun t => ?_
  simp [and_assoc]

private theorem notGate [Nonempty X] (hk : 3 ≤ k) (x y : X → Signal k) :
    Gate ({x} + {y}) (fun t => bit (x t) ↔ ¬bit (y t)) := by
  unfold Gate
  refine (realNot hk x y).congr (by simp) fun t => ?_
  simp [and_assoc]

private theorem copyGate [Nonempty X] (hk : 3 ≤ k) (x y z : X → Signal k) :
    Gate ({x} + {y} + {z}) (fun t => (bit (x t) ↔ bit (y t)) ∧ (bit (y t) ↔ bit (z t))) := by
  unfold Gate
  refine (realCopy hk x y z).congr (by simp [add_assoc]) fun t => ?_
  simp [and_assoc]

private theorem turnGate [Nonempty X] (hk : 3 ≤ k) (x y z : X → Signal k) :
    Gate ({x} + {y} + {z}) (fun t => TurnOK (bit (x t)) (bit (y t)) (bit (z t))) := by
  unfold Gate
  refine (realTurn hk x y z).congr (by simp [add_assoc]) fun t => ?_
  simp [and_assoc]

private theorem trueGate [Nonempty X] (hk : 3 ≤ k) (x : X → Signal k) :
    Gate {x} (fun t => bit (x t)) := by
  unfold Gate
  rw [Multiset.singleton_bind]
  let U := fun t c => (x t).1.card = 1 ∧ (x t).2.card = 1 ∧ (c : Bag k).card = k - 2 ∧
    Triple (x t).1 (x t).2 c
  suffices h : Real (wire x) (fun t => ∃ c, U t c) by
    refine h.congr rfl fun t => ?_
    simp only [Multiset.mem_singleton, forall_eq, U, okSig, bit]
    constructor
    · rintro ⟨c, ha, hb, _, hc⟩
      refine ⟨⟨ha, hb⟩, Finset.disjoint_left.mpr fun i hi hj => ?_⟩
      have := hc i
      simp [hit, hi, hj] at this
      omega
    · rintro ⟨⟨ha, hb⟩, hd⟩
      refine ⟨((x t).1 ∪ (x t).2)ᶜ, ha, hb, ?_, fun i => ?_⟩
      · rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hd, ha, hb]
      · by_cases hi : i ∈ (x t).1
        · simp [hit, hi, Finset.disjoint_left.mp hd hi]
        · by_cases hj : i ∈ (x t).2 <;> simp [hit, hi, hj]
  apply bindPin (by omega) (k - 2) false
  refine (star3 1 1 (k - 2) (fun p : X × Bag k => (x p.1).1)
    (fun p => (x p.1).2) Prod.snd).congr ?_ (fun _ => Iff.rfl)
  simp [wire, port, liftPin, Function.comp_def]

private theorem orGate [Nonempty X] (hk : 3 ≤ k) (x y : X → Signal k) :
    Gate ({x} + {y}) (fun t => bit (x t) ∨ bit (y t)) := by
  suffices h : Gate ({x} + {y}) (fun t => ∃ p : Prop, TurnOK (bit (x t)) (bit (y t)) p ∧ p) by
    refine h.congr rfl fun t => ?_
    constructor
    · rintro ⟨p, ⟨_, _, hp⟩, h⟩; exact hp h
    · intro h
      exact ⟨True, ⟨fun _ => .inr trivial, fun _ => .inr trivial, fun _ => h⟩, trivial⟩
  apply Gate.hide hk true
  refine ((turnGate hk (x ∘ Prod.fst) (y ∘ Prod.fst) Prod.snd).and
    (trueGate hk Prod.snd)).congr ?_ (fun _ => Iff.rfl)
  simp only [Multiset.map_add, Multiset.map_singleton, ↓reduceIte]

private theorem orThreeGate [Nonempty X] (hk : 3 ≤ k) (x y z : X → Signal k) :
    Gate ({x} + {y} + {z}) (fun t => bit (x t) ∨ bit (y t) ∨ bit (z t)) := by
  suffices h : Gate ({x} + {y} + {z})
      (fun t => ∃ p : Prop, TurnOK (bit (x t)) (bit (y t)) p ∧ (p ∨ bit (z t))) by
    refine h.congr rfl fun t => ?_
    constructor
    · rintro ⟨p, ⟨_, _, hp⟩, h⟩; tauto
    · intro h
      refine ⟨bit (x t) ∨ bit (y t), ?_⟩
      unfold TurnOK
      tauto
  apply Gate.hide hk true
  refine ((turnGate hk (x ∘ Prod.fst) (y ∘ Prod.fst) Prod.snd).and
    (orGate hk Prod.snd (z ∘ Prod.fst))).congr ?_ (fun _ => Iff.rfl)
  simp only [Multiset.map_add, Multiset.map_singleton, ↓reduceIte]
  ac_rfl

/-! ### The local relations in a grid -/

private theorem nandGate [Nonempty X] (hk : 3 ≤ k) (x y : X → Signal k) :
    Gate ({x} + {y}) (fun t => ¬(bit (x t) ∧ bit (y t))) := by
  suffices h : Gate ({x} + {y}) (fun t => ∃ p q : Prop,
      (bit (x t) ↔ ¬p) ∧ (bit (y t) ↔ ¬q) ∧ (p ∨ q)) by
    refine h.congr rfl fun t => ?_
    constructor
    · rintro ⟨p, q, h₁, h₂, h₃⟩; tauto
    · intro hn
      exact ⟨¬bit (x t), ¬bit (y t), by tauto⟩
  apply Gate.hide hk true
  apply Gate.hide hk true
  let t := fun i : (X × Signal k) × Signal k => i.1.1
  let p := fun i : (X × Signal k) × Signal k => i.1.2
  refine ((notGate hk (x ∘ t) p).and ((notGate hk (y ∘ t) Prod.snd).and
    (orGate hk p Prod.snd))).congr ?_ (fun _ => Iff.rfl)
  simp only [Multiset.map_add, Multiset.map_singleton, ↓reduceIte, Function.comp_def, t, p]
  classical
  ext i
  simp only [Multiset.count_add]
  omega

private def checkBits (d : Bool) (p q : Prop) := if d then (p ↔ q) else ¬(p ∧ q)

private theorem crossGate [Nonempty X] (hk : 3 ≤ k) (d : Bool) (x y u v : X → Signal k) :
    Gate ({x} + {y} + {u} + {v}) (fun t => (bit (x t) ↔ bit (y t)) ∧
      (bit (u t) ↔ bit (v t)) ∧ checkBits d (bit (x t)) (bit (u t))) := by
  suffices h : Gate ({x} + {y} + {u} + {v}) (fun t => ∃ p q : Prop,
      ((bit (x t) ↔ bit (y t)) ∧ (bit (y t) ↔ p)) ∧
      ((bit (u t) ↔ bit (v t)) ∧ (bit (v t) ↔ q)) ∧ checkBits d p q) by
    refine h.congr rfl fun t => ?_
    constructor
    · rintro ⟨p, q, ⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h⟩
      exact ⟨h₁, h₃, by rwa [h₁, h₂, h₃, h₄]⟩
    · rintro ⟨h₁, h₂, h⟩
      exact ⟨_, _, ⟨h₁, h₁.symm⟩, ⟨h₂, h₂.symm⟩, h⟩
  apply Gate.hide hk true
  apply Gate.hide hk true
  let t := fun i : (X × Signal k) × Signal k => i.1.1
  let p := fun i : (X × Signal k) × Signal k => i.1.2
  have h : Gate ({p} + {Prod.snd}) (fun i => checkBits d (bit (p i)) (bit i.2)) := by
    cases d
    · exact nandGate hk p Prod.snd
    · exact equalGate hk p Prod.snd
  refine ((copyGate hk (x ∘ t) (y ∘ t) p).and ((copyGate hk (u ∘ t) (v ∘ t) Prod.snd).and
    h)).congr ?_ (fun _ => Iff.rfl)
  simp only [Multiset.map_add, Multiset.map_singleton, ↓reduceIte, Function.comp_def, t, p]
  classical
  ext i
  simp only [Multiset.count_add]
  omega

private theorem freeGate [Nonempty X] (hk : 3 ≤ k) (x : X → Signal k) :
    Gate {x} (fun _ => True) := by
  suffices h : Gate {x} (fun t => ∃ p : Prop, bit (x t) ↔ p) by
    exact h.congr rfl fun t => iff_true_intro ⟨_, Iff.rfl⟩
  apply Gate.hide hk false
  refine (equalGate hk (x ∘ Prod.fst) Prod.snd).congr ?_ (fun _ => Iff.rfl)
  simp

private abbrev Kind := Bool × Bool

private def spec (m : Kind) (x y u v : Prop) : Prop :=
  if m.1 then
    (x ↔ y) ∧ (u ↔ v) ∧ checkBits m.2 x u
  else if m.2 then x ∨ y ∨ u else (x ↔ y) ∧ (u ↔ v)

private theorem cellGate [Nonempty X] (hk : 3 ≤ k) (m : Kind) (x y u v : X → Signal k) :
    Gate ({x} + {y} + {u} + {v})
      (fun t => spec m (bit (x t)) (bit (y t)) (bit (u t)) (bit (v t))) := by
  rcases m with ⟨_ | _, d⟩
  · cases d
    · exact ((equalGate hk x y).and (equalGate hk u v)).congr (by simp only [add_assoc])
        (fun _ => Iff.rfl)
    · exact ((orThreeGate hk x y u).and (freeGate hk v)).congr rfl (fun _ => by simp [spec])
  · exact crossGate hk d x y u v

/-! ### Replacing a bundle by individually named edges -/

private def Cover (S : Rows A) (c : A → Fin k) := ∀ r ∈ S, r.map c = Finset.univ.val

private theorem full_iff {s : Multiset (Value k)} : full s ↔
    (∀ p ∈ s, p.2.card = p.1) ∧ (s.bind fun p => p.2.val) = Finset.univ.val := by
  have e : ∀ A : Bag k, ∀ i, A.val.count i = hit A i := by
    intro A i
    by_cases h : i ∈ A
    · exact (Multiset.count_eq_one_of_mem A.nodup h).trans (by simp [hit, h])
    · exact (Multiset.count_eq_zero.mpr h).trans (by simp [hit, h])
  unfold full
  refine and_congr_right fun _ => ?_
  rw [Multiset.ext]
  simp only [Multiset.count_bind, e]
  simp [hit]

private theorem map_all {s : Multiset A} {f : A → B} {P : B → Prop} :
    (∀ y ∈ s.map f, P y) ↔ ∀ a ∈ s, P (f a) := by simp

private theorem cover_expand {S : Rows A} {F : A → Multiset B} {c : B → Fin k}
    {w : A → Value k}
    (hs : ∀ a ∈ S.join, (F a).card = (w a).1)
    (he : ∀ a ∈ S.join, (F a).map c = (w a).2.val) :
    Cover (S.map (fun s => s.bind F)) c ↔ fits S w := by
  unfold Cover fits
  simp only [map_all]
  refine forall_congr' fun s => forall_congr' fun hm => ?_
  have hmem : ∀ a ∈ s, a ∈ S.join := fun a ha => Multiset.mem_join.mpr ⟨s, hm, ha⟩
  have hcard : ∀ a ∈ s, (w a).2.card = (w a).1 := by
    intro a ha
    rw [← hs _ (hmem a ha), ← Multiset.card_map (f := c), he _ (hmem a ha)]
    rfl
  rw [full_iff, Multiset.map_bind, Multiset.bind_map, map_all]
  exact ⟨fun h => ⟨hcard, (Multiset.bind_congr (fun a ha => (he a (hmem a ha)).symm)).trans h⟩,
    fun h => (Multiset.bind_congr (fun a ha => he a (hmem a ha))).trans h.2⟩

private theorem cover_nodup {S : Rows A} {F : A → Multiset B} {c : B → Fin k}
    (h : Cover (S.map fun s => s.bind F) c) {a : A} (ha : a ∈ S.join) :
    ((F a).map c).Nodup := by
  obtain ⟨s, hs, ha⟩ := Multiset.mem_join.mp ha
  have he := h (s.bind F) (Multiset.mem_map_of_mem _ hs)
  rw [Multiset.map_bind] at he
  apply Multiset.nodup_of_le (Multiset.le_bind s ha (f := fun a => (F a).map c))
  rw [he]
  exact Finset.univ.nodup

private theorem indexed {S : Multiset (ℕ × I)} (hu : (S.map Prod.snd).Nodup) :
    ∃ w : I → ℕ, ∀ p ∈ S, w p.2 = p.1 := by
  classical
  have h : ∀ i, ∃ w : ℕ, ∀ p ∈ S, p.2 = (i : I) → w = p.1 := by
    intro i
    by_cases hi : ∃ p ∈ S, p.2 = i
    · obtain ⟨p, hp, rfl⟩ := hi
      exact ⟨p.1, fun q hq he => congrArg Prod.fst
        (Multiset.inj_on_of_nodup_map hu p hp q hq he.symm)⟩
    · exact ⟨0, fun p hp he => (hi ⟨p, hp, he⟩).elim⟩
  choose w hw using h
  exact ⟨w, fun p hp => hw _ p hp rfl⟩

private theorem colour_range [NeZero k] (A : Bag k) :
    ∃ f : ℕ → Fin k, (Multiset.range A.card).map f = A.val := by
  let l := A.val.toList
  let f := fun i => l.getD i 0
  refine ⟨f, ?_⟩
  have he : (List.range l.length).map f = l := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      rw [List.getElem_map, List.getElem_range, show f i = l[i] from List.getD_eq_getElem _ _ hi']
  have hlen : l.length = A.card := by simp [l]
  rw [hlen] at he
  change Multiset.ofList ((List.range A.card).map f) = _
  rw [he]
  simp [l]

private abbrev Socket := Fin 4 × Bool
private abbrev Conn := Socket ⊕ ℕ
private abbrev Inputs (k : ℕ) := Fin 4 → Signal k

private def proj (k : ℕ) (p : Socket) : Pin k (Inputs k) :=
  (1, fun t => if p.2 then (t p.1).1 else (t p.1).2)

private theorem proj_inj (hk : 0 < k) : Function.Injective (proj k) := by
  intro p q h
  let z : Fin k := ⟨0, hk⟩
  let x : Inputs k := fun i => (if (i, true) = p then {z} else ∅,
    if (i, false) = p then {z} else ∅)
  have he : ∀ j, (proj k j).2 x = if j = p then {z} else ∅ := by
    rintro ⟨i, _|_⟩ <;> simp [proj, x]
  by_contra hn
  have h' := congrFun (congrArg Prod.snd h) x
  rw [he, he] at h'
  simp [Ne.symm hn] at h'

private def Touched (k : ℕ) : Multiset (Pin k (Inputs k)) :=
  (({fun x : Inputs k => x 0} + {fun x => x 1} + {fun x => x 2} + {fun x => x 3} :
    Multiset (Inputs k → Signal k))).bind wire

private theorem touched_eq (k : ℕ) :
    Touched k = (Finset.univ : Finset Socket).val.map (proj k) := by
  have he : (Finset.univ : Finset Socket).val = {(0, true)} + {(0, false)} + {(1, true)} +
      {(1, false)} + {(2, true)} + {(2, false)} + {(3, true)} + {(3, false)} := by
    ext i
    rcases i with ⟨i, _ | _⟩ <;> fin_cases i <;> decide
  rw [he]
  simp only [Touched, Multiset.add_bind, Multiset.singleton_bind, Multiset.map_add,
    Multiset.map_singleton, proj, wire, port, Bool.false_eq_true, ↓reduceIte, add_assoc]

private noncomputable def expand (k : ℕ) [NeZero k] (code : I × ℕ → ℕ) :
    Label k (Inputs k) I → Multiset Conn
  | .inl p => {.inl (Function.invFun (proj k) p)}
  | .inr p => (Multiset.range p.1).map (fun j => .inr (code (p.2, j)))

private def inputSig (c : Socket → Fin k) : Inputs k :=
  fun i => sig (c (i, true)) (c (i, false))

private theorem expand_pin [NeZero k] (code : I × ℕ → ℕ) (a : Socket) :
    expand k code (.inl (proj k a)) = {Sum.inl a} := by
  simp [expand, Function.leftInverse_invFun (proj_inj (NeZero.pos k)) a]

private def Interface (m : Kind) (c : Socket → Fin k) :=
  spec m (bit (inputSig c 0)) (bit (inputSig c 1)) (bit (inputSig c 2)) (bit (inputSig c 3))

private def Piece (k : ℕ) (m : Kind) (S : Rows Conn) : Prop :=
  (∀ a : Socket, S.join.count (.inl a) = 1) ∧
  (∀ n : ℕ, S.join.count (.inr n) ≤ 2) ∧
  ∀ c : Socket → Fin k, Interface m c ↔ ∃ d : ℕ → Fin k, Cover S (Sum.elim c d)

private theorem expand_semantics [NeZero k] {code : I × ℕ → ℕ} (hin : Function.Injective code)
    {S : Rows (Label k (Inputs k) I)} {u v : Multiset (ℕ × I)}
    (hu : ((u + v).map Prod.snd).Nodup)
    (hs : S.join = (Touched k).map Sum.inl + (u + u + v).map Sum.inr) (c : Socket → Fin k) :
    (∃ g : I → Bag k, fits S (fill (inputSig c) g)) ↔
    ∃ d : ℕ → Fin k, Cover (S.map (fun s => s.bind (expand k code))) (Sum.elim c d) := by
  classical
  obtain ⟨w, hw⟩ := indexed hu
  have mem : ∀ a ∈ S.join, (∃ p, a = .inl (proj k p)) ∨ ∃ p ∈ u + v, a = .inr p := by
    rw [hs, touched_eq]
    intro a ha
    simp only [Multiset.mem_add, Multiset.mem_map, Finset.mem_val, Finset.mem_univ] at ha ⊢
    rcases ha with ⟨_, ⟨i, _, rfl⟩, rfl⟩ | ⟨p, hp, rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨p, by tauto, rfl⟩
  have sz : ∀ g : I → Bag k, ∀ a ∈ S.join,
      (expand k code a).card = (fill (inputSig c) g a).1 := by
    intro g a ha
    rcases mem a ha with ⟨p, rfl⟩ | ⟨p, _, rfl⟩
    · rw [expand_pin]; rfl
    · simp [expand, fill]
  have pre : ∀ (g : I → Bag k) (d : ℕ → Fin k) p,
      (expand k code (.inl (proj k p))).map (Sum.elim c d) =
        (fill (inputSig c) g (.inl (proj k p))).2.val := by
    rintro g d ⟨i, _ | _⟩ <;> rw [expand_pin, Multiset.map_singleton] <;> rfl
  constructor
  · rintro ⟨g, hg⟩
    choose f hf using fun i => colour_range (g i)
    let d := Function.extend code (fun p => f p.1 p.2) (fun _ => 0)
    refine ⟨d, (cover_expand (sz g) ?_).mpr hg⟩
    intro a ha
    rcases mem a ha with ⟨p, rfl⟩ | ⟨p, hp, rfl⟩
    · exact pre g d p
    · obtain ⟨s, hs, hm⟩ := Multiset.mem_join.mp ha
      have hc := (hg s hs).1 _ (Multiset.mem_map_of_mem (fill (inputSig c) g) hm)
      change (g p.2).card = p.1 at hc
      simp only [expand, Multiset.map_map, Function.comp_def, Sum.elim_inr, d, hin.extend_apply,
        fill, ← hc]
      exact hf p.2
  · rintro ⟨d, hd⟩
    let M := fun i => (Multiset.range (w i)).map (fun j => d (code (i, j)))
    let g := fun i => (M i).toFinset
    refine ⟨g, (cover_expand (sz g) ?_).mp hd⟩
    intro a ha
    rcases mem a ha with ⟨p, rfl⟩ | ⟨p, hp, rfl⟩
    · exact pre g d p
    · have hn := cover_nodup hd ha
      have hM : (expand k code (.inr p)).map (Sum.elim c d) = M p.2 := by
        simp [expand, M, hw p hp, Function.comp_def]
      rw [hM] at hn ⊢
      change M p.2 = (M p.2).toFinset.val
      rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hn]

private theorem join_expand (S : Rows A) (F : A → Multiset B) :
    (S.map fun s => s.bind F).join = S.join.bind F := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons r S ih => simp [ih]

private theorem split_nodup {code : I × ℕ → ℕ} (hin : Function.Injective code)
    {s : Multiset (ℕ × I)} (h : (s.map Prod.snd).Nodup) :
    (s.bind fun p => (Multiset.range p.1).map fun j => code (p.2, j)).Nodup := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.nodup_cons] at h
    rw [Multiset.cons_bind, Multiset.nodup_add]
    refine ⟨(Multiset.nodup_range _).map (fun i j h => (Prod.mk.inj (hin h)).2),
      ih h.2, Multiset.disjoint_left.mpr ?_⟩
    intro x hx hy
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨p, hp, hy⟩ := Multiset.mem_bind.mp hy
    obtain ⟨i, _, e⟩ := Multiset.mem_map.mp hy
    exact h.1 (Multiset.mem_map.mpr ⟨p, hp, (Prod.mk.inj (hin e)).1⟩)

private theorem exists_piece (hk : 3 ≤ k) (m : Kind) : ∃ S, Piece k m S := by
  classical
  let : NeZero k := ⟨by omega⟩
  obtain ⟨I, hI, S, u, v, hu, hs, he⟩ := cellGate hk m (fun t : Inputs k => t 0)
    (fun t => t 1) (fun t => t 2) (fun t => t 3)
  change S.join = (Touched k).map Sum.inl + (u + u + v).map Sum.inr at hs
  obtain ⟨code, hin⟩ := Countable.exists_injective_nat (I × ℕ)
  let M := fun p : ℕ × I => (Multiset.range p.1).map fun j => code (p.2, j)
  have hn : ((u + v).bind M).Nodup := split_nodup hin hu
  rw [Multiset.add_bind] at hn
  let S' : Rows Conn := S.map (fun s => s.bind (expand k code))
  have hj : S'.join = (Finset.univ : Finset Socket).val.map Sum.inl +
      (u.bind M + u.bind M + v.bind M).map Sum.inr := by
    unfold S'
    rw [join_expand, hs, touched_eq, Multiset.add_bind, Multiset.bind_map, Multiset.bind_map,
      Multiset.bind_map]
    simp only [expand_pin, Multiset.bind_singleton, Multiset.add_bind, Multiset.map_add,
      Multiset.map_bind, M, Multiset.map_map]
    rfl
  refine ⟨S', fun a => ?_, fun n => ?_, fun c => ?_⟩
  · rw [hj, Multiset.count_add, Multiset.count_map_eq_count' _ _ Sum.inl_injective,
      Multiset.count_eq_zero.mpr (show Sum.inl a ∉
        (u.bind M + u.bind M + v.bind M).map (Sum.inr : ℕ → Conn) by simp), add_zero]
    exact Multiset.count_eq_one_of_mem Finset.univ.nodup (by simp)
  · rw [hj, Multiset.count_add, Multiset.count_eq_zero.mpr (by simp), zero_add,
      Multiset.count_map_eq_count' _ _ Sum.inr_injective, Multiset.count_add, Multiset.count_add]
    have h := Multiset.nodup_iff_count_le_one.mp hn n
    rw [Multiset.count_add] at h
    omega
  · rw [← expand_semantics hin hu hs c, ← he]
    simp [Interface, inputSig, okSig, sig]

/-! ### A rectangular system of Boolean constraints -/

private abbrev Addr := Bool × ℕ × ℕ × ℕ
private abbrev Tile := Kind × Addr × Addr × Addr × Addr

private def socket (a : Tile) : Fin 4 → Addr := ![a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2]

private def sockets (a : Tile) := [a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2]
private def Accept (p : Addr → Prop) (a : Tile) := spec a.1 (p a.2.1) (p a.2.2.1)
  (p a.2.2.2.1) (p a.2.2.2.2)
private def Legal (L : List Tile) := (∀ a ∈ L, (sockets a).Nodup) ∧
  ∀ x, (L.flatMap sockets).count x ≤ 2

private abbrev Ed := List (ℕ × ℕ)
private def ends (es : Ed) := es.flatMap fun e => [e.1, e.2]
-- Horizontal and vertical wire addresses carry occurrence indices and a color index.
private def header (i : ℕ) : Tile :=
  ((false, true), (false, i, 0, 0), (false, i, 0, 1), (false, i, 0, 2), (false, i, 0, 3))
private def mode (es : Ed) (a b : ℕ) : Kind :=
  if a = b then (true, true) else if (a, b) ∈ es then (true, false) else (false, false)
private def crossing (m : Kind) (i j c : ℕ) : Tile :=
  (m, (false, i, j, c), (false, i, j+1, c), (true, j, i, c), (true, j, i+1, c))
private def network (es : Ed) : List Tile :=
  ((ends es).zipIdx.map fun a => header a.2) ++ (ends es).zipIdx.flatMap fun a =>
    (ends es).zipIdx.flatMap fun b => (List.range 3).map fun c =>
      crossing (mode es a.1 b.1) a.2 b.2 c

private def flag (es : Ed) (i j : ℕ) := mode es ((ends es).getD i 0) ((ends es).getD j 0)

private theorem memNetwork {es : Ed} {a : Tile} : a ∈ network es ↔
    (∃ i < (ends es).length, a = header i) ∨ (∃ i < (ends es).length,
      ∃ j < (ends es).length, ∃ c < 3, a = crossing (flag es i j) i j c) := by
  have hz : ∀ x : ℕ × ℕ, x ∈ (ends es).zipIdx ↔ x.2 < (ends es).length ∧
      x.1 = (ends es).getD x.2 0 := by
    rintro ⟨x, i⟩
    simp only [List.mem_iff_getElem, List.length_zipIdx, List.getElem_zipIdx,
      Prod.mk.injEq, Nat.zero_add]
    constructor
    · rintro ⟨j, hj, rfl, rfl⟩
      exact ⟨hj, (List.getD_eq_getElem _ _ hj).symm⟩
    · rintro ⟨hi, rfl⟩
      exact ⟨i, hi, (List.getD_eq_getElem _ _ hi).symm, rfl⟩
  simp only [network, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range, hz, flag]
  constructor
  · rintro (⟨x, hx, rfl⟩|⟨x, hx, y, hy, c, hc, rfl⟩)
    · exact Or.inl ⟨_, hx.1, rfl⟩
    · exact Or.inr ⟨_, hx.1, _, hy.1, _, hc, by rw [hx.2, hy.2]⟩
  · rintro (⟨i, hi, rfl⟩|⟨i, hi, j, hj, c, hc, rfl⟩)
    · exact Or.inl ⟨((ends es).getD i 0, i), ⟨hi, rfl⟩, rfl⟩
    · exact Or.inr ⟨((ends es).getD i 0, i), ⟨hi, rfl⟩,
        ((ends es).getD j 0, j), ⟨hj, rfl⟩, c, hc, rfl⟩

private theorem network_nodup (es : Ed) : ∀ a ∈ network es, (sockets a).Nodup := by
  intro a ha
  rcases memNetwork.mp ha with ⟨i, _, rfl⟩|⟨i, _, j, _, c, _, rfl⟩ <;>
    simp [sockets, header, crossing]

private theorem mem_ends {es : Ed} {x y : ℕ} (h : (x, y) ∈ es) : x ∈ ends es ∧ y ∈ ends es :=
  ⟨List.mem_flatMap.mpr ⟨_, h, by simp⟩, List.mem_flatMap.mpr ⟨_, h, by simp⟩⟩

private theorem network_iff {n : ℕ} {es : Ed}
    (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (∃ p, ∀ a ∈ network es, Accept p a) ↔
      ∃ f : ℕ → Fin 3, ∀ e ∈ es, f e.1 ≠ f e.2 := by
  let l := ends es
  constructor
  · rintro ⟨p, hp⟩
    let H := fun i j c => p (false, i, j, c)
    let V := fun j i c => p (true, j, i, c)
    have hc : ∀ i < l.length, ∀ j < l.length, ∀ c < 3,
        spec (flag es i j) (H i j c) (H i (j+1) c) (V j i c) (V j (i+1) c) :=
      fun i hi j hj c hc => hp _ (memNetwork.mpr (Or.inr ⟨i, hi, j, hj, c, hc, rfl⟩))
    have cross : ∀ i < l.length, ∀ j < l.length, ∀ c < 3,
        (H i j c ↔ H i (j+1) c) ∧ (V j i c ↔ V j (i+1) c) ∧
        (l.getD i 0 = l.getD j 0 → (H i j c ↔ V j i c)) ∧
        (l.getD i 0 ≠ l.getD j 0 → (l.getD i 0, l.getD j 0) ∈ es → ¬(H i j c ∧ V j i c)) := by
      intro i hi j hj c hc'
      have := hc i hi j hj c hc'
      simp only [flag, mode, spec, checkBits, l] at this ⊢
      split_ifs at this <;> grind
    have row : ∀ i < l.length, ∀ j ≤ l.length, ∀ c < 3, H i j c ↔ H i 0 c := by
      intro i hi j hj c h₃
      induction j with
      | zero => rfl
      | succ j ih => exact (cross i hi j hj c h₃).1.symm.trans (ih (by omega))
    have col : ∀ j < l.length, ∀ i ≤ l.length, ∀ c < 3, V j i c ↔ V j 0 c := by
      intro j hj i hi c h₃
      induction i with
      | zero => rfl
      | succ i ih => exact (cross i hi j hj c h₃).2.1.symm.trans (ih (by omega))
    have diag : ∀ i < l.length, ∀ c < 3, H i 0 c ↔ V i 0 c := by
      intro i hi c h₃
      exact (row i hi i hi.le c h₃).symm.trans (((cross i hi i hi c h₃).2.2.1 rfl).trans
        (col i hi i hi.le c h₃))
    have chooseIndex : ∀ x, ∃ i, x ∈ l → i < l.length ∧ l.getD i 0 = x := by
      intro x
      by_cases hx : x ∈ l
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
        exact ⟨i, fun _ => ⟨hi, List.getD_eq_getElem _ _ hi⟩⟩
      · exact ⟨0, by tauto⟩
    choose index hind using chooseIndex
    have nonempty : ∀ x, ∃ c : Fin 3, x ∈ l → H (index x) 0 c.val := by
      intro x
      by_cases hx : x ∈ l
      · have hh : H (index x) 0 0 ∨ H (index x) 0 1 ∨ H (index x) 0 2 :=
          hp _ (memNetwork.mpr (Or.inl ⟨_, (hind x hx).1, rfl⟩))
        rcases hh with h|h|h
        · exact ⟨0, fun _ => h⟩
        · exact ⟨1, fun _ => h⟩
        · exact ⟨2, fun _ => h⟩
      · exact ⟨0, by tauto⟩
    choose f hf using nonempty
    refine ⟨f, ?_⟩
    rintro ⟨x, y⟩ hxy he
    obtain ⟨hx, hy⟩ := mem_ends hxy
    obtain ⟨hi, ei⟩ := hind x hx
    obtain ⟨hj, ej⟩ := hind y hy
    have h₃ := (f x).isLt
    apply (cross _ hi _ hj _ h₃).2.2.2 (by rw [ei, ej]; exact (h _ hxy).2.2) (by rwa [ei, ej])
    refine ⟨(row _ hi _ hj.le _ h₃).mpr (hf _ hx),
      (col _ hj _ hi.le _ h₃).mpr ((diag _ hj _ h₃).mp ?_)⟩
    change f x = f y at he
    rw [he]; exact hf _ hy
  · rintro ⟨f, hf⟩
    refine ⟨fun x => (f (l.getD x.2.1 0)).val = x.2.2.2, fun a ha => ?_⟩
    rcases memNetwork.mp ha with ⟨i, _, rfl⟩ | ⟨i, _, j, _, c, _, rfl⟩
    · change (f (l.getD i 0)).val = 0 ∨ (f (l.getD i 0)).val = 1 ∨ (f (l.getD i 0)).val = 2
      omega
    · dsimp only [Accept, crossing, flag, mode, l]
      split_ifs with he hed
      · rw [he]; simp [spec, checkBits]
      · refine ⟨Iff.rfl, Iff.rfl, ?_⟩
        exact fun hh => hf _ hed (Fin.ext (hh.1.trans hh.2.symm))
      · exact ⟨Iff.rfl, Iff.rfl⟩

private def group (d : Bool) (a : Tile) : List Addr :=
  if !a.1.1 && a.1.2 then if d then sockets a else []
  else if d then [a.2.2.1, a.2.2.2.2] else [a.2.1, a.2.2.2.1]

private theorem count_group (x : Addr) (L : List Tile) :
    (L.flatMap sockets).count x = (L.flatMap (group false)).count x +
      (L.flatMap (group true)).count x := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.count_append, ih]
    have he : (sockets a).count x = (group false a).count x + (group true a).count x := by
      by_cases hh : (!a.1.1 && a.1.2) = true <;>
        simp only [group, hh, Bool.false_eq_true, ↓reduceIte, sockets, List.count_cons,
          List.count_nil] <;> omega
    omega

private theorem flat_zip {l : List A} {f : A × ℕ → List B}
    (h : ∀ a, (f a).Nodup) (hd : ∀ a b x, x ∈ f a → x ∈ f b → a.2 = b.2) :
    (l.zipIdx.flatMap f).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun a _ => h a, ?_⟩
  have hh : (l.zipIdx.map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd, ← List.range_eq_range']
    exact List.nodup_range
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hh
  exact hh.imp (fun {a b} he => List.disjoint_left.mpr fun {x} ha hb => he (hd a b x ha hb))

private theorem groups (d : Bool) (es : Ed) : ((network es).flatMap (group d)).Nodup := by
  let e := if d then 1 else 0
  let V := fun (x y : ℕ × ℕ) (c : ℕ) => [(false, x.2, y.2+e, c), (true, y.2, x.2+e, c)]
  let W := fun i : ℕ × ℕ => if d then sockets (header i.2) else []
  have hg : ∀ a b : ℕ × ℕ, ∀ c, group d (crossing (mode es a.1 b.1) a.2 b.2 c) = V a b c := by
    intro a b c
    cases d <;> unfold mode <;> split_ifs <;> rfl
  have hh : ∀ a : ℕ × ℕ, group d (header a.2) = W a := by intro a; cases d <;> rfl
  rw [network, List.flatMap_append, List.flatMap_map, List.flatMap_assoc]
  simp only [List.flatMap_assoc, List.flatMap_map, hg, hh]
  have coords : ∀ a b c x, x ∈ V a b c →
      (if x.1 then x.2.2.1 - e else x.2.1) = a.2 ∧
      (if x.1 then x.2.1 else x.2.2.1 - e) = b.2 ∧ x.2.2.2 = c ∧
      (x.1 = false → e ≤ x.2.2.1) := by
    intro a b c x h
    simp only [V, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl|rfl <;> simp
  have coordW : ∀ a x, x ∈ W a → x.2.1 = a.2 ∧ x.1 = false ∧ x.2.2.1 = 0 ∧ e = 1 := by
    intro a x h
    cases d <;> simp only [W, Bool.false_eq_true, ↓reduceIte, sockets, header,
      List.mem_nil_iff, List.mem_cons, or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩
  apply List.nodup_append'.mpr
  refine ⟨flat_zip ?_ ?_, flat_zip ?_ ?_, ?_⟩
  · intro a
    cases d <;> simp [W, header, sockets]
  · intro a b x ha hb
    exact (coordW a x ha).1.symm.trans (coordW b x hb).1
  · intro a
    refine flat_zip (fun b => ?_) ?_
    · apply List.nodup_flatMap.mpr
      refine ⟨fun c _ => by simp [V], (List.nodup_range (n := 3)).imp ?_⟩
      intro c c' hne
      apply List.disjoint_left.mpr
      intro x hx hx'
      exact hne ((coords _ _ _ x hx).2.2.1.symm.trans (coords _ _ _ x hx').2.2.1)
    · intro b b' x hx hx'
      obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp hx
      obtain ⟨c', _, hc'⟩ := List.mem_flatMap.mp hx'
      exact (coords _ _ _ x hc).2.1.symm.trans (coords _ _ _ x hc').2.1
  · intro a a' x hx hx'
    obtain ⟨b, _, h⟩ := List.mem_flatMap.mp hx
    obtain ⟨b', _, h'⟩ := List.mem_flatMap.mp hx'
    obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp h
    obtain ⟨c', _, hc'⟩ := List.mem_flatMap.mp h'
    exact (coords _ _ _ x hc).1.symm.trans (coords _ _ _ x hc').1
  · apply List.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hx
    obtain ⟨_, h₁, h₂, h₃⟩ := coordW _ _ ha
    obtain ⟨a', _, h⟩ := List.mem_flatMap.mp hx'
    obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp h
    obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp hb
    have := (coords _ _ _ _ hc).2.2.2 h₁
    omega

private theorem legal_network (es : Ed) : Legal (network es) := by
  refine ⟨network_nodup es, fun x => ?_⟩
  rw [count_group]
  have h₀ := List.nodup_iff_count_le_one.mp (groups false es) x
  have h₁ := List.nodup_iff_count_le_one.mp (groups true es) x
  omega

/-! ### Assembling the rows of the tiles -/

private abbrev Mark := Bool × Addr × Bool × ℕ × ℕ
private abbrev Kit := Kind → Rows Conn
private def extKey (a : Addr) (s : Bool) : Mark := (false, a, s, 0, 0)
private def intKey (i j : ℕ) : Mark := (true, (false, 0, 0, 0), false, i, j)

private def labelAt (a : Tile × ℕ) : Conn → Mark
  | .inl p => extKey (socket a.1 p.1) p.2
  | .inr j => intKey a.2 j

private noncomputable def emit (S : Rows Conn) (a : Tile × ℕ) :=
  S.toList.map fun r => r.toList.map (labelAt a)

private noncomputable def lay (T : Kit) (L : List Tile) : List (List Mark) :=
  L.zipIdx.flatMap (fun a => emit (T a.1.1) a)

private def Runs (k : ℕ) (L : List (List Mark)) : Prop :=
  ∃ c : Mark → Fin k, ∀ r ∈ L, Multiset.ofList (r.map c) = Finset.univ.val

private def SafeRows (k : ℕ) (L : List (List Mark)) : Prop :=
  (∀ r ∈ L, r.length = k ∧ r.Nodup) ∧ (∀ j, L.flatten.count j ≤ 2)

private theorem emit_iff {T : Kit} (a : Tile × ℕ)
    (c : Mark → Fin k) :
    (∀ r ∈ emit (T a.1.1) a, Multiset.ofList (r.map c) = Finset.univ.val) ↔
    Cover (T a.1.1) (Sum.elim (fun p : Socket => c (extKey (socket a.1 p.1) p.2))
      (fun j => c (intKey a.2 j))) := by
  have e : c ∘ labelAt a = Sum.elim (fun p : Socket => c (extKey (socket a.1 p.1) p.2))
      (fun j => c (intKey a.2 j)) := by funext p; cases p <;> rfl
  simp only [emit, Cover, List.forall_mem_map, List.map_map, e, Multiset.mem_toList]
  refine forall_congr' fun r => forall_congr' fun _ => ?_
  change (Multiset.ofList r.toList).map _ = _ ↔ _
  rw [Multiset.coe_toList]

private theorem legal_label {a : Tile × ℕ} (ha : (sockets a.1).Nodup) :
    Function.Injective (labelAt a) := by
  have hs : Function.Injective (socket a.1) := by
    intro i j hij
    simp only [sockets, List.nodup_cons, List.mem_cons, not_or] at ha
    fin_cases i <;> fin_cases j <;> simp [socket] at hij ⊢ <;> grind
  rintro (⟨i, b⟩|i) (⟨j, c⟩|j) he <;> simp [labelAt, extKey, intKey, hs.eq_iff] at he ⊢ <;> tauto

private theorem piece_rows {m S} (hk : 3 ≤ k) (h : Piece k m S) :
    ∀ r ∈ S, Multiset.card r = k ∧ r.Nodup := by
  let x : Fin k := ⟨0, by omega⟩
  let y : Fin k := ⟨1, by omega⟩
  let c := fun p : Socket => if !m.1 && m.2 && p.2 then x else y
  have h' : Interface m c := by
    rcases m with ⟨_ | _, _ | _⟩ <;> simp [Interface, spec, checkBits, c, bit, inputSig, sig, x, y]
  obtain ⟨d, hd⟩ := (h.2.2 c).mp h'
  intro r hr
  have he := hd r hr
  exact ⟨by simpa using congrArg Multiset.card he,
    Multiset.Nodup.of_map (Sum.elim c d) (by rw [he]; exact Finset.univ.nodup)⟩

private theorem lay_shape {T : Kit} (hk : 3 ≤ k) (hT : ∀ m, Piece k m (T m)) {L : List Tile}
    (hL : Legal L) : ∀ r ∈ lay T L, r.length = k ∧ r.Nodup := by
  intro r hr
  obtain ⟨a, ha, hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
  have ha' : a.1 ∈ L := by
    simpa using List.mem_map_of_mem (f := Prod.fst) ha
  have hrow := piece_rows hk (hT a.1.1) s (Multiset.mem_toList.mp hs)
  exact ⟨by simpa using hrow.1,
    (show s.toList.Nodup by rw [← Multiset.coe_nodup, Multiset.coe_toList]; exact hrow.2).map
      (legal_label (hL.1 _ ha'))⟩

private theorem lay_iff {T : Kit} (hk : 3 ≤ k) (hT : ∀ m, Piece k m (T m)) (L : List Tile) :
    Runs k (lay T L) ↔ ∃ p, ∀ a ∈ L, Accept p a := by
  classical
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun i => c (extKey i true) ≠ c (extKey i false), fun a ha => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    have hi' : (L[i], i) ∈ L.zipIdx := by
      exact List.mem_iff_getElem.mpr ⟨i, by simp [hi], by simp⟩
    have hcov := (emit_iff (T := T) (L[i], i) c).mp fun r hr => hc r
      (List.mem_flatMap.mpr ⟨_, hi', hr⟩)
    have h := ((hT L[i].1).2.2 _).mpr ⟨_, hcov⟩
    simpa [Accept, Interface, bit, inputSig, sig, socket] using h
  · rintro ⟨p, hp⟩
    let x : Fin k := ⟨0, by omega⟩
    let y : Fin k := ⟨1, by omega⟩
    let C := fun (i : Addr) (b : Bool) => if p i ∧ b then x else y
    have hc : ∀ i, C i true ≠ C i false ↔ p i := by
      intro i; by_cases hi : p i <;> simp [C, hi, x, y]
    have hw : ∀ a ∈ L, ∃ d : ℕ → Fin k, Cover (T a.1)
        (Sum.elim (fun s : Socket => C (socket a s.1) s.2) d) := by
      intro a ha
      apply ((hT a.1).2.2 _).mp
      simpa [Interface, inputSig, bit, sig, socket, hc, Accept] using hp a ha
    let : Nonempty (Fin k) := ⟨x⟩
    choose! d hd using hw
    let c := fun j : Mark => if j.1 then d (L.getD j.2.2.2.1 default) j.2.2.2.2
      else C j.2.1 j.2.2.1
    refine ⟨c, fun r hr => ?_⟩
    obtain ⟨a, ha, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    rw [List.length_zipIdx] at hi
    simp only [List.getElem_zipIdx, Nat.zero_add] at hr
    apply (emit_iff (T := T) (L[i], i) c).mpr _ r hr
    simpa only [c, intKey, extKey, ↓reduceIte, Bool.false_eq_true, List.getD_eq_getElem _ _ hi]
      using hd L[i] (List.getElem_mem hi)

private theorem emit_flatten (S : Rows Conn) (a : Tile × ℕ) :
    Multiset.ofList (emit S a).flatten = S.join.map (labelAt a) := by
  unfold emit
  rw [Multiset.map_join]
  rw [← Multiset.coe_join]
  congr 1
  rw [← Multiset.coe_toList S]
  simp only [Multiset.coe_toList]
  have he : ∀ l : List (Multiset Conn),
      Multiset.ofList ((l.map fun r => r.toList.map (labelAt a)).map Multiset.ofList) =
        (Multiset.ofList l).map (Multiset.map (labelAt a)) := by
    intro l
    induction l with
    | nil => simp
    | cons r l ih =>
      have hh : Multiset.ofList (r.toList.map (labelAt a)) = r.map (labelAt a) := by
        change (Multiset.ofList r.toList).map _ = _
        rw [Multiset.coe_toList]
      simp only [List.map_cons, ← Multiset.cons_coe, Multiset.map_cons, hh, ih]
  simpa using he S.toList

private theorem emit_ext {T : Kit} (hT : ∀ m, Piece k m (T m)) {a : Tile × ℕ}
    (ha : (sockets a.1).Nodup) {m : Mark} (hm : m.1 = false) :
    (emit (T a.1.1) a).flatten.count m ≤ (sockets a.1).count m.2.1 := by
  rw [← Multiset.coe_count, emit_flatten]
  by_cases h : m ∈ (T a.1.1).join.map (labelAt a)
  · obtain ⟨⟨⟨i, b⟩⟩|j, h, rfl⟩ := Multiset.mem_map.mp h
    · rw [Multiset.count_map_eq_count' _ _ (legal_label ha), (hT _).1]
      apply List.count_pos_iff.mpr
      fin_cases i <;> simp [labelAt, extKey, sockets, socket]
    · cases hm
  · rw [Multiset.count_eq_zero.mpr h]; omega

private theorem emit_int {T : Kit} (hT : ∀ m, Piece k m (T m)) {a : Tile × ℕ}
    (ha : (sockets a.1).Nodup) {m : Mark} (hm : m.1 = true) :
    (emit (T a.1.1) a).flatten.count m ≤ 2 * ([a.2].count m.2.2.2.1) := by
  rw [← Multiset.coe_count, emit_flatten]
  by_cases h : m ∈ (T a.1.1).join.map (labelAt a)
  · obtain ⟨p|j, h, rfl⟩ := Multiset.mem_map.mp h
    · cases hm
    · rw [Multiset.count_map_eq_count' _ _ (legal_label ha)]
      simpa [labelAt, intKey] using (hT a.1.1).2.1 j
  · rw [Multiset.count_eq_zero.mpr h]; omega

private theorem lay_count {T : Kit} (hT : ∀ m, Piece k m (T m)) {L : List Tile}
    (hL : Legal L) (m : Mark) : (lay T L).flatten.count m ≤ 2 := by
  let f := fun a : Tile × ℕ => emit (T a.1.1) a
  have aux : ∀ l : List (Tile × ℕ), (∀ a ∈ l, (sockets a.1).Nodup) →
      (l.flatMap f).flatten.count m ≤ if m.1 then 2 * ((l.map Prod.snd).count m.2.2.2.1)
        else ((l.map Prod.fst).flatMap sockets).count m.2.1 := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro hl
      rw [List.flatMap_cons, List.flatten_append, List.count_append, List.map_cons,
        List.map_cons, List.flatMap_cons, List.count_append]
      have hh := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      cases hm : m.1
      · have he := emit_ext hT (hl a (by simp)) hm
        simpa only [hm, Bool.false_eq_true, ↓reduceIte] using Nat.add_le_add he hh
      · have he := emit_int hT (hl a (by simp)) hm
        have h := Nat.add_le_add he hh
        rw [← List.singleton_append, List.count_append, Nat.mul_add]
        simpa only [hm, ↓reduceIte] using h
  have hn : ∀ a ∈ L.zipIdx, (sockets a.1).Nodup := by
    intro a ha
    exact hL.1 _ (by simpa using List.mem_map_of_mem (f := Prod.fst) ha)
  refine (aux L.zipIdx hn).trans ?_
  rw [List.zipIdx_map_fst, List.zipIdx_map_snd, ← List.range_eq_range']
  split
  · have := List.nodup_iff_count_le_one.mp (List.nodup_range (n := L.length)) m.2.2.2.1
    omega
  · exact hL.2 _

/-! ### Computing the row system -/

section
variable [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding X]

private def Test (A : Type) [BitstringEncoding A] [DecidableEq A] :=
  PolyRaw (fun p : A × A => decide (p.1 = p.2))

private theorem Test.prod [DecidableEq A] [DecidableEq B] (h : Test A) (g : Test B) :
    Test (A × B) := by
  have ha : PolyRaw (fun p : (A × B) × (A × B) => decide (p.1.1 = p.2.1)) :=
    PolyRaw.comp ((PolyRaw.fst.comp PolyRaw.fst).pair (PolyRaw.snd.comp PolyRaw.fst)) h
  have hb : PolyRaw (fun p : (A × B) × (A × B) => decide (p.1.2 = p.2.2)) :=
    PolyRaw.comp ((PolyRaw.fst.comp PolyRaw.snd).pair (PolyRaw.snd.comp PolyRaw.snd)) g
  exact (PolyRaw.boolOp (· && ·) ha hb).congr fun p => by simp [Prod.ext_iff]

private theorem Test.apply [DecidableEq A] (h : Test A) {f g : X → A} (hf : PolyRaw f)
    (hg : PolyRaw g) : PolyRaw (fun x => decide (f x = g x)) := PolyRaw.comp (hf.pair hg) h

private theorem testBool : Test Bool := PolyRaw.boolOp (fun a b => decide (a = b))
  PolyRaw.fst PolyRaw.snd
private theorem testNat : Test ℕ := PolyRaw.natEq
private theorem testMark : Test Mark := testBool.prod
  ((testBool.prod (testNat.prod (testNat.prod testNat))).prod
    (testBool.prod (testNat.prod testNat)))

private theorem prIf {p : X → Prop} [DecidablePred p] {f g : X → A}
    (hp : PolyRaw (fun t => decide (p t))) (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun t => if p t then f t else g t) := by
  exact (PolyRaw.ite hp hf hg).congr fun t => by simp

private theorem prFilter {f : X → List A} {p : X → A → Bool} (hf : PolyRaw f)
    (hp : PolyRaw (fun t : X × A => p t.1 t.2)) :
    PolyRaw (fun x => (f x).filter (p x)) := by
  have h := PolyRaw.listFlatMap (f := fun t a => if p t a then [a] else []) hf
    (PolyRaw.ite hp (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil)
  refine h.congr fun x => ?_
  induction f x with
  | nil => simp
  | cons a l ih => cases h : p x a <;> simp [h, ih]

private theorem prCount [DecidableEq A] (h : Test A) {f : X → List A} {g : X → A}
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw (fun t => (f t).count (g t)) := by
  have ha := prFilter (p := fun x a => decide (a = g x)) hf
    (h.apply PolyRaw.snd (PolyRaw.fst.comp hg))
  refine (ha.comp PolyRaw.length).congr fun t => ?_
  induction f t with
  | nil => simp
  | cons a l ih => by_cases h : a = g t <;> simp [h, ih]

private theorem prMember [DecidableEq A] (h : Test A) {f : X → List A} {g : X → A}
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw (fun t => decide (g t ∈ f t)) := by
  refine (PolyRaw.comp ((PolyRaw.const 0).pair (prCount h hf hg)) PolyRaw.natLt).congr fun t => ?_
  simp [List.count_pos_iff]

private theorem prFixed {D : Type} (l : List D) {f : X → D → A}
    (h : ∀ i, PolyRaw (fun t => f t i)) : PolyRaw (fun t => l.map (f t)) := by
  induction l with
  | nil => exact PolyRaw.nil
  | cons i l ih => exact PolyRaw.cons (h i) ih

end

private theorem prNetwork : PolyRaw network := by
  have hl : PolyRaw ends := PolyRaw.listFlatMap (h := id) (f := fun (_ : Ed) e => [e.1, e.2])
    PolyRaw.id (PolyRaw.cons (PolyRaw.snd.comp PolyRaw.fst)
      (PolyRaw.singleton (PolyRaw.snd.comp PolyRaw.snd)))
  have hh : PolyRaw (fun p : Ed × (ℕ × ℕ) => header p.2.2) := by
    have hi : PolyRaw (fun p : Ed × (ℕ × ℕ) => p.2.2) := PolyRaw.snd.comp PolyRaw.snd
    have hd : ∀ i : ℕ, PolyRaw (fun p : Ed × (ℕ × ℕ) => ((false, p.2.2, 0, i) : Addr)) :=
      fun i => PolyRaw.pair (PolyRaw.const _) (hi.pair (PolyRaw.const _))
    exact PolyRaw.pair (PolyRaw.const _) ((hd 0).pair ((hd 1).pair ((hd 2).pair (hd 3))))
  let R := (Ed × (ℕ × ℕ)) × (ℕ × ℕ)
  have he : PolyRaw (fun p : R => p.1.1) := PolyRaw.fst.comp PolyRaw.fst
  have ha : PolyRaw (fun p : R => p.1.2) := PolyRaw.fst.comp PolyRaw.snd
  have hb : PolyRaw (fun p : R => p.2) := PolyRaw.snd
  have hm : PolyRaw (fun p : R => mode p.1.1 p.1.2.1 p.2.1) := by
    unfold mode
    exact prIf (testNat.apply (ha.comp PolyRaw.fst) (hb.comp PolyRaw.fst)) (PolyRaw.const _)
      (prIf (prMember (testNat.prod testNat) he ((ha.comp PolyRaw.fst).pair (hb.comp PolyRaw.fst)))
        (PolyRaw.const _) (PolyRaw.const _))
  have hc : PolyRaw (fun p : R => (List.range 3).map fun c =>
      crossing (mode p.1.1 p.1.2.1 p.2.1) p.1.2.2 p.2.2 c) := by
    apply prFixed (List.range 3) (f := fun (p : R) c =>
      crossing (mode p.1.1 p.1.2.1 p.2.1) p.1.2.2 p.2.2 c)
    intro c
    have hi := ha.comp PolyRaw.snd
    have hj := hb.comp PolyRaw.snd
    have hw : ∀ (d : Bool) {f g : R → ℕ}, PolyRaw f → PolyRaw g →
        PolyRaw (fun p : R => (d, f p, g p, c)) := fun d _ _ hu hv =>
      PolyRaw.pair (PolyRaw.const d) (hu.pair (hv.pair (PolyRaw.const c)))
    exact hm.pair ((hw false hi hj).pair ((hw false hi (hj.comp PolyRaw.succ)).pair
      ((hw true hj hi).pair (hw true hj (hi.comp PolyRaw.succ)))))
  exact PolyRaw.append (PolyRaw.listMapIdx (f := fun _ a => header a.2) hl hh)
    (PolyRaw.listFlatMapIdx (f := fun es a => (ends es).zipIdx.flatMap fun b =>
      (List.range 3).map fun c => crossing (mode es a.1 b.1) a.2 b.2 c) hl
      (PolyRaw.listFlatMapIdx (f := fun (p : Ed × (ℕ × ℕ)) (b : ℕ × ℕ) =>
        (List.range 3).map fun c =>
        crossing (mode p.1 p.2.1 b.1) p.2.2 b.2 c) (PolyRaw.fst.comp hl) hc))

private theorem prLabel (a : Conn) : PolyRaw (fun p : Tile × ℕ => labelAt p a) := by
  rcases a with ⟨i, b⟩ | j
  · have hs : PolyRaw (fun p : Tile × ℕ => socket p.1 i) := by
      have ha : PolyRaw (fun p : Tile × ℕ => p.1.2) := PolyRaw.fst.comp PolyRaw.snd
      fin_cases i
      · exact ha.comp PolyRaw.fst
      · exact (ha.comp PolyRaw.snd).comp PolyRaw.fst
      · exact ((ha.comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.fst
      · exact ((ha.comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.snd
    exact PolyRaw.pair (PolyRaw.const false) (hs.pair (PolyRaw.const (b, 0, 0)))
  · exact PolyRaw.pair (PolyRaw.const true) (PolyRaw.pair (PolyRaw.const _)
      (PolyRaw.pair (PolyRaw.const false) (PolyRaw.snd.pair (PolyRaw.const j))))

private theorem prLay (T : Kit) : PolyRaw (lay T) := by
  have part : ∀ m, PolyRaw (emit (T m)) := by
    intro m
    exact prFixed (T m).toList (f := fun p (r : Multiset Conn) => r.toList.map (labelAt p))
      fun r => prFixed r.toList (f := labelAt) prLabel
  have he : PolyRaw (fun p : Tile × ℕ => emit (T p.1.1) p) := by
    have hm : PolyRaw (fun p : Tile × ℕ => p.1.1) := PolyRaw.fst.comp PolyRaw.fst
    have app := fun b => PolyRaw.ite (hm.comp PolyRaw.snd) (part (b, true)) (part (b, false))
    refine (PolyRaw.ite (hm.comp PolyRaw.fst) (app true) (app false)).congr ?_
    rintro ⟨⟨⟨_ | _, _ | _⟩, a⟩, n⟩ <;> rfl
  exact PolyRaw.listFlatMapIdx (h := id) (f := fun _ p => emit (T p.1.1) p) PolyRaw.id
    (PolyRaw.snd.comp he)

/-! ### Doubling to pair all free ends -/

private abbrev Tag := Bool × Mark
private abbrev Table := List (List Tag)
private def Ready (k : ℕ) (D : Table) : Prop :=
  (∀ r ∈ D, r.length = k ∧ r.Nodup) ∧ ∀ x ∈ D.flatten, D.flatten.count x = 2

private def paintable (k : ℕ) (D : Table) : Prop :=
  ∃ f : Tag → Fin k, ∀ r ∈ D, (r.map f).Nodup

-- A name used once is shared across the two copies; a name used twice stays local.
private def second (L : List (List Mark)) (i : Mark) : Tag := (decide (L.flatten.count i = 2), i)
private def doubled (L : List (List Mark)) : Table :=
  L.map (List.map (Prod.mk false)) ++ L.map (List.map (second L))

private theorem double_ready {L : List (List Mark)} (h : SafeRows k L) : Ready k (doubled L) := by
  have h₀ : Function.Injective (Prod.mk false : Mark → Tag) := fun _ _ he => (Prod.mk.inj he).2
  have h₁ : Function.Injective (second L) := fun _ _ he => (Prod.mk.inj he).2
  constructor
  · intro r hr
    rcases List.mem_append.mp hr with hr|hr <;> obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    · exact ⟨by simp [(h.1 _ hs).1], (h.1 _ hs).2.map h₀⟩
    · exact ⟨by simp [(h.1 _ hs).1], (h.1 _ hs).2.map h₁⟩
  · have flat : (doubled L).flatten =
        L.flatten.map (Prod.mk false) ++ L.flatten.map (second L) := by
      simp only [doubled, List.flatten_append, List.map_flatten]
    rw [flat]
    rintro ⟨b, x⟩ hx
    have aux : ∀ (f : Mark → Tag), (∀ j, (f j).2 = j) → Function.Injective f →
        (L.flatten.map f).count (b, x) = if (f x).1 = b then L.flatten.count x else 0 := by
      intro f he hi
      split
      · rename_i hb
        rw [← show f x = (b, x) from Prod.ext hb (he x), List.count_map_of_injective _ _ hi]
      · rename_i hb
        apply List.count_eq_zero_of_not_mem
        intro hm
        obtain ⟨j, _, hj⟩ := List.mem_map.mp hm
        have hj' : j = x := (he j).symm.trans (congrArg Prod.snd hj)
        subst j; exact hb (congrArg Prod.fst hj)
    have hz := h.2 x
    rw [List.count_append, aux _ (fun _ => rfl) h₀, aux _ (fun _ => rfl) h₁]
    have hpos := List.count_pos_iff.mpr hx
    rw [List.count_append, aux _ (fun _ => rfl) h₀, aux _ (fun _ => rfl) h₁] at hpos
    have hh : L.flatten.count x = 0 ∨ L.flatten.count x = 1 ∨ L.flatten.count x = 2 := by omega
    cases b <;> rcases hh with hh | hh | hh <;> simp only [second, hh] at hpos ⊢ <;>
      revert hpos <;> decide

private theorem double_iff {L : List (List Mark)} (h : SafeRows k L) :
    paintable k (doubled L) ↔ Runs k L := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c ∘ Prod.mk false, fun r hr => ?_⟩
    have hd := hc _ (List.mem_append.mpr (Or.inl (List.mem_map_of_mem (f := List.map
      (Prod.mk false)) hr)))
    rw [List.map_map] at hd
    apply Multiset.eq_of_le_of_card_le
    · exact Multiset.le_iff_count.mpr fun i => by
        rw [Multiset.count_eq_one_of_mem Finset.univ.nodup (by simp)]
        exact Multiset.nodup_iff_count_le_one.mp (Multiset.coe_nodup.mpr hd) _
    · simp [(h.1 _ hr).1]
  · rintro ⟨c, hc⟩
    refine ⟨fun i => c i.2, fun r hr => ?_⟩
    rcases List.mem_append.mp hr with hr|hr <;> obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr <;>
      rw [List.map_map, ← Multiset.coe_nodup] <;>
      change (Multiset.ofList (s.map c)).Nodup <;> rw [hc _ hs] <;> exact Finset.univ.nodup

private theorem prDouble : PolyRaw doubled := by
  have aux : ∀ f : List (List Mark) → Mark → Tag,
      PolyRaw (fun p : List (List Mark) × Mark => f p.1 p.2) →
      PolyRaw (fun L : List (List Mark) => L.map (List.map (f L))) := by
    intro f hf
    exact PolyRaw.listMap (h := id)
      (f := fun (L : List (List Mark)) (r : List Mark) => r.map (f L)) PolyRaw.id
      (PolyRaw.listMap (h := Prod.snd) (f := fun (p : List (List Mark) × List Mark) a => f p.1 a)
        PolyRaw.snd (PolyRaw.comp ((PolyRaw.fst.comp PolyRaw.fst).pair PolyRaw.snd) hf))
  exact PolyRaw.append (aux (fun _ => Prod.mk false) ((PolyRaw.const _).pair PolyRaw.snd))
    (aux second ((testNat.apply (prCount testMark (PolyRaw.fst.comp PolyRaw.flatten) PolyRaw.snd)
      (PolyRaw.const 2)).pair PolyRaw.snd))

/-! ### One edge per name -/

private abbrev Row := List Tag × ℕ
private abbrev Arc := Tag × ℕ × ℕ
private def rowAt (D : Table) (i : ℕ) := D.getD i []
private def visits (D : Table) (x : Tag) :=
  (D.zipIdx.filter (fun a => decide (x ∈ a.1))).map Prod.snd

private theorem visits_iff {D : Table} {i : ℕ} {x : Tag} :
    i ∈ visits D x ↔ i < D.length ∧ x ∈ rowAt D i := by
  simp only [visits, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨a, ⟨ha, hx⟩, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
    rw [List.length_zipIdx] at hj
    simpa only [List.getElem_zipIdx, Nat.zero_add, rowAt, List.getD_eq_getElem _ _ hj]
      using And.intro hj hx
  · rintro ⟨hi, hx⟩
    rw [rowAt, List.getD_eq_getElem _ _ hi] at hx
    exact ⟨(D[i], i), ⟨List.mem_iff_getElem.mpr ⟨i, by simp [hi], by simp⟩, hx⟩, rfl⟩

private theorem two_visits {D : Table} (h : Ready k D) {x : Tag} (hx : x ∈ D.flatten) :
    ∃ i j, i ≠ j ∧ ∀ t, (t < D.length ∧ x ∈ rowAt D t) ↔ t = i ∨ t = j := by
  have hnd : (D.zipIdx.map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd, ← List.range_eq_range']
    exact List.nodup_range
  have hn : (visits D x).Nodup := hnd.sublist (List.filter_sublist.map Prod.snd)
  have hc : ∀ L : List Row, (∀ a ∈ L, a.1.Nodup) →
      (L.filter (fun a => decide (x ∈ a.1))).length = (L.map Prod.fst).flatten.count x := by
    intro L
    induction L with
    | nil => simp
    | cons a l ih =>
      intro ha
      have hi := ih (fun a hm => ha _ (List.mem_cons_of_mem _ hm))
      by_cases hxa : x ∈ a.1
      · have h₁ := List.nodup_iff_count_eq_one.mp (ha a (by simp)) x hxa
        simp [hxa, hi, h₁, Nat.add_comm]
      · simp [hxa, hi, List.count_eq_zero_of_not_mem hxa]
  have hl : (visits D x).length = 2 := by
    rw [visits, List.length_map, hc, List.zipIdx_map_fst]
    · exact h.2 _ hx
    · intro a ha
      exact (h.1 a.1 (by simpa using List.mem_map_of_mem (f := Prod.fst) ha)).2
  obtain ⟨i, j, hij⟩ := List.length_eq_two.mp hl
  rw [hij] at hn
  exact ⟨i, j, by simpa using hn, fun t => by rw [← visits_iff, hij]; simp⟩

-- The names common to two different rows index the parallel edges between them.
private def between (a b : Row) : List Arc := if a.2 < b.2 then
    (a.1.filter (fun x => decide (x ∈ b.1))).map fun x => (x, a.2, b.2) else []
private def arcs (D : Table) := D.zipIdx.flatMap fun a => D.zipIdx.flatMap (between a)
private def closeRows (D : Table) : ℕ × Ed := (D.length, (arcs D).map Prod.snd)

private theorem between_mem {a b : Row} {e : Arc} : e ∈ between a b ↔
    a.2 < b.2 ∧ e.1 ∈ a.1 ∧ e.1 ∈ b.1 ∧ e.2.1 = a.2 ∧ e.2.2 = b.2 := by
  obtain ⟨x, i, j⟩ := e
  unfold between
  split
  · rename_i hab
    rw [List.mem_map]
    constructor
    · rintro ⟨t, ht, he⟩
      obtain ⟨rfl, rfl, rfl⟩ :=
        (show t = x ∧ a.2 = i ∧ b.2 = j by simpa only [Prod.mk.injEq] using he)
      have hm := List.mem_filter.mp ht
      exact ⟨hab, hm.1, of_decide_eq_true hm.2, rfl, rfl⟩
    · rintro ⟨_, hx, hy, rfl, rfl⟩
      exact ⟨x, List.mem_filter.mpr ⟨hx, decide_eq_true hy⟩, rfl⟩
  · simp_all

private theorem zipRow (D : Table) (a : Row) : a ∈ D.zipIdx ↔
    a.2 < D.length ∧ a.1 = rowAt D a.2 := by
  constructor
  · intro ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    rw [List.length_zipIdx] at hi
    simp [List.getElem_zipIdx, hi, rowAt]
  · obtain ⟨r, i⟩ := a
    rintro ⟨hi, he⟩
    exact List.mem_iff_getElem.mpr ⟨i, by simpa using hi, by
      simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq]
      exact ⟨(List.getD_eq_getElem _ _ hi).symm.trans he.symm, trivial⟩⟩

private theorem memArcs {D : Table} {e : Arc} : e ∈ arcs D ↔
    e.2.1 < e.2.2 ∧ (e.2.1 < D.length ∧ e.1 ∈ rowAt D e.2.1) ∧
      (e.2.2 < D.length ∧ e.1 ∈ rowAt D e.2.2) := by
  rw [arcs, List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨b, hb, h⟩ := List.mem_flatMap.mp h
    obtain ⟨hab, hx, hy, he, hf⟩ := between_mem.mp h
    rw [he, hf, ← (zipRow D a |>.mp ha).2, ← (zipRow D b |>.mp hb).2]
    exact ⟨hab, ⟨((zipRow _ _).mp ha).1, hx⟩, ((zipRow _ _).mp hb).1, hy⟩
  · rintro ⟨h, ⟨hi, hx⟩, hj, hy⟩
    exact ⟨(rowAt D e.2.1, e.2.1), (zipRow _ _).mpr ⟨hi, rfl⟩, List.mem_flatMap.mpr
      ⟨(rowAt D e.2.2, e.2.2), (zipRow _ _).mpr ⟨hj, rfl⟩,
        between_mem.mpr ⟨h, hx, hy, rfl, rfl⟩⟩⟩

private theorem arcs_nd {D : Table} (h : Ready k D) : (arcs D).Nodup := by
  have hn : (D.zipIdx.map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd, ← List.range_eq_range']
    exact List.nodup_range
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hn
  refine List.nodup_flatMap.mpr ⟨fun a ha => List.nodup_flatMap.mpr ⟨fun b _ => ?_,
    hn.imp ?_⟩, hn.imp ?_⟩
  · have ha' := (h.1 a.1 (by simpa using List.mem_map_of_mem (f := Prod.fst) ha)).2
    unfold between
    split
    · exact (ha'.filter _).map (fun x y he => (Prod.mk.inj he).1)
    · exact List.nodup_nil
  · intro b b' hbb
    exact List.disjoint_left.mpr fun _ hx hy => hbb
      ((between_mem.mp hx).2.2.2.2.symm.trans (between_mem.mp hy).2.2.2.2)
  · intro a a' haa
    apply List.disjoint_left.mpr
    intro x hx hy
    obtain ⟨b, _, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨b', _, hy⟩ := List.mem_flatMap.mp hy
    exact haa ((between_mem.mp hx).2.2.2.1.symm.trans (between_mem.mp hy).2.2.2.1)

private theorem in_flat {D : Table} {i : ℕ} {x : Tag} (hi : i < D.length)
    (hx : x ∈ rowAt D i) : x ∈ D.flatten := by
  rw [rowAt, List.getD_eq_getElem _ _ hi] at hx
  exact List.mem_flatten.mpr ⟨D[i], List.getElem_mem hi, hx⟩

private theorem arc_unique {D : Table} (h : Ready k D) {a b : Arc} (ha : a ∈ arcs D)
    (hb : b ∈ arcs D) (he : a.1 = b.1) : a = b := by
  obtain ⟨hla, hai, haj⟩ := memArcs.mp ha
  obtain ⟨hlb, hbi, hbj⟩ := memArcs.mp hb
  obtain ⟨i, j, _, hv⟩ := two_visits h (in_flat hai.1 hai.2)
  rw [← he] at hbi hbj
  have := (hv _).mp hai; have := (hv _).mp haj
  have := (hv _).mp hbi; have := (hv _).mp hbj
  exact Prod.ext he (Prod.ext (by omega) (by omega))

private theorem arc_incidence {D : Table} (h : Ready k D) {i : ℕ} (hi : i < D.length)
    (x : Tag) : x ∈ rowAt D i ↔ ∃ e ∈ arcs D, e.1 = x ∧ (e.2.1 = i ∨ e.2.2 = i) := by
  constructor
  · intro hx
    obtain ⟨a, b, hab, hv⟩ := two_visits h (in_flat hi hx)
    have := (hv i).mp ⟨hi, hx⟩
    have ha := (hv a).mpr (Or.inl rfl)
    have hb := (hv b).mpr (Or.inr rfl)
    rcases lt_or_gt_of_ne hab with hlt|hlt
    · exact ⟨(x, a, b), memArcs.mpr ⟨hlt, ha, hb⟩, rfl, by dsimp; omega⟩
    · exact ⟨(x, b, a), memArcs.mpr ⟨hlt, hb, ha⟩, rfl, by dsimp; omega⟩
  · rintro ⟨e, he, rfl, rfl|rfl⟩
    · exact (memArcs.mp he).2.1.2
    · exact (memArcs.mp he).2.2.2

private theorem prClose : PolyRaw closeRows := by
  let tagEq : DecidableEq Tag := instDecidableEqProd
  have h : PolyRaw (fun p : Row × Row => between p.1 p.2) := by
    have hu : PolyRaw (fun p : Row × Row => p.1.2) := PolyRaw.fst.comp PolyRaw.snd
    have hv : PolyRaw (fun p : Row × Row => p.2.2) := PolyRaw.snd.comp PolyRaw.snd
    have he : PolyRaw (fun p : Row × Row => p.1.1.filter (fun x => decide (x ∈ p.2.1))) :=
      prFilter (p := fun (p : Row × Row) x => decide (x ∈ p.2.1)) (PolyRaw.fst.comp PolyRaw.fst)
        (prMember (testBool.prod testMark) (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.fst))
          PolyRaw.snd)
    unfold between
    refine prIf (PolyRaw.comp (hu.pair hv) PolyRaw.natLt) ?_ PolyRaw.nil
    exact PolyRaw.listMap (f := fun (p : Row × Row) x => (x, p.1.2, p.2.2)) he
      (PolyRaw.snd.pair (PolyRaw.fst.comp (hu.pair hv)))
  have ha : PolyRaw arcs := by
    apply PolyRaw.listFlatMapIdx (h := fun D : Table => D)
      (f := fun D a => D.zipIdx.flatMap (between a)) PolyRaw.id
    exact PolyRaw.listFlatMapIdx (h := fun p : Table × Row => p.1)
      (f := fun p b => between p.2 b) PolyRaw.fst
      (PolyRaw.comp ((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd) h)
  exact PolyRaw.pair PolyRaw.length (PolyRaw.listMap (f := fun _ e => e.2) ha
    (PolyRaw.snd.comp PolyRaw.snd))

private theorem incident_iff {D : Table} (h : Ready k D) {v : ℕ} (hv : v < D.length) (x : Tag) :
    x ∈ rowAt D v ↔ ∃ i, ∃ hi : i < (arcs D).length,
      (arcs D)[i].1 = x ∧ ((arcs D)[i].2.1 = v ∨ (arcs D)[i].2.2 = v) := by
  rw [arc_incidence h hv x]
  constructor
  · rintro ⟨e, he, hx⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    exact ⟨i, hi, hx⟩
  · rintro ⟨i, hi, hx⟩
    exact ⟨_, List.getElem_mem hi, hx⟩

private theorem arc_inj {D : Table} (h : Ready k D) {i j : ℕ} {hi : i < (arcs D).length}
    {hj : j < (arcs D).length} (he : (arcs D)[i].1 = (arcs D)[j].1) : i = j :=
  (arcs_nd h).getElem_inj_iff.mp
    (arc_unique h (List.getElem_mem hi) (List.getElem_mem hj) he)

private theorem closeRegular {D : Table} (h : Ready k D) :
    MRegular k (closeRows D).1 (closeRows D).2 := by
  unfold closeRows
  constructor
  · intro e he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    obtain ⟨hlt, h₁, h₂⟩ := memArcs.mp ha
    exact ⟨h₁.1, h₂.1, hlt.ne⟩
  · intro v hv
    change v < D.length at hv
    have hr : (rowAt D v).length = k ∧ (rowAt D v).Nodup := by
      rw [rowAt, List.getD_eq_getElem _ _ hv]
      exact h.1 _ (List.getElem_mem hv)
    let L := (arcs D).map Prod.snd
    let J := (Finset.range L.length).filter fun i =>
      (L.getD i (0, 0)).1 = v ∨ (L.getD i (0, 0)).2 = v
    have hj : ∀ i, i ∈ J ↔ ∃ hi : i < (arcs D).length,
        (arcs D)[i].2.1 = v ∨ (arcs D)[i].2.2 = v := by
      intro i
      rw [Finset.mem_filter, Finset.mem_range]
      have hl : L.length = (arcs D).length := List.length_map _
      by_cases hi : i < (arcs D).length
      · have hi' : i < L.length := by omega
        rw [List.getD_eq_getElem _ _ hi']
        simp only [L, List.getElem_map, hi, List.length_map, true_and, exists_prop_of_true]
      · simp [hi, hl]
    let tagEq : DecidableEq Tag := instDecidableEqProd
    change J.card = k
    rw [← hr.1, ← List.toFinset_card_of_nodup hr.2]
    refine Finset.card_bij (fun i hi => (arcs D)[i]'((hj i).mp hi).1 |>.1) ?_ ?_ ?_
    · intro i hi
      obtain ⟨hi', hiv⟩ := (hj i).mp hi
      exact List.mem_toFinset.mpr ((incident_iff h hv _).mpr ⟨i, hi', rfl, hiv⟩)
    · intro i hi j hj he
      exact arc_inj h he
    · intro x hx
      obtain ⟨i, hi, he, hiv⟩ := (incident_iff h hv x).mp (List.mem_toFinset.mp hx)
      exact ⟨i, (hj i).mpr ⟨hi, hiv⟩, he⟩

private theorem closeIff (hk : 0 < k) {D : Table} (h : Ready k D) :
    (∃ c, MColoring k (closeRows D).2 c) ↔ paintable k D := by
  let E := arcs D
  let L := E.map Prod.snd
  have hl : L.length = E.length := List.length_map _
  have em : ∀ i (hi : i < E.length), E[i].1 ∈ rowAt D E[i].2.1 ∧
      E[i].1 ∈ rowAt D E[i].2.2 := by
    intro i hi
    have hh := memArcs.mp (List.getElem_mem hi)
    exact ⟨hh.2.1.2, hh.2.2.2⟩
  have eL : ∀ i (hi : i < L.length), L[i] = (E[i]'(by omega)).2 := by
    intro i hi; exact List.getElem_map _
  change (∃ c, MColoring k L c) ↔ _
  constructor
  · rintro ⟨c, hc⟩
    have ex : ∀ x : Tag, ∃ y : Fin k, ∀ i (hi : i < E.length), E[i].1 = x → y.val = c i := by
      intro x
      by_cases hx : ∃ i, ∃ hi : i < E.length, E[i].1 = x
      · obtain ⟨i, hi, rfl⟩ := hx
        refine ⟨⟨c i, hc.1 i (by omega)⟩, fun j hj he => ?_⟩
        exact congrArg c (arc_inj h he.symm)
      · exact ⟨⟨0, hk⟩, fun i hi he => (hx ⟨i, hi, he⟩).elim⟩
    choose f hf using ex
    refine ⟨f, fun r hr => (h.1 _ hr).2.map_on ?_⟩
    intro x hx y hy he
    obtain ⟨v, hv, rfl⟩ := List.mem_iff_getElem.mp hr
    have ev : D[v] = rowAt D v := (List.getD_eq_getElem _ _ hv).symm
    rw [ev] at hx hy
    obtain ⟨i, hi, ex, hiv⟩ := (incident_iff h hv _).mp hx
    obtain ⟨j, hj, ey, hjv⟩ := (incident_iff h hv _).mp hy
    have hi' : i < L.length := by rw [hl]; exact hi
    have hj' : j < L.length := by rw [hl]; exact hj
    have hc' : c i = c j := (hf x i hi ex).symm.trans ((congrArg Fin.val he).trans (hf y j hj ey))
    by_cases hij : i = j
    · subst j; exact ex.symm.trans ey
    exfalso
    apply hc.2 i j hi' hj' hij _ hc'
    rw [eL, eL]
    unfold Meet
    rcases hiv with hi|hi <;> rcases hjv with hj|hj <;> grind
  · rintro ⟨f, hf⟩
    have ht : ∀ v < D.length, ((rowAt D v).map f).Nodup := by
      intro v hv
      rw [rowAt, List.getD_eq_getElem _ _ hv]
      exact hf _ (List.getElem_mem hv)
    refine ⟨fun i => (f (E.getD i default).1).val, fun _ _ => Fin.isLt _, ?_⟩
    intro i j hi hj hij hm he
    have hi' : i < E.length := by omega
    have hj' : j < E.length := by omega
    dsimp only at he
    rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj'] at he
    rw [eL, eL] at hm
    have ha := memArcs.mp (List.getElem_mem hi')
    have ha' := em i hi'
    have hb' := em j hj'
    apply hij
    apply arc_inj (i := i) (j := j) (hi := hi') (hj := hj') h
    rcases hm with e|e|e|e
    · exact List.inj_on_of_nodup_map (ht _ ha.2.1.1) ha'.1 (by rw [e]; exact hb'.1) (Fin.ext he)
    · exact List.inj_on_of_nodup_map (ht _ ha.2.1.1) ha'.1 (by rw [e]; exact hb'.2) (Fin.ext he)
    · exact List.inj_on_of_nodup_map (ht _ ha.2.2.1) ha'.2 (by rw [e]; exact hb'.1) (Fin.ext he)
    · exact List.inj_on_of_nodup_map (ht _ ha.2.2.1) ha'.2 (by rw [e]; exact hb'.2) (Fin.ext he)

/-! ### From 3-COLOR to regular multigraphs -/

private theorem core (k : ℕ) (hk : 3 ≤ k) :
    ∃ F : GraphColoring.GraphColoringInstance → ℕ × List (ℕ × ℕ), PolyRaw F ∧
      ∀ n es, GraphColoring.WellFormed (n, es, 3) →
        MRegular k (F (n, es, 3)).1 (F (n, es, 3)).2 ∧
          ((∃ c, MColoring k (F (n, es, 3)).2 c) ↔ (edgeGraph n es).Colorable 3) := by
  choose T hT using exists_piece hk
  refine ⟨fun i => closeRows (doubled (lay T (network i.2.1))),
    (PolyRaw.snd.comp PolyRaw.fst).comp (((prNetwork.comp (prLay T)).comp prDouble).comp prClose),
    fun n es hw => ?_⟩
  have he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := fun e h =>
    ⟨(hw.2 e h).1, (hw.2 e h).2.1, (hw.2 e h).2.2.1⟩
  have hs : SafeRows k (lay T (network es)) :=
    ⟨lay_shape hk hT (legal_network es), lay_count hT (legal_network es)⟩
  refine ⟨closeRegular (double_ready hs), ?_⟩
  dsimp only
  rw [closeIff (by omega) (double_ready hs), double_iff hs, lay_iff hk hT, network_iff he,
    colorable_iff_exists_colProper he]
  rfl

/-! ### The reduction -/

/-- **SAT reduces to CHROMATIC INDEX of k-regular graphs for every fixed `k ≥ 3`.** The reduction
is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Holyer (1981) for `k = 3`; Leven and Galil (1983) for `k ≥
4`; Galby, Lima, Paulusma and Ries (2019), Theorem 2. -/
public theorem satDec_polyManyOneRed_chromaticIndexRegular (k : ℕ) (_hk : 3 ≤ k) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (chromaticIndexRegularDec k) := by
  classical
  obtain ⟨F, hF, hFc⟩ := core k _hk
  obtain ⟨S, hS, hSe⟩ := PolyRaw.comp hF (polyRaw_simplify k)
  refine ⟨S ∘ GraphColoring.Transducer.convF ∘ reduceCol,
    (isPolyTime_reduceCol.comp GraphColoring.Transducer.isPolyTime_convF).comp hS, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hw := GraphColoring.Hardness.wellFormed_target hb'
  obtain ⟨hreg, hcol⟩ := hFc _ _ hw
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, hx,
    GraphColoring.Hardness.convF_encodeE, hSe, ← GraphColoring.Hardness.graphColoringDec_target hb]
  have hk : 1 ≤ k := by omega
  rw [Bool.eq_iff_iff]
  simp only [GraphColoring.graphColoringDec, chromaticIndexRegularDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  change GraphColoring.WellFormed (GraphColoring.Hardness.target n es) ∧
      (edgeGraph (n + 3 * es.length) (GraphColoring.Hardness.gad n es)).Colorable 3 ↔ _
  have hreg' : MRegular k (F (GraphColoring.Hardness.target n es)).1
      (F (GraphColoring.Hardness.target n es)).2 := hreg
  rw [feasible_simplify_iff hk hreg']
  exact ⟨fun h => ⟨wellFormed_simplify hk hreg', hcol.mpr h.2⟩, fun h => ⟨hw, hcol.mp h.2⟩⟩

end MetaMathlibExt.Complexity.NPComplete.ChromaticIndexRegular
