/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unbounded excess over Edwards' bound

We take `2m = n²` for large even `n`. Score a cut by four times its size minus twice
its graph's edge count. Scores on disjoint vertex sets add as lower bounds: reverse one
of the two cuts if necessary. An edge scores two and an induced three-vertex path four.

If every score is at most `n + k`, packing paths and then edges leaves an independent
set. A star into this set can replace a single packed block. The resulting degree bound
forces the path packing to be small and the remaining graph to have a large clique.
Outside the clique, only the packed path vertices can see it, and each sees almost all
or almost none of it. Thus `2m` differs from `r(r - 1)` by `O((k + 4)²)` for some integer
`r`. But the distance from `n²` to any such product is at least `n`.

Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0,
record `UM-30006732`, `EP-127`), CC BY 4.0. Original source: T. F. Bloom, Erdős Problems,
Problem #127, https://www.erdosproblems.com/127 (not read; unverified).
Related formulation: formal-conjectures, `ErdosProblems/127.lean`, `erdos_127`
(not read; unverified). The proof below uses no external formalisation.
-/

namespace MathlibExt.GraphTheory.BipartiteSubgraphEdwardsExcessErdosProblem127Wanted

open Finset SimpleGraph

section Cuts

variable {V : Type*} {s t : Finset V} {a b : ℤ}

private def rect (w : V → V → ℤ) (s t : Finset V) : ℤ := ∑ x ∈ s, ∑ y ∈ t, w x y

private lemma rect_union [DecidableEq V] {w : V → V → ℤ} (hw : ∀ x y, w x y = w y x)
    (h : Disjoint s t) : rect w (s ∪ t) (s ∪ t) = rect w s s + rect w t t + 2 * rect w s t := by
  have e : rect w t s = rect w s t := by
    unfold rect
    rw [sum_comm]
    exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ hw y x
  unfold rect at *
  simp only [sum_union h, sum_add_distrib]
  linarith

variable (G : SimpleGraph V) [DecidableRel G.Adj]

private def signed (c : V → Bool) (x y : V) : ℤ :=
  if c x = c y then -(G.adjMatrix ℤ x y) else G.adjMatrix ℤ x y

private lemma signed_symm (c : V → Bool) (x y : V) : signed G c x y = signed G c y x := by
  simp only [signed, adjMatrix_apply, G.adj_comm (v := x), eq_comm (a := c x)]

private def Attains (s : Finset V) (a : ℤ) : Prop := ∃ c, a ≤ rect (signed G c) s s

private def Capped (s : Finset V) (b : ℤ) : Prop :=
  ∀ ⦃t : Finset V⦄ ⦃a : ℤ⦄, t ⊆ s → Attains G t a → a ≤ b

variable {G}

private lemma Attains.weaken (ha : Attains G s a) (h : b ≤ a) : Attains G s b :=
  ha.imp fun _ hc ↦ h.trans hc

private lemma Attains.union [DecidableEq V] (ha : Attains G s a) (hb : Attains G t b)
    (h : Disjoint s t) : Attains G (s ∪ t) (a + b) := by
  obtain ⟨c, hc⟩ := ha
  obtain ⟨d, hd⟩ := hb
  let f (z : Bool) (x : V) := if x ∈ s then c x else if z then !d x else d x
  have hs (z) : rect (signed G (f z)) s s = rect (signed G c) s s := by
    refine sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ ?_
    simp [signed, f, hx, hy]
  have ht (z) : rect (signed G (f z)) t t = rect (signed G d) t t := by
    refine sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ ?_
    cases z <;> simp [signed, f, disjoint_right.mp h hx, disjoint_right.mp h hy]
  have flip : rect (signed G (f true)) s t = -rect (signed G (f false)) s t := by
    unfold rect
    simp only [← sum_neg_distrib]
    refine sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ ?_
    cases ex : c x <;> cases ey : d y <;> simp [signed, f, hx, disjoint_right.mp h hy, ex, ey]
  obtain ⟨z, hz⟩ : ∃ z, 0 ≤ rect (signed G (f z)) s t := by
    rcases le_total 0 (rect (signed G (f false)) s t) with h' | h'
    · exact ⟨false, h'⟩
    · exact ⟨true, by rw [flip]; exact neg_nonneg.mpr h'⟩
  refine ⟨f z, ?_⟩
  rw [rect_union (signed_symm G _) h, hs, ht]
  omega

private lemma zero_score (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) :
    Attains G s 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ true, by simp [rect]⟩
  | @insert x s hx ih =>
    have one : Attains G {x} 0 := ⟨fun _ ↦ true, by simp [rect, signed, adjMatrix_apply]⟩
    simpa using one.union ih (by simpa)

section Packing

variable [DecidableEq V]

-- A score that loses at most four when one vertex is taken out.
private def Robust (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) (a : ℤ) : Prop :=
  Attains G s a ∧ ∀ x ∈ s, Attains G (s.erase x) (a - 4)

private lemma Robust.union (ha : Robust G s a) (hb : Robust G t b) (h : Disjoint s t) :
    Robust G (s ∪ t) (a + b) := by
  refine ⟨ha.1.union hb.1 h, fun x hx ↦ ?_⟩
  rw [erase_union_distrib]
  rcases mem_union.mp hx with hs | ht
  · rw [erase_eq_of_notMem (disjoint_left.mp h hs)]
    exact ((ha.2 x hs).union hb.1 (h.mono_left (erase_subset _ _))).weaken (by omega)
  · rw [erase_eq_of_notMem (disjoint_right.mp h ht)]
    exact (ha.1.union (hb.2 x ht) (h.mono_right (erase_subset _ _))).weaken (by omega)

private lemma small_block (ha : Attains G s a) (h : a ≤ 4) : Robust G s a :=
  ⟨ha, fun x _ ↦ (zero_score G (s.erase x)).weaken (by omega)⟩

private lemma edge_score {x y : V} (h : G.Adj x y) : Robust G {x, y} 2 := by
  refine small_block ⟨fun u ↦ decide (u = x), ?_⟩ (by decide)
  simp [rect, signed, adjMatrix_apply, h.ne, h.ne.symm, h, h.symm]

private lemma path_score {x y z : V} (hxy : G.Adj x y) (hxz : G.Adj x z) (hne : y ≠ z)
    (hyz : ¬G.Adj y z) : Robust G {x, y, z} 4 := by
  refine small_block ⟨fun u ↦ decide (u = x), ?_⟩ le_rfl
  simp [rect, signed, adjMatrix_apply, hxy.ne, hxz.ne, hxy.ne.symm, hxz.ne.symm, hne,
    hxy, hxz, hxy.symm, hxz.symm, hyz, mt Adj.symm hyz]

private lemma star_score {x : V} (hx : x ∉ t) (ht : ∀ y ∈ t, ∀ z ∈ t, ¬G.Adj y z) :
    Attains G (insert x t) (2 * ∑ y ∈ t, G.adjMatrix ℤ x y) := by
  let c (u : V) := decide (u = x)
  have hzero : rect (signed G c) t t = 0 := by
    refine sum_eq_zero fun y hy ↦ sum_eq_zero fun z hz ↦ ?_
    simp [signed, adjMatrix_apply, ht y hy z hz]
  have hcross : rect (signed G c) {x} t = ∑ y ∈ t, G.adjMatrix ℤ x y := by
    rw [rect, sum_singleton]
    exact sum_congr rfl fun y hy ↦ by simp [signed, c, ne_of_mem_of_not_mem hy hx]
  refine ⟨c, ?_⟩
  rw [← singleton_union, rect_union (signed_symm G c) (by simpa), hzero, hcross]
  simp [rect, signed, adjMatrix_apply]

omit [DecidableEq V] in
private lemma maximal_subset (s : Finset V) (p : Finset V → Prop) {r : Finset V}
    (hr : r ⊆ s) (hp : p r) : ∃ t ⊆ s, p t ∧ ∀ u ⊆ s, p u → #u ≤ #t := by
  classical
  obtain ⟨t, ht, hmax⟩ := exists_max_image (s.powerset.filter p) card
    ⟨r, mem_filter.mpr ⟨mem_powerset.mpr hr, hp⟩⟩
  simp only [mem_filter, mem_powerset] at ht hmax
  exact ⟨t, ht.1, ht.2, fun u hu hpu ↦ hmax u ⟨hu, hpu⟩⟩

-- Enlarge the initial packing by edges until the remainder is independent. Each vertex
-- of the packing can be reassigned to a star with all its neighbours in the remainder.
private lemma cover_bound {p : ℤ} (cap : Capped G s b) (ht : t ⊆ s)
    (hp : Robust G t (#t + p)) :
    ∃ c ⊆ s, t ⊆ c ∧ (#c : ℤ) + p ≤ b ∧
      rect (G.adjMatrix ℤ) s s ≤ rect (G.adjMatrix ℤ) c c + #c * (b - #c - p + 4) := by
  obtain ⟨c, hc, ⟨htc, hrob⟩, hmax⟩ := maximal_subset s
    (fun c ↦ t ⊆ c ∧ Robust G c (#c + p)) ht ⟨Subset.rfl, hp⟩
  refine ⟨c, hc, htc, cap hc hrob.1, ?_⟩
  have hi : ∀ y ∈ s \ c, ∀ z ∈ s \ c, ¬G.Adj y z := by
    intro y hy z hz hyz
    obtain ⟨hys, hyc⟩ := mem_sdiff.mp hy
    obtain ⟨hzs, hzc⟩ := mem_sdiff.mp hz
    have hd : Disjoint c {y, z} := by simp [hyc, hzc]
    have hcard : #(c ∪ {y, z}) = #c + 2 := by rw [card_union_of_disjoint hd]; simp [hyz.ne]
    have hnew := hrob.union (edge_score hyz) hd
    have hs := insert_subset hys (singleton_subset_iff.mpr hzs)
    have hle := hmax (c ∪ {y, z}) (union_subset hc hs)
      ⟨htc.trans subset_union_left, by rw [hcard]; convert hnew using 1; omega⟩
    omega
  have hstar : ∀ x ∈ c, 2 * (∑ y ∈ s \ c, G.adjMatrix ℤ x y) ≤ b - #c - p + 4 := by
    intro x hx
    have hd : Disjoint (c.erase x) (insert x (s \ c)) :=
      disjoint_insert_right.mpr ⟨notMem_erase _ _, disjoint_sdiff.mono_left (erase_subset _ _)⟩
    have hs := (hrob.2 x hx).union (star_score (by simp [hx]) hi) hd
    have := cap (union_subset ((erase_subset _ _).trans hc)
      (insert_subset (hc hx) sdiff_subset)) hs
    omega
  have hzero : rect (G.adjMatrix ℤ) (s \ c) (s \ c) = 0 := by
    exact sum_eq_zero fun y hy ↦ sum_eq_zero fun z hz ↦ by simp [adjMatrix_apply, hi y hy z hz]
  have hsplit := rect_union (w := G.adjMatrix ℤ) (fun x y ↦ by simp [adjMatrix_apply, adj_comm])
    (disjoint_sdiff (s := c) (t := s))
  rw [union_sdiff_of_subset hc, hzero] at hsplit
  rw [hsplit, add_zero, add_le_add_iff_left]
  unfold rect
  rw [mul_sum, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ hstar

omit [DecidableEq V] in
private lemma rect_le (G : SimpleGraph V) [DecidableRel G.Adj] (s t : Finset V) :
    rect (G.adjMatrix ℤ) s t ≤ (#s : ℤ) * #t := by
  unfold rect
  rw [← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro x _
  simp only [adjMatrix_apply, sum_boole]
  exact_mod_cast card_filter_le _ _

private lemma mass_bound {p : ℤ} (cap : Capped G s b) (ht : t ⊆ s)
    (hp : Robust G t (#t + p)) : rect (G.adjMatrix ℤ) s s ≤ (b - p + 4) ^ 2 := by
  obtain ⟨c, _, _, hle, h⟩ := cover_bound cap ht hp
  have hb : 0 ≤ b - p + 4 := by omega
  have hc : (#c : ℤ) ≤ b - p + 4 := by omega
  linarith only [h, rect_le G c c, mul_le_mul_of_nonneg_right hc hb]

private lemma robust_empty (G : SimpleGraph V) [DecidableRel G.Adj] : Robust G ∅ 0 :=
  small_block (zero_score G ∅) (by decide)

-- Outside a maximal family of disjoint induced paths on three vertices, each
-- neighbourhood is a clique. The parameter `p` counts paths, not vertices.
private lemma pack_paths (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) :
    ∃ t ⊆ s, ∃ p : ℤ, (#t : ℤ) = 3 * p ∧ Robust G t (#t + p) ∧
      ∀ x ∈ s \ t, ∀ y ∈ s \ t, ∀ z ∈ s \ t, y ≠ z → G.Adj x y → G.Adj x z → G.Adj y z := by
  obtain ⟨t, ht, ⟨p, htcard, hrob⟩, hmax⟩ := maximal_subset s
    (fun t ↦ ∃ p : ℤ, (#t : ℤ) = 3 * p ∧ Robust G t (#t + p)) (empty_subset _)
    ⟨0, by simp, by simpa using robust_empty G⟩
  refine ⟨t, ht, p, htcard, hrob, ?_⟩
  intro x hx y hy z hz hne hxy hxz
  by_contra hyz
  obtain ⟨hxs, hxt⟩ := mem_sdiff.mp hx
  obtain ⟨hys, hyt⟩ := mem_sdiff.mp hy
  obtain ⟨hzs, hzt⟩ := mem_sdiff.mp hz
  have hd : Disjoint t {x, y, z} := by simp [hxt, hyt, hzt]
  have hcard : #(t ∪ {x, y, z}) = #t + 3 := by
    rw [card_union_of_disjoint hd]; simp [hxy.ne, hxz.ne, hne]
  have hnew := hrob.union (path_score hxy hxz hne hyz) hd
  have hs := insert_subset hxs (insert_subset hys (singleton_subset_iff.mpr hzs))
  have hle := hmax (t ∪ {x, y, z}) (union_subset ht hs)
    ⟨p + 1, by omega, by convert hnew using 1; omega⟩
  omega

private lemma split_mass (G : SimpleGraph V) [DecidableRel G.Adj] (ht : t ⊆ s) :
    rect (G.adjMatrix ℤ) s s = rect (G.adjMatrix ℤ) t t + rect (G.adjMatrix ℤ) (s \ t) (s \ t) +
      2 * rect (G.adjMatrix ℤ) t (s \ t) := by
  simpa only [union_sdiff_of_subset ht] using rect_union (w := G.adjMatrix ℤ)
    (fun x y ↦ by simp [adjMatrix_apply, adj_comm]) (disjoint_sdiff (s := t) (t := s))

-- If `2m = n²`, the packing bound forces the complement of the paths to contain
-- a clique on at least `n - 6(k + 4)` vertices, isolated there from every other vertex.
private lemma large_clique {n k : ℤ} (hn : 0 ≤ n) (hm : rect (G.adjMatrix ℤ) s s = n ^ 2)
    (cap : Capped G s (n + k)) :
    ∃ t ⊆ s, ∃ q ⊆ s \ t, G.IsClique ↑q ∧ (#t : ℤ) ≤ 3 * (k + 4) ∧
      n - 6 * (k + 4) ≤ #q ∧ ∀ x ∈ (s \ t) \ q, ∀ y ∈ q, ¬G.Adj x y := by
  obtain ⟨t, ht, p, htcard, hrob, hpath⟩ := pack_paths G s
  obtain ⟨q, hq, hcl, hmax⟩ := maximal_subset (s \ t) (fun q ↦ G.IsClique ↑q) (empty_subset _)
    (by simp)
  obtain ⟨c, hc, htc, hb, hcover⟩ := cover_bound cap ht hrob
  have hp : p ≤ k + 4 := by
    have h := mass_bound cap ht hrob
    rw [hm] at h
    by_contra! h'
    have hlt := mul_self_lt_mul_self (show 0 ≤ n + k - p + 4 by omega)
      (show n + k - p + 4 < n by omega)
    linarith
  refine ⟨t, ht, q, hq, hcl, by omega, ?_, ?_⟩
  · have hrest : rect (G.adjMatrix ℤ) (c \ t) (c \ t) ≤ (#(c \ t) : ℤ) * #q := by
      unfold rect
      rw [← nsmul_eq_mul]
      apply sum_le_card_nsmul
      intro x hx
      simp only [adjMatrix_apply, sum_boole, Int.ofNat_le]
      have hsub : c \ t ⊆ s \ t := sdiff_subset_sdiff hc Subset.rfl
      refine hmax _ ((filter_subset _ _).trans hsub) ?_
      intro y hy z hz hne
      obtain ⟨hy', hxy⟩ := mem_filter.mp hy
      obtain ⟨hz', hxz⟩ := mem_filter.mp hz
      exact hpath x (hsub hx) y (hsub hy') z (hsub hz') hne hxy hxz
    have hsize : (#(c \ t) : ℤ) + #t = #c := by exact_mod_cast card_sdiff_add_card_eq_card htc
    have hbound : n ^ 2 ≤ (#c : ℤ) * (#q + 2 * (#t : ℤ) + n + k - #c - p + 4) := by
      rw [hm, split_mass G htc] at hcover
      rw [show (#(c \ t) : ℤ) = #c - (#t : ℤ) by omega] at hrest
      have hcross := rect_le G t (c \ t)
      rw [show (#(c \ t) : ℤ) = #c - (#t : ℤ) by omega] at hcross
      linarith only [hcover, hrest, hcross, rect_le G t t, sq_nonneg (#t : ℤ),
        mul_nonneg (Int.natCast_nonneg #t) (Int.natCast_nonneg #q)]
    by_contra! hsmall
    have hpos : 0 < (#c : ℤ) := by
      by_contra! h
      rw [show (#c : ℤ) = 0 by omega, zero_mul] at hbound
      have : 0 < n := by omega
      exact (sq_pos_of_pos this).not_ge hbound
    have hlt : (#q : ℤ) + 2 * #t + n + k - #c - p + 4 < 2 * n - #c := by omega
    linarith only [hbound, mul_lt_mul_of_pos_left hlt hpos, sq_nonneg (n - #c)]
  · intro x hx y hy hxy
    obtain ⟨hx', hxq⟩ := mem_sdiff.mp hx
    have hcl' : G.IsClique ↑(insert x q) := by
      rw [coe_insert, isClique_insert]
      refine ⟨hcl, fun z hz hne ↦ ?_⟩
      by_cases he : y = z
      · exact he ▸ hxy
      exact hpath y (hq hy) x hx' z (hq hz) hne hxy.symm (hcl hy hz he)
    have := hmax _ (insert_subset hx' hq) hcl'
    rw [card_insert_of_notMem hxq] at this
    omega

omit [DecidableEq V] in
private lemma clique_mass (hcl : G.IsClique ↑s) :
    rect (G.adjMatrix ℤ) s s = (#s : ℤ) * (#s - 1 : ℤ) := by
  classical
  unfold rect
  rw [← nsmul_eq_mul]
  apply sum_eq_card_nsmul
  intro x hx
  calc
    _ = ∑ y ∈ s, (1 - if x = y then 1 else 0 : ℤ) := by
      refine sum_congr rfl fun y hy ↦ ?_
      by_cases h : x = y
      · simp [adjMatrix_apply, h]
      · simp [adjMatrix_apply, h, hcl hx hy h]
    _ = _ := by rw [sum_sub_distrib, sum_ite_eq_of_mem _ _ _ hx]; simp

-- On a clique the score is its order minus the square of the colour imbalance.
private lemma balanced_score (hcl : G.IsClique ↑s) (ht : t ⊆ s) (hcard : #t = (#s + 1) / 2) :
    (#s : ℤ) - 1 ≤ rect (signed G (fun x ↦ decide (x ∈ t))) s s := by
  let w (x : V) : ℤ := if x ∈ t then 1 else -1
  have hw : ∑ x ∈ s, w x = 2 * (#t : ℤ) - #s := by
    have hxe (x) : w x = 2 * (if x ∈ t then 1 else 0) - 1 := by
      by_cases hx : x ∈ t <;> simp [w, hx]
    simp_rw [hxe]
    rw [sum_sub_distrib, ← mul_sum, sum_boole, filter_mem_eq_inter, inter_eq_right.mpr ht]
    simp
  have hsq : (2 * (#t : ℤ) - #s) ^ 2 ≤ 1 := by
    rcases show 2 * (#t : ℤ) - #s = 0 ∨ 2 * (#t : ℤ) - #s = 1 by omega with h | h <;> simp [h]
  calc
    _ ≤ (#s : ℤ) - (∑ x ∈ s, w x) ^ 2 := by rw [hw]; omega
    _ = ∑ x ∈ s, ∑ y ∈ s, ((if x = y then 1 else 0) - w x * w y) := by
      simp only [sum_sub_distrib, ← mul_sum, ← sum_mul, sq]
      rw [sum_eq_card_nsmul (b := (1 : ℤ)) (fun x hx ↦ sum_ite_eq_of_mem _ x (fun _ ↦ 1) hx)]
      simp
    _ = _ := by
      refine sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ ?_
      by_cases h : x = y
      · subst y
        by_cases hxt : x ∈ t <;> simp [adjMatrix_apply, signed, w, hxt]
      · by_cases hxt : x ∈ t <;> by_cases hyt : y ∈ t <;>
          simp [signed, adjMatrix_apply, hcl hx hy h, h, hxt, hyt, w]

omit [DecidableEq V] in
private lemma clique_score (hcl : G.IsClique ↑s) : Attains G s (#s - 1) := by
  classical
  obtain ⟨t, _, ht, hcard⟩ := exists_subsuperset_card_eq (empty_subset s)
    (n := (#s + 1) / 2) (by simp) (by omega)
  exact ⟨_, balanced_score hcl ht hcard⟩

-- Put as many neighbours of `x` as possible on the larger side of the balanced cut.
private lemma mixed_score (hcl : G.IsClique ↑s) {x : V} (hx : x ∉ s) :
    let d := ∑ y ∈ s, G.adjMatrix ℤ x y
    Attains G (insert x s) (#s - 1 + 2 * min d (#s - d)) := by
  let u := s.filter (G.Adj x)
  let m := (#s + 1) / 2
  obtain ⟨t, ht, hcard, hbest⟩ : ∃ t ⊆ s, #t = m ∧ #(t.filter (G.Adj x)) = min #u m := by
    rcases le_total #u m with h | h
    · obtain ⟨t, hut, ht, hm⟩ := exists_subsuperset_card_eq (show u ⊆ s from filter_subset _ _) h
        (by unfold m; omega)
      have htu : t.filter (G.Adj x) = u := by
        refine Subset.antisymm (filter_subset_filter _ ht) ?_
        exact fun y hy ↦ mem_filter.mpr ⟨hut hy, (mem_filter.mp hy).2⟩
      exact ⟨t, ht, hm, by rw [htu, min_eq_left h]⟩
    · obtain ⟨t, _, htu, hm⟩ := exists_subsuperset_card_eq (empty_subset u) (by simp) h
      have hf : t.filter (G.Adj x) = t := filter_true_of_mem fun _ hy ↦ (mem_filter.mp (htu hy)).2
      exact ⟨t, htu.trans (filter_subset _ _), hm, by rw [hf, hm, min_eq_right h]⟩
  let c (y : V) := decide (y ∈ t)
  have hx' : x ∉ t := fun h ↦ hx (ht h)
  have hc : rect (signed G c) {x} s = 2 * (#(t.filter (G.Adj x)) : ℤ) - #u := by
    rw [rect, sum_singleton]
    calc
      _ = ∑ y ∈ s, (2 * (if y ∈ t then G.adjMatrix ℤ x y else 0) - G.adjMatrix ℤ x y) := by
        refine sum_congr rfl fun y _ ↦ ?_
        by_cases h : y ∈ t <;> by_cases ha : G.Adj x y <;> simp [signed, c, hx', h, ha]
      _ = _ := by
        rw [sum_sub_distrib, ← mul_sum, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr ht]
        simp only [adjMatrix_apply, sum_boole, u]
  have hz : rect (signed G c) {x} {x} = 0 := by simp [rect, signed, adjMatrix_apply]
  have hb : (#s : ℤ) - 1 ≤ rect (signed G c) s s := balanced_score hcl ht hcard
  have hd : (∑ y ∈ s, G.adjMatrix ℤ x y) = (#u : ℤ) := by simp only [adjMatrix_apply, sum_boole, u]
  dsimp only
  refine ⟨c, ?_⟩
  rw [← singleton_union, rect_union (signed_symm G c) (by simpa), hz, hc, hd, hbest]
  unfold m at *
  omega

-- Round each degree into the clique to zero or the order of the clique.
private lemma round_cross {q : Finset V} (cap : Capped G s b) (hcl : G.IsClique ↑q)
    (hq : q ⊆ s) (ht : t ⊆ s \ q) :
    ∃ a : ℤ, 0 ≤ a ∧ a ≤ #t ∧
      |rect (G.adjMatrix ℤ) t q - a * #q| ≤ (#t : ℤ) * (b - #q + 1) := by
  let d (x) := ∑ y ∈ q, G.adjMatrix ℤ x y
  let big (x) := b - (#q : ℤ) + 1 < d x
  let a (x) : ℤ := if big x then 1 else 0
  have ha : ∑ x ∈ t, a x = (#(t.filter big) : ℤ) := sum_boole _ _
  refine ⟨∑ x ∈ t, a x, by rw [ha]; omega, by rw [ha]; exact_mod_cast card_filter_le _ _, ?_⟩
  unfold rect
  rw [sum_mul, ← sum_sub_distrib, ← nsmul_eq_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ _ ?_)
  intro x hx
  obtain ⟨hxs, hxq⟩ := mem_sdiff.mp (ht hx)
  have hm : (#q : ℤ) - 1 + 2 * min (d x) (#q - d x) ≤ b :=
    cap (insert_subset hxs hq) (mixed_score hcl hxq)
  have hd : d x = (#(q.filter (G.Adj x)) : ℤ) := by simp only [d, adjMatrix_apply, sum_boole]
  have hle : d x ≤ #q := by rw [hd]; exact_mod_cast card_filter_le _ _
  change |d x - a x * #q| ≤ _
  by_cases h : big x
  · rw [show a x = 1 by simp [a, h], one_mul, abs_le]
    unfold big at h
    omega
  · rw [show a x = 0 by simp [a, h], zero_mul, abs_le]
    unfold big at h
    omega

end Packing

-- After rounding, write the new order as `#q + a`. The edges off the clique, the
-- rounding errors and the missing term `a(a - 1)` are all quadratic in `k + 4`.
private lemma near_product {n k : ℤ} (hn : 0 ≤ n) (hk : 0 ≤ k)
    (hm : rect (G.adjMatrix ℤ) s s = n ^ 2) (cap : Capped G s (n + k)) :
    ∃ r : ℤ, 0 ≤ r ∧ |n ^ 2 - r * (r - 1)| ≤ 120 * (k + 4) ^ 2 := by
  classical
  obtain ⟨t, ht, q, hqt, hcl, hsmall, hlarge, hsep⟩ := large_clique hn hm cap
  have hq : q ⊆ s := hqt.trans sdiff_subset
  have htq : t ⊆ s \ q := fun x hx ↦ mem_sdiff.mpr ⟨ht hx, fun h ↦ (mem_sdiff.mp (hqt h)).2 hx⟩
  have hcross : rect (G.adjMatrix ℤ) t q = rect (G.adjMatrix ℤ) (s \ q) q := by
    refine sum_subset htq fun x hx hxt ↦ sum_eq_zero fun y hy ↦ ?_
    have h := mem_sdiff.mp hx
    have hnxy := hsep x (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h.1, hxt⟩, h.2⟩) y hy
    simp [adjMatrix_apply, hnxy]
  obtain ⟨a, ha, hat, har⟩ := round_cross cap hcl hq htq
  rw [hcross] at har
  have hw : 0 ≤ n + k - #q + 1 := by have := cap hq (clique_score hcl); omega
  have hround := har.trans (mul_le_mul hsmall (show n + k - #q + 1 ≤ 7 * (k + 4) by omega)
    hw (by omega))
  have hcap : Capped G (s \ q) (n + k - #q + 1) := by
    intro u z hu hz
    have := cap (union_subset hq (hu.trans sdiff_subset))
      ((clique_score hcl).union hz (disjoint_sdiff.mono_right hu))
    omega
  have hrest := mass_bound (p := 0) hcap (empty_subset _) (by simpa using robust_empty G)
  have hupper := hrest.trans (pow_le_pow_left₀ (by omega)
    (show n + k - #q + 1 - 0 + 4 ≤ 8 * (k + 4) by omega) 2)
  have hnonneg : 0 ≤ rect (G.adjMatrix ℤ) (s \ q) (s \ q) := by
    refine sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦ ?_
    rw [adjMatrix_apply]; split <;> decide
  have hsplit := split_mass G (show s \ q ⊆ s from sdiff_subset)
  rw [hm, Finset.sdiff_sdiff_eq_self hq, clique_mass hcl] at hsplit
  have ha2 := pow_le_pow_left₀ ha (hat.trans hsmall) 2
  have hap : 0 ≤ a * (a - 1) := by
    rcases show a = 0 ∨ 1 ≤ a by omega with h | h
    · simp [h]
    exact mul_nonneg ha (by omega)
  obtain ⟨hlo, hhi⟩ := abs_le.mp hround
  refine ⟨#q + a, by omega, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
    linarith only [hsplit, hnonneg, hupper, ha, ha2, hap, hlo, hhi, sq_nonneg (k + 4)]

private lemma square_gap {n r : ℤ} (hn : 0 ≤ n) (hr : 0 ≤ r) :
    n ≤ |n ^ 2 - r * (r - 1)| := by
  rcases le_or_gt r n with h | h
  · apply le_trans _ (le_abs_self _)
    have hprod : 0 ≤ (n - r) * (n + r - 1) := by
      rcases h.eq_or_lt with he | hl
      · simp [he]
      exact mul_nonneg (by omega) (by omega)
    linarith
  · apply le_trans _ (neg_le_abs _)
    linarith [mul_le_mul (show n + 1 ≤ r by omega) (show n ≤ r - 1 by omega) hn hr]

private lemma high_score {n k : ℤ} (hk : 0 ≤ k) (hn : 120 * (k + 4) ^ 2 < n)
    (hm : rect (G.adjMatrix ℤ) s s = n ^ 2) : Attains G s (n + k) := by
  classical
  have hn' : 0 ≤ n := le_trans (by positivity) hn.le
  by_contra h
  have cap : Capped G s (n + k) := by
    intro u a hu ha
    by_contra! hlt
    have hw := ha.union (zero_score G (s \ u)) disjoint_sdiff
    rw [union_sdiff_of_subset hu, add_zero] at hw
    exact h (hw.weaken hlt.le)
  obtain ⟨r, hr, hnear⟩ := near_product hn' hk hm cap
  exact hn.not_ge ((square_gap hn' hr).trans hnear)

variable [Fintype V]

private lemma total_mass (G : SimpleGraph V) [DecidableRel G.Adj] :
    rect (G.adjMatrix ℤ) univ univ = 2 * G.edgeSet.ncard := by
  rw [Set.ncard_eq_toFinset_card']
  calc
    _ = ∑ x, (G.degree x : ℤ) := by
      refine sum_congr rfl fun x _ ↦ ?_
      simp only [adjMatrix_apply, sum_boole, degree, neighborFinset_eq_filter]
    _ = _ := by rw [← Nat.cast_sum, sum_degrees_eq_twice_card_edges]; simp [edgeFinset]

private lemma score_to_cut (ha : Attains G univ a) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      a ≤ 4 * (H.edgeSet.ncard : ℤ) - 2 * G.edgeSet.ncard := by
  classical
  obtain ⟨c, hc⟩ := ha
  let u : Set V := {x | c x = true}
  let H := G.between u uᶜ
  refine ⟨H, between_le, between_isBipartite disjoint_compl_right, hc.trans ?_⟩
  have h : rect (signed G c) univ univ =
      2 * rect (H.adjMatrix ℤ) univ univ - rect (G.adjMatrix ℤ) univ univ := by
    unfold rect
    simp only [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    cases hx : c x <;> cases hy : c y <;> by_cases he : G.Adj x y <;>
      simp [signed, H, adjMatrix_apply, between_adj, u, hx, hy, he]
  rw [h, total_mass, total_mass]
  linarith

end Cuts

@[expose] public section

/-- Erdős Problem 127: the excess `f(m)` over Edwards' bound is unbounded: for every `K` there is
`m` such that every finite graph with `m` edges has a bipartite subgraph with at least
`m/2 + (√(8m + 1) - 1)/8 + K` edges. (Unboundedness of `f` is equivalent to `f(mᵢ) → ∞` along an
infinite sequence `mᵢ`.) -/
def edwardsExcessUnbounded : Prop :=
  ∀ K : ℝ, ∃ m : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.edgeSet.ncard = m →
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      (m : ℝ) / 2 + (Real.sqrt (8 * m + 1) - 1) / 8 + K ≤ H.edgeSet.ncard

/-- **Resolution of Erdős Problem 127.** For every real $K$ there is a natural number $m$ such
that every simple graph $G$ on a finite vertex set with exactly $m$ edges has a bipartite subgraph
$H \le G$ with at least $m/2 + (\sqrt{8m+1} - 1)/8 + K$ edges. Thus the excess over Edwards'
bound is unbounded.

Source: [T. F. Bloom, *Erdős Problems* (Problem #127)][bloomErdos127] (not read; unverified).

Source: Resolution credited to [N. Alon, *Bipartite subgraphs*, Combinatorica 16 (1996)
(pp. 301–311)][alon1996bipartite] (not read; unverified). -/
theorem edwardsExcessUnbounded_holds : edwardsExcessUnbounded := by
  classical
  intro K
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * K)
  let r : ℕ := 120 * (k + 4) ^ 2 + 1
  let m : ℕ := 2 * r ^ 2
  refine ⟨m, fun V _ G hG ↦ ?_⟩
  have hn : 120 * ((k : ℤ) + 4) ^ 2 < 2 * (r : ℤ) := by
    unfold r
    push_cast
    linarith [sq_nonneg ((k : ℤ) + 4)]
  have hm : rect (G.adjMatrix ℤ) univ univ = (2 * (r : ℤ)) ^ 2 := by
    rw [total_mass, hG]
    unfold m
    push_cast
    ring
  obtain ⟨H, hle, hbi, hcut⟩ := score_to_cut (high_score (Int.natCast_nonneg k) hn hm)
  refine ⟨H, hle, hbi, ?_⟩
  rw [hG] at hcut
  have hreal : 2 * (r : ℝ) + k ≤ 4 * (H.edgeSet.ncard : ℝ) - 2 * m := by exact_mod_cast hcut
  have hsqrt : Real.sqrt (8 * (m : ℝ) + 1) ≤ 4 * r + 1 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    unfold m
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) r]
  linarith

end

end MathlibExt.GraphTheory.BipartiteSubgraphEdwardsExcessErdosProblem127Wanted
