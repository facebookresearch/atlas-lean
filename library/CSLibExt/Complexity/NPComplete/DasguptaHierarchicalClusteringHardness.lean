/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DasguptaHierarchicalClusteringDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.UnaryClique
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.UnaryGraph
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to hierarchical clustering with Dasgupta's cost

This module proves a polynomial-time many-one reduction from SAT to the decision problem
for hierarchical clustering with Dasgupta's cost, via CLIQUE.

The construction uses a heavy anchor and padding vertices. We compare each tree's cost
with the cost of charging every edge for all leaves, and bound the saving at each split.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DasguptaHierarchicalClustering

open Finset Cslib.Bioinformatics.Clustering.OptimalLeafOrdering
open BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp Cslib.Complexity.DensestKSubgraph.Internal
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.Karp.UnaryGraph

private abbrev Bits := List Bool
private abbrev Tree := Dendrogram ℕ
private abbrev Edges := List (ℕ × ℕ)

private structure Input where
  n : ℕ
  k : ℕ
  es : Edges

namespace Input

variable (g : Input)

private def miss (s : Finset ℕ) : ℕ :=
  ∑ u ∈ s, ∑ v ∈ s, if u < v ∧ (u, v) ∉ g.es then 1 else 0

private def yes : Prop := ∃ s ⊆ range g.n, s.card = g.k ∧ g.miss s = 0

private def loss := g.k * g.k + 2 * g.n * g.n
private def slack := g.n * g.loss
-- The anchor is numbered `a`, after the original and padding vertices.
private def a := g.n + g.slack + 1
private def heavy := 4 * (g.a + 1) * (g.a + 1) * (g.a + 1) + 1
private def peak (t : ℕ) := (g.heavy + 1) * t + 2 * t * t + g.k * g.k
private def bound (t : ℕ) := ∑ i ∈ range t, g.peak i

-- Only the increasing orientation has nonzero weight.
private def w (u v : ℕ) : ℕ :=
  if u < v then
    if v = g.a then g.heavy + 2 + (if u < g.n then 2 * g.k else 1)
    else if v < g.n then (if (u, v) ∈ g.es then 2 else 1) else 4
  else 0

private def mass (s : Finset ℕ) : ℕ := ∑ u ∈ s, ∑ v ∈ s, g.w u v

private def vs (T : Tree) := T.leaves.toFinset

private def save (T : Tree) : ℕ :=
  ∑ u ∈ vs T, ∑ v ∈ vs T, g.w u v * (T.leaves.length - lcaLeafCount T u v)

private def edgeList :=
  (((List.range (g.a + 1)) ×ˢ (List.range (g.a + 1))).filter fun e => e.1 < e.2).map
    fun e => (e.1, e.2, g.w e.1 e.2)

private def target : DasguptaHierarchicalClusteringInstance :=
  (g.a + 1, g.edgeList, g.mass (range (g.a + 1)) * (g.a + 1) + g.slack - g.bound g.a)

private theorem w_pos {u v : ℕ} (h : u < v) : 0 < g.w u v := by
  simp only [w, h, ite_true]
  split_ifs <;> omega

private theorem wf : WellFormed g.target := by
  have id_pair : (fun x : ℕ × ℕ => (x.1, x.2)) = id := rfl
  simp only [WellFormed, target, edgeList, List.map_map, Function.comp_def, id_pair, List.map_id]
  refine ⟨by omega, (List.nodup_range.product List.nodup_range).filter _, fun e he => ?_⟩
  obtain ⟨⟨u, v⟩, h, rfl⟩ := List.mem_map.mp he
  simp only [List.mem_filter, List.mem_product, List.mem_range, decide_eq_true_eq] at h ⊢
  exact ⟨h.1.1, h.1.2, h.2.ne, g.w_pos h.2, fun hr => h.2.not_gt hr.2⟩

/-! ### Internal weight of a cluster containing the anchor -/

private def up (s : Finset ℕ) := ∑ u ∈ s, ∑ v ∈ s, if u < v then 1 else 0

private theorem count_up (s : Finset ℕ) : 2 * up s + s.card = s.card * s.card := by
  have hd : (∑ u ∈ s, ∑ v ∈ s, if u = v then 1 else 0) = s.card := by
    simp
  have hc : (∑ _u ∈ s, ∑ _v ∈ s, 1) = s.card * s.card := by simp
  unfold up
  rw [two_mul, ← hc, ← hd]
  -- Reverse one of the two sums, leaving both with the same index order.
  conv_lhs => lhs; rhs; rw [sum_comm]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  split_ifs <;> omega

private def real (s : Finset ℕ) := s.filter (· < g.n)

private theorem real_sub (s : Finset ℕ) : g.real s ⊆ range g.n :=
  fun _ h => mem_range.mpr (mem_filter.mp h).2

private theorem on_real (s : Finset ℕ) (f : ℕ → ℕ → ℕ) :
    (∑ u ∈ g.real s, ∑ v ∈ g.real s, f u v) =
      ∑ u ∈ s, ∑ v ∈ s, if u < g.n ∧ v < g.n then f u v else 0 := by
  simp only [real, sum_filter]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : u < g.n <;> simp [h]

private theorem plain_mass {s : Finset ℕ} (hs : s ⊆ range g.a) :
    g.mass s + 2 * up (g.real s) + g.miss (g.real s) = 4 * up s := by
  unfold mass up miss
  rw [g.on_real, g.on_real]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v hv => ?_
  have hv' := mem_range.mp (hs hv)
  simp only [w, hv'.ne, ite_false]
  by_cases hadj : (u, v) ∈ g.es <;> simp only [hadj, not_true_eq_false, not_false_eq_true,
    and_true, and_false, ite_true, ite_false] <;> split_ifs <;> omega

private theorem star_mass {s : Finset ℕ} (hs : s ⊆ range g.a) :
    g.mass (insert g.a s) + (g.real s).card =
      g.mass s + (g.heavy + 3) * s.card + 2 * g.k * (g.real s).card := by
  have ha : g.a ∉ s := fun h => (mem_range.mp (hs h)).false
  have hz : ∀ i ∈ insert g.a s, g.w g.a i = 0 := by
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · simp [w]
    · simp [w, (mem_range.mp (hs hi)).not_gt]
  have h : ∑ i ∈ s, (g.w i g.a + (if i < g.n then 1 else 0)) =
      ∑ i ∈ s, ((g.heavy + 3) + 2 * g.k * (if i < g.n then 1 else 0)) := by
    refine sum_congr rfl fun i hi => ?_
    simp only [w, mem_range.mp (hs hi), ite_true]
    split <;> omega
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_boole, sum_const, smul_eq_mul] at h
  unfold mass real
  rw [sum_insert ha, sum_eq_zero hz, zero_add]
  simp only [sum_insert ha, sum_add_distrib, Nat.cast_id] at h ⊢
  rw [mul_comm s.card] at h
  omega

private theorem mass_eq {s : Finset ℕ} (hs : s ⊆ range g.a) :
    g.mass (insert g.a s) + (g.real s).card * (g.real s).card + g.miss (g.real s) =
      (g.heavy + 1) * s.card + 2 * s.card * s.card + 2 * g.k * (g.real s).card := by
  nlinarith only [g.plain_mass hs, g.star_mass hs, count_up s, count_up (g.real s)]

private theorem below (h : ¬g.yes) {s : Finset ℕ} (hs : s ⊆ range g.a) :
    g.mass (insert g.a s) + 1 ≤ g.peak s.card := by
  by_contra! hbad
  unfold peak at hbad
  have he := g.mass_eq hs
  rcases lt_trichotomy (g.real s).card g.k with hlt | heq | hgt
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
    rw [hd] at he hbad
    nlinarith
  · apply h
    rw [heq] at he
    exact ⟨_, g.real_sub s, heq, by nlinarith⟩
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hgt)
    rw [hd] at he
    nlinarith

private theorem near {s : Finset ℕ} (hs : s ⊆ range g.a) :
    g.peak s.card ≤ g.mass (insert g.a s) + g.loss := by
  have hm : g.miss (g.real s) ≤ (g.real s).card * (g.real s).card := by
    have h : g.miss (g.real s) ≤ ∑ _u ∈ g.real s, ∑ _v ∈ g.real s, 1 := by
      refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
      split <;> omega
    simpa using h
  have hc := card_le_card (g.real_sub s)
  rw [card_range] at hc
  unfold peak loss
  nlinarith only [hm, Nat.mul_le_mul hc hc, g.mass_eq hs, Nat.zero_le (2 * g.k * (g.real s).card)]

/-! ### Savings at a split -/

private theorem lca_bounds (T : Tree) (u v : ℕ) :
    0 < lcaLeafCount T u v ∧ lcaLeafCount T u v ≤ T.leaves.length := by
  induction T with
  | leaf => exact ⟨Nat.one_pos, le_rfl⟩
  | node l r il ir =>
    simp only [lcaLeafCount, Dendrogram.leaves, List.length_append]
    split_ifs <;> omega

private theorem save_node (l r : Tree) (hd : Disjoint (vs l) (vs r)) :
    g.save (.node l r) = g.save l + g.mass (vs l) * r.leaves.length +
      (g.save r + g.mass (vs r) * l.leaves.length) := by
  have hl (u) (hu : u ∈ vs l) : u ∈ l.leaves ∧ u ∉ r.leaves :=
    ⟨List.mem_toFinset.mp hu, fun h => disjoint_left.mp hd hu (List.mem_toFinset.mpr h)⟩
  have hr (u) (hu : u ∈ vs r) : u ∈ r.leaves ∧ u ∉ l.leaves :=
    ⟨List.mem_toFinset.mp hu, fun h => disjoint_left.mp hd (List.mem_toFinset.mpr h) hu⟩
  have he : vs (.node l r) = vs l ∪ vs r := by simp [vs, Dendrogram.leaves]
  unfold save mass
  rw [he, sum_union hd]
  simp only [sum_union hd, sum_mul, ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun u hu => ?_
    have e := hl u hu
    rw [sum_eq_zero (s := vs r) (fun v hv => by simp [lcaLeafCount, e, hr v hv]), add_zero]
    refine sum_congr rfl fun v hv => ?_
    simp only [lcaLeafCount, e.1, (hl v hv).1, and_self, ite_true, Dendrogram.leaves,
      List.length_append, ← Nat.mul_add]
    have := lca_bounds l u v
    congr 1
    omega
  · refine sum_congr rfl fun u hu => ?_
    have e := hr u hu
    rw [sum_eq_zero (s := vs l) (fun v hv => by simp [lcaLeafCount, e, hl v hv]), zero_add]
    refine sum_congr rfl fun v hv => ?_
    simp only [lcaLeafCount, e.1, e.2, (hr v hv).1, false_and, and_self, ite_true, ite_false,
      Dendrogram.leaves, List.length_append, ← Nat.mul_add]
    have := lca_bounds r u v
    congr 1
    omega

private theorem cost_eq (T : Tree) : cost g.target T =
    ∑ u ∈ range (g.a + 1), ∑ v ∈ range (g.a + 1), g.w u v * lcaLeafCount T u v := by
  let p := List.range (g.a + 1) ×ˢ List.range (g.a + 1)
  have he : p.toFinset = range (g.a + 1) ×ˢ range (g.a + 1) := by
    ext ⟨u, v⟩
    simp [p, List.mem_product]
  let f := fun e : ℕ × ℕ => g.w e.1 e.2 * lcaLeafCount T e.1 e.2
  have hz (e : ℕ × ℕ) : (if decide (e.1 < e.2) = true then f e else 0) = f e := by
    by_cases h : e.1 < e.2 <;> simp [h, f, w]
  change ((g.edgeList.map fun e => e.2.2 * lcaLeafCount T e.1 e.2.1).sum) = _
  rw [edgeList, List.map_map]
  change ((p.filter fun e => e.1 < e.2).map f).sum = _
  rw [← List.sum_toFinset f ((List.nodup_range.product List.nodup_range).filter _),
    List.toFinset_filter, he, sum_filter]
  simp only [hz, sum_product, f]

private theorem cost_iff (T : Tree) (h : T.leaves.Perm (List.range (g.a + 1))) :
    cost g.target T ≤ g.target.2.2 ↔ g.bound g.a ≤ g.save T + g.slack := by
  have hv : vs T = range (g.a + 1) := by ext; simp [vs, h.mem_iff]
  have hl : T.leaves.length = g.a + 1 := h.length_eq.trans List.length_range
  have hpos : 0 < cost g.target T := by
    rw [g.cost_eq]
    have ha : 0 < g.a := by unfold a; omega
    exact sum_pos' (by intros; omega) ⟨0, mem_range.mpr (by omega), sum_pos' (by intros; omega)
      ⟨g.a, mem_range.mpr (by omega), Nat.mul_pos (g.w_pos ha) (lca_bounds T 0 g.a).1⟩⟩
  have hsum : g.save T + cost g.target T = g.mass (range (g.a + 1)) * (g.a + 1) := by
    rw [save, g.cost_eq, hv, hl, mass]
    simp only [sum_mul, ← sum_add_distrib, ← Nat.mul_add]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [Nat.sub_add_cancel ((lca_bounds T u v).2.trans_eq hl)]
  change cost g.target T ≤ g.mass (range (g.a + 1)) * (g.a + 1) + g.slack - g.bound g.a ↔ _
  omega

/-! ### Soundness for arbitrary binary trees -/

private theorem length_pos (T : Tree) : 0 < T.leaves.length := by
  induction T with
  | leaf => exact Nat.one_pos
  | node => simp only [Dendrogram.leaves, List.length_append]; omega

private theorem step_bound (t r : ℕ) :
    g.bound t + g.peak t * r + (if 2 ≤ r then g.heavy else 0) ≤ g.bound (t + r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h : g.bound (t + (r + 1)) = g.bound (t + r) + g.peak (t + r) := by
      rw [← Nat.add_assoc, bound, bound, sum_range_succ]
    rw [h, Nat.mul_succ]
    by_cases hr : r = 0
    · subst r; simp
    have hm : g.peak t + g.heavy ≤ g.peak (t + r) := by
      unfold peak
      nlinarith [Nat.mul_le_mul_left g.heavy (show 1 ≤ r by omega)]
    split_ifs at ih ⊢ <;> omega

private theorem side_bound {T : Tree} (hn : T.leaves.Nodup) (ha : g.a ∉ vs T) (b : ℕ)
    (hb : b + T.leaves.length ≤ g.a + 1) :
    g.save T + g.mass (vs T) * b ≤ if 2 ≤ T.leaves.length then g.heavy else 0 := by
  have hc : (vs T).card = T.leaves.length := List.toFinset_card_of_nodup hn
  have hs : g.save T ≤ g.mass (vs T) * T.leaves.length := by
    simp only [save, mass, sum_mul]
    exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.sub_le ..)
  have hm : g.mass (vs T) ≤ 4 * T.leaves.length * T.leaves.length := by
    have h : g.mass (vs T) ≤ ∑ _u ∈ vs T, ∑ _v ∈ vs T, 4 := by
      refine sum_le_sum fun u _ => sum_le_sum fun v hv => ?_
      have hv' : v ≠ g.a := fun e => ha (e ▸ hv)
      simp only [w, hv', ite_false]
      split_ifs <;> omega
    simp only [sum_const, smul_eq_mul, hc] at h
    nlinarith only [h]
  split
  · calc
      _ ≤ g.mass (vs T) * (T.leaves.length + b) := by rw [Nat.mul_add]; omega
      _ ≤ 4 * (g.a + 1) * (g.a + 1) * (g.a + 1) := Nat.mul_le_mul
        (hm.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega))) (by omega)
      _ ≤ g.heavy := Nat.le_succ _
  · have hz : g.mass (vs T) = 0 := by
      have := length_pos T
      obtain ⟨x, hx⟩ := card_eq_one.mp (show (vs T).card = 1 by omega)
      simp [mass, hx, w]
    simpa only [hz, zero_mul, add_zero] using hs

private def valid (T : Tree) := T.leaves.Nodup ∧ vs T ⊆ range (g.a + 1)

private theorem join_bound (h : ¬ g.yes) (l r : Tree) (hl : g.valid l) (hr : g.valid r)
    (hd : Disjoint (vs l) (vs r)) (ha : g.a ∈ vs l)
    (ih : g.save l + (l.leaves.length - 1) ≤ g.bound (l.leaves.length - 1)) :
    g.save l + g.mass (vs l) * r.leaves.length +
      (g.save r + g.mass (vs r) * l.leaves.length) + (l.leaves.length + r.leaves.length - 1) ≤
      g.bound (l.leaves.length + r.leaves.length - 1) := by
  have hc : (vs l).card = l.leaves.length := List.toFinset_card_of_nodup hl.1
  have hr' : (vs r).card = r.leaves.length := List.toFinset_card_of_nodup hr.1
  have hb := card_le_card (union_subset hl.2 hr.2)
  rw [card_union_of_disjoint hd, hc, hr', card_range] at hb
  have he : (vs l).erase g.a ⊆ range g.a := by
    intro x hx
    obtain ⟨hne, hmem⟩ := mem_erase.mp hx
    have := mem_range.mp (hl.2 hmem)
    exact mem_range.mpr (by omega)
  have hm := g.below h he
  rw [insert_erase ha, card_erase_of_mem ha, hc] at hm
  have hp := Nat.mul_le_mul_right r.leaves.length hm
  rw [add_mul, one_mul] at hp
  have hs := g.side_bound hr.1 (disjoint_left.mp hd ha) _ hb
  have ht := g.step_bound (l.leaves.length - 1) r.leaves.length
  have := length_pos l
  rw [show l.leaves.length + r.leaves.length - 1 = l.leaves.length - 1 + r.leaves.length by omega]
  omega

private theorem sound (h : ¬ g.yes) (T : Tree) (ht : g.valid T) (ha : g.a ∈ vs T) :
    g.save T + (T.leaves.length - 1) ≤ g.bound (T.leaves.length - 1) := by
  induction T with
  | leaf => simp [save, vs, Dendrogram.leaves, lcaLeafCount, bound]
  | node l r il ir =>
    obtain ⟨hn, hs⟩ := ht
    rw [Dendrogram.leaves, List.nodup_append] at hn
    have he : vs (.node l r) = vs l ∪ vs r := by simp [vs, Dendrogram.leaves]
    rw [he] at hs ha
    have hl : g.valid l := ⟨hn.1, subset_union_left.trans hs⟩
    have hr : g.valid r := ⟨hn.2.1, subset_union_right.trans hs⟩
    have hd : Disjoint (vs l) (vs r) := disjoint_left.mpr fun x hx hy =>
      hn.2.2 _ (List.mem_toFinset.mp hx) _ (List.mem_toFinset.mp hy) rfl
    rw [g.save_node l r hd, Dendrogram.leaves, List.length_append]
    rcases mem_union.mp ha with ha | ha
    · exact g.join_bound h l r hl hr hd ha (il hl ha)
    · rw [add_comm (g.save l + _), add_comm l.leaves.length]
      exact g.join_bound h r l hr hl hd.symm ha (ir hr ha)

/-! ### A witness obtained by adjoining one leaf at a time -/

private def attains (s : Finset ℕ) (δ : ℕ) : Prop :=
  ∃ T : Tree, T.leaves.Nodup ∧ vs T = insert g.a s ∧ g.bound s.card ≤ g.save T + δ

private theorem grow {s t : Finset ℕ} {δ c : ℕ} (ht : t ⊆ range g.a) (hst : s ⊆ t)
    (hs : g.attains s δ)
    (hp : ∀ u, s ⊆ u → u ⊆ t → g.peak u.card ≤ g.mass (insert g.a u) + c) :
    g.attains t (δ + (t.card - s.card) * c) := by
  suffices h : ∀ b : Finset ℕ, Disjoint s b → s ∪ b ⊆ t →
      g.attains (s ∪ b) (δ + b.card * c) by
    simpa only [union_sdiff_of_subset hst, card_sdiff_of_subset hst] using
      h (t \ s) disjoint_sdiff_self_right (union_sdiff_of_subset hst).subset
  intro b
  induction b using Finset.induction_on with
  | empty => intros; simpa using hs
  | @insert v b hv ih =>
    intro hd hb
    rw [union_insert] at hb ⊢
    have hb' := (insert_subset_iff.mp hb).2
    have hs' : v ∉ s := fun h => disjoint_left.mp hd h (mem_insert_self ..)
    have hv' : v ∉ s ∪ b := by simp [hs', hv]
    have ha := mem_range.mp (ht (insert_subset_iff.mp hb).1)
    obtain ⟨T, hn, he, hsave⟩ := ih (disjoint_of_subset_right (subset_insert ..) hd) hb'
    have hnot : v ∉ vs T := by rw [he]; simp [ha.ne, hv']
    have hd' : Disjoint (vs T) (vs (.leaf v)) := by
      simpa [vs, Dendrogram.leaves] using hnot
    refine ⟨.node T (.leaf v), ?_, ?_, ?_⟩
    · simp only [Dendrogram.leaves, List.nodup_append, hn, List.nodup_singleton, true_and,
        List.mem_singleton]
      rintro x hx _ rfl rfl
      exact hnot (List.mem_toFinset.mpr hx)
    · change (T.leaves ++ [v]).toFinset = _
      simp [← show vs T = T.leaves.toFinset from rfl, he, insert_comm]
    · rw [g.save_node T (.leaf v) hd', he, card_insert_of_notMem hv', card_insert_of_notMem hv,
        Nat.succ_mul, bound, sum_range_succ]
      change g.bound (s ∪ b).card + _ ≤ g.save T + g.mass _ * 1 + _ + _
      have := hp _ subset_union_left hb'
      omega

private theorem complete (hy : g.yes) : DasguptaHierarchicalClusteringFeasible g.target := by
  obtain ⟨s, hs, hc, hm⟩ := hy
  let t := s ∪ (range g.a \ range g.n)
  have hn : range g.n ⊆ range g.a := range_mono (by unfold a; omega)
  have ht : t ⊆ range g.a := union_subset (hs.trans hn) sdiff_subset
  have hst : s ⊆ t := subset_union_left
  have h₀ : g.attains ∅ 0 := ⟨.leaf g.a, by simp [Dendrogram.leaves],
    by simp [vs, Dendrogram.leaves], by simp [bound]⟩
  have h₁ := g.grow (c := g.loss) (hs.trans hn) (empty_subset _) h₀
    (fun _ _ hu => g.near (hu.trans (hs.trans hn)))
  have h₂ := g.grow (c := 0) ht hst h₁ (by
    intro u hsu hut
    have he : g.real u = s := by
      ext v
      refine ⟨fun hv => ?_, fun hv => mem_filter.mpr ⟨hsu hv, mem_range.mp (hs hv)⟩⟩
      obtain ⟨hvu, hvn⟩ := mem_filter.mp hv
      exact (mem_union.mp (hut hvu)).resolve_right fun hh =>
        (mem_sdiff.mp hh).2 (mem_range.mpr hvn)
    have := g.mass_eq (hut.trans ht)
    rw [he, hc, hm] at this
    unfold peak
    nlinarith only [this])
  obtain ⟨T, hT, he, hsave⟩ := g.grow (c := g.loss) (Subset.refl _) ht h₂
    (fun _ _ hu => g.near hu)
  have hd : Disjoint s (range g.a \ range g.n) := disjoint_left.mpr fun _ hv hh =>
    (mem_sdiff.mp hh).2 (hs hv)
  have hcard : t.card = s.card + (g.a - g.n) := by
    rw [show t = _ from rfl, card_union_of_disjoint hd, card_sdiff_of_subset hn,
      card_range, card_range]
  have hle := card_le_card hs
  rw [card_range] at hle
  have hn' : g.n ≤ g.a := by unfold a; omega
  have hδ : s.card + (g.a - t.card) = g.n := by omega
  simp only [card_empty, Nat.sub_zero, zero_add, Nat.mul_zero, add_zero, card_range,
    ← Nat.add_mul, hδ] at hsave
  rw [← range_add_one] at he
  have hp : T.leaves.Perm (List.range (g.a + 1)) := by
    apply (List.perm_ext_iff_of_nodup hT List.nodup_range).mpr
    intro v
    change T.leaves.toFinset = _ at he
    rw [← List.mem_toFinset, he, mem_range, List.mem_range]
  exact ⟨T, hp, (g.cost_iff T hp).mpr hsave⟩

private theorem correct :
    dasguptaHierarchicalClusteringDec (bitEncode g.target) = true ↔ g.yes := by
  simp only [dasguptaHierarchicalClusteringDec, bitDecode_bitEncode, decide_eq_true_eq,
    g.wf, true_and]
  refine ⟨?_, g.complete⟩
  rintro ⟨T, hp, hcost⟩
  change T.leaves.Perm (List.range (g.a + 1)) at hp
  have he : vs T = range (g.a + 1) := by ext; simp [vs, hp.mem_iff]
  have hlen := hp.length_eq.trans List.length_range
  by_contra hn
  have hs := g.sound hn T ⟨List.nodup_range.perm hp.symm, he.subset⟩ (by simp [he])
  rw [hlen, Nat.add_sub_cancel] at hs
  have := (g.cost_iff T hp).mp hcost
  have : g.slack < g.a := by unfold a; omega
  omega

/-! ### Relating missing edges to CLIQUE -/

private theorem miss_zero (s : Finset ℕ) :
    g.miss s = 0 ↔ ∀ u ∈ s, ∀ v ∈ s, u < v → (u, v) ∈ g.es := by
  simp [miss]

private theorem clique_iff (k n : ℕ) (bits : Bits) (hb : bits.length = (pairs n).length) :
    cliqueDec (encodeKG k n bits) = true ↔ (Input.mk n k (edgesOfBits n bits)).yes := by
  rw [cliqueDec, kgDec_encodeKG_eq_true, and_iff_right hb, exists_natClique_iff]
  simp only [yes, miss_zero]
  constructor
  · rintro ⟨s, hs, hc, he⟩
    exact ⟨s, fun x hx => mem_range.mpr (hs x hx), hc, fun u hu v hv huv =>
      (mem_edges hb huv (hs v hv)).mpr (he u hu v hv huv)⟩
  · rintro ⟨s, hs, hc, he⟩
    exact ⟨s, fun x hx => mem_range.mp (hs hx), hc, fun u hu v hv huv =>
      (mem_edges hb huv (mem_range.mp (hs hv))).mp (he u hu v hv huv)⟩

/-! ### Unary bounds and arithmetic for the weighted graph -/

open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyScan polyDelimit)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Computability (decode_encodeNat)

private theorem unaryCond {p : Bits → Prop} [DecidablePred p] {n m : Bits → ℕ}
    (hp : IsPolyTime fun x => decide (p x)) (hn : Unary n) (hm : Unary m) :
    Unary fun x => if p x then n x else m x := by
  unfold Unary
  convert polyIte hp hn hm using 2 with x
  simp only [decide_eq_true_eq]
  split <;> rfl

private theorem unarySum {n : Bits → ℕ} (hn : Unary n) {f : Bits → ℕ → ℕ}
    (hf : Unary fun s => f (afterFrame s) (firstFrame s).length) :
    Unary fun x => ∑ i ∈ range (n x), f x i := by
  unfold Unary
  convert UnaryGraph.polyRange hn (f := fun x i => List.replicate (f x i) true) hf using 2 with x
  change List.replicate (∑ i ∈ range (n x), f x i) true = _
  generalize n x = k
  induction k <;> simp [List.range_succ, sum_range_succ, List.replicate_add, *]

/-! ### Serializing the weighted graph -/

private theorem polyLt {n m : Bits → ℕ} (hn : Unary n) (hm : Unary m) :
    IsPolyTime fun x => decide (n x < m x) := by
  simpa only [BinaryNatEncoding.bitEncode_nat, decode_encodeNat] using polyNatLt hn.binary hm.binary

private theorem polyEq {n m : Bits → ℕ} (hn : Unary n) (hm : Unary m) :
    IsPolyTime fun x => decide (n x = m x) := by
  simpa only [BinaryNatEncoding.bitEncode_nat, decode_encodeNat] using polyNatEq hn.binary hm.binary

private structure Readable (G : Bits → Input) : Prop where
  n : Unary fun x => (G x).n
  k : Unary fun x => (G x).k
  es : IsPolyTime fun x => bitEncode (G x).es

namespace Readable

variable {G : Bits → Input}

private theorem lift (h : Readable G) : Readable fun x => G (afterFrame x) :=
  ⟨h.n.lift, h.k.lift, polyAfterFrame.comp h.es⟩

private theorem slack (h : Readable G) : Unary fun x => (G x).slack :=
  h.n.mul ((h.k.mul h.k).add (((Unary.const 2).mul h.n).mul h.n))

private theorem a (h : Readable G) : Unary fun x => (G x).a :=
  (h.n.add h.slack).add (.const 1)

private theorem size (h : Readable G) : Unary fun x => (G x).a + 1 := h.a.add (.const 1)

private theorem heavy (h : Readable G) : Unary fun x => (G x).heavy :=
  ((((Unary.const 4).mul h.size).mul h.size).mul h.size).add (.const 1)

private theorem weight (h : Readable G) {u v : Bits → ℕ} (hu : Unary u) (hv : Unary v) :
    Unary fun x => (G x).w (u x) (v x) := by
  unfold w
  have hedge := unaryCond (polyMem hu hv h.es) (.const 2) (.const 1)
  exact unaryCond (polyLt hu hv) (unaryCond (polyEq hv h.a)
    ((h.heavy.add (.const 2)).add (unaryCond (polyLt hu h.n) ((Unary.const 2).mul h.k) (.const 1)))
    (unaryCond (polyLt hv h.n) hedge (.const 4))) (.const 0)

private theorem total (h : Readable G) : Unary fun x => (G x).mass (range ((G x).a + 1)) := by
  unfold mass
  apply unarySum h.size
  apply unarySum h.lift.size
  exact h.lift.lift.weight (Unary.length polyFirstFrame).lift (Unary.length polyFirstFrame)

private theorem budget (h : Readable G) : Unary fun x => (G x).bound (G x).a := by
  unfold bound
  apply unarySum h.a
  have hi := Unary.length polyFirstFrame
  exact (((h.lift.heavy.add (.const 1)).mul hi).add (((Unary.const 2).mul hi).mul hi)).add
    (h.lift.k.mul h.lift.k)

private def emit (g : Input) (u v : ℕ) :=
  if decide (u < v) then delimit (bitEncode (u, v, g.w u v)) else []

private theorem serialize (g : Input) : bitEncode g.edgeList =
    (List.range (g.a + 1)).flatMap fun i => (List.range (g.a + 1)).flatMap (emit g i) := by
  let ps := List.range (g.a + 1) ×ˢ List.range (g.a + 1)
  have he : ps.flatMap (fun e => emit g e.1 e.2) =
      (List.range (g.a + 1)).flatMap fun i => (List.range (g.a + 1)).flatMap (emit g i) := by
    simp only [ps, SProd.sprod, List.product, List.flatMap_assoc, List.flatMap_map]
  rw [← he]
  change bitEncode ((ps.filter fun p => p.1 < p.2).map fun p => (p.1, p.2, g.w p.1 p.2)) = _
  induction ps with
  | nil => rfl
  | cons e l ih =>
    rw [List.filter_cons, List.flatMap_cons]
    unfold emit
    split
    · rw [List.map_cons]
      exact congrArg (fun z => delimit (bitEncode (e.1, e.2, g.w e.1 e.2)) ++ z) ih
    · exact ih

private theorem edges (h : Readable G) : IsPolyTime fun x => bitEncode (G x).edgeList := by
  simp_rw [serialize]
  apply UnaryGraph.polyRange h.size
  apply UnaryGraph.polyRange h.lift.size
  have hv := Unary.length polyFirstFrame
  have hu := hv.lift
  exact polyIte (polyLt hu hv) ((polyPack hu.binary
    (polyPack hv.binary (h.lift.lift.weight hu hv).binary)).comp polyDelimit) (polyConst [])

private theorem output (h : Readable G) : IsPolyTime fun x => bitEncode (G x).target :=
  polyPack h.size.binary (polyPack h.edges
    (UnaryClique.Unary.sub
      (a := fun x => (G x).mass (range ((G x).a + 1)) * ((G x).a + 1) + (G x).slack)
      (b := fun x => (G x).bound (G x).a) ((h.total.mul h.size).add h.slack) h.budget).binary)

end Readable

/-! ### Composition with the SAT reduction -/

private def readGraph (x : Bits) : Input :=
  ⟨(firstFrame (header (afterFrame (header x)))).length, (firstFrame (header x)).length,
    sourceEdges x⟩

private theorem readable : Readable readGraph := by
  have hh : IsPolyTime header := polyScan _ _ _
  exact ⟨Unary.length (((hh.comp polyAfterFrame).comp hh).comp polyFirstFrame),
    Unary.length (hh.comp polyFirstFrame), polySourceEdges⟩

private def convertGraph (x : Bits) := bitEncode (readGraph x).target

private theorem convert_correct (k n : ℕ) (bits : Bits) (hb : bits.length = (pairs n).length) :
    cliqueDec (encodeKG k n bits) = dasguptaHierarchicalClusteringDec
      (convertGraph (encodeKG k n bits)) := by
  rw [Bool.eq_iff_iff, clique_iff k n bits hb, convertGraph, correct]
  simp only [readGraph, sourceEdges, decodeKG_encodeKG, hb, ↓reduceIte]
  simp only [encodeKG, header_unary, firstFrame_delimit, afterFrame_delimit, List.length_replicate]

end Input

/-- **SAT reduces to HIERARCHICAL CLUSTERING with Dasgupta's cost.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Dasgupta (2016), Section 4. -/
public theorem satDec_polyManyOneRed_dasguptaHierarchicalClustering :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec dasguptaHierarchicalClusteringDec :=
  UnaryClique.polyManyOneRed_of_convertGraph Input.convertGraph Input.readable.output
    Input.convert_correct

end MetaMathlibExt.Complexity.NPComplete.DasguptaHierarchicalClustering
