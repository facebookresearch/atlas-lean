/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.SackinIndex
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import MathlibExt.Combinatorics.SimpleGraph.TreewidthDuality

/-! # Leaf depths of Sackin-minimal binary trees -/

open scoped BigOperators
open WantedExt.Biology.SackinIndexWanted
open MetaMathlibExt.TreewidthDuality (ParentTree)

namespace Domains.Biology.Phylogenetics.SackinMinimum

set_option autoImplicit false

private theorem mem_children_iff {T : RootedTreeRep} {u v : Fin T.vertexCount} :
    v ∈ children T.graph T.root u ↔ T.graph.Adj u v ∧ depth T v = depth T u + 1 := by
  classical
  simp [children, depth]

private theorem mem_leaves_iff {T : RootedTreeRep} {v : Fin T.vertexCount} :
    v ∈ leaves T ↔ children T.graph T.root v = ∅ := by
  classical
  simp [leaves]

private noncomputable abbrev parentTree (T : RootedTreeRep) : ParentTree where
  Node := Fin T.vertexCount
  root := T.root
  parent v := if h : v = T.root then T.root else
    (SimpleGraph.exists_parent T.isTree.connected h).choose
  depth := depth T
  fixed := dite_eq_left rfl
  down v hv := by
    rw [dite_eq_right hv]
    exact Nat.lt_of_succ_le (SimpleGraph.exists_parent T.isTree.connected hv).choose_spec.2.le

private theorem parentTree_graph (T : RootedTreeRep) : (parentTree T).graph = T.graph := by
  have hadj (v : Fin T.vertexCount) (h : v ≠ T.root) :
      T.graph.Adj v ((parentTree T).parent v) := by
    simpa only [parentTree, dite_eq_right h] using
      (SimpleGraph.exists_parent T.isTree.connected h).choose_spec.1
  have hle : (parentTree T).graph ≤ T.graph := by
    intro u v huv
    rw [ParentTree.graph, SimpleGraph.fromRel_adj] at huv
    obtain ⟨hne, e | e⟩ := huv
    · by_cases hu : u = T.root
      · have : u = v := by simpa [parentTree, hu] using e
        exact (hne this).elim
      · exact e ▸ hadj u hu
    · by_cases hv : v = T.root
      · have : v = u := by simpa [parentTree, hv] using e
        exact (hne this.symm).elim
      · exact e ▸ (hadj v hv).symm
  exact le_antisymm hle ((SimpleGraph.isTree_iff_minimal_connected.mp T.isTree).2
    (parentTree T).isTree.connected hle)

private theorem eq_parent_of_mem_children {T : RootedTreeRep} {u v : Fin T.vertexCount}
    (h : v ∈ children T.graph T.root u) : (parentTree T).parent v = u := by
  obtain ⟨huv, hd⟩ := mem_children_iff.mp h
  rw [← parentTree_graph T, ParentTree.graph, SimpleGraph.fromRel_adj] at huv
  obtain ⟨hne, e | e⟩ := huv
  · have hu : u ≠ T.root := fun hu => hne (by simpa [parentTree, hu] using e)
    have hlt := (parentTree T).down u hu
    change depth T ((parentTree T).parent u) < depth T u at hlt
    rw [e] at hlt
    omega
  · exact e

private def weight (k d : ℕ) : ℚ := (2 : ℚ) ^ ((k : ℤ) - d)

private theorem weight_succ (k d : ℕ) : 2 * weight k (d + 1) = weight k d := by
  unfold weight
  have he : (k : ℤ) - d = 1 + ((k : ℤ) - ((d + 1 : ℕ) : ℤ)) := by omega
  rw [he, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one]

private theorem sum_weight (T : RootedTreeRep)
    (hT : ∀ v, (children T.graph T.root v).card ≤ 2) (k : ℕ) :
    ∑ x ∈ leaves T, weight k (depth T x) = (2 : ℚ) ^ k := by
  classical
  let C := children T.graph T.root
  have hroot (u : Fin T.vertexCount) : T.root ∉ C u := by
    intro h
    have hd := (mem_children_iff.mp h).2
    simp [depth] at hd
  have hcover : Finset.univ.biUnion C = Finset.univ.erase T.root := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨u, h⟩ hv
      exact hroot u (hv ▸ h)
    · intro hv
      obtain ⟨u, h, hd⟩ := SimpleGraph.exists_parent T.isTree.connected hv
      exact ⟨u, mem_children_iff.mpr ⟨h.symm, hd.symm⟩⟩
  have hdisj : (↑(Finset.univ : Finset (Fin T.vertexCount)) : Set _).PairwiseDisjoint C := by
    intro u _ v _ huv
    exact Finset.disjoint_left.mpr fun _ hu hv =>
      huv ((eq_parent_of_mem_children hu).symm.trans (eq_parent_of_mem_children hv))
  let w := fun v => weight k (depth T v)
  have hchild (u : Fin T.vertexCount) :
      ∑ v ∈ C u, w v = if u ∉ leaves T then w u else 0 := by
    by_cases hu : u ∈ leaves T
    · simp [hu, mem_leaves_iff.mp hu, C]
    · have hc : (C u).card = 2 := by
        rcases T.noUnary u with h0 | h2
        · exact (hu (mem_leaves_iff.mpr (Finset.card_eq_zero.mp h0))).elim
        · exact le_antisymm (hT u) h2
      have hh : ∀ v ∈ C u, w v = weight k (depth T u + 1) := by
        intro v hv
        exact congrArg (weight k) (mem_children_iff.mp hv).2
      rw [Finset.sum_congr rfl hh, Finset.sum_const, hc, ite_eq_left hu, nsmul_eq_mul]
      exact weight_succ k (depth T u)
  have hs : (∑ v ∈ Finset.univ.erase T.root, w v) = ∑ u ∈ Finset.univ \ leaves T, w u := by
    rw [← hcover, Finset.sum_biUnion hdisj, Finset.sum_congr rfl (fun u _ => hchild u)]
    rw [← Finset.sum_filter]
    congr 1
    ext
    simp
  have ha := Finset.sum_erase_add Finset.univ w (Finset.mem_univ T.root)
  have hb := Finset.sum_sdiff (Finset.subset_univ (leaves T)) (f := w)
  have he : w T.root = (2 : ℚ) ^ k := by simp [w, weight, depth, zpow_natCast]
  rw [hs, he] at ha
  linarith

private theorem log_parent {i : ℕ} (hi : i ≠ 0) :
    Nat.log 2 ((i - 1) / 2 + 1) + 1 = Nat.log 2 (i + 1) := by
  rw [show (i - 1) / 2 + 1 = (i + 1) / 2 by omega,
    ← Nat.log_of_one_lt_of_le (by decide : 1 < 2) (show 2 ≤ i + 1 by omega)]

private abbrev heap (m : ℕ) : ParentTree where
  Node := Fin (2 * m + 1)
  root := 0
  parent v := ⟨(v.val - 1) / 2, by have := v.isLt; omega⟩
  depth v := Nat.log 2 (v.val + 1)
  fixed := by apply Fin.ext; simp
  down v hv := by
    have hi : v.val ≠ 0 := fun h => hv (Fin.ext h)
    exact (Nat.lt_succ_self _).trans_eq (log_parent hi)

private theorem heap_parent_depth (m : ℕ) (v : (heap m).Node) (hv : v ≠ (heap m).root) :
    (heap m).depth ((heap m).parent v) + 1 = (heap m).depth v :=
  log_parent fun h => hv (Fin.ext h)

private theorem heap_dist (m : ℕ) (v : (heap m).Node) :
    (heap m).graph.dist (heap m).root v = (heap m).depth v := by
  let F := heap m
  have hzero : F.depth F.root = 0 := by simp [F]
  have hstep {u w : F.Node} (hne : u ≠ w) (he : F.parent u = w) :
      F.depth w + 1 = F.depth u := by
    have hu : u ≠ F.root := by
      rintro rfl
      exact hne (F.fixed.symm.trans he)
    rw [← he]
    exact heap_parent_depth m u hu
  apply le_antisymm
  · suffices h : ∀ d (u : F.Node), F.depth u = d → F.graph.dist F.root u ≤ F.depth u by
      exact h _ v rfl
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro u hd
      by_cases hu : u = F.root
      · simp [hu, hzero]
      · have ht := F.isTree.connected.dist_triangle (u := F.root) (v := F.parent u) (w := u)
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr (F.adj_parent hu).symm] at ht
        have hlt : F.depth (F.parent u) < d := hd ▸ F.down u hu
        calc
          _ ≤ F.graph.dist F.root (F.parent u) + 1 := ht
          _ ≤ F.depth (F.parent u) + 1 := Nat.add_le_add_right (ih _ hlt _ rfl) 1
          _ = F.depth u := heap_parent_depth m u hu
  · have bound {u w : F.Node} (p : F.graph.Walk u w) : F.depth w ≤ F.depth u + p.length := by
      induction p with
      | nil => simp
      | @cons u w z e p ih =>
        rw [ParentTree.graph, SimpleGraph.fromRel_adj] at e
        obtain ⟨hne, he | he⟩ := e
        · have := hstep hne he
          simp only [SimpleGraph.Walk.length_cons]
          omega
        · have := hstep hne.symm he
          simp only [SimpleGraph.Walk.length_cons]
          omega
    obtain ⟨p, hp⟩ := F.isTree.connected.exists_walk_length_eq_dist F.root v
    simpa only [hp, hzero, zero_add] using bound p

private theorem heap_mem_children (m : ℕ) (v w : (heap m).Node) :
    w ∈ children (heap m).graph (heap m).root v ↔
      w.val = 2 * v.val + 1 ∨ w.val = 2 * v.val + 2 := by
  let F := heap m
  classical
  simp only [children, Finset.mem_filter, Finset.mem_univ, true_and, heap_dist m]
  rw [ParentTree.graph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨⟨hne, hp | hp⟩, hd⟩
    · have hv : v ≠ F.root := by rintro rfl; exact hne (F.fixed.symm.trans hp)
      have hr := heap_parent_depth m v hv
      change F.depth (F.parent v) + 1 = F.depth v at hr
      change F.depth w = F.depth v + 1 at hd
      rw [hp] at hr
      omega
    · have hw : w.val ≠ 0 := by
        intro hw
        have hw' : w = F.root := Fin.ext hw
        apply hne
        calc
          v = F.parent w := hp.symm
          _ = w := by rw [hw']; exact F.fixed
      have h := congrArg Fin.val hp
      change (w.val - 1) / 2 = v.val at h
      omega
  · intro h
    have hw : w ≠ F.root := fun he => by
      have hh := congrArg Fin.val he
      change w.val = 0 at hh
      omega
    have hp : F.parent w = v := Fin.ext (by change (w.val - 1) / 2 = v.val; omega)
    have hn : v ≠ w := fun he => by
      have hh := congrArg Fin.val he
      omega
    have hd := heap_parent_depth m w hw
    rw [hp] at hd
    exact ⟨⟨hn, Or.inr hp⟩, hd.symm⟩

private theorem heap_card_children (m : ℕ) (v : (heap m).Node) :
    (children (heap m).graph (heap m).root v).card = if v.val < m then 2 else 0 := by
  classical
  by_cases hv : v.val < m
  · let a : (heap m).Node := ⟨2 * v.val + 1, by omega⟩
    let b : (heap m).Node := ⟨2 * v.val + 2, by omega⟩
    have he : children (heap m).graph (heap m).root v = {a, b} := by
      ext w
      simpa only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] using
        (heap_mem_children m v w)
    rw [he, ite_eq_left hv, Finset.card_pair]
    intro h
    have hh := congrArg Fin.val h
    change 2 * v.val + 1 = 2 * v.val + 2 at hh
    omega
  · have he : children (heap m).graph (heap m).root v = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w h
      have := (heap_mem_children m v w).mp h
      have hw : w.val < 2 * m + 1 := w.isLt
      omega
    simp [he, hv]

private abbrev heapRep (m : ℕ) : RootedTreeRep where
  vertexCount := 2 * m + 1
  graph := (heap m).graph
  root := (heap m).root
  isTree := (heap m).isTree
  noUnary v := by rw [heap_card_children]; split <;> simp

private theorem balanced_witness {n : ℕ} (hn : 1 ≤ n) :
    ∃ U : RootedTreeRep, (leaves U).card = n ∧
      (∀ v, (children U.graph U.root v).card ≤ 2) ∧
      ∀ x ∈ leaves U, depth U x = Nat.clog 2 n ∨ depth U x + 1 = Nat.clog 2 n := by
  let m := n - 1
  let U := heapRep m
  have hh : m + 1 = n := by omega
  have hleaf : leaves U = Finset.Ici (⟨m, by omega⟩ : Fin (2 * m + 1)) := by
    ext x
    rw [mem_leaves_iff, ← Finset.card_eq_zero]
    change (children (heap m).graph (heap m).root x).card = 0 ↔ _
    rw [heap_card_children]
    simp only [Finset.mem_Ici, Fin.le_def]
    by_cases h : x.val < m <;> simp [h, Nat.not_le_of_lt]; omega
  refine ⟨U, by rw [hleaf, Fin.card_Ici]; change 2 * m + 1 - m = n; omega, ?_, ?_⟩
  · intro v
    change (children (heap m).graph (heap m).root v).card ≤ 2
    rw [heap_card_children]
    split <;> omega
  · intro x hx
    rw [hleaf, Finset.mem_Ici, Fin.le_def] at hx
    change m ≤ x.val at hx
    have hx' : x.val < 2 * m + 1 := x.isLt
    have hhi : x.val + 1 < 2 ^ (Nat.clog 2 n + 1) := by
      have hp := Nat.le_pow_clog (by decide : 1 < 2) n
      rw [pow_succ]
      omega
    have hlo : Nat.clog 2 n ≤ Nat.log 2 (x.val + 1) + 1 :=
      Nat.clog_le_of_le_pow ((show n ≤ x.val + 1 by omega).trans
        (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le)
    have hlt := Nat.log_lt_of_lt_pow (by omega : x.val + 1 ≠ 0) hhi
    change (heap m).graph.dist (heap m).root x = _ ∨
      (heap m).graph.dist (heap m).root x + 1 = _
    rw [heap_dist]
    change Nat.log 2 (x.val + 1) = _ ∨ Nat.log 2 (x.val + 1) + 1 = _
    omega

private theorem two_add_le_pow (r : ℕ) :
    (r : ℚ) + 2 ≤ (2 : ℚ) ^ (r + 1) ∧
      ((r : ℚ) + 2 = (2 : ℚ) ^ (r + 1) ↔ r = 0) := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    have h : (r : ℚ) + 1 + 2 < (2 : ℚ) ^ (r + 1) * 2 := by
      have hr : 0 ≤ (r : ℚ) := by positivity
      linarith [ih.1]
    push_cast
    rw [pow_succ' _ (r + 1), mul_comm 2]
    exact ⟨h.le, by simp [ne_of_lt h]⟩

private theorem weight_spec (k d : ℕ) :
    (k : ℚ) + 1 ≤ d + weight k d ∧
      ((k : ℚ) + 1 = d + weight k d ↔ d = k ∨ d + 1 = k) := by
  rcases lt_trichotomy d k with h | rfl | h
  · obtain ⟨r, hr⟩ : ∃ r : ℕ, k = d + (r + 1) := ⟨k - d - 1, by omega⟩
    subst k
    have he : weight (d + (r + 1)) d = (2 : ℚ) ^ (r + 1) := by
      unfold weight
      rw [show ((d + (r + 1) : ℕ) : ℤ) - d = ((r + 1 : ℕ) : ℤ) by omega, zpow_natCast]
    rw [he]
    push_cast
    obtain ⟨hle, heq⟩ := two_add_le_pow r
    refine ⟨by linarith, ?_⟩
    have hh : ((d : ℚ) + ((r : ℚ) + 1) + 1 = (d : ℚ) + (2 : ℚ) ^ (r + 1)) ↔
        (r : ℚ) + 2 = (2 : ℚ) ^ (r + 1) := by constructor <;> intro h <;> linarith
    rw [hh, heq]
    omega
  · simp [weight]
  · have hle : (k : ℚ) + 1 ≤ d := by exact_mod_cast (show k + 1 ≤ d by omega)
    have hw : 0 < weight k d := zpow_pos (by norm_num) _
    have hlt : (k : ℚ) + 1 < d + weight k d := by linarith
    exact ⟨hlt.le, by simp [ne_of_lt hlt, h.ne', (show d + 1 ≠ k by omega)]⟩

private theorem cost_spec {T : RootedTreeRep}
    (hT : ∀ v, (children T.graph T.root v).card ≤ 2) (k : ℕ) :
    ((leaves T).card : ℚ) * ((k : ℚ) + 1) ≤
      (sackinIndex.1 (Quotient.mk rootedTreeSetoid T) : ℚ) + (2 : ℚ) ^ k ∧
    (((leaves T).card : ℚ) * ((k : ℚ) + 1) =
      (sackinIndex.1 (Quotient.mk rootedTreeSetoid T) : ℚ) + (2 : ℚ) ^ k ↔
      ∀ x ∈ leaves T, depth T x = k ∨ depth T x + 1 = k) := by
  classical
  let f := fun x => (depth T x : ℚ) + weight k (depth T x)
  let c : ℚ := k + 1
  have hf : (∑ x ∈ leaves T, f x) =
      (sackinIndex.1 (Quotient.mk rootedTreeSetoid T) : ℚ) + (2 : ℚ) ^ k := by
    simp only [f, Finset.sum_add_distrib, sum_weight T hT, sackinIndex.2, Nat.cast_sum]
  have hc : (∑ _x ∈ leaves T, c) = ((leaves T).card : ℚ) * ((k : ℚ) + 1) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [← hf, ← hc]
  have hle (x : Fin T.vertexCount) : c ≤ f x := (weight_spec k (depth T x)).1
  refine ⟨Finset.sum_le_sum (fun x _ => hle x), ?_⟩
  constructor
  · intro h x hx
    apply (weight_spec k (depth T x)).2.mp
    apply le_antisymm (hle x)
    by_contra! hlt
    exact (Finset.sum_lt_sum (fun y _ => hle y) ⟨x, hx, hlt⟩).ne h
  · intro h
    exact Finset.sum_congr rfl fun x hx => (weight_spec k (depth T x)).2.mpr (h x hx)

private theorem card_eq_pow_of_depth {T : RootedTreeRep}
    (hT : ∀ v, (children T.graph T.root v).card ≤ 2) {d : ℕ}
    (hd : ∀ x ∈ leaves T, depth T x = d) : (leaves T).card = 2 ^ d := by
  have h := sum_weight T hT d
  have he (x : Fin T.vertexCount) (hx : x ∈ leaves T) : weight d (depth T x) = 1 := by
    simp [hd x hx, weight]
  rw [Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

/-- A rooted binary tree with `n ≥ 1` leaves minimises the Sackin index among rooted binary
 trees with `n` leaves in exactly two cases, with `k = Nat.clog 2 n` the ceiling of the base-two
 logarithm of `n`: either `n = 2^k` and every leaf has depth `k`, or `n < 2^k` and the set of
 leaf depths is `{k - 1, k}`. Binary means every vertex has at most two children, since
 `RootedTreeRep` excludes unary vertices. The criterion uses representatives of root-preserving
 isomorphism classes.

Source: [M. Fischer, *Extremal values of the Sackin tree balance index*
(Section 3.1, Theorem 2, p. 525)][fischer2021extremalsackin] (not read; unverified). -/
public theorem sackinIndex_minimal_iff_leaf_depths (T : RootedTreeRep) {n : ℕ} (hn : 1 ≤ n)
    (hcard : (leaves T).card = n) (hT : ∀ v, (children T.graph T.root v).card ≤ 2) :
    let k := Nat.clog 2 n
    (∀ U : RootedTreeRep, (leaves U).card = n → (∀ v, (children U.graph U.root v).card ≤ 2) →
      sackinIndex.1 (Quotient.mk rootedTreeSetoid T) ≤
        sackinIndex.1 (Quotient.mk rootedTreeSetoid U)) ↔
    (n = 2 ^ k ∧ ∀ x ∈ leaves T, depth T x = k) ∨
      (n < 2 ^ k ∧ (leaves T).image (depth T) = {k - 1, k}) := by
  classical
  dsimp only
  let k := Nat.clog 2 n
  have ht := cost_spec hT k
  rw [hcard] at ht
  have hmin : (∀ U : RootedTreeRep, (leaves U).card = n →
      (∀ v, (children U.graph U.root v).card ≤ 2) →
      sackinIndex.1 (Quotient.mk rootedTreeSetoid T) ≤
        sackinIndex.1 (Quotient.mk rootedTreeSetoid U)) ↔
      ∀ x ∈ leaves T, depth T x = k ∨ depth T x + 1 = k := by
    constructor
    · intro h
      obtain ⟨U, hU, hbin, hnear⟩ := balanced_witness hn
      have he := (cost_spec hbin k).2.mpr hnear
      rw [hU] at he
      have hle := h U hU hbin
      apply ht.2.mp (le_antisymm ht.1 ?_)
      rw [he]
      gcongr
    · intro h U hU hbin
      have hle := (cost_spec hbin k).1
      rw [hU, ht.2.mpr h] at hle
      exact_mod_cast (le_of_add_le_add_right hle)
  rw [hmin]
  have hpow : n ≤ 2 ^ k := Nat.le_pow_clog (by decide) n
  have hk (h : n < 2 ^ k) : 0 < k := by
    by_contra! hzero
    rw [Nat.eq_zero_of_le_zero hzero, pow_zero] at h
    omega
  constructor
  · intro h
    rcases hpow.eq_or_lt with he | hlt
    · refine Or.inl ⟨he, fun x hx => (h x hx).resolve_right ?_⟩
      intro hshort
      have weight_two {d : ℕ} (hd : d + 1 = k) : weight k d = 2 := by
        rw [weight, show (k : ℤ) - d = 1 by omega, zpow_one]
      have hpoint (y : Fin T.vertexCount) (hy : y ∈ leaves T) : 1 ≤ weight k (depth T y) := by
        rcases h y hy with hd | hd
        · simp [hd, weight]
        · rw [weight_two hd]; norm_num
      have hstrict := Finset.sum_lt_sum hpoint
        ⟨x, hx, by rw [weight_two hshort]; norm_num⟩
      rw [sum_weight T hT, Finset.sum_const, nsmul_eq_mul, mul_one, hcard, he, Nat.cast_pow,
        Nat.cast_ofNat] at hstrict
      exact (lt_irrefl _ hstrict).elim
    · refine Or.inr ⟨hlt, Finset.Subset.antisymm ?_ ?_⟩
      · intro d hd
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases h x hx with he | he
        · exact Or.inr he
        · exact Or.inl (by omega)
      · intro d hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl
        · by_contra hnot
          have he := card_eq_pow_of_depth hT (d := k) fun x hx => by
            rcases h x hx with hxk | hxk
            · exact hxk
            · exact (hnot (Finset.mem_image.mpr ⟨x, hx, by omega⟩)).elim
          omega
        · by_contra hnot
          have he := card_eq_pow_of_depth hT (d := k - 1) fun x hx => by
            rcases h x hx with hxk | hxk
            · exact (hnot (Finset.mem_image.mpr ⟨x, hx, hxk⟩)).elim
            · omega
          have hn' : 1 < n := by
            by_contra! hsmall
            exact (Nat.ne_of_gt (hk hlt)) (Nat.clog_of_right_le_one hsmall 2)
          have hlt' := Nat.pow_pred_clog_lt_self 2 hn'
          change 2 ^ (k - 1) < n at hlt'
          omega
  · rintro (⟨_, h⟩ | ⟨hlt, h⟩) x hx
    · exact Or.inl (h x hx)
    · have hm : depth T x ∈ (leaves T).image (depth T) := Finset.mem_image.mpr ⟨x, hx, rfl⟩
      rw [h] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      have := hk hlt
      omega

end Domains.Biology.Phylogenetics.SackinMinimum
