/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TreeDiet

/-!
# The separation lemma for the tree-diet coloring

Let `T` be a rooted tree of bags (`RootedBagTree`) whose bags containing each vertex are
connected (`IsConnectedOccurrences`), and let `col` be a valid coloring of `T`
(`IsValidColoring`, the rules (R1)–(R4)). Marchand, Ponty and Bulteau observe that the green
occurrences of each vertex then form a connected subtree, and deduce their Lemma 1: when the root's
bag is empty, every realizable edge `e` lies in exactly one set `count(C|P, C|X)` over the nodes
`X ≠ 0` with parent `P`, namely at the root of the subtree in which both ends of `e` are green.

## Main results

* `IsValidColoring.isConnectedOccurrences_greenTree`: if `T` has connected occurrences, the green
  tree of every valid coloring `col` of `T` has connected occurrences;
* `existsUnique_mem_count`: the separation lemma (Lemma 1). If `T` has connected occurrences and
  an empty root bag, `col` is a valid coloring of `T` and `e` is an edge of a graph `G`
  realizable under `col`, there is exactly one node `j ≠ 0` with
  `e ∈ count G (restrict col (parent j)) (restrict col j)`, and every node whose bag has both
  ends of `e` green lies in the subtree of `j`.

## Implementation notes

Upward paths are the iterates `parent^[m] i`; `mem_subtree_iff` drops the bound `m ≤ n` from
`subtree`. A *top* of a vertex `v` is a node `t` with `v ∈ bag t` such that `t = 0` or
`v ∉ bag (parent t)`; with connected occurrences, every node whose bag holds `v` lies in the
subtree of every top of `v` (`IsConnectedOccurrences.mem_subtree_of_mem`).

The colors along an upward path whose bags all hold a vertex `v` are stated for colorings valid in
the subtree of the path's upper end (`IsValidBelow`), as every valid coloring is
(`IsValidColoring.isValidBelow`). If `v` is not red at the lower end, it is red nowhere on the
path, by (R3) (`IsValidBelow.ne_red`); if moreover `v` is green at the upper end, it is green
everywhere on the path, by (R2) (`IsValidBelow.eq_green`). Two green occurrences of `v` joined by
such paths are joined by upward paths along which `v` is green (`IsValidBelow.exists_green_paths`):
where the two paths first meet at an orange occurrence of `v`, (R4) leaves only one child of it in
which `v` is not red.

The proof of Lemma 1 follows the source: the nodes where both ends `u`, `v` of `e` are green form
a connected subtree, and its top `j` is not the root, whose bag is empty. A node `j'` with `e` in
its set `count` is a node of that subtree whose parent is not, so it is a top of `u` or of `v` in
the green tree, and `j` and `j'` lie in each other's subtrees.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, section "FPT algorithm": "Coloring formulation" and Lemma 1.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.TreeDiet

open Finset

namespace RootedBagTree

variable {V : Type*}

/-! ### Upward paths -/

section Paths

variable (T : RootedBagTree V)

-- The root is fixed by every iterate of the parent map.
theorem parent_iterate_zero (k : ℕ) : T.parent^[k] 0 = 0 :=
  Function.iterate_fixed T.parent_zero k

-- Each step up a path lowers the node's number by at least one, until the root.
theorem val_parent_iterate_le (k : ℕ) (i : Fin (T.n + 1)) :
    (T.parent^[k] i).val ≤ i.val - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases h : T.parent^[k] i = 0
    · rw [h, T.parent_zero, Fin.val_zero]
      omega
    · have := Fin.lt_def.1 (T.parent_lt _ h)
      omega

theorem parent_iterate_le (k : ℕ) (i : Fin (T.n + 1)) : T.parent^[k] i ≤ i := by
  have := T.val_parent_iterate_le k i
  rw [Fin.le_iff_val_le_val]
  omega

theorem parent_iterate_lt {k : ℕ} {i : Fin (T.n + 1)} (hk : 0 < k) (hi : i ≠ 0) :
    T.parent^[k] i < i := by
  have := T.val_parent_iterate_le k i
  have : i.val ≠ 0 := fun h => hi (Fin.ext h)
  rw [Fin.lt_def]
  omega

theorem parent_iterate_eq_zero {k : ℕ} {i : Fin (T.n + 1)} (h : i.val ≤ k) :
    T.parent^[k] i = 0 := by
  have := T.val_parent_iterate_le k i
  exact Fin.ext (by rw [Fin.val_zero]; omega)

-- Membership in a subtree, without the bound on the number of steps.
theorem mem_subtree_iff {i j : Fin (T.n + 1)} :
    j ∈ T.subtree i ↔ ∃ k : ℕ, T.parent^[k] j = i := by
  simp only [subtree, mem_filter, mem_univ, true_and]
  refine ⟨fun ⟨k, hk⟩ => ⟨k, hk⟩, fun ⟨k, hk⟩ => ?_⟩
  by_cases hkn : k ≤ T.n
  · exact ⟨⟨k, by omega⟩, hk⟩
  · refine ⟨⟨j.val, j.isLt⟩, ?_⟩
    have hj := j.isLt
    rw [← hk, T.parent_iterate_eq_zero (k := k) (by omega)]
    exact T.parent_iterate_eq_zero le_rfl

theorem mem_subtree_self (i : Fin (T.n + 1)) : i ∈ T.subtree i :=
  T.mem_subtree_iff.2 ⟨0, rfl⟩

theorem parent_iterate_mem_subtree {a m : ℕ} (hm : m ≤ a) (i : Fin (T.n + 1)) :
    T.parent^[m] i ∈ T.subtree (T.parent^[a] i) := by
  refine T.mem_subtree_iff.2 ⟨a - m, ?_⟩
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hm]

theorem mem_subtree_trans {i j k : Fin (T.n + 1)} (hj : j ∈ T.subtree i)
    (hk : k ∈ T.subtree j) : k ∈ T.subtree i := by
  obtain ⟨p, rfl⟩ := T.mem_subtree_iff.1 hj
  obtain ⟨q, rfl⟩ := T.mem_subtree_iff.1 hk
  exact T.mem_subtree_iff.2 ⟨p + q, Function.iterate_add_apply _ _ _ _⟩

theorem le_of_mem_subtree {i j : Fin (T.n + 1)} (h : j ∈ T.subtree i) : i ≤ j := by
  obtain ⟨k, rfl⟩ := T.mem_subtree_iff.1 h
  exact T.parent_iterate_le k j

theorem eq_of_mem_subtree_of_mem_subtree {i j : Fin (T.n + 1)} (hj : j ∈ T.subtree i)
    (hi : i ∈ T.subtree j) : i = j :=
  le_antisymm (T.le_of_mem_subtree hj) (T.le_of_mem_subtree hi)

-- Climbing from a node of a set of nodes while staying in it reaches a top of the set: a node of
-- the set that is the root or whose parent is not in the set.
theorem exists_top (P : Fin (T.n + 1) → Prop) :
    ∀ i, P i → ∃ k : ℕ, (∀ m ≤ k, P (T.parent^[m] i)) ∧
      (T.parent^[k] i = 0 ∨ ¬P (T.parent (T.parent^[k] i))) := by
  intro i
  induction i using WellFoundedLT.induction with
  | _ i ih =>
    intro hi
    by_cases h : i = 0 ∨ ¬P (T.parent i)
    · refine ⟨0, fun m hm => ?_, by simpa using h⟩
      obtain rfl : m = 0 := by omega
      simpa using hi
    · rw [not_or, not_not] at h
      obtain ⟨k, hk, htop⟩ := ih (T.parent i) (T.parent_lt i h.1) h.2
      refine ⟨k + 1, fun m hm => ?_, by rwa [Function.iterate_succ_apply]⟩
      rcases m with _ | m
      · simpa using hi
      · rw [Function.iterate_succ_apply]
        exact hk m (by omega)

end Paths

/-! ### Tops of the occurrences of a vertex -/

-- With connected occurrences, every node whose bag holds `v` lies in the subtree of every top of
-- `v`: a node `t` with `v ∈ bag t` that is the root or whose parent's bag does not hold `v`.
theorem IsConnectedOccurrences.mem_subtree_of_mem {T : RootedBagTree V}
    (hT : T.IsConnectedOccurrences) {v : V} {i t : Fin (T.n + 1)} (hi : v ∈ T.bag i)
    (ht : v ∈ T.bag t) (htop : t = 0 ∨ v ∉ T.bag (T.parent t)) : i ∈ T.subtree t := by
  obtain ⟨k, l, hkl, -, hl⟩ := hT v i t hi ht
  have hlt : T.parent^[l.val] t = t := by
    rcases Nat.eq_zero_or_pos l.val with h | h
    · rw [h]
      rfl
    · have hl1 : v ∈ T.bag (T.parent t) := by
        have hn := l.isLt
        simpa using hl ⟨1, by omega⟩ (Fin.le_iff_val_le_val.2 (show 1 ≤ l.val by omega))
      rw [htop.resolve_right (not_not.2 hl1), T.parent_iterate_zero]
  exact T.mem_subtree_iff.2 ⟨k, hkl.trans hlt⟩

/-! ### Restrictions and the sets `count` -/

theorem greens_restrict [DecidableEq V] [Fintype V] (T : RootedBagTree V)
    (col : Fin (T.n + 1) → V → Color) (i : Fin (T.n + 1)) :
    greens (T.restrict col i) = T.greenBag col i := by
  ext v
  rw [greens, Finset.mem_filter, greenBag, Finset.mem_filter, restrict]
  by_cases h : v ∈ T.bag i <;> simp [h]

theorem mem_count_restrict_iff [DecidableEq V] [Fintype V] (T : RootedBagTree V)
    (G : SimpleGraph V) [DecidableRel G.Adj] (col : Fin (T.n + 1) → V → Color)
    (i j : Fin (T.n + 1)) (e : Sym2 V) :
    e ∈ count G (T.restrict col i) (T.restrict col j) ↔
      e ∈ G.edgeFinset ∧ e ∈ (T.greenBag col j).sym2 ∧ e ∉ (T.greenBag col i).sym2 := by
  simp only [count, mem_filter, greens_restrict]

/-! ### Colors along upward paths -/

section Colors

variable [DecidableEq V] {T : RootedBagTree V} {col : Fin (T.n + 1) → V → Color}

theorem IsValidColoring.isValidBelow (hcol : T.IsValidColoring col) (i : Fin (T.n + 1)) :
    T.IsValidBelow col i :=
  fun j _ => ⟨fun _ => ⟨(hcol j).1, (hcol j).2.1, (hcol j).2.2.1⟩, (hcol j).2.2.2⟩

theorem IsValidBelow.mono {i j : Fin (T.n + 1)} (h : T.IsValidBelow col i)
    (hj : j ∈ T.subtree i) : T.IsValidBelow col j := by
  intro k hk
  refine ⟨fun hkj => (h k (T.mem_subtree_trans hj hk)).1 fun hki => hkj ?_,
    (h k (T.mem_subtree_trans hj hk)).2⟩
  subst hki
  exact T.eq_of_mem_subtree_of_mem_subtree hj hk

-- The rules (R1)–(R3) hold at every node of an upward path other than its upper end, when the
-- coloring is valid below that end.
theorem IsValidBelow.rules_parent_iterate {x : Fin (T.n + 1)} {a m : ℕ}
    (hv : T.IsValidBelow col (T.parent^[a] x)) (hm : m < a) (h0 : T.parent^[m] x ≠ 0) :
    T.RuleOne col (T.parent^[m] x) ∧ T.RuleTwo col (T.parent^[m] x) ∧
      T.RuleThree col (T.parent^[m] x) := by
  refine (hv _ (T.parent_iterate_mem_subtree hm.le x)).1 fun h => ?_
  have hlt := T.parent_iterate_lt (k := a - m) (by omega) h0
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hm.le, ← h] at hlt
  exact lt_irrefl _ hlt

-- Going up a path along which every bag holds `w`, a color of `w` that is not red stays not red,
-- by (R3).
theorem IsValidBelow.ne_red {w : V} {x : Fin (T.n + 1)} {a : ℕ}
    (hv : T.IsValidBelow col (T.parent^[a] x)) (hw : ∀ m ≤ a, w ∈ T.bag (T.parent^[m] x))
    (hx : col x w ≠ .red) {m : ℕ} (hm : m ≤ a) : col (T.parent^[m] x) w ≠ .red := by
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    have ih := ih (by omega)
    have hw' := hw (m + 1) hm
    rw [Function.iterate_succ_apply'] at hw' ⊢
    by_cases h0 : T.parent^[m] x = 0
    · rwa [h0, T.parent_zero, ← h0]
    · intro hred
      exact ih ((hv.rules_parent_iterate (by omega) h0).2.2 h0 w (hw m (by omega)) hw' hred)

-- Below a green occurrence of `w` at the upper end of a path along which every bag holds `w`, a
-- color of `w` that is not red is green, by (R2).
theorem IsValidBelow.eq_green {w : V} {x : Fin (T.n + 1)} {a : ℕ}
    (hv : T.IsValidBelow col (T.parent^[a] x)) (hw : ∀ m ≤ a, w ∈ T.bag (T.parent^[m] x))
    (hx : col x w ≠ .red) (htop : col (T.parent^[a] x) w = .green) {m : ℕ} (hm : m ≤ a) :
    col (T.parent^[m] x) w = .green := by
  have key : ∀ i ≤ a, col (T.parent^[a - i] x) w = .green := by
    intro i hi
    induction i with
    | zero => simpa using htop
    | succ i ih =>
      have ih := ih (by omega)
      have hstep : T.parent^[a - i] x = T.parent (T.parent^[a - (i + 1)] x) := by
        rw [← Function.iterate_succ_apply' T.parent]
        congr 1
        omega
      rw [hstep] at ih
      by_cases h0 : T.parent^[a - (i + 1)] x = 0
      · rwa [h0, T.parent_zero, ← h0] at ih
      · have hw' := hw (a - i) (by omega)
        rw [hstep] at hw'
        rcases (hv.rules_parent_iterate (by omega) h0).2.1 h0 w (hw _ (by omega)) hw' ih with
          h | h
        · exact h
        · exact absurd h (hv.ne_red hw hx (by omega))
  simpa [Nat.sub_sub_self hm] using key (a - m) (by omega)

-- The core of `exists_green_paths`: shorter paths that meet at a green occurrence of `w`. Paths
-- that cannot be shortened meet at `c` from distinct children of `c`, neither of which is red, so
-- `c` is not orange by (R4), and not red by (R3).
private theorem exists_green_meet {w : V} {x y : Fin (T.n + 1)} (hx : col x w = .green)
    (hy : col y w = .green) :
    ∀ s a b, a + b = s → T.parent^[a] x = T.parent^[b] y →
      T.IsValidBelow col (T.parent^[a] x) → (∀ m ≤ a, w ∈ T.bag (T.parent^[m] x)) →
      (∀ m ≤ b, w ∈ T.bag (T.parent^[m] y)) →
      ∃ a' ≤ a, ∃ b' ≤ b, T.parent^[a'] x = T.parent^[b'] y ∧
        col (T.parent^[a'] x) w = .green := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro a b hs hab hv ha hb
  cases a with
  | zero => exact ⟨0, le_rfl, b, le_rfl, hab, by simpa using hx⟩
  | succ a =>
  cases b with
  | zero => exact ⟨a + 1, le_rfl, 0, le_rfl, hab, by rw [hab]; simpa using hy⟩
  | succ b =>
  have hxc : T.parent^[a + 1] x = T.parent (T.parent^[a] x) := Function.iterate_succ_apply' _ _ _
  have hyc : T.parent^[b + 1] y = T.parent (T.parent^[b] y) := Function.iterate_succ_apply' _ _ _
  have hrec : ∀ a' ≤ a + 1, ∀ b' ≤ b + 1, a' + b' < s → T.parent^[a'] x = T.parent^[b'] y →
      ∃ a'' ≤ a + 1, ∃ b'' ≤ b + 1, T.parent^[a''] x = T.parent^[b''] y ∧
        col (T.parent^[a''] x) w = .green := by
    intro a' ha' b' hb' hlt h
    obtain ⟨a'', ha'', b'', hb'', h', hg⟩ := ih _ hlt a' b' rfl h
      (hv.mono (T.parent_iterate_mem_subtree ha' x)) (fun m hm => ha m (by omega))
      (fun m hm => hb m (by omega))
    exact ⟨a'', by omega, b'', by omega, h', hg⟩
  by_cases h1 : T.parent^[a] x = T.parent^[b] y
  · exact hrec a (by omega) b (by omega) (by omega) h1
  by_cases h2 : T.parent^[a] x = T.parent^[b + 1] y
  · exact hrec a (by omega) (b + 1) le_rfl (by omega) h2
  by_cases h3 : T.parent^[a + 1] x = T.parent^[b] y
  · exact hrec (a + 1) le_rfl b (by omega) (by omega) h3
  refine ⟨a + 1, le_rfl, b + 1, le_rfl, hab, ?_⟩
  have hx0 : T.parent^[a] x ≠ 0 := fun h => h2 (by rw [← hab, hxc, h, T.parent_zero])
  have hy0 : T.parent^[b] y ≠ 0 := fun h => h3 (by rw [hab, hyc, h, T.parent_zero])
  have hx' : T.parent^[a] x ∈ T.childrenWith (T.parent^[a + 1] x) w := by
    simp only [childrenWith, children, mem_filter, mem_univ, true_and]
    exact ⟨⟨hx0, hxc.symm⟩, ha a (by omega)⟩
  have hy' : T.parent^[b] y ∈ T.childrenWith (T.parent^[a + 1] x) w := by
    simp only [childrenWith, children, mem_filter, mem_univ, true_and]
    exact ⟨⟨hy0, by rw [hab, hyc]⟩, hb b (by omega)⟩
  have hxR : col (T.parent^[a] x) w ≠ .red := hv.ne_red ha (by simp [hx]) (by omega)
  have hyR : col (T.parent^[b] y) w ≠ .red :=
    (hab ▸ hv : T.IsValidBelow col (T.parent^[b + 1] y)).ne_red hb (by simp [hy]) (by omega)
  have hcR : col (T.parent^[a + 1] x) w ≠ .red := hv.ne_red ha (by simp [hx]) le_rfl
  cases hcol : col (T.parent^[a + 1] x) w with
  | green => rfl
  | red => exact absurd hcol hcR
  | orange =>
    exfalso
    obtain ⟨j, -, -, hj⟩ := (hv _ (T.mem_subtree_self _)).2 w (ha _ le_rfl) hcol ⟨_, hx'⟩
    by_cases hxj : T.parent^[a] x = j
    · exact hyR (hj _ hy' fun h => h1 (hxj.trans h.symm))
    · exact hxR (hj _ hx' hxj)

-- Two green occurrences of `w` joined by upward paths along which every bag holds `w` are joined
-- by upward paths, possibly shorter, along which `w` is green, when the coloring is valid below
-- the node where the given paths meet.
theorem IsValidBelow.exists_green_paths {w : V} {x y : Fin (T.n + 1)} (hx : col x w = .green)
    (hy : col y w = .green) {a b : ℕ} (hab : T.parent^[a] x = T.parent^[b] y)
    (hv : T.IsValidBelow col (T.parent^[a] x)) (ha : ∀ m ≤ a, w ∈ T.bag (T.parent^[m] x))
    (hb : ∀ m ≤ b, w ∈ T.bag (T.parent^[m] y)) :
    ∃ a' ≤ a, ∃ b' ≤ b, T.parent^[a'] x = T.parent^[b'] y ∧
      (∀ m ≤ a', col (T.parent^[m] x) w = .green) ∧
      ∀ m ≤ b', col (T.parent^[m] y) w = .green := by
  -- First find a meeting node of two shorter paths at which `w` is green.
  suffices h : ∃ a' ≤ a, ∃ b' ≤ b, T.parent^[a'] x = T.parent^[b'] y ∧
      col (T.parent^[a'] x) w = .green by
    obtain ⟨a', ha', b', hb', h, hg⟩ := h
    have hva : T.IsValidBelow col (T.parent^[a'] x) :=
      hv.mono (T.parent_iterate_mem_subtree ha' x)
    have hvb : T.IsValidBelow col (T.parent^[b'] y) := h ▸ hva
    refine ⟨a', ha', b', hb', h, fun m hm => ?_, fun m hm => ?_⟩
    · exact hva.eq_green (fun m hm => ha m (by omega)) (by simp [hx]) hg hm
    · exact hvb.eq_green (fun m hm => hb m (by omega)) (by simp [hy]) (h ▸ hg) hm
  exact exists_green_meet hx hy _ a b rfl hab hv ha hb

/-- **Green occurrences of a valid coloring are connected.** Let `T` be a rooted tree of bags
whose bags containing each vertex are connected and let `col` be a valid coloring of `T`. Then the
green tree of `col` has connected occurrences: any two nodes at which a vertex `v` is green are
joined to a common ancestor by upward paths along which `v` is green in every bag.

Marchand, Ponty and Bulteau state this for valid colorings of a tree-decomposition of a graph.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, section "Coloring formulation" (the green occurrences of a vertex
form a connected subtree). -/
theorem IsValidColoring.isConnectedOccurrences_greenTree (hT : T.IsConnectedOccurrences)
    (hcol : T.IsValidColoring col) : (T.greenTree col).IsConnectedOccurrences := by
  refine fun w (x : Fin (T.n + 1)) (y : Fin (T.n + 1)) hx hy => ?_
  change ∃ k l : Fin (T.n + 1), T.parent^[k.val] x = T.parent^[l.val] y ∧
    (∀ m : Fin (T.n + 1), m ≤ k → w ∈ T.greenBag col (T.parent^[m.val] x)) ∧
    ∀ m : Fin (T.n + 1), m ≤ l → w ∈ T.greenBag col (T.parent^[m.val] y)
  have hx' : w ∈ T.bag x ∧ col x w = .green := mem_filter.1 hx
  have hy' : w ∈ T.bag y ∧ col y w = .green := mem_filter.1 hy
  obtain ⟨k, l, hkl, hk, hl⟩ := hT w x y hx'.1 hy'.1
  obtain ⟨a, ha, b, hb, hab, hga, hgb⟩ :=
    (hcol.isValidBelow (T.parent^[k.val] x)).exists_green_paths hx'.2 hy'.2 hkl
    (fun m hm => hk ⟨m, by omega⟩ (Fin.le_iff_val_le_val.2 hm))
    (fun m hm => hl ⟨m, by omega⟩ (Fin.le_iff_val_le_val.2 hm))
  refine ⟨⟨a, lt_of_le_of_lt ha k.isLt⟩, ⟨b, lt_of_le_of_lt hb l.isLt⟩, hab,
    fun m hm => mem_filter.2 ⟨hk m (Fin.le_iff_val_le_val.2 ((Fin.le_iff_val_le_val.1 hm).trans
      ha)), hga m.val (Fin.le_iff_val_le_val.1 hm)⟩,
    fun m hm => mem_filter.2 ⟨hl m (Fin.le_iff_val_le_val.2 ((Fin.le_iff_val_le_val.1 hm).trans
      hb)), hgb m.val (Fin.le_iff_val_le_val.1 hm)⟩⟩

end Colors

/-! ### The separation lemma -/

/-- **Separation lemma for realizable edges.** Let `T` be a rooted tree of bags whose bags
containing each vertex are connected and whose root bag is empty, let `G` be a graph on the
vertex type, let `col` be a valid coloring of `T` and let `e` be an edge of `G` realizable under
`col`. Then there is exactly one node `j ≠ 0` such that `e` lies in
`count G (restrict col (parent j)) (restrict col j)`, and every node whose bag has both ends of
`e` green lies in the subtree of that `j`.

Source claims: Lemma 1 of Marchand, Ponty and Bulteau assumes a valid coloring of a
tree decomposition of $G$ rooted at an empty bag. In particular, every edge of $G$
has both ends in some bag.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, Lemma 1 and its proof. -/
theorem existsUnique_mem_count [DecidableEq V] [Fintype V] (T : RootedBagTree V)
    (hT : T.IsConnectedOccurrences) (h0 : T.bag 0 = ∅) (G : SimpleGraph V) [DecidableRel G.Adj]
    (col : Fin (T.n + 1) → V → Color) (hcol : T.IsValidColoring col) (e : Sym2 V)
    (he : e ∈ T.realizableEdges G col) :
    ∃ j, (j ≠ 0 ∧ e ∈ count G (T.restrict col (T.parent j)) (T.restrict col j)) ∧
      (∀ j', j' ≠ 0 ∧ e ∈ count G (T.restrict col (T.parent j')) (T.restrict col j') →
        j' = j) ∧
      ∀ k, e ∈ (T.greenBag col k).sym2 → k ∈ T.subtree j := by
  have hG := hcol.isConnectedOccurrences_greenTree hT
  obtain ⟨heG, i, hi⟩ := mem_filter.1 he
  change e ∈ (T.greenBag col i).sym2 at hi
  have hroot : e ∉ (T.greenBag col 0).sym2 := by simp [greenBag, h0]
  -- A node where both ends of `e` are green, but not both at its parent, is a top of one end in
  -- the green tree; every node where both ends are green lies in its subtree.
  have key : ∀ t, e ∈ (T.greenBag col t).sym2 → e ∉ (T.greenBag col (T.parent t)).sym2 →
      ∀ k, e ∈ (T.greenBag col k).sym2 → k ∈ T.subtree t := by
    intro t ht htop k hk
    induction e using Sym2.ind with
    | _ u v =>
      rw [mk_mem_sym2_iff] at ht htop hk
      rcases not_and_or.1 htop with hu | hv
      · exact hG.mem_subtree_of_mem (v := u) hk.1 ht.1 (Or.inr hu)
      · exact hG.mem_subtree_of_mem (v := v) hk.2 ht.2 (Or.inr hv)
  obtain ⟨k, hk, htop⟩ := T.exists_top (fun j => e ∈ (T.greenBag col j).sym2) i hi
  have hj := hk k le_rfl
  have hj0 : T.parent^[k] i ≠ 0 := fun h => hroot (h ▸ hj)
  have htop' := htop.resolve_left hj0
  refine ⟨T.parent^[k] i, ⟨hj0, (T.mem_count_restrict_iff G col _ _ e).2 ⟨heG, hj, htop'⟩⟩,
    fun j' ⟨_, hj'⟩ => ?_, key _ hj htop'⟩
  obtain ⟨-, hj'1, hj'2⟩ := (T.mem_count_restrict_iff G col _ _ e).1 hj'
  exact T.eq_of_mem_subtree_of_mem_subtree (key j' hj'1 hj'2 _ hj) (key _ hj htop' j' hj'1)

end RootedBagTree

end Domains.Biology.ComputationalBiology.TreeDiet
