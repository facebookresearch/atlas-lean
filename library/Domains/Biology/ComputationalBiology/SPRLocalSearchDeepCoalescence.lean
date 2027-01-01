/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SPRLocalSearch
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
# The deep coalescence cost and the duplication--loss cost

For a uniquely leaf-labelled gene tree `G` whose label set is the leaf set of the species tree `S`,
the deep coalescence cost of the LCA reconciliation `M` equals the number of losses minus twice the
number of duplications (`dc_eq_totalLoss_sub_two_dup`): Zhang's identity, as quoted by Bansal,
Burleigh and Eulenstein at the end of their section on the deep coalescence cost model. The proof
counts, for each non-root species vertex `e`, the gene edges whose image path contains `e`: there
is at least one (`exists_crossing`), so the extra lineages at `e` are the number of crossings minus
one; the crossings sum to the total length of the image paths (`sum_crossing`), which is also the
sum of the losses plus twice the difference between the number of internal gene vertices
and the number of duplications
(`nodeLoss_eq`); finally a rooted binary tree with `ℓ` leaves has `2ℓ - 1` vertices
(`card_vertices_add_one`).

Also here: the path from a vertex up to an ancestor has `depth v - depth u` edges
(`card_pathEdges`), the leaf-induced distance is the distance of `S` when all leaves of `S` are
labels (`inducedDist_eq`), and a tree reconciled with itself has cost zero (`dlCost_self`).
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.SPRLocalSearch

open WantedExt.Biology.ComputationalBiology.LCAReconciliationWanted

section Tree

variable {V : Type*} [Fintype V] (T : RootedBinTree V)

private theorem ancestor_isSome_of_le_depth {v : V} {k : ℕ} (hk : k ≤ depth T v) :
    (T.ancestor k v).isSome := by
  by_contra hn
  have hnone : T.ancestor k v = none := by simpa using hn
  have h := ancestor_add T k (depth T v - k) v
  rw [Nat.add_sub_cancel' hk, ancestor_depth, hnone, iterate_none] at h
  cases h

/-- The distance from `v` up to its ancestor-or-self `u` is `depth v - depth u`. -/
theorem dist_eq_depth_sub {u v : V} (h : T.Le v u) : T.dist u v = depth T v - depth T u := by
  obtain ⟨k, hk⟩ := h
  have hd := depth_of_ancestor T v u k hk
  have hmem : T.dist u v ∈ {k | T.ancestor k v = some u} := Nat.sInf_mem ⟨k, hk⟩
  have hd' := depth_of_ancestor T v u (T.dist u v) hmem
  omega

/-- The path `pathEdges u v` from `v` up to its ancestor-or-self `u` has `depth v - depth u`
edges. -/
theorem card_pathEdges {u v : V} (h : T.Le v u) :
    (T.pathEdges u v).card = depth T v - depth T u := by
  classical
  rw [← Nat.card_Ioc (depth T u) (depth T v)]
  refine Finset.card_bij (fun c _ => depth T c) ?_ ?_ ?_
  · intro c hc
    simp only [RootedBinTree.pathEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    obtain ⟨hvc, hcu, hne⟩ := hc
    have h1 := le_depth T hvc
    have h2 := le_depth T hcu
    have h3 : depth T u ≠ depth T c := fun he => hne (eq_of_le_depth T hcu he.symm)
    simp only [Finset.mem_Ioc]
    omega
  · intro c hc c' hc' he
    simp only [RootedBinTree.pathEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hc hc'
    rcases ancestors_comparable T hc.1 hc'.1 with h1 | h1
    · exact eq_of_le_depth T h1 he
    · exact (eq_of_le_depth T h1 he.symm).symm
  · intro j hj
    simp only [Finset.mem_Ioc] at hj
    obtain ⟨k, hk⟩ := h
    have hdv := depth_of_ancestor T v u k hk
    have hle : depth T v - j ≤ depth T v := Nat.sub_le _ _
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (ancestor_isSome_of_le_depth T hle)
    have hdc := depth_of_ancestor T v c _ hc
    have hvc : T.Le v c := ⟨_, hc⟩
    have hdcj : depth T c = j := by omega
    have hcu : T.Le c u := by
      rcases ancestors_comparable T hvc ⟨k, hk⟩ with h1 | h1
      · exact h1
      · have := le_depth T h1
        omega
    refine ⟨c, ?_, hdcj⟩
    simp only [RootedBinTree.pathEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hvc, hcu, ?_⟩
    rintro rfl
    omega

/-- The root is an ancestor of every vertex. -/
theorem le_root (v : V) : T.Le v T.root := ⟨depth T v, ancestor_depth T v⟩

/-- Every vertex has a leaf below it. -/
theorem exists_leaf_le (u : V) : ∃ l, T.IsLeaf l ∧ T.Le l u := by
  refine descendants_induction T (fun u => ∃ l, T.IsLeaf l ∧ T.Le l u) ?_ u
  intro u ih
  by_cases hu : T.IsLeaf u
  · exact ⟨u, hu, le_refl T u⟩
  · obtain ⟨c, hc⟩ : (T.children u).Nonempty := Finset.nonempty_iff_ne_empty.mpr hu
    obtain ⟨l, hl, hlc⟩ := ih c hc
    exact ⟨l, hl, le_trans T hlc (child_le T hc)⟩

private theorem children_card_eq (u : V) :
    (T.children u).card = 0 ∨ (T.children u).card = 2 := T.binary u

private theorem sum_children_card_add_one : ∑ u, (T.children u).card + 1 = Fintype.card V := by
  classical
  have h1 : ∀ u, (T.children u).card = ∑ c, if T.parent c = some u then 1 else 0 := by
    intro u
    exact Finset.card_filter _ _
  have h2 : ∑ u, (T.children u).card = ∑ c, if c ≠ T.root then 1 else 0 := by
    simp only [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : c = T.root
    · simp [hc, T.parent_root]
    · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (T.parent_isSome c hc)
      simp [hc, hw]
  rw [h2, ← Finset.card_filter, Finset.filter_ne' Finset.univ T.root,
    Finset.card_erase_of_mem (Finset.mem_univ _)]
  have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨T.root⟩
  rw [Finset.card_univ]
  omega

open Classical in
/-- A rooted binary tree has one internal vertex fewer than it has leaves. -/
theorem card_internal_add_one :
    (Finset.univ.filter fun u => ¬ T.IsLeaf u).card + 1 = (Finset.univ.filter T.IsLeaf).card := by
  have hsum : ∑ u, (T.children u).card = 2 * (Finset.univ.filter fun u => ¬ T.IsLeaf u).card := by
    rw [Finset.card_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : T.IsLeaf u
    · have : (T.children u).card = 0 := by
        rw [RootedBinTree.IsLeaf] at hu
        rw [hu]; rfl
      simp [this, hu]
    · rcases children_card_eq T u with h | h
      · exact absurd (Finset.card_eq_zero.mp h) hu
      · simp [hu, h]
  have h1 := sum_children_card_add_one T
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V)) T.IsLeaf
  rw [Finset.card_univ] at h2
  omega

open Classical in
/-- A rooted binary tree with `ℓ` leaves has `2ℓ - 1` vertices. -/
theorem card_vertices_add_one : Fintype.card V + 1 = 2 * (Finset.univ.filter T.IsLeaf).card := by
  have h1 := card_internal_add_one T
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V)) T.IsLeaf
  rw [Finset.card_univ] at h2
  omega

/-- A vertex that is above every leaf is the root. -/
theorem eq_root_of_forall_leaf_le {e : V} (h : ∀ l, T.IsLeaf l → T.Le l e) : e = T.root := by
  classical
  by_contra hne
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (T.parent_isSome e hne)
  have hep : e ∈ T.children p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
  have hcard : (T.children p).card = 2 := by
    rcases children_card_eq T p with h0 | h2
    · exact absurd (Finset.card_eq_zero.mp h0 ▸ hep) (Finset.notMem_empty _)
    · exact h2
  obtain ⟨e', he', hne'⟩ := Finset.exists_mem_ne (by omega : 1 < (T.children p).card) e
  obtain ⟨l, hl, hle'⟩ := exists_leaf_le T e'
  have hd : depth T e' = depth T e := by rw [depth_child T hep, depth_child T he']
  rcases ancestors_comparable T hle' (h l hl) with h1 | h1
  · exact hne' (eq_of_le_depth T h1 hd)
  · exact hne' (eq_of_le_depth T h1 hd.symm).symm

private theorem sum_children_eq {α : Type*} [AddCommMonoid α] (h : V → V → α) :
    ∑ g, ∑ c ∈ T.children g, h g c = ∑ c, (T.parent c).elim 0 (fun g => h g c) := by
  classical
  have h1 : ∀ g, ∑ c ∈ T.children g, h g c = ∑ c, if T.parent c = some g then h g c else 0 := by
    intro g
    exact Finset.sum_filter _ _
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  cases hc : T.parent c with
  | none => simp
  | some w => simp

end Tree

section Reconciliation

variable {G S : Type*} [Fintype G] [Fintype S]

open Classical in
private theorem dist_pos_of_ne (T : RootedBinTree S) {x y : S} (h : T.Le y x) (hne : y ≠ x) :
    0 < T.dist x y := by
  rw [dist_eq_depth_sub T h]
  have h1 := le_depth T h
  have h2 : depth T x ≠ depth T y := fun he => hne (eq_of_le_depth T h he.symm)
  omega

open Classical in
private theorem dist_self' (T : RootedBinTree S) (x : S) : T.dist x x = 0 := by
  rw [dist_eq_depth_sub T (le_refl T x)]
  simp

open Classical in
/-- When every leaf of the species tree `TS` labels a leaf of the gene tree `TG`, every vertex of
`TS` is a vertex of the leaf-induced subtree, so the induced distance `d_{S'}` is the distance of
`TS`. -/
theorem inducedDist_eq (TG : RootedBinTree G) (TS : RootedBinTree S) (lab : G → S)
    (hsurj : ∀ s, TS.IsLeaf s → ∃ x, TG.IsLeaf x ∧ lab x = s) {x y : S} (h : TS.Le y x) :
    inducedDist TS (labelSet TG lab) x y = TS.dist x y := by
  have hall : ∀ w, IsInduced TS (labelSet TG lab) w := by
    intro w
    by_cases hw : TS.IsLeaf w
    · left
      refine ⟨hw, ?_⟩
      obtain ⟨z, hz, hzw⟩ := hsurj w hw
      exact ⟨z, hz, hzw⟩
    · right
      refine ⟨hw, fun c _ => ?_⟩
      obtain ⟨l, hl, hlc⟩ := exists_leaf_le TS c
      obtain ⟨z, hz, hzl⟩ := hsurj l hl
      exact ⟨l, ⟨z, hz, hzl⟩, hl, hlc⟩
  have hset : (Finset.univ.filter fun w => TS.Le y w ∧ TS.Le w x ∧
      IsInduced TS (labelSet TG lab) w) = insert x (TS.pathEdges x y) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      RootedBinTree.pathEdges, hall w, and_true]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hwx : w = x
      · exact Or.inl hwx
      · exact Or.inr ⟨h1, h2, hwx⟩
    · rintro (rfl | ⟨h1, h2, _⟩)
      · exact ⟨h, le_refl TS _⟩
      · exact ⟨h1, h2⟩
  have hnot : x ∉ TS.pathEdges x y := by
    simp [RootedBinTree.pathEdges]
  unfold inducedDist
  rw [hset, Finset.card_insert_of_notMem hnot, card_pathEdges TS h, dist_eq_depth_sub TS h]
  omega

open Classical in
/-- The loss at an internal vertex `g` of Definition 4: when every leaf of `TS` labels a leaf of
`TG` and `M` maps each gene edge to a path upward in `TS`, `Loss(G, S, g)` is the sum of the lengths
of the paths from `M g` to the images of the two children, less `2` unless `g` is a duplication. -/
theorem nodeLoss_eq (TG : RootedBinTree G) (TS : RootedBinTree S) (lab : G → S) (M : G → S)
    (hsurj : ∀ s, TS.IsLeaf s → ∃ x, TG.IsLeaf x ∧ lab x = s)
    (hedge : ∀ u c, c ∈ TG.children u → TS.Le (M c) (M u)) {g : G} (hg : ¬ TG.IsLeaf g) :
    (nodeLoss TG TS lab M g : ℤ) =
      (∑ c ∈ TG.children g, (TS.dist (M g) (M c) : ℤ)) - (if g ∈ dupSet TG M then 0 else 2) := by
  have hcard : (TG.children g).card = 2 := by
    rcases children_card_eq TG g with h0 | h2
    · exact absurd (Finset.card_eq_zero.mp h0) hg
    · exact h2
  obtain ⟨c1, c2, hc12, hch⟩ := Finset.card_eq_two.mp hcard
  have hm1 : c1 ∈ TG.children g := by rw [hch]; simp
  have hm2 : c2 ∈ TG.children g := by rw [hch]; simp
  have hdist : ∀ c ∈ TG.children g,
      inducedDist TS (labelSet TG lab) (M g) (M c) = TS.dist (M g) (M c) :=
    fun c hc => inducedDist_eq TG TS lab hsurj (hedge g c hc)
  have hdup : g ∈ dupSet TG M ↔ M c1 = M g ∨ M c2 = M g := by
    simp only [dupSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, c, hc, he⟩
      rw [hch] at hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact Or.inl he
      · exact Or.inr he
    · rintro (he | he)
      · exact ⟨hg, c1, hm1, he⟩
      · exact ⟨hg, c2, hm2, he⟩
  have hall : (∀ c ∈ TG.children g, M c = M g) ↔ (M c1 = M g ∧ M c2 = M g) := by
    constructor
    · intro h
      exact ⟨h c1 hm1, h c2 hm2⟩
    · rintro ⟨h1, h2⟩ c hc
      rw [hch] at hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact h1
      · exact h2
  have hsum : ∀ f : G → ℤ, ∑ c ∈ TG.children g, f c = f c1 + f c2 := by
    intro f
    rw [hch, Finset.sum_pair hc12]
  have hsumN : ∀ f : G → ℕ, ∑ c ∈ TG.children g, f c = f c1 + f c2 := by
    intro f
    rw [hch, Finset.sum_pair hc12]
  unfold nodeLoss
  rw [hsum, hsumN, hdist c1 hm1, hdist c2 hm2]
  have hk1 : ∀ d : ℕ, 1 ≤ d → Int.natAbs ((d : ℤ) - 1) = d - 1 := by
    intro d hd
    omega
  have hk0 : Int.natAbs (((0 : ℕ) : ℤ) - 1) = 1 := by decide
  by_cases e1 : M c1 = M g <;> by_cases e2 : M c2 = M g
  · simp only [eq_true (hall.mpr ⟨e1, e2⟩), eq_true (hdup.mpr (Or.inl e1)), ↓reduceIte, e1, e2,
      dist_self']
    simp
  · have h2 := dist_pos_of_ne TS (hedge g c2 hm2) e2
    have hn : ¬ ∀ c ∈ TG.children g, M c = M g := fun h => e2 (hall.mp h).2
    simp only [eq_false hn, eq_true (hdup.mpr (Or.inl e1)), ↓reduceIte, e1, dist_self', hk0,
      hk1 _ h2]
    omega
  · have h1 := dist_pos_of_ne TS (hedge g c1 hm1) e1
    have hn : ¬ ∀ c ∈ TG.children g, M c = M g := fun h => e1 (hall.mp h).1
    simp only [eq_false hn, eq_true (hdup.mpr (Or.inr e2)), ↓reduceIte, e2, dist_self', hk0,
      hk1 _ h1]
    omega
  · have h1 := dist_pos_of_ne TS (hedge g c1 hm1) e1
    have h2 := dist_pos_of_ne TS (hedge g c2 hm2) e2
    have hn : ¬ ∀ c ∈ TG.children g, M c = M g := fun h => e1 (hall.mp h).1
    have hnd : g ∉ dupSet TG M := fun h => (not_or.mpr ⟨e1, e2⟩) (hdup.mp h)
    simp only [eq_false hn, eq_false hnd, ↓reduceIte, hk1 _ h1, hk1 _ h2]
    omega

open Classical in
private theorem mono_anc (TG : RootedBinTree G) (TS : RootedBinTree S) (M : G → S)
    (hedge : ∀ u c, c ∈ TG.children u → TS.Le (M c) (M u)) :
    ∀ v u, TG.Le v u → TS.Le (M v) (M u) := by
  intro v u ⟨k, hk⟩
  induction k generalizing u with
  | zero =>
    have : v = u := Option.some.inj hk
    subst u
    exact le_refl TS (M v)
  | succ k ih =>
    rw [ancestor_succ] at hk
    cases ht : TG.ancestor k v with
    | none =>
      simp only [ht, Option.bind_none] at hk
      cases hk
    | some t =>
      have hp : TG.parent t = some u := by simpa only [ht, Option.bind_some] using hk
      have hc : t ∈ TG.children u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
      exact le_trans TS (ih t ht) (hedge u t hc)

open Classical in
private theorem exists_crossing (TG : RootedBinTree G) (TS : RootedBinTree S) (lab : G → S)
    (M : G → S)
    (hM : IsLCAReconciliation TG TS lab M)
    (hsurj : ∀ s, TS.IsLeaf s → ∃ x, TG.IsLeaf x ∧ lab x = s) {e : S} (he : e ≠ TS.root) :
    ∃ c u, TG.parent c = some u ∧ e ∈ TS.pathEdges (M u) (M c) := by
  have hedge : ∀ u c, c ∈ TG.children u → TS.Le (M c) (M u) :=
    fun u c hc => (hM.2 u (child_internal TG hc)).1 c hc
  obtain ⟨s, hs, hse⟩ := exists_leaf_le TS e
  obtain ⟨x, hx, hxs⟩ := hsurj s hs
  have hMx : M x = s := by rw [hM.1 x hx, hxs]
  by_contra hno
  push Not at hno
  have hup : ∀ k g, TG.ancestor k x = some g → TS.Le (M g) e := by
    intro k
    induction k with
    | zero =>
      intro g hg
      have : x = g := Option.some.inj hg
      subst this
      rw [hMx]
      exact hse
    | succ k ih =>
      intro g hg
      rw [ancestor_succ] at hg
      cases hk : TG.ancestor k x with
      | none => simp [hk] at hg
      | some g' =>
        have hpar : TG.parent g' = some g := by simpa [hk] using hg
        have hc : g' ∈ TG.children g := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpar⟩
        have h1 := ih g' hk
        have h2 := hedge g g' hc
        rcases ancestors_comparable TS h1 h2 with h3 | h3
        · have hn := hno g' g hpar
          simp only [RootedBinTree.pathEdges, Finset.mem_filter, Finset.mem_univ, true_and,
            not_and] at hn
          have heq : e = M g := by
            by_contra hne
            exact hn h1 h3 hne
          rw [heq]
          exact le_refl TS _
        · exact h3
  have hroot := hup (depth TG x) TG.root (ancestor_depth TG x)
  apply he
  apply eq_root_of_forall_leaf_le TS
  intro l hl
  obtain ⟨y, hy, hyl⟩ := hsurj l hl
  have h1 : TS.Le (M y) (M TG.root) := mono_anc TG TS M hedge y TG.root (le_root TG y)
  rw [hM.1 y hy, hyl] at h1
  exact le_trans TS h1 hroot

open Classical in
private theorem sum_crossing (TG : RootedBinTree G) (TS : RootedBinTree S) (M : G → S)
    (hedge : ∀ u c, c ∈ TG.children u → TS.Le (M c) (M u)) :
    ∑ e ∈ Finset.univ.filter (· ≠ TS.root),
      (Finset.univ.filter fun c => ∃ u, TG.parent c = some u ∧
        e ∈ TS.pathEdges (M u) (M c)).card =
    ∑ c, (TG.parent c).elim 0 (fun u => TS.dist (M u) (M c)) := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  cases hc : TG.parent c with
  | none => simp
  | some u =>
    have hcu : c ∈ TG.children u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
    have hle := hedge u c hcu
    have hsub : ∀ e, e ∈ TS.pathEdges (M u) (M c) → e ≠ TS.root := by
      intro e he hroot
      simp only [RootedBinTree.pathEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
      obtain ⟨_, h2, h3⟩ := he
      subst hroot
      have : TS.Le (M u) TS.root := le_root TS _
      exact h3 (le_antisymm TS h2 this)
    have h1 : (∑ e ∈ Finset.univ.filter (· ≠ TS.root),
        if ∃ u', some u = some u' ∧ e ∈ TS.pathEdges (M u') (M c) then 1 else 0) =
        (TS.pathEdges (M u) (M c)).card := by
      rw [← Finset.card_filter]
      congr 1
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.some.injEq,
        exists_eq_left']
      exact ⟨fun h => h.2, fun h => ⟨hsub e h, h⟩⟩
    simp only [Option.elim_some]
    rw [dist_eq_depth_sub TS hle, ← card_pathEdges TS hle, ← h1]

open Classical in
/-- **The deep coalescence cost as losses minus twice the duplications** (Zhang 2000; stated in
Bansal, Burleigh and Eulenstein 2010, section "The deep coalescence cost model"). Let `TG` be a
uniquely leaf-labelled gene tree with `Le(G) = Le(S)`: the labelling `lab` maps the gene leaves
bijectively onto the leaves of the species tree `TS`. For the LCA reconciliation `M`, the deep
coalescence cost `dc` (Wu and Zhang 2011, a sum over the species edges of the extra lineages) is
`Loss(G, S) - 2 |Dup(G, S)|`.

Sources: Zhang, "Inferring a species tree from gene trees under the deep coalescence cost", in
RECOMB 2000, pp. 192--193, as cited by Bansal, Burleigh and Eulenstein (2010), BMC Bioinformatics 11
(Suppl. 1) S42, doi:10.1186/1471-2105-11-s1-s42; the deep coalescence cost is that of Wu and Zhang,
BMC Bioinformatics 12 (Suppl. 9) (2011) S7, doi:10.1186/1471-2105-12-s9-s7. The proof here is
not taken from a source. -/
theorem dc_eq_totalLoss_sub_two_dup (TG : RootedBinTree G) (TS : RootedBinTree S) (lab : G → S)
    (hlab : ∀ x, TG.IsLeaf x → TS.IsLeaf (lab x))
    (hinj : ∀ x y, TG.IsLeaf x → TG.IsLeaf y → lab x = lab y → x = y)
    (hsurj : ∀ s, TS.IsLeaf s → ∃ x, TG.IsLeaf x ∧ lab x = s)
    (M : G → S) (hM : IsLCAReconciliation TG TS lab M) :
    (dc TG TS M : ℤ) = (totalLoss TG TS lab M : ℤ) - 2 * (dupSet TG M).card := by
  have hedge : ∀ u c, c ∈ TG.children u → TS.Le (M c) (M u) :=
    fun u c hc => (hM.2 u (child_internal TG hc)).1 c hc
  -- the leaves
  have hleaves : (Finset.univ.filter TG.IsLeaf).card = (Finset.univ.filter TS.IsLeaf).card := by
    refine Finset.card_bij (fun x _ => lab x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hlab x hx
    · intro x hx y hy hxy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      exact hinj x y hx hy hxy
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      obtain ⟨x, hx, hxs⟩ := hsurj s hs
      exact ⟨x, by simpa using hx, hxs⟩
  have hVS := card_vertices_add_one TS
  have hIG := card_internal_add_one TG
  -- the number of non-root species vertices
  have hE : (Finset.univ.filter (· ≠ TS.root)).card + 1 = Fintype.card S := by
    rw [Finset.filter_ne' Finset.univ TS.root, Finset.card_erase_of_mem (Finset.mem_univ _)]
    have : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨TS.root⟩
    rw [Finset.card_univ]
    omega
  -- the deep coalescence side
  have hN : ∀ e ∈ Finset.univ.filter (· ≠ TS.root),
      1 ≤ (Finset.univ.filter fun c => ∃ u, TG.parent c = some u ∧
        e ∈ TS.pathEdges (M u) (M c)).card := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨c, u, hu, hmem⟩ := exists_crossing TG TS lab M hM hsurj he
    exact Finset.card_pos.mpr ⟨c, by simpa using ⟨u, hu, hmem⟩⟩
  have hdc : (dc TG TS M : ℤ) = ((∑ c, (TG.parent c).elim 0 (fun u => TS.dist (M u) (M c)) : ℕ) :
      ℤ) - (Finset.univ.filter (· ≠ TS.root)).card := by
    rw [← sum_crossing TG TS M hedge]
    unfold dc extraLineages
    rw [Nat.cast_sum]
    have h1 : ∀ e ∈ Finset.univ.filter (· ≠ TS.root),
        (((Finset.univ.filter fun c => ∃ u, TG.parent c = some u ∧
          e ∈ TS.pathEdges (M u) (M c)).card - 1 : ℕ) : ℤ) =
        ((Finset.univ.filter fun c => ∃ u, TG.parent c = some u ∧
          e ∈ TS.pathEdges (M u) (M c)).card : ℤ) - 1 := fun e he => by
      rw [Nat.cast_sub (hN e he)]
      simp
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Nat.cast_sum]
    simp
  -- the loss side
  have hsub : dupSet TG M ⊆ Finset.univ.filter fun u => ¬ TG.IsLeaf u := by
    intro g hg
    simp only [dupSet, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    exact hg.1
  have hD : ∑ g ∈ Finset.univ.filter (fun g => ¬ TG.IsLeaf g),
      ∑ c ∈ TG.children g, (TS.dist (M g) (M c) : ℤ) =
      ((∑ c, (TG.parent c).elim 0 (fun u => TS.dist (M u) (M c)) : ℕ) : ℤ) := by
    have hall : ∑ g ∈ Finset.univ.filter (fun g => ¬ TG.IsLeaf g),
        ∑ c ∈ TG.children g, (TS.dist (M g) (M c) : ℤ) =
        ∑ g, ∑ c ∈ TG.children g, (TS.dist (M g) (M c) : ℤ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases hg : TG.IsLeaf g
      · rw [RootedBinTree.IsLeaf] at hg
        simp [hg]
      · simp [hg]
    rw [hall, sum_children_eq TG (fun g c => (TS.dist (M g) (M c) : ℤ)), Nat.cast_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    cases TG.parent c <;> simp
  generalize (∑ c, (TG.parent c).elim 0 (fun u => TS.dist (M u) (M c)) : ℕ) = D at hdc hD
  have hite : ∑ g ∈ Finset.univ.filter (fun g => ¬ TG.IsLeaf g),
      (if g ∈ dupSet TG M then (0 : ℤ) else 2) =
      2 * (Finset.univ.filter fun u => ¬ TG.IsLeaf u).card - 2 * (dupSet TG M).card := by
    have h1 : ∀ g ∈ Finset.univ.filter (fun g => ¬ TG.IsLeaf g),
        (if g ∈ dupSet TG M then (0 : ℤ) else 2) = 2 - (if g ∈ dupSet TG M then 2 else 0) := by
      intro g _
      split_ifs <;> simp
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr hsub]
    simp
    omega
  have hloss : (totalLoss TG TS lab M : ℤ) - 2 * (dupSet TG M).card =
      (D : ℤ) - 2 * (Finset.univ.filter fun u => ¬ TG.IsLeaf u).card := by
    unfold totalLoss
    rw [Nat.cast_sum, Finset.sum_congr rfl
      (fun g hg => nodeLoss_eq TG TS lab M hsurj hedge (Finset.mem_filter.mp hg).2),
      Finset.sum_sub_distrib, hD, hite]
    ring
  rw [hdc, hloss]
  have : ((Finset.univ.filter (· ≠ TS.root)).card : ℤ) =
      2 * (Finset.univ.filter fun u => ¬ TG.IsLeaf u).card := by omega
  rw [this]

open Classical in
/-- A tree reconciled with itself has no duplication and no loss: for the species tree `T`, the
gene tree `T` with the identity labelling and the identity mapping, `Δ = 0`. -/
theorem dlCost_self {V : Type*} [Fintype V] (T : RootedBinTree V) :
    dlCost T T id id = 0 := by
  have hsurj : ∀ s, T.IsLeaf s → ∃ x, T.IsLeaf x ∧ (id x : V) = s := fun s hs => ⟨s, hs, rfl⟩
  have hedge : ∀ u c, c ∈ T.children u → T.Le (id c) (id u) := fun u c hc => child_le T hc
  have hdup : dupSet T id = ∅ := by
    ext g
    simp only [dupSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_and, not_exists, id_eq]
    intro _ c hc hcg
    have := depth_child T hc
    rw [hcg] at this
    omega
  have hloss : ∀ g ∈ Finset.univ.filter (fun g : V => ¬ T.IsLeaf g), nodeLoss T T id id g = 0 := by
    intro g hg
    have hg' : ¬ T.IsLeaf g := (Finset.mem_filter.mp hg).2
    have h := nodeLoss_eq T T id id hsurj hedge hg'
    have hnd : g ∉ dupSet T id := by rw [hdup]; exact Finset.notMem_empty g
    have hcard : (T.children g).card = 2 := by
      rcases children_card_eq T g with h0 | h2
      · exact absurd (Finset.card_eq_zero.mp h0) hg'
      · exact h2
    have hd : ∀ c ∈ T.children g, (T.dist (id g) (id c) : ℤ) = 1 := by
      intro c hc
      have := dist_eq_depth_sub T (child_le T hc)
      have h2 := depth_child T hc
      simp only [id_eq] at this ⊢
      omega
    rw [Finset.sum_congr rfl hd] at h
    simp only [eq_false hnd, ↓reduceIte] at h
    simp only [Finset.sum_const, hcard] at h
    simp only [nsmul_eq_mul] at h
    omega
  unfold dlCost totalLoss
  rw [hdup, Finset.sum_eq_zero hloss]
  simp

end Reconciliation

end Domains.Biology.ComputationalBiology.SPRLocalSearch
