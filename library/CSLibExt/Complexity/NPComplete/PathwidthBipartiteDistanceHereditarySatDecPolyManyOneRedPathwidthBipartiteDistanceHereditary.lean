/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.PathwidthDefs
public import CSLibExt.Complexity.NPComplete.PathwidthBipartiteDistanceHereditaryPathwidthBipartiteDistanceHereditaryMemNP
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import MathlibExt.Combinatorics.SimpleGraph.PathwidthLayout
import MathlibExt.Combinatorics.SimpleGraph.TreewidthDuality
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Finset.Sum
import Mathlib.Order.Lex
import Mathlib.Logic.Equiv.Fin.Basic
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import Mathlib.Tactic.Positivity
import Mathlib.Order.Interval.Finset.Fin

/-!
# SAT reduces to pathwidth on bipartite distance-hereditary graphs

The reduction encodes a 3-coloring as a partition of matrix columns that bisects every row sum.
On a weighted tree, the branches on either side of the central bag determine this partition.
Replacing the weighted vertices with independent sets of twins gives a bipartite
distance-hereditary graph whose pathwidth meets the chosen bound exactly when the input is
satisfiable.

Source: R. Mihai and I. Todinca, *Pathwidth is NP-hard for weighted trees* (FAW 2009),
Section 4, Proposition 2 (not read; unverified); T. Kloks, H. Bodlaender, H. Müller, and
D. Kratsch, "Computing treewidth and minimum fill-in: all you need are the minimal separators",
ESA 1993, LNCS 726, 260–271 (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.PathwidthBipartiteDistanceHereditary

@[expose] public section

open PathwidthChordalGraphs (PathwidthChordalGraphsInstance Graph IsPathDecomposition
  PathwidthChordalGraphsFeasible)

end

open PathwidthChordalGraphs (PathwidthChordalGraphsInstance Graph PathwidthChordalGraphsFeasible)
open SimpleGraph Finset

private theorem distanceHereditary_comap_tree {V W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) (p : V → W) : IsDistanceHereditary (T.comap p) := by
  classical
  intro S hc u v
  let G := T.comap p
  let H := G.induce S
  let φ : H →g G := ⟨Subtype.val, fun h => h⟩
  let ψ : G →g T := ⟨p, fun h => h⟩
  obtain ⟨q, hq⟩ := hc.exists_walk_length_eq_dist u v
  change H.dist u v = G.dist u.val v.val
  refine le_antisymm ?_ ?_
  swap
  · have hh := G.dist_le (q.map φ)
    rw [Walk.length_map, hq] at hh
    exact hh
  by_cases he : u = v
  · subst v
    simp
  by_cases hp : p u.val = p v.val
  · obtain ⟨a, ha⟩ : ∃ a : S, H.Adj u a := by
      cases q with
      | nil => exact (he rfl).elim
      | cons h w => exact ⟨_, h⟩
    have hb : H.Adj a v := by
      change T.Adj (p a.val) (p v.val)
      rw [← hp]
      exact ha.symm
    have hle := H.dist_le (Walk.cons ha (Walk.cons hb Walk.nil))
    have hne : (u : V) ≠ (v : V) := fun e => he (Subtype.ext e)
    have hr : G.Reachable u.val v.val := (Walk.map φ q).reachable
    have hpos := hr.pos_dist_of_ne hne
    have hnot : G.dist u.val v.val ≠ 1 := by
      intro e
      have hh := dist_eq_one_iff_adj.mp e
      change T.Adj (p u.val) (p v.val) at hh
      exact hh.ne hp
    simp only [Walk.length_cons, Walk.length_nil] at hle
    omega
  · let f : H →g T := ψ.comp φ
    let walk := q.map f
    let path := walk.toPath
    let U : Set W := Set.range f
    have hm : ∀ x ∈ path.val.support, x ∈ U := by
      intro x hx
      have hh := walk.support_toPath_subset_support hx
      rw [Walk.support_map] at hh
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hh
      exact ⟨z, rfl⟩
    let a : U := ⟨f u, ⟨u, rfl⟩⟩
    let b : U := ⟨f v, ⟨v, rfl⟩⟩
    let lift (z : U) : S :=
      if z.val = f u then u else if z.val = f v then v else Classical.choose z.property
    have lift_spec (z : U) : f (lift z) = z.val := by
      unfold lift
      split_ifs with h₁ h₂
      · exact h₁.symm
      · exact h₂.symm
      · exact Classical.choose_spec z.property
    let e : T.induce U →g H :=
      ⟨lift, fun {x y} h => by
        change T.Adj (f (lift x)) (f (lift y))
        rw [lift_spec, lift_spec]
        exact h⟩
    have hu : e a = u := by simp [e, lift, a]
    have hv : e b = v := by
      change (if f v = f u then u else if f v = f v then v else _) = v
      have hne : f v ≠ f u := Ne.symm hp
      simp [hne]
    let lifted : (T.induce U).Walk a b := path.val.induce U hm
    have hlen : path.val.length = T.dist (f u) (f v) := by
      obtain ⟨w, hw, hlen⟩ := hT.connected.exists_path_of_dist (f u) (f v)
      have heq := (hT.isAcyclic.subsingleton_path _ _).elim path ⟨w, hw⟩
      exact (congrArg (fun s : T.Path (f u) (f v) => s.val.length) heq).trans hlen
    have hdist : H.dist u v ≤ T.dist (f u) (f v) := by
      have h := (H.dist_le (lifted.map e))
      rw [Walk.length_map, hu, hv] at h
      simpa [lifted, hlen] using h
    obtain ⟨w, hw⟩ := (q.map φ).reachable.exists_walk_length_eq_dist
    have hbase := T.dist_le (w.map ψ)
    rw [Walk.length_map, hw] at hbase
    exact hdist.trans hbase

private abbrev Bags {V I : Type*} [LinearOrder I] (G : SimpleGraph V)
    (X : I → Finset V) : Prop :=
  (∀ v, ∃ t, v ∈ X t) ∧ (∀ u v, G.Adj u v → ∃ t, u ∈ X t ∧ v ∈ X t) ∧
    ∀ v a b c, a ≤ b → b ≤ c → v ∈ X a → v ∈ X c → v ∈ X b

private theorem finiteBags {V I : Type*} [LinearOrder I] [Fintype I]
    {G : SimpleGraph V} {X : I → Finset V} (h : Bags G X) :
    ∃ Y : Fin (Fintype.card I) → Finset V, G.IsPathDecomposition Y ∧
      ∀ t, ∃ i, Y t = X i := by
  classical
  let e := (univ : Finset I).orderIsoOfFin (card_univ : (univ : Finset I).card = Fintype.card I)
  let j (i : I) := e.symm ⟨i, mem_univ _⟩
  have h j' : (e (j j')).val = j' := by simp [j]
  refine ⟨fun t => X (e t).val, ⟨?_, ?_, ?_⟩, fun t => ⟨(e t).val, rfl⟩⟩
  · intro v
    obtain ⟨t, ht⟩ := ‹Bags G X›.1 v
    exact ⟨j t, by simpa only [h] using ht⟩
  · intro u v huv
    obtain ⟨t, ht⟩ := ‹Bags G X›.2.1 u v huv
    exact ⟨j t, by simpa only [h] using ht⟩
  · intro v a b c hab hbc ha hc
    exact ‹Bags G X›.2.2 v _ _ _ (e.monotone hab) (e.monotone hbc) ha hc

private def WeightedBags {V : Type*} (G : SimpleGraph V) (weight : V → ℕ) (bound : ℕ) : Prop :=
  ∃ r, ∃ X : Fin r → Finset V, G.IsPathDecomposition X ∧
    ∀ t, ∑ v ∈ X t, weight v ≤ bound

private abbrev Block (B : ℕ) := Fin (4 * B + 4)

private def projectCopy {V : Type*} (w : V → ℕ) {B : ℕ} (x : V × Block B) : V ⊕ V :=
  if x.2.val < 2 * w x.1 then .inl x.1 else .inr x.1

open MetaMathlibExt.TreewidthDuality (ParentTree)

private def leafTree (F : ParentTree) : ParentTree where
  Node := F.Node ⊕ F.Node
  finite :=
    letI instFiniteNode : Finite F.Node := F.finite
    letI instFintypeNode := Fintype.ofFinite F.Node
    inferInstance
  root := .inl F.root
  parent
    | .inl v => .inl (F.parent v)
    | .inr v => .inl v
  depth
    | .inl v => F.depth v
    | .inr v => F.depth v + 1
  fixed := congrArg Sum.inl F.fixed
  down := by
    rintro (v | v) h
    · exact F.down v fun eq => h (congrArg Sum.inl eq)
    · exact Nat.lt_succ_self _

private theorem leafTree_adj (F : ParentTree)
    (a b : F.Node ⊕ F.Node) :
    (leafTree F).graph.Adj a b ↔
      match a, b with
      | .inl u, .inl v => F.graph.Adj u v
      | .inl u, .inr v => u = v
      | .inr u, .inl v => u = v
      | .inr _, .inr _ => False := by
  cases a <;> cases b <;>
    simp [leafTree, ParentTree.graph, SimpleGraph.fromRel_adj, eq_comm]

private def expandedGraph (F : ParentTree) (w : F.Node → ℕ) (B : ℕ) :
    SimpleGraph (F.Node × Block B) :=
  (leafTree F).graph.comap (projectCopy w)

private def inBlock {V : Type*} {B : ℕ} (v : V) : Block B ↪ V × Block B :=
  ⟨(v, ·), fun _ _ h => congrArg Prod.snd h⟩

open Classical in
private noncomputable def copies {V : Type*} (w : V → ℕ) (B : ℕ) (v : V) :
    Finset (V × Block B) :=
  (univ.filter fun j : Block B => j.val < 2 * w v).map (inBlock v)

open Classical in
private noncomputable def leaves {V : Type*} (w : V → ℕ) (B : ℕ) (v : V) :
    Finset (V × Block B) :=
  (univ.filter fun j : Block B => 2 * w v ≤ j.val).map (inBlock v)

private theorem mem_copies {V : Type*} {w : V → ℕ} {B : ℕ} {v : V} {x : V × Block B} :
    x ∈ copies w B v ↔ x.1 = v ∧ x.2.val < 2 * w v := by
  classical
  rcases x with ⟨u,j⟩
  simp only [copies, mem_map, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, he⟩
    change (v, a) = (u, j) at he
    cases he
    exact ⟨rfl, ha⟩
  · rintro ⟨rfl, hj⟩
    exact ⟨j, hj, rfl⟩

private theorem mem_leaves {V : Type*} {w : V → ℕ} {B : ℕ} {v : V} {x : V × Block B} :
    x ∈ leaves w B v ↔ x.1 = v ∧ 2 * w v ≤ x.2.val := by
  classical
  rcases x with ⟨u,j⟩
  simp only [leaves, mem_map, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, he⟩
    change (v, a) = (u, j) at he
    cases he
    exact ⟨rfl, ha⟩
  · rintro ⟨rfl, hj⟩
    exact ⟨j, hj, rfl⟩

private theorem card_copies {V : Type*} {w : V → ℕ} {B : ℕ} {v : V} (hw : w v ≤ B) :
    (copies w B v).card = 2 * w v := by
  classical
  let k : Block B := ⟨2 * w v, by omega⟩
  have h : (univ.filter fun j : Block B => j.val < 2 * w v) = Iio k := by
    ext j
    simp [k, Fin.lt_def]
  simp [copies, h, Fin.card_Iio, k]

private theorem card_leaves {V : Type*} {w : V → ℕ} {B : ℕ} {v : V} (hw : w v ≤ B) :
    2 * B + 1 < (leaves w B v).card := by
  classical
  let k : Block B := ⟨2 * w v, by omega⟩
  have h : (univ.filter fun j : Block B => 2 * w v ≤ j.val) = Ici k := by
    ext j
    simp [k, Fin.le_def]
  simp [leaves, h, Fin.card_Ici, k]
  omega

private theorem projectCopy_core {V : Type*} {w : V → ℕ} {B : ℕ} {v : V}
    {x : V × Block B} (hx : x ∈ copies w B v) : projectCopy w x = .inl v := by
  obtain ⟨he, hh⟩ := mem_copies.mp hx
  simp [projectCopy, he, hh]

private theorem projectCopy_leaf {V : Type*} {w : V → ℕ} {B : ℕ} {v : V}
    {x : V × Block B} (hx : x ∈ leaves w B v) : projectCopy w x = .inr v := by
  obtain ⟨he, hh⟩ := mem_leaves.mp hx
  simp [projectCopy, he, Nat.not_lt.mpr hh]

open Classical in
private theorem card_expanded {V : Type*} {w : V → ℕ} {B : ℕ} (hw : ∀ v, w v ≤ B)
    (S : Finset V) :
    (S.biUnion (copies w B)).card = 2 * ∑ v ∈ S, w v := by
  classical
  rw [card_biUnion, mul_sum]
  · exact sum_congr rfl fun v _ => card_copies (hw v)
  · intro a _ b _ hab
    exact disjoint_left.mpr fun x ha hb =>
      hab ((mem_copies.mp ha).1.symm.trans (mem_copies.mp hb).1)

private theorem expand_lower (F : ParentTree)
    {w : F.Node → ℕ} {B r : ℕ} (hw : ∀ v, 0 < w v ∧ w v ≤ B)
    {X : Fin r → Finset (F.Node × Block B)}
    (hX : (expandedGraph F w B).IsPathDecomposition X)
    (hB : ∀ t, (X t).card ≤ 2 * B + 1) : WeightedBags F.graph w B := by
  classical
  let instFiniteNode : Finite F.Node := F.finite
  let instFintypeNode := Fintype.ofFinite F.Node
  let first (x : F.Node × Block B) :=
    (univ.filter (fun t => x ∈ X t)).min' (by
      obtain ⟨t, ht⟩ := hX.1 x
      exact ⟨t, mem_filter.mpr ⟨mem_univ _, ht⟩⟩)
  have present (x) : x ∈ X (first x) := by
    have h : first x ∈ univ.filter (fun t => x ∈ X t) := min'_mem _ _
    exact (mem_filter.mp h).2
  have earliest {x t} (hx : x ∈ X t) : first x ≤ t :=
    min'_le (univ.filter fun t : Fin r => x ∈ X t) t (mem_filter.mpr ⟨mem_univ _, hx⟩)
  have meetLeaf {v x z} (hx : x ∈ copies w B v) (hz : z ∈ leaves w B v) :
      ∃ t, x ∈ X t ∧ z ∈ X t := by
    apply hX.2.1
    change (leafTree F).graph.Adj (projectCopy w x) (projectCopy w z)
    rw [projectCopy_core hx, projectCopy_leaf hz, leafTree_adj]
  have oneSide {v x y} (hx : x ∈ copies w B v) (hy : y ∈ copies w B v)
      (hxy : first x ≤ first y) : x ∈ X (first y) := by
    by_contra hab
    have hsub : leaves w B v ⊆ X (first y) := by
      intro z hz
      obtain ⟨a, hxa, hza⟩ := meetLeaf hx hz
      obtain ⟨b, hyb, hzb⟩ := meetLeaf hy hz
      have ha : a ≤ first y :=
        le_of_not_ge fun hh => hab (hX.2.2 x _ _ _ hxy hh (present x) hxa)
      exact hX.2.2 z _ _ _ ha (earliest hyb) hza hzb
    exact (not_le_of_gt (card_leaves (hw v).2)) ((card_le_card hsub).trans (hB _))
  have shared {S : Finset (F.Node × Block B)} (hne : S.Nonempty)
      (hp : ∀ x ∈ S, ∀ y ∈ S, first x ≤ first y → x ∈ X (first y)) :
      ∃ t, S ⊆ X t := by
    obtain ⟨y, hy, hmax⟩ := exists_max_image S first hne
    exact ⟨first y, fun x hx => hp x hx y hy (hmax x hx)⟩
  have cn (v) : (copies w B v).Nonempty :=
    card_pos.mp (by rw [card_copies (hw v).2]; have := (hw v).1; omega)
  let Y (t : Fin r) := univ.filter fun v => copies w B v ⊆ X t
  refine ⟨r, Y, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro v
    obtain ⟨t, ht⟩ := shared (cn v) fun _ hx _ hy => oneSide hx hy
    exact ⟨t, by simp [Y, ht]⟩
  · intro u v huv
    have across {a b x y} (hab : F.graph.Adj a b) (hx : x ∈ copies w B a)
        (hy : y ∈ copies w B b) (hxy : first x ≤ first y) : x ∈ X (first y) := by
      have hh : (expandedGraph F w B).Adj x y := by
        change (leafTree F).graph.Adj (projectCopy w x) (projectCopy w y)
        rwa [projectCopy_core hx, projectCopy_core hy, leafTree_adj]
      obtain ⟨t, ht, hs⟩ := hX.2.1 x y hh
      exact hX.2.2 x _ _ _ hxy (earliest hs) (present x) ht
    obtain ⟨t, ht⟩ := shared ((cn u).mono subset_union_left :
        (copies w B u ∪ copies w B v).Nonempty) (hp := by
      intro x hx y hy hxy
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
      · exact oneSide hx hy hxy
      · exact across huv hx hy hxy
      · exact across huv.symm hx hy hxy
      · exact oneSide hx hy hxy)
    refine ⟨t, ?_, ?_⟩
    · exact mem_filter.mpr ⟨mem_univ _, subset_union_left.trans ht⟩
    · exact mem_filter.mpr ⟨mem_univ _, subset_union_right.trans ht⟩
  · intro v a b c hab hbc ha hc
    simp only [Y, mem_filter, mem_univ, true_and] at ha hc ⊢
    exact fun x hx => hX.2.2 x _ _ _ hab hbc (ha hx) (hc hx)
  · intro t
    have hsub : (Y t).biUnion (copies w B) ⊆ X t := by
      intro x hx
      obtain ⟨v, hv, hx⟩ := mem_biUnion.mp hx
      exact ((mem_filter.mp hv).2) hx
    have h := (card_le_card hsub).trans (hB t)
    rw [card_expanded (fun v => (hw v).2)] at h
    omega

private theorem expand_upper (F : ParentTree)
    {w : F.Node → ℕ} {B : ℕ} (hw : ∀ v, w v ≤ B) (H : WeightedBags F.graph w B) :
    (expandedGraph F w B).HasPathwidthAtMost (2 * B) := by
  classical
  let instFiniteNode : Finite F.Node := F.finite
  let instFintypeNode := Fintype.ofFinite F.Node
  obtain ⟨r, X, hX, hB⟩ := H
  choose tick ht using hX.1
  let V := F.Node × Block B
  let m := Fintype.card V
  let e : V ≃ Fin m := Fintype.equivFin V
  let s (x : V) : Fin (m + 1) := (e x).castSucc
  have si : Function.Injective s := fun _ _ h => e.injective (Fin.castSucc_injective _ h)
  let I := Fin r ×ₗ Fin (m + 1)
  let addAt (i : I) (x : V) : Prop :=
    x ∈ leaves w B x.1 ∧ (ofLex i).1 = tick x.1 ∧ (ofLex i).2 = s x
  let Y (i : I) : Finset V :=
    ((X (ofLex i).1).biUnion (copies w B)) ∪ (univ.filter (addAt i))
  have getMem {i : I} {x : V} :
      x ∈ Y i ↔ (x.1 ∈ X (ofLex i).1 ∧ x ∈ copies w B x.1) ∨ addAt i x := by
    simp only [Y, mem_union, mem_biUnion, mem_filter, mem_univ, true_and]
    apply or_congr_left
    constructor
    · rintro ⟨v, hv, hx⟩
      obtain ⟨he, _⟩ := mem_copies.mp hx
      subst v
      exact ⟨hv, hx⟩
    · rintro ⟨hv, hx⟩
      exact ⟨x.1, hv, hx⟩
  have exclusive {x : V} (ha : x ∈ copies w B x.1) (hb : x ∈ leaves w B x.1) : False :=
    (not_le_of_gt (mem_copies.mp ha).2) (mem_leaves.mp hb).2
  have spl (x : V) : x ∈ copies w B x.1 ∨ x ∈ leaves w B x.1 := by
    rcases lt_or_ge x.2.val (2 * w x.1) with h | h
    · exact Or.inl (mem_copies.mpr ⟨rfl, h⟩)
    · exact Or.inr (mem_leaves.mpr ⟨rfl, h⟩)
  have hY : Bags (expandedGraph F w B) Y := by
    refine ⟨?_, ?_, ?_⟩
    · intro x
      refine ⟨toLex (tick x.1, s x), getMem.mpr ?_⟩
      rcases spl x with hc | hl
      · exact .inl ⟨ht _, hc⟩
      · exact .inr ⟨hl, rfl, rfl⟩
    · intro x y he
      change (leafTree F).graph.Adj (projectCopy w x) (projectCopy w y) at he
      rcases spl x with hc | hl <;> rcases spl y with hc' | hl'
      · rw [projectCopy_core hc, projectCopy_core hc', leafTree_adj] at he
        obtain ⟨t, htx, hty⟩ := hX.2.1 _ _ he
        exact ⟨toLex (t, s x), getMem.mpr (.inl ⟨htx, hc⟩), getMem.mpr (.inl ⟨hty, hc'⟩)⟩
      · rw [projectCopy_core hc, projectCopy_leaf hl', leafTree_adj] at he
        refine ⟨toLex (tick y.1, s y), getMem.mpr (.inl ⟨?_, hc⟩),
          getMem.mpr (.inr ⟨hl', rfl, rfl⟩)⟩
        change x.1 ∈ X (tick y.1)
        rw [he]
        exact ht _
      · rw [projectCopy_leaf hl, projectCopy_core hc', leafTree_adj] at he
        refine ⟨toLex (tick x.1, s x), getMem.mpr (.inr ⟨hl, rfl, rfl⟩),
          getMem.mpr (.inl ⟨?_, hc'⟩)⟩
        change y.1 ∈ X (tick x.1)
        rw [← he]
        exact ht _
      · rw [projectCopy_leaf hl, projectCopy_leaf hl', leafTree_adj] at he
        exact he.elim
    · intro x a b c hab hbc ha hc
      rcases getMem.mp ha with h₁ | h₁ <;> rcases getMem.mp hc with h₂ | h₂
      · exact getMem.mpr (.inl ⟨hX.2.2 _ _ _ _ (Prod.Lex.monotone_fst _ _ hab)
          (Prod.Lex.monotone_fst _ _ hbc) h₁.1 h₂.1, h₁.2⟩)
      · exact (exclusive h₁.2 h₂.1).elim
      · exact (exclusive h₂.2 h₁.1).elim
      · have he : a = c := ofLex.injective (Prod.ext (h₁.2.1.trans h₂.2.1.symm)
          (h₁.2.2.trans h₂.2.2.symm))
        exact le_antisymm hab (he ▸ hbc) ▸ ha
  obtain ⟨Z, hZ, hvalues⟩ := finiteBags hY
  refine ⟨_, Z, hZ, fun t => ?_⟩
  obtain ⟨i, hi⟩ := hvalues t
  rw [hi]
  have hcard : (univ.filter (addAt i)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    exact si (((mem_filter.mp hx).2.2.2).symm.trans ((mem_filter.mp hy).2.2.2))
  exact (card_union_le _ _).trans (by
    rw [card_expanded hw]
    have hh := hB (ofLex i).1
    omega)

private abbrev TreeNode (n m : ℕ) := Fin 2 ⊕ (Fin n × Fin (2 * (m + 1)))

private def head {n m : ℕ} : TreeNode n m := .inl 0

private def cap {n m : ℕ} : TreeNode n m := .inl 1

private def leg {n m : ℕ} (j : Fin n) (d : ℕ) (hd : d < 2 * (m + 1)) :
    TreeNode n m := .inr (j, ⟨d, hd⟩)

private def light {n m : ℕ} (j : Fin n) (i : Fin (m + 1)) : TreeNode n m :=
  leg j (2 * i.val) (by have := i.isLt; omega)

private def heavy {n m : ℕ} (j : Fin n) (i : Fin (m + 1)) : TreeNode n m :=
  leg j (2 * i.val + 1) (by have := i.isLt; omega)

private def parent {n m : ℕ} : TreeNode n m → TreeNode n m
  | .inl _ => head
  | .inr (j, d) => if d.val = 0 then head else leg j (d.val - 1) (by omega)

private def depth {n m : ℕ} : TreeNode n m → ℕ
  | .inl c => c.val
  | .inr (_, d) => d.val + 1

private def branches (n m : ℕ) : ParentTree where
  Node := TreeNode n m
  root := head
  parent := parent
  depth := depth
  fixed := rfl
  down := by
    rintro (c | ⟨j,d⟩) h
    · change 0 < c.val
      apply Nat.pos_of_ne_zero
      intro e
      exact h (congrArg Sum.inl (Fin.ext e))
    · dsimp [parent]
      split
      · change 0 < d.val + 1
        omega
      · change d.val - 1 + 1 < d.val + 1
        omega

private theorem adj_cap {n m : ℕ} : (branches n m).graph.Adj head cap := by
  apply Adj.symm
  exact (branches n m).adj_parent (t := cap) (by simp [branches, cap, head])

private theorem adj_first {n m : ℕ} (j : Fin n) :
    (branches n m).graph.Adj (light j 0) head := by
  exact (branches n m).adj_parent (t := light j 0) (by simp [light, leg, branches, head])

private theorem adj_prev {n m : ℕ} (j : Fin n) {d : ℕ} (hd : d + 1 < 2 * (m + 1)) :
    (branches n m).graph.Adj (leg j (d + 1) hd) (leg j d (by omega)) := by
  simpa only [branches, leg, parent, Fin.val_mk, Nat.add_one_ne_zero, ite_false,
    Nat.add_sub_cancel] using (branches n m).adj_parent (t := leg j (d + 1) hd)
      (by simp [leg, branches, head])

private def rowOf {m : ℕ} (d : Fin (2 * (m + 1))) : Fin (m + 1) :=
  ⟨d.val / 2, by have := d.isLt; omega⟩

private def treeWeight {n m : ℕ} (A : Fin (m + 1) → Fin n → ℕ)
    (b : Fin (m + 1) → ℕ) : TreeNode n m → ℕ
  | .inl c => if c = 0 then b 0 + 1 else b 0
  | .inr (j,d) =>
    if d.val % 2 = 0 then A (rowOf d) j else b 0 + 1 + (b 0 - b (rowOf d))

private theorem light_weight {n m : ℕ} (A : Fin (m + 1) → Fin n → ℕ) (b) (j i) :
    treeWeight A b (light j i) = A i j := by
  have h : rowOf (⟨2 * i.val, by have := i.isLt; omega⟩ : Fin (2 * (m + 1))) = i :=
    Fin.ext (by simp [rowOf])
  simp [treeWeight, light, leg, h]

private theorem heavy_weight {n m : ℕ} (A : Fin (m + 1) → Fin n → ℕ) (b) (j i) :
    treeWeight A b (heavy j i) = b 0 + 1 + (b 0 - b i) := by
  have h : rowOf (⟨2 * i.val + 1, by have := i.isLt; omega⟩ : Fin (2 * (m + 1))) = i :=
    Fin.ext (by change (2 * i.val + 1) / 2 = i.val; omega)
  simp [treeWeight, heavy, leg, h]

private theorem head_weight {n m : ℕ} (A : Fin (m + 1) → Fin n → ℕ) (b) :
    treeWeight A b head = b 0 + 1 := by simp [treeWeight, head]

private theorem cap_weight {n m : ℕ} (A : Fin (m + 1) → Fin n → ℕ) (b) :
    treeWeight A b cap = b 0 := by simp [treeWeight, cap]

private theorem sum_pair_le {V : Type*} {X : Finset V} {w : V → ℕ} {a b : V}
    (ha : a ∈ X) (hb : b ∈ X) (he : a ≠ b) :
    w a + w b ≤ ∑ v ∈ X, w v := by
  classical
  have h := sum_le_sum_of_subset_of_nonneg (f := w)
    (insert_subset_iff.mpr ⟨ha, singleton_subset_iff.mpr hb⟩)
    (fun _ _ _ => Nat.zero_le _)
  simpa [he] using h

private def Balanced {n m : ℕ} (A : Fin (m + 1) → Fin n → ℕ)
    (b : Fin (m + 1) → ℕ) : Prop :=
  ∃ s : Finset (Fin n), ∀ i, ∑ j ∈ s, A i j = b i

private theorem weightedBranches_sound {n m : ℕ}
    {A : Fin (m + 1) → Fin n → ℕ} {b : Fin (m + 1) → ℕ}
    (hA : ∀ i j, 0 < A i j) (hmono : ∀ j, Antitone fun i => A i j)
    (hb : ∀ i, b i ≤ b 0) (htotal : ∀ i, ∑ j, A i j = 2 * b i)
    (H : WeightedBags (branches n m).graph (treeWeight A b) (2 * b 0 + 1)) :
    Balanced A b := by
  classical
  obtain ⟨r, X, hX, hsize⟩ := H
  let w := treeWeight A b
  obtain ⟨center, hhead, hcap⟩ := hX.2.1 _ _ adj_cap
  have noLeg {j d hd} : leg j d hd ∉ X center := by
    intro hx
    have hne : leg j d hd ≠ head := by simp [leg, head]
    have hc : leg j d hd ≠ cap := by simp [leg, cap]
    let Y : Finset (TreeNode n m) := {leg j d hd, head, cap}
    have hsub : Y ⊆ X center :=
      insert_subset_iff.mpr ⟨hx, insert_subset_iff.mpr ⟨hhead, singleton_subset_iff.mpr hcap⟩⟩
    have h := (sum_le_sum_of_subset_of_nonneg (f := w) hsub (fun _ _ _ => Nat.zero_le _)).trans
      (hsize center)
    have hp : 0 < w (leg j d hd) := by
      dsimp [w, treeWeight, leg]
      split
      · exact hA _ _
      · omega
    have hhc : (head : TreeNode n m) ≠ cap := by simp [head, cap]
    rw [show Y = insert (leg j d hd) (insert head {cap}) from rfl, sum_insert
      (by simp [hne, hc]), sum_insert (by simpa using hhc), sum_singleton] at h
    change treeWeight A b (leg j d hd) + (treeWeight A b head + treeWeight A b cap) ≤ _ at h
    rw [head_weight, cap_weight] at h
    change 0 < treeWeight A b (leg j d hd) at hp
    omega
  have sameSide {j d hd} {a c : Fin r} (ha : leg j d hd ∈ X a) (hc : leg j d hd ∈ X c) :
      a < center ↔ c < center := by
    constructor <;> intro h
    · exact lt_of_not_ge fun hn => noLeg (hX.2.2 _ _ _ _ h.le hn ha hc)
    · exact lt_of_not_ge fun hn => noLeg (hX.2.2 _ _ _ _ h.le hn hc ha)
  choose time htime using fun j : Fin n => hX.1 (light j 0)
  let left : Finset (Fin n) := univ.filter fun j => time j < center
  have legSide (j : Fin n) (d : ℕ) (hd : d < 2 * (m + 1)) (t : Fin r)
      (ht : leg j d hd ∈ X t) : t < center ↔ j ∈ left := by
    induction d generalizing t with
    | zero =>
      simp only [left, mem_filter, mem_univ, true_and]
      exact sameSide ht (htime j)
    | succ d ih =>
      obtain ⟨s, hs, hp⟩ := hX.2.1 _ _ (adj_prev j hd)
      exact (sameSide ht hs).trans (ih (by omega) s hp)
  let Between (a t b : Fin r) := (a ≤ t ∧ t ≤ b) ∨ (b ≤ t ∧ t ≤ a)
  have bridge {a t b : Fin r} {v : TreeNode n m}
      (ht : Between a t b) (ha : v ∈ X a) (hb : v ∈ X b) : v ∈ X t := by
    rcases ht with h | h
    · exact hX.2.2 _ _ _ _ h.1 h.2 ha hb
    · exact hX.2.2 _ _ _ _ h.1 h.2 hb ha
  have splitBetween {a t b c : Fin r} (h : Between a t b) :
      Between a t c ∨ Between c t b := by
    dsimp [Between] at *
    omega
  have branchCover (j : Fin n) (d : ℕ) (hd : d < 2 * (m + 1)) (s t : Fin r)
      (hs : leg j d hd ∈ X s) (hst : Between center t s) :
      head ∈ X t ∨ ∃ e : Fin (2 * (m + 1)), e.val ≤ d ∧ leg j e.val e.isLt ∈ X t := by
    induction d generalizing s with
    | zero =>
      obtain ⟨u, hu, hu'⟩ := hX.2.1 _ _ (adj_first (m := m) j)
      rcases splitBetween (c := u) hst with h | h
      · exact .inl (bridge h hhead hu')
      · exact .inr ⟨⟨0, hd⟩, le_rfl, bridge h hu hs⟩
    | succ d ih =>
      obtain ⟨u, hu, hu'⟩ := hX.2.1 _ _ (adj_prev j hd)
      rcases splitBetween (c := u) hst with h | h
      · rcases ih (by omega) u hu' h with h | ⟨e, he, hmem⟩
        · exact .inl h
        · exact .inr ⟨e, by omega, hmem⟩
      · exact .inr ⟨⟨d + 1, hd⟩, le_rfl, bridge h hu hs⟩
  have edgeTime (i : Fin (m + 1)) (j : Fin n) :
      ∃ t, light j i ∈ X t ∧ heavy j i ∈ X t :=
    hX.2.1 _ _ (adj_prev j (d := 2 * i.val) (by have := i.isLt; omega)).symm
  choose q hq using edgeTime
  have qleft (i) (j) : q i j < center ↔ j ∈ left :=
    legSide j _ _ _ (hq i j).2
  have qright (i) (j) (hj : j ∉ left) : center ≤ q i j :=
    le_of_not_gt fun h => hj ((qleft i j).mp h)
  have sideBound (i : Fin (m + 1)) (S : Finset (Fin n)) (j : Fin n) (hj : j ∈ S)
      (hbetween : ∀ a ∈ S, Between center (q i j) (q i a)) :
      ∑ a ∈ S, A i a ≤ b i := by
    let t := q i j
    have hH := (hq i j).2
    have hex {v : TreeNode n m} (hv : v ∈ X t) (hne : v ≠ heavy j i)
        (hbig : b 0 + 1 ≤ w v) : False := by
      have hh := (sum_pair_le (w := w) hv hH hne).trans (hsize t)
      change w v + treeWeight A b (heavy j i) ≤ _ at hh
      rw [heavy_weight] at hh
      omega
    have select (a : Fin n) (ha : a ∈ S) :
        ∃ d : Fin (2 * (m + 1)), leg a d.val d.isLt ∈ X t ∧
          A i a ≤ w (leg a d.val d.isLt) ∧ leg a d.val d.isLt ≠ heavy j i := by
      by_cases h : a = j
      · subst a
        refine ⟨⟨2 * i.val, by have := i.isLt; omega⟩, (hq i j).1, ?_, ?_⟩
        · exact (light_weight A b j i).ge
        · simp [leg, heavy, Fin.ext_iff]
      · rcases branchCover a (2 * i.val + 1) (by have := i.isLt; omega)
          (q i a) t (hq i a).2 (hbetween a ha) with hroot | ⟨d, hd, hmem⟩
        · exact (hex hroot (by simp [head, heavy, leg]) (head_weight A b).ge).elim
        · have hn : leg a d.val d.isLt ≠ heavy j i := by
            simpa [leg, heavy] using fun hh _ => h hh
          refine ⟨d, hmem, ?_, hn⟩
          by_cases he : d.val % 2 = 0
          · change A i a ≤ (if d.val % 2 = 0 then A (rowOf d) a else _)
            rw [ite_eq_left he]
            exact hmono a (by change d.val / 2 ≤ i.val; omega)
          · exfalso
            apply hex hmem hn
            change b 0 + 1 ≤ (if d.val % 2 = 0 then _ else b 0 + 1 + (b 0 - b (rowOf d)))
            rw [ite_eq_right he]
            omega
    let f (a : Fin n) : TreeNode n m :=
      if ha : a ∈ S then
        let d := Classical.choose (select a ha)
        leg a d.val d.isLt
      else head
    have hf (a) (ha : a ∈ S) :
        f a ∈ X t ∧ A i a ≤ w (f a) ∧ f a ≠ heavy j i := by
      simpa [f, ha] using Classical.choose_spec (select a ha)
    let col : TreeNode n m → ℕ
      | .inl _ => 0
      | .inr (j, _) => j.val
    have f_col (a) (ha : a ∈ S) : col (f a) = a.val := by simp [f, ha, col, leg]
    have hi : Set.InjOn f S := by
      intro a ha c hc h
      exact Fin.ext ((f_col a ha).symm.trans ((congrArg col h).trans (f_col c hc)))
    have hn : heavy j i ∉ S.image f := by
      rintro h
      obtain ⟨a, ha, he⟩ := mem_image.mp h
      exact (hf a ha).2.2 he
    have hsub : insert (heavy j i) (S.image f) ⊆ X t := by
      refine insert_subset_iff.mpr ⟨hH, ?_⟩
      rintro _ h
      obtain ⟨a, ha, rfl⟩ := mem_image.mp h
      exact (hf a ha).1
    have hh := (sum_le_sum_of_subset_of_nonneg (f := w) hsub
      (fun _ _ _ => Nat.zero_le _)).trans (hsize t)
    rw [sum_insert hn, sum_image hi] at hh
    have hl := sum_le_sum fun a ha => (hf a ha).2.1
    have he : w (heavy j i) = b 0 + 1 + (b 0 - b i) := heavy_weight A b j i
    have := hb i
    omega
  refine ⟨left, fun i => ?_⟩
  have hl : ∑ j ∈ left, A i j ≤ b i := by
    rcases left.eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨j, hj, hmax⟩ := exists_max_image left (q i) h
    apply sideBound i left j hj
    intro a ha
    exact .inr ⟨hmax a ha, ((qleft i j).mpr hj).le⟩
  have hr : ∑ j ∈ leftᶜ, A i j ≤ b i := by
    rcases (leftᶜ : Finset (Fin n)).eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨j, hj, hmin⟩ := exists_min_image leftᶜ (q i) h
    apply sideBound i leftᶜ j hj
    intro a ha
    exact .inl ⟨qright i j (mem_compl.mp hj), hmin a ha⟩
  have h := sum_add_sum_compl left (A i)
  rw [htotal] at h
  omega

private theorem intervals_to_weighted {V : Type*} [Fintype V] {G : SimpleGraph V}
    {w : V → ℕ} {B : ℕ} (L U : V → ℤ) (hLU : ∀ v, L v ≤ U v)
    (hE : ∀ a b, G.Adj a b → L a ≤ U b ∧ L b ≤ U a)
    (hW : ∀ t, ∑ v ∈ (univ.filter fun v => L v ≤ t ∧ t ≤ U v), w v ≤ B) :
    WeightedBags G w B := by
  classical
  let T := (univ.image L) ∪ (univ.image U)
  let Y (t : T) := univ.filter fun v => L v ≤ t.val ∧ t.val ≤ U v
  have hh : Bags G Y := by
    refine ⟨?_, ?_, ?_⟩
    · intro v
      exact ⟨⟨L v, mem_union_left _ (mem_image_of_mem L (mem_univ v))⟩, by simp [Y, hLU]⟩
    · intro a b hab
      obtain ⟨ha, hb⟩ := hE a b hab
      have ht : max (L a) (L b) ∈ T := by
        rcases le_total (L a) (L b) with h | h
        · rw [max_eq_right h]
          exact mem_union_left _ (mem_image_of_mem L (mem_univ b))
        · rw [max_eq_left h]
          exact mem_union_left _ (mem_image_of_mem L (mem_univ a))
      exact ⟨⟨_, ht⟩, by simp [Y, max_le_iff, hLU, ha, hb]⟩
    · intro v a b c hab hbc ha hc
      simp only [Y, mem_filter, mem_univ, true_and] at ha hc ⊢
      change a.val ≤ b.val at hab
      change b.val ≤ c.val at hbc
      exact ⟨ha.1.trans hab, hbc.trans hc.2⟩
  obtain ⟨Z, hZ, hz⟩ := finiteBags hh
  refine ⟨_, Z, hZ, fun t => ?_⟩
  obtain ⟨u, hu⟩ := hz t
  rw [hu]
  exact hW u.val

private def moment {n : ℕ} (i : ℕ) (j : Fin n) : ℕ := 2 + 2 * (i * n + j.val)

private theorem moment_separated {n : ℕ} {i k : ℕ} {j a : Fin n}
    (h : i < k ∨ (i = k ∧ j < a)) : moment i j + 1 < moment k a := by
  rcases h with h | ⟨rfl, h⟩
  · have hm := Nat.mul_le_mul_right n (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at hm
    have := j.isLt
    unfold moment
    omega
  · change j.val < a.val at h
    unfold moment
    omega

private def startLight {n : ℕ} (i : ℕ) (j : Fin n) : ℕ :=
  if i = 0 then 1 else moment (i - 1) j + 1

private theorem startLight_pos {n : ℕ} (i : ℕ) (j : Fin n) : 0 < startLight i j := by
  unfold startLight
  split <;> omega

private theorem startLight_le {n : ℕ} (i : ℕ) (j : Fin n) :
    startLight i j ≤ moment i j := by
  by_cases hi : i = 0
  · simp [startLight, hi, moment]; omega
  · rw [startLight, ite_eq_right hi]
    exact (moment_separated (Or.inl (by omega)) (j := j) (a := j)).le

private theorem weightedBranches_complete {n m : ℕ} (hn : 0 < n)
    {A : Fin (m + 1) → Fin n → ℕ} {b : Fin (m + 1) → ℕ}
    (hmono : ∀ j, Antitone fun i => A i j) (hb : ∀ i, b i ≤ b 0)
    (htotal : ∀ i, ∑ j, A i j = 2 * b i) (h : Balanced A b) :
    WeightedBags (branches n m).graph (treeWeight A b) (2 * b 0 + 1) := by
  classical
  obtain ⟨s, hs⟩ := h
  have hs' (i) : ∑ j ∈ sᶜ, A i j = b i := by
    have hh := sum_add_sum_compl s (A i)
    rw [hs, htotal] at hh
    omega
  let flip (j : Fin n) (l u : ℕ) : ℤ × ℤ :=
    if j ∈ s then (-(u : ℤ), -(l : ℤ)) else (l, u)
  let interval : TreeNode n m → ℤ × ℤ
    | .inl v => if v = 0 then (-1, 1) else (0, 0)
    | .inr (j, d) => if d.val % 2 = 0 then
        flip j (startLight (d.val / 2) j) (moment (d.val / 2) j)
      else flip j (moment (d.val / 2) j) (moment (d.val / 2) j + 1)
  let L := Prod.fst ∘ interval
  let U := Prod.snd ∘ interval
  let X (t : ℤ) : Finset (TreeNode n m) := univ.filter fun v => L v ≤ t ∧ t ≤ U v
  let atTime (j : Fin n) (d : ℕ) : ℤ := if j ∈ s then -(d : ℤ) else d
  have subinterval {j l u d} (h₁ : l ≤ d) (h₂ : d ≤ u) :
      (flip j l u).1 ≤ atTime j d ∧ atTime j d ≤ (flip j l u).2 := by
    by_cases hj : j ∈ s <;> simp [flip, atTime, hj, h₁, h₂]
  have rootInterval : interval head = (-1, 1) := rfl
  have capInterval : interval cap = (0, 0) := rfl
  have lightInterval (j i) :
      interval (light j i) = flip j (startLight i.val j) (moment i.val j) := by
    simp [interval, light, leg]
  have heavyInterval (j i) :
      interval (heavy j i) = flip j (moment i.val j) (moment i.val j + 1) := by
    have hd : (2 * i.val + 1) / 2 = i.val := by omega
    simp [interval, heavy, leg, hd]
  have typed (j : Fin n) (d : Fin (2 * (m + 1))) :
      (Sum.inr (j, d) : TreeNode n m) = light j (rowOf d) ∨
        Sum.inr (j, d) = heavy j (rowOf d) := by
    by_cases h : d.val % 2 = 0
    · left
      congr 2
      apply Fin.ext
      change d.val = 2 * (d.val / 2)
      omega
    · right
      congr 2
      apply Fin.ext
      change d.val = 2 * (d.val / 2) + 1
      omega
  have mem_iff (t : ℤ) (v : TreeNode n m) : v ∈ X t ↔ L v ≤ t ∧ t ≤ U v := by simp [X]
  have mem_light (t : ℤ) (j : Fin n) (i : Fin (m + 1)) :
      light j i ∈ X t ↔
        (flip j (startLight i.val j) (moment i.val j)).1 ≤ t ∧
          t ≤ (flip j (startLight i.val j) (moment i.val j)).2 := by
    rw [mem_iff]
    change (interval (light j i)).1 ≤ t ∧ t ≤ (interval (light j i)).2 ↔ _
    rw [lightInterval]
  have mem_heavy (t : ℤ) (j : Fin n) (i : Fin (m + 1)) :
      heavy j i ∈ X t ↔
        (flip j (moment i.val j) (moment i.val j + 1)).1 ≤ t ∧
          t ≤ (flip j (moment i.val j) (moment i.val j + 1)).2 := by
    rw [mem_iff]
    change (interval (heavy j i)).1 ≤ t ∧ t ≤ (interval (heavy j i)).2 ↔ _
    rw [heavyInterval]
  have mem_head (t : ℤ) : head ∈ X t ↔ -1 ≤ t ∧ t ≤ 1 := by
    rw [mem_iff]
    rfl
  have mem_cap (t : ℤ) : cap ∈ X t ↔ t = 0 := by
    rw [mem_iff]
    change (0 : ℤ) ≤ t ∧ t ≤ 0 ↔ _
    omega
  have light_here (j i) : light j i ∈ X (atTime j (moment i.val j)) :=
    (mem_light ..).mpr (subinterval (startLight_le ..) le_rfl)
  have heavy_here (j i) : heavy j i ∈ X (atTime j (moment i.val j)) :=
    (mem_heavy ..).mpr (subinterval le_rfl (Nat.le_succ _))
  have all_present (v) : ∃ t, v ∈ X t := by
    rcases v with c | ⟨j,d⟩
    · fin_cases c
      · exact ⟨0, (mem_head _).mpr (by decide)⟩
      · exact ⟨0, (mem_cap _).mpr rfl⟩
    · rcases typed j d with h | h
      · exact ⟨_, h ▸ light_here j (rowOf d)⟩
      · exact ⟨_, h ▸ heavy_here j (rowOf d)⟩
  have parent_present {v : TreeNode n m} (hv : v ≠ head) :
      ∃ t, v ∈ X t ∧ parent v ∈ X t := by
    rcases v with c | ⟨j,d⟩
    · fin_cases c
      · exact (hv rfl).elim
      · exact ⟨0, (mem_cap _).mpr rfl, (mem_head _).mpr (by decide)⟩
    · by_cases hz : d.val = 0
      · have he : (Sum.inr (j,d) : TreeNode n m) = light j 0 :=
          congrArg (fun a => Sum.inr (j,a)) (Fin.ext hz)
        refine ⟨atTime j 1, ?_, ?_⟩
        · rw [he, mem_light]
          exact subinterval (by simp [startLight]) (by unfold moment; omega)
        · simp only [parent, hz, ite_true, mem_head]
          by_cases h : j ∈ s <;> simp [atTime, h]
      · rw [parent, ite_eq_right hz]
        let i := rowOf d
        by_cases hp : d.val % 2 = 0
        · let k : Fin (m + 1) := ⟨i.val - 1, by have := i.isLt; omega⟩
          have hL : (Sum.inr (j,d) : TreeNode n m) = light j i := by
            congr 2
            apply Fin.ext
            change d.val = 2 * (d.val / 2)
            omega
          have hH : leg j (d.val - 1) (by omega) = (heavy j k : TreeNode n m) := by
            unfold leg heavy
            congr 2
            apply Fin.ext
            change d.val - 1 = 2 * (d.val / 2 - 1) + 1
            omega
          have hi : i.val ≠ 0 := by
            change d.val / 2 ≠ 0
            omega
          have he : startLight i.val j = moment k.val j + 1 := by simp [startLight, hi, k]
          refine ⟨atTime j (moment k.val j + 1), ?_, ?_⟩
          · rw [hL, mem_light, he]
            exact subinterval le_rfl (he ▸ startLight_le _ _)
          · rw [hH, mem_heavy]
            exact subinterval (Nat.le_succ _) le_rfl
        · have hH : (Sum.inr (j,d) : TreeNode n m) = heavy j i := by
            congr 2
            apply Fin.ext
            change d.val = 2 * (d.val / 2) + 1
            omega
          have hL : leg j (d.val - 1) (by omega) = (light j i : TreeNode n m) := by
            unfold leg light
            congr 2
            apply Fin.ext
            change d.val - 1 = 2 * (d.val / 2)
            omega
          exact ⟨_, hH ▸ heavy_here j i, hL ▸ light_here j i⟩
  apply intervals_to_weighted L U
  · intro v
    obtain ⟨t, ht⟩ := all_present v
    exact ((mem_iff ..).mp ht).1.trans ((mem_iff ..).mp ht).2
  · intro a c hac
    change a ≠ c ∧ (parent a = c ∨ parent c = a) at hac
    have ex : ∃ t, a ∈ X t ∧ c ∈ X t := by
      rcases hac.2 with h | h
      · subst c
        exact parent_present (fun h => hac.1 (h ▸ rfl))
      · subst a
        have hne : c ≠ head := by
          intro hc
          subst c
          exact hac.1 rfl
        obtain ⟨t, ht, ht'⟩ := parent_present hne
        exact ⟨t, ht', ht⟩
    obtain ⟨t, ha, hc⟩ := ex
    have ha' := (mem_iff ..).mp ha
    have hc' := (mem_iff ..).mp hc
    exact ⟨ha'.1.trans hc'.2, hc'.1.trans ha'.2⟩
  · change ∀ t, ∑ v ∈ X t, treeWeight A b v ≤ _
    intro t
    let Side : Finset (Fin n) := if t < 0 then s else sᶜ
    have lightTime {j i} (h : light j i ∈ X t) :
        t ≠ 0 ∧ j ∈ Side ∧ startLight i.val j ≤ t.natAbs ∧ t.natAbs ≤ moment i.val j := by
      have hp := startLight_pos i.val j
      have hmem := (mem_light ..).mp h
      by_cases hj : j ∈ s
      · simp only [flip, hj, ite_true] at hmem
        have ht : t < 0 := by omega
        simp only [Side, ht, ite_true, hj, true_and]
        omega
      · simp only [flip, hj, ite_false] at hmem
        have ht : 0 < t := by omega
        simp only [Side, not_lt_of_ge ht.le, ite_false, mem_compl, hj, not_false_eq_true, true_and]
        omega
    have heavyTime {j i} (h : heavy j i ∈ X t) :
        1 < t.natAbs ∧ moment i.val j ≤ t.natAbs ∧ t.natAbs ≤ moment i.val j + 1 := by
      have hmem := (mem_heavy ..).mp h
      have hp : 2 ≤ moment i.val j := by unfold moment; omega
      by_cases hj : j ∈ s <;> simp only [flip, hj, ite_true, ite_false] at hmem <;> omega
    have row_unique {j i a} (hi : light j i ∈ X t) (ha : light j a ∈ X t) :
        i = a := by
      suffices ∀ {k d}, light j k ∈ X t → light j d ∈ X t → k < d → False by
        rcases lt_trichotomy i a with h | h | h
        · exact (this hi ha h).elim
        · exact h
        · exact (this ha hi h).elim
      intro k d hk hd hkd
      have h₁ := (lightTime hk).2.2.2
      have h₂ := (lightTime hd).2.2.1
      change k.val < d.val at hkd
      have hzero : d.val ≠ 0 := by omega
      rw [startLight, ite_eq_right hzero] at h₂
      rcases lt_or_eq_of_le (show k.val ≤ d.val - 1 by omega) with h | h
      · have := moment_separated (j := j) (a := j) (Or.inl h)
        omega
      · rw [← h] at h₂
        omega
    have light_load (Y : Finset (TreeNode n m)) (i : Fin (m + 1))
        (hY : ∀ v ∈ Y, ∃ j a, v = light j a ∧ i ≤ a ∧ v ∈ X t) :
        ∑ v ∈ Y, treeWeight A b v ≤ b i := by
      let col : TreeNode n m → Fin n
        | .inl _ => ⟨0, hn⟩
        | .inr (j, _) => j
      have hbSide : ∑ j ∈ Side, A i j = b i := by
        unfold Side
        split
        · exact hs i
        · exact hs' i
      rw [← hbSide]
      have inj : Set.InjOn col Y := by
        intro v hv u hu he
        obtain ⟨j, a, rfl, _, hv⟩ := hY v hv
        obtain ⟨k, d, rfl, _, hu⟩ := hY u hu
        change j = k at he
        subst k
        rw [row_unique hv hu]
      calc
        ∑ v ∈ Y, treeWeight A b v ≤ ∑ v ∈ Y, A i (col v) := by
          apply sum_le_sum
          intro v hv
          obtain ⟨j, a, rfl, ha, _⟩ := hY v hv
          rw [light_weight]
          exact hmono j ha
        _ = ∑ j ∈ Y.image col, A i j := (sum_image inj).symm
        _ ≤ ∑ j ∈ Side, A i j := by
          have hmap : Y.image col ⊆ Side := by
            intro j hj
            obtain ⟨v, hv, he⟩ := mem_image.mp hj
            obtain ⟨k, a, h, _, hx⟩ := hY v hv
            subst v
            change k = j at he
            exact he ▸ (lightTime hx).2.1
          exact sum_le_sum_of_subset_of_nonneg hmap (fun _ _ _ => Nat.zero_le _)
    by_cases ht : t = 0
    · have hh : X t ⊆ {head, cap} := by
        intro v hx
        rcases v with c | ⟨j,d⟩
        · fin_cases c <;> simp [head, cap]
        · rcases typed j d with h | h
          · exact ((lightTime (h ▸ hx)).1 ht).elim
          · have h0 := (heavyTime (h ▸ hx)).1
            rw [ht] at h0
            omega
      have h := sum_le_sum_of_subset_of_nonneg (f := treeWeight A b) hh
        (fun _ _ _ => Nat.zero_le _)
      have hne : (head : TreeNode n m) ∉ ({cap} : Finset _) := by simp [head, cap]
      rw [sum_insert hne, sum_singleton, head_weight, cap_weight] at h
      omega
    by_cases hheavy : ∃ j i, heavy j i ∈ X t
    · obtain ⟨j,i,hi⟩ := hheavy
      have hbig := heavyTime hi
      rw [← insert_erase hi, sum_insert (notMem_erase _ _), heavy_weight]
      have hl := light_load ((X t).erase (heavy j i)) i (by
        intro v hv
        obtain ⟨hne,hv⟩ := mem_erase.mp hv
        rcases v with c | ⟨a,d⟩
        · fin_cases c
          · have hm := (mem_head t).mp hv
            omega
          · exact (ht ((mem_cap t).mp hv)).elim
        · rcases typed a d with h | h
          · have ha := (lightTime (h ▸ hv)).2.2.2
            have hle : i ≤ rowOf d := by
              apply le_of_not_gt
              intro hl
              have hsep := moment_separated (j := a) (a := j) (Or.inl hl)
              omega
            exact ⟨a, rowOf d, h, hle, hv⟩
          · have hother := heavyTime (h ▸ hv)
            have hrow : rowOf d = i := by
              rcases lt_trichotomy (rowOf d) i with hl | hl | hl
              · have := moment_separated (j := a) (a := j) (Or.inl hl)
                omega
              · exact hl
              · have := moment_separated (j := j) (a := a) (Or.inl hl)
                omega
            have hcol : a = j := by
              rcases lt_trichotomy a j with hl | hl | hl
              · rw [hrow] at hother
                have := moment_separated (i := i) (Or.inr ⟨rfl, hl⟩)
                omega
              · exact hl
              · rw [hrow] at hother
                have := moment_separated (i := i) (Or.inr ⟨rfl, hl⟩)
                omega
            exact (hne (h.trans (by rw [hrow, hcol]))).elim)
      have := hb i
      omega
    · have hsub : X t ⊆ insert head ((X t).erase head) := by
        intro v hv
        by_cases h : v = head <;> simp [h, hv]
      have h := sum_le_sum_of_subset_of_nonneg (f := treeWeight A b) hsub
        (fun _ _ _ => Nat.zero_le _)
      rw [sum_insert (notMem_erase _ _), head_weight] at h
      have hl := light_load ((X t).erase head) 0 (by
        intro v hv
        obtain ⟨hne,hv⟩ := mem_erase.mp hv
        rcases v with c | ⟨a,d⟩
        · fin_cases c
          · exact (hne rfl).elim
          · exact (ht ((mem_cap t).mp hv)).elim
        · rcases typed a d with h | h
          · exact ⟨a, rowOf d, h, Fin.zero_le _, hv⟩
          · exact (hheavy ⟨a, rowOf d, h ▸ hv⟩).elim)
      omega

private def baseWeight (m i : ℕ) : ℕ := 2 * (m - i) + 1

private def coefficients (R : List (List ℕ)) (i j : ℕ) : ℕ :=
  baseWeight R.length i + if j ∈ ([] :: R).getD i [] then 1 else 0

private def halfRow (P m i : ℕ) : ℕ :=
  P * baseWeight m i + if i = 0 then 0 else 2

private def GoodRows (P : ℕ) (R : List (List ℕ)) : Prop :=
  ∀ r ∈ R, r.Nodup ∧ r.length = 4 ∧ ∀ j ∈ r, j < P

private theorem row_sum {P : ℕ} (R : List (List ℕ)) (i : Fin (R.length + 1))
    (S : Finset (Fin (P + P))) (hr : (([] :: R).getD i.val []).Nodup) :
    ∑ j ∈ S, coefficients R i.val j.val =
      S.card * baseWeight R.length i.val +
        ((([] :: R).getD i.val []).filter fun j => decide (j ∈ S.map Fin.valEmbedding)).length :=
  by
    classical
    unfold coefficients
    rw [sum_add_distrib, sum_ite, sum_const, sum_const_zero, add_zero]
    simp only [Nat.nsmul_eq_mul]
    let row := ([] :: R).getD i.val []
    have he : ((S.filter (fun a => a.val ∈ row)).map Fin.valEmbedding) =
        (row.filter fun j => decide (j ∈ S.map Fin.valEmbedding)).toFinset := by
      ext j
      simp only [mem_map, mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨a, ⟨ha, har⟩, rfl⟩
        exact ⟨har, ⟨a, ha, rfl⟩⟩
      · rintro ⟨hj, a, ha, rfl⟩
        exact ⟨a, ⟨ha, hj⟩, rfl⟩
    have hc := congrArg Finset.card he
    rw [card_map, List.toFinset_card_of_nodup (hr.filter _)] at hc
    simpa only [sum_const, Nat.nsmul_eq_mul, Nat.mul_one] using
    congrArg (S.card * baseWeight R.length i.val + ·) hc

private theorem row_cases {P : ℕ} {R : List (List ℕ)} (h : GoodRows P R)
    (i : Fin (R.length + 1)) :
    (([] :: R).getD i.val []).Nodup ∧
      (([] :: R).getD i.val []).length = (if i.val = 0 then 0 else 4) ∧
      ∀ j ∈ ([] :: R).getD i.val [], j < P := by
  obtain ⟨i, hi⟩ := i
  cases i with
  | zero => simp
  | succ i =>
    have hir : i < R.length := by omega
    simp only [List.getD_cons_succ, List.getD_eq_getElem _ _ hir,
      Nat.succ_ne_zero, ite_false]
    exact h R[i] (List.getElem_mem hir)

private theorem matrix_total {P : ℕ} {R : List (List ℕ)} (h : GoodRows P R)
    (i : Fin (R.length + 1)) :
    ∑ j : Fin (P + P), coefficients R i.val j.val = 2 * halfRow P R.length i.val := by
  classical
  obtain ⟨hnd, hlen, hb⟩ := row_cases h i
  rw [row_sum R i univ hnd]
  have hfilter : (([] :: R).getD i.val []).filter
      (fun j => decide (j ∈ (univ : Finset (Fin (P + P))).map Fin.valEmbedding)) =
        ([] :: R).getD i.val [] := by
    apply List.filter_eq_self.mpr
    intro j hj
    have he := hb j hj
    apply decide_eq_true
    exact mem_map.mpr ⟨⟨j, by omega⟩, mem_univ _, rfl⟩
  rw [hfilter, hlen, card_univ, Fintype.card_fin]
  unfold halfRow
  rw [Nat.add_mul, Nat.mul_add, Nat.two_mul]
  split <;> omega

private theorem matrix_pos (R : List (List ℕ)) (i j : ℕ) : 0 < coefficients R i j := by
  unfold coefficients baseWeight
  omega

private theorem matrix_antitone {P : ℕ} (R : List (List ℕ)) (j : Fin (P + P)) :
    Antitone (fun i : Fin (R.length + 1) => coefficients R i.val j.val) := by
  intro i k hik
  rcases eq_or_lt_of_le hik with rfl | hik
  · exact le_rfl
  have hi := i.isLt
  have hk := k.isLt
  change i.val < k.val at hik
  dsimp only [coefficients, baseWeight]
  split <;> split <;> omega

private theorem halfRow_le {P : ℕ} (hP : 0 < P) {m : ℕ} (i : Fin (m + 1)) :
    halfRow P m i.val ≤ halfRow P m 0 := by
  by_cases hi : i.val = 0
  · rw [hi]
  have hik := i.isLt
  have h : baseWeight m i.val + 2 ≤ baseWeight m 0 := by unfold baseWeight; omega
  have hh := Nat.mul_le_mul_left P h
  rw [Nat.mul_add, Nat.mul_two] at hh
  simp only [halfRow, ite_eq_right hi, ite_true, Nat.add_zero]
  omega

private theorem weight_bounds {P : ℕ} (hp : 0 < P) {R : List (List ℕ)}
    (hR : GoodRows P R) (v : TreeNode (P + P) R.length) :
    let A := fun (i : Fin (R.length + 1)) (j : Fin (P + P)) => coefficients R i.val j.val
    let b := fun i : Fin (R.length + 1) => halfRow P R.length i.val
    0 < treeWeight A b v ∧ treeWeight A b v ≤ 2 * b 0 + 1 := by
  classical
  dsimp only
  have hb0 : 0 < halfRow P R.length 0 := by
    unfold halfRow
    simp only [ite_true, Nat.add_zero]
    exact Nat.mul_pos hp (by unfold baseWeight; omega)
  rcases v with c | ⟨j,d⟩
  · change 0 < (if c = 0 then _ else _) ∧ (if c = 0 then _ else _) ≤ _
    split <;> simp only [Fin.val_zero] at * <;> omega
  · dsimp only [treeWeight]
    split
    · have h₁ := matrix_pos R (rowOf d).val j.val
      have h₂ := single_le_sum (f := fun k : Fin (P + P) => coefficients R (rowOf d).val k.val)
        (fun _ _ => Nat.zero_le _) (mem_univ j)
      rw [matrix_total hR] at h₂
      have h₃ := halfRow_le hp (rowOf d)
      simp only [Fin.val_zero]
      omega
    · simp only [Fin.val_zero]
      omega

open Classical in
private def RowChoices (R : List (List ℕ)) : Prop :=
  ∃ selected : ℕ → Prop, selected 0 ∧
    ∀ r ∈ R, (r.filter fun j => decide (selected j)).length = 2

private theorem balanced_rows {P : ℕ} (hP : 0 < P) {R : List (List ℕ)} (hR : GoodRows P R) :
    Balanced (fun (i : Fin (R.length + 1)) (j : Fin (P + P)) => coefficients R i.val j.val)
      (fun i => halfRow P R.length i.val) ↔ RowChoices R := by
  classical
  let A (i : Fin (R.length + 1)) (j : Fin (P + P)) := coefficients R i.val j.val
  let b (i : Fin (R.length + 1)) := halfRow P R.length i.val
  constructor
  · rintro ⟨S, hS⟩
    let z : Fin (P + P) := ⟨0, by omega⟩
    have move : ∃ T : Finset (Fin (P + P)), z ∈ T ∧ ∀ i, ∑ j ∈ T, A i j = b i := by
      by_cases hz : z ∈ S
      · exact ⟨S, hz, hS⟩
      · refine ⟨Sᶜ, mem_compl.mpr hz, fun i => ?_⟩
        have h := sum_add_sum_compl S (A i)
        rw [hS, matrix_total hR] at h
        dsimp [b] at h ⊢
        omega
    obtain ⟨T, hz, hT⟩ := move
    have hsize : T.card = P := by
      have h0 := hT 0
      change ∑ j ∈ T, coefficients R (0 : Fin (R.length + 1)).val j.val =
        halfRow P R.length 0 at h0
      rw [row_sum R 0 T (by simp)] at h0
      simp only [Fin.val_zero, List.getD_cons_zero, List.filter_nil, List.length_nil, add_zero,
        halfRow, ite_true] at h0
      exact Nat.eq_of_mul_eq_mul_right (by unfold baseWeight; omega) h0
    refine ⟨fun j => j ∈ T.map Fin.valEmbedding, mem_map.mpr ⟨z, hz, rfl⟩, ?_⟩
    intro r hr
    obtain ⟨k, hk, hkr⟩ := List.mem_iff_getElem.mp hr
    let i : Fin (R.length + 1) := ⟨k + 1, by omega⟩
    have hh := hT i
    have he : ([] :: R).getD i.val [] = r := by
      change R.getD k [] = r
      rw [List.getD_eq_getElem _ _ hk, hkr]
    change ∑ j ∈ T, coefficients R i.val j.val = halfRow P R.length i.val at hh
    rw [row_sum R i T (by rw [he]; exact (hR r hr).1), hsize, he] at hh
    have hne : i.val ≠ 0 := Nat.succ_ne_zero _
    simp only [halfRow, ite_eq_right hne] at hh
    have hf : r.filter (fun j => decide (j ∈ T.map Fin.valEmbedding)) =
        r.filter (fun j => @decide _ (Classical.propDecidable (j ∈ T.map Fin.valEmbedding))) := by
      apply List.filter_congr
      intro j _
      rw [decide_eq_decide]
    rw [hf] at hh
    exact Nat.add_left_cancel hh
  · rintro ⟨sel, _, hsel⟩
    let f (j : Fin P) : Fin (P + P) := if sel j.val then j.castAdd P else j.natAdd P
    have hf : Function.Injective f := by
      intro a b hab
      apply Fin.ext
      have he := congrArg Fin.val hab
      have h₁ := a.isLt
      have h₂ := b.isLt
      by_cases ha : sel a.val <;> by_cases hb : sel b.val <;> simp [f, ha, hb] at he <;> omega
    let S := univ.map ⟨f, hf⟩
    have hc : S.card = P := by simp [S]
    have hmem {k : ℕ} (hk : k < P) : k ∈ S.map Fin.valEmbedding ↔ sel k := by
      constructor
      · rintro h
        obtain ⟨x, hx, hval⟩ := mem_map.mp h
        obtain ⟨j, _, he⟩ := mem_map.mp hx
        have hj := j.isLt
        have h : (f j).val = k := (congrArg Fin.val he).trans hval
        by_cases hs : sel j.val
        · have he' : j.val = k := by simpa [f, hs] using h
          rwa [← he']
        · simp [f, hs] at h
          omega
      · intro h
        let j : Fin P := ⟨k, hk⟩
        refine mem_map.mpr ⟨f j, mem_map.mpr ⟨j, mem_univ _, rfl⟩, ?_⟩
        have hh : sel j.val := h
        simp [f, hh, j]
    refine ⟨S, fun i => ?_⟩
    obtain ⟨i, hi⟩ := i
    cases i with
    | zero =>
      change ∑ j ∈ S, coefficients R 0 j.val = halfRow P R.length 0
      simpa [hc, halfRow] using row_sum R ⟨0, hi⟩ S (by simp)
    | succ k =>
      have hk : k < R.length := by omega
      have h := hR R[k] (List.getElem_mem hk)
      have he : ([] :: R).getD (k+1) [] = R[k] := List.getD_eq_getElem _ _ hk
      have hp := row_sum R ⟨k+1, hi⟩ S (by rw [he]; exact h.1)
      change ∑ j ∈ S, coefficients R (k+1) j.val = halfRow P R.length (k+1)
      rw [hp, hc, he]
      have hfilter : R[k].filter (fun j => decide (j ∈ S.map Fin.valEmbedding)) =
          R[k].filter (fun j => decide (sel j)) := by
        apply List.filter_congr
        intro j hj
        rw [decide_eq_decide]
        exact hmem (h.2.2 j hj)
      rw [hfilter, hsel _ (List.getElem_mem hk)]
      simp [halfRow]

open Cslib.Complexity.Karp (edgeGraph)


private def graphColumns (n : ℕ) (es : (List (ℕ × ℕ))) : ℕ := 1 + 3 * n + 3 * es.length

private def colorColumn (v c : ℕ) : ℕ := 1 + 3 * v + c

private def slackColumn (n i c : ℕ) : ℕ := 1 + 3 * n + 3 * i + c

private def vertexRow (v : ℕ) : List ℕ :=
  [0, colorColumn v 0, colorColumn v 1, colorColumn v 2]

private def edgeRow (n i : ℕ) (e : ℕ × ℕ) (c : ℕ) : List ℕ :=
  [0, colorColumn e.1 c, colorColumn e.2 c, slackColumn n i c]

private def colorRows (n : ℕ) (es : (List (ℕ × ℕ))) : List (List ℕ) :=
  (List.range n).map vertexRow ++ es.zipIdx.flatMap fun (e, i) =>
    (List.range 3).map (edgeRow n i e)

private theorem mem_colorRows {n : ℕ} {es : (List (ℕ × ℕ))} {r : List ℕ} :
    r ∈ colorRows n es ↔ (∃ v < n, r = vertexRow v) ∨
      ∃ (i : Fin es.length) (c : Fin 3), r = edgeRow n i.val es[i.val] c.val := by
  classical
  simp only [colorRows, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap]
  refine or_congr ?_ ?_
  · exact exists_congr fun _ => and_congr_right fun _ => eq_comm
  · constructor
    · rintro ⟨⟨e,i⟩, hi, c, hc, rfl⟩
      have h := List.mem_zipIdx_iff_getElem?.mp hi
      have hi' : i < es.length := List.getElem?_eq_some_iff.mp h |>.choose
      have he := List.getElem?_eq_some_iff.mp h |>.choose_spec
      exact ⟨⟨i,hi'⟩, ⟨c,hc⟩, by rw [he]⟩
    · rintro ⟨i,c,rfl⟩
      refine ⟨(es[i.val],i.val), ?_, c.val, c.isLt, rfl⟩
      exact List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem i.isLt)

private theorem goodColorRows {n : ℕ} {es : (List (ℕ × ℕ))}
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    GoodRows (graphColumns n es) (colorRows n es) := by
  intro r hr
  rcases mem_colorRows.mp hr with ⟨v,hv,rfl⟩ | ⟨i,c,rfl⟩
  · simp [vertexRow, colorColumn, graphColumns]
    omega
  · obtain ⟨h₁,h₂,h₃⟩ := he _ (List.getElem_mem i.isLt)
    have h₄ := i.isLt
    have h₅ := c.isLt
    simp [edgeRow, colorColumn, slackColumn, graphColumns]
    omega

open Classical in
private theorem row_exactly_one (sel : ℕ → Prop) (z : sel 0) (a b c : ℕ) :
    ([0,a,b,c].filter fun j => decide (sel j)).length = 2 ↔
      (sel a ∧ ¬ sel b ∧ ¬ sel c) ∨
        (¬ sel a ∧ sel b ∧ ¬ sel c) ∨
        (¬ sel a ∧ ¬ sel b ∧ sel c) := by
  by_cases ha : sel a <;> by_cases hb : sel b <;> by_cases hc : sel c <;> simp [z, ha, hb, hc]

private theorem colorRows_iff {n : ℕ} {es : (List (ℕ × ℕ))}
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    RowChoices (colorRows n es) ↔ (edgeGraph n es).Colorable 3 := by
  classical
  have endpoint (i : Fin es.length) := he _ (List.getElem_mem i.isLt)
  let u (i : Fin es.length) : Fin n := ⟨es[i.val].1, (endpoint i).1⟩
  let v (i : Fin es.length) : Fin n := ⟨es[i.val].2, (endpoint i).2.1⟩
  have uvAdj (i : Fin es.length) : (edgeGraph n es).Adj (u i) (v i) :=
    ⟨fun h => (endpoint i).2.2 (congrArg Fin.val h), Or.inl (List.getElem_mem i.isLt)⟩
  constructor
  · rintro ⟨sel,h0,hsel⟩
    let assign (x : Fin n) : Fin 3 :=
      if sel (colorColumn x.val 0) then 0
      else if sel (colorColumn x.val 1) then 1 else 2
    have spec (x : Fin n) (c : Fin 3) : assign x = c ↔ sel (colorColumn x.val c.val) := by
      have hx := (row_exactly_one sel h0 _ _ _).mp
        (hsel _ (mem_colorRows.mpr (.inl ⟨x.val,x.isLt,rfl⟩)))
      rcases hx with h | h | h <;> fin_cases c <;> simp [assign, h.1, h.2.1, h.2.2]
    have diff (i : Fin es.length) : assign (u i) ≠ assign (v i) := by
      intro h
      let c := assign (u i)
      have h₁ := (spec (u i) c).mp rfl
      have h₂ := (spec (v i) c).mp h.symm
      have hx := (row_exactly_one sel h0 _ _ _).mp
        (hsel _ (mem_colorRows.mpr (.inr ⟨i,c,rfl⟩)))
      change sel (colorColumn es[i.val].1 c.val) at h₁
      change sel (colorColumn es[i.val].2 c.val) at h₂
      tauto
    refine ⟨Coloring.mk assign fun {a b} hab => ?_⟩
    change a ≠ b ∧ (((a.val, b.val) ∈ es) ∨ ((b.val, a.val) ∈ es)) at hab
    rcases hab.2 with h | h
    · obtain ⟨i, hi, hv⟩ := List.mem_iff_getElem.mp h
      have hu : u ⟨i,hi⟩ = a := Fin.ext (congrArg Prod.fst hv)
      have hw : v ⟨i,hi⟩ = b := Fin.ext (congrArg Prod.snd hv)
      simpa only [hu, hw] using diff ⟨i,hi⟩
    · obtain ⟨i, hi, hv⟩ := List.mem_iff_getElem.mp h
      have hu : u ⟨i,hi⟩ = b := Fin.ext (congrArg Prod.fst hv)
      have hw : v ⟨i,hi⟩ = a := Fin.ext (congrArg Prod.snd hv)
      simpa only [hu, hw] using (diff ⟨i,hi⟩).symm
  · rintro ⟨C⟩
    let sel (j : ℕ) : Prop :=
      j = 0 ∨ (∃ x : Fin n, j = colorColumn x.val (C x).val) ∨
        ∃ (i : Fin es.length) (c : Fin 3),
          j = slackColumn n i.val c.val ∧ C (u i) ≠ c ∧ C (v i) ≠ c
    have coll (x : Fin n) (c : Fin 3) : sel (colorColumn x.val c.val) ↔ C x = c := by
      constructor
      · intro h
        rcases h with h | ⟨y,h⟩ | ⟨i,d,h,-⟩
        · unfold colorColumn at h
          omega
        · have hx := c.isLt
          have hy := (C y).isLt
          unfold colorColumn at h
          have he : x = y := Fin.ext (by omega)
          subst y
          exact Fin.ext (by omega)
        · have hx := x.isLt
          have hc := c.isLt
          unfold colorColumn slackColumn at h
          omega
      · intro h
        exact .inr (.inl ⟨x, by rw [h]⟩)
    have slack (i : Fin es.length) (c : Fin 3) :
        sel (slackColumn n i.val c.val) ↔ C (u i) ≠ c ∧ C (v i) ≠ c := by
      constructor
      · intro h
        rcases h with h | ⟨y,h⟩ | ⟨j,d,h,hu,hv⟩
        · unfold slackColumn at h
          omega
        · have hy := y.isLt
          have hc := (C y).isLt
          unfold slackColumn colorColumn at h
          omega
        · have hc := c.isLt
          have hd := d.isLt
          unfold slackColumn at h
          have he : i = j := Fin.ext (by omega)
          have hf : c = d := Fin.ext (by omega)
          simpa only [he, hf] using And.intro hu hv
      · exact fun h => .inr (.inr ⟨i,c,rfl,h⟩)
    have h0 : sel 0 := .inl rfl
    refine ⟨sel,h0,?_⟩
    intro r hr
    rcases mem_colorRows.mp hr with ⟨x,hx,rfl⟩ | ⟨i,c,rfl⟩
    · let x' : Fin n := ⟨x,hx⟩
      apply (row_exactly_one sel h0 _ _ _).mpr
      change (sel (colorColumn x'.val (0 : Fin 3).val) ∧
        ¬ sel (colorColumn x'.val (1 : Fin 3).val) ∧
        ¬ sel (colorColumn x'.val (2 : Fin 3).val)) ∨
        (¬ sel (colorColumn x'.val (0 : Fin 3).val) ∧
          sel (colorColumn x'.val (1 : Fin 3).val) ∧
          ¬ sel (colorColumn x'.val (2 : Fin 3).val)) ∨
        (¬ sel (colorColumn x'.val (0 : Fin 3).val) ∧
          ¬ sel (colorColumn x'.val (1 : Fin 3).val) ∧
          sel (colorColumn x'.val (2 : Fin 3).val))
      simp only [coll]
      generalize C x' = a
      fin_cases a <;> decide
    · apply (row_exactly_one sel h0 _ _ _).mpr
      change (sel (colorColumn (u i).val c.val) ∧ ¬sel (colorColumn (v i).val c.val) ∧
          ¬sel (slackColumn n i.val c.val)) ∨
        (¬sel (colorColumn (u i).val c.val) ∧ sel (colorColumn (v i).val c.val) ∧
          ¬sel (slackColumn n i.val c.val)) ∨
        (¬sel (colorColumn (u i).val c.val) ∧ ¬sel (colorColumn (v i).val c.val) ∧
          sel (slackColumn n i.val c.val))
      simp only [coll, slack]
      have hne := C.valid (uvAdj i)
      by_cases ha : C (u i) = c <;> by_cases hb : C (v i) = c <;> simp_all

private def bagBound (P : ℕ) (R : List (List ℕ)) : ℕ := 2 * halfRow P R.length 0 + 1

private def stride (R : List (List ℕ)) : ℕ := 2 * (R.length + 1)

private def nodeCount (P : ℕ) (R : List (List ℕ)) : ℕ := 2 + (P + P) * stride R

private def blockSize (P : ℕ) (R : List (List ℕ)) : ℕ := 4 * bagBound P R + 4

private def copyCount (P : ℕ) (R : List (List ℕ)) : ℕ := nodeCount P R * blockSize P R

private def nodeIndex (P : ℕ) (R : List (List ℕ)) :
    TreeNode (P + P) R.length ≃ Fin (nodeCount P R) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

private def copyIndex (P : ℕ) (R : List (List ℕ)) :
    TreeNode (P + P) R.length × Block (bagBound P R) ≃ Fin (copyCount P R) :=
  ((nodeIndex P R).prodCongr (Equiv.refl _)).trans finProdFinEquiv

private def encodedParent (R : List (List ℕ)) (a : ℕ) : ℕ :=
  if a < 2 ∨ (a - 2) % stride R = 0 then 0 else a - 1

private def encodedWeight (P : ℕ) (R : List (List ℕ)) (a : ℕ) : ℕ :=
  if a < 2 then
    if a = 0 then halfRow P R.length 0 + 1 else halfRow P R.length 0
  else
    let d := (a - 2) % stride R
    if d % 2 = 0 then coefficients R (d / 2) ((a - 2) / stride R)
    else halfRow P R.length 0 + 1 + (halfRow P R.length 0 - halfRow P R.length (d / 2))

private def encodedAdj (P : ℕ) (R : List (List ℕ)) (a b : ℕ) : Prop :=
  let q := blockSize P R
  let i := a / q
  let j := b / q
  if a % q < 2 * encodedWeight P R i then
    if b % q < 2 * encodedWeight P R j then
      i ≠ j ∧ (encodedParent R i = j ∨ encodedParent R j = i)
    else i = j
  else if b % q < 2 * encodedWeight P R j then i = j else False

private def encodedEdge (P : ℕ) (R : List (List ℕ)) (a b : ℕ) : Bool :=
  let q := blockSize P R
  let i := a / q
  let j := b / q
  decide (a < b) &&
    (if a % q < 2 * encodedWeight P R i then
      if b % q < 2 * encodedWeight P R j then
        decide (i ≠ j ∧ (encodedParent R i = j ∨ encodedParent R j = i))
      else decide (i = j)
    else if b % q < 2 * encodedWeight P R j then decide (i = j) else false)

private theorem encodedEdge_true (P : ℕ) (R : List (List ℕ)) (a b : ℕ) :
    encodedEdge P R a b = true ↔ a < b ∧ encodedAdj P R a b := by
  dsimp only [encodedEdge, encodedAdj]
  split_ifs <;> simp

private def outputEdges (P : ℕ) (R : List (List ℕ)) : (List (ℕ × ℕ)) :=
  ((List.range (copyCount P R)).product (List.range (copyCount P R))).filter
    fun (a, b) => encodedEdge P R a b

private def outputInstance (P : ℕ) (R : List (List ℕ)) : PathwidthChordalGraphsInstance :=
  (copyCount P R, outputEdges P R, 2 * bagBound P R)

private theorem mem_outputEdges {P : ℕ} {R : List (List ℕ)} {a b : ℕ} :
    (a,b) ∈ outputEdges P R ↔ a < copyCount P R ∧ b < copyCount P R ∧
      a < b ∧ encodedAdj P R a b := by
  simp [outputEdges, encodedEdge_true, and_assoc]

private theorem nodeIndex_right {P : ℕ} {R : List (List ℕ)}
    (j : Fin (P + P)) (d : Fin (2 * (R.length + 1))) :
    (nodeIndex P R (.inr (j,d))).val = 2 + (j.val * stride R + d.val) := by
  change (finSumFinEquiv (Sum.inr (α := Fin 2) (finProdFinEquiv (j, d)))).val = _
  rw [finSumFinEquiv_apply_right, Fin.val_natAdd, finProdFinEquiv_apply_val]
  dsimp only [stride]
  ac_rfl

private theorem nodeIndex_left {P : ℕ} {R : List (List ℕ)} (c : Fin 2) :
    (nodeIndex P R (.inl c)).val = c.val := by
  change (finSumFinEquiv (Sum.inl (β := Fin ((P + P) * stride R)) c)).val = c.val
  rw [finSumFinEquiv_apply_left, Fin.val_castAdd]

private theorem divMod_slot {j d k : ℕ} (hk : 0 < k) (hd : d < k) :
    (j*k+d)/k = j ∧ (j*k+d)%k = d := by
  rw [Nat.mul_comm j k, Nat.add_comm]
  exact ⟨by rw [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hd, Nat.zero_add],
    by simp [Nat.mod_eq_of_lt hd]⟩

private theorem encodedWeight_correct (P : ℕ) (R : List (List ℕ))
    (v : TreeNode (P + P) R.length) :
    encodedWeight P R (nodeIndex P R v).val =
      treeWeight (fun i j => coefficients R i.val j.val) (fun i => halfRow P R.length i.val) v := by
  rcases v with c | ⟨j,d⟩
  · rw [nodeIndex_left]
    have hh : c.val = 0 ↔ c = 0 := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    simp only [encodedWeight, c.isLt, ite_true, hh, treeWeight, Fin.val_zero]
  · rw [nodeIndex_right]
    have hd : d.val < stride R := d.isLt
    have he := divMod_slot (j := j.val) (by unfold stride; omega) hd
    have hnot : ¬2 + (j.val * stride R + d.val) < 2 := by omega
    simp [encodedWeight, hnot, he.1, he.2, treeWeight, rowOf]

private theorem encodedParent_correct (P : ℕ) (R : List (List ℕ))
    (v : TreeNode (P + P) R.length) :
    encodedParent R (nodeIndex P R v).val = (nodeIndex P R (parent v)).val := by
  rcases v with c | ⟨j,d⟩
  · rw [nodeIndex_left]
    simp [encodedParent, c.isLt, parent, head, nodeIndex_left]
  · rw [nodeIndex_right]
    have hd : d.val < stride R := d.isLt
    have he := divMod_slot (j := j.val) (by unfold stride; omega) hd
    have hnot : ¬2 + (j.val * stride R + d.val) < 2 := by omega
    unfold parent
    by_cases h0 : d.val = 0
    · simp [encodedParent, h0, head, nodeIndex_left]
    · simp only [encodedParent, hnot, Nat.add_sub_cancel_left, he.2, h0, or_self, ite_false]
      unfold leg
      rw [nodeIndex_right]
      change 2 + (j.val * stride R + d.val) - 1 = 2 + (j.val * stride R + (d.val - 1))
      omega

private theorem copyIndex_slots (P : ℕ) (R : List (List ℕ))
    (x : TreeNode (P + P) R.length × Block (bagBound P R)) :
    (copyIndex P R x).val / blockSize P R = (nodeIndex P R x.1).val ∧
      (copyIndex P R x).val % blockSize P R = x.2.val := by
  have index : (copyIndex P R x).val = (nodeIndex P R x.1).val * blockSize P R + x.2.val := by
    change (finProdFinEquiv (nodeIndex P R x.1, x.2)).val = _
    rw [finProdFinEquiv_apply_val]
    change x.2.val + blockSize P R * (nodeIndex P R x.1).val = _
    ac_rfl
  rw [index]
  exact divMod_slot (by unfold blockSize; omega) x.2.isLt

private theorem encodedAdj_correct (P : ℕ) (R : List (List ℕ))
    (x y : TreeNode (P + P) R.length × Block (bagBound P R)) :
    encodedAdj P R (copyIndex P R x).val (copyIndex P R y).val ↔
      (expandedGraph (branches (P + P) R.length)
        (treeWeight (fun i j => coefficients R i.val j.val)
          (fun i => halfRow P R.length i.val)) (bagBound P R)).Adj x y := by
  let ix := nodeIndex P R
  have eq (a b : TreeNode (P + P) R.length) : (ix a).val = (ix b).val ↔ a = b :=
    ⟨fun h => ix.injective (Fin.ext h), congrArg (fun x => (ix x).val)⟩
  let w : TreeNode (P + P) R.length → ℕ :=
    treeWeight (fun i j => coefficients R i.val j.val) (fun i => halfRow P R.length i.val)
  have weight (z : TreeNode (P + P) R.length) :
      encodedWeight P R (ix z).val = w z := encodedWeight_correct P R z
  change _ ↔ (leafTree (branches (P + P) R.length)).graph.Adj (projectCopy w x) (projectCopy w y)
  simp only [encodedAdj, (copyIndex_slots P R x).1, (copyIndex_slots P R x).2,
    (copyIndex_slots P R y).1, (copyIndex_slots P R y).2, ← show ix = nodeIndex P R from rfl,
    weight, projectCopy]
  by_cases hx : x.2.val < 2 * w x.1 <;> by_cases hy : y.2.val < 2 * w y.1 <;>
    simp only [hx, hy, ite_true, ite_false, leafTree_adj]
  · change _ ↔ x.1 ≠ y.1 ∧ (parent x.1 = y.1 ∨ parent y.1 = x.1)
    simp only [ix, encodedParent_correct]
    exact and_congr (not_congr (eq _ _)) (or_congr (eq _ _) (eq _ _))
  · exact eq _ _
  · exact eq _ _

private theorem graph_as_comap (P : ℕ) (R : List (List ℕ)) :
    Graph (outputInstance P R) =
      (leafTree (branches (P + P) R.length)).graph.comap
        (projectCopy (treeWeight (fun i j => coefficients R i.val j.val)
          (fun i => halfRow P R.length i.val)) ∘ (copyIndex P R).symm) := by
  classical
  let ix := copyIndex P R
  ext a b
  obtain ⟨x,rfl⟩ := ix.surjective a
  obtain ⟨y,rfl⟩ := ix.surjective b
  let F := branches (P + P) R.length
  let w : F.Node → ℕ :=
    treeWeight (fun i j => coefficients R i.val j.val) (fun i => halfRow P R.length i.val)
  have he : (encodedAdj P R (ix x).val (ix y).val) ↔ (expandedGraph F w (bagBound P R)).Adj x y :=
    encodedAdj_correct P R x y
  have he' : (encodedAdj P R (ix y).val (ix x).val) ↔
      (expandedGraph F w (bagBound P R)).Adj y x :=
    encodedAdj_correct P R y x
  change (ix x ≠ ix y ∧ (((ix x).val,(ix y).val) ∈ outputEdges P R ∨
    ((ix y).val,(ix x).val) ∈ outputEdges P R)) ↔
      (expandedGraph F w (bagBound P R)).Adj (ix.symm (ix x)) (ix.symm (ix y))
  rw [ix.symm_apply_apply, ix.symm_apply_apply]
  simp only [mem_outputEdges, Fin.isLt, true_and, he, he']
  constructor
  · rintro ⟨_, h | h⟩
    · exact h.2
    · exact h.2.symm
  · intro h
    have hne := ix.injective.ne h.ne
    refine ⟨hne, ?_⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact .inl ⟨hlt,h⟩
    · exact .inr ⟨hgt,h.symm⟩

private theorem output_wf (P : ℕ) (R : List (List ℕ)) : WellFormed (outputInstance P R) := by
  have hT := (leafTree (branches (P + P) R.length)).isTree
  rw [WellFormed]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · exact (List.nodup_range.product List.nodup_range).filter _
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb,hab,_⟩ := mem_outputEdges.mp h
    exact ⟨ha,hb,hab.ne,fun h => lt_asymm hab (mem_outputEdges.mp h).2.2.1⟩
  · rw [graph_as_comap]
    obtain ⟨c⟩ := hT.isBipartite
    exact ⟨c.comp ⟨_, fun h => h⟩⟩
  · rw [graph_as_comap]
    exact distanceHereditary_comap_tree hT _
  · change 0 < 2 * bagBound P R
    unfold bagBound
    omega

private theorem transport_bags {V W : Type*} (e : V ≃ W) {G : SimpleGraph W} {r : ℕ}
    {X : Fin r → Finset V} (h : (G.comap e).IsPathDecomposition X) :
    G.IsPathDecomposition (fun t => (X t).map e.toEmbedding) := by
  have he (t : Fin r) (v : W) : v ∈ (X t).map e.toEmbedding ↔ e.symm v ∈ X t := by simp
  refine ⟨fun v => (h.1 (e.symm v)).imp (fun t => (he t v).mpr), ?_, ?_⟩
  · intro u v huv
    have adj : (G.comap e).Adj (e.symm u) (e.symm v) := by simpa using huv
    obtain ⟨t,hu,hv⟩ := h.2.1 _ _ adj
    exact ⟨t, (he t u).mpr hu, (he t v).mpr hv⟩
  · intro v i j k hij hjk hi hk
    exact (he j v).mpr (h.2.2 _ _ _ _ hij hjk ((he i v).mp hi) ((he k v).mp hk))

private theorem bags_comap {V W : Type*} (e : V ≃ W) (G : SimpleGraph W) (b : ℕ) :
    (G.comap e).HasPathwidthAtMost b ↔ G.HasPathwidthAtMost b := by
  constructor
  · rintro ⟨r,X,hX,hb⟩
    exact ⟨r, fun t => (X t).map e.toEmbedding, transport_bags e hX, fun t => by simpa using hb t⟩
  · rintro ⟨r,X,hX,hb⟩
    have he : (G.comap e).comap e.symm = G := by ext a c; simp
    refine ⟨r, fun t => (X t).map e.symm.toEmbedding, transport_bags e.symm ?_,
      fun t => by simpa using hb t⟩
    rwa [he]

private theorem output_feasible {P : ℕ} (hp : 0 < P) {R : List (List ℕ)} (hR : GoodRows P R) :
    PathwidthChordalGraphsFeasible (outputInstance P R) ↔ RowChoices R := by
  let B := bagBound P R
  let A (i : Fin (R.length + 1)) (j : Fin (P + P)) := coefficients R i.val j.val
  let b (i : Fin (R.length + 1)) := halfRow P R.length i.val
  let w := treeWeight A b
  let F := branches (P + P) R.length
  let G := expandedGraph F w B
  change (Graph (outputInstance P R)).HasPathwidthAtMost (2 * B) ↔ _
  have hg : Graph (outputInstance P R) = G.comap (copyIndex P R).symm := by
    rw [graph_as_comap]
    rfl
  rw [hg]
  refine (bags_comap (copyIndex P R).symm G (2 * B)).trans ?_
  refine Iff.trans ?_ (balanced_rows hp hR)
  constructor
  · rintro ⟨r,X,hX,hw⟩
    apply weightedBranches_sound (fun _ _ => matrix_pos ..) (matrix_antitone R) (halfRow_le hp)
      (matrix_total hR)
    exact expand_lower F (weight_bounds hp hR) hX hw
  · intro h
    apply expand_upper F (fun v => (weight_bounds hp hR v).2)
    exact weightedBranches_complete (by omega) (matrix_antitone R)
      (halfRow_le hp) (matrix_total hR) h

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding Computability

private abbrev UnaryGraph := List Bool × List (List Bool × List Bool)

private def unaryEdge (e : ℕ × ℕ) : List Bool × List Bool :=
  (List.replicate e.1 true, List.replicate e.2 true)

private def quoteBits (s : List Bool) : List Bool := s.flatMap fun b => [true, b]

private def graphStep (first bit : Bool) : Bool × List Bool :=
  if bit then
    let tick := quoteBits (delimit [true])
    (first, if first then quoteBits tick else tick)
  else if first then (false, [true, false]) else (true, [false])

private def frameGraph := StreamScan.scan graphStep (fun _ => []) false

private theorem scan_second (k : ℕ) (xs : List Bool) :
    frameGraph (List.replicate k true ++ false :: xs) =
      delimit (bitEncode (List.replicate k true)) ++
        StreamScan.scan graphStep (fun _ => []) true xs := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change quoteBits (delimit [true]) ++
      frameGraph (List.replicate k true ++ false :: xs) = _
    rw [ih, List.replicate_succ, PolyRaw.encode_cons]
    rfl

private theorem scan_first (k : ℕ) (xs : List Bool) :
    StreamScan.scan graphStep (fun _ => []) true (List.replicate k true ++ false :: xs) =
      quoteBits (delimit (bitEncode (List.replicate k true))) ++ frameGraph xs := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change quoteBits (quoteBits (delimit [true])) ++
      StreamScan.scan graphStep (fun _ => []) true
        (List.replicate k true ++ false :: xs) = _
    rw [ih, List.replicate_succ, PolyRaw.encode_cons]
    rfl

private theorem scan_edges (es : (List (ℕ × ℕ))) :
    StreamScan.scan graphStep (fun _ => []) true (edgeBits es) =
      bitEncode (es.map unaryEdge) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have edge : edgeBits (e :: es) =
        List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ false :: edgeBits es) := by
      simp [edgeBits]
    rw [edge, List.map_cons]
    rw [scan_first, scan_second, ih, PolyRaw.encode_cons, unaryEdge, PolyRaw.encode_pair,
      FrameMap.delimit_append, quoteBits, List.append_assoc]

private theorem frameGraph_correct (n : ℕ) (es : (List (ℕ × ℕ))) :
    frameGraph (encodeE n es) = bitEncode (List.replicate n true, es.map unaryEdge) := by
  rw [encodeE_eq, scan_second, scan_edges, PolyRaw.encode_pair]

private def readUnaryGraph (x : UnaryGraph) : ℕ × (List (ℕ × ℕ)) :=
  (x.1.length, x.2.map fun e => (e.1.length, e.2.length))

private theorem raw_readUnaryGraph : PolyRaw readUnaryGraph := by
  apply PolyRaw.pair (PolyRaw.fst.comp PolyRaw.length)
  exact PolyRaw.snd.listMap
    (PolyRaw.snd.comp ((PolyRaw.fst.comp PolyRaw.length).pair (PolyRaw.snd.comp PolyRaw.length)))

private theorem raw_add {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw (fun x => f x + g x) :=
  (hf.pair hg).comp BinaryNatArith.natAdd_raw

private theorem raw_sub {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw (fun x => f x - g x) :=
  (hf.pair hg).comp BinaryNatArith.natSub_raw

private theorem raw_mul {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw (fun x => f x * g x) :=
  (hf.pair hg).comp BinaryNatArith.natMul_raw

private theorem raw_div {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw (fun x => f x / g x) :=
  (hf.pair hg).comp BinaryNatArith.natDiv_raw

private theorem raw_mod {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw (fun x => f x % g x) :=
  (hf.pair hg).comp BinaryNatArith.natMod_raw

private theorem raw_lt {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw (fun x => decide (f x < g x)) :=
  (hf.pair hg).comp PolyRaw.natLt

private theorem raw_eq {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw (fun x => decide (f x = g x)) :=
  (hf.pair hg).comp PolyRaw.natEq

local infixl:65 " +ᵣ " => raw_add
local infixl:65 " -ᵣ " => raw_sub
local infixl:70 " *ᵣ " => raw_mul
local infixl:70 " /ᵣ " => raw_div
local infixl:70 " %ᵣ " => raw_mod

private theorem raw_if {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {p : α → Prop} [∀ a, Decidable (p a)] {f g : α → β}
    (hp : PolyRaw (fun a => decide (p a))) (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => if p a then f a else g a) :=
  (PolyRaw.ite hp hf hg).congr fun a => by by_cases h : p a <;> simp [h]

open FrameLoop in
private theorem raw_lookup {α : Type} [BitstringEncoding α] :
    PolyRaw (fun p : List (List α) × ℕ => p.1.getD p.2 []) := by
  refine ⟨fun s => frameAt (afterFrame s) (firstFrame s),
    polyFrameAt polyAfterFrame polyFirstFrame, ?_⟩
  intro ⟨xs, i⟩
  change frameAt (afterFrame (bitEncode (xs, i))) (firstFrame (bitEncode (xs, i))) =
    bitEncode (xs.getD i [])
  rw [PolyRaw.encode_pair, firstFrame_delimit, afterFrame_delimit, frameAt, PolyRaw.encode_list xs,
    undelimitBlocks_flatten_delimit, PolyRaw.encode_nat]
  simp only [decode_encodeNat, List.getD_eq_getElem?_getD,
    List.getElem?_map]
  cases xs[i]? <;> rfl

open FrameLoop in
private theorem raw_mem : PolyRaw (fun p : ℕ × List ℕ => decide (p.1 ∈ p.2)) := by
  let eqValue (a b : List Bool) := decide (decodeNat a = decodeNat b)
  have h := polyAnyF (P := eqValue) (polyNatEq polyFirstFrame polyAfterFrame)
    polyFirstFrame polyAfterFrame
  refine ⟨fun s => [anyF eqValue (firstFrame s) (afterFrame s)], polyBit h, ?_⟩
  intro ⟨j, xs⟩
  change [anyF eqValue (firstFrame (bitEncode (j, xs))) (afterFrame (bitEncode (j, xs)))] =
    bitEncode (decide (j ∈ xs))
  rw [PolyRaw.encode_pair, firstFrame_delimit, afterFrame_delimit, PolyRaw.encode_bool]
  have he := anyF_decode (Q := fun a : ℕ => decide (j = a)) (P := eqValue)
    (c := bitEncode j) (bitDecode_bitEncode xs) (fun b a hb => by
      change some (decodeNat b) = some a at hb
      change decide (decodeNat (encodeNat j) = decodeNat b) = decide (j = a)
      rw [decode_encodeNat, Option.some.inj hb])
  rw [he]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨a, ha, e⟩ => e ▸ ha, fun hj => ⟨j, hj, rfl⟩⟩

private theorem raw_graphColumns : PolyRaw (fun x : ℕ × (List (ℕ × ℕ)) => graphColumns x.1 x.2) :=
  PolyRaw.const 1 +ᵣ PolyRaw.const 3 *ᵣ PolyRaw.fst +ᵣ
    PolyRaw.const 3 *ᵣ (PolyRaw.snd.comp PolyRaw.length)

private theorem raw_colorColumn : PolyRaw (fun x : ℕ × ℕ => colorColumn x.1 x.2) :=
  PolyRaw.const 1 +ᵣ PolyRaw.const 3 *ᵣ PolyRaw.fst +ᵣ PolyRaw.snd

private theorem raw_vertexRow : PolyRaw vertexRow := by
  have column (c : ℕ) : PolyRaw (fun v => colorColumn v c) :=
    (PolyRaw.id.pair (PolyRaw.const c)).comp raw_colorColumn
  exact PolyRaw.cons (PolyRaw.const 0)
    (PolyRaw.cons (column 0) (PolyRaw.cons (column 1) (PolyRaw.singleton (column 2))))

private theorem raw_edgeRows :
    PolyRaw (fun x : ℕ × ((ℕ × ℕ) × ℕ) => (List.range 3).map (edgeRow x.1 x.2.2 x.2.1)) := by
  have i : PolyRaw (fun x : ℕ × ((ℕ × ℕ) × ℕ) => x.2.2) :=
    PolyRaw.snd.comp PolyRaw.snd
  have e : PolyRaw (fun x : ℕ × ((ℕ × ℕ) × ℕ) => x.2.1) :=
    PolyRaw.snd.comp PolyRaw.fst
  have row (c : ℕ) : PolyRaw (fun x : ℕ × ((ℕ × ℕ) × ℕ) => edgeRow x.1 x.2.2 x.2.1 c) := by
    have col (f : (ℕ × ℕ) → ℕ) (h : PolyRaw f) :
        PolyRaw (fun x : ℕ × ((ℕ × ℕ) × ℕ) => colorColumn (f x.2.1) c) :=
      ((e.comp h).pair (PolyRaw.const c)).comp raw_colorColumn
    have slack : PolyRaw (fun x : ℕ × ((ℕ × ℕ) × ℕ) => slackColumn x.1 x.2.2 c) :=
      PolyRaw.const 1 +ᵣ PolyRaw.const 3 *ᵣ PolyRaw.fst +ᵣ PolyRaw.const 3 *ᵣ i +ᵣ
        PolyRaw.const c
    exact PolyRaw.cons (PolyRaw.const 0)
      (PolyRaw.cons (col Prod.fst PolyRaw.fst)
        (PolyRaw.cons (col Prod.snd PolyRaw.snd) (PolyRaw.singleton slack)))
  change PolyRaw (fun x : ℕ × ((ℕ × ℕ) × ℕ) =>
    [edgeRow x.1 x.2.2 x.2.1 0, edgeRow x.1 x.2.2 x.2.1 1, edgeRow x.1 x.2.2 x.2.1 2])
  exact PolyRaw.cons (row 0) (PolyRaw.cons (row 1) (PolyRaw.singleton (row 2)))

private theorem raw_colorRows
    (hn : PolyRaw (fun x : UnaryGraph => List.range x.1.length)) :
    PolyRaw (fun x : UnaryGraph => colorRows (readUnaryGraph x).1 (readUnaryGraph x).2) := by
  have es := raw_readUnaryGraph.comp (PolyRaw.snd.comp PolyRaw.zipIdx)
  exact (hn.listMap (PolyRaw.snd.comp raw_vertexRow)).append
    (es.listFlatMap (((PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.length)).pair PolyRaw.snd).comp
      raw_edgeRows))


private theorem raw_baseWeight :
    PolyRaw (fun x : List (List ℕ) × ℕ => baseWeight x.1.length x.2) :=
  PolyRaw.const 2 *ᵣ ((PolyRaw.fst.comp PolyRaw.length) -ᵣ PolyRaw.snd) +ᵣ PolyRaw.const 1

private theorem raw_coefficients :
    PolyRaw (fun x : List (List ℕ) × ℕ × ℕ => coefficients x.1 x.2.1 x.2.2) := by
  have i : PolyRaw (fun x : List (List ℕ) × ℕ × ℕ => x.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have j : PolyRaw (fun x : List (List ℕ) × ℕ × ℕ => x.2.2) := PolyRaw.snd.comp PolyRaw.snd
  have row := ((PolyRaw.cons (PolyRaw.const ([] : List ℕ)) PolyRaw.fst).pair i).comp raw_lookup
  exact ((PolyRaw.fst.pair i).comp raw_baseWeight) +ᵣ
    raw_if ((j.pair row).comp raw_mem) (PolyRaw.const 1) (PolyRaw.const 0)

private theorem raw_halfRow :
    PolyRaw (fun x : (ℕ × List (List ℕ)) × ℕ => halfRow x.1.1 x.1.2.length x.2) :=
  (PolyRaw.fst.comp PolyRaw.fst) *ᵣ
    (((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd).comp raw_baseWeight) +ᵣ
    raw_if (raw_eq PolyRaw.snd (PolyRaw.const 0)) (PolyRaw.const 0) (PolyRaw.const 2)

private theorem raw_stride : PolyRaw (fun R : List (List ℕ) => stride R) :=
  PolyRaw.const 2 *ᵣ (PolyRaw.length +ᵣ PolyRaw.const 1)

private theorem raw_bagBound : PolyRaw (fun x : (ℕ × List (List ℕ)) => bagBound x.1 x.2) :=
  PolyRaw.const 2 *ᵣ ((PolyRaw.id.pair (PolyRaw.const 0)).comp raw_halfRow) +ᵣ PolyRaw.const 1

private theorem raw_blockSize : PolyRaw (fun x : (ℕ × List (List ℕ)) => blockSize x.1 x.2) :=
  PolyRaw.const 4 *ᵣ raw_bagBound +ᵣ PolyRaw.const 4

private theorem raw_copyCount : PolyRaw (fun x : (ℕ × List (List ℕ)) => copyCount x.1 x.2) :=
  (PolyRaw.const 2 +ᵣ (PolyRaw.fst +ᵣ PolyRaw.fst) *ᵣ (PolyRaw.snd.comp raw_stride)) *ᵣ
    raw_blockSize

private theorem raw_parent :
    PolyRaw (fun x : List (List ℕ) × ℕ => encodedParent x.1 x.2) := by
  have h₁ := raw_lt (PolyRaw.snd (α := List (List ℕ))) (PolyRaw.const 2)
  have h₂ := raw_eq ((PolyRaw.snd -ᵣ PolyRaw.const 2) %ᵣ
    (PolyRaw.fst.comp raw_stride)) (PolyRaw.const 0)
  exact raw_if (((PolyRaw.boolOp (· || ·) h₁ h₂).congr fun _ => by
    apply Bool.eq_iff_iff.mpr
    simp))
    (PolyRaw.const 0) (PolyRaw.snd -ᵣ PolyRaw.const 1)

private theorem raw_weight :
    PolyRaw (fun x : (ℕ × List (List ℕ)) × ℕ => encodedWeight x.1.1 x.1.2 x.2) := by
  have data := PolyRaw.fst (α := (ℕ × List (List ℕ))) (β := ℕ)
  have s := data.comp (PolyRaw.snd.comp raw_stride)
  have pos := PolyRaw.snd (α := (ℕ × List (List ℕ))) -ᵣ PolyRaw.const 2
  have row := (pos %ᵣ s) /ᵣ PolyRaw.const 2
  have half0 := (data.pair (PolyRaw.const 0)).comp raw_halfRow
  have halfI := (PolyRaw.fst.pair row).comp raw_halfRow
  have light := ((PolyRaw.fst.comp PolyRaw.snd).pair (row.pair (pos /ᵣ s))).comp raw_coefficients
  exact raw_if (raw_lt PolyRaw.snd (PolyRaw.const 2))
    (raw_if (raw_eq PolyRaw.snd (PolyRaw.const 0)) (half0 +ᵣ PolyRaw.const 1) half0)
    (raw_if (raw_eq ((pos %ᵣ s) %ᵣ PolyRaw.const 2) (PolyRaw.const 0)) light
      (half0 +ᵣ PolyRaw.const 1 +ᵣ (half0 -ᵣ halfI)))

private theorem raw_edge :
    PolyRaw (fun x : (ℕ × List (List ℕ)) × (ℕ × ℕ) => encodedEdge x.1.1 x.1.2 x.2.1 x.2.2) := by
  have a : PolyRaw (fun x : (ℕ × List (List ℕ)) × (ℕ × ℕ) => x.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have b : PolyRaw (fun x : (ℕ × List (List ℕ)) × (ℕ × ℕ) => x.2.2) := PolyRaw.snd.comp PolyRaw.snd
  have q := (PolyRaw.fst (β := ℕ × ℕ)).comp raw_blockSize
  have i := a /ᵣ q
  have j := b /ᵣ q
  have within {f : (ℕ × List (List ℕ)) × (ℕ × ℕ) → ℕ} (h : PolyRaw f) :=
    raw_lt (h %ᵣ q) (PolyRaw.const 2 *ᵣ ((PolyRaw.fst.pair (h /ᵣ q)).comp raw_weight))
  have pi := ((PolyRaw.fst.comp PolyRaw.snd).pair i).comp raw_parent
  have pj := ((PolyRaw.fst.comp PolyRaw.snd).pair j).comp raw_parent
  have same := raw_eq i j
  have diff := PolyRaw.boolOp (fun x _ => !x) same (PolyRaw.const false)
  have related : PolyRaw (fun x : (ℕ × List (List ℕ)) × (ℕ × ℕ) =>
      let q := blockSize x.1.1 x.1.2
      let i := x.2.1 / q
      let j := x.2.2 / q
      decide (i ≠ j ∧ (encodedParent x.1.2 i = j ∨ encodedParent x.1.2 j = i))) :=
    (PolyRaw.boolOp (· && ·) diff
      (PolyRaw.boolOp (· || ·) (raw_eq pi j) (raw_eq pj i))).congr fun _ => by
        apply Bool.eq_iff_iff.mpr
        simp
  exact PolyRaw.boolOp (· && ·) (raw_lt a b)
    (raw_if (within a) (raw_if (within b) related same)
      (raw_if (within b) same (PolyRaw.const false)))

private theorem raw_filter {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {xs : α → List β} {p : α → β → Bool}
    (hx : PolyRaw xs) (hp : PolyRaw (fun x : α × β => p x.1 x.2)) :
    PolyRaw (fun x => (xs x).filter (p x)) := by
  apply (hx.listFlatMap (f := fun a b => if p a b then [b] else [])
    (PolyRaw.ite hp (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil)).congr
  intro x
  induction xs x with
  | nil => rfl
  | cons y ys ih => cases h : p x y <;> simp [h, ih]

private theorem raw_square {α : Type} [BitstringEncoding α] {xs : α → List ℕ}
    (hx : PolyRaw xs) : PolyRaw (fun x => (xs x).product (xs x)) := by
  let row (u : α × ℕ) := (xs u.1).map (Prod.mk u.2)
  have fill : PolyRaw row := (PolyRaw.fst.comp hx).listMap
    (f := fun u n => (u.2, n)) ((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd)
  exact hx.listFlatMap (f := fun a n => row (a, n)) fill

private def unaryRows (x : UnaryGraph) := colorRows (readUnaryGraph x).1 (readUnaryGraph x).2

private def unaryData (x : UnaryGraph) : (ℕ × List (List ℕ)) :=
  (graphColumns (readUnaryGraph x).1 (readUnaryGraph x).2, unaryRows x)

private theorem unaryGraph_size (x : UnaryGraph) :
    x.1.length ≤ (bitEncode x).length ∧ x.2.length ≤ (bitEncode x).length := by
  have h₁ := PolyRaw.length_le_encode_list x.1
  have h₂ := PolyRaw.length_le_encode_list x.2
  rw [PolyRaw.encode_prod, List.length_append, length_delimit]
  omega

private theorem colorRows_length (n : ℕ) (es : (List (ℕ × ℕ))) :
    (colorRows n es).length = n + 3 * es.length := by
  have h (xs : List ((ℕ × ℕ) × ℕ)) :
      (xs.flatMap fun (e, i) => (List.range 3).map (edgeRow n i e)).length = 3 * xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨e, i⟩ := x
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range,
        List.length_cons, ih]
      omega
  simp only [colorRows, List.length_append, List.length_map, List.length_range, h,
    List.length_zipIdx]

private theorem raw_unaryData : PolyRaw unaryData := by
  exact (raw_readUnaryGraph.comp raw_graphColumns).pair
    (raw_colorRows ((PolyRaw.fst.comp PolyRaw.length).range Polynomial.X
      (fun x => by simpa using (unaryGraph_size x).1)))

private theorem raw_output : PolyRaw (fun x : UnaryGraph =>
    outputInstance (unaryData x).1 (unaryData x).2) := by
  let q : Polynomial ℕ := 1 + 6 * Polynomial.X
  let m : Polynomial ℕ := 4 * Polynomial.X
  let b : Polynomial ℕ := 2 * (q * (2 * m + 1)) + 1
  let bound : Polynomial ℕ := (2 + (q + q) * (2 * (m + 1))) * (4 * b + 4)
  have size (x : UnaryGraph) : copyCount (unaryData x).1 (unaryData x).2 ≤
      bound.eval (bitEncode x).length := by
    let s := (bitEncode x).length
    obtain ⟨hx, hy⟩ := unaryGraph_size x
    have hp : (unaryData x).1 ≤ q.eval s := by
      suffices h : 1 + 3 * x.1.length + 3 * x.2.length ≤ 1 + 6 * s by
        simpa [unaryData, readUnaryGraph, graphColumns, q] using h
      omega
    have hr : (unaryData x).2.length ≤ m.eval s := by
      suffices h : x.1.length + 3 * x.2.length ≤ 4 * s by
        simpa [unaryData, unaryRows, colorRows_length, readUnaryGraph, m] using h
      omega
    simp only [copyCount, nodeCount, stride, blockSize, bagBound, halfRow, baseWeight,
      Nat.sub_zero, ite_true, Nat.add_zero, bound, b, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_ofNat]
    gcongr
  have count := raw_unaryData.comp raw_copyCount
  have range := count.range bound size
  have edges := raw_filter (p := fun x e => encodedEdge (unaryData x).1 (unaryData x).2 e.1 e.2)
    (raw_square range)
    (((PolyRaw.fst.comp raw_unaryData).pair PolyRaw.snd).comp raw_edge)
  exact count.pair (edges.pair (PolyRaw.const 2 *ᵣ (raw_unaryData.comp raw_bagBound)))

private theorem reduction_from_coloring :
    ∃ f : List Bool → List Bool, IsPolyTime f ∧
      ∀ (n : ℕ) (es : (List (ℕ × ℕ))), (∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) →
        col3Dec (encodeE n es) = pathwidthBipartiteDistanceHereditaryDec (f (encodeE n es)) := by
  obtain ⟨f, hf, hmap⟩ := raw_output
  refine ⟨f ∘ frameGraph, (StreamScan.polyScan graphStep (fun _ => []) false).comp hf, ?_⟩
  intro n es he
  have read : readUnaryGraph (List.replicate n true, es.map unaryEdge) = (n, es) := by
    simp [readUnaryGraph, List.map_map, Function.comp_def, unaryEdge]
  have hR := goodColorRows he
  have hp : 0 < graphColumns n es := by simp [graphColumns]
  rw [Function.comp_apply, frameGraph_correct, hmap, Bool.eq_iff_iff, col3Dec_encodeE_eq_true]
  simp only [unaryData, unaryRows, read, pathwidthBipartiteDistanceHereditaryDec,
    bitDecode_bitEncode, decide_eq_true_eq, output_wf, true_and, output_feasible hp hR,
    colorRows_iff he]
  exact and_iff_right fun e h => ⟨(he e h).1, (he e h).2.1⟩

/-- **SAT reduces to PATHWIDTH OF BIPARTITE DISTANCE-HEREDITARY GRAPHS.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Kloks, Bodlaender, Müller and Kratsch (1993). -/
public theorem satDec_polyManyOneRed_pathwidthBipartiteDistanceHereditary :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec pathwidthBipartiteDistanceHereditaryDec
    := by
  obtain ⟨f, hf, correct⟩ := reduction_from_coloring
  refine ⟨f ∘ reduceCol, isPolyTime_reduceCol.comp hf, fun x => ?_⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply]
  unfold reduceCol
  split
  · rename_i φ _
    unfold toCol
    apply correct
    intro e he
    exact (colGood_colSt φ).em_lt e (List.mem_reverse.mp he)
  · exact correct _ _ (by decide)

end MetaMathlibExt.Complexity.NPComplete.PathwidthBipartiteDistanceHereditary
