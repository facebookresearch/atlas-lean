/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.PhylogeneticShapley
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import MathlibExt.Combinatorics.Digraph.Caterpillar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Extremal gaps between the Fair Proportion and Equal Splits indices

On a rooted binary phylogenetic tree $T$ with leaf set $[n]$ and edge lengths $\ell > 0$, the Fair
Proportion index (`fairProportion`) and the Equal Splits index of a leaf $i$ are

$$FP_T(i) = \sum_e \frac{\ell(e)}{n(e)}, \qquad ES_T(i) = \sum_e \frac{\ell(e)}{2^{m(e)}},$$

both summed over the edges $e$ of the path from the root to $i$, where $n(e)$ is the number of
leaves below $e$ and $m(e)$ the number of edges between $e$ and $i$. This module proves results of
Wicke and Steel on how far apart the two indices can be. Each extremal gap is the least upper bound
of a set `gapValues n admissible F` of the values $F(FP_T(i), ES_T(i))$ over all such trees with
leaf set `Fin n`, leaves $i$ and positive edge lengths satisfying a constraint `admissible`.

## Main definitions

* `gapValues n admissible F`: the values $F(FP_T(i), ES_T(i))$ over rooted binary trees with leaf
  set `Fin n`, leaves $i$ and edge lengths positive on every edge and satisfying `admissible`; the
  Equal Splits index is written out in it.

## Main results

* `isLUB_fairProportion_div_equalSplits`: for $n \ge 3$, the least upper bound of $FP_T(i)/ES_T(i)$
  is $2^{n-2}/(n-1)$, with or without the molecular clock condition.
* `isLUB_equalSplits_div_fairProportion`: for $n \ge 3$, the least upper bound of $ES_T(i)/FP_T(i)$
  is $(n-1)/2$, with or without the molecular clock condition.
* `isGreatest_fairProportion_sub_equalSplits_maxLength`: for $n \ge 2$ and edge lengths at most
  $l_{\max}$ with one equal to $l_{\max}$, the largest value of $FP_T(i) - ES_T(i)$ is
  $l_{\max} \sum_{j=0}^{n-2} (1/(j+1) - 1/2^j)$; with
  `exists_isLUB_fairProportion_sub_equalSplits_maxLength`, it is
  $l_{\max}(\ln n + \gamma - 2) + o(1)$.
* `exists_isLUB_equalSplits_sub_fairProportion_maxLength_lt`: for $n \ge 2$ and such edge lengths,
  the least upper bound of $ES_T(i) - FP_T(i)$ is less than $l_{\max}$.
* `isLUB_fairProportion_sub_equalSplits_totalLength` and
  `isLUB_equalSplits_sub_fairProportion_totalLength`: for total length $L$, the least upper bound of
  $FP_T(i) - ES_T(i)$ is $\lambda_n L$, with $\lambda_2 = \lambda_3 = 0$, $\lambda_4 = 1/12$,
  $\lambda_5 = 1/8$ and $\lambda_n = 11/80$ for $n \ge 6$, and that of $ES_T(i) - FP_T(i)$ is
  $(1/2 - 1/(n-1)) L$ for $n \ge 3$.

Not proved here: that the least upper bounds of $ES_T(i) - FP_T(i)$ for a fixed longest edge
$l_{\max}$ have supremum $l_{\max}$ over $n$, the bound $\frac{2}{\ln 2} l_{\max}$ for
$FP_T(i) - ES_T(i)$ under the molecular clock condition, and the total-length results under the
molecular clock condition, with $L$ replaced by $L/2$.

## Implementation notes

* Trees are digraphs with edges directed away from the root (`Digraph.IsRootedTree`) in which every
  vertex has zero or two children, on a finite vertex type in `Type`, with the leaves labelled
  bijectively by `Fin n`, as in `shapleyValue_eq_fairProportion`. In `gapValues`, an edge `u → w`
  above the leaf of $i$ contributes to $ES_T(i)$ its length divided by the product of the numbers of
  children of the vertices from `w` down to that leaf, the leaf excluded, which is $2^{m}$ on these
  trees.
* The molecular clock condition is written as all taxa having the same rooted phylogenetic
  diversity (`rootedPD`) as singletons, the length of the path from the root to their leaf. The
  total length $L$ is written as `rootedPD` of all taxa, which on these trees is the sum of all
  edge lengths, as every edge lies above a leaf.
* The upper bounds use that the child endpoint of an edge on the path to a leaf, with $m$ edges
  between it and the leaf, lies above at least $m + 1$ and at most $n - 1$ leaves, and that
  distinct edges of the path have distinct $m$. The bounds are reached or approached on
  `Digraph.caterpillar`.

## References

- [K. Wicke and M. Steel, *Combinatorial properties of phylogenetic diversity indices*
  (Section 1.2, pp. 3–5; Section 2, pp. 5–16)][wicke2019combinatorial]
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.FairProportionEqualSplitsGaps

open WantedExt.Biology.PhylogeneticShapleyWanted
open Relation

/-- **Values of a function of the Fair Proportion and Equal Splits indices.** For a natural number
$n$, a constraint `admissible` on edge lengths and a function $F$ of two real numbers, the set of
the numbers $F(FP_T(i), ES_T(i))$ over all rooted binary phylogenetic trees $T$ with $n$ leaves,
labelled by `Fin n`, all edge lengths $\ell$ that are positive on every edge and satisfy
`admissible`, and all taxa $i$. Such a tree is given by a finite vertex type `V : Type`, a digraph
on `V` that is a rooted tree (`Digraph.IsRootedTree`) in which every vertex has zero or two
children, and a bijection `label` from `Fin n` onto its leaves. $FP_T(i)$ is the Fair Proportion
index of the taxon $i$ (`fairProportion`): the sum, over the edges $u \to w$ whose child endpoint
$w$ is the leaf of $i$ or lies above it, of $\ell(u, w)$ divided by the number of leaves that are
$w$ or lie below it. $ES_T(i)$ is its Equal Splits index,

$$ES_T(i) = \sum_{u \to w} \frac{\ell(u, w)}{\Pi(w, i)},$$

summed over the same edges, where $\Pi(w, i)$ is the product of the numbers of children of the
vertices $v$ that are reached from $w$ by a directed walk, of length zero allowed, and that reach
the leaf of $i$ by a directed walk of positive length: the vertices of the path from $w$ down to
that leaf, the leaf excluded. On these binary trees $\Pi(w, i) = 2^m$, with $m$ the number of edges
from $w$ to the leaf of $i$. The extremal gaps between the two indices are least upper bounds of
such sets: for instance, $\Delta_n(FP/ES)$ is the least upper bound for $F(x, y) = x/y$ and no
constraint.

Source: introduced here, as the set whose least upper bounds are the extremal gaps of
[K. Wicke and M. Steel, *Combinatorial properties of phylogenetic diversity indices*
(Sections 2.1–2.3, pp. 6, 9, 12–13)][wicke2019combinatorial], which considers them there for the
ratios and differences of the two indices with no constraint on the edge lengths, under the
molecular clock condition, for a fixed longest edge and for a fixed total length; its rooted binary
phylogenetic trees are those of its Section 1.1 (p. 3), and its Equal Splits index is its Eqn (4)
(Section 1.2, p. 4). -/
def gapValues (n : ℕ)
    (admissible : ∀ {V : Type} [Fintype V], Digraph V → (Fin n → V) → (V → V → ℝ) → Prop)
    (F : ℝ → ℝ → ℝ) : Set ℝ := by
  classical
  exact {r | ∃ (V : Type) (_ : Fintype V) (G : Digraph V) (_ : DecidableRel G.Adj) (root : V)
      (label : Fin n ≃ G.leaves) (length : V → V → ℝ) (a : Fin n),
      G.IsRootedTree root ∧
      (∀ v, (Finset.univ.filter (G.Adj v)).card = 0 ∨ (Finset.univ.filter (G.Adj v)).card = 2) ∧
      (∀ u v, G.Adj u v → 0 < length u v) ∧
      admissible G (fun x => (label x).val) length ∧
      r = F (fairProportion G (fun x => (label x).val) length a)
        (∑ e ∈ (Finset.univ : Finset (V × V)).filter
            (fun e => G.Adj e.1 e.2 ∧ a ∈ descendantTaxa G (fun x => (label x).val) e.2),
          length e.1 e.2 / ∏ v ∈ (Finset.univ : Finset V).filter
              (fun v => ReflTransGen G.Adj e.2 v ∧ TransGen G.Adj v (label a).val),
            ((Finset.univ.filter (G.Adj v)).card : ℝ))}

-- A stand-in for a public definition of the Equal Splits index, to be replaced by it once one is on
-- `main`.
/-- The Equal Splits index of the taxon `a`: each edge `u → w` above it contributes `length u w`
divided by the product of the numbers of children of the vertices from `w` down to the vertex of
`a`, that vertex excluded. -/
private noncomputable def esLocal {V X : Type*} [Fintype V] [Fintype X] [DecidableEq X]
    (G : Digraph V) [DecidableRel G.Adj] (label : X → V) (length : V → V → ℝ) (a : X) : ℝ := by
  classical
  exact ∑ e ∈ (Finset.univ : Finset (V × V)).filter
      (fun e => G.Adj e.1 e.2 ∧ a ∈ descendantTaxa G label e.2),
    length e.1 e.2 / ∏ v ∈ (Finset.univ : Finset V).filter
        (fun v => ReflTransGen G.Adj e.2 v ∧ TransGen G.Adj v (label a)),
      ((Finset.univ.filter (G.Adj v)).card : ℝ)

section Trees

variable {V X : Type*} {G : Digraph V} {root : V}

/-! ### Rooted trees -/

/-- In a rooted tree, a vertex has at most one parent. -/
private theorem parent_unique (hT : G.IsRootedTree root) {u u' w : V} (h : G.Adj u w)
    (h' : G.Adj u' w) : u = u' :=
  (hT.2.2.1 w fun hw => hT.2.1 u (hw ▸ h)).unique h h'

/-- In a rooted tree, two ancestors of a vertex are comparable: Mathlib's
`Relation.ReflTransGen.total_of_right_unique` for the reversed edges, which parents make
right-unique. -/
private theorem ancestors_comparable (hT : G.IsRootedTree root) {a b z : V}
    (ha : ReflTransGen G.Adj a z) (hb : ReflTransGen G.Adj b z) :
    ReflTransGen G.Adj a b ∨ ReflTransGen G.Adj b a :=
  (ReflTransGen.total_of_right_unique (r := Function.swap G.Adj)
    (fun _ _ _ h h' => parent_unique hT h h') (reflTransGen_swap.2 ha)
      (reflTransGen_swap.2 hb)).symm.imp reflTransGen_swap.1 reflTransGen_swap.1

/-- In a rooted tree, a child of a vertex reaches no other child of it. -/
private theorem siblings_eq (hT : G.IsRootedTree root) {w c₁ c₂ : V} (h₁ : G.Adj w c₁)
    (h₂ : G.Adj w c₂) (h : ReflTransGen G.Adj c₁ c₂) : c₁ = c₂ := by
  rcases h.cases_tail with h | ⟨p, hp, hpc⟩
  · exact h.symm
  · exact absurd (TransGen.head' h₁ ((parent_unique hT hpc h₂) ▸ hp)) (hT.1 w)

/-- The vertices from `w`, included, down to `x`, excluded: those reached from `w` that reach
`x` by a walk of positive length. -/
private noncomputable def pathVerts [Fintype V] (G : Digraph V) (w x : V) : Finset V := by
  classical
  exact (Finset.univ : Finset V).filter (fun v => ReflTransGen G.Adj w v ∧ TransGen G.Adj v x)

private theorem mem_pathVerts [Fintype V] {w x v : V} :
    v ∈ pathVerts G w x ↔ ReflTransGen G.Adj w v ∧ TransGen G.Adj v x := by
  classical
  simp [pathVerts]

private theorem pathVerts_self [Fintype V] (hT : G.IsRootedTree root) (x : V) :
    pathVerts G x x = ∅ := by
  ext v
  simp only [mem_pathVerts, Finset.notMem_empty, iff_false, not_and]
  exact fun hxv hvx => hT.1 x (TransGen.trans_right hxv hvx)

/-- Stepping from `w` to its child `c` on the way to `x` drops exactly `w`. -/
private theorem card_pathVerts_of_adj [Fintype V] (hT : G.IsRootedTree root) {w c x : V}
    (hwc : G.Adj w c) (hcx : ReflTransGen G.Adj c x) :
    (pathVerts G w x).card = (pathVerts G c x).card + 1 := by
  classical
  have hins : pathVerts G w x = insert w (pathVerts G c x) := by
    ext v
    simp only [Finset.mem_insert, mem_pathVerts]
    constructor
    · rintro ⟨hwv, hvx⟩
      rcases hwv.cases_head with rfl | ⟨c', hwc', hc'v⟩
      · exact Or.inl rfl
      · right
        refine ⟨?_, hvx⟩
        rcases ancestors_comparable hT (hc'v.trans hvx.to_reflTransGen) hcx with h | h
        · exact (siblings_eq hT hwc' hwc h) ▸ hc'v
        · exact (siblings_eq hT hwc hwc' h).symm ▸ hc'v
    · rintro (rfl | ⟨hcv, hvx⟩)
      · exact ⟨ReflTransGen.refl, TransGen.head' hwc hcx⟩
      · exact ⟨ReflTransGen.head hwc hcv, hvx⟩
  have hnot : w ∉ pathVerts G c x := by
    rw [mem_pathVerts]
    rintro ⟨hcw, -⟩
    exact hT.1 w (TransGen.head' hwc hcw)
  rw [hins, Finset.card_insert_of_notMem hnot]

/-! ### Labelled binary trees -/

/-- The edges on the walks from the root down to the vertex of the taxon `a`: those whose child
endpoint has `a` among its descendant taxa. -/
private noncomputable def pathEdges [Fintype V] [Fintype X] (G : Digraph V) (lab : X → V)
    (a : X) : Finset (V × V) := by
  classical
  exact (Finset.univ : Finset (V × V)).filter
    (fun e => G.Adj e.1 e.2 ∧ a ∈ descendantTaxa G lab e.2)

private theorem mem_pathEdges [Fintype V] [Fintype X] {lab : X → V} {a : X} {e : V × V} :
    e ∈ pathEdges G lab a ↔ G.Adj e.1 e.2 ∧ ReflTransGen G.Adj e.2 (lab a) := by
  classical
  simp [pathEdges, descendantTaxa]

private theorem fairProportion_eq_sum [Fintype V] [Fintype X] (lab : X → V)
    (length : V → V → ℝ) (a : X) :
    fairProportion G lab length a =
      ∑ e ∈ pathEdges G lab a, length e.1 e.2 / ((descendantTaxa G lab e.2).card : ℝ) :=
  rfl

private theorem equalSplits_eq_sum [Fintype V] [Fintype X] [DecidableEq X] [DecidableRel G.Adj]
    (lab : X → V) (length : V → V → ℝ) (a : X) :
    esLocal G lab length a =
      ∑ e ∈ pathEdges G lab a, length e.1 e.2 / ∏ v ∈ pathVerts G e.2 (lab a),
        ((Finset.univ.filter (G.Adj v)).card : ℝ) := by
  unfold esLocal
  refine Finset.sum_congr ?_ fun e _ => ?_
  · ext e
    classical
    simp [pathEdges]
  · rfl

variable [Fintype V] [Fintype X] [DecidableRel G.Adj]

/-- Every vertex of a rooted tree whose leaves are labelled by the taxa lies above a taxon. -/
private theorem descendantTaxa_nonempty (hT : G.IsRootedTree root) (label : X ≃ G.leaves)
    (v : V) : (descendantTaxa G (fun x => (label x).val) v).Nonempty := by
  classical
  have hwf : WellFounded (flip G.Adj) :=
    (Digraph.isAcyclic_iff_wellFounded (G := ⟨flip G.Adj⟩)).1
      fun v hv => hT.1 v (transGen_swap.1 hv)
  refine hwf.induction (C := fun v => (descendantTaxa G (fun x => (label x).val) v).Nonempty)
    v fun v ih => ?_
  by_cases hv : v ∈ G.leaves
  · refine ⟨label.symm ⟨v, hv⟩, ?_⟩
    simp only [descendantTaxa, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.apply_symm_apply]
    exact ReflTransGen.refl
  · obtain ⟨c, hc⟩ : ∃ c, G.Adj v c := by
      by_contra h
      exact hv (Digraph.mem_leaves.2 fun w hw => h ⟨w, hw⟩)
    obtain ⟨a, ha⟩ := ih c hc
    refine ⟨a, ?_⟩
    simp only [descendantTaxa, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ReflTransGen.head hc ha

/-- The only taxon below the leaf of a taxon is that taxon. -/
private theorem descendantTaxa_label (label : X ≃ G.leaves) (a : X) :
    descendantTaxa G (fun x => (label x).val) (label a).val = {a} := by
  classical
  ext b
  simp only [descendantTaxa, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · intro h
    rcases h.cases_head with h | ⟨c, hc, -⟩
    · exact label.injective (Subtype.ext h.symm)
    · exact absurd hc (Digraph.mem_leaves.1 (label a).2 c)
  · rintro rfl
    exact ReflTransGen.refl

omit [Fintype V] [DecidableRel G.Adj] in
/-- Two children of a vertex of a rooted tree have no common descendant taxon. -/
private theorem disjoint_descendantTaxa (hT : G.IsRootedTree root) (lab : X → V)
    {u c₁ c₂ : V} (h₁ : G.Adj u c₁) (h₂ : G.Adj u c₂) (hne : c₁ ≠ c₂) :
    Disjoint (descendantTaxa G lab c₁) (descendantTaxa G lab c₂) := by
  classical
  rw [Finset.disjoint_left]
  intro a ha hb
  simp only [descendantTaxa, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  rcases ancestors_comparable hT ha hb with h | h
  · exact hne (siblings_eq hT h₁ h₂ h)
  · exact hne (siblings_eq hT h₂ h₁ h).symm

/-- In a binary tree, a vertex with a child `w` has a second child. -/
private theorem exists_other_child
    (hbin : ∀ v, (Finset.univ.filter (G.Adj v)).card = 0 ∨
      (Finset.univ.filter (G.Adj v)).card = 2)
    {u w : V} (h : G.Adj u w) : ∃ w', G.Adj u w' ∧ w' ≠ w := by
  have hmem : w ∈ Finset.univ.filter (G.Adj u) := by simpa using h
  have h2 : (Finset.univ.filter (G.Adj u)).card = 2 :=
    (hbin u).resolve_left fun h0 => by simp [Finset.card_eq_zero.1 h0] at hmem
  obtain ⟨w', hw', hne⟩ := Finset.exists_mem_ne (s := Finset.univ.filter (G.Adj u)) (by omega) w
  exact ⟨w', by simpa using hw', hne⟩

/-- In a binary tree, every vertex between `w` and `x` has two children. -/
private theorem prod_card_children_pathVerts
    (hbin : ∀ v, (Finset.univ.filter (G.Adj v)).card = 0 ∨
      (Finset.univ.filter (G.Adj v)).card = 2) (w x : V) :
    ∏ v ∈ pathVerts G w x, ((Finset.univ.filter (G.Adj v)).card : ℝ) =
      2 ^ (pathVerts G w x).card := by
  rw [Finset.prod_congr rfl (g := fun _ => (2 : ℝ)), Finset.prod_const]
  intro v hv
  obtain ⟨c, hvc, -⟩ := TransGen.head'_iff.1 (mem_pathVerts.1 hv).2
  have hmem : c ∈ Finset.univ.filter (G.Adj v) := by simpa using hvc
  have h2 : (Finset.univ.filter (G.Adj v)).card = 2 :=
    (hbin v).resolve_left fun h0 => by simp [Finset.card_eq_zero.1 h0] at hmem
  rw [h2]
  norm_num

/-- On a binary tree, the Equal Splits coefficient of an edge is `2 ^ (-m)`, with `m` the number
of edges from its child endpoint down to the leaf. -/
private theorem equalSplits_eq_sum_two_pow [DecidableEq X]
    (hbin : ∀ v, (Finset.univ.filter (G.Adj v)).card = 0 ∨
      (Finset.univ.filter (G.Adj v)).card = 2) (lab : X → V) (length : V → V → ℝ) (a : X) :
    esLocal G lab length a =
      ∑ e ∈ pathEdges G lab a, length e.1 e.2 / 2 ^ (pathVerts G e.2 (lab a)).card := by
  rw [equalSplits_eq_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [prod_card_children_pathVerts hbin]

/-- A vertex `w` above the leaf of `a` has more descendant taxa than vertices between `w` and
that leaf. -/
private theorem card_pathVerts_lt (hT : G.IsRootedTree root)
    (hbin : ∀ v, (Finset.univ.filter (G.Adj v)).card = 0 ∨
      (Finset.univ.filter (G.Adj v)).card = 2)
    (label : X ≃ G.leaves) (a : X) {w : V} (hw : ReflTransGen G.Adj w (label a).val) :
    (pathVerts G w (label a).val).card <
      (descendantTaxa G (fun x => (label x).val) w).card := by
  classical
  induction hw using ReflTransGen.head_induction_on with
  | refl =>
    rw [pathVerts_self hT, descendantTaxa_label]
    simp
  | @head w c hwc hcx ih =>
    obtain ⟨c', hwc', hne⟩ := exists_other_child hbin hwc
    rw [card_pathVerts_of_adj hT hwc hcx]
    have hsub : descendantTaxa G (fun x => (label x).val) c ∪
        descendantTaxa G (fun x => (label x).val) c' ⊆
          descendantTaxa G (fun x => (label x).val) w := by
      intro b hb
      simp only [Finset.mem_union, descendantTaxa, Finset.mem_filter, Finset.mem_univ,
        true_and] at hb ⊢
      rcases hb with hb | hb
      · exact ReflTransGen.head hwc hb
      · exact ReflTransGen.head hwc' hb
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint (disjoint_descendantTaxa hT _ hwc hwc' hne.symm)]
      at hcard
    have hpos := (descendantTaxa_nonempty hT label c').card_pos
    omega

/-- In a binary tree, a vertex with a parent lies above fewer than all taxa. -/
private theorem card_descendantTaxa_lt (hT : G.IsRootedTree root)
    (hbin : ∀ v, (Finset.univ.filter (G.Adj v)).card = 0 ∨
      (Finset.univ.filter (G.Adj v)).card = 2)
    (label : X ≃ G.leaves) {u w : V} (h : G.Adj u w) :
    (descendantTaxa G (fun x => (label x).val) w).card < Fintype.card X := by
  classical
  obtain ⟨w', hw', hne⟩ := exists_other_child hbin h
  have hcard := Finset.card_le_univ (descendantTaxa G (fun x => (label x).val) w ∪
    descendantTaxa G (fun x => (label x).val) w')
  rw [Finset.card_union_of_disjoint (disjoint_descendantTaxa hT _ h hw' hne.symm)] at hcard
  have hpos := (descendantTaxa_nonempty hT label w').card_pos
  omega

/-- `2 ^ m / (m + 1)` increases with `m`: `2 ^ m (n - 1) ≤ 2 ^ (n - 2) (m + 1)` for
`m + 2 ≤ n`. -/
private theorem two_pow_mul_le {m n : ℕ} (h : m + 2 ≤ n) :
    2 ^ m * (n - 1) ≤ 2 ^ (n - 2) * (m + 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  have hj : j + 1 ≤ 2 ^ j := j.lt_two_pow_self
  rw [show m + 2 + j - 1 = m + 1 + j by omega, show m + 2 + j - 2 = m + j by omega, pow_add]
  have : m + 1 + j ≤ 2 ^ j * (m + 1) := by nlinarith [Nat.mul_le_mul_right (m + 1) hj]
  calc 2 ^ m * (m + 1 + j) ≤ 2 ^ m * (2 ^ j * (m + 1)) := Nat.mul_le_mul_left _ this
    _ = 2 ^ m * 2 ^ j * (m + 1) := by ring

/-- **Upper bound for `FP / ES`.** On a rooted binary tree with `n ≥ 2` labelled leaves and
nonnegative edge lengths, `FP(a) ≤ 2 ^ (n - 2) / (n - 1) * ES(a)`. -/
private theorem fairProportion_le_mul_equalSplits [DecidableEq X] (hT : G.IsRootedTree root)
    (hbin : ∀ v, (Finset.univ.filter (G.Adj v)).card = 0 ∨
      (Finset.univ.filter (G.Adj v)).card = 2)
    (label : X ≃ G.leaves) {length : V → V → ℝ} (hlen : ∀ u v, G.Adj u v → 0 ≤ length u v)
    (a : X) :
    fairProportion G (fun x => (label x).val) length a ≤
      2 ^ (Fintype.card X - 2) / ((Fintype.card X : ℝ) - 1) *
        esLocal G (fun x => (label x).val) length a := by
  rw [fairProportion_eq_sum, equalSplits_eq_sum_two_pow hbin, Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  obtain ⟨hadj, hreach⟩ := mem_pathEdges.1 he
  have h1 := card_pathVerts_lt hT hbin label a hreach
  have h2 := card_descendantTaxa_lt hT hbin label hadj
  set d := (descendantTaxa G (fun x => (label x).val) e.2).card
  set m := (pathVerts G e.2 (label a).val).card
  set N := Fintype.card X
  have hnat := two_pow_mul_le (m := m) (n := N) (by omega)
  have hd : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hN : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have key : (2 : ℝ) ^ m * ((N : ℝ) - 1) ≤ 2 ^ (N - 2) * d := by
    have hcast : ((2 ^ m * (N - 1) : ℕ) : ℝ) ≤ ((2 ^ (N - 2) * (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast [Nat.cast_sub (by omega : 1 ≤ N)] at hcast
    have hmd : (m : ℝ) + 1 ≤ d := by exact_mod_cast h1
    calc _ ≤ 2 ^ (N - 2) * ((m : ℝ) + 1) := hcast
      _ ≤ _ := by gcongr
  have hl := hlen _ _ hadj
  have hge : 1 ≤ 2 ^ (N - 2) * (d : ℝ) / (((N : ℝ) - 1) * 2 ^ m) := by
    rw [le_div_iff₀ (by have : (0 : ℝ) < 2 ^ m := by positivity
                        nlinarith)]
    linarith
  rw [div_le_iff₀ hd]
  calc length e.1 e.2 = length e.1 e.2 * 1 := by ring
    _ ≤ length e.1 e.2 * (2 ^ (N - 2) * (d : ℝ) / (((N : ℝ) - 1) * 2 ^ m)) :=
      mul_le_mul_of_nonneg_left hge hl
    _ = 2 ^ (N - 2) / ((N : ℝ) - 1) * (length e.1 e.2 / 2 ^ m) * d := by
      field_simp

/-- **Upper bound for `ES / FP`.** On a rooted binary tree with `n ≥ 3` labelled leaves and
nonnegative edge lengths, `ES(a) ≤ (n - 1) / 2 * FP(a)`. -/
private theorem equalSplits_le_mul_fairProportion [DecidableEq X] (hT : G.IsRootedTree root)
    (hbin : ∀ v, (Finset.univ.filter (G.Adj v)).card = 0 ∨
      (Finset.univ.filter (G.Adj v)).card = 2)
    (label : X ≃ G.leaves) (hX : 3 ≤ Fintype.card X) {length : V → V → ℝ}
    (hlen : ∀ u v, G.Adj u v → 0 ≤ length u v) (a : X) :
    esLocal G (fun x => (label x).val) length a ≤
      ((Fintype.card X : ℝ) - 1) / 2 * fairProportion G (fun x => (label x).val) length a := by
  rw [fairProportion_eq_sum, equalSplits_eq_sum_two_pow hbin, Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  obtain ⟨hadj, hreach⟩ := mem_pathEdges.1 he
  have h2 := card_descendantTaxa_lt hT hbin label hadj
  set d := (descendantTaxa G (fun x => (label x).val) e.2).card with hd_def
  set m := (pathVerts G e.2 (label a).val).card with hm_def
  set N := Fintype.card X
  have hl := hlen _ _ hadj
  -- `2 d ≤ (n - 1) 2 ^ m`
  have key : 2 * (d : ℝ) ≤ ((N : ℝ) - 1) * 2 ^ m := by
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · have hleaf : e.2 = (label a).val := by
        by_contra hne
        have : e.2 ∈ pathVerts G e.2 (label a).val := by
          rw [mem_pathVerts]
          refine ⟨ReflTransGen.refl, ?_⟩
          rcases hreach.cases_head with h | ⟨c, hc, hcx⟩
          · exact absurd h hne
          · exact TransGen.head' hc hcx
        have := Finset.card_pos.2 ⟨_, this⟩
        omega
      have hd1 : d = 1 := by
        rw [hd_def, hleaf, descendantTaxa_label]
        simp
      rw [hd1, hm0]
      have : (3 : ℝ) ≤ N := by exact_mod_cast hX
      norm_num
      linarith
    · have hdN : (d : ℝ) ≤ (N : ℝ) - 1 := by
        have : d + 1 ≤ N := h2
        have : ((d + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast this
        push_cast at this
        linarith
      have h2m : (2 : ℝ) ≤ 2 ^ m := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm0
      have hd0 : (0 : ℝ) ≤ d := by positivity
      nlinarith
  have hd : (0 : ℝ) < d := by
    have := (descendantTaxa_nonempty hT label e.2).card_pos
    exact_mod_cast this
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  rw [div_le_iff₀ h2m]
  calc length e.1 e.2 = length e.1 e.2 / d * d := by field_simp
    _ ≤ length e.1 e.2 / d * (((N : ℝ) - 1) * 2 ^ m / 2) := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hl hd.le)
      linarith
    _ = ((N : ℝ) - 1) / 2 * (length e.1 e.2 / d) * 2 ^ m := by ring

omit [DecidableRel G.Adj] in
/-- The edges above a vertex `x`: those whose child endpoint reaches `x`. -/
private noncomputable def edgesAbove (G : Digraph V) (x : V) : Finset (V × V) := by
  classical
  exact (Finset.univ : Finset (V × V)).filter
    (fun e => G.Adj e.1 e.2 ∧ ReflTransGen G.Adj e.2 x)

omit [Fintype X] [DecidableRel G.Adj] in
private theorem mem_edgesAbove {x : V} {e : V × V} :
    e ∈ edgesAbove G x ↔ G.Adj e.1 e.2 ∧ ReflTransGen G.Adj e.2 x := by
  classical
  simp [edgesAbove]

omit [DecidableRel G.Adj] in
private theorem pathEdges_eq_edgesAbove (lab : X → V) (a : X) :
    pathEdges G lab a = edgesAbove G (lab a) := by
  ext e
  rw [mem_pathEdges, mem_edgesAbove]

omit [Fintype X] [DecidableRel G.Adj] in
/-- Lengths given as differences of vertex heights add up, along the path from the root, to the
height difference. -/
private theorem sum_edgesAbove_sub (hT : G.IsRootedTree root) (τ : V → ℝ) (x : V) :
    ∑ e ∈ edgesAbove G x, (τ e.2 - τ e.1) = τ x - τ root := by
  classical
  have hx := hT.2.2.2 x
  induction hx with
  | refl =>
    have hempty : edgesAbove G root = ∅ := by
      ext e
      simp only [mem_edgesAbove, Finset.notMem_empty, iff_false, not_and]
      intro hadj hreach
      rcases hreach.cases_tail with h | ⟨c, -, hc⟩
      · exact hT.2.1 e.1 (h ▸ hadj)
      · exact hT.2.1 c hc
    simp [hempty]
  | @tail y x _ hyx ih =>
    have hins : edgesAbove G x = insert (y, x) (edgesAbove G y) := by
      ext e
      simp only [Finset.mem_insert, mem_edgesAbove]
      constructor
      · rintro ⟨hadj, hreach⟩
        rcases hreach.cases_tail with h | ⟨c, hc, hcx⟩
        · subst h
          exact Or.inl (Prod.ext (parent_unique hT hadj hyx) rfl)
        · exact Or.inr ⟨hadj, (parent_unique hT hcx hyx) ▸ hc⟩
      · rintro (rfl | ⟨hadj, hreach⟩)
        · exact ⟨hyx, ReflTransGen.refl⟩
        · exact ⟨hadj, hreach.tail hyx⟩
    have hnot : (y, x) ∉ edgesAbove G y := by
      rw [mem_edgesAbove]
      rintro ⟨-, hxy⟩
      exact hT.1 y (TransGen.head' hyx hxy)
    rw [hins, Finset.sum_insert hnot, ih]
    ring

omit [DecidableRel G.Adj] in
/-- The rooted phylogenetic diversity of one taxon is the length of its root path. -/
private theorem rootedPD_singleton (lab : X → V) (length : V → V → ℝ) (a : X) :
    rootedPD G lab length {a} = ∑ e ∈ edgesAbove G (lab a), length e.1 e.2 := by
  classical
  unfold rootedPD
  congr 1
  ext e
  simp [mem_edgesAbove, descendantTaxa]

end Trees

/-! ### The caterpillar -/

section Caterpillar

open Digraph

variable {n : ℕ}

private theorem caterpillar_spine_reach {i j : ℕ} (hij : i ≤ j) (hj : j < n - 1) :
    ReflTransGen (caterpillar n).Adj ⟨i, by omega⟩ ⟨j, by omega⟩ := by
  induction j, hij using Nat.le_induction with
  | base => exact ReflTransGen.refl
  | succ j hij ih =>
    exact (ih (by omega)).tail ⟨by simp only; omega, Or.inl ⟨rfl, by simp only; omega⟩⟩

private theorem caterpillar_isRootedTree (hn : 2 ≤ n) :
    (caterpillar n).IsRootedTree (caterpillarRoot n (by omega)) := by
  rw [isRootedTree_iff]
  refine ⟨fun u h => ?_, fun v hv => ?_, fun v => ?_⟩
  · simp only [caterpillarRoot] at h
    omega
  · have hv0 : v.val ≠ 0 := fun h => hv (Fin.ext h)
    have := v.isLt
    refine ⟨⟨if v.val < n - 1 then v.val - 1 else if v.val = 2 * n - 2 then n - 2
      else v.val - (n - 1), by split_ifs <;> omega⟩, ?_, fun u hu => ?_⟩
    · simp only
      split_ifs <;> omega
    · simp only at hu
      ext
      simp only
      split_ifs <;> omega
  · have := v.isLt
    by_cases hv : v.val < n - 1
    · exact caterpillar_spine_reach (i := 0) (j := v.val) (Nat.zero_le _) hv
    · by_cases h2 : v.val = 2 * n - 2
      · exact (caterpillar_spine_reach (i := 0) (j := n - 2) (Nat.zero_le _)
          (by omega)).tail ⟨by simp only; omega, Or.inr (Or.inr ⟨rfl, h2⟩)⟩
      · exact (caterpillar_spine_reach (i := 0) (j := v.val - (n - 1)) (Nat.zero_le _)
          (by omega)).tail ⟨by simp only; omega, Or.inr (Or.inl (by simp only; omega))⟩

private theorem caterpillar_binary (v : Fin (2 * n - 1)) :
    (Finset.univ.filter ((caterpillar n).Adj v)).card = 0 ∨
      (Finset.univ.filter ((caterpillar n).Adj v)).card = 2 := by
  have := v.isLt
  by_cases hv : v.val < n - 1
  · right
    rw [Finset.card_eq_two]
    refine ⟨⟨n - 1 + v.val, by omega⟩, ⟨if v.val + 1 < n - 1 then v.val + 1 else 2 * n - 2,
      by split_ifs <;> omega⟩, ?_, ?_⟩
    · intro h
      rw [Fin.ext_iff] at h
      simp only at h
      split_ifs at h <;> omega
    · ext w
      have := w.isLt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
      split_ifs <;> omega
  · left
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun w _ h => hv h.1

/-- A vertex of the caterpillar has a child exactly when it is on the spine. -/
private theorem caterpillar_exists_adj {v : Fin (2 * n - 1)} :
    (∃ w, (caterpillar n).Adj v w) ↔ v.val < n - 1 :=
  ⟨fun ⟨_, hw⟩ => hw.1, fun hv => ⟨⟨n - 1 + v.val, by omega⟩, hv, Or.inr (Or.inl rfl)⟩⟩

private theorem caterpillar_mem_leaves {v : Fin (2 * n - 1)} :
    v ∈ (caterpillar n).leaves ↔ n - 1 ≤ v.val := by
  rw [mem_leaves, ← not_lt, ← caterpillar_exists_adj, not_exists]

/-- The taxa `0, …, n - 1` label the leaves `n - 1, …, 2 n - 2` of the caterpillar. -/
private def caterpillarLabel (n : ℕ) : Fin n ≃ (caterpillar n).leaves where
  toFun x := ⟨⟨n - 1 + x.val, by omega⟩, caterpillar_mem_leaves.2 (by simp)⟩
  invFun v := ⟨v.val.val - (n - 1), by
    have := v.val.isLt
    have := caterpillar_mem_leaves.1 v.2
    omega⟩
  left_inv x := by
    ext
    simp
  right_inv v := by
    have := caterpillar_mem_leaves.1 v.2
    ext
    simp only
    omega

/-- Below a spine vertex `j` lie only spine vertices `≥ j` and leaves `≥ n - 1 + j`. -/
private theorem caterpillar_reach_ge {j : ℕ} (hj : j < n - 1) {v : Fin (2 * n - 1)}
    (h : ReflTransGen (caterpillar n).Adj ⟨j, by omega⟩ v) :
    (j ≤ v.val ∧ v.val < n - 1) ∨ n - 1 + j ≤ v.val := by
  induction h with
  | refl => exact Or.inl ⟨le_rfl, hj⟩
  | @tail u w _ huw ih =>
    simp only at huw
    omega

/-- A spine vertex `i` reaches the leaf of every taxon `x ≥ i`. -/
private theorem caterpillar_reach_label {i : ℕ} (hi : i < n - 1) (x : Fin n) (hx : i ≤ x.val) :
    ReflTransGen (caterpillar n).Adj ⟨i, by omega⟩ (caterpillarLabel n x).val := by
  have := x.isLt
  by_cases hx' : x.val < n - 1
  · exact (caterpillar_spine_reach (j := x.val) hx hx').tail
      ⟨by simp only; omega, Or.inr (Or.inl rfl)⟩
  · exact (caterpillar_spine_reach (j := n - 2) (by omega) (by omega)).tail
      ⟨by simp only; omega, Or.inr (Or.inr ⟨rfl, by simp [caterpillarLabel]; omega⟩)⟩

/-- The caterpillar spine vertex `k` lies `n - 1 - k` vertices above the leaf `2 n - 2`. -/
private theorem caterpillar_card_pathVerts (hn : 2 ≤ n) :
    ∀ j k (h : k + j = n - 2),
      (pathVerts (caterpillar n) ⟨k, by omega⟩ ⟨2 * n - 2, by omega⟩).card = j + 1
  | 0, k, h => by
    rw [card_pathVerts_of_adj (caterpillar_isRootedTree hn) (c := ⟨2 * n - 2, by omega⟩)
      ⟨by simp only; omega, Or.inr (Or.inr ⟨by simp only; omega, rfl⟩)⟩ ReflTransGen.refl,
      pathVerts_self (caterpillar_isRootedTree hn)]
    simp
  | j + 1, k, h => by
    rw [card_pathVerts_of_adj (caterpillar_isRootedTree hn) (c := ⟨k + 1, by omega⟩)
      ⟨by simp only; omega, Or.inl ⟨rfl, by simp only; omega⟩⟩
      ((caterpillar_spine_reach (i := k + 1) (j := n - 2) (by omega) (by omega)).tail
        ⟨by simp only; omega, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩),
      caterpillar_card_pathVerts hn j (k + 1) (by omega)]

/-- Heights on the caterpillar: `0` at the root, `1 + (k - 1) ε` at a spine vertex `k ≥ 1`, and
`1 + (n - 2) ε` at every leaf. -/
private noncomputable def catHeight (n : ℕ) (ε : ℝ) (v : Fin (2 * n - 1)) : ℝ :=
  if v.val = 0 then 0
  else if v.val < n - 1 then 1 + ((v.val : ℝ) - 1) * ε else 1 + ((n : ℝ) - 2) * ε

private theorem catHeight_lt (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) {u v : Fin (2 * n - 1)}
    (h : (caterpillar n).Adj u v) : catHeight n ε u < catHeight n ε v := by
  simp only at h
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold catHeight
  obtain ⟨hu1, hv⟩ := h
  have hv0 : v.val ≠ 0 := by omega
  rw [ite_eq_right hv0]
  rcases hv with ⟨hvu, hv1⟩ | hvu | ⟨hu2, hv2⟩
  · rw [ite_eq_left hv1]
    have hvr : (v.val : ℝ) = u.val + 1 := by exact_mod_cast hvu
    by_cases hu0 : u.val = 0
    · rw [ite_eq_left hu0, hvr, show (u.val : ℝ) = 0 by exact_mod_cast hu0]
      norm_num
    · rw [ite_eq_right hu0, ite_eq_left hu1, hvr]
      linarith
  · rw [ite_eq_right (by omega : ¬ v.val < n - 1)]
    by_cases hu0 : u.val = 0
    · rw [ite_eq_left hu0]
      nlinarith
    · rw [ite_eq_right hu0, ite_eq_left hu1]
      have : (u.val : ℝ) + 1 ≤ n - 1 := by
        have : u.val + 1 + 1 ≤ n := by omega
        have : ((u.val + 1 + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
        push_cast at this
        linarith
      nlinarith
  · rw [ite_eq_right (by omega : ¬ v.val < n - 1)]
    by_cases hu0 : u.val = 0
    · rw [ite_eq_left hu0]
      nlinarith
    · rw [ite_eq_right hu0, ite_eq_left hu1]
      have : (u.val : ℝ) + 1 ≤ n - 1 := by
        have : u.val + 1 + 1 ≤ n := by omega
        have : ((u.val + 1 + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
        push_cast at this
        linarith
      nlinarith

private theorem catHeight_label (hn : 2 ≤ n) (ε : ℝ) (x : Fin n) :
    catHeight n ε (caterpillarLabel n x).val = 1 + ((n : ℝ) - 2) * ε := by
  have := x.isLt
  have hv : (caterpillarLabel n x).val.val = n - 1 + x.val := rfl
  unfold catHeight
  rw [hv, ite_eq_right (by omega : ¬ (n - 1 + x.val = 0)),
    ite_eq_right (by omega : ¬ (n - 1 + x.val < n - 1))]

/-- The root path of every leaf of the caterpillar has length `1 + (n - 2) ε`. -/
private theorem caterpillar_sum_edgesAbove (hn : 2 ≤ n) (ε : ℝ) (x : Fin n) :
    ∑ e ∈ edgesAbove (caterpillar n) (caterpillarLabel n x).val,
      (catHeight n ε e.2 - catHeight n ε e.1) = 1 + ((n : ℝ) - 2) * ε := by
  rw [sum_edgesAbove_sub (caterpillar_isRootedTree hn), catHeight_label hn]
  simp [catHeight, caterpillarRoot]

private theorem caterpillar_sum_pathEdges (hn : 2 ≤ n) (ε : ℝ) (x : Fin n) :
    ∑ e ∈ pathEdges (caterpillar n) (fun x => (caterpillarLabel n x).val) x,
      (catHeight n ε e.2 - catHeight n ε e.1) = 1 + ((n : ℝ) - 2) * ε := by
  rw [pathEdges_eq_edgesAbove]
  exact caterpillar_sum_edgesAbove hn ε x

private theorem caterpillar_isMolecularClock (hn : 2 ≤ n) (ε : ℝ) (a b : Fin n) :
    rootedPD (caterpillar n) (fun x => (caterpillarLabel n x).val)
        (fun u v => catHeight n ε v - catHeight n ε u) {a} =
      rootedPD (caterpillar n) (fun x => (caterpillarLabel n x).val)
        (fun u v => catHeight n ε v - catHeight n ε u) {b} := by
  rw [rootedPD_singleton, rootedPD_singleton, caterpillar_sum_edgesAbove hn,
    caterpillar_sum_edgesAbove hn]

end Caterpillar

/-! ### Maximal ratios -/

section Ratios

open Digraph Filter Topology

/-- If `g` is continuous at `0` and `g ε ≤ b` for all small `ε > 0`, then `g 0 ≤ b`. -/
private theorem le_of_forall_pos_lt {g : ℝ → ℝ} {b δ : ℝ} (hδ : 0 < δ)
    (hg : ContinuousAt g 0) (h : ∀ ε, 0 < ε → ε < δ → g ε ≤ b) : g 0 ≤ b :=
  le_of_tendsto (hg.tendsto.mono_left nhdsWithin_le_nhds)
    (by filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε using h ε hε.1 hε.2)

private theorem equalSplits_nonneg {V X : Type*} [Fintype V] [Fintype X] [DecidableEq X]
    {G : Digraph V}
    [DecidableRel G.Adj]
    (hbin : ∀ v, (Finset.univ.filter (G.Adj v)).card = 0 ∨
      (Finset.univ.filter (G.Adj v)).card = 2)
    (lab : X → V) {length : V → V → ℝ} (hlen : ∀ u v, G.Adj u v → 0 ≤ length u v) (a : X) :
    0 ≤ esLocal G lab length a := by
  rw [equalSplits_eq_sum_two_pow hbin]
  exact Finset.sum_nonneg fun e he => div_nonneg (hlen _ _ (mem_pathEdges.1 he).1) (by positivity)

private theorem fairProportion_nonneg {V X : Type*} [Fintype V] [Fintype X] {G : Digraph V}
    (lab : X → V) {length : V → V → ℝ} (hlen : ∀ u v, G.Adj u v → 0 ≤ length u v) (a : X) :
    0 ≤ fairProportion G lab length a := by
  rw [fairProportion_eq_sum]
  exact Finset.sum_nonneg fun e he => div_nonneg (hlen _ _ (mem_pathEdges.1 he).1) (by positivity)

variable {n : ℕ}

/-- On the caterpillar with heights `catHeight n ε`, the cherry taxon `n - 1` has
`FP / ES ≥ (1 / (n - 1)) / (2 ^ (2 - n) + (n - 2) ε)`. -/
private theorem caterpillar_fpDivEs_ge (hn : 3 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    (1 / ((n : ℝ) - 1)) / (1 / 2 ^ (n - 2) + ((n : ℝ) - 2) * ε) ≤
      fairProportion (caterpillar n) (fun x => (caterpillarLabel n x).val)
          (fun u v => catHeight n ε v - catHeight n ε u) ⟨n - 1, by omega⟩ /
        esLocal (caterpillar n) (fun x => (caterpillarLabel n x).val)
          (fun u v => catHeight n ε v - catHeight n ε u) ⟨n - 1, by omega⟩ := by
  have hT := caterpillar_isRootedTree (n := n) (by omega)
  set lab := fun x => (caterpillarLabel n x).val
  set len := fun u v => catHeight n ε v - catHeight n ε u
  set c : Fin n := ⟨n - 1, by omega⟩
  have hpos : ∀ u v, (caterpillar n).Adj u v → 0 < len u v :=
    fun u v h => sub_pos.2 (catHeight_lt (by omega) hε h)
  set e₀ : Fin (2 * n - 1) × Fin (2 * n - 1) := (⟨0, by omega⟩, ⟨1, by omega⟩)
  have hadj : (caterpillar n).Adj e₀.1 e₀.2 :=
    ⟨by simp only [e₀]; omega, Or.inl ⟨rfl, by simp only [e₀]; omega⟩⟩
  have he₀ : e₀ ∈ pathEdges (caterpillar n) lab c :=
    mem_pathEdges.2 ⟨hadj, caterpillar_reach_label (i := 1) (by omega) c (by simp [c]; omega)⟩
  have hlen₀ : len e₀.1 e₀.2 = 1 := by
    have h1 : 1 < n - 1 := by omega
    simp [len, e₀, catHeight, h1]
  -- the Fair Proportion index is at least the share of the edge into the spine vertex `1`
  have hd := card_descendantTaxa_lt hT (caterpillar_binary) (caterpillarLabel n) hadj
  have hdpos := (descendantTaxa_nonempty hT (caterpillarLabel n) e₀.2).card_pos
  simp only [Fintype.card_fin] at hd
  have hFP : 1 / ((n : ℝ) - 1) ≤ fairProportion (caterpillar n) lab len c := by
    rw [fairProportion_eq_sum]
    refine le_trans ?_ (Finset.single_le_sum (f := fun e => len e.1 e.2 /
      ((descendantTaxa (caterpillar n) lab e.2).card : ℝ))
      (fun e he => div_nonneg (hpos _ _ (mem_pathEdges.1 he).1).le (Nat.cast_nonneg _)) he₀)
    simp only [hlen₀]
    apply one_div_le_one_div_of_le (by exact_mod_cast hdpos)
    have : ((descendantTaxa (caterpillar n) lab e₀.2).card + 1 : ℝ) ≤ n := by exact_mod_cast hd
    linarith
  -- the Equal Splits index is at most that edge's share plus the rest of the root path
  have hm : (pathVerts (caterpillar n) e₀.2 (lab c)).card = n - 2 := by
    have := caterpillar_card_pathVerts (n := n) (by omega) (n - 3) 1 (by omega)
    rw [show n - 3 + 1 = n - 2 by omega] at this
    rw [show lab c = ⟨2 * n - 2, by omega⟩ from
      Fin.ext (by change n - 1 + (n - 1) = 2 * n - 2; omega)]
    exact this
  have hES : esLocal (caterpillar n) lab len c ≤ 1 / 2 ^ (n - 2) + ((n : ℝ) - 2) * ε := by
    rw [equalSplits_eq_sum_two_pow caterpillar_binary, ← Finset.add_sum_erase _ _ he₀, hm,
      hlen₀]
    have hrest : ∑ e ∈ (pathEdges (caterpillar n) lab c).erase e₀, len e.1 e.2 =
        ((n : ℝ) - 2) * ε := by
      have := caterpillar_sum_pathEdges (n := n) (by omega) ε c
      rw [← Finset.add_sum_erase _ _ he₀] at this
      simp only [len] at hlen₀ ⊢
      linarith
    have hle : ∑ e ∈ (pathEdges (caterpillar n) lab c).erase e₀,
        len e.1 e.2 / 2 ^ (pathVerts (caterpillar n) e.2 (lab c)).card ≤
          ∑ e ∈ (pathEdges (caterpillar n) lab c).erase e₀, len e.1 e.2 := by
      refine Finset.sum_le_sum fun e he => ?_
      have hl := (hpos _ _ (mem_pathEdges.1 (Finset.mem_of_mem_erase he)).1).le
      exact div_le_self hl (one_le_pow₀ (by norm_num))
    linarith
  have hESpos : 0 < esLocal (caterpillar n) lab len c := by
    rw [equalSplits_eq_sum_two_pow caterpillar_binary]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun e => len e.1 e.2 /
      2 ^ (pathVerts (caterpillar n) e.2 (lab c)).card)
      (fun e he => div_nonneg (hpos _ _ (mem_pathEdges.1 he).1).le
        (pow_nonneg zero_le_two _)) he₀)
    simp only [hlen₀]
    positivity
  exact div_le_div₀ (fairProportion_nonneg lab (fun u v h => (hpos u v h).le) c) hFP hESpos hES

/-- On the caterpillar with heights `catHeight n ε`, the taxon `1` has
`ES / FP ≥ (1 / 2) / (1 / (n - 1) + (n - 2) ε)`. -/
private theorem caterpillar_esDivFp_ge (hn : 3 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    (1 / 2) / (1 / ((n : ℝ) - 1) + ((n : ℝ) - 2) * ε) ≤
      esLocal (caterpillar n) (fun x => (caterpillarLabel n x).val)
          (fun u v => catHeight n ε v - catHeight n ε u) ⟨1, by omega⟩ /
        fairProportion (caterpillar n) (fun x => (caterpillarLabel n x).val)
          (fun u v => catHeight n ε v - catHeight n ε u) ⟨1, by omega⟩ := by
  have hT := caterpillar_isRootedTree (n := n) (by omega)
  set lab := fun x => (caterpillarLabel n x).val
  set len := fun u v => catHeight n ε v - catHeight n ε u
  set t : Fin n := ⟨1, by omega⟩
  have hpos : ∀ u v, (caterpillar n).Adj u v → 0 < len u v :=
    fun u v h => sub_pos.2 (catHeight_lt (by omega) hε h)
  set e₀ : Fin (2 * n - 1) × Fin (2 * n - 1) := (⟨0, by omega⟩, ⟨1, by omega⟩)
  have hadj : (caterpillar n).Adj e₀.1 e₀.2 :=
    ⟨by simp only [e₀]; omega, Or.inl ⟨rfl, by simp only [e₀]; omega⟩⟩
  have he₀ : e₀ ∈ pathEdges (caterpillar n) lab t :=
    mem_pathEdges.2 ⟨hadj, caterpillar_reach_label (i := 1) (by omega) t (by simp [t])⟩
  have hlen₀ : len e₀.1 e₀.2 = 1 := by
    have h1 : 1 < n - 1 := by omega
    simp [len, e₀, catHeight, h1]
  -- the Equal Splits index is at least half the length of the edge into the spine vertex `1`
  have hm : (pathVerts (caterpillar n) e₀.2 (lab t)).card = 1 := by
    rw [card_pathVerts_of_adj hT (c := lab t)
      ⟨by simp only [e₀]; omega, Or.inr (Or.inl (by simp [e₀, lab, t, caterpillarLabel]))⟩
      ReflTransGen.refl, pathVerts_self hT]
    rfl
  have hES : 1 / 2 ≤ esLocal (caterpillar n) lab len t := by
    rw [equalSplits_eq_sum_two_pow caterpillar_binary]
    refine le_trans ?_ (Finset.single_le_sum (f := fun e => len e.1 e.2 /
      2 ^ (pathVerts (caterpillar n) e.2 (lab t)).card)
      (fun e he => div_nonneg (hpos _ _ (mem_pathEdges.1 he).1).le
        (pow_nonneg zero_le_two _)) he₀)
    simp only [hlen₀, hm]
    norm_num
  -- the Fair Proportion index is at most `1 / (n - 1)` plus the rest of the root path
  have hd : n - 1 ≤ (descendantTaxa (caterpillar n) lab e₀.2).card := by
    have hsub : (Finset.univ.erase (⟨0, by omega⟩ : Fin n)) ⊆
        descendantTaxa (caterpillar n) lab e₀.2 := by
      intro x hx
      have hx0 : x ≠ ⟨0, by omega⟩ := Finset.ne_of_mem_erase hx
      have : 1 ≤ x.val := by
        by_contra h
        exact hx0 (Fin.ext (by simp; omega))
      classical
      simp only [descendantTaxa, Finset.mem_filter, Finset.mem_univ, true_and]
      exact caterpillar_reach_label (i := 1) (by omega) x this
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      at this
    exact this
  have hFP : fairProportion (caterpillar n) lab len t ≤ 1 / ((n : ℝ) - 1) + ((n : ℝ) - 2) * ε := by
    rw [fairProportion_eq_sum, ← Finset.add_sum_erase _ _ he₀, hlen₀]
    have hrest : ∑ e ∈ (pathEdges (caterpillar n) lab t).erase e₀, len e.1 e.2 =
        ((n : ℝ) - 2) * ε := by
      have := caterpillar_sum_pathEdges (n := n) (by omega) ε t
      rw [← Finset.add_sum_erase _ _ he₀] at this
      simp only [len] at hlen₀ ⊢
      linarith
    have hle : ∑ e ∈ (pathEdges (caterpillar n) lab t).erase e₀,
        len e.1 e.2 / ((descendantTaxa (caterpillar n) lab e.2).card : ℝ) ≤
          ∑ e ∈ (pathEdges (caterpillar n) lab t).erase e₀, len e.1 e.2 := by
      refine Finset.sum_le_sum fun e he => ?_
      have hl := (hpos _ _ (mem_pathEdges.1 (Finset.mem_of_mem_erase he)).1).le
      have h1 := (descendantTaxa_nonempty hT (caterpillarLabel n) e.2).card_pos
      exact div_le_self hl (by exact_mod_cast h1)
    have h1 : 1 / ((descendantTaxa (caterpillar n) lab e₀.2).card : ℝ) ≤ 1 / ((n : ℝ) - 1) := by
      apply one_div_le_one_div_of_le (by
        have : (3 : ℝ) ≤ n := by exact_mod_cast hn
        linarith)
      have : ((n - 1 : ℕ) : ℝ) ≤ (descendantTaxa (caterpillar n) lab e₀.2).card := by
        exact_mod_cast hd
      rw [Nat.cast_sub (by omega)] at this
      simpa using this
    linarith
  have hFPpos : 0 < fairProportion (caterpillar n) lab len t := by
    have : (0 : ℝ) < 1 / 2 := by norm_num
    have hle := equalSplits_le_mul_fairProportion hT caterpillar_binary (caterpillarLabel n)
      (by simp; omega) (fun u v h => (hpos u v h).le) t
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [Fintype.card_fin] at hle
    nlinarith
  exact div_le_div₀ (equalSplits_nonneg caterpillar_binary lab (fun u v h => (hpos u v h).le) t)
    hES hFPpos hFP

private theorem isLUB_fpDivEs (n : ℕ) (hn : 3 ≤ n)
    (adm : ∀ {V : Type} [Fintype V], Digraph V → (Fin n → V) → (V → V → ℝ) → Prop)
    (hadm : ∀ ε : ℝ, 0 < ε → adm (caterpillar n) (fun x => (caterpillarLabel n x).val)
      (fun u v => catHeight n ε v - catHeight n ε u)) :
    IsLUB (gapValues n adm
        (· / ·))
      (2 ^ (n - 2) / ((n : ℝ) - 1)) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  constructor
  · rintro r ⟨V, _, G, _, root, label, length, a, hT, hbin, hpos, -, rfl⟩
    have hle := fairProportion_le_mul_equalSplits hT hbin label (fun u v h => (hpos u v h).le) a
    rw [Fintype.card_fin] at hle
    exact div_le_of_le_mul₀ (equalSplits_nonneg hbin _ (fun u v h => (hpos u v h).le) a)
      (div_nonneg (by positivity) (by linarith)) hle
  · intro b hb
    have key : ∀ ε : ℝ, 0 < ε → ε < 1 →
        (fun ε : ℝ => (1 / ((n : ℝ) - 1)) / (1 / 2 ^ (n - 2) + ((n : ℝ) - 2) * ε)) ε ≤ b := by
      intro ε hε _
      refine le_trans (caterpillar_fpDivEs_ge hn hε) (hb ?_)
      exact ⟨Fin (2 * n - 1), inferInstance, caterpillar n, inferInstance,
        caterpillarRoot n (by omega), caterpillarLabel n,
        fun u v => catHeight n ε v - catHeight n ε u, ⟨n - 1, by omega⟩,
        caterpillar_isRootedTree (by omega), caterpillar_binary,
        fun u v h => sub_pos.2 (catHeight_lt (by omega) hε h), hadm ε hε, rfl⟩
    have hcont : ContinuousAt
        (fun ε : ℝ => (1 / ((n : ℝ) - 1)) / (1 / 2 ^ (n - 2) + ((n : ℝ) - 2) * ε)) 0 :=
      ContinuousAt.div continuousAt_const (by fun_prop) (by simp)
    have h := le_of_forall_pos_lt one_pos hcont key
    simp only [mul_zero, add_zero] at h
    calc 2 ^ (n - 2) / ((n : ℝ) - 1) = (1 / ((n : ℝ) - 1)) / (1 / 2 ^ (n - 2)) := by
          field_simp
      _ ≤ b := h

private theorem isLUB_esDivFp (n : ℕ) (hn : 3 ≤ n)
    (adm : ∀ {V : Type} [Fintype V], Digraph V → (Fin n → V) → (V → V → ℝ) → Prop)
    (hadm : ∀ ε : ℝ, 0 < ε → adm (caterpillar n) (fun x => (caterpillarLabel n x).val)
      (fun u v => catHeight n ε v - catHeight n ε u)) :
    IsLUB (gapValues n adm
        (fun x y => y / x))
      (((n : ℝ) - 1) / 2) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  constructor
  · rintro r ⟨V, _, G, _, root, label, length, a, hT, hbin, hpos, -, rfl⟩
    have hle := equalSplits_le_mul_fairProportion hT hbin label (by simp; omega)
      (fun u v h => (hpos u v h).le) a
    rw [Fintype.card_fin] at hle
    exact div_le_of_le_mul₀ (fairProportion_nonneg _ (fun u v h => (hpos u v h).le) a)
      (div_nonneg (by linarith) (by norm_num)) hle
  · intro b hb
    have key : ∀ ε : ℝ, 0 < ε → ε < 1 →
        (fun ε : ℝ => (1 / 2) / (1 / ((n : ℝ) - 1) + ((n : ℝ) - 2) * ε)) ε ≤ b := by
      intro ε hε _
      refine le_trans (caterpillar_esDivFp_ge hn hε) (hb ?_)
      exact ⟨Fin (2 * n - 1), inferInstance, caterpillar n, inferInstance,
        caterpillarRoot n (by omega), caterpillarLabel n,
        fun u v => catHeight n ε v - catHeight n ε u, ⟨1, by omega⟩,
        caterpillar_isRootedTree (by omega), caterpillar_binary,
        fun u v h => sub_pos.2 (catHeight_lt (by omega) hε h), hadm ε hε, rfl⟩
    have hcont : ContinuousAt
        (fun ε : ℝ => (1 / 2) / (1 / ((n : ℝ) - 1) + ((n : ℝ) - 2) * ε)) 0 := by
      refine ContinuousAt.div continuousAt_const (by fun_prop) ?_
      simp only [mul_zero, add_zero, ne_eq, one_div, inv_eq_zero]
      exact hn1
    have h := le_of_forall_pos_lt one_pos hcont key
    simp only [mul_zero, add_zero] at h
    calc ((n : ℝ) - 1) / 2 = (1 / 2) / (1 / ((n : ℝ) - 1)) := by field_simp
      _ ≤ b := h

/-- **Maximal ratio of Fair Proportion to Equal Splits.** For every $n \ge 3$, the least upper
bound of $FP_T(i)/ES_T(i)$ over rooted binary phylogenetic trees $T$ with $n$ leaves, labelled by
`Fin n`, taxa $i$ and positive edge lengths (`gapValues` with no constraint) is $2^{n-2}/(n-1)$. It
is still $2^{n-2}/(n-1)$ when the edge lengths must also satisfy the molecular clock condition,
written as all taxa having the same rooted phylogenetic diversity (`rootedPD`) as singletons, that
is, all paths from the root to a leaf having the same length. Here a rooted binary phylogenetic tree
is a rooted tree in which every vertex has zero or two children, with its leaves labelled
bijectively by the taxa; $FP_T(i)$ is the Fair Proportion index of the taxon $i$, the sum over the
edges $e$ on the path from the root to the leaf of $i$ of the length of $e$ divided by the number of
leaves below $e$, and $ES_T(i)$ is its Equal Splits index, the same sum with the length of $e$
divided by $2^m$ instead, $m$ being the number of edges between $e$ and the leaf of $i$.

Source: [K. Wicke and M. Steel, *Combinatorial properties of phylogenetic diversity indices*
(Theorem 1, pp. 6–8)][wicke2019combinatorial]. -/
theorem isLUB_fairProportion_div_equalSplits (n : ℕ) (hn : 3 ≤ n) :
    IsLUB (gapValues n (fun _ _ _ => True)
        (· / ·))
      (2 ^ (n - 2) / ((n : ℝ) - 1)) ∧
    IsLUB (gapValues n (fun G label length =>
        ∀ a b, rootedPD G label length {a} = rootedPD G label length {b})
        (· / ·))
      (2 ^ (n - 2) / ((n : ℝ) - 1)) :=
  ⟨isLUB_fpDivEs n hn _ fun _ _ => trivial,
    isLUB_fpDivEs n hn _ fun ε _ => caterpillar_isMolecularClock (by omega) ε⟩

/-- **Maximal ratio of Equal Splits to Fair Proportion.** For every $n \ge 3$, the least upper
bound of $ES_T(i)/FP_T(i)$ over rooted binary phylogenetic trees $T$ with $n$ leaves, labelled by
`Fin n`, taxa $i$ and positive edge lengths (`gapValues` with no constraint) is $(n-1)/2$. It is
still $(n-1)/2$ when the edge lengths must also satisfy the molecular clock condition, written as
all taxa having the same rooted phylogenetic diversity (`rootedPD`) as singletons, that is, all
paths from the root to a leaf having the same length. Here a rooted binary phylogenetic tree is a
rooted tree in which every vertex has zero or two children, with its leaves labelled bijectively by
the taxa; $FP_T(i)$ is the Fair Proportion index of the taxon $i$, the sum over the edges $e$ on the
path from the root to the leaf of $i$ of the length of $e$ divided by the number of leaves below
$e$, and $ES_T(i)$ is its Equal Splits index, the same sum with the length of $e$ divided by $2^m$
instead, $m$ being the number of edges between $e$ and the leaf of $i$.

Source: [K. Wicke and M. Steel, *Combinatorial properties of phylogenetic diversity indices*
(Theorem 1, pp. 6–8)][wicke2019combinatorial]. -/
theorem isLUB_equalSplits_div_fairProportion (n : ℕ) (hn : 3 ≤ n) :
    IsLUB (gapValues n (fun _ _ _ => True)
        (fun x y => y / x))
      (((n : ℝ) - 1) / 2) ∧
    IsLUB (gapValues n (fun G label length =>
        ∀ a b, rootedPD G label length {a} = rootedPD G label length {b})
        (fun x y => y / x))
      (((n : ℝ) - 1) / 2) :=
  ⟨isLUB_esDivFp n hn _ fun _ _ => trivial,
    isLUB_esDivFp n hn _ fun ε _ => caterpillar_isMolecularClock (by omega) ε⟩

end Ratios

/-! ### Maximal differences for a fixed total length -/

section TotalLength

open Digraph Filter Topology

/-- The coefficient `1 / (j + 1) - 1 / 2 ^ j`. -/
private noncomputable def gapCoeff (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1) - 1 / 2 ^ j

private theorem gapCoeff_mono {m k : ℕ} (hmk : m ≤ k) (hk : k ≤ 4) :
    gapCoeff m ≤ gapCoeff k := by
  interval_cases k <;> interval_cases m <;> norm_num [gapCoeff]

private theorem gapCoeff_le_four (m : ℕ) : gapCoeff m ≤ gapCoeff 4 := by
  rcases Nat.lt_or_ge m 7 with hm | hm
  · interval_cases m <;> norm_num [gapCoeff]
  · have hm' : (7 : ℝ) ≤ m := by exact_mod_cast hm
    have h1 : 1 / ((m : ℝ) + 1) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h2 : 0 < 1 / (2 : ℝ) ^ m := by positivity
    have h4 : gapCoeff 4 = 11 / 80 := by norm_num [gapCoeff]
    rw [h4]
    unfold gapCoeff
    linarith

private theorem gapCoeff_le_min {m n : ℕ} (hm : m + 2 ≤ n) :
    gapCoeff m ≤ gapCoeff (min 4 (n - 2)) := by
  rcases le_total (n - 2) 4 with h | h
  · rw [min_eq_right h]
    exact gapCoeff_mono (by omega) h
  · rw [min_eq_left h]
    exact gapCoeff_le_four m

private theorem gapCoeff_min_nonneg (n : ℕ) : 0 ≤ gapCoeff (min 4 (n - 2)) := by
  have h0 : gapCoeff 0 = 0 := by norm_num [gapCoeff]
  exact h0 ▸ gapCoeff_mono (Nat.zero_le _) (min_le_left _ _)

variable {V X : Type*} [Fintype V] [Fintype X] {G : Digraph V} [DecidableRel G.Adj] {root : V}

/-- On a rooted tree whose leaves are labelled, the rooted phylogenetic diversity of all taxa is
the total edge length. -/
private theorem rootedPD_univ (hT : G.IsRootedTree root) (label : X ≃ G.leaves)
    (length : V → V → ℝ) :
    rootedPD G (fun x => (label x).val) length Set.univ =
      ∑ e ∈ Finset.univ.filter (fun e : V × V => G.Adj e.1 e.2), length e.1 e.2 := by
  classical
  unfold rootedPD
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_univ]
  constructor
  · exact fun h => h.1
  · intro h
    obtain ⟨b, hb⟩ := descendantTaxa_nonempty hT label e.2
    exact ⟨h, b, hb⟩

private theorem sum_pathEdges_le_rootedPD (hT : G.IsRootedTree root) (label : X ≃ G.leaves)
    {length : V → V → ℝ} (hlen : ∀ u v, G.Adj u v → 0 ≤ length u v) (a : X) :
    ∑ e ∈ pathEdges G (fun x => (label x).val) a, length e.1 e.2 ≤
      rootedPD G (fun x => (label x).val) length Set.univ := by
  rw [rootedPD_univ hT label]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun e he _ => ?_
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_pathEdges.1 he).1⟩
  · exact hlen _ _ (Finset.mem_filter.1 he).2

/-- A vertex above the leaf of `a` with no vertex between it and that leaf is that leaf. -/
private theorem card_descendantTaxa_eq_one (label : X ≃ G.leaves) (a : X) {w : V}
    (hw : ReflTransGen G.Adj w (label a).val) (hm : (pathVerts G w (label a).val).card = 0) :
    (descendantTaxa G (fun x => (label x).val) w).card = 1 := by
  have hleaf : w = (label a).val := by
    by_contra hne
    have : w ∈ pathVerts G w (label a).val := by
      rw [mem_pathVerts]
      refine ⟨ReflTransGen.refl, ?_⟩
      rcases hw.cases_head with h | ⟨c, hc, hcx⟩
      · exact absurd h hne
      · exact TransGen.head' hc hcx
    have := Finset.card_pos.2 ⟨_, this⟩
    omega
  rw [hleaf, descendantTaxa_label]
  simp

/-- **Upper bound for `FP - ES` by the total length.** -/
private theorem fairProportion_sub_equalSplits_le [DecidableEq X] (hT : G.IsRootedTree root)
    (hbin : ∀ v, (Finset.univ.filter (G.Adj v)).card = 0 ∨
      (Finset.univ.filter (G.Adj v)).card = 2)
    (label : X ≃ G.leaves) {length : V → V → ℝ} (hlen : ∀ u v, G.Adj u v → 0 ≤ length u v)
    (a : X) :
    fairProportion G (fun x => (label x).val) length a -
        esLocal G (fun x => (label x).val) length a ≤
      gapCoeff (min 4 (Fintype.card X - 2)) *
        rootedPD G (fun x => (label x).val) length Set.univ := by
  rw [fairProportion_eq_sum, equalSplits_eq_sum_two_pow hbin, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ e ∈ pathEdges G (fun x => (label x).val) a,
        gapCoeff (min 4 (Fintype.card X - 2)) * length e.1 e.2 := by
        refine Finset.sum_le_sum fun e he => ?_
        obtain ⟨hadj, hreach⟩ := mem_pathEdges.1 he
        have h1 := card_pathVerts_lt hT hbin label a hreach
        have h2 := card_descendantTaxa_lt hT hbin label hadj
        have hl := hlen _ _ hadj
        set d := (descendantTaxa G (fun x => (label x).val) e.2).card
        set m := (pathVerts G e.2 (label a).val).card
        have hc := gapCoeff_le_min (m := m) (n := Fintype.card X) (by omega)
        have hd : 1 / (d : ℝ) ≤ 1 / ((m : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h1)
        calc length e.1 e.2 / d - length e.1 e.2 / 2 ^ m =
              length e.1 e.2 * (1 / d - 1 / 2 ^ m) := by ring
          _ ≤ length e.1 e.2 * gapCoeff m :=
              mul_le_mul_of_nonneg_left (by unfold gapCoeff; linarith) hl
          _ ≤ length e.1 e.2 * gapCoeff (min 4 (Fintype.card X - 2)) :=
              mul_le_mul_of_nonneg_left hc hl
          _ = _ := by ring
    _ = gapCoeff (min 4 (Fintype.card X - 2)) *
          ∑ e ∈ pathEdges G (fun x => (label x).val) a, length e.1 e.2 :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_pathEdges_le_rootedPD hT label hlen a)
        (gapCoeff_min_nonneg _)

/-- **Upper bound for `ES - FP` by the total length.** -/
private theorem equalSplits_sub_fairProportion_le [DecidableEq X] (hT : G.IsRootedTree root)
    (hbin : ∀ v, (Finset.univ.filter (G.Adj v)).card = 0 ∨
      (Finset.univ.filter (G.Adj v)).card = 2)
    (label : X ≃ G.leaves) (hX : 3 ≤ Fintype.card X) {length : V → V → ℝ}
    (hlen : ∀ u v, G.Adj u v → 0 ≤ length u v) (a : X) :
    esLocal G (fun x => (label x).val) length a -
        fairProportion G (fun x => (label x).val) length a ≤
      (1 / 2 - 1 / ((Fintype.card X : ℝ) - 1)) *
        rootedPD G (fun x => (label x).val) length Set.univ := by
  have hN : (3 : ℝ) ≤ Fintype.card X := by exact_mod_cast hX
  have hcoef : 0 ≤ 1 / 2 - 1 / ((Fintype.card X : ℝ) - 1) := by
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  rw [fairProportion_eq_sum, equalSplits_eq_sum_two_pow hbin, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ e ∈ pathEdges G (fun x => (label x).val) a,
        (1 / 2 - 1 / ((Fintype.card X : ℝ) - 1)) * length e.1 e.2 := by
        refine Finset.sum_le_sum fun e he => ?_
        obtain ⟨hadj, hreach⟩ := mem_pathEdges.1 he
        have h2 := card_descendantTaxa_lt hT hbin label hadj
        have hl := hlen _ _ hadj
        set d := (descendantTaxa G (fun x => (label x).val) e.2).card with hd_def
        set m := (pathVerts G e.2 (label a).val).card with hm_def
        rcases Nat.eq_zero_or_pos m with hm0 | hm0
        · have hd1 : d = 1 := card_descendantTaxa_eq_one label a hreach hm0
          rw [hd1, hm0]
          simp only [Nat.cast_one, div_one, pow_zero, sub_self]
          exact mul_nonneg hcoef hl
        · have hdpos : 0 < d := (descendantTaxa_nonempty hT label e.2).card_pos
          have hdN : (d : ℝ) ≤ (Fintype.card X : ℝ) - 1 := by
            have : ((d + 1 : ℕ) : ℝ) ≤ Fintype.card X := by exact_mod_cast h2
            push_cast at this
            linarith
          have h1d : 1 / ((Fintype.card X : ℝ) - 1) ≤ 1 / (d : ℝ) :=
            one_div_le_one_div_of_le (by exact_mod_cast hdpos) hdN
          have h2m : 1 / (2 : ℝ) ^ m ≤ 1 / 2 := by
            apply one_div_le_one_div_of_le (by norm_num)
            calc (2 : ℝ) = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm0
          calc length e.1 e.2 / 2 ^ m - length e.1 e.2 / d =
                length e.1 e.2 * (1 / 2 ^ m - 1 / d) := by ring
            _ ≤ length e.1 e.2 * (1 / 2 - 1 / ((Fintype.card X : ℝ) - 1)) :=
                mul_le_mul_of_nonneg_left (by linarith) hl
            _ = _ := by ring
    _ = (1 / 2 - 1 / ((Fintype.card X : ℝ) - 1)) *
          ∑ e ∈ pathEdges G (fun x => (label x).val) a, length e.1 e.2 :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_pathEdges_le_rootedPD hT label hlen a) hcoef

/-- With at most three taxa, Fair Proportion and Equal Splits agree on a rooted binary tree. -/
private theorem fairProportion_eq_equalSplits_of_card_le_three [DecidableEq X]
    (hT : G.IsRootedTree root)
    (hbin : ∀ v, (Finset.univ.filter (G.Adj v)).card = 0 ∨
      (Finset.univ.filter (G.Adj v)).card = 2)
    (label : X ≃ G.leaves) (hX : Fintype.card X ≤ 3) (length : V → V → ℝ) (a : X) :
    fairProportion G (fun x => (label x).val) length a =
      esLocal G (fun x => (label x).val) length a := by
  rw [fairProportion_eq_sum, equalSplits_eq_sum_two_pow hbin]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨hadj, hreach⟩ := mem_pathEdges.1 he
  have h1 := card_pathVerts_lt hT hbin label a hreach
  have h2 := card_descendantTaxa_lt hT hbin label hadj
  rcases Nat.eq_zero_or_pos (pathVerts G e.2 (label a).val).card with hm0 | hm0
  · rw [card_descendantTaxa_eq_one label a hreach hm0, hm0]
    simp
  · have hm1 : (pathVerts G e.2 (label a).val).card = 1 := by omega
    have hd2 : (descendantTaxa G (fun x => (label x).val) e.2).card = 2 := by omega
    rw [hm1, hd2]
    norm_num

end TotalLength

section TotalLengthCaterpillar

open Digraph Filter Topology

variable {n : ℕ}

/-- The edges of the caterpillar. -/
private noncomputable def catEdges (n : ℕ) : Finset (Fin (2 * n - 1) × Fin (2 * n - 1)) :=
  Finset.univ.filter (fun e => (caterpillar n).Adj e.1 e.2)

private theorem two_le_card_catEdges (hn : 2 ≤ n) : 2 ≤ (catEdges n).card := by
  have hadj : (caterpillar n).Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩ :=
    ⟨by simp only; omega, Or.inr (Or.inl (by simp only; omega))⟩
  obtain ⟨w, hw, hne⟩ := exists_other_child caterpillar_binary hadj
  have hsub : ({(⟨0, by omega⟩, ⟨n - 1, by omega⟩), (⟨0, by omega⟩, w)} :
      Finset (Fin (2 * n - 1) × Fin (2 * n - 1))) ⊆ catEdges n := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩
  have := Finset.card_le_card hsub
  rwa [Finset.card_pair (fun h => hne (congrArg Prod.snd h).symm)] at this

/-- Lengths giving `L - ε` to the edge `e₀` and sharing `ε` equally among the other edges. -/
private noncomputable def catLen (n : ℕ) (e₀ : Fin (2 * n - 1) × Fin (2 * n - 1)) (L ε : ℝ)
    (u v : Fin (2 * n - 1)) : ℝ :=
  if (u, v) = e₀ then L - ε else ε / (((catEdges n).card : ℝ) - 1)

private theorem catLen_pos (hn : 2 ≤ n) {e₀ : Fin (2 * n - 1) × Fin (2 * n - 1)} {L ε : ℝ}
    (hε : 0 < ε) (hεL : ε < L) (u v : Fin (2 * n - 1)) : 0 < catLen n e₀ L ε u v := by
  unfold catLen
  split_ifs
  · linarith
  · have : (2 : ℝ) ≤ (catEdges n).card := by exact_mod_cast two_le_card_catEdges hn
    exact div_pos hε (by linarith)

/-- The edges other than `e₀` have total length `ε`. -/
private theorem catLen_sum_erase (hn : 2 ≤ n) {e₀ : Fin (2 * n - 1) × Fin (2 * n - 1)}
    (he₀ : e₀ ∈ catEdges n) (L ε : ℝ) :
    ∑ e ∈ (catEdges n).erase e₀, catLen n e₀ L ε e.1 e.2 = ε := by
  have h2 := two_le_card_catEdges hn
  have hE : (2 : ℝ) ≤ (catEdges n).card := by exact_mod_cast h2
  have hE1 : ((catEdges n).card : ℝ) - 1 ≠ 0 := by linarith
  rw [Finset.sum_congr rfl (g := fun _ => ε / (((catEdges n).card : ℝ) - 1))
    (fun e he => by simp [catLen, Finset.ne_of_mem_erase he]), Finset.sum_const,
    Finset.card_erase_of_mem he₀, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
  field_simp

private theorem catLen_rootedPD (hn : 2 ≤ n) {e₀ : Fin (2 * n - 1) × Fin (2 * n - 1)}
    (he₀ : e₀ ∈ catEdges n) (L ε : ℝ) :
    rootedPD (caterpillar n) (fun x => (caterpillarLabel n x).val) (catLen n e₀ L ε)
      Set.univ = L := by
  rw [rootedPD_univ (caterpillar_isRootedTree hn), ← catEdges, ← Finset.add_sum_erase _ _ he₀,
    catLen_sum_erase hn he₀]
  simp [catLen]

/-- A lower bound on a sum over the root path that keeps the term of one edge `e₀` and bounds
each other term below by minus the length of its edge. -/
private theorem caterpillar_sum_ge {t : Fin n} {e₀ : Fin (2 * n - 1) × Fin (2 * n - 1)}
    (hn : 2 ≤ n) (he₀ : e₀ ∈ pathEdges (caterpillar n) (fun x => (caterpillarLabel n x).val) t)
    {L ε : ℝ} (hε : 0 < ε) (hεL : ε < L) (f : Fin (2 * n - 1) × Fin (2 * n - 1) → ℝ)
    (hf : ∀ e, -catLen n e₀ L ε e.1 e.2 ≤ f e) :
    f e₀ - ε ≤ ∑ e ∈ pathEdges (caterpillar n) (fun x => (caterpillarLabel n x).val) t, f e := by
  have hsub : (pathEdges (caterpillar n) (fun x => (caterpillarLabel n x).val) t).erase e₀ ⊆
      (catEdges n).erase e₀ :=
    Finset.erase_subset_erase _ fun e he =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_pathEdges.1 he).1⟩
  have he₀' : e₀ ∈ catEdges n :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_pathEdges.1 he₀).1⟩
  have hrest : ∑ e ∈ (pathEdges (caterpillar n) (fun x => (caterpillarLabel n x).val) t).erase e₀,
      catLen n e₀ L ε e.1 e.2 ≤ ε := by
    calc _ ≤ ∑ e ∈ (catEdges n).erase e₀, catLen n e₀ L ε e.1 e.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun e _ _ => (catLen_pos hn hε hεL e.1 e.2).le
      _ = ε := catLen_sum_erase hn he₀' L ε
  rw [← Finset.add_sum_erase _ _ he₀]
  have := Finset.sum_le_sum (s := (pathEdges (caterpillar n)
    (fun x => (caterpillarLabel n x).val) t).erase e₀) fun e _ => hf e
  rw [Finset.sum_neg_distrib] at this
  linarith

/-- On the caterpillar, putting `L - ε` on the edge whose child endpoint is the spine vertex
`n - 1 - k`, `k` edges above the cherry taxon `n - 1`, gives there
`FP - ES ≥ (1 / (k + 1) - 1 / 2 ^ k) (L - ε) - ε`. -/
private theorem caterpillar_fpSubEs_ge {k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 2 ≤ n) {L ε : ℝ}
    (hε : 0 < ε) (hεL : ε < L) :
    gapCoeff k * (L - ε) - ε ≤
      fairProportion (caterpillar n) (fun x => (caterpillarLabel n x).val)
          (catLen n (⟨n - 2 - k, by omega⟩, ⟨n - 1 - k, by omega⟩) L ε) ⟨n - 1, by omega⟩ -
        esLocal (caterpillar n) (fun x => (caterpillarLabel n x).val)
          (catLen n (⟨n - 2 - k, by omega⟩, ⟨n - 1 - k, by omega⟩) L ε) ⟨n - 1, by omega⟩ := by
  have hT := caterpillar_isRootedTree (n := n) (by omega)
  have hadj : (caterpillar n).Adj ⟨n - 2 - k, by omega⟩ ⟨n - 1 - k, by omega⟩ :=
    ⟨by simp only; omega, Or.inl ⟨by simp only; omega, by simp only; omega⟩⟩
  have he₀ : ((⟨n - 2 - k, by omega⟩, ⟨n - 1 - k, by omega⟩) :
      Fin (2 * n - 1) × Fin (2 * n - 1)) ∈
        pathEdges (caterpillar n) (fun x => (caterpillarLabel n x).val) ⟨n - 1, by omega⟩ :=
    mem_pathEdges.2 ⟨hadj, caterpillar_reach_label (i := n - 1 - k) (by omega) _
      (by simp only; omega)⟩
  have hlab : (caterpillarLabel n ⟨n - 1, by omega⟩).val = ⟨2 * n - 2, by omega⟩ :=
    Fin.ext (by change n - 1 + (n - 1) = 2 * n - 2; omega)
  have hm : (pathVerts (caterpillar n) ⟨n - 1 - k, by omega⟩
      (caterpillarLabel n ⟨n - 1, by omega⟩).val).card = k := by
    have := caterpillar_card_pathVerts (n := n) (by omega) (k - 1) (n - 1 - k) (by omega)
    rw [show k - 1 + 1 = k by omega] at this
    rw [hlab]
    exact this
  have hlow : (pathVerts (caterpillar n) ⟨n - 1 - k, by omega⟩
      (caterpillarLabel n ⟨n - 1, by omega⟩).val).card <
        (descendantTaxa (caterpillar n) (fun x => (caterpillarLabel n x).val)
          ⟨n - 1 - k, by omega⟩).card :=
    card_pathVerts_lt hT caterpillar_binary (caterpillarLabel n) _ (mem_pathEdges.1 he₀).2
  have hsub : descendantTaxa (caterpillar n) (fun x => (caterpillarLabel n x).val)
      ⟨n - 1 - k, by omega⟩ ⊆ Finset.univ.filter (fun x : Fin n => ¬ (x : ℕ) < n - 1 - k) := by
    intro x hx
    classical
    simp only [descendantTaxa, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have := caterpillar_reach_ge (j := n - 1 - k) (by omega) hx
    have hxv : (caterpillarLabel n x).val.val = n - 1 + x.val := rfl
    omega
  have hcard := Finset.card_le_card hsub
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun x : Fin n => (x : ℕ) < n - 1 - k)
  rw [Fin.card_filter_val_lt, Finset.card_univ, Fintype.card_fin,
    min_eq_right (by omega : n - 1 - k ≤ n)] at hsplit
  have hd : (descendantTaxa (caterpillar n) (fun x => (caterpillarLabel n x).val)
      ⟨n - 1 - k, by omega⟩).card = k + 1 := by
    omega
  have hlen₀ : catLen n (⟨n - 2 - k, by omega⟩, ⟨n - 1 - k, by omega⟩) L ε
      ⟨n - 2 - k, by omega⟩ ⟨n - 1 - k, by omega⟩ = L - ε := by
    simp [catLen]
  rw [fairProportion_eq_sum, equalSplits_eq_sum_two_pow caterpillar_binary,
    ← Finset.sum_sub_distrib]
  refine le_trans (le_of_eq ?_) (caterpillar_sum_ge (by omega) he₀ hε hεL _ fun e => ?_)
  · simp only [hlen₀, hm, hd, gapCoeff]
    push_cast
    ring
  · have hl := (catLen_pos (n := n)
      (e₀ := (⟨n - 2 - k, by omega⟩, ⟨n - 1 - k, by omega⟩)) (by omega) hε hεL e.1 e.2).le
    have h1 := div_nonneg hl (Nat.cast_nonneg (α := ℝ)
      (descendantTaxa (caterpillar n) (fun x => (caterpillarLabel n x).val) e.2).card)
    have h2 := div_le_self hl (one_le_pow₀ (M₀ := ℝ) (a := 2) (by norm_num)
      (n := (pathVerts (caterpillar n) e.2 (caterpillarLabel n ⟨n - 1, by omega⟩).val).card))
    linarith

/-- On the caterpillar with `n ≥ 3` taxa, putting `L - ε` on the edge into the spine vertex `1`
gives, at the taxon `1`, `ES - FP ≥ (1 / 2 - 1 / (n - 1)) (L - ε) - ε`. -/
private theorem caterpillar_esSubFp_ge (hn : 3 ≤ n) {L ε : ℝ} (hε : 0 < ε) (hεL : ε < L) :
    (1 / 2 - 1 / ((n : ℝ) - 1)) * (L - ε) - ε ≤
      esLocal (caterpillar n) (fun x => (caterpillarLabel n x).val)
          (catLen n (⟨0, by omega⟩, ⟨1, by omega⟩) L ε) ⟨1, by omega⟩ -
        fairProportion (caterpillar n) (fun x => (caterpillarLabel n x).val)
          (catLen n (⟨0, by omega⟩, ⟨1, by omega⟩) L ε) ⟨1, by omega⟩ := by
  have hT := caterpillar_isRootedTree (n := n) (by omega)
  have hadj : (caterpillar n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ :=
    ⟨by simp only; omega, Or.inl ⟨rfl, by simp only; omega⟩⟩
  have he₀ : ((⟨0, by omega⟩, ⟨1, by omega⟩) : Fin (2 * n - 1) × Fin (2 * n - 1)) ∈
      pathEdges (caterpillar n) (fun x => (caterpillarLabel n x).val) ⟨1, by omega⟩ :=
    mem_pathEdges.2 ⟨hadj, caterpillar_reach_label (i := 1) (by omega) _ (by simp)⟩
  have hm : (pathVerts (caterpillar n) ⟨1, by omega⟩
      (caterpillarLabel n ⟨1, by omega⟩).val).card = 1 := by
    rw [card_pathVerts_of_adj hT (c := (caterpillarLabel n ⟨1, by omega⟩).val)
      ⟨by simp only; omega, Or.inr (Or.inl (by simp [caterpillarLabel]))⟩
      ReflTransGen.refl, pathVerts_self hT]
    rfl
  have hup : (descendantTaxa (caterpillar n) (fun x => (caterpillarLabel n x).val)
      ⟨1, by omega⟩).card < Fintype.card (Fin n) :=
    card_descendantTaxa_lt hT caterpillar_binary (caterpillarLabel n) hadj
  rw [Fintype.card_fin] at hup
  have hsub : (Finset.univ.erase (⟨0, by omega⟩ : Fin n)) ⊆
      descendantTaxa (caterpillar n) (fun x => (caterpillarLabel n x).val) ⟨1, by omega⟩ := by
    intro x hx
    have hx0 : x ≠ ⟨0, by omega⟩ := Finset.ne_of_mem_erase hx
    have : 1 ≤ x.val := by
      by_contra h
      exact hx0 (Fin.ext (by simp; omega))
    classical
    simp only [descendantTaxa, Finset.mem_filter, Finset.mem_univ, true_and]
    exact caterpillar_reach_label (i := 1) (by omega) x this
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    at hcard
  have hd : (descendantTaxa (caterpillar n) (fun x => (caterpillarLabel n x).val)
      ⟨1, by omega⟩).card = n - 1 := by
    omega
  have hlen₀ : catLen n (⟨0, by omega⟩, ⟨1, by omega⟩) L ε ⟨0, by omega⟩ ⟨1, by omega⟩ =
      L - ε := by
    simp [catLen]
  rw [fairProportion_eq_sum, equalSplits_eq_sum_two_pow caterpillar_binary,
    ← Finset.sum_sub_distrib]
  refine le_trans (le_of_eq ?_) (caterpillar_sum_ge (by omega) he₀ hε hεL _ fun e => ?_)
  · simp only [hlen₀, hm, hd]
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  · have hl := (catLen_pos (n := n) (e₀ := (⟨0, by omega⟩, ⟨1, by omega⟩)) (by omega) hε hεL
      e.1 e.2).le
    have h1 := div_nonneg hl (pow_nonneg (zero_le_two (α := ℝ))
      (pathVerts (caterpillar n) e.2 (caterpillarLabel n ⟨1, by omega⟩).val).card)
    have h2 := div_le_self hl (by exact_mod_cast (descendantTaxa_nonempty hT
      (caterpillarLabel n) e.2).card_pos : (1 : ℝ) ≤
        ((descendantTaxa (caterpillar n) (fun x => (caterpillarLabel n x).val) e.2).card : ℝ))
    linarith

end TotalLengthCaterpillar

section TotalLengthBounds

open Digraph Filter Topology

private theorem isLUB_fpSubEs_totalLength (n : ℕ) (hn : 2 ≤ n) {L : ℝ} (hL : 0 < L) :
    IsLUB (gapValues n (fun G label length => rootedPD G label length Set.univ = L)
        (· - ·))
      (gapCoeff (min 4 (n - 2)) * L) := by
  constructor
  · rintro r ⟨V, _, G, _, root, label, length, a, hT, hbin, hpos, hL', rfl⟩
    have := fairProportion_sub_equalSplits_le hT hbin label (fun u v h => (hpos u v h).le) a
    rwa [Fintype.card_fin, hL'] at this
  · intro b hb
    rcases Nat.lt_or_ge n 4 with hn4 | hn4
    · have h0 : gapCoeff (min 4 (n - 2)) = 0 := by
        interval_cases n <;> norm_num [gapCoeff]
      rw [h0, zero_mul]
      have hadj : (caterpillar n).Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩ :=
        ⟨by simp only; omega, Or.inr (Or.inl (by simp only; omega))⟩
      have he₀ : ((⟨0, by omega⟩, ⟨n - 1, by omega⟩) : Fin (2 * n - 1) × Fin (2 * n - 1)) ∈
          catEdges n := Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj⟩
      refine hb ⟨Fin (2 * n - 1), inferInstance, caterpillar n, inferInstance,
        caterpillarRoot n (by omega), caterpillarLabel n,
        catLen n (⟨0, by omega⟩, ⟨n - 1, by omega⟩) L (L / 2), ⟨0, by omega⟩,
        caterpillar_isRootedTree hn, caterpillar_binary,
        fun u v _ => catLen_pos hn (by positivity) (by linarith) u v,
        catLen_rootedPD hn he₀ L (L / 2), ?_⟩
      exact (sub_eq_zero.2 (fairProportion_eq_equalSplits_of_card_le_three
        (caterpillar_isRootedTree hn) caterpillar_binary (caterpillarLabel n) (by simp; omega)
        _ _)).symm
    · have hadj : (caterpillar n).Adj ⟨n - 2 - min 4 (n - 2), by omega⟩
          ⟨n - 1 - min 4 (n - 2), by omega⟩ :=
        ⟨by simp only; omega, Or.inl ⟨by simp only; omega, by simp only; omega⟩⟩
      have he₀ : ((⟨n - 2 - min 4 (n - 2), by omega⟩, ⟨n - 1 - min 4 (n - 2), by omega⟩) :
          Fin (2 * n - 1) × Fin (2 * n - 1)) ∈ catEdges n :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj⟩
      have key : ∀ ε : ℝ, 0 < ε → ε < L →
          (fun ε : ℝ => gapCoeff (min 4 (n - 2)) * (L - ε) - ε) ε ≤ b := by
        intro ε hε hεL
        refine le_trans (caterpillar_fpSubEs_ge (n := n) (k := min 4 (n - 2)) (by omega)
          (by omega) hε hεL) (hb ?_)
        exact ⟨Fin (2 * n - 1), inferInstance, caterpillar n, inferInstance,
          caterpillarRoot n (by omega), caterpillarLabel n,
          catLen n (⟨n - 2 - min 4 (n - 2), by omega⟩, ⟨n - 1 - min 4 (n - 2), by omega⟩) L ε,
          ⟨n - 1, by omega⟩, caterpillar_isRootedTree hn, caterpillar_binary,
          fun u v _ => catLen_pos hn hε hεL u v, catLen_rootedPD hn he₀ L ε, rfl⟩
      have h := le_of_forall_pos_lt hL (by fun_prop) key
      simpa using h

private theorem isLUB_esSubFp_totalLength (n : ℕ) (hn : 3 ≤ n) {L : ℝ} (hL : 0 < L) :
    IsLUB (gapValues n (fun G label length => rootedPD G label length Set.univ = L)
        (fun x y => y - x))
      ((1 / 2 - 1 / ((n : ℝ) - 1)) * L) := by
  constructor
  · rintro r ⟨V, _, G, _, root, label, length, a, hT, hbin, hpos, hL', rfl⟩
    have := equalSplits_sub_fairProportion_le hT hbin label (by simp; omega)
      (fun u v h => (hpos u v h).le) a
    rwa [Fintype.card_fin, hL'] at this
  · intro b hb
    have hadj : (caterpillar n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ :=
      ⟨by simp only; omega, Or.inl ⟨rfl, by simp only; omega⟩⟩
    have he₀ : ((⟨0, by omega⟩, ⟨1, by omega⟩) : Fin (2 * n - 1) × Fin (2 * n - 1)) ∈
        catEdges n := Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj⟩
    have key : ∀ ε : ℝ, 0 < ε → ε < L →
        (fun ε : ℝ => (1 / 2 - 1 / ((n : ℝ) - 1)) * (L - ε) - ε) ε ≤ b := by
      intro ε hε hεL
      refine le_trans (caterpillar_esSubFp_ge hn hε hεL) (hb ?_)
      exact ⟨Fin (2 * n - 1), inferInstance, caterpillar n, inferInstance,
        caterpillarRoot n (by omega), caterpillarLabel n,
        catLen n (⟨0, by omega⟩, ⟨1, by omega⟩) L ε, ⟨1, by omega⟩,
        caterpillar_isRootedTree (by omega), caterpillar_binary,
        fun u v _ => catLen_pos (by omega) hε hεL u v, catLen_rootedPD (by omega) he₀ L ε, rfl⟩
    have h := le_of_forall_pos_lt hL (by fun_prop) key
    simpa using h

/-- **Maximal difference of Fair Proportion and Equal Splits for a fixed total length.** For every
$L > 0$ and every $n \ge 2$, the least upper bound of $FP_T(i) - ES_T(i)$ over rooted binary
phylogenetic trees $T$ with $n$ leaves, labelled by `Fin n`, taxa $i$ and positive edge lengths of
total length $L$ is $\lambda_n L$, with $\lambda_2 = \lambda_3 = 0$, $\lambda_4 = 1/12$,
$\lambda_5 = 1/8$ and $\lambda_n = 11/80$ for every $n \ge 6$. The total length is written as the
rooted phylogenetic diversity (`rootedPD`) of all taxa, which on these trees is the sum of all edge
lengths, as every edge lies above a leaf. Here a rooted binary phylogenetic tree is a rooted tree in
which every vertex has zero or two children, with its leaves labelled bijectively by the taxa;
$FP_T(i)$ is the Fair Proportion index of the taxon $i$, the sum over the edges $e$ on the path from
the root to the leaf of $i$ of the length of $e$ divided by the number of leaves below $e$, and
$ES_T(i)$ is its Equal Splits index, the same sum with the length of $e$ divided by $2^m$ instead,
$m$ being the number of edges between $e$ and the leaf of $i$.

Source: [K. Wicke and M. Steel, *Combinatorial properties of phylogenetic diversity indices*
(Theorem 3 (i), pp. 12–14)][wicke2019combinatorial]. -/
theorem isLUB_fairProportion_sub_equalSplits_totalLength {L : ℝ} (hL : 0 < L) :
    IsLUB (gapValues 2 (fun G label length => rootedPD G label length Set.univ = L)
        (· - ·))
      0 ∧
    IsLUB (gapValues 3 (fun G label length => rootedPD G label length Set.univ = L)
        (· - ·))
      0 ∧
    IsLUB (gapValues 4 (fun G label length => rootedPD G label length Set.univ = L)
        (· - ·))
      (1 / 12 * L) ∧
    IsLUB (gapValues 5 (fun G label length => rootedPD G label length Set.univ = L)
        (· - ·))
      (1 / 8 * L) ∧
    ∀ n : ℕ, 6 ≤ n →
      IsLUB (gapValues n (fun G label length => rootedPD G label length Set.univ = L)
          (· - ·))
        (11 / 80 * L) := by
  refine ⟨?_, ?_, ?_, ?_, fun n hn => ?_⟩
  · convert isLUB_fpSubEs_totalLength 2 le_rfl hL using 1
    norm_num [gapCoeff]
  · convert isLUB_fpSubEs_totalLength 3 (by norm_num) hL using 1
    norm_num [gapCoeff]
  · convert isLUB_fpSubEs_totalLength 4 (by norm_num) hL using 1
    norm_num [gapCoeff]
  · convert isLUB_fpSubEs_totalLength 5 (by norm_num) hL using 1
    norm_num [gapCoeff]
  · convert isLUB_fpSubEs_totalLength n (by omega) hL using 1
    rw [min_eq_left (by omega)]
    norm_num [gapCoeff]

/-- **Maximal difference of Equal Splits and Fair Proportion for a fixed total length.** For every
$L > 0$ and every $n \ge 3$, the least upper bound of $ES_T(i) - FP_T(i)$ over rooted binary
phylogenetic trees $T$ with $n$ leaves, labelled by `Fin n`, taxa $i$ and positive edge lengths of
total length $L$ is $\left(\frac12 - \frac{1}{n-1}\right) L$. The total length is written as the
rooted phylogenetic diversity (`rootedPD`) of all taxa, which on these trees is the sum of all edge
lengths, as every edge lies above a leaf. Here a rooted binary phylogenetic tree is a rooted tree in
which every vertex has zero or two children, with its leaves labelled bijectively by the taxa;
$FP_T(i)$ is the Fair Proportion index of the taxon $i$, the sum over the edges $e$ on the path from
the root to the leaf of $i$ of the length of $e$ divided by the number of leaves below $e$, and
$ES_T(i)$ is its Equal Splits index, the same sum with the length of $e$ divided by $2^m$ instead,
$m$ being the number of edges between $e$ and the leaf of $i$.

Source: [K. Wicke and M. Steel, *Combinatorial properties of phylogenetic diversity indices*
(Theorem 3 (i), pp. 12–14)][wicke2019combinatorial]. -/
theorem isLUB_equalSplits_sub_fairProportion_totalLength {L : ℝ} (hL : 0 < L) (n : ℕ)
    (hn : 3 ≤ n) :
    IsLUB (gapValues n (fun G label length => rootedPD G label length Set.univ = L)
        (fun x y => y - x))
      ((1 / 2 - 1 / ((n : ℝ) - 1)) * L) :=
  isLUB_esSubFp_totalLength n hn hL

end TotalLengthBounds

/-! ### Maximal differences for a fixed longest edge -/

section MaxLength

open Digraph Filter Topology

private theorem gapCoeff_nonneg (j : ℕ) : 0 ≤ gapCoeff j := by
  unfold gapCoeff
  rw [sub_nonneg]
  apply one_div_le_one_div_of_le (by positivity)
  have : ((j + 1 : ℕ) : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast j.lt_two_pow_self
  push_cast at this
  exact this

/-- Mathlib's `geom_sum_inv` at `2`. -/
private theorem sum_range_one_div_two_pow (k : ℕ) :
    ∑ j ∈ Finset.range k, (1 : ℝ) / 2 ^ j = 2 - 2 / 2 ^ k := by
  simpa [inv_pow, div_eq_mul_inv, mul_comm, show (2 : ℝ) - 1 = 1 by norm_num] using
    geom_sum_inv (x := (2 : ℝ)) (by norm_num) (by norm_num) k

variable {V X : Type*} [Fintype V] [Fintype X] {G : Digraph V} [DecidableRel G.Adj] {root : V}

omit [Fintype X] [DecidableRel G.Adj] in
/-- Going down the path towards `x` strictly decreases the number of vertices left. -/
private theorem card_pathVerts_lt_of_transGen (hT : G.IsRootedTree root) {w w' x : V}
    (hww' : TransGen G.Adj w w') (hw'x : ReflTransGen G.Adj w' x) :
    (pathVerts G w' x).card < (pathVerts G w x).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset fun v hv => ?_]
  · refine ⟨w, mem_pathVerts.2 ⟨ReflTransGen.refl, TransGen.trans_left hww' hw'x⟩, ?_⟩
    rw [mem_pathVerts]
    rintro ⟨hw'w, -⟩
    exact hT.1 w (TransGen.trans_left hww' hw'w)
  · rw [mem_pathVerts] at hv ⊢
    exact ⟨hww'.to_reflTransGen.trans hv.1, hv.2⟩

omit [DecidableRel G.Adj] in
/-- Distinct edges on a root path have distinct numbers of vertices below them. -/
private theorem card_pathVerts_injOn (hT : G.IsRootedTree root) (lab : X → V) (a : X) :
    Set.InjOn (fun e : V × V => (pathVerts G e.2 (lab a)).card) (pathEdges G lab a) := by
  intro e he e' he' h
  simp only at h
  obtain ⟨hadj, hreach⟩ := mem_pathEdges.1 he
  obtain ⟨hadj', hreach'⟩ := mem_pathEdges.1 he'
  have h2 : e.2 = e'.2 := by
    rcases ancestors_comparable hT hreach hreach' with h1 | h1
    · rcases reflTransGen_iff_eq_or_transGen.1 h1 with h1 | h1
      · exact h1.symm
      · exact absurd h (card_pathVerts_lt_of_transGen hT h1 hreach').ne'
    · rcases reflTransGen_iff_eq_or_transGen.1 h1 with h1 | h1
      · exact h1
      · exact absurd h (card_pathVerts_lt_of_transGen hT h1 hreach).ne
  exact Prod.ext (parent_unique hT hadj (h2 ▸ hadj')) h2

/-- A sum over a root path of a nonnegative function of the number of vertices below each edge
is at most its sum over `0, …, n - 2`. -/
private theorem sum_pathEdges_le_sum_range (hT : G.IsRootedTree root)
    (hbin : ∀ v, (Finset.univ.filter (G.Adj v)).card = 0 ∨
      (Finset.univ.filter (G.Adj v)).card = 2)
    (label : X ≃ G.leaves) (a : X) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) :
    ∑ e ∈ pathEdges G (fun x => (label x).val) a, f (pathVerts G e.2 (label a).val).card ≤
      ∑ j ∈ Finset.range (Fintype.card X - 1), f j := by
  classical
  rw [← Finset.sum_image (card_pathVerts_injOn hT _ a)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => hf j
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hj
  obtain ⟨hadj, hreach⟩ := mem_pathEdges.1 he
  have h1 := card_pathVerts_lt hT hbin label a hreach
  have h2 := card_descendantTaxa_lt hT hbin label hadj
  exact Finset.mem_range.2 (by omega)

/-- **Upper bound for `FP - ES` by the longest edge.** -/
private theorem fairProportion_sub_equalSplits_le_maxLength [DecidableEq X]
    (hT : G.IsRootedTree root)
    (hbin : ∀ v, (Finset.univ.filter (G.Adj v)).card = 0 ∨
      (Finset.univ.filter (G.Adj v)).card = 2)
    (label : X ≃ G.leaves) {length : V → V → ℝ} {lmax : ℝ} (hl : 0 ≤ lmax)
    (hlen : ∀ u v, G.Adj u v → 0 ≤ length u v) (hmax : ∀ u v, G.Adj u v → length u v ≤ lmax)
    (a : X) :
    fairProportion G (fun x => (label x).val) length a -
        esLocal G (fun x => (label x).val) length a ≤
      lmax * ∑ j ∈ Finset.range (Fintype.card X - 1), gapCoeff j := by
  rw [fairProportion_eq_sum, equalSplits_eq_sum_two_pow hbin, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun e he => ?_)
    (sum_pathEdges_le_sum_range hT hbin label a (fun j => lmax * gapCoeff j)
      fun j => mul_nonneg hl (gapCoeff_nonneg j))
  obtain ⟨hadj, hreach⟩ := mem_pathEdges.1 he
  have h1 := card_pathVerts_lt hT hbin label a hreach
  set d := (descendantTaxa G (fun x => (label x).val) e.2).card
  set m := (pathVerts G e.2 (label a).val).card
  have hd : 1 / (d : ℝ) ≤ 1 / ((m : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h1)
  have hg := gapCoeff_nonneg m
  have hl0 := hlen _ _ hadj
  have hlm := hmax _ _ hadj
  calc length e.1 e.2 / d - length e.1 e.2 / 2 ^ m = length e.1 e.2 * (1 / d - 1 / 2 ^ m) := by
        ring
    _ ≤ length e.1 e.2 * gapCoeff m :=
        mul_le_mul_of_nonneg_left (by unfold gapCoeff; linarith) hl0
    _ ≤ lmax * gapCoeff m := mul_le_mul_of_nonneg_right hlm hg

/-- **Upper bound for `ES - FP` by the longest edge.** -/
private theorem equalSplits_sub_fairProportion_le_maxLength [DecidableEq X]
    (hT : G.IsRootedTree root)
    (hbin : ∀ v, (Finset.univ.filter (G.Adj v)).card = 0 ∨
      (Finset.univ.filter (G.Adj v)).card = 2)
    (label : X ≃ G.leaves) (hX : 2 ≤ Fintype.card X) {length : V → V → ℝ} {lmax : ℝ}
    (hl : 0 ≤ lmax) (hlen : ∀ u v, G.Adj u v → 0 ≤ length u v)
    (hmax : ∀ u v, G.Adj u v → length u v ≤ lmax) (a : X) :
    esLocal G (fun x => (label x).val) length a -
        fairProportion G (fun x => (label x).val) length a ≤
      lmax * (1 - 2 / 2 ^ (Fintype.card X - 1)) := by
  rw [fairProportion_eq_sum, equalSplits_eq_sum_two_pow hbin, ← Finset.sum_sub_distrib]
  have hg : ∀ j : ℕ, 0 ≤ lmax * (if j = 0 then 0 else 1 / (2 : ℝ) ^ j) := fun j =>
    mul_nonneg hl (by split_ifs <;> positivity)
  refine le_trans (Finset.sum_le_sum fun e he => ?_)
    (le_trans (sum_pathEdges_le_sum_range hT hbin label a _ hg) (le_of_eq ?_))
  · obtain ⟨hadj, hreach⟩ := mem_pathEdges.1 he
    set d := (descendantTaxa G (fun x => (label x).val) e.2).card
    set m := (pathVerts G e.2 (label a).val).card with hm_def
    have hl0 := hlen _ _ hadj
    have hlm := hmax _ _ hadj
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · have hd1 : d = 1 := card_descendantTaxa_eq_one label a hreach hm0
      simp only [hd1, hm0, ite_true, Nat.cast_one, div_one, pow_zero, sub_self, mul_zero,
        le_refl]
    · rw [ite_eq_right (by omega : ¬ m = 0)]
      have hdpos : (0 : ℝ) < d := by
        exact_mod_cast (descendantTaxa_nonempty hT label e.2).card_pos
      have h1 : 0 ≤ length e.1 e.2 / d := div_nonneg hl0 hdpos.le
      have h2 : length e.1 e.2 / 2 ^ m ≤ lmax * (1 / 2 ^ m) := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right hlm (by positivity)
      linarith
  · rw [← Finset.mul_sum]
    congr 1
    obtain ⟨k, hk⟩ : ∃ k, Fintype.card X - 1 = k + 1 := ⟨Fintype.card X - 2, by omega⟩
    rw [hk, Finset.sum_range_succ', ite_eq_left rfl, add_zero]
    simp only [Nat.add_one_ne_zero, ite_false]
    have := sum_range_one_div_two_pow (k + 1)
    rw [Finset.sum_range_succ'] at this
    simp only [pow_zero, div_one] at this
    linarith

end MaxLength

section MaxLengthCaterpillar

open Digraph Filter Topology

variable {n : ℕ}

/-- The spine vertex `j ≥ 1` of the caterpillar lies above exactly `n - j` taxa. -/
private theorem caterpillar_card_descendantTaxa {j : ℕ} (hj1 : 1 ≤ j) (hj : j + 2 ≤ n) :
    (descendantTaxa (caterpillar n) (fun x => (caterpillarLabel n x).val)
      ⟨j, by omega⟩).card = n - j := by
  have hT := caterpillar_isRootedTree (n := n) (by omega)
  have hlab : (caterpillarLabel n ⟨n - 1, by omega⟩).val = ⟨2 * n - 2, by omega⟩ :=
    Fin.ext (by change n - 1 + (n - 1) = 2 * n - 2; omega)
  have hm : (pathVerts (caterpillar n) ⟨j, by omega⟩
      (caterpillarLabel n ⟨n - 1, by omega⟩).val).card = n - 1 - j := by
    rw [hlab, caterpillar_card_pathVerts (n := n) (by omega) (n - 2 - j) j (by omega)]
    omega
  have hlow := card_pathVerts_lt hT caterpillar_binary (caterpillarLabel n) ⟨n - 1, by omega⟩
    (caterpillar_reach_label (n := n) (i := j) (by omega) ⟨n - 1, by omega⟩ (by simp only; omega))
  rw [hm] at hlow
  have hsub : descendantTaxa (caterpillar n) (fun x => (caterpillarLabel n x).val)
      ⟨j, by omega⟩ ⊆ Finset.univ.filter (fun x : Fin n => ¬ (x : ℕ) < j) := by
    intro x hx
    classical
    simp only [descendantTaxa, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have := caterpillar_reach_ge (j := j) (by omega) hx
    have hxv : (caterpillarLabel n x).val.val = n - 1 + x.val := rfl
    omega
  have hcard := Finset.card_le_card hsub
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun x : Fin n => (x : ℕ) < j)
  rw [Fin.card_filter_val_lt, Finset.card_univ, Fintype.card_fin,
    min_eq_right (by omega : j ≤ n)] at hsplit
  omega

/-- On the caterpillar with every edge of length `lmax`, the cherry taxon has
`FP - ES = lmax ∑_{j < n - 1} (1 / (j + 1) - 1 / 2 ^ j)`. -/
private theorem caterpillar_fpSubEs_maxLength (hn : 2 ≤ n) {lmax : ℝ} (hl : 0 ≤ lmax) :
    lmax * ∑ j ∈ Finset.range (n - 1), gapCoeff j ≤
      fairProportion (caterpillar n) (fun x => (caterpillarLabel n x).val) (fun _ _ => lmax)
          ⟨n - 1, by omega⟩ -
        esLocal (caterpillar n) (fun x => (caterpillarLabel n x).val) (fun _ _ => lmax)
          ⟨n - 1, by omega⟩ := by
  classical
  have hT := caterpillar_isRootedTree (n := n) hn
  set c : Fin n := ⟨n - 1, by omega⟩
  have hlab : (caterpillarLabel n c).val = ⟨2 * n - 2, by omega⟩ :=
    Fin.ext (by change n - 1 + (n - 1) = 2 * n - 2; omega)
  -- every edge on the path of `c` has `d = m + 1`
  have hdm : ∀ e ∈ pathEdges (caterpillar n) (fun x => (caterpillarLabel n x).val) c,
      (descendantTaxa (caterpillar n) (fun x => (caterpillarLabel n x).val) e.2).card =
        (pathVerts (caterpillar n) e.2 (caterpillarLabel n c).val).card + 1 := by
    rintro ⟨u, ⟨j, hj⟩⟩ he
    obtain ⟨hadj, hreach⟩ := mem_pathEdges.1 he
    simp only at hadj hreach ⊢
    by_cases hleaf : n - 1 ≤ j
    · -- the child endpoint is a leaf, hence the leaf of `c`
      have heq : (⟨j, hj⟩ : Fin (2 * n - 1)) = (caterpillarLabel n c).val := by
        rcases hreach.cases_head with h | ⟨w, hw, -⟩
        · exact h
        · exact absurd hw.1 (by simp only; omega)
      have hm0 : (pathVerts (caterpillar n) ⟨j, hj⟩ (caterpillarLabel n c).val).card = 0 := by
        rw [heq, pathVerts_self hT]
        rfl
      rw [card_descendantTaxa_eq_one (caterpillarLabel n) c hreach hm0, hm0]
    · -- the child endpoint is a spine vertex `j ≥ 1`
      have hj1 : 1 ≤ j := by
        omega
      have hd := caterpillar_card_descendantTaxa (n := n) (j := j) hj1 (by omega)
      have hm : (pathVerts (caterpillar n) ⟨j, hj⟩ (caterpillarLabel n c).val).card =
          n - 1 - j := by
        rw [hlab, caterpillar_card_pathVerts (n := n) hn (n - 2 - j) j (by omega)]
        omega
      rw [hd, hm]
      omega
  -- the numbers of vertices below the path edges are `0, …, n - 2`
  have hrange : Finset.range (n - 1) ⊆
      (pathEdges (caterpillar n) (fun x => (caterpillarLabel n x).val) c).image
        (fun e => (pathVerts (caterpillar n) e.2 (caterpillarLabel n c).val).card) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_image]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · refine ⟨(⟨n - 2, by omega⟩, (caterpillarLabel n c).val), mem_pathEdges.2
        ⟨?_, ReflTransGen.refl⟩, by simp only; rw [pathVerts_self hT]; rfl⟩
      rw [hlab]
      exact ⟨by simp only; omega, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
    · refine ⟨(⟨n - 2 - j, by omega⟩, ⟨n - 1 - j, by omega⟩), mem_pathEdges.2
        ⟨⟨by simp only; omega, Or.inl ⟨by simp only; omega, by simp only; omega⟩⟩,
          caterpillar_reach_label (i := n - 1 - j) (by omega) c (by simp only [c]; omega)⟩, ?_⟩
      simp only
      rw [hlab, caterpillar_card_pathVerts (n := n) hn (j - 1) (n - 1 - j) (by omega)]
      omega
  rw [fairProportion_eq_sum, equalSplits_eq_sum_two_pow caterpillar_binary,
    ← Finset.sum_sub_distrib]
  have hterm : ∀ e ∈ pathEdges (caterpillar n) (fun x => (caterpillarLabel n x).val) c,
      lmax / ((descendantTaxa (caterpillar n) (fun x => (caterpillarLabel n x).val) e.2).card :
        ℝ) - lmax / 2 ^ (pathVerts (caterpillar n) e.2 (caterpillarLabel n c).val).card =
      lmax * gapCoeff (pathVerts (caterpillar n) e.2 (caterpillarLabel n c).val).card := by
    intro e he
    rw [hdm e he]
    unfold gapCoeff
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    ← Finset.sum_image (f := gapCoeff) (card_pathVerts_injOn hT _ c)]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hrange
    fun j _ _ => gapCoeff_nonneg j) hl

end MaxLengthCaterpillar

section MaxLengthBounds

open Digraph Filter Topology

private theorem sum_gapCoeff (k : ℕ) :
    ∑ j ∈ Finset.range k, gapCoeff j = (harmonic k : ℝ) - 2 + 2 / 2 ^ k := by
  unfold gapCoeff
  rw [Finset.sum_sub_distrib, sum_range_one_div_two_pow]
  have : (harmonic k : ℝ) = ∑ j ∈ Finset.range k, 1 / ((j : ℝ) + 1) := by
    simp [harmonic]
  rw [this]
  ring

private theorem tendsto_sum_gapCoeff (lmax : ℝ) :
    Tendsto (fun n : ℕ => lmax * ∑ j ∈ Finset.range (n - 1), gapCoeff j -
      lmax * (Real.log n + Real.eulerMascheroniConstant - 2)) atTop (𝓝 0) := by
  have h1 := Real.tendsto_harmonic_sub_log
  have h2 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h3 : Tendsto (fun n : ℕ => (2 : ℝ) / 2 ^ (n - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_sub_atTop_nat 1))
  have key := (((h1.sub_const Real.eulerMascheroniConstant).sub h2).add h3).const_mul lmax
  rw [sub_self, zero_sub, neg_zero, zero_add, mul_zero] at key
  refine key.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, sum_gapCoeff, harmonic_succ]
  push_cast
  ring

/-- **Maximal difference of Fair Proportion and Equal Splits for a fixed longest edge.** For every
$l_{\max} > 0$ and every $n \ge 2$, the values of $FP_T(i) - ES_T(i)$ over rooted binary
phylogenetic trees $T$ with $n$ leaves, labelled by `Fin n`, taxa $i$ and positive edge lengths at
most $l_{\max}$, some edge having length exactly $l_{\max}$, have the greatest element

$$l_{\max} \sum_{j=0}^{n-2} \left(\frac{1}{j+1} - \frac{1}{2^j}\right).$$

Here a rooted binary phylogenetic tree is a rooted tree in which every vertex has zero or two
children, with its leaves labelled bijectively by the taxa; $FP_T(i)$ is the Fair Proportion index
of the taxon $i$, the sum over the edges $e$ on the path from the root to the leaf of $i$ of the
length of $e$ divided by the number of leaves below $e$, and $ES_T(i)$ is its Equal Splits index,
the same sum with the length of $e$ divided by $2^m$ instead, $m$ being the number of edges between
$e$ and the leaf of $i$.

Source: [K. Wicke and M. Steel, *Combinatorial properties of phylogenetic diversity indices*
(proof of Theorem 2 (i)(a), pp. 9–11, stated there for $n \ge 4$, with the remark before it, p. 9,
that the gap is $0$ for $n = 2, 3$)][wicke2019combinatorial]. -/
theorem isGreatest_fairProportion_sub_equalSplits_maxLength {lmax : ℝ} (hl : 0 < lmax) (n : ℕ)
    (hn : 2 ≤ n) :
    IsGreatest (gapValues n (fun G _ length => (∀ u v, G.Adj u v → length u v ≤ lmax) ∧
        ∃ u v, G.Adj u v ∧ length u v = lmax) (· - ·))
      (lmax * ∑ j ∈ Finset.range (n - 1), (1 / ((j : ℝ) + 1) - 1 / 2 ^ j)) := by
  constructor
  · have hadj : (caterpillar n).Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩ :=
      ⟨by simp only; omega, Or.inr (Or.inl (by simp only; omega))⟩
    refine ⟨Fin (2 * n - 1), inferInstance, caterpillar n, inferInstance,
      caterpillarRoot n (by omega), caterpillarLabel n, fun _ _ => lmax, ⟨n - 1, by omega⟩,
      caterpillar_isRootedTree hn, caterpillar_binary, fun _ _ _ => hl,
      ⟨fun _ _ _ => le_rfl, _, _, hadj, rfl⟩, ?_⟩
    have hup := fairProportion_sub_equalSplits_le_maxLength (caterpillar_isRootedTree hn)
      caterpillar_binary (caterpillarLabel n) hl.le (fun _ _ _ => hl.le) (fun _ _ _ => le_rfl)
      ⟨n - 1, by omega⟩
    rw [Fintype.card_fin] at hup
    exact le_antisymm (caterpillar_fpSubEs_maxLength hn hl.le) hup
  · rintro r ⟨V, _, G, _, root, label, length, a, hT, hbin, hpos, ⟨hmax, -⟩, rfl⟩
    have := fairProportion_sub_equalSplits_le_maxLength hT hbin label hl.le
      (fun u v h => (hpos u v h).le) hmax a
    rwa [Fintype.card_fin] at this

/-- **Asymptotics of the maximal difference for a fixed longest edge.** For every $l_{\max} > 0$,
the least upper bounds $\Delta_n(FP - ES; l_{\max})$ of $FP_T(i) - ES_T(i)$ over rooted binary
phylogenetic trees $T$ with $n$ leaves, labelled by `Fin n`, taxa $i$ and positive edge lengths at
most $l_{\max}$, some edge having length exactly $l_{\max}$, exist for every $n \ge 4$, and

$$\Delta_n(FP - ES; l_{\max}) - l_{\max}(\ln n + \gamma - 2) \to 0 \quad (n \to \infty),$$

where $\gamma$ is the Euler–Mascheroni constant (`Real.eulerMascheroniConstant`). Here a rooted
binary phylogenetic tree is a rooted tree in which every vertex has zero or two children, with its
leaves labelled bijectively by the taxa; $FP_T(i)$ is the Fair Proportion index of the taxon $i$,
the sum over the edges $e$ on the path from the root to the leaf of $i$ of the length of $e$ divided
by the number of leaves below $e$, and $ES_T(i)$ is its Equal Splits index, the same sum with the
length of $e$ divided by $2^m$ instead, $m$ being the number of edges between $e$ and the leaf of
$i$.

Source: [K. Wicke and M. Steel, *Combinatorial properties of phylogenetic diversity indices*
(Theorem 2 (i)(a), pp. 9–11)][wicke2019combinatorial]. -/
theorem exists_isLUB_fairProportion_sub_equalSplits_maxLength {lmax : ℝ} (hl : 0 < lmax) :
    ∃ Δ : ℕ → ℝ, (∀ n : ℕ, 4 ≤ n →
        IsLUB (gapValues n (fun G _ length => (∀ u v, G.Adj u v → length u v ≤ lmax) ∧
          ∃ u v, G.Adj u v ∧ length u v = lmax) (· - ·)) (Δ n)) ∧
      Tendsto (fun n : ℕ => Δ n - lmax * (Real.log n + Real.eulerMascheroniConstant - 2))
        atTop (𝓝 0) :=
  ⟨fun n => lmax * ∑ j ∈ Finset.range (n - 1), (1 / ((j : ℝ) + 1) - 1 / 2 ^ j),
    fun n hn => (isGreatest_fairProportion_sub_equalSplits_maxLength hl n (by omega)).isLUB,
    tendsto_sum_gapCoeff lmax⟩

/-- **Difference of Equal Splits and Fair Proportion for a fixed longest edge.** For every
$l_{\max} > 0$ and every $n \ge 2$, the least upper bound of $ES_T(i) - FP_T(i)$ over rooted binary
phylogenetic trees $T$ with $n$ leaves, labelled by `Fin n`, taxa $i$ and positive edge lengths at
most $l_{\max}$, some edge having length exactly $l_{\max}$, exists and is less than $l_{\max}$.
Here a rooted binary phylogenetic tree is a rooted tree in which every vertex has zero or two
children, with its leaves labelled bijectively by the taxa; $FP_T(i)$ is the Fair Proportion index
of the taxon $i$, the sum over the edges $e$ on the path from the root to the leaf of $i$ of the
length of $e$ divided by the number of leaves below $e$, and $ES_T(i)$ is its Equal Splits index,
the same sum with the length of $e$ divided by $2^m$ instead, $m$ being the number of edges between
$e$ and the leaf of $i$.

Source: [K. Wicke and M. Steel, *Combinatorial properties of phylogenetic diversity indices*
(Theorem 2 (i)(b), p. 9, stated there for $n \ge 4$, with the remark before it that the gap is $0$
for $n = 2, 3$; its proof, p. 11)][wicke2019combinatorial]. -/
theorem exists_isLUB_equalSplits_sub_fairProportion_maxLength_lt {lmax : ℝ} (hl : 0 < lmax)
    (n : ℕ) (hn : 2 ≤ n) :
    ∃ Δ : ℝ, IsLUB (gapValues n (fun G _ length => (∀ u v, G.Adj u v → length u v ≤ lmax) ∧
        ∃ u v, G.Adj u v ∧ length u v = lmax) (fun x y => y - x)) Δ ∧ Δ < lmax := by
  set S := gapValues n (fun G _ length => (∀ u v, G.Adj u v → length u v ≤ lmax) ∧
    ∃ u v, G.Adj u v ∧ length u v = lmax) (fun x y => y - x)
  have hub : ∀ r ∈ S, r ≤ lmax * (1 - 2 / 2 ^ (n - 1)) := by
    rintro r ⟨V, _, G, _, root, label, length, a, hT, hbin, hpos, ⟨hmax, -⟩, rfl⟩
    have := equalSplits_sub_fairProportion_le_maxLength hT hbin label (by simpa using hn) hl.le
      (fun u v h => (hpos u v h).le) hmax a
    rwa [Fintype.card_fin] at this
  have hadj : (caterpillar n).Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩ :=
    ⟨by simp only; omega, Or.inr (Or.inl (by simp only; omega))⟩
  have hne : S.Nonempty := ⟨_, Fin (2 * n - 1), inferInstance, caterpillar n, inferInstance,
    caterpillarRoot n (by omega), caterpillarLabel n, fun _ _ => lmax, ⟨n - 1, by omega⟩,
    caterpillar_isRootedTree hn, caterpillar_binary, fun _ _ _ => hl,
    ⟨fun _ _ _ => le_rfl, _, _, hadj, rfl⟩, rfl⟩
  have hbdd : BddAbove S := ⟨_, hub⟩
  refine ⟨sSup S, isLUB_csSup hne hbdd, lt_of_le_of_lt (csSup_le hne hub) ?_⟩
  have : 0 < 2 / (2 : ℝ) ^ (n - 1) := by positivity
  nlinarith

end MaxLengthBounds

end Domains.Biology.Phylogenetics.FairProportionEqualSplitsGaps
