/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.LCAReconciliationLcaOptimal
import all Domains.Biology.ComputationalBiology.LCAReconciliationCostsLtOfLe
import all Domains.Biology.ComputationalBiology.LCAReconciliationLcaOptimal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Ring.Int

/-!
# Duplication-optimal reconciliations

A reconciliation of a gene tree $G$ with a species tree $S$ maps the vertices of $G$ to those of
$S$, sending each leaf to its label and respecting the ancestor order; a vertex $u$ of $G$ is a
duplication under a reconciliation $f$ when $f(u)$ is the image of a child of $u$ or the paths from
$f(u)$ down to the images of its two children share an edge, and the duplication cost
$\mathrm{gd}(f)$ is the number of duplications. This module proves that the reconciliations of
minimum duplication cost are exactly those between the LCA reconciliation $M$ and a reconciliation
$M^*$ (`mStar`) in the pointwise ancestor order.

## Main definitions

* `mStar`: the map $M^*$, which agrees with $M$ off the duplications of $M$ and sends a
  duplication $u$ to the greatest vertex $s \ge M(u)$ strictly below $M(w)$ for every proper
  ancestor $w$ of $u$ that is not a duplication under $M$, when such a vertex exists, and to $M(u)$
  otherwise.

## Main results

* `isDup_iff`: a vertex $u$ with two distinct children $u_1, u_2$ is a duplication under a map $f$
  exactly when $f(u) \in \{f(u_1), f(u_2)\}$ or a common ancestor-or-self of $f(u_1)$ and $f(u_2)$
  lies strictly below $f(u)$.
* `isReconciliation_lca_and_le`: $M$ is a reconciliation below every reconciliation.
* `eq_lca_and_disjoint_of_not_isDup`: for a reconciliation $f$, a vertex that is not a
  duplication has $f(u) = M(u)$ and no leaf of $S$ below the images of both of its children.
* `dupIndicator_le_of_le`: if $f' \preceq f$ are reconciliations, every duplication under $f'$ is
  one under $f$, and the two have the same duplications exactly when
  $\mathrm{gd}(f') = \mathrm{gd}(f)$.
* `mStar_spec`: $M^*$ satisfies the source's recursion, which determines it.
* `isReconciliation_mStar`: $M^*$ is a reconciliation above $M$ with the same duplications.
* `gdOptimal_iff`: a reconciliation has minimum duplication cost if and only if
  $M \preceq f \preceq M^*$, and $M^*$ is the only duplication-optimal reconciliation that is
  maximal among them.

All results assume that $M$ is the LCA reconciliation (`IsLCAReconciliation`) where they mention
it.

## Implementation notes

* Trees, reconciliations, duplications, the duplication cost and the LCA reconciliation are those
  of `Domains.Biology.ComputationalBiology.LCAReconciliationCostsLtOfLe` and
  `Domains.Biology.ComputationalBiology.LCAReconciliationLcaOptimal`, and the tree and
  reconciliation lemmas are theirs, the private ones through `import all`. The leaf labels are any
  vertices of $S$.
* The source defines $M^*$ by a recursion from the root of $G$; `mStar` is a closed form, and
  `mStar_spec` proves the recursion and that it has no other solution.
* Not stated here: the source's enumeration of nearly-optimal reconciliations by
  nearest-mapping-change moves and its running time.

## References

* T. Wu and L. Zhang, "Structural properties of the reconciliation space and their applications in
  enumerating nearly-optimal reconciliations between a gene tree and a species tree",
  *BMC Bioinformatics* 12 (Suppl 9) (2011), S7, Lemma 1, Theorem 2 and Theorem 5,
  https://doi.org/10.1186/1471-2105-12-S9-S7.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.DuplicationOptimalReconciliations

open WantedExt.Biology.ComputationalBiology.LCAReconciliationWanted
  (RootedBinTree IsReconciliation IsDup dupIndicator gd IsLCAReconciliation ancestor_succ depth
    depth_of_ancestor le_depth eq_of_le_depth ancestors_comparable child_le child_internal
    children_mem children_card path_mem root_le le_parent parent_ne monotone_of_children
    lca_reconciliation lca_le)
open WantedExt.Biology.ComputationalBiology.LCAReconciliationWanted renaming le_refl → tle_refl,
  le_trans → tle_trans, le_antisymm → tle_antisymm

section Tree

variable {V : Type*} [Fintype V]

private theorem two_children (T : RootedBinTree V) {u : V} (h : ¬ T.IsLeaf u) :
    ∃ c₁ c₂, c₁ ≠ c₂ ∧ c₁ ∈ T.children u ∧ c₂ ∈ T.children u := by
  classical
  obtain ⟨x, y, hxy, he⟩ := Finset.card_eq_two.mp (children_card T h)
  exact ⟨x, y, hxy, by rw [he]; simp, by rw [he]; simp⟩

private theorem children_eq (T : RootedBinTree V) {u c₁ c₂ : V} (hc₁ : c₁ ∈ T.children u)
    (hc₂ : c₂ ∈ T.children u) (hne : c₁ ≠ c₂) : ∀ c ∈ T.children u, c = c₁ ∨ c = c₂ := by
  classical
  intro c hc
  by_contra hcon
  push Not at hcon
  have hsub : ({c, c₁, c₂} : Finset V) ⊆ T.children u := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({c, c₁, c₂} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hcon.1, hcon.2]), Finset.card_pair hne]
  have h2 := children_card T (child_internal T hc₁)
  have := Finset.card_le_card hsub
  omega

private theorem exists_child_toward (T : RootedBinTree V) {v w : V} (h : T.Le v w)
    (hne : v ≠ w) : ∃ c ∈ T.children w, T.Le v c := by
  obtain ⟨k, hk⟩ := h
  cases k with
  | zero => exact absurd (Option.some.inj hk) hne
  | succ k =>
    rw [ancestor_succ] at hk
    cases hc : T.ancestor k v with
    | none => rw [hc] at hk; cases hk
    | some c =>
      rw [hc] at hk
      exact ⟨c, (children_mem T _ _).2 (by simpa using hk), k, hc⟩

private theorem top_down (T : RootedBinTree V) (P : V → Prop) (hroot : P T.root)
    (hstep : ∀ u p, T.parent u = some p → P p → P u) (u : V) : P u := by
  induction h : depth T u using Nat.strong_induction_on generalizing u with
  | ind n ih =>
    by_cases hu : u = T.root
    · rw [hu]; exact hroot
    · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (T.parent_isSome u hu)
      apply hstep u p hp
      have hd := depth_of_ancestor T u p 1 hp
      exact ih _ (by omega) p rfl

end Tree

section Reconciliation

variable {G S : Type*} [Fintype G] [Fintype S] {TG : RootedBinTree G} {TS : RootedBinTree S}
  {lab : G → S}

/-- **The LCA reconciliation is the least reconciliation.** Let $G$ and $S$ be rooted binary trees
(a gene tree and a species tree), and let $\mathrm{lab}$ label the leaves of $G$ with vertices of
$S$. Write $a \le b$ when $b$ is $a$ or an ancestor of $a$ in $S$. A reconciliation
is a map $f$ from the vertices of $G$ to those of $S$ that sends each leaf to
its label and has $f(v) \le f(w)$ whenever $w$ is $v$ or an ancestor of $v$. Let $M$ be the LCA
reconciliation: it sends each leaf to its label and each internal vertex
to the least common ancestor-or-self of the images of its children. Then:

1. $M$ is a reconciliation;
2. $M(u) \le f(u)$ for every reconciliation $f$ and every vertex $u$ of $G$.

Source: T. Wu and L. Zhang, "Structural properties of the reconciliation space and their
applications in enumerating nearly-optimal reconciliations between a gene tree and a species tree",
*BMC Bioinformatics* 12 (Suppl 9) (2011), S7, the definition of the LCA reconciliation and the
remark after it, which state both items for a gene tree whose leaves are labelled by species; here
the labels are any vertices of $S$, and the proof is derived here. -/
theorem isReconciliation_lca_and_le {M : G → S} (hM : IsLCAReconciliation TG TS lab M) :
    IsReconciliation TG TS lab M ∧
      ∀ f, IsReconciliation TG TS lab f → ∀ u, TS.Le (M u) (f u) :=
  ⟨lca_reconciliation _ _ _ _ hM, fun _ hf => lca_le _ _ _ _ _ hM hf⟩

private theorem isDup_of_common {f : G → S} {u c₁ c₂ : G} {s : S} (hc₁ : c₁ ∈ TG.children u)
    (hc₂ : c₂ ∈ TG.children u) (hne : c₁ ≠ c₂) (h₁ : TS.Le (f c₁) s) (h₂ : TS.Le (f c₂) s)
    (hs : TS.Le s (f u)) (hsne : s ≠ f u) : IsDup TG TS f u := by
  classical
  refine ⟨child_internal TG hc₁, Or.inr ⟨c₁, hc₁, c₂, hc₂, hne, s, ?_⟩⟩
  exact Finset.mem_inter.mpr ⟨(path_mem TS _ _ _).2 ⟨h₁, hs, hsne⟩,
    (path_mem TS _ _ _).2 ⟨h₂, hs, hsne⟩⟩

private theorem isDup_of_le {f : G → S} (hf : IsReconciliation TG TS lab f) {u c₁ c₂ : G}
    (hc₁ : c₁ ∈ TG.children u) (hc₂ : c₂ ∈ TG.children u) (hne : c₁ ≠ c₂)
    (h : TS.Le (f c₁) (f c₂)) : IsDup TG TS f u := by
  by_cases heq : f c₂ = f u
  · exact ⟨child_internal TG hc₂, Or.inl ⟨c₂, hc₂, heq.symm⟩⟩
  · exact isDup_of_common hc₁ hc₂ hne h (tle_refl TS _) (hf.2 c₂ u (child_le TG hc₂)) heq

private theorem isDup_of_comparable {f : G → S} (hf : IsReconciliation TG TS lab f)
    {u c₁ c₂ : G} (hc₁ : c₁ ∈ TG.children u) (hc₂ : c₂ ∈ TG.children u) (hne : c₁ ≠ c₂)
    (h : TS.Le (f c₁) (f c₂) ∨ TS.Le (f c₂) (f c₁)) : IsDup TG TS f u := by
  rcases h with h | h
  · exact isDup_of_le hf hc₁ hc₂ hne h
  · exact isDup_of_le hf hc₂ hc₁ hne.symm h

private theorem isDup_of_lt {f : G → S} (hf : IsReconciliation TG TS lab f) {u c₁ c₂ : G}
    {t : S} (hc₁ : c₁ ∈ TG.children u) (hc₂ : c₂ ∈ TG.children u) (hne : c₁ ≠ c₂)
    (ht : TS.Le t (f u)) (htne : t ≠ f u)
    (h₁ : TS.Le (f c₁) t ∨ TS.Le t (f c₁)) (h₂ : TS.Le (f c₂) t ∨ TS.Le t (f c₂)) :
    IsDup TG TS f u := by
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact isDup_of_common hc₁ hc₂ hne h₁ h₂ ht htne
  · exact isDup_of_le hf hc₁ hc₂ hne (tle_trans TS h₁ h₂)
  · exact isDup_of_le hf hc₂ hc₁ hne.symm (tle_trans TS h₂ h₁)
  · exact isDup_of_comparable hf hc₁ hc₂ hne (ancestors_comparable TS h₁ h₂)

/-- **Duplications in terms of common ancestors.** Let $G$ and $S$ be rooted binary trees (a gene
tree and a species tree), let $f$ map the vertices of $G$ to those of $S$, and let $u$ be a vertex
of $G$ with two distinct children $u_1, u_2$. Write $a \le b$ when $b$ is $a$ or an ancestor of $a$
in $S$, and $a < b$ when $a \le b$ and $a \ne b$. The vertex $u$ is a duplication under $f$
when $f(u)$ is the image of a child of $u$, or the paths from $f(u)$ down to the images
of its two children share an edge. Then $u$ is a duplication under $f$ if and only if
$f(u) \in \{f(u_1), f(u_2)\}$ or some vertex $s$ of $S$ satisfies $f(u_1) \le s$, $f(u_2) \le s$
and $s < f(u)$.

Source: T. Wu and L. Zhang, "Structural properties of the reconciliation space and their
applications in enumerating nearly-optimal reconciliations between a gene tree and a species tree",
*BMC Bioinformatics* 12 (Suppl 9) (2011), S7, Lemma 1 (i), which states that an internal vertex $u$
is a duplication under a reconciliation $f$ if and only if $f(u) \in \{f(u_1), f(u_2)\}$ or
$\mathrm{lca}(f(u_1), f(u_2)) < f(u)$; here $f$ is any map, the least common ancestor is replaced by
a common ancestor-or-self strictly below $f(u)$, and the proof is derived here. -/
theorem isDup_iff {f : G → S} {u c₁ c₂ : G} (hc₁ : c₁ ∈ TG.children u)
    (hc₂ : c₂ ∈ TG.children u) (hne : c₁ ≠ c₂) :
    IsDup TG TS f u ↔ f u = f c₁ ∨ f u = f c₂ ∨
      ∃ s, TS.Le (f c₁) s ∧ TS.Le (f c₂) s ∧ TS.Le s (f u) ∧ s ≠ f u := by
  classical
  constructor
  · rintro ⟨-, ⟨c, hc, heq⟩ | ⟨d₁, hd₁, d₂, hd₂, hd, e, he⟩⟩
    · rcases children_eq TG hc₁ hc₂ hne c hc with h | h
      · exact Or.inl (h ▸ heq)
      · exact Or.inr (Or.inl (h ▸ heq))
    · obtain ⟨he₁, he₂⟩ := Finset.mem_inter.mp he
      obtain ⟨h₁, hs, hsne⟩ := (path_mem TS _ _ _).1 he₁
      obtain ⟨h₂, -, -⟩ := (path_mem TS _ _ _).1 he₂
      refine Or.inr (Or.inr ⟨e, ?_⟩)
      rcases children_eq TG hc₁ hc₂ hne d₁ hd₁ with k₁ | k₁ <;>
        rcases children_eq TG hc₁ hc₂ hne d₂ hd₂ with k₂ | k₂
      · exact absurd (k₁.trans k₂.symm) hd
      · rw [k₁] at h₁; rw [k₂] at h₂; exact ⟨h₁, h₂, hs, hsne⟩
      · rw [k₁] at h₁; rw [k₂] at h₂; exact ⟨h₂, h₁, hs, hsne⟩
      · exact absurd (k₁.trans k₂.symm) hd
  · rintro (h | h | ⟨s, h₁, h₂, hs, hsne⟩)
    · exact ⟨child_internal TG hc₁, Or.inl ⟨c₁, hc₁, h⟩⟩
    · exact ⟨child_internal TG hc₁, Or.inl ⟨c₂, hc₂, h⟩⟩
    · exact isDup_of_common hc₁ hc₂ hne h₁ h₂ hs hsne

private theorem isDup_of_ne_lca {M f : G → S} (hM : IsLCAReconciliation TG TS lab M)
    (hf : IsReconciliation TG TS lab f) {u : G} (h : f u ≠ M u) : IsDup TG TS f u := by
  have hu : ¬ TG.IsLeaf u := fun hl => h ((hf.1 u hl).trans (hM.1 u hl).symm)
  obtain ⟨c₁, c₂, hne, hc₁, hc₂⟩ := two_children TG hu
  have hle := lca_le _ _ _ _ _ hM hf
  exact isDup_of_lt hf hc₁ hc₂ hne (hle u) (Ne.symm h)
    (ancestors_comparable TS (hle c₁) ((hM.2 u hu).1 c₁ hc₁))
    (ancestors_comparable TS (hle c₂) ((hM.2 u hu).1 c₂ hc₂))

/-- **A vertex that is not a duplication is mapped as by the LCA reconciliation.** Let $G$ and $S$
be rooted binary trees (a gene tree and a species tree), and let $\mathrm{lab}$ label the leaves of
$G$ with vertices of $S$. Write $a \le b$ when $b$ is $a$ or an ancestor of $a$ in $S$. A
reconciliation is a map $f$ from the vertices of $G$ to those of $S$ that
sends each leaf to its label and has $f(v) \le f(w)$ whenever $w$ is $v$ or an ancestor of $v$. A
vertex $u$ of $G$ is a duplication under $f$ when $u$ is internal and $f(u)$ is the
image of a child of $u$, or the paths from $f(u)$ down to the images of its two children share an
edge. Let $M$ be the LCA reconciliation, which sends each leaf to its label
and each internal vertex to the least common ancestor-or-self of the images of its children, and
let $f$ be a reconciliation. If a vertex $u$ of $G$ is not a duplication under $f$, then:

1. $f(u) = M(u)$;
2. for any two distinct children $u_1, u_2$ of $u$, no leaf $x$ of $S$ has $x \le f(u_1)$ and
   $x \le f(u_2)$.

By contraposition, item 1 says that a vertex $u$ with $f(u) \ne M(u)$ is a duplication under $f$.

Source: T. Wu and L. Zhang, "Structural properties of the reconciliation space and their
applications in enumerating nearly-optimal reconciliations between a gene tree and a species tree",
*BMC Bioinformatics* 12 (Suppl 9) (2011), S7, Lemma 1 (iv) and (v), which state, for an internal
vertex $u$ and reconciliations of a gene tree whose leaves are labelled by species, that
$f(u) > M(u)$ makes $u$ a duplication and that a vertex that is not a duplication satisfies both
items; here $u$ may be a leaf, the labels are any vertices of $S$, and the proof is derived here. -/
theorem eq_lca_and_disjoint_of_not_isDup {M f : G → S} (hM : IsLCAReconciliation TG TS lab M)
    (hf : IsReconciliation TG TS lab f) {u : G} (h : ¬ IsDup TG TS f u) :
    f u = M u ∧ ∀ c₁ ∈ TG.children u, ∀ c₂ ∈ TG.children u, c₁ ≠ c₂ →
      ∀ x, TS.IsLeaf x → ¬ (TS.Le x (f c₁) ∧ TS.Le x (f c₂)) := by
  refine ⟨?_, ?_⟩
  · by_contra hne
    exact h (isDup_of_ne_lca hM hf hne)
  · intro c₁ hc₁ c₂ hc₂ hne x _ ⟨h₁, h₂⟩
    exact h (isDup_of_comparable hf hc₁ hc₂ hne (ancestors_comparable TS h₁ h₂))

private theorem isDup_mono {f' f : G → S} (hf' : IsReconciliation TG TS lab f')
    (hf : IsReconciliation TG TS lab f) (hle : ∀ v, TS.Le (f' v) (f v)) {u : G}
    (h : IsDup TG TS f' u) : IsDup TG TS f u := by
  classical
  by_contra hnd
  obtain ⟨hu, h'⟩ := h
  obtain ⟨c₁, c₂, hne, hc₁, hc₂⟩ := two_children TG hu
  have hfu : f' u = f u := by
    by_contra hne'
    exact hnd (isDup_of_lt hf hc₁ hc₂ hne (hle u) hne'
      (ancestors_comparable TS (hle c₁) (hf'.2 c₁ u (child_le TG hc₁)))
      (ancestors_comparable TS (hle c₂) (hf'.2 c₂ u (child_le TG hc₂))))
  rcases h' with ⟨c, hc, heq⟩ | ⟨d₁, hd₁, d₂, hd₂, hd, e, he⟩
  · have h1 : TS.Le (f u) (f c) := by rw [← hfu, heq]; exact hle c
    exact hnd ⟨hu, Or.inl ⟨c, hc, tle_antisymm TS h1 (hf.2 c u (child_le TG hc))⟩⟩
  · obtain ⟨he₁, he₂⟩ := Finset.mem_inter.mp he
    obtain ⟨h₁, hs, hsne⟩ := (path_mem TS _ _ _).1 he₁
    obtain ⟨h₂, -, -⟩ := (path_mem TS _ _ _).1 he₂
    rw [hfu] at hs hsne
    exact hnd (isDup_of_lt hf hd₁ hd₂ hd hs hsne (ancestors_comparable TS (hle d₁) h₁)
      (ancestors_comparable TS (hle d₂) h₂))

/-- **Duplications only grow as a reconciliation moves up.** Let $G$ and $S$ be rooted binary trees
(a gene tree and a species tree), and let $\mathrm{lab}$ label the leaves of $G$ with vertices of
$S$. Write $a \le b$ when $b$ is $a$ or an ancestor of $a$ in $S$. A reconciliation
is a map $g$ from the vertices of $G$ to those of $S$ that sends each leaf to
its label and has $g(v) \le g(w)$ whenever $w$ is $v$ or an ancestor of $v$. A vertex $u$ of $G$
is a duplication under $g$ when $u$ is internal and $g(u)$ is the image of a child of
$u$, or the paths from $g(u)$ down to the images of its two children share an edge. Let
$\delta_g(u) \in \{0, 1\}$ be $1$ exactly when $u$ is a duplication under $g$,
and $\mathrm{gd}(g) = \sum_u \delta_g(u)$ the duplication cost. Let $f'$ and $f$ be
reconciliations with $f'(v) \le f(v)$ for every vertex $v$ of $G$. Then:

1. $\delta_{f'}(u) \le \delta_f(u)$ at every vertex $u$ of $G$;
2. $\delta_{f'}(u) = \delta_f(u)$ at every vertex if and only if
   $\mathrm{gd}(f') = \mathrm{gd}(f)$.

Source: T. Wu and L. Zhang, "Structural properties of the reconciliation space and their
applications in enumerating nearly-optimal reconciliations between a gene tree and a species tree",
*BMC Bioinformatics* 12 (Suppl 9) (2011), S7, Theorem 2, whose last sentence states both items for
two distinct reconciliations of a gene tree whose leaves are labelled by species; here $f'$ may
equal $f$, the labels are any vertices of $S$, and the proof is derived here. -/
theorem dupIndicator_le_of_le {f' f : G → S} (hf' : IsReconciliation TG TS lab f')
    (hf : IsReconciliation TG TS lab f) (hle : ∀ v, TS.Le (f' v) (f v)) :
    (∀ u, dupIndicator TG TS f' u ≤ dupIndicator TG TS f u) ∧
      ((∀ u, dupIndicator TG TS f' u = dupIndicator TG TS f u) ↔
        gd TG TS f' = gd TG TS f) := by
  classical
  have hδ : ∀ u, dupIndicator TG TS f' u ≤ dupIndicator TG TS f u := by
    intro u
    unfold dupIndicator
    split_ifs with h₁ h₂
    · exact le_rfl
    · exact absurd (isDup_mono hf' hf hle h₁) h₂
    · exact zero_le_one
    · exact le_rfl
  refine ⟨hδ, fun h => ?_, fun h u => ?_⟩
  · unfold gd
    exact Finset.sum_congr rfl fun u _ => h u
  · unfold gd at h
    exact (Finset.sum_eq_sum_iff_of_le fun u _ => hδ u).1 h u (Finset.mem_univ u)

end Reconciliation

section MStar

variable {G S : Type*} [Fintype G] [Fintype S] {TG : RootedBinTree G} {TS : RootedBinTree S}
  {lab : G → S}

-- The candidates for `M*(u)`: the vertices `s` of `TS` with `M(u) ≤ s` and `s < M(w)` for every
-- proper ancestor `w` of `u` that is not a duplication under `M`.
@[nolint docBlame]
def IsMStarCandidate (TG : RootedBinTree G) (TS : RootedBinTree S) (M : G → S) (u : G) (s : S) :
    Prop :=
  TS.Le (M u) s ∧ ∀ w, TG.Le u w → u ≠ w → ¬ IsDup TG TS M w → TS.Le s (M w) ∧ s ≠ M w

open Classical in
/-- **The maximal duplication-optimal reconciliation (for the LCA reconciliation $M$).** Let $G$
and $S$ be rooted binary trees (a gene tree and a species tree), let $M$ map the vertices of $G$ to
those of $S$, and write $a \le b$ when $b$ is $a$ or an ancestor of $a$ (in either tree) and $a < b$
when $a \le b$ and $a \ne b$. A vertex $u$ of $G$ is a duplication under $M$ when $u$ is
internal and $M(u)$ is the image of a child of $u$, or the paths from $M(u)$ down to the images of
its two children share an edge. The map $M^*$ sends a vertex $u$ of $G$:

1. to $M(u)$ if $u$ is not a duplication under $M$;
2. if $u$ is a duplication under $M$, to the greatest vertex $s$ of $S$ with $M(u) \le s$ and
   $s < M(w)$ for every vertex $w$ of $G$ with $u < w$ that is not a duplication under $M$, when
   such a greatest vertex exists, and to $M(u)$ otherwise.

When $u$ has no such $w$, the condition on $s$ is $M(u) \le s$ alone.

Source: T. Wu and L. Zhang, "Structural properties of the reconciliation space and their
applications in enumerating nearly-optimal reconciliations between a gene tree and a species tree",
*BMC Bioinformatics* 12 (Suppl 9) (2011), S7, the construction of $M^*$ before Theorem 5, which
defines it recursively from the root of the gene tree for the LCA reconciliation $M$; here $M$ is
any map, and $M^*$ is given in closed form. -/
noncomputable def mStar (TG : RootedBinTree G) (TS : RootedBinTree S) (M : G → S) (u : G) : S :=
  if h : IsDup TG TS M u ∧ ∃ s, IsMStarCandidate TG TS M u s ∧
      ∀ s', IsMStarCandidate TG TS M u s' → TS.Le s' s then
    Classical.choose h.2
  else M u

private theorem mStar_of_not_isDup {M : G → S} {u : G} (h : ¬ IsDup TG TS M u) :
    mStar TG TS M u = M u := by
  unfold mStar
  split_ifs with h'
  · exact absurd h'.1 h
  · rfl

private theorem candidate_lca {M : G → S} (hM : IsLCAReconciliation TG TS lab M) (u : G) :
    IsMStarCandidate TG TS M u (M u) := by
  refine ⟨tle_refl TS _, fun w huw hne hw => ?_⟩
  obtain ⟨c, hc, huc⟩ := exists_child_toward TG huw hne
  have hMr := lca_reconciliation _ _ _ _ hM
  have h1 : TS.Le (M u) (M c) := hMr.2 u c huc
  have h2 : TS.Le (M c) (M w) := hMr.2 c w (child_le TG hc)
  have h3 : M w ≠ M c := fun heq => hw ⟨child_internal TG hc, Or.inl ⟨c, hc, heq⟩⟩
  exact ⟨tle_trans TS h1 h2, fun heq => h3 (tle_antisymm TS (by rw [← heq]; exact h1) h2)⟩

private theorem exists_greatest {M : G → S} (hM : IsLCAReconciliation TG TS lab M) (u : G) :
    ∃ s, IsMStarCandidate TG TS M u s ∧ ∀ s', IsMStarCandidate TG TS M u s' → TS.Le s' s := by
  classical
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter (IsMStarCandidate TG TS M u))
    (depth TS)
    ⟨M u, Finset.mem_filter.2 ⟨Finset.mem_univ _, candidate_lca hM u⟩⟩
  have hs' := (Finset.mem_filter.1 hs).2
  refine ⟨s, hs', fun s' hs'' => ?_⟩
  rcases ancestors_comparable TS hs''.1 hs'.1 with h | h
  · exact h
  · have hd := hmin s' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs''⟩)
    have hd' := le_depth TS h
    have heq := eq_of_le_depth TS h
      (by omega)
    rw [heq]
    exact tle_refl TS _

private theorem mStar_greatest {M : G → S} (hM : IsLCAReconciliation TG TS lab M) {u : G}
    (h : IsDup TG TS M u) :
    IsMStarCandidate TG TS M u (mStar TG TS M u) ∧
      ∀ s', IsMStarCandidate TG TS M u s' → TS.Le s' (mStar TG TS M u) := by
  have hex := exists_greatest hM u
  unfold mStar
  split_ifs with h'
  · exact Classical.choose_spec h'.2
  · exact absurd ⟨h, hex⟩ h'

private theorem le_mStar {M : G → S} (hM : IsLCAReconciliation TG TS lab M) (u : G) :
    TS.Le (M u) (mStar TG TS M u) := by
  by_cases h : IsDup TG TS M u
  · exact (mStar_greatest hM h).1.1
  · rw [mStar_of_not_isDup h]
    exact tle_refl TS _

private theorem mStar_root {M : G → S} (hM : IsLCAReconciliation TG TS lab M)
    (h : IsDup TG TS M TG.root) : mStar TG TS M TG.root = TS.root := by
  have hg := mStar_greatest hM h
  have hc : IsMStarCandidate TG TS M TG.root TS.root :=
    ⟨root_le TS _, fun w hw hne _ => absurd (tle_antisymm TG hw (root_le TG _)) hne⟩
  exact tle_antisymm TS (root_le TS _) (hg.2 _ hc)

private theorem mStar_dup_parent {M : G → S} (hM : IsLCAReconciliation TG TS lab M) {u p : G}
    (hp : TG.parent u = some p) (hu : IsDup TG TS M u) (hpd : IsDup TG TS M p) :
    mStar TG TS M u = mStar TG TS M p := by
  have gu := mStar_greatest hM hu
  have gp := mStar_greatest hM hpd
  have hMr := lca_reconciliation _ _ _ _ hM
  have hup : TG.Le u p := ⟨1, hp⟩
  have hne : u ≠ p := parent_ne TG hp
  have c1 : IsMStarCandidate TG TS M u (mStar TG TS M p) := by
    refine ⟨tle_trans TS (hMr.2 u p hup) gp.1.1, fun w huw huw' hw => ?_⟩
    have hpw : p ≠ w := fun h => hw (h ▸ hpd)
    exact gp.1.2 w (le_parent TG hp huw huw') hpw hw
  have c2 : IsMStarCandidate TG TS M p (mStar TG TS M u) := by
    refine ⟨tle_trans TS gp.1.1 (gu.2 _ c1), fun w hpw hpw' hw => ?_⟩
    have huw : TG.Le u w := tle_trans TG hup hpw
    have huw' : u ≠ w := by
      rintro rfl
      exact hne (tle_antisymm TG hup hpw)
    exact gu.1.2 w huw huw' hw
  exact tle_antisymm TS (gp.2 _ c2) (gu.2 _ c1)

private theorem mStar_spec_parent {M : G → S} (hM : IsLCAReconciliation TG TS lab M)
    {u p : G} (hp : TG.parent u = some p) (hu : IsDup TG TS M u) (hpd : ¬ IsDup TG TS M p) :
    TS.Le (M u) (mStar TG TS M u) ∧ TS.Le (mStar TG TS M u) (mStar TG TS M p) ∧
      mStar TG TS M u ≠ mStar TG TS M p ∧
      ∀ s, TS.Le (M u) s → TS.Le s (mStar TG TS M p) → s ≠ mStar TG TS M p →
        TS.Le s (mStar TG TS M u) := by
  have gu := mStar_greatest hM hu
  have hMr := lca_reconciliation _ _ _ _ hM
  have hup : TG.Le u p := ⟨1, hp⟩
  have hne : u ≠ p := parent_ne TG hp
  rw [mStar_of_not_isDup hpd]
  obtain ⟨hle, hlt⟩ := gu.1.2 p hup hne hpd
  refine ⟨gu.1.1, hle, hlt, fun s hs hsp hsne => gu.2 s ⟨hs, fun w huw huw' hw => ?_⟩⟩
  have hpw : TG.Le p w := le_parent TG hp huw huw'
  have hMpw : TS.Le (M p) (M w) := hMr.2 p w hpw
  refine ⟨tle_trans TS hsp hMpw, fun heq => hsne ?_⟩
  rw [heq] at hsp
  rw [heq]
  exact tle_antisymm TS hsp hMpw

/-- **The recursion of the maximal duplication-optimal reconciliation.** Let $G$ and $S$ be rooted
binary trees (a gene tree and a species tree), and let $\mathrm{lab}$ label the leaves of $G$ with
vertices of $S$. Write $a \le b$ when $b$ is $a$ or an ancestor of $a$ in $S$, and $a < b$ when
$a \le b$ and $a \ne b$. A vertex $u$ of $G$ is a duplication under a map $f$ when $u$ is
internal and $f(u)$ is the image of a child of $u$, or the paths from $f(u)$ down to the images of
its two children share an edge. Let $M$ be the LCA reconciliation, which
sends each leaf to its label and each internal vertex to the least common ancestor-or-self of the
images of its children. The map $M^*$ built from $M$ agrees with $M$ at every vertex that
is not a duplication under $M$, and sends a duplication $u$ of $M$ to the greatest vertex $s$ of $S$
with $M(u) \le s$ and $s < M(w)$ for every proper ancestor $w$ of $u$ in $G$ that is not a
duplication under $M$, when one exists, and to $M(u)$ otherwise. Then:

1. $M^*(u) = M(u)$ for every vertex $u$ of $G$ that is not a duplication under $M$;
2. if the root of $G$ is a duplication under $M$, then $M^*$ sends it to the root of $S$;
3. if $u$ and its parent $p$ are duplications under $M$, then $M^*(u) = M^*(p)$;
4. if $u$ is a duplication under $M$ and its parent $p$ is not, then $M^*(u)$ is the greatest
   vertex $s$ of $S$ with $M(u) \le s < M^*(p)$;
5. every map $g$ from the vertices of $G$ to those of $S$ that satisfies items 1 to 4 in place of
   $M^*$ equals $M^*$.

Source: T. Wu and L. Zhang, "Structural properties of the reconciliation space and their
applications in enumerating nearly-optimal reconciliations between a gene tree and a species tree",
*BMC Bioinformatics* 12 (Suppl 9) (2011), S7, the construction of $M^*$ before Theorem 5, which
defines $M^*$ by items 1 to 4 for reconciliations of a gene tree whose leaves are labelled by
species; here the labels are any vertices of $S$, and the proof is derived here. -/
theorem mStar_spec {M : G → S} (hM : IsLCAReconciliation TG TS lab M) :
    (∀ u, ¬ IsDup TG TS M u → mStar TG TS M u = M u) ∧
    (IsDup TG TS M TG.root → mStar TG TS M TG.root = TS.root) ∧
    (∀ u p, TG.parent u = some p → IsDup TG TS M u → IsDup TG TS M p →
      mStar TG TS M u = mStar TG TS M p) ∧
    (∀ u p, TG.parent u = some p → IsDup TG TS M u → ¬ IsDup TG TS M p →
      TS.Le (M u) (mStar TG TS M u) ∧ TS.Le (mStar TG TS M u) (mStar TG TS M p) ∧
        mStar TG TS M u ≠ mStar TG TS M p ∧
        ∀ s, TS.Le (M u) s → TS.Le s (mStar TG TS M p) → s ≠ mStar TG TS M p →
          TS.Le s (mStar TG TS M u)) ∧
    ∀ g : G → S, (∀ u, ¬ IsDup TG TS M u → g u = M u) →
      (IsDup TG TS M TG.root → g TG.root = TS.root) →
      (∀ u p, TG.parent u = some p → IsDup TG TS M u → IsDup TG TS M p → g u = g p) →
      (∀ u p, TG.parent u = some p → IsDup TG TS M u → ¬ IsDup TG TS M p →
        TS.Le (M u) (g u) ∧ TS.Le (g u) (g p) ∧ g u ≠ g p ∧
          ∀ s, TS.Le (M u) s → TS.Le s (g p) → s ≠ g p → TS.Le s (g u)) →
      g = mStar TG TS M := by
  refine ⟨fun u h => mStar_of_not_isDup h, mStar_root hM,
    fun u p hp hu hpd => mStar_dup_parent hM hp hu hpd,
    fun u p hp hu hpd => mStar_spec_parent hM hp hu hpd, fun g g1 g2 g3 g4 => ?_⟩
  funext u
  refine top_down TG (fun u => g u = mStar TG TS M u) ?_ ?_ u
  · by_cases h : IsDup TG TS M TG.root
    · rw [g2 h, mStar_root hM h]
    · rw [g1 _ h, mStar_of_not_isDup h]
  · intro u p hp ih
    by_cases hu : IsDup TG TS M u
    · by_cases hpd : IsDup TG TS M p
      · rw [g3 u p hp hu hpd, ih, mStar_dup_parent hM hp hu hpd]
      · obtain ⟨a₁, a₂, a₃, a₄⟩ := g4 u p hp hu hpd
        obtain ⟨b₁, b₂, b₃, b₄⟩ := mStar_spec_parent hM hp hu hpd
        rw [ih] at a₂ a₃ a₄
        exact tle_antisymm TS (b₄ _ a₁ a₂ a₃) (a₄ _ b₁ b₂ b₃)
    · rw [g1 _ hu, mStar_of_not_isDup hu]

private theorem mStar_isReconciliation {M : G → S} (hM : IsLCAReconciliation TG TS lab M) :
    IsReconciliation TG TS lab (mStar TG TS M) := by
  refine ⟨fun x hx => ?_, monotone_of_children TG TS _ fun p c hc => ?_⟩
  · rw [mStar_of_not_isDup (fun h => h.1 hx), hM.1 x hx]
  · have hp : TG.parent c = some p := (children_mem TG _ _).1 hc
    by_cases hcd : IsDup TG TS M c
    · by_cases hpd : IsDup TG TS M p
      · rw [mStar_dup_parent hM hp hcd hpd]
        exact tle_refl TS _
      · exact (mStar_spec_parent hM hp hcd hpd).2.1
    · rw [mStar_of_not_isDup hcd]
      exact tle_trans TS ((lca_reconciliation _ _ _ _ hM).2 c p (child_le TG hc)) (le_mStar hM p)

private theorem isDup_mStar_iff {M : G → S} (hM : IsLCAReconciliation TG TS lab M) (u : G) :
    IsDup TG TS (mStar TG TS M) u ↔ IsDup TG TS M u := by
  classical
  refine ⟨fun h => ?_, isDup_mono (lca_reconciliation _ _ _ _ hM) (mStar_isReconciliation hM)
    (le_mStar hM)⟩
  by_contra hnd
  obtain ⟨hu, h'⟩ := h
  have hmu : mStar TG TS M u = M u := mStar_of_not_isDup hnd
  rcases h' with ⟨c, hc, heq⟩ | ⟨d₁, hd₁, d₂, hd₂, hd, e, he⟩
  · have hp : TG.parent c = some u := (children_mem TG _ _).1 hc
    by_cases hcd : IsDup TG TS M c
    · exact (mStar_spec_parent hM hp hcd hnd).2.2.1 heq.symm
    · rw [hmu, mStar_of_not_isDup hcd] at heq
      exact hnd ⟨hu, Or.inl ⟨c, hc, heq⟩⟩
  · obtain ⟨he₁, he₂⟩ := Finset.mem_inter.mp he
    obtain ⟨h₁, hs, hsne⟩ := (path_mem TS _ _ _).1 he₁
    obtain ⟨h₂, -, -⟩ := (path_mem TS _ _ _).1 he₂
    rw [hmu] at hs hsne
    exact hnd (isDup_of_common hd₁ hd₂ hd (tle_trans TS (le_mStar hM d₁) h₁)
      (tle_trans TS (le_mStar hM d₂) h₂) hs hsne)

/-- **The maximal duplication-optimal reconciliation has the duplications of the LCA one.** Let $G$
and $S$ be rooted binary trees (a gene tree and a species tree), and let $\mathrm{lab}$ label the
leaves of $G$ with vertices of $S$. Write $a \le b$ when $b$ is $a$ or an ancestor of $a$ in $S$,
and $a < b$ when $a \le b$ and $a \ne b$. A reconciliation is a map $f$ from
the vertices of $G$ to those of $S$ that sends each leaf to its label and has $f(v) \le f(w)$
whenever $w$ is $v$ or an ancestor of $v$. A vertex $u$ of $G$ is a duplication under a map $f$
when $u$ is internal and $f(u)$ is the image of a child of $u$, or the paths from $f(u)$
down to the images of its two children share an edge. Let $M$ be the LCA reconciliation,
which sends each leaf to its label and each internal vertex to the least
common ancestor-or-self of the images of its children. The map $M^*$ built from $M$ agrees
with $M$ at every vertex that is not a duplication under $M$, and sends a duplication $u$ of $M$ to
the greatest vertex $s$ of $S$ with $M(u) \le s$ and $s < M(w)$ for every proper ancestor $w$ of $u$
in $G$ that is not a duplication under $M$, when one exists, and to $M(u)$ otherwise. Let
$\mathrm{gd}(f)$ be the number of duplications under $f$. Then:

1. $M^*$ is a reconciliation;
2. $M(u) \le M^*(u)$ at every vertex $u$ of $G$;
3. a vertex of $G$ is a duplication under $M^*$ if and only if it is one under $M$;
4. $\mathrm{gd}(M^*) = \mathrm{gd}(M)$.

Source: T. Wu and L. Zhang, "Structural properties of the reconciliation space and their
applications in enumerating nearly-optimal reconciliations between a gene tree and a species tree",
*BMC Bioinformatics* 12 (Suppl 9) (2011), S7, the construction of $M^*$ and the proof of Theorem 5,
which state items 1 to 4 for reconciliations of a gene tree whose leaves are labelled by species;
here the labels are any vertices of $S$, and the proof is derived here. -/
theorem isReconciliation_mStar {M : G → S} (hM : IsLCAReconciliation TG TS lab M) :
    IsReconciliation TG TS lab (mStar TG TS M) ∧ (∀ u, TS.Le (M u) (mStar TG TS M u)) ∧
      (∀ u, IsDup TG TS (mStar TG TS M) u ↔ IsDup TG TS M u) ∧
      gd TG TS (mStar TG TS M) = gd TG TS M := by
  classical
  refine ⟨mStar_isReconciliation hM, le_mStar hM, isDup_mStar_iff hM, ?_⟩
  unfold gd
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold dupIndicator
  rw [if_congr (isDup_mStar_iff hM u) rfl rfl]

/-- **The duplication-optimal reconciliations lie between the LCA and the maximal reconciliation.**
Let $G$ and $S$ be rooted binary trees (a gene tree and a species tree), and let $\mathrm{lab}$
label the leaves of $G$ with vertices of $S$. Write $a \le b$ when $b$ is $a$ or an ancestor of $a$
in $S$, and $a < b$ when $a \le b$ and $a \ne b$. A reconciliation is a map $f$
from the vertices of $G$ to those of $S$ that sends each leaf to its label and has $f(v) \le f(w)$
whenever $w$ is $v$ or an ancestor of $v$. A vertex $u$ of $G$ is a duplication under a map $f$
when $u$ is internal and $f(u)$ is the image of a child of $u$, or the paths from $f(u)$
down to the images of its two children share an edge. Let $M$ be the LCA reconciliation,
which sends each leaf to its label and each internal vertex to the least
common ancestor-or-self of the images of its children. The map $M^*$ built from $M$ agrees
with $M$ at every vertex that is not a duplication under $M$, and sends a duplication $u$ of $M$ to
the greatest vertex $s$ of $S$ with $M(u) \le s$ and $s < M(w)$ for every proper ancestor $w$ of $u$
in $G$ that is not a duplication under $M$, when one exists, and to $M(u)$ otherwise. Call a
reconciliation $f$ duplication-optimal when $\mathrm{gd}(f) \le \mathrm{gd}(g)$ for every
reconciliation $g$, where $\mathrm{gd}$ is the number of duplications, and write
$f \preceq g$ when $f(u) \le g(u)$ at every vertex $u$ of $G$. Then:

1. a reconciliation $f$ is duplication-optimal if and only if $M \preceq f$ and $f \preceq M^*$;
2. $M^*$ is a duplication-optimal reconciliation;
3. every duplication-optimal reconciliation $g$ such that every duplication-optimal
   reconciliation $f$ with $g \preceq f$ equals $g$ is $M^*$.

Source: T. Wu and L. Zhang, "Structural properties of the reconciliation space and their
applications in enumerating nearly-optimal reconciliations between a gene tree and a species tree",
*BMC Bioinformatics* 12 (Suppl 9) (2011), S7, Theorem 5, which states items 1 to 3 for
reconciliations of a gene tree whose leaves are labelled by species; here the labels are any
vertices of $S$, and the proof is derived here. -/
theorem gdOptimal_iff {M : G → S} (hM : IsLCAReconciliation TG TS lab M) :
    (∀ f, IsReconciliation TG TS lab f →
      ((∀ g, IsReconciliation TG TS lab g → gd TG TS f ≤ gd TG TS g) ↔
        (∀ u, TS.Le (M u) (f u)) ∧ ∀ u, TS.Le (f u) (mStar TG TS M u))) ∧
    (IsReconciliation TG TS lab (mStar TG TS M) ∧
      ∀ g, IsReconciliation TG TS lab g → gd TG TS (mStar TG TS M) ≤ gd TG TS g) ∧
    ∀ g, IsReconciliation TG TS lab g →
      (∀ f, IsReconciliation TG TS lab f → gd TG TS g ≤ gd TG TS f) →
      (∀ f, IsReconciliation TG TS lab f →
        (∀ h, IsReconciliation TG TS lab h → gd TG TS f ≤ gd TG TS h) →
        (∀ u, TS.Le (g u) (f u)) → f = g) →
      g = mStar TG TS M := by
  classical
  have hMr := lca_reconciliation _ _ _ _ hM
  obtain ⟨hSr, hMS, hdupS, hgdS⟩ := isReconciliation_mStar hM
  have hgdM : ∀ g, IsReconciliation TG TS lab g → gd TG TS M ≤ gd TG TS g := fun g hg => by
    unfold gd
    exact Finset.sum_le_sum fun u _ => (dupIndicator_le_of_le hMr hg (lca_le _ _ _ _ _ hM hg)).1 u
  have hiff : ∀ f, IsReconciliation TG TS lab f →
      ((∀ g, IsReconciliation TG TS lab g → gd TG TS f ≤ gd TG TS g) ↔
        (∀ u, TS.Le (M u) (f u)) ∧ ∀ u, TS.Le (f u) (mStar TG TS M u)) := by
    intro f hf
    constructor
    · intro hopt
      have hle := lca_le _ _ _ _ _ hM hf
      have hgd : gd TG TS M = gd TG TS f := le_antisymm (hgdM f hf) (hopt M hMr)
      have hδ := (dupIndicator_le_of_le hMr hf hle).2.2 hgd
      have hdup' : ∀ v, IsDup TG TS f v ↔ IsDup TG TS M v := by
        intro v
        have := hδ v
        unfold dupIndicator at this
        constructor
        · intro h
          by_contra h'
          simp only [h, h', ite_true, ite_false] at this
          exact absurd this (by decide)
        · intro h
          by_contra h'
          simp only [h, h', ite_true, ite_false] at this
          exact absurd this (by decide)
      refine ⟨hle, fun u => ?_⟩
      by_cases hu : IsDup TG TS M u
      · refine (mStar_greatest hM hu).2 _ ⟨hle u, fun w huw huw' hw => ?_⟩
        have hfw : ¬ IsDup TG TS f w := fun h => hw ((hdup' w).1 h)
        obtain ⟨c, hc, huc⟩ := exists_child_toward TG huw huw'
        have hfwM : f w = M w := (eq_lca_and_disjoint_of_not_isDup hM hf hfw).1
        have h1 : TS.Le (f u) (f c) := hf.2 u c huc
        have h2 : TS.Le (f c) (f w) := hf.2 c w (child_le TG hc)
        have h3 : f w ≠ f c := fun heq => hfw ⟨child_internal TG hc, Or.inl ⟨c, hc, heq⟩⟩
        rw [← hfwM]
        exact ⟨tle_trans TS h1 h2, fun heq => h3 (tle_antisymm TS (by rw [← heq]; exact h1) h2)⟩
      · have hfu : ¬ IsDup TG TS f u := fun h => hu ((hdup' u).1 h)
        rw [(eq_lca_and_disjoint_of_not_isDup hM hf hfu).1, mStar_of_not_isDup hu]
        exact tle_refl TS _
    · rintro ⟨h₁, h₂⟩ g hg
      have a := (dupIndicator_le_of_le hMr hf h₁).1
      have b := (dupIndicator_le_of_le hf hSr h₂).1
      have hfM : gd TG TS f = gd TG TS M := by
        refine le_antisymm ?_ (hgdM f hf)
        rw [← hgdS]
        unfold gd
        exact Finset.sum_le_sum fun u _ => b u
      rw [hfM]
      exact hgdM g hg
  refine ⟨hiff, ⟨hSr, fun g hg => hgdS ▸ hgdM g hg⟩, fun g hg hopt hmax => ?_⟩
  have hgS := ((hiff g hg).1 hopt).2
  exact (hmax _ hSr ((hiff _ hSr).2 ⟨hMS, fun u => tle_refl TS _⟩) hgS).symm

end MStar

end Domains.Biology.ComputationalBiology.DuplicationOptimalReconciliations
