/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.TransmissionTreeCount
public import Domains.Biology.Phylogenetics.PairwiseHomoplasy
public import MathlibExt.Combinatorics.Enumerative.PlaneTreeAddress

/-!
# Persistent characters

A binary character on a rooted binary phylogenetic tree is *persistent* when some assignment of
states to the vertices realizes it with at most one change `0 → 1` and at most one change `1 → 0`,
the root carrying an extra edge from a vertex in state `0` (Wicke and Fischer, Section 2,
pp. 3–4). This module defines persistent characters on the planar drawings `PlaneTree` of rooted
binary trees, with the states `false` (for `0`) and `true` (for `1`) and with the extensions of a
character given by the labelings of Felsenstein's pruning trees, and the number of persistent
characters of a drawing, and proves the facts on them that
`Domains.Biology.Phylogenetics.PersistentCharactersSackin` uses for Wicke and Fischer's results on
persistent characters (Theorem 1, p. 8; Proposition 1, p. 10; Theorem 2, p. 16; Corollary 2,
p. 20; Remark 3, p. 21; Proposition 2, p. 22), the criterion of Theorem 1, part 3 with its vertex
$u$ left out of its condition on the vertices that are not at or below $v$.

## Main definitions

* `transitions`: the number of edges of a labeled tree going from one state to another.
* `IsPersistent`: persistent binary characters.
* `persistentCount`: the number of persistent characters.
* `Achievable`: characters realized within given numbers of changes of each kind, from a parent
  in a given state.

Caterpillars are given by `Domains.Biology.Epidemiology.TransmissionTrees.IsCaterpillar` on the
shape `PlaneTree.shape` of a drawing.

## Main results

* `fitch_le_two_of_isPersistent`, `isPersistent_of_fitch_le_one`, `fitch_le_one_iff`: persistent
  characters and the parsimony score.
* `persistentCount_add_two_mul`, `persistentCount_add_le`, `le_persistentCount`,
  `isCaterpillar_iff_persistentCount`, `card_persistent_score_two`: the number of persistent
  characters of a drawing whose leaves carry each taxon exactly once.

## Implementation notes

* The parsimony score is the count of `Parsimony.fitch` on the unit-cost tree `unitTree` of
  `Domains.Biology.Phylogenetics.PairwiseHomoplasy`; `Parsimony.fitch_score_eq` identifies it with
  the least number of changes of an extension.

## References

* [K. Wicke and M. Fischer, *Combinatorial views on persistent characters in
  phylogenetics*][wicke2020persistent]
-/

public section

namespace Domains.Biology.Phylogenetics.PersistentCharacters

open Cslib.Bioinformatics.Phylogenetics FelsensteinPruning Parsimony
open MathlibExt.Biology.Phylogenetics.TreeCount
open MathlibExt.Biology.Phylogenetics.TreeCount.PlaneTree (nodes leafNodes)
open WantedExt.Biology.PairwiseHomoplasyWanted (unitTree)

variable {N : ℕ}

/-- **Number of changes from one state to another.** The number of edges of a rooted binary tree
$t$ that go from state $a$ at the parent to state $b$ at the child, when the root has state $s$ and
the other vertices have the states of the labeling $x$.

Source: introduced here. -/
def transitions {L R : Type*} (a b : Bool) : (t : Tree L Bool R) → Bool → Labeling t → ℕ
  | .leaf _, _, _ => 0
  | .node _ l _ r, s, z =>
    ((if s = a ∧ z.1.1 = b then 1 else 0) + transitions a b l z.1.1 z.1.2) +
      ((if s = a ∧ z.2.1 = b then 1 else 0) + transitions a b r z.2.1 z.2.2)

-- The equations of `transitions`: a leaf has no edge, and a node adds the edges to its children.
@[simp] theorem transitions_leaf {L R : Type*} (a b : Bool) (l : L) (s : Bool)
    (x : Labeling (.leaf l : Tree L Bool R)) : transitions a b (.leaf l) s x = 0 := by
  rw [transitions]

@[simp] theorem transitions_node {L R : Type*} (a b : Bool) (P : Bool → Bool → R)
    (l : Tree L Bool R) (Q : Bool → Bool → R) (r : Tree L Bool R) (s : Bool)
    (z : Labeling (.node P l Q r : Tree L Bool R)) :
    transitions a b (.node P l Q r) s z =
      ((if s = a ∧ z.1.1 = b then 1 else 0) + transitions a b l z.1.1 z.1.2) +
        ((if s = a ∧ z.2.1 = b then 1 else 0) + transitions a b r z.2.1 z.2.2) := by
  rw [transitions]

-- The equations of `transitions` on the unit-cost trees `unitTree` of planar binary trees.
@[simp] theorem transitions_unitTree_leaf (a b : Bool) (c : Fin N) (s : Bool)
    (x : Labeling (unitTree (S := Bool) (.leaf c))) :
    transitions a b (unitTree (.leaf c)) s x = 0 :=
  transitions_leaf a b c s x

@[simp] theorem transitions_unitTree_node (a b : Bool) (l r : PlaneTree (Fin N)) (s s₁ s₂ : Bool)
    (x₁ : Labeling (unitTree (S := Bool) l)) (x₂ : Labeling (unitTree (S := Bool) r)) :
    transitions a b (unitTree (.node l r)) s ((s₁, x₁), (s₂, x₂)) =
      ((if s = a ∧ s₁ = b then 1 else 0) + transitions a b (unitTree l) s₁ x₁) +
        ((if s = a ∧ s₂ = b then 1 else 0) + transitions a b (unitTree r) s₂ x₂) :=
  transitions_node a b unitCost (unitTree l) unitCost (unitTree r) s ((s₁, x₁), (s₂, x₂))

-- As the extra vertex above the root has state `0`, a change `1 → 0` in an extension with at
-- most one change `0 → 1` lies below that change, so the order of the two changes in the source's
-- definition (Section 2, p. 4) needs no separate condition.
/-- **Persistent binary character.** Let $t$ be a planar rooted binary tree whose leaves are
labeled by elements of $X = \{0, \dots, n - 1\}$, and add a root edge from an extra vertex
$\rho'$ in state $0$ to the root of $t$. A binary character $f : X \to \{0, 1\}$ is persistent
on $t$ when some extension of $f$, an assignment of a state in $\{0, 1\}$ to every vertex of $t$
that gives each leaf the state $f$ gives its label, has at most one edge from state $0$ to state
$1$ and at most one edge from state $1$ to state $0$, edges directed away from $\rho'$ and the root
edge included. The states $0$ and $1$ are `false` and `true`.

Source: introduced here, for the persistent characters of [K. Wicke and M. Fischer, *Combinatorial
views on persistent characters in phylogenetics* (Section 2, pp. 3–4)][wicke2020persistent], which
are defined there on rooted binary phylogenetic trees whose leaves carry each taxon exactly once. -/
def IsPersistent (f : Fin N → Bool) (t : PlaneTree (Fin N)) : Prop :=
  ∃ (s : Bool) (x : Labeling (unitTree (S := Bool) t)), Agrees f (unitTree t) s x ∧
    (if s then 1 else 0) + transitions false true (unitTree t) s x ≤ 1 ∧
    transitions true false (unitTree t) s x ≤ 1

-- The definition of `IsPersistent`.
theorem isPersistent_iff (f : Fin N → Bool) (t : PlaneTree (Fin N)) :
    IsPersistent f t ↔ ∃ (s : Bool) (x : Labeling (unitTree (S := Bool) t)),
      Agrees f (unitTree t) s x ∧
        (if s then 1 else 0) + transitions false true (unitTree t) s x ≤ 1 ∧
        transitions true false (unitTree t) s x ≤ 1 := by
  rw [IsPersistent]

/-- **Number of persistent characters.** The number $\mathcal P(t)$ of binary characters
$f : \{0, \dots, n - 1\} \to \{0, 1\}$ that are persistent on the planar rooted binary tree $t$,
whose leaves are labeled by elements of $\{0, \dots, n - 1\}$: some assignment of states in
$\{0, 1\}$ to the vertices of $t$ that gives each leaf the state $f$ gives its label has at most
one edge from state $0$ to state $1$ and at most one edge from state $1$ to state $0$, counting a
root edge from an extra vertex in state $0$ to the root of $t$.

Source: introduced here, for the number of persistent characters of [K. Wicke and M. Fischer,
*Combinatorial views on persistent characters in phylogenetics* (Section 2, p. 3;
Section 3.2, p. 14)][wicke2020persistent], which is defined there for rooted binary phylogenetic
trees whose leaves carry each taxon exactly once. -/
noncomputable def persistentCount (t : PlaneTree (Fin N)) : ℕ :=
  Nat.card {f : Fin N → Bool // IsPersistent f t}

-- The definition of `persistentCount`.
theorem persistentCount_def (t : PlaneTree (Fin N)) :
    persistentCount t = Nat.card {f : Fin N → Bool // IsPersistent f t} := by
  rw [persistentCount]

/-! ### Realizations with a budget of changes -/

/-- **Character achievable within a budget of changes.** Let $t$ be a planar rooted binary tree
whose leaves are labeled by elements of $X = \{0, \dots, n - 1\}$, let $f : X \to \{0, 1\}$ be
a character, $p \in \{0, 1\}$ a state and $u, d$ natural numbers. The character $f$ is achievable
on $t$ from a parent in state $p$ within $u$ and $d$ when some assignment of states to the vertices
of $t$ that agrees with $f$ at the leaves has at most $u$ edges from state $0$ to state $1$ and at
most $d$ edges from state $1$ to state $0$, counting an edge from an extra vertex in state $p$ to
the root of $t$.

Source: introduced here. -/
def Achievable (t : PlaneTree (Fin N)) (p : Bool) (u d : ℕ) (f : Fin N → Bool) : Prop :=
  ∃ (s : Bool) (x : Labeling (unitTree (S := Bool) t)), Agrees f (unitTree t) s x ∧
    (if p = false ∧ s = true then 1 else 0) + transitions false true (unitTree t) s x ≤ u ∧
    (if p = true ∧ s = false then 1 else 0) + transitions true false (unitTree t) s x ≤ d

-- The definition of `Achievable`.
theorem achievable_iff (t : PlaneTree (Fin N)) (p : Bool) (u d : ℕ) (f : Fin N → Bool) :
    Achievable t p u d f ↔ ∃ (s : Bool) (x : Labeling (unitTree (S := Bool) t)),
      Agrees f (unitTree t) s x ∧
        (if p = false ∧ s = true then 1 else 0) + transitions false true (unitTree t) s x ≤ u ∧
        (if p = true ∧ s = false then 1 else 0) + transitions true false (unitTree t) s x ≤ d := by
  rw [Achievable]

/-- **Persistence as an achievable character.** A character is persistent on $t$ exactly when it
is achievable on $t$ from a parent in state $0$ within one change $0 \to 1$ and one change
$1 \to 0$.

Source: derived here. -/
theorem isPersistent_iff_achievable (f : Fin N → Bool) (t : PlaneTree (Fin N)) :
    IsPersistent f t ↔ Achievable t false 1 1 f := by
  refine exists_congr fun s => exists_congr fun x => and_congr_right fun _ => ?_
  cases s <;> simp

/-- **Larger budgets.** A character achievable on $t$ from a parent in state $p$ within $u$ and
$d$ is achievable within any $u' \ge u$ and $d' \ge d$.

Source: derived here. -/
theorem Achievable.mono {t : PlaneTree (Fin N)} {p : Bool} {u d u' d' : ℕ} {f : Fin N → Bool}
    (h : Achievable t p u d f) (hu : u ≤ u') (hd : d ≤ d') : Achievable t p u' d' f := by
  obtain ⟨s, x, hx, h₁, h₂⟩ := h
  exact ⟨s, x, hx, h₁.trans hu, h₂.trans hd⟩

/-- **Achievable characters on a leaf.** A character $f$ is achievable on the leaf labeled $a$
from a parent in state $p$ within $u$ and $d$ exactly when $u \ge 1$ in case $p = 0$ and
$f(a) = 1$, and $d \ge 1$ in case $p = 1$ and $f(a) = 0$.

Source: derived here. -/
theorem achievable_leaf (a : Fin N) (p : Bool) (u d : ℕ) (f : Fin N → Bool) :
    Achievable (.leaf a) p u d f ↔
      (if p = false ∧ f a = true then 1 else 0) ≤ u ∧
        (if p = true ∧ f a = false then 1 else 0) ≤ d := by
  constructor
  · rintro ⟨s, x, hx, h₁, h₂⟩
    change s = f a at hx
    subst hx
    exact ⟨by simpa [transitions, unitTree] using h₁, by simpa [transitions, unitTree] using h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨f a, PUnit.unit, rfl, by simpa [transitions, unitTree] using h₁,
      by simpa [transitions, unitTree] using h₂⟩

/-- **Achievable characters on a node.** A character is achievable on `node l r` from a parent in
state $p$ within $u$ and $d$ exactly when, for some state $s$ of the root, it is achievable on $l$
and on $r$ from a parent in state $s$ within budgets $u_1, d_1$ and $u_2, d_2$ whose sums, with
the change from $p$ to $s$, are at most $u$ and $d$.

Source: derived here. -/
theorem achievable_node (l r : PlaneTree (Fin N)) (p : Bool) (u d : ℕ) (f : Fin N → Bool) :
    Achievable (.node l r) p u d f ↔ ∃ (s : Bool) (u₁ u₂ d₁ d₂ : ℕ),
      (if p = false ∧ s = true then 1 else 0) + u₁ + u₂ ≤ u ∧
      (if p = true ∧ s = false then 1 else 0) + d₁ + d₂ ≤ d ∧
      Achievable l s u₁ d₁ f ∧ Achievable r s u₂ d₂ f := by
  constructor
  · rintro ⟨s, ⟨⟨s₁, x₁⟩, ⟨s₂, x₂⟩⟩, ⟨h₁, h₂⟩, hu, hd⟩
    refine ⟨s, _, _, _, _, ?_, ?_, ⟨s₁, x₁, h₁, le_rfl, le_rfl⟩, ⟨s₂, x₂, h₂, le_rfl, le_rfl⟩⟩
    · simp only [unitTree, transitions] at hu
      cases p <;> cases s <;> cases s₁ <;> cases s₂ <;> simp at hu ⊢ <;> omega
    · simp only [unitTree, transitions] at hd
      cases p <;> cases s <;> cases s₁ <;> cases s₂ <;> simp at hd ⊢ <;> omega
  · rintro ⟨s, u₁, u₂, d₁, d₂, hu, hd, ⟨s₁, x₁, h₁, hu₁, hd₁⟩, ⟨s₂, x₂, h₂, hu₂, hd₂⟩⟩
    refine ⟨s, ((s₁, x₁), (s₂, x₂)), ⟨h₁, h₂⟩, ?_, ?_⟩
    · simp only [unitTree, transitions]
      cases p <;> cases s <;> cases s₁ <;> cases s₂ <;> simp at hu hu₁ hu₂ ⊢ <;> omega
    · simp only [unitTree, transitions]
      cases p <;> cases s <;> cases s₁ <;> cases s₂ <;> simp at hd hd₁ hd₂ ⊢ <;> omega

/-! ### The leaves in state `1` -/

/-- The leaves of `t` that `f` puts in state `1`. -/
private def oneSet (f : Fin N → Bool) (t : PlaneTree (Fin N)) : Finset (Fin N) :=
  t.leaves.toFinset.filter fun a => f a = true

private theorem oneSet_leaf (f : Fin N → Bool) (a : Fin N) :
    oneSet f (.leaf a) = if f a = true then {a} else ∅ := by
  by_cases h : f a = true <;> simp [oneSet, PlaneTree.leaves, h, Finset.filter_singleton]

private theorem oneSet_node (f : Fin N → Bool) (l r : PlaneTree (Fin N)) :
    oneSet f (.node l r) = oneSet f l ∪ oneSet f r := by
  rw [oneSet, PlaneTree.leaves, Multiset.toFinset_add, Finset.filter_union]; rfl

/-- Unions of parts of two disjoint sets determine the parts. -/
private theorem union_eq_union_iff {A B X X' Y Y' : Finset (Fin N)} (hAB : Disjoint A B)
    (hX : X ⊆ A) (hX' : X' ⊆ A) (hY : Y ⊆ B) (hY' : Y' ⊆ B) :
    X ∪ Y = X' ∪ Y' ↔ X = X' ∧ Y = Y' := by
  refine ⟨fun h => ?_, fun h => h.1 ▸ h.2 ▸ rfl⟩
  have hA : ∀ {Z W : Finset (Fin N)}, Z ⊆ A → W ⊆ B → (Z ∪ W) ∩ A = Z := fun hZ hW => by
    rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hZ,
      Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left hW hAB.symm),
      Finset.union_empty]
  have hB : ∀ {Z W : Finset (Fin N)}, Z ⊆ A → W ⊆ B → (Z ∪ W) ∩ B = W := fun hZ hW => by
    rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hW,
      Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left hZ hAB),
      Finset.empty_union]
  exact ⟨(hA hX hY).symm.trans (h ▸ hA hX' hY'), (hB hX hY).symm.trans (h ▸ hB hX' hY')⟩

/-! ### The families of realizable sets of leaves in state `1` -/

/-- The sets of leaves in state `1` realizable from a parent in state `1` with no change `0 → 1`
and at most one change `1 → 0`. -/
private def dSets : PlaneTree (Fin N) → Finset (Finset (Fin N))
  | .leaf a => {∅, {a}}
  | .node l r => insert ∅ ((dSets l).image (· ∪ r.leaves.toFinset) ∪
      (dSets r).image (l.leaves.toFinset ∪ ·))

/-- The sets of leaves in state `1` of the persistent characters. -/
private def pSets : PlaneTree (Fin N) → Finset (Finset (Fin N))
  | .leaf a => {∅, {a}}
  | .node l r => pSets l ∪ pSets r ∪ ((dSets l).image (· ∪ r.leaves.toFinset) ∪
      (dSets r).image (l.leaves.toFinset ∪ ·))

private theorem subset_of_mem_dSets : ∀ {t : PlaneTree (Fin N)} {F : Finset (Fin N)},
    F ∈ dSets t → F ⊆ t.leaves.toFinset
  | .leaf a, F, h => by
    simp only [dSets, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl <;> simp [PlaneTree.leaves]
  | .node l r, F, h => by
    simp only [dSets, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at h
    rw [PlaneTree.leaves, Multiset.toFinset_add]
    rcases h with rfl | ⟨G, hG, rfl⟩ | ⟨G, hG, rfl⟩
    · exact Finset.empty_subset _
    · exact Finset.union_subset_union (subset_of_mem_dSets hG) le_rfl
    · exact Finset.union_subset_union le_rfl (subset_of_mem_dSets hG)

private theorem subset_of_mem_pSets : ∀ {t : PlaneTree (Fin N)} {F : Finset (Fin N)},
    F ∈ pSets t → F ⊆ t.leaves.toFinset
  | .leaf a, F, h => by
    simp only [pSets, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl <;> simp [PlaneTree.leaves]
  | .node l r, F, h => by
    simp only [pSets, Finset.mem_union, Finset.mem_image] at h
    rw [PlaneTree.leaves, Multiset.toFinset_add]
    rcases h with (h | h) | ⟨G, hG, rfl⟩ | ⟨G, hG, rfl⟩
    · exact (subset_of_mem_pSets h).trans Finset.subset_union_left
    · exact (subset_of_mem_pSets h).trans Finset.subset_union_right
    · exact Finset.union_subset_union (subset_of_mem_dSets hG) le_rfl
    · exact Finset.union_subset_union le_rfl (subset_of_mem_dSets hG)

private theorem empty_mem_dSets : ∀ t : PlaneTree (Fin N), ∅ ∈ dSets t
  | .leaf _ => by simp [dSets]
  | .node _ _ => by simp [dSets]

private theorem leaves_mem_dSets : ∀ t : PlaneTree (Fin N), t.leaves.toFinset ∈ dSets t
  | .leaf _ => by simp [dSets, PlaneTree.leaves]
  | .node l r => by
    rw [dSets, PlaneTree.leaves, Multiset.toFinset_add]
    exact Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (leaves_mem_dSets l)))

private theorem empty_mem_pSets : ∀ t : PlaneTree (Fin N), ∅ ∈ pSets t
  | .leaf _ => by simp [pSets]
  | .node l _ => by
    rw [pSets]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (empty_mem_pSets l))

private theorem leaves_mem_pSets : ∀ t : PlaneTree (Fin N), t.leaves.toFinset ∈ pSets t
  | .leaf _ => by simp [pSets, PlaneTree.leaves]
  | .node l r => by
    rw [pSets, PlaneTree.leaves, Multiset.toFinset_add]
    exact Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (leaves_mem_dSets l)))

/-! ### Characterization of the budgeted realizations -/

private theorem achievable_false_zero (f : Fin N → Bool) :
    ∀ (t : PlaneTree (Fin N)) (d : ℕ), Achievable t false 0 d f ↔ oneSet f t = ∅
  | .leaf a, d => by
    rw [achievable_leaf, oneSet_leaf]
    cases f a <;> simp
  | .node l r, d => by
    rw [achievable_node, oneSet_node, Finset.union_eq_empty]
    constructor
    · rintro ⟨s, u₁, u₂, d₁, d₂, hu, -, hl, hr⟩
      cases s
      · exact ⟨(achievable_false_zero f l d₁).1 (hl.mono (by simp at hu; omega) le_rfl),
          (achievable_false_zero f r d₂).1 (hr.mono (by simp at hu; omega) le_rfl)⟩
      · simp at hu
    · rintro ⟨hl, hr⟩
      exact ⟨false, 0, 0, 0, 0, by simp, by simp,
        (achievable_false_zero f l 0).2 hl, (achievable_false_zero f r 0).2 hr⟩

private theorem oneSet_eq_leaves_iff (f : Fin N → Bool) (t : PlaneTree (Fin N)) :
    oneSet f t = t.leaves.toFinset ↔ ∀ a ∈ t.leaves.toFinset, f a = true :=
  Finset.filter_eq_self

private theorem achievable_true_zero (f : Fin N → Bool) :
    ∀ (t : PlaneTree (Fin N)) (u : ℕ), Achievable t true u 0 f ↔ oneSet f t = t.leaves.toFinset
  | .leaf a, u => by
    rw [achievable_leaf, oneSet_leaf]
    cases f a <;> simp [PlaneTree.leaves]
  | .node l r, u => by
    rw [achievable_node, oneSet_eq_leaves_iff]
    simp only [PlaneTree.leaves, Multiset.toFinset_add, Finset.forall_mem_union]
    rw [← oneSet_eq_leaves_iff, ← oneSet_eq_leaves_iff]
    constructor
    · rintro ⟨s, u₁, u₂, d₁, d₂, -, hd, hl, hr⟩
      cases s
      · simp at hd
      · exact ⟨(achievable_true_zero f l u₁).1 (hl.mono le_rfl (by simp at hd; omega)),
          (achievable_true_zero f r u₂).1 (hr.mono le_rfl (by simp at hd; omega))⟩
    · rintro ⟨hl, hr⟩
      exact ⟨true, 0, 0, 0, 0, by simp, by simp,
        (achievable_true_zero f l 0).2 hl, (achievable_true_zero f r 0).2 hr⟩

/-- **No change from the state of the parent.** From a parent in state $0$, a character is
achievable within no change $0 \to 1$ and any budget $d$ of changes $1 \to 0$ exactly when it puts
every leaf in state $0$.

Source: derived here. -/
theorem achievable_false_zero_iff (f : Fin N → Bool) (t : PlaneTree (Fin N)) (d : ℕ) :
    Achievable t false 0 d f ↔ ∀ a ∈ t.leaves, f a = false := by
  rw [achievable_false_zero, oneSet, Finset.filter_eq_empty_iff]
  simp

/-- **No change from the state of the parent.** From a parent in state $1$, a character is
achievable within any budget $u$ of changes $0 \to 1$ and no change $1 \to 0$ exactly when it puts
every leaf in state $1$.

Source: derived here. -/
theorem achievable_true_zero_iff (f : Fin N → Bool) (t : PlaneTree (Fin N)) (u : ℕ) :
    Achievable t true u 0 f ↔ ∀ a ∈ t.leaves, f a = true := by
  rw [achievable_true_zero, oneSet_eq_leaves_iff]
  simp

/-- **Persistent characters on a node.** A character is persistent on `node l r`, that is,
achievable from a parent in state $0$ within one change $0 \to 1$ and one change $1 \to 0$, exactly
when it is persistent on one of $l$, $r$ and puts every leaf of the other in state $0$, or it is
achievable from a parent in state $1$ within no change $0 \to 1$ and one change $1 \to 0$ on one of
$l$, $r$ and puts every leaf of the other in state $1$.

Source: derived here. -/
theorem achievable_node_persistent (l r : PlaneTree (Fin N)) (f : Fin N → Bool) :
    Achievable (.node l r) false 1 1 f ↔
      (Achievable l false 1 1 f ∧ ∀ a ∈ r.leaves, f a = false) ∨
      ((∀ a ∈ l.leaves, f a = false) ∧ Achievable r false 1 1 f) ∨
      (Achievable l true 0 1 f ∧ ∀ a ∈ r.leaves, f a = true) ∨
      ((∀ a ∈ l.leaves, f a = true) ∧ Achievable r true 0 1 f) := by
  rw [achievable_node]
  constructor
  · rintro ⟨s, u₁, u₂, d₁, d₂, hu, hd, hl, hr⟩
    cases s
    · simp only [Bool.false_eq_true, and_false, ↓reduceIte, zero_add] at hu hd
      rcases Nat.eq_zero_or_pos u₁ with h0 | h0
      · exact Or.inr (Or.inl ⟨(achievable_false_zero_iff f l d₁).1 (h0 ▸ hl),
          hr.mono (by omega) (by omega)⟩)
      · exact Or.inl ⟨hl.mono (by omega) (by omega),
          (achievable_false_zero_iff f r d₂).1 (hr.mono (by omega) le_rfl)⟩
    · simp only [and_self, ↓reduceIte, Bool.false_eq_true] at hu hd
      rcases Nat.eq_zero_or_pos d₁ with h0 | h0
      · exact Or.inr (Or.inr (Or.inr ⟨(achievable_true_zero_iff f l u₁).1 (h0 ▸ hl),
          hr.mono (by omega) (by omega)⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hl.mono (by omega) (by omega),
          (achievable_true_zero_iff f r u₂).1 (hr.mono le_rfl (by omega))⟩))
  · rintro (⟨hl, hr⟩ | ⟨hl, hr⟩ | ⟨hl, hr⟩ | ⟨hl, hr⟩)
    · exact ⟨false, 1, 0, 1, 0, by simp, by simp, hl, (achievable_false_zero_iff f r 0).2 hr⟩
    · exact ⟨false, 0, 1, 0, 1, by simp, by simp, (achievable_false_zero_iff f l 0).2 hl, hr⟩
    · exact ⟨true, 0, 0, 1, 0, by simp, by simp, hl, (achievable_true_zero_iff f r 0).2 hr⟩
    · exact ⟨true, 0, 0, 0, 1, by simp, by simp, (achievable_true_zero_iff f l 0).2 hl, hr⟩

/-- **One change down on a node.** A character is achievable on `node l r` from a parent in state
$1$ within no change $0 \to 1$ and one change $1 \to 0$ exactly when it puts every leaf of $l$ and
of $r$ in state $0$, or it is so achievable on one of $l$, $r$ and puts every leaf of the other in
state $1$.

Source: derived here. -/
theorem achievable_node_down (l r : PlaneTree (Fin N)) (f : Fin N → Bool) :
    Achievable (.node l r) true 0 1 f ↔
      ((∀ a ∈ l.leaves, f a = false) ∧ ∀ a ∈ r.leaves, f a = false) ∨
      (Achievable l true 0 1 f ∧ ∀ a ∈ r.leaves, f a = true) ∨
      ((∀ a ∈ l.leaves, f a = true) ∧ Achievable r true 0 1 f) := by
  rw [achievable_node]
  constructor
  · rintro ⟨s, u₁, u₂, d₁, d₂, hu, hd, hl, hr⟩
    cases s
    · simp only [Bool.true_eq_false, false_and, ↓reduceIte, zero_add, and_self] at hu hd
      exact Or.inl ⟨(achievable_false_zero_iff f l d₁).1 (hl.mono (by omega) le_rfl),
        (achievable_false_zero_iff f r d₂).1 (hr.mono (by omega) le_rfl)⟩
    · simp only [Bool.true_eq_false, false_and, ↓reduceIte, zero_add, and_false] at hu hd
      rcases Nat.eq_zero_or_pos d₁ with h0 | h0
      · exact Or.inr (Or.inr ⟨(achievable_true_zero_iff f l u₁).1 (h0 ▸ hl),
          hr.mono (by omega) (by omega)⟩)
      · exact Or.inr (Or.inl ⟨hl.mono (by omega) (by omega),
          (achievable_true_zero_iff f r u₂).1 (hr.mono le_rfl (by omega))⟩)
  · rintro (⟨hl, hr⟩ | ⟨hl, hr⟩ | ⟨hl, hr⟩)
    · exact ⟨false, 0, 0, 0, 0, by simp, by simp, (achievable_false_zero_iff f l 0).2 hl,
        (achievable_false_zero_iff f r 0).2 hr⟩
    · exact ⟨true, 0, 0, 1, 0, by simp, by simp, hl, (achievable_true_zero_iff f r 0).2 hr⟩
    · exact ⟨true, 0, 0, 0, 1, by simp, by simp, (achievable_true_zero_iff f l 0).2 hl, hr⟩

/-- **One change down is persistent.** A character achievable on $t$ from a parent in state $1$
within no change $0 \to 1$ and one change $1 \to 0$ is achievable from a parent in state $0$ within
one change of each kind.

Source: derived here. -/
theorem achievable_false_of_achievable_true {t : PlaneTree (Fin N)} {f : Fin N → Bool}
    (h : Achievable t true 0 1 f) : Achievable t false 1 1 f := by
  obtain ⟨s, x, hx, hu, hd⟩ := h
  refine ⟨s, x, hx, ?_, ?_⟩ <;> cases s <;> simp at hu hd ⊢ <;> omega

/-- **All leaves in state `0`.** A character that puts every leaf of $t$ in state $0$ is achievable
on $t$ from a parent in state $1$ within no change $0 \to 1$ and one change $1 \to 0$.

Source: derived here. -/
theorem achievable_true_of_const_false {t : PlaneTree (Fin N)} {f : Fin N → Bool}
    (h : ∀ a ∈ t.leaves, f a = false) : Achievable t true 0 1 f := by
  obtain ⟨s, x, hx, hu, hd⟩ := (achievable_false_zero_iff f t 0).2 h
  refine ⟨s, x, hx, ?_, ?_⟩ <;> cases s <;> simp at hu hd ⊢ <;> omega

/-! ### Membership of a union of left and right parts -/

section Parts

variable {A B X Y : Finset (Fin N)}

private theorem union_mem_left {S : Finset (Finset (Fin N))} (hAB : Disjoint A B)
    (hS : ∀ F ∈ S, F ⊆ A) (hX : X ⊆ A) (hY : Y ⊆ B) : X ∪ Y ∈ S ↔ X ∈ S ∧ Y = ∅ := by
  constructor
  · intro h
    have := (union_eq_union_iff hAB hX (hS _ h) hY (Finset.empty_subset B)).1
      (Finset.union_empty _).symm
    exact ⟨this.1 ▸ h, this.2⟩
  · rintro ⟨h, rfl⟩
    rwa [Finset.union_empty]

private theorem union_mem_right {S : Finset (Finset (Fin N))} (hAB : Disjoint A B)
    (hS : ∀ F ∈ S, F ⊆ B) (hX : X ⊆ A) (hY : Y ⊆ B) : X ∪ Y ∈ S ↔ X = ∅ ∧ Y ∈ S := by
  constructor
  · intro h
    have := (union_eq_union_iff hAB hX (Finset.empty_subset A) hY (hS _ h)).1
      (Finset.empty_union _).symm
    exact ⟨this.1, this.2 ▸ h⟩
  · rintro ⟨rfl, h⟩
    rwa [Finset.empty_union]

private theorem union_mem_image_left {S : Finset (Finset (Fin N))} (hAB : Disjoint A B)
    (hS : ∀ F ∈ S, F ⊆ A) (hX : X ⊆ A) (hY : Y ⊆ B) :
    X ∪ Y ∈ S.image (· ∪ B) ↔ X ∈ S ∧ Y = B := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨F, hF, h⟩
    have := (union_eq_union_iff hAB (hS _ hF) hX le_rfl hY).1 h
    exact ⟨this.1 ▸ hF, this.2.symm⟩
  · rintro ⟨h, rfl⟩
    exact ⟨X, h, rfl⟩

private theorem union_mem_image_right {S : Finset (Finset (Fin N))} (hAB : Disjoint A B)
    (hS : ∀ F ∈ S, F ⊆ B) (hX : X ⊆ A) (hY : Y ⊆ B) :
    X ∪ Y ∈ S.image (A ∪ ·) ↔ X = A ∧ Y ∈ S := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨G, hG, h⟩
    have := (union_eq_union_iff hAB le_rfl hX (hS _ hG) hY).1 h
    exact ⟨this.1.symm, this.2 ▸ hG⟩
  · rintro ⟨rfl, h⟩
    exact ⟨Y, h, rfl⟩

end Parts

private theorem disjoint_leaves {l r : PlaneTree (Fin N)} (h : (PlaneTree.node l r).leaves.Nodup) :
    Disjoint l.leaves.toFinset r.leaves.toFinset :=
  Multiset.disjoint_toFinset.mpr (Multiset.nodup_add.mp h).2.2

private theorem achievable_true_one (f : Fin N → Bool) :
    ∀ t : PlaneTree (Fin N), t.leaves.Nodup → (Achievable t true 0 1 f ↔ oneSet f t ∈ dSets t)
  | .leaf a, _ => by
    rw [achievable_leaf, oneSet_leaf]
    cases f a <;> simp [dSets]
  | .node l r, ht => by
    have hl := (Multiset.nodup_add.mp ht).1
    have hr := (Multiset.nodup_add.mp ht).2.1
    have hd := disjoint_leaves ht
    have hX : oneSet f l ⊆ l.leaves.toFinset := Finset.filter_subset _ _
    have hY : oneSet f r ⊆ r.leaves.toFinset := Finset.filter_subset _ _
    rw [achievable_node, oneSet_node, dSets, Finset.mem_insert, Finset.mem_union,
      union_mem_image_left hd (fun _ => subset_of_mem_dSets) hX hY,
      union_mem_image_right hd (fun _ => subset_of_mem_dSets) hX hY, Finset.union_eq_empty]
    constructor
    · rintro ⟨s, u₁, u₂, d₁, d₂, hu, hd', hl', hr'⟩
      cases s
      · simp at hu hd'
        exact Or.inl ⟨(achievable_false_zero f l d₁).1 (hl'.mono (by omega) le_rfl),
          (achievable_false_zero f r d₂).1 (hr'.mono (by omega) le_rfl)⟩
      · simp at hu hd'
        rcases Nat.eq_zero_or_pos d₁ with h0 | h0
        · exact Or.inr (Or.inr ⟨(achievable_true_zero f l u₁).1 (h0 ▸ hl'),
            (achievable_true_one f r hr).1 (hr'.mono (by omega) (by omega))⟩)
        · exact Or.inr (Or.inl ⟨(achievable_true_one f l hl).1 (hl'.mono (by omega) (by omega)),
            (achievable_true_zero f r u₂).1 (hr'.mono le_rfl (by omega))⟩)
    · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
      · exact ⟨false, 0, 0, 0, 0, by simp, by simp,
          (achievable_false_zero f l 0).2 h₁, (achievable_false_zero f r 0).2 h₂⟩
      · exact ⟨true, 0, 0, 1, 0, by simp, by simp,
          (achievable_true_one f l hl).2 h₁, (achievable_true_zero f r 0).2 h₂⟩
      · exact ⟨true, 0, 0, 0, 1, by simp, by simp,
          (achievable_true_zero f l 0).2 h₁, (achievable_true_one f r hr).2 h₂⟩

private theorem achievable_false_one (f : Fin N → Bool) :
    ∀ t : PlaneTree (Fin N), t.leaves.Nodup → (Achievable t false 1 1 f ↔ oneSet f t ∈ pSets t)
  | .leaf a, _ => by
    rw [achievable_leaf, oneSet_leaf]
    cases f a <;> simp [pSets]
  | .node l r, ht => by
    have hl := (Multiset.nodup_add.mp ht).1
    have hr := (Multiset.nodup_add.mp ht).2.1
    have hd := disjoint_leaves ht
    have hX : oneSet f l ⊆ l.leaves.toFinset := Finset.filter_subset _ _
    have hY : oneSet f r ⊆ r.leaves.toFinset := Finset.filter_subset _ _
    rw [achievable_node, oneSet_node, pSets, Finset.mem_union, Finset.mem_union, Finset.mem_union,
      union_mem_left hd (fun _ => subset_of_mem_pSets) hX hY,
      union_mem_right hd (fun _ => subset_of_mem_pSets) hX hY,
      union_mem_image_left hd (fun _ => subset_of_mem_dSets) hX hY,
      union_mem_image_right hd (fun _ => subset_of_mem_dSets) hX hY]
    constructor
    · rintro ⟨s, u₁, u₂, d₁, d₂, hu, hd', hl', hr'⟩
      cases s
      · simp at hu hd'
        rcases Nat.eq_zero_or_pos u₁ with h0 | h0
        · exact Or.inl (Or.inr ⟨(achievable_false_zero f l d₁).1 (h0 ▸ hl'),
            (achievable_false_one f r hr).1 (hr'.mono (by omega) (by omega))⟩)
        · exact Or.inl (Or.inl ⟨(achievable_false_one f l hl).1 (hl'.mono (by omega) (by omega)),
            (achievable_false_zero f r d₂).1 (hr'.mono (by omega) le_rfl)⟩)
      · simp at hu hd'
        rcases Nat.eq_zero_or_pos d₁ with h0 | h0
        · exact Or.inr (Or.inr ⟨(achievable_true_zero f l u₁).1 (h0 ▸ hl'),
            (achievable_true_one f r hr).1 (hr'.mono (by omega) (by omega))⟩)
        · exact Or.inr (Or.inl ⟨(achievable_true_one f l hl).1 (hl'.mono (by omega) (by omega)),
            (achievable_true_zero f r u₂).1 (hr'.mono le_rfl (by omega))⟩)
    · rintro ((⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
      · exact ⟨false, 1, 0, 1, 0, by simp, by simp,
          (achievable_false_one f l hl).2 h₁, (achievable_false_zero f r 0).2 h₂⟩
      · exact ⟨false, 0, 1, 0, 1, by simp, by simp,
          (achievable_false_zero f l 0).2 h₁, (achievable_false_one f r hr).2 h₂⟩
      · exact ⟨true, 0, 0, 1, 0, by simp, by simp,
          (achievable_true_one f l hl).2 h₁, (achievable_true_zero f r 0).2 h₂⟩
      · exact ⟨true, 0, 0, 0, 1, by simp, by simp,
          (achievable_true_zero f l 0).2 h₁, (achievable_true_one f r hr).2 h₂⟩

/-! ### Counting -/

private theorem leaves_nonempty (t : PlaneTree (Fin N)) : t.leaves.toFinset.Nonempty :=
  Multiset.toFinset_nonempty.mpr t.leaves_ne_zero

/-- The two images in the recursion of `dSets` and `pSets` meet in one set. -/
private theorem card_union_images {l r : PlaneTree (Fin N)}
    (ht : (PlaneTree.node l r).leaves.Nodup) :
    ((dSets l).image (· ∪ r.leaves.toFinset) ∪ (dSets r).image (l.leaves.toFinset ∪ ·)).card + 1 =
      (dSets l).card + (dSets r).card := by
  have hd := disjoint_leaves ht
  have hA : ((dSets l).image (· ∪ r.leaves.toFinset)).card = (dSets l).card :=
    Finset.card_image_of_injOn fun F hF G hG h =>
      ((union_eq_union_iff hd (subset_of_mem_dSets hF) (subset_of_mem_dSets hG) le_rfl
        le_rfl).1 h).1
  have hB : ((dSets r).image (l.leaves.toFinset ∪ ·)).card = (dSets r).card :=
    Finset.card_image_of_injOn fun F hF G hG h =>
      ((union_eq_union_iff hd le_rfl le_rfl (subset_of_mem_dSets hF)
        (subset_of_mem_dSets hG)).1 h).2
  have hAB : (dSets l).image (· ∪ r.leaves.toFinset) ∩ (dSets r).image (l.leaves.toFinset ∪ ·) =
      {l.leaves.toFinset ∪ r.leaves.toFinset} := by
    ext X
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨F, hF, rfl⟩, ⟨G, hG, h⟩⟩
      have := (union_eq_union_iff hd le_rfl (subset_of_mem_dSets hF) (subset_of_mem_dSets hG)
        le_rfl).1 h
      rw [← this.1]
    · rintro rfl
      exact ⟨⟨_, leaves_mem_dSets l, rfl⟩, ⟨_, leaves_mem_dSets r, rfl⟩⟩
  have := Finset.card_union_add_card_inter ((dSets l).image (· ∪ r.leaves.toFinset))
    ((dSets r).image (l.leaves.toFinset ∪ ·))
  rw [hAB, Finset.card_singleton, hA, hB] at this
  exact this

private theorem card_dSets : ∀ t : PlaneTree (Fin N), t.leaves.Nodup →
    (dSets t).card = 2 * t.leaves.card
  | .leaf a, _ => by simp [dSets, PlaneTree.leaves]
  | .node l r, ht => by
    have hl := (Multiset.nodup_add.mp ht).1
    have hr := (Multiset.nodup_add.mp ht).2.1
    have h0 : ∅ ∉ (dSets l).image (· ∪ r.leaves.toFinset) ∪
        (dSets r).image (l.leaves.toFinset ∪ ·) := by
      simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
      exact ⟨fun F _ h => (leaves_nonempty r).ne_empty (Finset.union_eq_empty.mp h).2,
        fun G _ h => (leaves_nonempty l).ne_empty (Finset.union_eq_empty.mp h).1⟩
    have := card_union_images ht
    rw [dSets, Finset.card_insert_of_notMem h0, PlaneTree.leaves, Multiset.card_add]
    rw [card_dSets l hl, card_dSets r hr] at this
    omega

-- The count follows the recursion of the tree instead of the source's count of pairs of vertices
-- of the first Fitch phase (Lemma 5, p. 17, and the proof of Theorem 2, pp. 19–20): the sets of
-- leaves in state `1` of the persistent characters of `node l r` are those of `l`, those of `r`,
-- and the `2 n - 1` nonempty sets realized from a root in state `1` with at most one change
-- `1 → 0`, three sets being shared.
private theorem card_pSets_node {l r : PlaneTree (Fin N)} (ht : (PlaneTree.node l r).leaves.Nodup) :
    (pSets (.node l r)).card + 4 =
      (pSets l).card + (pSets r).card + 2 * (PlaneTree.node l r).leaves.card := by
  have hl := (Multiset.nodup_add.mp ht).1
  have hr := (Multiset.nodup_add.mp ht).2.1
  have hd := disjoint_leaves ht
  set C := (dSets l).image (· ∪ r.leaves.toFinset) ∪ (dSets r).image (l.leaves.toFinset ∪ ·)
    with hC
  have hPP : pSets l ∩ pSets r = {∅} := by
    ext X
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact Finset.subset_empty.mp (Finset.disjoint_iff_inter_eq_empty.mp hd ▸
        Finset.subset_inter (subset_of_mem_pSets h₁) (subset_of_mem_pSets h₂))
    · rintro rfl
      exact ⟨empty_mem_pSets l, empty_mem_pSets r⟩
  have hPC : (pSets l ∪ pSets r) ∩ C = {l.leaves.toFinset, r.leaves.toFinset} := by
    ext X
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, hC]
    constructor
    · rintro ⟨h₁ | h₁, h₂ | h₂⟩
      · rw [← Finset.union_empty X, union_mem_image_left hd (fun _ => subset_of_mem_dSets)
          (subset_of_mem_pSets h₁) (Finset.empty_subset _)] at h₂
        exact absurd h₂.2.symm (leaves_nonempty r).ne_empty
      · rw [← Finset.union_empty X, union_mem_image_right hd (fun _ => subset_of_mem_dSets)
          (subset_of_mem_pSets h₁) (Finset.empty_subset _)] at h₂
        exact Or.inl h₂.1
      · rw [← Finset.empty_union X, union_mem_image_left hd (fun _ => subset_of_mem_dSets)
          (Finset.empty_subset _) (subset_of_mem_pSets h₁)] at h₂
        exact Or.inr h₂.2
      · rw [← Finset.empty_union X, union_mem_image_right hd (fun _ => subset_of_mem_dSets)
          (Finset.empty_subset _) (subset_of_mem_pSets h₁)] at h₂
        exact absurd h₂.1.symm (leaves_nonempty l).ne_empty
    · rintro (rfl | rfl)
      · refine ⟨Or.inl (leaves_mem_pSets l), Or.inr ?_⟩
        have := (union_mem_image_right (X := l.leaves.toFinset) (Y := ∅) hd
          (fun _ => subset_of_mem_dSets) le_rfl (Finset.empty_subset _)).2
          ⟨rfl, empty_mem_dSets r⟩
        rwa [Finset.union_empty] at this
      · refine ⟨Or.inr (leaves_mem_pSets r), Or.inl ?_⟩
        have := (union_mem_image_left (X := ∅) (Y := r.leaves.toFinset) hd
          (fun _ => subset_of_mem_dSets) (Finset.empty_subset _) le_rfl).2
          ⟨empty_mem_dSets l, rfl⟩
        rwa [Finset.empty_union] at this
  have hne : l.leaves.toFinset ≠ r.leaves.toFinset := fun h =>
    (leaves_nonempty l).ne_empty (Finset.disjoint_self_iff_empty _ |>.mp (h ▸ hd))
  have h₁ := Finset.card_union_add_card_inter (pSets l) (pSets r)
  have h₂ := Finset.card_union_add_card_inter (pSets l ∪ pSets r) C
  have h₃ : C.card + 1 = (dSets l).card + (dSets r).card := card_union_images ht
  rw [hPP, Finset.card_singleton] at h₁
  rw [hPC, Finset.card_pair hne] at h₂
  rw [card_dSets l hl, card_dSets r hr] at h₃
  rw [pSets, ← hC, PlaneTree.leaves, Multiset.card_add]
  omega

/-- The sum of the depths of the leaves of a planar binary tree, by recursion on the tree. -/
private def depthSum {α : Type*} : PlaneTree α → ℕ
  | .leaf _ => 0
  | .node l r => depthSum l + depthSum r + l.leaves.card + r.leaves.card

private theorem card_pSets_add : ∀ t : PlaneTree (Fin N), t.leaves.Nodup →
    (pSets t).card + 2 * t.leaves.card = 2 * depthSum t + 4
  | .leaf _, _ => by simp [pSets, PlaneTree.leaves, depthSum]
  | .node l r, ht => by
    have h := card_pSets_node ht
    have hl := card_pSets_add l (Multiset.nodup_add.mp ht).1
    have hr := card_pSets_add r (Multiset.nodup_add.mp ht).2.1
    simp only [PlaneTree.leaves, Multiset.card_add, depthSum] at h ⊢
    omega

private theorem card_pSets_le : ∀ t : PlaneTree (Fin N), t.leaves.Nodup →
    (pSets t).card + t.leaves.card ≤ t.leaves.card ^ 2 + 2
  | .leaf _, _ => by simp [pSets, PlaneTree.leaves]
  | .node l r, ht => by
    have h := card_pSets_node ht
    have hl := card_pSets_le l (Multiset.nodup_add.mp ht).1
    have hr := card_pSets_le r (Multiset.nodup_add.mp ht).2.1
    have ha : 1 ≤ l.leaves.card := Multiset.card_pos.mpr l.leaves_ne_zero
    have hb : 1 ≤ r.leaves.card := Multiset.card_pos.mpr r.leaves_ne_zero
    simp only [PlaneTree.leaves, Multiset.card_add] at h ⊢
    nlinarith [Nat.mul_le_mul (Nat.sub_le_sub_right ha 1) (Nat.sub_le_sub_right hb 1),
      Nat.sub_add_cancel ha, Nat.sub_add_cancel hb]

private theorem card_pSets_ge : ∀ t : PlaneTree (Fin N), t.leaves.Nodup → ∀ k : ℕ,
    2 * (t.leaves.card : ℤ) * k - 2 ^ (k + 1) + 4 ≤ (pSets t).card
  | .leaf _, _, k => by
    have := Nat.lt_two_pow_self (n := k)
    simp only [pSets, PlaneTree.leaves, Multiset.card_singleton]
    rw [Finset.card_pair (Finset.singleton_ne_empty _).symm, pow_succ]
    push_cast
    have : (k : ℤ) + 1 ≤ 2 ^ k := by exact_mod_cast this
    linarith
  | .node l r, ht, k => by
    have h := card_pSets_node ht
    have hl := card_pSets_ge l (Multiset.nodup_add.mp ht).1 (k - 1)
    have hr := card_pSets_ge r (Multiset.nodup_add.mp ht).2.1 (k - 1)
    have ha : 1 ≤ l.leaves.card := Multiset.card_pos.mpr l.leaves_ne_zero
    have hb : 1 ≤ r.leaves.card := Multiset.card_pos.mpr r.leaves_ne_zero
    simp only [PlaneTree.leaves, Multiset.card_add] at h ⊢
    have h' : ((pSets (.node l r)).card : ℤ) + 4 =
        (pSets l).card + (pSets r).card + 2 * (l.leaves.card + r.leaves.card) := by
      exact_mod_cast h
    rcases k with _ | k
    · simp at hl hr ⊢
      linarith
    · simp only [Nat.add_sub_cancel] at hl hr
      rw [pow_succ] at hl hr
      rw [pow_succ, pow_succ]
      push_cast
      nlinarith

/-- Characters are counted through their sets of leaves in state `1`. -/
private theorem card_subtype_eq_card (t : PlaneTree (Fin N)) (ht : t.leaves = Finset.univ.val)
    (P : (Fin N → Bool) → Prop) (S : Finset (Finset (Fin N))) (hS : ∀ f, P f ↔ oneSet f t ∈ S) :
    Nat.card {f // P f} = S.card := by
  classical
  have hL : t.leaves.toFinset = Finset.univ := by rw [ht, Finset.val_toFinset]
  have hone : ∀ F : Finset (Fin N), oneSet (fun a => decide (a ∈ F)) t = F := fun F => by
    ext a
    simp [oneSet, hL]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Finset.card_bij' (fun f _ => oneSet f t) (fun F _ a => decide (a ∈ F)) ?_ ?_ ?_ ?_
  · exact fun f hf => (hS f).1 (Finset.mem_filter.mp hf).2
  · exact fun F hF => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hS _).2 (by rwa [hone])⟩
  · intro f _
    funext a
    simp [oneSet, hL]
  · exact fun F _ => hone F

private theorem persistentCount_eq_card (t : PlaneTree (Fin N))
    (ht : t.leaves = Finset.univ.val) : persistentCount t = (pSets t).card :=
  card_subtype_eq_card t ht _ _ fun f =>
    (isPersistent_iff_achievable f t).trans (achievable_false_one f t (ht ▸ Finset.univ.nodup))

/-! ### Changes counted by the parsimony score -/

private theorem isUnitCost_unitTree : ∀ t : PlaneTree (Fin N), IsUnitCost (unitTree (S := Bool) t)
  | .leaf _ => trivial
  | .node l r => ⟨rfl, rfl, isUnitCost_unitTree l, isUnitCost_unitTree r⟩

private theorem untrop_unitCost (a b : Bool) :
    MinTropical.untrop (unitCost a b) =
      (((if a = false ∧ b = true then 1 else 0) + (if a = true ∧ b = false then 1 else 0) : ℕ) :
        WithTop ℕ) := by
  cases a <;> cases b <;> rfl

private theorem edgeCost_of_isUnitCost {L : Type*} : ∀ (t : Tree L Bool Cost), IsUnitCost t →
    ∀ (s : Bool) (x : Labeling t),
      edgeCost t s x = ((transitions false true t s x + transitions true false t s x : ℕ) :
        WithTop ℕ)
  | .leaf _, _, _, _ => rfl
  | .node P l Q r, ⟨hP, hQ, hl, hr⟩, s, z => by
    subst hP hQ
    simp only [edgeCost, transitions]
    rw [edgeCost_of_isUnitCost l hl, edgeCost_of_isUnitCost r hr, untrop_unitCost,
      untrop_unitCost]
    push_cast
    abel

/-- **No change back without a change away.** For a labeled rooted binary tree whose root has
state $p$, if no edge goes from state $p$ at the parent to state $\lnot p$ at the child, then no
edge goes from state $\lnot p$ to state $p$.

Source: derived here. -/
theorem transitions_back_eq_zero {L R : Type*} (p : Bool) :
    ∀ (t : Tree L Bool R) (x : Labeling t),
      transitions p (!p) t p x = 0 → transitions (!p) p t p x = 0
  | .leaf _, _, _ => rfl
  | .node _ l _ r, ((s₁, x₁), (s₂, x₂)), h => by
    simp only [transitions] at h ⊢
    have h₁ : s₁ = p := by cases p <;> cases s₁ <;> simp_all
    have h₂ : s₂ = p := by cases p <;> cases s₂ <;> simp_all
    rw [h₁, h₂] at h ⊢
    rw [transitions_back_eq_zero p l x₁ (by omega), transitions_back_eq_zero p r x₂ (by omega)]
    cases p <;> simp

/-- The parsimony score is at most `c` exactly when some extension changes on at most `c` edges. -/
private theorem fitch_le_iff (f : Fin N → Bool) (t : PlaneTree (Fin N)) (c : ℕ) :
    (fitch f (unitTree (S := Bool) t)).2 ≤ c ↔ ∃ (s : Bool) (x : Labeling (unitTree (S := Bool) t)),
      Agrees f (unitTree t) s x ∧
        transitions false true (unitTree t) s x + transitions true false (unitTree t) s x ≤ c := by
  have hs := fitch_score_eq f (unitTree (S := Bool) t) (isUnitCost_unitTree t)
  constructor
  · intro h
    obtain ⟨s, -, hs'⟩ := Finset.exists_mem_eq_inf Finset.univ Finset.univ_nonempty
      (sankoff f (unitTree (S := Bool) t))
    have hfin : sankoff f (unitTree (S := Bool) t) s ≠ ⊤ := by
      rw [← hs', ← hs]
      exact WithTop.coe_ne_top
    obtain ⟨x, hx, hcost⟩ := exists_edgeCost_eq_sankoff f _ s hfin
    refine ⟨s, x, hx, ?_⟩
    rw [edgeCost_of_isUnitCost _ (isUnitCost_unitTree t), ← hs', ← hs] at hcost
    exact (WithTop.coe_inj.mp hcost).le.trans h
  · rintro ⟨s, x, hx, hc⟩
    have h₁ := sankoff_le_edgeCost f _ s x hx
    rw [edgeCost_of_isUnitCost _ (isUnitCost_unitTree t)] at h₁
    have h₂ : ((fitch f (unitTree (S := Bool) t)).2 : WithTop ℕ) ≤
        ((transitions false true (unitTree t) s x + transitions true false (unitTree t) s x : ℕ) :
          WithTop ℕ) := hs ▸ (Finset.inf_le (Finset.mem_univ s)).trans h₁
    exact (WithTop.coe_le_coe.mp h₂).trans hc

/-- **Persistent characters have parsimony score at most two.** Let $t$ be a planar rooted binary
tree whose leaves are labeled by elements of $X = \{0, \dots, n - 1\}$. A character persistent on
$t$ has parsimony score $l(f, t) \le 2$.

Source: [K. Wicke and M. Fischer, *Combinatorial views on persistent characters in phylogenetics*
(Theorem 1, part 1, p. 8)][wicke2020persistent], which states it for rooted binary phylogenetic
trees whose leaves carry each taxon exactly once; other leaf labelings are derived here. -/
theorem fitch_le_two_of_isPersistent {f : Fin N → Bool} {t : PlaneTree (Fin N)}
    (h : IsPersistent f t) : (fitch f (unitTree (S := Bool) t)).2 ≤ 2 := by
  obtain ⟨s, x, hx, hu, hd⟩ := h
  exact (fitch_le_iff f t 2).2 ⟨s, x, hx, by omega⟩

/-- **Characters of parsimony score at most one are persistent.** Let $t$ be a planar rooted
binary tree whose leaves are labeled by elements of $X = \{0, \dots, n - 1\}$. A character of
parsimony score $l(f, t) \le 1$ is persistent on $t$.

Source: [K. Wicke and M. Fischer, *Combinatorial views on persistent characters in phylogenetics*
(Theorem 1, part 2, p. 8)][wicke2020persistent], which states it for rooted binary phylogenetic
trees whose leaves carry each taxon exactly once; other leaf labelings are derived here. -/
theorem isPersistent_of_fitch_le_one {f : Fin N → Bool} {t : PlaneTree (Fin N)}
    (h : (fitch f (unitTree (S := Bool) t)).2 ≤ 1) : IsPersistent f t := by
  obtain ⟨s, x, hx, hc⟩ := (fitch_le_iff f t 1).1 h
  refine ⟨s, x, hx, ?_, by omega⟩
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    omega
  · have := transitions_back_eq_zero true (unitTree (S := Bool) t) x
    simp only [Bool.not_true, ↓reduceIte] at this ⊢
    omega

/-! ### Characters of parsimony score at most one -/

/-- The sets of leaves in state `1` realizable from a parent in state `0` with at most one change
`0 → 1` and no change `1 → 0`. -/
private def uSets : PlaneTree (Fin N) → Finset (Finset (Fin N))
  | .leaf a => {∅, {a}}
  | .node l r => insert (PlaneTree.node l r).leaves.toFinset (uSets l ∪ uSets r)

private theorem uSets_spec : ∀ t : PlaneTree (Fin N), t.leaves.Nodup →
    (∀ F ∈ uSets t, F ⊆ t.leaves.toFinset) ∧ ∅ ∈ uSets t ∧ t.leaves.toFinset ∈ uSets t ∧
      (uSets t).card = 2 * t.leaves.card
  | .leaf a, _ => by
    refine ⟨fun F hF => ?_, by simp [uSets], by simp [uSets, PlaneTree.leaves], by
      simp [uSets, PlaneTree.leaves]⟩
    simp only [uSets, Finset.mem_insert, Finset.mem_singleton] at hF
    rcases hF with rfl | rfl <;> simp [PlaneTree.leaves]
  | .node l r, ht => by
    obtain ⟨hl₁, hl₂, -, hl₄⟩ := uSets_spec l (Multiset.nodup_add.mp ht).1
    obtain ⟨hr₁, -, -, hr₄⟩ := uSets_spec r (Multiset.nodup_add.mp ht).2.1
    have hd := disjoint_leaves ht
    have hL : (PlaneTree.node l r).leaves.toFinset = l.leaves.toFinset ∪ r.leaves.toFinset := by
      rw [PlaneTree.leaves, Multiset.toFinset_add]
    have hsub : ∀ F ∈ uSets l ∪ uSets r, F ⊆ (PlaneTree.node l r).leaves.toFinset := by
      intro F hF
      rw [hL]
      rcases Finset.mem_union.mp hF with h | h
      · exact (hl₁ F h).trans Finset.subset_union_left
      · exact (hr₁ F h).trans Finset.subset_union_right
    have hnot : (PlaneTree.node l r).leaves.toFinset ∉ uSets l ∪ uSets r := by
      rw [hL, Finset.mem_union]
      rintro (h | h)
      · exact (leaves_nonempty r).ne_empty (Finset.disjoint_self_iff_empty _ |>.mp
          (Finset.disjoint_of_subset_left (Finset.union_subset_right (hl₁ _ h)) hd))
      · exact (leaves_nonempty l).ne_empty (Finset.disjoint_self_iff_empty _ |>.mp
          (Finset.disjoint_of_subset_left (Finset.union_subset_left (hr₁ _ h)) hd.symm))
    have hint : uSets l ∩ uSets r = {∅} := by
      ext X
      simp only [Finset.mem_inter, Finset.mem_singleton]
      refine ⟨fun h => Finset.subset_empty.mp (Finset.disjoint_iff_inter_eq_empty.mp hd ▸
        Finset.subset_inter (hl₁ _ h.1) (hr₁ _ h.2)), ?_⟩
      rintro rfl
      exact ⟨hl₂, (uSets_spec r (Multiset.nodup_add.mp ht).2.1).2.1⟩
    refine ⟨fun F hF => ?_, ?_, Finset.mem_insert_self _ _, ?_⟩
    · rcases Finset.mem_insert.mp hF with rfl | h
      · exact le_rfl
      · exact hsub F h
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hl₂)
    · have := Finset.card_union_add_card_inter (uSets l) (uSets r)
      rw [hint, Finset.card_singleton, hl₄, hr₄] at this
      rw [uSets, Finset.card_insert_of_notMem hnot, PlaneTree.leaves, Multiset.card_add]
      omega

private theorem achievable_false_up (f : Fin N → Bool) :
    ∀ t : PlaneTree (Fin N), t.leaves.Nodup → (Achievable t false 1 0 f ↔ oneSet f t ∈ uSets t)
  | .leaf a, _ => by
    rw [achievable_leaf, oneSet_leaf]
    cases f a <;> simp [uSets]
  | .node l r, ht => by
    have hl := (Multiset.nodup_add.mp ht).1
    have hr := (Multiset.nodup_add.mp ht).2.1
    have hd := disjoint_leaves ht
    have hX : oneSet f l ⊆ l.leaves.toFinset := Finset.filter_subset _ _
    have hY : oneSet f r ⊆ r.leaves.toFinset := Finset.filter_subset _ _
    rw [achievable_node, oneSet_node, uSets, Finset.mem_insert, Finset.mem_union,
      union_mem_left hd (uSets_spec l hl).1 hX hY, union_mem_right hd (uSets_spec r hr).1 hX hY,
      PlaneTree.leaves, Multiset.toFinset_add, union_eq_union_iff hd hX le_rfl hY le_rfl]
    constructor
    · rintro ⟨s, u₁, u₂, d₁, d₂, hu, hd', hl', hr'⟩
      cases s
      · simp at hu hd'
        rcases Nat.eq_zero_or_pos u₁ with h0 | h0
        · exact Or.inr (Or.inr ⟨(achievable_false_zero f l d₁).1 (h0 ▸ hl'),
            (achievable_false_up f r hr).1 (hr'.mono (by omega) (by omega))⟩)
        · exact Or.inr (Or.inl ⟨(achievable_false_up f l hl).1 (hl'.mono (by omega) (by omega)),
            (achievable_false_zero f r d₂).1 (hr'.mono (by omega) le_rfl)⟩)
      · simp at hu hd'
        exact Or.inl ⟨(achievable_true_zero f l u₁).1 (hl'.mono le_rfl (by omega)),
          (achievable_true_zero f r u₂).1 (hr'.mono le_rfl (by omega))⟩
    · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
      · exact ⟨true, 0, 0, 0, 0, by simp, by simp,
          (achievable_true_zero f l 0).2 h₁, (achievable_true_zero f r 0).2 h₂⟩
      · exact ⟨false, 1, 0, 0, 0, by simp, by simp,
          (achievable_false_up f l hl).2 h₁, (achievable_false_zero f r 0).2 h₂⟩
      · exact ⟨false, 0, 1, 0, 0, by simp, by simp,
          (achievable_false_zero f l 0).2 h₁, (achievable_false_up f r hr).2 h₂⟩

/-- **Characters of parsimony score at most one.** A character has parsimony score at most $1$ on
$t$ exactly when it is achievable on $t$ from a parent in state $0$ within one change $0 \to 1$
and no change $1 \to 0$, or from a parent in state $1$ within no change $0 \to 1$ and one change
$1 \to 0$.

Source: derived here. -/
theorem fitch_le_one_iff (f : Fin N → Bool) (t : PlaneTree (Fin N)) :
    (fitch f (unitTree (S := Bool) t)).2 ≤ 1 ↔
      Achievable t false 1 0 f ∨ Achievable t true 0 1 f := by
  rw [fitch_le_iff]
  constructor
  · rintro ⟨s, x, hx, hc⟩
    have := transitions_back_eq_zero s (unitTree (S := Bool) t) x
    cases s
    · exact Or.inl ⟨false, x, hx, by simp; omega, by simp at this ⊢; omega⟩
    · exact Or.inr ⟨true, x, hx, by simp at this ⊢; omega, by simp; omega⟩
  · rintro (⟨s, x, hx, hu, hd⟩ | ⟨s, x, hx, hu, hd⟩) <;>
      exact ⟨s, x, hx, by cases s <;> simp at hu hd <;> omega⟩

/-- For a tree with at least two leaves, `4 n - 4` sets of leaves come from characters of
parsimony score at most one. -/
private theorem card_uSets_union_dSets {l r : PlaneTree (Fin N)}
    (ht : (PlaneTree.node l r).leaves.Nodup) :
    (uSets (.node l r) ∪ dSets (.node l r)).card + 4 = 4 * (PlaneTree.node l r).leaves.card := by
  have hl := (Multiset.nodup_add.mp ht).1
  have hr := (Multiset.nodup_add.mp ht).2.1
  have hd := disjoint_leaves ht
  have hl' := leaves_nonempty l
  have hr' := leaves_nonempty r
  have hL : (PlaneTree.node l r).leaves.toFinset = l.leaves.toFinset ∪ r.leaves.toFinset := by
    rw [PlaneTree.leaves, Multiset.toFinset_add]
  have hint : uSets (.node l r) ∩ dSets (.node l r) =
      {∅, l.leaves.toFinset, r.leaves.toFinset, (PlaneTree.node l r).leaves.toFinset} := by
    ext X
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, uSets, dSets,
      Finset.mem_union]
    constructor
    · rintro ⟨h₁ | h₁ | h₁, h₂⟩
      · exact Or.inr (Or.inr (Or.inr h₁))
      · have hX := (uSets_spec l hl).1 X h₁
        rw [← Finset.union_empty X, union_mem_image_left hd (fun _ => subset_of_mem_dSets) hX
          (Finset.empty_subset _), union_mem_image_right hd (fun _ => subset_of_mem_dSets) hX
          (Finset.empty_subset _)] at h₂
        rcases h₂ with h₂ | h₂ | h₂
        · exact Or.inl (by simpa using h₂)
        · exact absurd h₂.2.symm hr'.ne_empty
        · exact Or.inr (Or.inl h₂.1)
      · have hX := (uSets_spec r hr).1 X h₁
        rw [← Finset.empty_union X, union_mem_image_left hd (fun _ => subset_of_mem_dSets)
          (Finset.empty_subset _) hX, union_mem_image_right hd (fun _ => subset_of_mem_dSets)
          (Finset.empty_subset _) hX] at h₂
        rcases h₂ with h₂ | h₂ | h₂
        · exact Or.inl (by simpa using h₂)
        · exact Or.inr (Or.inr (Or.inl h₂.2))
        · exact absurd h₂.1.symm hl'.ne_empty
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨Or.inr (Or.inl (uSets_spec l hl).2.1), Or.inl rfl⟩
      · exact ⟨Or.inr (Or.inl (uSets_spec l hl).2.2.1), Or.inr (Or.inr
          (Finset.mem_image.mpr ⟨∅, empty_mem_dSets r, Finset.union_empty _⟩))⟩
      · exact ⟨Or.inr (Or.inr (uSets_spec r hr).2.2.1), Or.inr (Or.inl
          (Finset.mem_image.mpr ⟨∅, empty_mem_dSets l, Finset.empty_union _⟩))⟩
      · exact ⟨Or.inl rfl, Or.inr (Or.inl
          (Finset.mem_image.mpr ⟨_, leaves_mem_dSets l, hL.symm⟩))⟩
  have hsl : l.leaves.toFinset ⊆ (PlaneTree.node l r).leaves.toFinset :=
    hL ▸ Finset.subset_union_left
  have hsr : r.leaves.toFinset ⊆ (PlaneTree.node l r).leaves.toFinset :=
    hL ▸ Finset.subset_union_right
  have hne₁ : l.leaves.toFinset ≠ r.leaves.toFinset := fun h =>
    hl'.ne_empty (Finset.disjoint_self_iff_empty _ |>.mp (h ▸ hd))
  have hne₂ : l.leaves.toFinset ≠ (PlaneTree.node l r).leaves.toFinset := fun h =>
    hr'.ne_empty (Finset.disjoint_self_iff_empty _ |>.mp
      (Finset.disjoint_of_subset_left (h ▸ hsr) hd))
  have hne₃ : r.leaves.toFinset ≠ (PlaneTree.node l r).leaves.toFinset := fun h =>
    hl'.ne_empty (Finset.disjoint_self_iff_empty _ |>.mp
      (Finset.disjoint_of_subset_left (h ▸ hsl) hd.symm))
  have h₀ : (∅ : Finset (Fin N)) ∉
      ({l.leaves.toFinset, r.leaves.toFinset, (PlaneTree.node l r).leaves.toFinset} :
        Finset (Finset (Fin N))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hl'.ne_empty.symm, hr'.ne_empty.symm, (leaves_nonempty _).ne_empty.symm⟩
  have h₁ : l.leaves.toFinset ∉
      ({r.leaves.toFinset, (PlaneTree.node l r).leaves.toFinset} : Finset (Finset (Fin N))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne₁, hne₂⟩
  have := Finset.card_union_add_card_inter (uSets (.node l r)) (dSets (.node l r))
  rw [hint, Finset.card_insert_of_notMem h₀, Finset.card_insert_of_notMem h₁,
    Finset.card_pair hne₃, (uSets_spec _ ht).2.2.2, card_dSets _ ht] at this
  omega

private theorem card_pSets_caterpillar : ∀ t : PlaneTree (Fin N), t.leaves.Nodup →
    Epidemiology.TransmissionTrees.IsCaterpillar t.shape →
      (pSets t).card + t.leaves.card = t.leaves.card ^ 2 + 2
  | .leaf _, _, _ => by simp [pSets, PlaneTree.leaves]
  | .node l r, ht, hc => by
    have h := card_pSets_node ht
    simp only [PlaneTree.shape, Epidemiology.TransmissionTrees.IsCaterpillar] at hc
    rcases hc with ⟨hl, hc⟩ | ⟨hr, hc⟩
    · cases l with
      | node => simp [PlaneTree.shape] at hl
      | leaf a =>
        have hr := card_pSets_caterpillar r (Multiset.nodup_add.mp ht).2.1 hc
        rw [show pSets (.leaf a : PlaneTree (Fin N)) = {∅, {a}} from rfl,
          Finset.card_pair (Finset.singleton_ne_empty a).symm] at h
        simp only [PlaneTree.leaves, Multiset.card_add, Multiset.card_singleton] at h hr ⊢
        nlinarith
    · cases r with
      | node => simp [PlaneTree.shape] at hr
      | leaf a =>
        have hl := card_pSets_caterpillar l (Multiset.nodup_add.mp ht).1 hc
        rw [show pSets (.leaf a : PlaneTree (Fin N)) = {∅, {a}} from rfl,
          Finset.card_pair (Finset.singleton_ne_empty a).symm] at h
        simp only [PlaneTree.leaves, Multiset.card_add, Multiset.card_singleton] at h hl ⊢
        nlinarith

/-- A tree with the largest number `n ^ 2 - n + 2` of persistent characters is a caterpillar. -/
private theorem isCaterpillar_of_card_pSets : ∀ t : PlaneTree (Fin N), t.leaves.Nodup →
    (pSets t).card + t.leaves.card = t.leaves.card ^ 2 + 2 →
      Epidemiology.TransmissionTrees.IsCaterpillar t.shape
  | .leaf _, _, _ => trivial
  | .node l r, ht, h => by
    have hn := card_pSets_node ht
    have hl := card_pSets_le l (Multiset.nodup_add.mp ht).1
    have hr := card_pSets_le r (Multiset.nodup_add.mp ht).2.1
    have ha : 1 ≤ l.leaves.card := Multiset.card_pos.mpr l.leaves_ne_zero
    have hb : 1 ≤ r.leaves.card := Multiset.card_pos.mpr r.leaves_ne_zero
    simp only [PlaneTree.leaves, Multiset.card_add] at h hn
    simp only [PlaneTree.shape, Epidemiology.TransmissionTrees.IsCaterpillar]
    have hleaf : ∀ s : PlaneTree (Fin N), s.leaves.card = 1 → s.shape = .nil := fun s hs => by
      cases s with
      | leaf => rfl
      | node sl sr =>
        have := Multiset.card_pos.mpr sl.leaves_ne_zero
        have := Multiset.card_pos.mpr sr.leaves_ne_zero
        simp only [PlaneTree.leaves, Multiset.card_add] at hs
        omega
    rcases Nat.lt_or_ge 1 l.leaves.card with h2a | h1a
    · have hb1 : r.leaves.card = 1 := by
        by_contra hb1
        have h2b : 2 ≤ r.leaves.card := by omega
        nlinarith [Nat.mul_le_mul (le_refl l.leaves.card) h2b,
          Nat.mul_le_mul h2a (le_refl r.leaves.card)]
      refine Or.inr ⟨hleaf r hb1, isCaterpillar_of_card_pSets l (Multiset.nodup_add.mp ht).1 ?_⟩
      rw [hb1] at h hn hr
      nlinarith
    · have ha1 : l.leaves.card = 1 := by omega
      refine Or.inl ⟨hleaf l ha1, isCaterpillar_of_card_pSets r (Multiset.nodup_add.mp ht).2.1 ?_⟩
      rw [ha1] at h hn hl
      nlinarith

/-- The persistent characters of parsimony score `2` are the persistent characters other than
the `4 n - 4` characters of score at most one. -/
private theorem card_score_two (t : PlaneTree (Fin N)) (ht : t.leaves = Finset.univ.val)
    (hN : 2 ≤ N) :
    Nat.card {f : Fin N → Bool // IsPersistent f t ∧ (fitch f (unitTree (S := Bool) t)).2 = 2} +
      4 * N = persistentCount t + 4 := by
  classical
  have hnd : t.leaves.Nodup := ht ▸ Finset.univ.nodup
  have hcard : t.leaves.card = N := by rw [ht, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  have hB : Nat.card {f : Fin N → Bool // (fitch f (unitTree (S := Bool) t)).2 ≤ 1} + 4 =
      4 * N := by
    cases t with
    | leaf a =>
      simp [PlaneTree.leaves] at hcard
      omega
    | node l r =>
      rw [card_subtype_eq_card _ ht _ (uSets (.node l r) ∪ dSets (.node l r)) fun f => by
        rw [fitch_le_one_iff, achievable_false_up f _ hnd, achievable_true_one f _ hnd,
          Finset.mem_union]]
      have := card_uSets_union_dSets hnd
      rwa [hcard] at this
  have hsplit : Nat.card {f : Fin N → Bool //
      IsPersistent f t ∧ (fitch f (unitTree (S := Bool) t)).2 = 2} +
      Nat.card {f : Fin N → Bool // (fitch f (unitTree (S := Bool) t)).2 ≤ 1} =
      persistentCount t := by
    rw [persistentCount]
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← Finset.card_filter_add_card_filter_not
      (fun f => (fitch f (unitTree (S := Bool) t)).2 = 2)
      (s := Finset.univ.filter fun f => IsPersistent f t), Finset.filter_filter,
      Finset.filter_filter]
    congr 2
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact ⟨isPersistent_of_fitch_le_one h, by omega⟩
    · rintro ⟨hp, h₂⟩
      have := fitch_le_two_of_isPersistent hp
      omega
  omega

/-! ### The number of persistent characters -/

private theorem sum_length_leafNodes {α : Type*} : ∀ t : PlaneTree α,
    (leafNodes t).card = t.leaves.card ∧
      ∑ p ∈ leafNodes t, p.length = depthSum t
  | .leaf _ => by simp [leafNodes, PlaneTree.leaves, depthSum]
  | .node l r => by
    obtain ⟨hl₁, hl₂⟩ := sum_length_leafNodes l
    obtain ⟨hr₁, hr₂⟩ := sum_length_leafNodes r
    have hdisj : Disjoint ((leafNodes l).image (false :: ·))
        ((leafNodes r).image (true :: ·)) := by
      simp [Finset.disjoint_left]
    rw [leafNodes, Finset.card_union_of_disjoint hdisj, Finset.sum_union hdisj,
      Finset.card_image_of_injective _ (List.cons_injective),
      Finset.card_image_of_injective _ (List.cons_injective),
      Finset.sum_image (fun _ _ _ _ h => List.cons_injective h),
      Finset.sum_image (fun _ _ _ _ h => List.cons_injective h)]
    simp only [List.length_cons, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      PlaneTree.leaves, Multiset.card_add, depthSum]
    omega


private theorem card_leaves_of_on (t : PlaneTree.On (Finset.univ : Finset (Fin N))) :
    t.1.leaves.card = N := by
  rw [t.2, Finset.card_val, Finset.card_univ, Fintype.card_fin]

private theorem nodup_leaves_of_on (t : PlaneTree.On (Finset.univ : Finset (Fin N))) :
    t.1.leaves.Nodup := by
  rw [t.2]
  exact Finset.univ.nodup

/-- **Number of persistent characters and leaf depths.** Let $t$ be a planar rooted binary tree
whose leaves carry each of the taxa $0, \dots, n - 1$ exactly once, and let $D$ be the sum of the
depths of its leaves. Then $\mathcal P(t) + 2n = 2D + 4$.

Source: [K. Wicke and M. Fischer, *Combinatorial views on persistent characters in phylogenetics*
(Theorem 2, p. 16)][wicke2020persistent], which states $\mathcal P(T) = 2\,\mathcal S(T) - 2n + 4$
for the Sackin index $\mathcal S(T)$ of rooted binary phylogenetic trees with $n \ge 2$ leaves;
$D$ is the Sackin index as defined in `Domains.Biology.Phylogenetics.SackinIndex`, and the case
$n = 1$ is derived here. -/
theorem persistentCount_add_two_mul (t : PlaneTree.On (Finset.univ : Finset (Fin N))) :
    persistentCount t.1 + 2 * N = 2 * ∑ p ∈ leafNodes t.1, p.length + 4 := by
  have h := card_pSets_add t.1 (nodup_leaves_of_on t)
  rw [card_leaves_of_on t, ← (sum_length_leafNodes t.1).2] at h
  rw [persistentCount_eq_card t.1 t.2]
  exact h

/-- **Upper bound on the number of persistent characters.** For a planar rooted binary tree $t$
whose leaves carry each of the taxa $0, \dots, n - 1$ exactly once,
$\mathcal P(t) + n \le n^2 + 2$.

Source: [K. Wicke and M. Fischer, *Combinatorial views on persistent characters in phylogenetics*
(Proposition 2, p. 22)][wicke2020persistent], which states $\mathcal P(T) \le n^2 - n + 2$ for
rooted binary phylogenetic trees with $n \ge 2$ leaves; the case $n = 1$ is derived here. -/
theorem persistentCount_add_le (t : PlaneTree.On (Finset.univ : Finset (Fin N))) :
    persistentCount t.1 + N ≤ N ^ 2 + 2 := by
  have h := card_pSets_le t.1 (nodup_leaves_of_on t)
  rw [card_leaves_of_on t] at h
  rw [persistentCount_eq_card t.1 t.2]
  exact h

/-- **Lower bounds on the number of persistent characters.** For a planar rooted binary tree $t$
whose leaves carry each of the taxa $0, \dots, n - 1$ exactly once, and every natural number $k$,
$2nk - 2^{k+1} + 4 \le \mathcal P(t)$.

Source: [K. Wicke and M. Fischer, *Combinatorial views on persistent characters in phylogenetics*
(Proposition 2, p. 22)][wicke2020persistent], which states it for $k = \lceil \log_2 n \rceil$ and
rooted binary phylogenetic trees with $n \ge 2$ leaves; the other cases are derived here. -/
theorem le_persistentCount (t : PlaneTree.On (Finset.univ : Finset (Fin N))) (k : ℕ) :
    2 * (N : ℤ) * k - 2 ^ (k + 1) + 4 ≤ persistentCount t.1 := by
  have h := card_pSets_ge t.1 (nodup_leaves_of_on t) k
  rw [card_leaves_of_on t] at h
  rw [persistentCount_eq_card t.1 t.2]
  exact h

/-- **Caterpillars have the most persistent characters.** A planar rooted binary tree $t$ whose
leaves carry each of the taxa $0, \dots, n - 1$ exactly once is a caterpillar exactly when
$\mathcal P(t) + n = n^2 + 2$.

Source: [K. Wicke and M. Fischer, *Combinatorial views on persistent characters in phylogenetics*
(Remark 3, p. 21)][wicke2020persistent], which states that the caterpillar is the only rooted
binary phylogenetic tree with the largest number of persistent characters, and the ATLAS roadmap
page *Number of persistent characters via the Sackin index*, which states that it has
$n^2 - n + 2$ of them; the case $n = 1$ is derived here. -/
theorem isCaterpillar_iff_persistentCount (t : PlaneTree.On (Finset.univ : Finset (Fin N))) :
    Epidemiology.TransmissionTrees.IsCaterpillar t.1.shape ↔
      persistentCount t.1 + N = N ^ 2 + 2 := by
  have hc := card_leaves_of_on t
  have hnd := nodup_leaves_of_on t
  rw [persistentCount_eq_card t.1 t.2]
  constructor
  · intro h
    have := card_pSets_caterpillar t.1 hnd h
    rwa [hc] at this
  · intro h
    exact isCaterpillar_of_card_pSets t.1 hnd (by rw [hc]; exact h)

/-- **Persistent characters of parsimony score two.** For a planar rooted binary tree $t$ whose
leaves carry each of the taxa $0, \dots, n - 1$ exactly once, with $n \ge 2$, the number
$\mathcal P_2(t)$ of persistent characters of parsimony score $2$ satisfies
$\mathcal P_2(t) + 4n = \mathcal P(t) + 4$.

Source: [K. Wicke and M. Fischer, *Combinatorial views on persistent characters in phylogenetics*
(Section 3.2, pp. 14–15)][wicke2020persistent], which counts the $4n - 4$ characters of parsimony
score at most $1$, all persistent, on rooted binary phylogenetic trees with $n$ leaves, and shows
that no character of parsimony score at least $3$ is persistent; the identity is derived here from
these counts. -/
theorem card_persistent_score_two (t : PlaneTree.On (Finset.univ : Finset (Fin N))) (hN : 2 ≤ N) :
    Nat.card {f : Fin N → Bool //
        IsPersistent f t.1 ∧ (fitch f (unitTree (S := Bool) t.1)).2 = 2} + 4 * N =
      persistentCount t.1 + 4 :=
  card_score_two t.1 t.2 hN

end Domains.Biology.Phylogenetics.PersistentCharacters
