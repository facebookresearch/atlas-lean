/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Order.Cover
public import Mathlib.Order.Minimal
public import Mathlib.Order.Preorder.Chain
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Order.Setoid.Basic

/-!
# Collapsing a subtree onto its root

A partial order `X` is read as a rooted tree when `x ≤ a` means that `x` is `a` or an ancestor
of `a` and the ancestors of every node form a chain (`∀ a, IsChain (· ≤ ·) (Set.Iic a)`); the
least element, when there is one, is the root. For a family `A : ι → X` of nodes, a family
`B ≤ A` replaces each node by one of its ancestors (or keeps it), and `B` is an antichain family
when no `B i` is a strict ancestor of a `B j` (`∀ i j, ¬ B i < B j`).

`collapse x a` moves a node `a` of the subtree rooted at `x` to `x` and keeps every other node.
The results:

* `ker_le_ker_of_le`: an antichain family `B ≤ A` is a function of `A`: `A i = A j` implies
  `B i = B j`.
* `ker_collapse_le`: if moreover `x` is a value of `B`, then `B` is also a function of the family
  `i ↦ collapse x (A i)`, which collapses only the subtree of `x`, and that family takes the value
  `x` at least as often as `B` does (`card_le_card_collapse`).
* `exists_collapse_le_of_le`: in a rooted tree (with least element `⊥`), for an antichain family `A`
  over a finite index type, a threshold `0 < t ≤ |ι|` and an objective `Φ` with values in a linear
  order that does not decrease when a family is coarsened, some single-subtree collapse of `A` is an
  antichain family in which its root occurs at least `t` times and minimizes `Φ` over all antichain
  families `B ≤ A` in which some node occurs at least `t` times.
* `sum_filter_le_eq_add_sum_covBy`: in a finite tree, a sum over the subtree of `x` is the term
  at `x` plus the sums over the subtrees of the children of `x`.

Source: N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic
assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1
(consistent reductions, the decomposition `X_x = {x} ∪ ⋃_{y ∈ Y_x} X_y`, Equation (1) and
Proposition 1).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SubtreeCollapse

open Finset

variable {X ι : Type*} [PartialOrder X]

/-- **Collapse onto the root of a subtree.** In a partial order read as a rooted tree, with
`x ≤ a` meaning that `x` is `a` or an ancestor of `a`, `collapse x a = x` if `x ≤ a` and
`collapse x a = a` otherwise: a node of the subtree rooted at `x` moves to `x`, and every other
node, an ancestor of `x` included, stays where it is.

Source: N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic
assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1 (a
consistent reduction as the collapsing of all annotations of the sub-tree of `x` to `x`). -/
def collapse [DecidableLE X] (x a : X) : X :=
  if x ≤ a then x else a

section Collapse

variable [DecidableLE X]

/-- **A collapse moves a node to an ancestor.** For all nodes `x` and `a`, `collapse x a ≤ a`.

Source: N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic
assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1
(reductions replace a taxon by an ancestral taxon). -/
theorem collapse_le (x a : X) : collapse x a ≤ a := by
  unfold collapse
  split_ifs with h
  exacts [h, le_rfl]

/-- **A collapse either keeps a node or moves it to the subtree root.** For all nodes `x` and
`a`, `collapse x a = a` or `collapse x a = x`.

Source: N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic
assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1,
Proposition 1 (iii). -/
theorem collapse_eq_self_or_eq (x a : X) : collapse x a = a ∨ collapse x a = x := by
  unfold collapse
  split_ifs
  exacts [Or.inr rfl, Or.inl rfl]

/-- **The nodes sent to the subtree root are those of the subtree.** For all nodes `x` and `a`,
`collapse x a = x` if and only if `x ≤ a`.

Source: N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic
assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1 (the
collapsing of the annotations of the sub-tree of `x` to `x`). -/
theorem collapse_eq_iff_le {x a : X} : collapse x a = x ↔ x ≤ a := by
  unfold collapse
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun e => absurd e.ge h, fun h' => absurd h' h⟩

/-- **Collapsing keeps an antichain family an antichain.** Let `A : ι → X` be a family in which
no node is a strict ancestor of another (`∀ i j, ¬ A i < A j`), and let `x` be a node such that
no `A j` is a strict ancestor of `x`. Then no node of the family `i ↦ collapse x (A i)` is a
strict ancestor of another.

Source: N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic
assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1
(consistency of reductions and the proof of Proposition 1). -/
theorem not_lt_collapse {A : ι → X} (hA : ∀ i j, ¬ A i < A j) {x : X} (hx : ∀ j, ¬ A j < x)
    (i j : ι) : ¬ collapse x (A i) < collapse x (A j) := by
  unfold collapse
  split_ifs with hi hj hj
  · exact lt_irrefl x
  · exact fun h => hj h.le
  · exact hx i
  · exact hA i j

/-- **Two collapses with the same subtree members have the same level sets.** Let `A : ι → X` be
a family and `x`, `y` nodes with `x ≤ A i ↔ y ≤ A i` for every `i`. Then
`collapse x (A i) = collapse x (A j) ↔ collapse y (A i) = collapse y (A j)` for all `i` and `j`.

Source: N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic
assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1 (the
collapsing of the annotations of a sub-tree to its root). -/
theorem ker_collapse_eq {A : ι → X} {x y : X} (h : ∀ i, x ≤ A i ↔ y ≤ A i) :
    Setoid.ker (fun i => collapse x (A i)) = Setoid.ker (fun i => collapse y (A i)) := by
  ext i j
  simp only [Setoid.ker_def, collapse]
  by_cases hi : x ≤ A i <;> by_cases hj : x ≤ A j
  · simp [hi, hj, (h i).mp hi, (h j).mp hj]
  · have hj' : ¬ y ≤ A j := fun k => hj ((h j).mpr k)
    simp only [hi, hj, (h i).mp hi, hj', ↓reduceIte]
    exact ⟨fun e => absurd e.le hj, fun e => absurd e.le hj'⟩
  · have hi' : ¬ y ≤ A i := fun k => hi ((h i).mpr k)
    simp only [hi, hj, hi', (h j).mp hj, ↓reduceIte]
    exact ⟨fun e => absurd e.ge hi, fun e => absurd e.ge hi'⟩
  · have hi' : ¬ y ≤ A i := fun k => hi ((h i).mpr k)
    have hj' : ¬ y ≤ A j := fun k => hj ((h j).mpr k)
    simp only [hi, hj, hi', hj', ↓reduceIte]

end Collapse

/-- **An antichain reduction is determined by the ancestor chains.** Let `X` be a rooted tree
(the ancestors of every node form a chain), let `A B : ι → X` be families with `B ≤ A` in which
no `B i` is a strict ancestor of a `B j`, and let `i₀` and `i` be indices with `B i₀ ≤ A i`.
Then `B i = B i₀`.

Source: N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic
assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1 (the
proof of Proposition 1). -/
theorem eq_of_le_of_le {A B : ι → X} (hchain : ∀ a : X, IsChain (· ≤ ·) (Set.Iic a))
    (hBA : B ≤ A) (hB : ∀ i j, ¬ B i < B j) {i₀ i : ι} (hx : B i₀ ≤ A i) : B i = B i₀ := by
  rcases eq_or_ne (B i) (B i₀) with h | h
  · exact h
  · rcases (hchain (A i)).total (hBA i) hx with h' | h'
    · exact absurd (lt_of_le_of_ne h' h) (hB i i₀)
    · exact absurd (lt_of_le_of_ne h' (Ne.symm h)) (hB i₀ i)

/-- **An antichain reduction is a function of the family it reduces.** Let `X` be a rooted tree
(the ancestors of every node form a chain) and `A B : ι → X` families with `B ≤ A` in which no
`B i` is a strict ancestor of a `B j`. Then `A i = A j` implies `B i = B j`.

Source: N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic
assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1
(consistent reductions). -/
theorem ker_le_ker_of_le {A B : ι → X} (hchain : ∀ a : X, IsChain (· ≤ ·) (Set.Iic a))
    (hBA : B ≤ A) (hB : ∀ i j, ¬ B i < B j) : Setoid.ker A ≤ Setoid.ker B := by
  rw [Setoid.le_def]
  intro i j h
  rw [Setoid.ker_def] at h ⊢
  exact (eq_of_le_of_le hchain hBA hB ((hBA i).trans h.le)).symm

/-- **No entry of the reduced family is a strict ancestor of a node of the reduction.** Let
`A B : ι → X` be families with `B ≤ A` in which no `B i` is a strict ancestor of a `B j`. Then
for all `i₀` and `j`, `A j` is not a strict ancestor of `B i₀`.

Source: N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic
assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1 (the
proof of Proposition 1). -/
theorem not_lt_of_le {A B : ι → X} (hBA : B ≤ A) (hB : ∀ i j, ¬ B i < B j) (i₀ j : ι) :
    ¬ A j < B i₀ :=
  fun h => hB j i₀ ((hBA j).trans_lt h)

section Collapse

variable [DecidableLE X]

/-- **An antichain reduction is coarser than the collapse onto one of its nodes.** Let `X` be a
rooted tree (the ancestors of every node form a chain), let `A B : ι → X` be families with
`B ≤ A` in which no `B i` is a strict ancestor of a `B j`, and let `i₀` be an index. Then
`collapse (B i₀) (A i) = collapse (B i₀) (A j)` implies `B i = B j`.

Source: N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic
assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1 (the
proof of Proposition 1). -/
theorem ker_collapse_le {A B : ι → X} (hchain : ∀ a : X, IsChain (· ≤ ·) (Set.Iic a))
    (hBA : B ≤ A) (hB : ∀ i j, ¬ B i < B j) (i₀ : ι) :
    Setoid.ker (fun i => collapse (B i₀) (A i)) ≤ Setoid.ker B := by
  rw [Setoid.le_def]
  intro i j h
  rw [Setoid.ker_def] at h ⊢
  by_cases hi : B i₀ ≤ A i <;> by_cases hj : B i₀ ≤ A j
  · rw [eq_of_le_of_le hchain hBA hB hi, eq_of_le_of_le hchain hBA hB hj]
  · simp only [collapse, hi, hj, ↓reduceIte] at h
    exact absurd h.le hj
  · simp only [collapse, hi, hj, ↓reduceIte] at h
    exact absurd h.ge hi
  · simp only [collapse, hi, hj, ↓reduceIte] at h
    exact Setoid.ker_def.mp (Setoid.le_def.mp (ker_le_ker_of_le hchain hBA hB)
      (Setoid.ker_def.mpr h))

variable [Fintype ι] [DecidableEq X]

/-- **The collapse onto a node takes that node at least as often.** Let `A B : ι → X` be
families over a finite index type with `B ≤ A`, and let `x` be a node. Then the number of `i`
with `B i = x` is at most the number of `i` with `collapse x (A i) = x`.

Source: N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic
assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1 (the
proof of Proposition 1). -/
theorem card_le_card_collapse {A B : ι → X} (hBA : B ≤ A) (x : X) :
    #{i | B i = x} ≤ #{i | collapse x (A i) = x} :=
  card_le_card fun i hi => by
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact collapse_eq_iff_le.mpr (hi ▸ hBA i)

/-- **An optimal antichain reduction collapses a single subtree.** Let `X` be a rooted tree with
root `⊥` (the ancestors of every node form a chain), let `A : ι → X` be a family over a finite
index type in which no node is a strict ancestor of another, let `t` be a real threshold with
`0 < t ≤ |ι|`, and let `Φ` be an objective with values in a linear order such that `Φ B ≤ Φ C`
whenever `B i = B j` implies `C i = C j` for all `i` and `j`. Then there is a node `x` such that the
family `A'' = (i ↦ collapse x (A i))` satisfies `A'' ≤ A`, has no node that is a strict ancestor of
another, takes the value `x` at least `t` times, and has `Φ A'' ≤ Φ B` for every family `B ≤ A` in
which no node is a strict ancestor of another and some node occurs at least `t` times.

Source: N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic
assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1,
Proposition 1 and its proof. -/
theorem exists_collapse_le_of_le [OrderBot X] (hchain : ∀ a : X, IsChain (· ≤ ·) (Set.Iic a))
    {A : ι → X} (hA : ∀ i j, ¬ A i < A j) {t : ℝ} (ht : 0 < t)
    (htι : t ≤ Fintype.card ι) {β : Type*} [LinearOrder β] (Φ : (ι → X) → β)
    (hΦ : ∀ B C : ι → X, Setoid.ker B ≤ Setoid.ker C → Φ B ≤ Φ C) :
    ∃ x : X, (fun i => collapse x (A i)) ≤ A ∧
      (∀ i j, ¬ collapse x (A i) < collapse x (A j)) ∧
      t ≤ #{i | collapse x (A i) = x} ∧
      ∀ B : ι → X, B ≤ A → (∀ i j, ¬ B i < B j) → ∀ z : X, t ≤ #{i | B i = z} →
        Φ (fun i => collapse x (A i)) ≤ Φ B := by
  classical
  let S : X → Finset ι := fun x => {i | x ≤ A i}
  let C : X → Prop := fun x => t ≤ #(S x) ∧ ∀ j, ¬ A j < x
  have hcount (x : X) : #{i | collapse x (A i) = x} = #(S x) := by
    congr 1
    ext i
    simp [S, collapse_eq_iff_le]
  have hC_bot : C ⊥ := by
    refine ⟨?_, fun j => not_lt_bot⟩
    have : S ⊥ = univ := by ext i; simp [S]
    rw [this, card_univ]
    exact htι
  let T : Finset (Finset ι) := (univ : Finset ι).powerset.filter fun s => ∃ x, C x ∧ S x = s
  let pick : Finset ι → X := fun s => if h : ∃ x, C x ∧ S x = s then h.choose else ⊥
  have hpick (s : Finset ι) (hs : s ∈ T) : C (pick s) ∧ S (pick s) = s := by
    have h : ∃ x, C x ∧ S x = s := (mem_filter.mp hs).2
    simp only [pick, h, ↓reduceDIte]
    exact h.choose_spec
  have hT : T.Nonempty := ⟨S ⊥, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), ⊥, hC_bot, rfl⟩⟩
  obtain ⟨s₀, hs₀, hmin⟩ :=
    T.exists_min_image (fun s => Φ (fun i => collapse (pick s) (A i))) hT
  refine ⟨pick s₀, fun i => collapse_le _ _, not_lt_collapse hA (hpick s₀ hs₀).1.2, ?_, ?_⟩
  · rw [hcount]
    exact (hpick s₀ hs₀).1.1
  · intro B hBA hB z hz
    have hpos : 0 < #{i | B i = z} := by exact_mod_cast ht.trans_le hz
    obtain ⟨i₀, hi₀⟩ := card_pos.mp hpos
    simp only [mem_filter, mem_univ, true_and] at hi₀
    subst hi₀
    have hCz : C (B i₀) := by
      refine ⟨hz.trans ?_, fun j => not_lt_of_le hBA hB i₀ j⟩
      exact_mod_cast (card_le_card_collapse hBA (B i₀)).trans (hcount (B i₀)).le
    have hsz : S (B i₀) ∈ T := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), B i₀, hCz, rfl⟩
    have hsame : ∀ i, pick (S (B i₀)) ≤ A i ↔ B i₀ ≤ A i := by
      intro i
      have h := congrArg (i ∈ ·) (hpick _ hsz).2
      simpa [S] using h
    have hker := ker_collapse_eq (A := A) hsame
    calc Φ (fun i => collapse (pick s₀) (A i))
        ≤ Φ (fun i => collapse (pick (S (B i₀))) (A i)) := hmin _ hsz
      _ ≤ Φ (fun i => collapse (B i₀) (A i)) := hΦ _ _ hker.le
      _ ≤ Φ B := hΦ _ _ (ker_collapse_le hchain hBA hB i₀)

end Collapse

/-- **Subtree sums split over the children.** Let `X` be a finite rooted tree (the ancestors of
every node form a chain), `w : X → M` a function to an additive commutative monoid and `x` a
node. Then the sum of `w` over the subtree of `x`, the nodes `z` with `x ≤ z`, equals `w x` plus
the sum, over the children `y` of `x` (the nodes covering `x`, `x ⋖ y`), of the sum of `w` over
the subtree of `y`.

Source: N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic
assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1 (the
partition `X_x = {x} ∪ ⋃_{y ∈ Y_x} X_y` and Fig. 3). -/
theorem sum_filter_le_eq_add_sum_covBy [Fintype X] [DecidableLE X]
    [DecidableRel (CovBy : X → X → Prop)] (hchain : ∀ a : X, IsChain (· ≤ ·) (Set.Iic a))
    {M : Type*} [AddCommMonoid M] (w : X → M) (x : X) :
    ∑ z ∈ univ.filter (fun z => x ≤ z), w z =
      w x + ∑ y ∈ univ.filter (fun y => x ⋖ y), ∑ z ∈ univ.filter (fun z => y ≤ z), w z := by
  classical
  have hsplit : univ.filter (fun z => x ≤ z) = insert x (univ.filter fun z => x < z) := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · intro h
      rcases eq_or_lt_of_le h with h | h
      exacts [Or.inl h.symm, Or.inr h]
    · rintro (rfl | h)
      exacts [le_rfl, h.le]
  have hnot : x ∉ univ.filter fun z => x < z := by simp
  have hbU : univ.filter (fun z => x < z) =
      (univ.filter fun y => x ⋖ y).biUnion fun y => univ.filter fun z => y ≤ z := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    constructor
    · intro hxz
      obtain ⟨y, hyz, hy⟩ :=
        exists_minimal_le_of_wellFoundedLT (fun c => x < c ∧ c ≤ z) z ⟨hxz, le_rfl⟩
      refine ⟨y, ⟨hy.1.1, fun c hxc hcy => ?_⟩, hyz⟩
      exact lt_irrefl c (hcy.trans_le (hy.2 ⟨hxc, hcy.le.trans hyz⟩ hcy.le))
    · rintro ⟨y, hy, hyz⟩
      exact hy.lt.trans_le hyz
  have hdisj : ((univ.filter fun y => x ⋖ y : Finset X) : Set X).PairwiseDisjoint
      fun y => univ.filter fun z => y ≤ z := by
    intro y hy y' hy' hne
    rw [coe_filter] at hy hy'
    simp only [mem_univ, true_and, Set.mem_ofPred_eq] at hy hy'
    refine disjoint_left.mpr fun z hz hz' => ?_
    simp only [mem_filter, mem_univ, true_and] at hz hz'
    rcases (hchain z).total hz hz' with h | h
    · exact hy'.2 hy.1 (lt_of_le_of_ne h hne)
    · exact hy.2 hy'.1 (lt_of_le_of_ne h (Ne.symm hne))
  rw [hsplit, sum_insert hnot, hbU, sum_biUnion hdisj]

end MathlibExt.Combinatorics.SubtreeCollapse
