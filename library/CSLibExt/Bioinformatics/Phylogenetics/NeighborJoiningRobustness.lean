/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Phylogenetics.NeighborJoining
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Robustness of neighbor joining: Atteson's theorem

Neighbor joining (`NJRun` in `NeighborJoining.lean`) is exact on tree metrics: on the
path-length metric `d` of a binary phylogenetic tree with positive edge lengths, every pair
minimizing the Q-criterion is a cherry (`exists_adj_adj_of_qCriterion_min`). Atteson (1999)
showed that neighbor joining tolerates noise: if a dissimilarity `D` satisfies
`|D x y - d x y| < μ / 2` for all taxa, where `μ` is the shortest internal edge length, then
neighbor joining run on `D` returns the topology of the tree (its `ℓ∞` radius is `1/2`).

This file proves that theorem (`njRun_splits_of_abs_sub_lt`). The selection step: under the
perturbation bound, every pair of taxa minimizing the Q-criterion of `D` is a cherry of the
tree. The run: the neighbor-joining update does not preserve the `ℓ∞` bound (the new errors
are only bounded by `3/2` times the old bound), so the bound is not carried along the run.
Instead, up to row shifts `D s t + f s + f t`, which change every Q-value by the same amount
(`qCriterion_eq_sub_of_shift`; Mihaescu, Levy and Pachter 2009, Lemma 4), the cluster
dissimilarity of a run is the average of `D` over the two clusters for weights fixed by the run
(`NJRun.exists_avg`). On a partition of the taxa into sides of the tree, the average of the tree
metric is, up to row shifts, the tree metric of the split system induced on the clusters
(`exists_splitSystem_of_partition`), whose internal splits are internal edges. Averages of
errors below `μ / 2` stay below `μ / 2`, so the selection step for split systems applies at every
join, and every join forms a side (`njRun_splits_of_join`).

Only internal edges enter the bound: pendant edge lengths do not affect which pairs neighbor
joining selects. The dissimilarity `D` is assumed symmetric with zero diagonal, as in the
sources (the Q-criterion sums include the diagonal entries).

## Proof outline of the selection step

The tree metric is written as a sum over splits (`dist_eq_sum_darts`). For distinct taxa the
Q-criterion differences are sums of four- and six-point terms:
`Q(x,y) - Q(x,k) = ∑_{z ∉ {x,y,k}} (D x y + D k z - D x k - D y z)` and
`Q(x,y) - Q(a,b) = ∑_{z ∉ {x,y,a,b}} (D x y + D a z + D b z - D a b - D x z - D y z)`.
If the minimizing pair `x, y` is not a cherry, either `x` (or `y`) has a sibling leaf `k`,
and every four-point term is at least `2μ` on the tree metric while its error is below `2μ`;
or neither has, and comparing with a cherry `a, b` inside the smaller of the two subtrees
next to `x` and `y`, each six-point term of a taxon outside that subtree is positive, and
the terms of the taxa inside it are dominated by pairing them with the taxa outside
(an averaging argument). Every comparison is a nonnegativity statement for the coefficient
of each split, which follows from the compatibility of the splits.

The two-case structure follows the proof of Theorem 16 of Mihaescu, Levy and Pachter (2009);
the bounds here are carried out directly on the `ℓ∞` hypothesis.

## Main results

* `exists_adj_adj_of_qCriterion_min_of_abs_sub_lt`: on a dissimilarity within `μ / 2` of the
  path-length metric of a binary phylogenetic tree whose internal edges have length at least
  `μ`, a pair of taxa minimizing the Q-criterion is a cherry.
* `NJRun.exists_adj_adj_of_join_init_of_abs_sub_lt`: the first join of neighbor joining on
  such a dissimilarity joins a cherry.
* `exists_eq_pair_of_qCriterion_min_of_abs_sub_lt`: the same statement for compatible binary
  split systems.
* `njRun_splits_of_abs_sub_lt`: **Atteson's theorem**: under the same bound, every complete run
  of neighbor joining on `D` forms exactly the splits of the internal edges of the tree.
* `NJRun.exists_avg`, `qCriterion_eq_sub_of_shift`: the averaging representation of a run and
  the shifting lemma.

## References

* K. Atteson, *The performance of neighbor-joining methods of phylogenetic reconstruction*,
  Algorithmica 25 (1999), 251–278.
* R. Mihaescu, D. Levy and L. Pachter, *Why neighbor-joining works*, Algorithmica 54 (2009),
  1–24.
* J. A. Studier and K. J. Keppler, *A note on the neighbor-joining algorithm of Saitou and
  Nei*, Mol. Biol. Evol. 5 (1988), 729–731.
-/
@[expose] public section

namespace Cslib.Bioinformatics.Phylogenetics.NeighborJoining

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The cut indicator of a set `B`: `1` if `B` separates `u` and `v`, `0` otherwise. -/
private def sep (B : Finset X) (u v : X) : ℝ := if (u ∈ B ↔ v ∈ B) then 0 else 1

/-- The Q-criterion of two taxa (the singleton form of `qCriterion`). -/
private def nj (D : X → X → ℝ) (u v : X) : ℝ :=
  ((Fintype.card X : ℝ) - 2) * D u v - ∑ z, D u z - ∑ z, D v z

private lemma cpt_list {S B : Finset X} (h : Disjoint S B ∨ S ⊆ B ∨ B ⊆ S ∨ S ∪ B = univ)
    (L₁ L₂ : List X) (h₁ : ∀ p ∈ L₁, p ∈ S) (h₂ : ∀ p ∈ L₂, p ∉ S) :
    ¬ ((∃ p ∈ L₁, p ∈ B) ∧ (∃ p ∈ L₁, p ∉ B) ∧ (∃ p ∈ L₂, p ∈ B) ∧ (∃ p ∈ L₂, p ∉ B)) := by
  rintro ⟨⟨p, hp, hpB⟩, ⟨q, hq, hqB⟩, ⟨r, hr, hrB⟩, ⟨t, ht, htB⟩⟩
  rcases h with h | h | h | h
  · exact Finset.disjoint_left.mp h (h₁ p hp) hpB
  · exact hqB (h (h₁ q hq))
  · exact h₂ r hr (h hrB)
  · have : t ∈ S ∪ B := h ▸ Finset.mem_univ t
    rcases Finset.mem_union.mp this with h' | h'
    · exact h₂ t ht h'
    · exact htB h'

/-- The six-point term `D x y + D a z + D b z - D a b - D x z - D y z`. For `a = x` it is the
four-point term `D x y + D b z - D x b - D y z`. -/
private def six (D : X → X → ℝ) (x y a b z : X) : ℝ :=
  D x y + D a z + D b z - D a b - D x z - D y z

/-- Let `D` be symmetric with zero diagonal, and let `x, y, a, b` be distinct, except that `x = a`
is allowed. Then the Q-value of `x, y` minus that of `a, b` is the sum of the six-point terms over
the other taxa. -/
private lemma nj_sub_nj {D : X → X → ℝ} (hDsymm : ∀ x y, D x y = D y x) (hD0 : ∀ x, D x x = 0)
    {x y a b : X} (hxy : x ≠ y) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b) :
    nj D x y - nj D a b = ∑ z ∈ ({x, y, a, b} : Finset X)ᶜ, six D x y a b z := by
  have h := sum_compl_add_sum {x, y, a, b} (six D x y a b)
  have hu : ∑ z, six D x y a b z = nj D x y - nj D a b + 2 * (D x y - D a b) := by
    simp only [six, nj, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    ring
  have hT : ∑ z ∈ {x, y, a, b}, six D x y a b z = 2 * (D x y - D a b) := by
    rcases eq_or_ne x a with rfl | hxa
    · rw [insert_eq_of_mem (by simp), sum_insert (by simp [hya, hyb]), sum_pair hab]
      simp only [six, hD0]
      linarith [hDsymm x y, hDsymm x b, hDsymm y b]
    · rw [sum_insert (by simp [*]), sum_insert (by simp [*]), sum_pair hab]
      simp only [six, hD0]
      linarith [hDsymm x y, hDsymm a b, hDsymm x a, hDsymm x b, hDsymm y a, hDsymm y b]
  linarith

omit [Fintype X] in
/-- Every side with at least two taxa contains a two-element side. -/
private lemma exists_pair_side {E : Type*} {A : E → Finset X} (hne : ∀ e, (A e).Nonempty)
    (hbin : ∀ e, 2 ≤ (A e).card → ∃ e₁ e₂, Disjoint (A e₁) (A e₂) ∧ A e₁ ∪ A e₂ = A e)
    (e : E) (h2 : 2 ≤ (A e).card) :
    ∃ e' a b, a ≠ b ∧ A e' = {a, b} ∧ A e' ⊆ A e := by
  suffices H : ∀ m, ∀ e, (A e).card = m → 2 ≤ m →
      ∃ e' a b, a ≠ b ∧ A e' = {a, b} ∧ A e' ⊆ A e from H _ e rfl h2
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro e hm h2
    obtain ⟨e₁, e₂, hd, hu⟩ := hbin e (hm ▸ h2)
    have c := card_union_of_disjoint hd
    rw [hu, hm] at c
    have p₁ := (hne e₁).card_pos
    have p₂ := (hne e₂).card_pos
    by_cases h₁ : 2 ≤ (A e₁).card
    · obtain ⟨e', a, b, hab, he', hsub⟩ := ih _ (by omega) e₁ rfl h₁
      exact ⟨e', a, b, hab, he', hsub.trans (hu ▸ subset_union_left)⟩
    by_cases h₂ : 2 ≤ (A e₂).card
    · obtain ⟨e', a, b, hab, he', hsub⟩ := ih _ (by omega) e₂ rfl h₂
      exact ⟨e', a, b, hab, he', hsub.trans (hu ▸ subset_union_right)⟩
    obtain ⟨a, ha⟩ := card_eq_one.mp (by omega : (A e₁).card = 1)
    obtain ⟨b, hb⟩ := card_eq_one.mp (by omega : (A e₂).card = 1)
    refine ⟨e, a, b, ?_, ?_, subset_rfl⟩
    · rw [ha, hb, disjoint_singleton] at hd
      exact hd
    · rw [← hu, ha, hb]
      exact (insert_eq a {b}).symm

/-- The two branches at the neighbor of the leaf `u`, the one holding `v` being `P`. -/
private lemma decomp {E : Type*} {A : E → Finset X}
    (hcompl : ∀ e, ∃ e', A e' = univ \ A e)
    (hbin : ∀ e, 2 ≤ (A e).card → ∃ e₁ e₂, Disjoint (A e₁) (A e₂) ∧ A e₁ ∪ A e₂ = A e)
    (hsingle : ∀ z, ∃ e, A e = {z}) (hX : 3 ≤ Fintype.card X) {u v : X} (huv : u ≠ v) :
    ∃ eH eP, v ∈ A eP ∧ u ∉ A eH ∧ u ∉ A eP ∧ Disjoint (A eH) (A eP) ∧
      ∀ z, z = u ∨ z ∈ A eH ∨ z ∈ A eP := by
  obtain ⟨e₀, he₀⟩ := hsingle u
  obtain ⟨e₀', he₀'⟩ := hcompl e₀
  rw [he₀] at he₀'
  have hcard : 2 ≤ (A e₀').card := by
    rw [he₀', card_sdiff_of_subset (subset_univ _), card_univ, card_singleton]
    omega
  obtain ⟨e₁, e₂, hd, hu⟩ := hbin e₀' hcard
  rw [he₀'] at hu
  have hmem : ∀ z, z ≠ u → z ∈ A e₁ ∨ z ∈ A e₂ := by
    intro z hz
    have : z ∈ A e₁ ∪ A e₂ := by rw [hu]; simp [hz]
    exact mem_union.mp this
  have hnot : ∀ e, A e ⊆ univ \ {u} → u ∉ A e := fun e h hu' => by
    have := h hu'
    simp at this
  have h₁ : u ∉ A e₁ := hnot e₁ (hu ▸ subset_union_left)
  have h₂ : u ∉ A e₂ := hnot e₂ (hu ▸ subset_union_right)
  rcases hmem v huv.symm with hv | hv
  · refine ⟨e₂, e₁, hv, h₂, h₁, hd.symm, fun z => ?_⟩
    by_cases hz : z = u
    · exact Or.inl hz
    · rcases hmem z hz with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
  · refine ⟨e₁, e₂, hv, h₁, h₂, hd, fun z => ?_⟩
    by_cases hz : z = u
    · exact Or.inl hz
    · exact Or.inr (hmem z hz)

/-- For `v, z` off `{u, k}`, the four-point coefficient `sep u v + sep k z - sep u k - sep v z` of a
split compatible with the side `{u, k}` is nonnegative. -/
private lemma c4_nonneg {B : Finset X} {u v k z : X}
    (hc : Disjoint ({u, k} : Finset X) B ∨ {u, k} ⊆ B ∨ B ⊆ {u, k} ∨ {u, k} ∪ B = univ)
    (hvu : v ≠ u) (hvk : v ≠ k) (hzu : z ≠ u) (hzk : z ≠ k) :
    0 ≤ six (sep B) u v u k z := by
  have h := cpt_list hc [u, k] [v, z] (by simp) (by simp [hvu, hvk, hzu, hzk])
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    at h
  unfold six sep
  by_cases hu : u ∈ B <;> by_cases hk : k ∈ B <;> by_cases hv : v ∈ B <;>
    by_cases hz : z ∈ B <;> simp_all

/-- Let `P` contain `y` and `z'` but none of `a, b, x`, and let `x` and `z` lie off `{a, b}`. For
every split compatible with `{a, b}` and with `P`, the six-point coefficients of `z` and `z'` have
nonnegative sum. -/
private lemma six_add_nonneg {B P : Finset X} {x y a b z z' : X}
    (hcab : Disjoint ({a, b} : Finset X) B ∨ {a, b} ⊆ B ∨ B ⊆ {a, b} ∨ {a, b} ∪ B = univ)
    (hcP : Disjoint P B ∨ P ⊆ B ∨ B ⊆ P ∨ P ∪ B = univ)
    (haP : a ∉ P) (hbP : b ∉ P) (hxP : x ∉ P) (hyP : y ∈ P) (hz'P : z' ∈ P)
    (hxa : x ≠ a) (hxb : x ≠ b) (hza : z ≠ a) (hzb : z ≠ b) :
    0 ≤ six (sep B) x y a b z + six (sep B) x y a b z' := by
  have hya : y ≠ a := fun h => haP (h ▸ hyP)
  have hyb : y ≠ b := fun h => hbP (h ▸ hyP)
  have hz'a : z' ≠ a := fun h => haP (h ▸ hz'P)
  have hz'b : z' ≠ b := fun h => hbP (h ▸ hz'P)
  have h₁ := cpt_list hcab [a, b] [x, y, z, z'] (by simp) (by simp [*])
  by_cases hzP : z ∈ P
  on_goal 1 => have h₂ := cpt_list hcP [y, z', z] [a, b, x] (by simp [*]) (by simp [*])
  on_goal 2 => have h₂ := cpt_list hcP [y, z'] [a, b, x, z] (by simp [*]) (by simp [*])
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      at h₁ h₂
    unfold six sep
    by_cases ha : a ∈ B <;> by_cases hb : b ∈ B <;> by_cases hx : x ∈ B <;>
      by_cases hy : y ∈ B <;> by_cases hz : z ∈ B <;> by_cases hz' : z' ∈ B <;> simp_all

omit [Fintype X] [DecidableEq X] in
private lemma ne_of_mem {E : Type*} (A : E → Finset X) {e e' : E} (z : X) (h : z ∈ A e)
    (h' : z ∉ A e') : e ≠ e' := fun h'' => h' (h'' ▸ h)

omit [Fintype X] [DecidableEq X] in
/-- Averaging: if every element of the nonempty set `J` contributes positively, every cross pair
has positive total, and `|I| ≤ |J|`, then the total over `I` and `J` is positive. -/
private lemma sum_add_sum_pos {I J : Finset X} (f : X → ℝ) (hJ : J.Nonempty)
    (hcard : I.card ≤ J.card) (h₁ : ∀ z ∈ J, 0 < f z)
    (h₂ : ∀ z ∈ I, ∀ z' ∈ J, 0 < f z + f z') : 0 < ∑ z ∈ I, f z + ∑ z ∈ J, f z := by
  rcases I.eq_empty_or_nonempty with rfl | hI
  · simpa using sum_pos h₁ hJ
  obtain ⟨j, hj, hmin⟩ := J.exists_min_image f hJ
  have hI' := sum_pos (fun z hz => h₂ z hz j hj) hI
  have hJ' := J.card_nsmul_le_sum f (f j) hmin
  rw [sum_add_distrib, sum_const] at hI'
  linarith [nsmul_le_nsmul_left (h₁ j hj).le hcard]

section Main

variable {E : Type*} [Fintype E] {A : E → Finset X} {w : E → ℝ} {μ : ℝ} {d D : X → X → ℝ}

omit [Fintype X] in
/-- If `d` is half the weighted sum of the cut indicators of the sides, then each six-point term of
`d` is half the weighted sum of the six-point terms of the cut indicators. -/
private lemma six_eq (hd : ∀ x y, d x y = (1 / 2) * ∑ e, w e * sep (A e) x y)
    (x y a b z : X) :
    six d x y a b z = 1 / 2 * ∑ e, w e * six (sep (A e)) x y a b z := by
  simp only [six, hd, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]

omit [Fintype E] in
/-- Let the sides be closed under complements, and let every internal side (at least two taxa on it
and at least two off it) have weight at least `μ`. Then the complement of an internal side `A e` is
a side with the same cut indicator, and both have weight at least `μ`. -/
private lemma exists_compl_side (hcompl : ∀ e, ∃ e', A e' = univ \ A e)
    (hμ : ∀ e, 2 ≤ (A e).card → 2 ≤ (univ \ A e).card → μ ≤ w e) {e : E}
    (h₁ : 2 ≤ (A e).card) (h₂ : 2 ≤ (univ \ A e).card) :
    ∃ e', A e' = univ \ A e ∧ sep (A e') = sep (A e) ∧ μ ≤ w e ∧ μ ≤ w e' := by
  obtain ⟨e', he'⟩ := hcompl e
  refine ⟨e', he', ?_, hμ e h₁ h₂, hμ e' (he' ▸ h₂) ?_⟩
  · ext u v
    simp [sep, he', not_iff_not]
  · rwa [he', Finset.sdiff_sdiff_eq_self (subset_univ _)]

/-- Case 1: if `{u, k}` is a side, then `(u, k)` beats `(u, v)` for every other `v`. -/
private lemma nj_lt_of_side_pair (hw : ∀ e, 0 < w e) (hcompl : ∀ e, ∃ e', A e' = univ \ A e)
    (hcompat : ∀ e e', Disjoint (A e) (A e') ∨ A e ⊆ A e' ∨ A e' ⊆ A e ∨ A e ∪ A e' = univ)
    (hX : 4 ≤ Fintype.card X)
    (hμ : ∀ e, 2 ≤ (A e).card → 2 ≤ (univ \ A e).card → μ ≤ w e)
    (hd : ∀ x y, d x y = (1 / 2) * ∑ e, w e * sep (A e) x y)
    (hDsymm : ∀ x y, D x y = D y x) (hD0 : ∀ x, D x x = 0)
    (hDd : ∀ x y, x ≠ y → |D x y - d x y| < μ / 2)
    {u k v : X} (huk : u ≠ k) (hvu : v ≠ u) (hvk : v ≠ k) {e₀ : E} (he₀ : A e₀ = {u, k}) :
    nj D u k < nj D u v := by
  obtain ⟨e₁, he₁, hsep, hμ₀, hμ₁⟩ := exists_compl_side hcompl hμ (e := e₀)
    (by rw [he₀, card_pair huk])
    (by rw [he₀, card_sdiff_of_subset (subset_univ _), card_univ, card_pair huk]; omega)
  rw [← sub_pos, nj_sub_nj hDsymm hD0 hvu.symm huk hvu hvk huk]
  refine sum_pos (fun z hz => ?_) ?_
  · simp only [mem_compl, mem_insert, mem_singleton, not_or] at hz
    obtain ⟨hzu, hzv, -, hzk⟩ := hz
    have hsum := add_le_sum (f := fun e => w e * six (sep (A e)) u v u k z)
      (fun e _ => mul_nonneg (hw e).le (c4_nonneg (he₀ ▸ hcompat e₀ e) hvu hvk hzu hzk))
      (mem_univ e₀) (mem_univ e₁) (ne_of_mem A u (by simp [he₀]) (by simp [he₁, he₀]))
    have hval : six (sep {u, k}) u v u k z = 2 := by
      simp [six, sep, hvu, hvk, hzu, hzk, huk.symm]
      norm_num
    rw [hsep, he₀, hval] at hsum
    have hdz := six_eq hd u v u k z
    have hDz : six d u v u k z < six D u v u k z + 2 * μ := by
      unfold six
      linarith [(abs_lt.mp (hDd u v hvu.symm)).1, (abs_lt.mp (hDd k z (Ne.symm hzk))).1,
        (abs_lt.mp (hDd u k huk)).2, (abs_lt.mp (hDd v z (Ne.symm hzv))).2]
    linarith
  · rw [insert_eq_of_mem (by simp), ← card_pos, card_compl]
    have := card_le_three (a := v) (b := u) (c := k)
    omega

omit [Fintype E] in
/-- If the family of sides is closed under complements, `x` and `y` both lie outside `A e`, and
every taxon outside `A e` is `x` or `y`, then some side is exactly `{x, y}`. -/
private lemma exists_eq_pair_of_compl (hcompl : ∀ e, ∃ e', A e' = univ \ A e) {e : E}
    {x y : X} (hx : x ∉ A e) (hy : y ∉ A e) (h : ∀ z, z ∉ A e → z = x ∨ z = y) :
    ∃ e', A e' = {x, y} := by
  obtain ⟨e', he'⟩ := hcompl e
  refine ⟨e', ?_⟩
  rw [he']
  ext z
  simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · exact h z
  · rintro (rfl | rfl)
    · exact hx
    · exact hy

/-- Case 2. Let `A e` be a finite family of nonempty, pairwise compatible sides, closed under
complements and binary (each side with at least two taxa is the disjoint union of two sides), with
positive weights that are at least `μ` on the internal sides. Let `d` be half the weighted sum of
the cut indicators, and let `D` be symmetric with zero diagonal and within less than `μ / 2` of `d`
off the diagonal. Let `x ≠ y`, let `{x, y}` not be a side, and let the disjoint sides `H` (the
branch of `x` away from `y`) and `P` (the branch towards `y`, with `y ∈ P`) hold every taxon except
`x`. If `H` has at least two taxa and `P` at least `(|X| - 2) / 2`, then some pair of distinct taxa
(the proof takes a cherry inside `H`) beats `(x, y)`. -/
private lemma exists_nj_lt (hw : ∀ e, 0 < w e) (hne : ∀ e, (A e).Nonempty)
    (hcompl : ∀ e, ∃ e', A e' = univ \ A e)
    (hcompat : ∀ e e', Disjoint (A e) (A e') ∨ A e ⊆ A e' ∨ A e' ⊆ A e ∨ A e ∪ A e' = univ)
    (hbin : ∀ e, 2 ≤ (A e).card → ∃ e₁ e₂, Disjoint (A e₁) (A e₂) ∧ A e₁ ∪ A e₂ = A e)
    (hμ : ∀ e, 2 ≤ (A e).card → 2 ≤ (univ \ A e).card → μ ≤ w e)
    (hd : ∀ x y, d x y = (1 / 2) * ∑ e, w e * sep (A e) x y)
    (hDsymm : ∀ x y, D x y = D y x) (hD0 : ∀ x, D x x = 0)
    (hDd : ∀ x y, x ≠ y → |D x y - d x y| < μ / 2)
    {x y : X} (hxy : x ≠ y) (hcon : ∀ e, A e ≠ {x, y}) {eH eP : E} (hyP : y ∈ A eP)
    (hxH : x ∉ A eH) (hxP : x ∉ A eP) (hdisj : Disjoint (A eH) (A eP))
    (hcov : ∀ z, z = x ∨ z ∈ A eH ∨ z ∈ A eP) (hH2 : 2 ≤ (A eH).card)
    (hsize : Fintype.card X ≤ 2 * (A eP).card + 2) :
    ∃ a b, a ≠ b ∧ nj D a b < nj D x y := by
  classical
  obtain ⟨eab, a, b, hab, heab, hsub⟩ := exists_pair_side hne hbin eH hH2
  have haH : a ∈ A eH := hsub (by rw [heab]; simp)
  have hbH : b ∈ A eH := hsub (by rw [heab]; simp)
  have haP : a ∉ A eP := disjoint_left.mp hdisj haH
  have hbP : b ∉ A eP := disjoint_left.mp hdisj hbH
  have hyH : y ∉ A eH := fun h => disjoint_left.mp hdisj h hyP
  have hxa : x ≠ a := fun h => hxH (h ▸ haH)
  have hxb : x ≠ b := fun h => hxH (h ▸ hbH)
  have hya : y ≠ a := fun h => haP (h ▸ hyP)
  have hyb : y ≠ b := fun h => hbP (h ▸ hyP)
  refine ⟨a, b, hab, ?_⟩
  rw [← sub_pos, nj_sub_nj hDsymm hD0 hxy hxb hya hyb hab]
  have hJT : (A eP).erase y ⊆ ({x, y, a, b} : Finset X)ᶜ := fun z hz => by
    obtain ⟨hzy, hzP⟩ := mem_erase.mp hz
    simp only [mem_compl, mem_insert, mem_singleton, not_or]
    exact ⟨fun h => hxP (h ▸ hzP), hzy, fun h => haP (h ▸ hzP), fun h => hbP (h ▸ hzP)⟩
  -- the branch towards `y` holds another taxon
  have hJ : ((A eP).erase y).Nonempty := by
    by_contra hJ
    obtain ⟨e', he'⟩ := exists_eq_pair_of_compl hcompl hxH hyH fun z hz =>
      (hcov z).imp_right fun h => by_contra fun hzy =>
        hJ ⟨z, mem_erase.mpr ⟨hzy, h.resolve_left hz⟩⟩
    exact hcon e' he'
  have hP2 : 2 ≤ (A eP).card := by
    obtain ⟨z, hz⟩ := hJ
    exact one_lt_card.mpr ⟨y, hyP, z, mem_of_mem_erase hz, (ne_of_mem_erase hz).symm⟩
  -- the four splits with positive coefficient
  obtain ⟨eab', heab', hsab, hμab, hμab'⟩ := exists_compl_side hcompl hμ (e := eab)
    (by rw [heab, card_pair hab])
    (one_lt_card.mpr ⟨x, by simp [heab, hxa, hxb], y, by simp [heab, hya, hyb], hxy⟩)
  obtain ⟨eQ, heQ, hsQ, hμP, hμQ⟩ := exists_compl_side hcompl hμ hP2
    (one_lt_card.mpr ⟨x, by simp [hxP], a, by simp [haP], hxa⟩)
  have n12 : eab ≠ eab' := ne_of_mem A a (by simp [heab]) (by simp [heab', heab])
  have n13 : eab ≠ eP := ne_of_mem A a (by simp [heab]) haP
  have n14 : eab ≠ eQ := (ne_of_mem A x (by simp [heQ, hxP]) (by simp [heab, hxa, hxb])).symm
  have n23 : eab' ≠ eP := ne_of_mem A x (by simp [heab', heab, hxa, hxb]) hxP
  have n24 : eab' ≠ eQ := ne_of_mem A y (by simp [heab', heab, hya, hyb]) (by simp [heQ, hyP])
  have n34 : eP ≠ eQ := ne_of_mem A y hyP (by simp [heQ, hyP])
  have vab : ∀ z, z ≠ a → z ≠ b → six (sep {a, b}) x y a b z = 2 := fun z hza hzb => by
    simp [six, sep, hxa, hxb, hya, hyb, hza, hzb]
    norm_num
  have vP : ∀ z, six (sep (A eP)) x y a b z = if z ∈ A eP then 2 else 0 := fun z => by
    by_cases hz : z ∈ A eP <;> simp [six, sep, hxP, hyP, haP, hbP, hz]
    norm_num
  have hμpos : 0 < μ := by linarith [abs_nonneg (D x y - d x y), hDd x y hxy]
  have hDz : ∀ z ∈ ({x, y, a, b} : Finset X)ᶜ, z ≠ a ∧ z ≠ b ∧
      1 / 2 * ∑ e, w e * six (sep (A e)) x y a b z < six D x y a b z + 3 * μ := fun z hz => by
    simp only [mem_compl, mem_insert, mem_singleton, not_or] at hz
    obtain ⟨hzx, hzy, hza, hzb⟩ := hz
    refine ⟨hza, hzb, ?_⟩
    rw [← six_eq hd]
    unfold six
    linarith [(abs_lt.mp (hDd x y hxy)).1, (abs_lt.mp (hDd a z (Ne.symm hza))).1,
      (abs_lt.mp (hDd b z (Ne.symm hzb))).1, (abs_lt.mp (hDd a b hab)).2,
      (abs_lt.mp (hDd x z (Ne.symm hzx))).2, (abs_lt.mp (hDd y z (Ne.symm hzy))).2]
  -- every other taxon paired with a taxon on the branch towards `y`
  have key : ∀ z ∈ ({x, y, a, b} : Finset X)ᶜ, ∀ z' ∈ (A eP).erase y,
      0 < six D x y a b z + six D x y a b z' := fun z hz z' hz' => by
    have hz'P := mem_of_mem_erase hz'
    obtain ⟨hza, hzb, hDz₁⟩ := hDz z hz
    obtain ⟨hz'a, hz'b, hDz₂⟩ := hDz z' (hJT hz')
    have hsum := sum_le_univ_sum_of_nonneg (s := {eab, eab', eP, eQ}) fun e =>
      mul_nonneg (hw e).le (six_add_nonneg (heab ▸ hcompat eab e) (hcompat eP e) haP hbP hxP hyP
        hz'P hxa hxb hza hzb)
    rw [sum_insert (by simp [n12, n13, n14]), sum_insert (by simp [n23, n24]), sum_pair n34,
      hsab, hsQ, heab, vab z hza hzb, vab z' hz'a hz'b, vP z, vP z', ite_eq_left hz'P] at hsum
    simp only [mul_add, sum_add_distrib] at hsum
    split_ifs at hsum <;> linarith
  rw [← sum_sdiff hJT]
  refine sum_add_sum_pos _ hJ ?_ (fun z hz => by linarith [key z (hJT hz) z hz])
    fun z hz => key z (mem_sdiff.mp hz).1
  have hT : ({x, y, a, b} : Finset X).card = 4 := by simp [*]
  rw [card_sdiff_of_subset hJT, card_compl, hT, card_erase_of_mem hyP]
  omega

omit [Fintype E] in
/-- Let the sides be compatible and closed under complements, let `x ≠ y`, and let `{x, y}` not be a
side. If the disjoint sides `H` and `P` hold every taxon except `x`, with `y ∈ P`, and the disjoint
sides `H'` and `P'` hold every taxon except `y`, with `x ∈ P'`, then `P` or `P'` has at least
`(|X| - 2) / 2` taxa. -/
private lemma card_le_or_card_le (hcompl : ∀ e, ∃ e', A e' = univ \ A e)
    (hcompat : ∀ e e', Disjoint (A e) (A e') ∨ A e ⊆ A e' ∨ A e' ⊆ A e ∨ A e ∪ A e' = univ)
    {x y : X} (hxy : x ≠ y) (hcon : ∀ e, A e ≠ {x, y}) {eH eP eH' eP' : E}
    (hyP : y ∈ A eP) (hxH : x ∉ A eH) (hxP : x ∉ A eP) (hdisj : Disjoint (A eH) (A eP))
    (hcov : ∀ z, z = x ∨ z ∈ A eH ∨ z ∈ A eP)
    (hxP' : x ∈ A eP') (hyH' : y ∉ A eH') (hyP' : y ∉ A eP')
    (hdisj' : Disjoint (A eH') (A eP')) (hcov' : ∀ z, z = y ∨ z ∈ A eH' ∨ z ∈ A eP') :
    Fintype.card X ≤ 2 * (A eP).card + 2 ∨ Fintype.card X ≤ 2 * (A eP').card + 2 := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  have hn : (A eH).card + (A eP).card + 1 = Fintype.card X := by
    have : insert x (A eH ∪ A eP) = univ := eq_univ_of_forall fun z => by
      rcases hcov z with h | h | h <;> simp [h]
    rw [← card_univ, ← this, card_insert_of_notMem (by simp [hxH, hxP]),
      card_union_of_disjoint hdisj]
  have hn' : (A eH').card + (A eP').card + 1 = Fintype.card X := by
    have : insert y (A eH' ∪ A eP') = univ := eq_univ_of_forall fun z => by
      rcases hcov' z with h | h | h <;> simp [h]
    rw [← card_univ, ← this, card_insert_of_notMem (by simp [hyH', hyP']),
      card_union_of_disjoint hdisj']
  have hinter : (A eH ∩ A eH').Nonempty := by
    rw [← card_pos]
    have := card_union_add_card_inter (A eH) (A eH')
    have := card_le_univ (A eH ∪ A eH')
    omega
  obtain ⟨t, ht⟩ := hinter
  rw [mem_inter] at ht
  have hxH' : x ∉ A eH' := fun h => disjoint_left.mp hdisj' h hxP'
  have hyH : y ∉ A eH := fun h => disjoint_left.mp hdisj h hyP
  have htP : t ∉ A eP := disjoint_left.mp hdisj ht.1
  have htP' : t ∉ A eP' := disjoint_left.mp hdisj' ht.2
  have key : A eH = A eH' := by
    rcases hcompat eH eH' with h | h | h | h
    · exact absurd ht.2 (disjoint_left.mp h ht.1)
    · refine Subset.antisymm h fun s hs => ?_
      rcases hcov s with rfl | h' | h'
      · exact absurd hs hxH'
      · exact h'
      · exact (cpt_list (hcompat eH' eP) [s, t] [y, x] (by simp [hs, ht.2])
          (by simp [hyH', hxH']) ⟨⟨s, by simp, h'⟩, ⟨t, by simp, htP⟩, ⟨y, by simp, hyP⟩,
            ⟨x, by simp, hxP⟩⟩).elim
    · refine Subset.antisymm (fun s hs => ?_) h
      rcases hcov' s with rfl | h' | h'
      · exact absurd hs hyH
      · exact h'
      · exact (cpt_list (hcompat eH eP') [s, t] [x, y] (by simp [hs, ht.1])
          (by simp [hyH, hxH]) ⟨⟨s, by simp, h'⟩, ⟨t, by simp, htP'⟩, ⟨x, by simp, hxP'⟩,
            ⟨y, by simp, hyP'⟩⟩).elim
    · have : x ∈ A eH ∪ A eH' := h ▸ mem_univ x
      rcases mem_union.mp this with h' | h'
      · exact absurd h' hxH
      · exact absurd h' hxH'
  by_cases hs : ∃ s, s ∉ A eH ∧ s ≠ x ∧ s ≠ y
  · obtain ⟨s, hsH, hsx, hsy⟩ := hs
    obtain ⟨eQ, heQ⟩ := hcompl eP
    obtain ⟨eQ', heQ'⟩ := hcompl eP'
    have hsP : s ∈ A eP := by
      rcases hcov s with h | h | h
      · exact absurd h hsx
      · exact absurd h hsH
      · exact h
    have hsP' : s ∈ A eP' := by
      rcases hcov' s with h | h | h
      · exact absurd h hsy
      · exact absurd (key ▸ h) hsH
      · exact h
    exact cpt_list (hcompat eQ eQ') [t, x] [y, s] (by simp [heQ, htP, hxP])
      (by simp [heQ, hyP, hsP]) ⟨⟨t, by simp, by simp [heQ', htP']⟩,
        ⟨x, by simp, by simp [heQ', hxP']⟩, ⟨y, by simp, by simp [heQ', hyP']⟩,
        ⟨s, by simp, by simp [heQ', hsP']⟩⟩
  · push Not at hs
    obtain ⟨e', he'⟩ := exists_eq_pair_of_compl hcompl hxH hyH fun z hz => by
      by_cases hzx : z = x
      · exact Or.inl hzx
      · exact Or.inr (hs z hz hzx)
    exact hcon e' he'

end Main

/-! ### Split systems -/

/-- **Robust cherry lemma for split systems**: the selection step of Atteson's theorem
(Atteson 1999), with a proof after Mihaescu, Levy & Pachter (2009, Theorem 16).
Let `A e` (`e : E`) be a compatible binary system of splits with positive weights `w`,
containing every trivial split and closed under complement, on at least four taxa, and let
`d x y` be half the total weight of the indices whose side separates `x` and `y`. Let `μ` be
a lower bound on the weight of every internal split (both sides with at least two taxa). If
`D` is symmetric, vanishes on the diagonal, and `|D x y - d x y| < μ / 2` for all distinct
`x, y`, then a pair of distinct taxa minimizing the Q-criterion
`(|X| - 2) D x y - ∑_z D x z - ∑_z D y z` is a side of the split system. -/
theorem exists_eq_pair_of_qCriterion_min_of_abs_sub_lt {E : Type*} [Fintype E]
    (A : E → Finset X) (w : E → ℝ) (hw : ∀ e, 0 < w e) (hne : ∀ e, (A e).Nonempty)
    (hcompl : ∀ e, ∃ e', A e' = univ \ A e)
    (hcompat : ∀ e e', Disjoint (A e) (A e') ∨ A e ⊆ A e' ∨ A e' ⊆ A e ∨ A e ∪ A e' = univ)
    (hbin : ∀ e, 2 ≤ (A e).card → ∃ e₁ e₂, Disjoint (A e₁) (A e₂) ∧ A e₁ ∪ A e₂ = A e)
    (hsingle : ∀ z, ∃ e, A e = {z}) (hX : 4 ≤ Fintype.card X)
    {μ : ℝ} (hμ : ∀ e, 2 ≤ (A e).card → 2 ≤ (univ \ A e).card → μ ≤ w e)
    {d D : X → X → ℝ}
    (hd : ∀ x y, d x y = (1 / 2) * ∑ e, w e * (if (x ∈ A e ↔ y ∈ A e) then 0 else 1))
    (hDsymm : ∀ x y, D x y = D y x) (hD0 : ∀ x, D x x = 0)
    (hDd : ∀ x y, x ≠ y → |D x y - d x y| < μ / 2)
    {x y : X} (hxy : x ≠ y)
    (hmin : ∀ x' y', x' ≠ y' →
      ((Fintype.card X : ℝ) - 2) * D x y - ∑ z, D x z - ∑ z, D y z ≤
        ((Fintype.card X : ℝ) - 2) * D x' y' - ∑ z, D x' z - ∑ z, D y' z) :
    ∃ e, A e = {x, y} := by
  have hd' : ∀ x y, d x y = (1 / 2) * ∑ e, w e * sep (A e) x y := hd
  have hmin' : ∀ x' y', x' ≠ y' → nj D x y ≤ nj D x' y' := hmin
  have hsymm : nj D x y = nj D y x := by
    unfold nj
    rw [hDsymm x y]
    ring
  by_contra hcon
  have hcon' : ∀ e, A e ≠ {x, y} := fun e h => hcon ⟨e, h⟩
  have hX3 : 3 ≤ Fintype.card X := by omega
  obtain ⟨eH, eP, hyP, hxH, hxP, hdisj, hcov⟩ := decomp hcompl hbin hsingle hX3 hxy
  obtain ⟨eH', eP', hxP', hyH', hyP', hdisj', hcov'⟩ := decomp hcompl hbin hsingle hX3 hxy.symm
  -- a branch reduced to one taxon `k` makes `{x, k}` (or `{y, k}`) a cherry
  have case1 : ∀ {u v : X} {eH eP : E}, u ≠ v → v ∈ A eP → u ∉ A eH → u ∉ A eP →
      Disjoint (A eH) (A eP) → (∀ z, z = u ∨ z ∈ A eH ∨ z ∈ A eP) → (A eH).card = 1 →
      ∃ k, k ≠ u ∧ nj D u k < nj D u v := by
    intro u v eH eP huv hvP huH huP hdisj hcov h1
    obtain ⟨k, hk⟩ := card_eq_one.mp h1
    have hkH : k ∈ A eH := by rw [hk]; simp
    have hkP : k ∉ A eP := disjoint_left.mp hdisj hkH
    have huk : u ≠ k := fun h => huH (h ▸ hkH)
    have hvk : v ≠ k := fun h => hkP (h ▸ hvP)
    obtain ⟨eQ, hQ⟩ := exists_eq_pair_of_compl hcompl huP hkP fun z hz => by
      rcases hcov z with h | h | h
      · exact Or.inl h
      · rw [hk, mem_singleton] at h
        exact Or.inr h
      · exact absurd h hz
    exact ⟨k, huk.symm,
      nj_lt_of_side_pair hw hcompl hcompat hX hμ hd' hDsymm hD0 hDd huk huv.symm hvk hQ⟩
  by_cases hH1 : (A eH).card = 1
  · obtain ⟨k, hk, hlt⟩ := case1 hxy hyP hxH hxP hdisj hcov hH1
    linarith [hmin' x k hk.symm]
  by_cases hH1' : (A eH').card = 1
  · obtain ⟨k, hk, hlt⟩ := case1 hxy.symm hxP' hyH' hyP' hdisj' hcov' hH1'
    linarith [hmin' y k hk.symm]
  have hH2 : 2 ≤ (A eH).card := by have := (hne eH).card_pos; omega
  have hH2' : 2 ≤ (A eH').card := by have := (hne eH').card_pos; omega
  have hcon'' : ∀ e, A e ≠ {y, x} := fun e h => hcon' e (h.trans (pair_comm y x))
  rcases card_le_or_card_le hcompl hcompat hxy hcon' hyP hxH hxP hdisj hcov hxP' hyH' hyP'
      hdisj' hcov' with hs | hs
  · obtain ⟨a, b, hab, hlt⟩ := exists_nj_lt hw hne hcompl hcompat hbin hμ hd' hDsymm hD0 hDd
      hxy hcon' hyP hxH hxP hdisj hcov hH2 hs
    linarith [hmin' a b hab]
  · obtain ⟨a, b, hab, hlt⟩ := exists_nj_lt hw hne hcompl hcompat hbin hμ hd' hDsymm hD0 hDd
      hxy.symm hcon'' hxP' hyH' hyP' hdisj' hcov' hH2' hs
    linarith [hmin' a b hab]


/-! ### Binary phylogenetic trees -/

omit [DecidableEq X] in
/-- In a binary phylogenetic tree, a dart whose side holds at least two taxa does not start at
a taxon. -/
private lemma fst_notMem_range_of_two_le_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ι : X → V} (hT : IsBinaryPhylogeneticTree G ι) (t : G.Dart)
    (h : 2 ≤ (side G ι t.fst t.snd).card) : t.fst ∉ Set.range ι := by
  rintro ⟨z, hz⟩
  have := side_leaf hT (hz ▸ t.adj)
  rw [← hz, this, Finset.card_singleton] at h
  omega

/-- The sides of the darts of a binary phylogenetic tree form a compatible binary split
system, closed under complement and containing every trivial split. -/
private lemma side_splitSystem {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ι : X → V} (hT : IsBinaryPhylogeneticTree G ι) :
    (∀ t : G.Dart, (side G ι t.fst t.snd).Nonempty) ∧
    (∀ t : G.Dart, ∃ t' : G.Dart, side G ι t'.fst t'.snd = univ \ side G ι t.fst t.snd) ∧
    (∀ t t' : G.Dart, Disjoint (side G ι t.fst t.snd) (side G ι t'.fst t'.snd) ∨
      side G ι t.fst t.snd ⊆ side G ι t'.fst t'.snd ∨
      side G ι t'.fst t'.snd ⊆ side G ι t.fst t.snd ∨
      side G ι t.fst t.snd ∪ side G ι t'.fst t'.snd = univ) ∧
    (∀ t : G.Dart, 2 ≤ (side G ι t.fst t.snd).card → ∃ t₁ t₂ : G.Dart,
      Disjoint (side G ι t₁.fst t₁.snd) (side G ι t₂.fst t₂.snd) ∧
        side G ι t₁.fst t₁.snd ∪ side G ι t₂.fst t₂.snd = side G ι t.fst t.snd) ∧
    (∀ z, ∃ t : G.Dart, side G ι t.fst t.snd = {z}) := by
  have hsw : ∀ t : G.Dart, side G ι t.snd t.fst = univ \ side G ι t.fst t.snd := fun t =>
    side_swap hT.1 t.adj
  refine ⟨fun t => side_nonempty hT t.adj, fun t => ⟨t.symm, hsw t⟩, fun t t' => ?_,
    fun t ht => ?_, fun z => ?_⟩
  · rcases side_compat (ι := ι) hT.1 t.adj t'.adj with h | h | h | h
    · rw [hsw t] at h
      right; right; right
      ext z
      by_cases hz : z ∈ side G ι t.fst t.snd
      · simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        left
        exact hz
      · simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        right
        exact h (by simp [hz])
    · rw [hsw t, hsw t'] at h
      right; right; left
      intro z hz
      by_contra hz'
      have := h (by simp [hz'] : z ∈ univ \ side G ι t.fst t.snd)
      simp [hz] at this
    · right; left
      exact h
    · rw [hsw t'] at h
      left
      rw [Finset.disjoint_left]
      intro z hz hz'
      have := h hz
      simp [hz'] at this
  · obtain ⟨c, e, hc, he, -, -, -, hdisj, hunion⟩ :=
      side_eq_union hT (fst_notMem_range_of_two_le_card hT t ht) t.adj
    exact ⟨⟨(c, t.fst), hc.symm⟩, ⟨(e, t.fst), he.symm⟩, hdisj, hunion.symm⟩
  · have h1 : G.degree (ι z) = 1 := (hT.2.2.1 (ι z)).mpr ⟨z, rfl⟩
    obtain ⟨b, hb, -⟩ := (G.degree_eq_one_iff_existsUnique_adj).mp h1
    exact ⟨⟨(ι z, b), hb⟩, side_leaf hT hb⟩

/-- **Robust cherry lemma for neighbor joining**: the selection step of Atteson's theorem
(Atteson 1999), with a proof after Mihaescu, Levy & Pachter (2009, Theorem 16). Let `d` be
the path-length metric of a binary phylogenetic `X`-tree `(G, ι)` with positive edge lengths
`w` and at least four taxa, and let `μ` be a lower bound on the lengths of the internal edges
(edges with no taxon at either end). Let `D` be a symmetric dissimilarity with zero diagonal
such that `|D x y - d x y| < μ / 2` for all distinct taxa.
If the distinct taxa `x, y` minimize the Q-criterion of `D` over all pairs of distinct
singleton clusters at the start of neighbor joining, then `ι x` and `ι y` have a common
neighbor: they form a cherry. The bound is sharp: with `≤ μ / 2` a non-cherry can tie
(see the tests). -/
theorem exists_adj_adj_of_qCriterion_min_of_abs_sub_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ι : X → V} (hT : IsBinaryPhylogeneticTree G ι)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {d : X → X → ℝ}
    (hd : ∀ x y (p : G.Walk (ι x) (ι y)), p.IsPath → d x y = (p.edges.map w).sum)
    {μ : ℝ} (hμ : ∀ a b, G.Adj a b → a ∉ Set.range ι → b ∉ Set.range ι → μ ≤ w s(a, b))
    {D : X → X → ℝ} (hDsymm : ∀ x y, D x y = D y x) (hD0 : ∀ x, D x x = 0)
    (hDd : ∀ x y, x ≠ y → |D x y - d x y| < μ / 2) (hX : 4 ≤ Fintype.card X) {x y : X}
    (hxy : x ≠ y)
    (hmin : ∀ a' ∈ univ.image (fun x => ({x} : Finset X)),
      ∀ b' ∈ univ.image (fun x => ({x} : Finset X)), a' ≠ b' →
        qCriterion (univ.image fun x => ({x} : Finset X)) (initialDist D) {x} {y} ≤
          qCriterion (univ.image fun x => ({x} : Finset X)) (initialDist D) a' b') :
    ∃ u, G.Adj (ι x) u ∧ G.Adj (ι y) u := by
  obtain ⟨hne, hcompl, hcompat, hbin, hsingle⟩ := side_splitSystem hT
  have hμ' : ∀ t : G.Dart, 2 ≤ (side G ι t.fst t.snd).card →
      2 ≤ (univ \ side G ι t.fst t.snd).card → μ ≤ w t.edge := by
    intro t h1 h2
    have h2' : 2 ≤ (side G ι t.snd t.fst).card := by rwa [side_swap hT.1 t.adj]
    exact hμ t.fst t.snd t.adj (fst_notMem_range_of_two_le_card hT t h1)
      (fst_notMem_range_of_two_le_card hT t.symm h2')
  obtain ⟨t, ht⟩ := exists_eq_pair_of_qCriterion_min_of_abs_sub_lt
    (fun t : G.Dart => side G ι t.fst t.snd) (fun t => w t.edge) (fun t => hw _ t.edge_mem)
    hne hcompl hcompat hbin hsingle hX hμ' (fun x y => dist_eq_sum_darts hT.1 hd x y) hDsymm
    hD0 hDd hxy (fun x' y' hne' => by
      have := hmin {x'} (by simp) {y'} (by simp) (by simpa using hne')
      rwa [qCriterion_singleton, qCriterion_singleton] at this)
  exact ⟨t.fst, adj_adj_of_side_eq_pair hT t.adj hxy ht⟩

/-- **The first join of neighbor joining on a perturbed tree metric joins a cherry.** Under the
hypotheses of `exists_adj_adj_of_qCriterion_min_of_abs_sub_lt`, any pair of clusters that
neighbor joining run on `D` may join from the initial singletons consists of two taxa with a
common neighbor. -/
theorem NJRun.exists_adj_adj_of_join_init_of_abs_sub_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ι : X → V} (hT : IsBinaryPhylogeneticTree G ι)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {d : X → X → ℝ}
    (hd : ∀ x y (p : G.Walk (ι x) (ι y)), p.IsPath → d x y = (p.edges.map w).sum)
    {μ : ℝ} (hμ : ∀ a b, G.Adj a b → a ∉ Set.range ι → b ∉ Set.range ι → μ ≤ w s(a, b))
    {D : X → X → ℝ} (hDsymm : ∀ x y, D x y = D y x) (hD0 : ∀ x, D x x = 0)
    (hDd : ∀ x y, x ≠ y → |D x y - d x y| < μ / 2)
    {a b : Finset X} (ha : a ∈ univ.image fun x => ({x} : Finset X))
    (hb : b ∈ univ.image fun x => ({x} : Finset X)) (hab : a ≠ b)
    (h4 : 4 ≤ (univ.image fun x => ({x} : Finset X)).card)
    (hmin : ∀ a' ∈ univ.image (fun x => ({x} : Finset X)),
      ∀ b' ∈ univ.image (fun x => ({x} : Finset X)), a' ≠ b' →
        qCriterion (univ.image fun x => ({x} : Finset X)) (initialDist D) a b ≤
          qCriterion (univ.image fun x => ({x} : Finset X)) (initialDist D) a' b') :
    ∃ x y u, a = {x} ∧ b = {y} ∧ x ≠ y ∧ G.Adj (ι x) u ∧ G.Adj (ι y) u := by
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hb
  have hxy : x ≠ y := fun h => hab (by rw [h])
  rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ] at h4
  obtain ⟨u, hu⟩ := exists_adj_adj_of_qCriterion_min_of_abs_sub_lt hT hw hd hμ hDsymm hD0 hDd
    h4 hxy hmin
  exact ⟨x, y, u, rfl, rfl, hxy, hu⟩


/-! ### The whole run -/

/-- **Neighbor joining averages up to row shifts.** Along every run of neighbor joining on a
symmetric dissimilarity `d` with zero diagonal there are weights `α s` (nonnegative, supported
on `s`, summing to `1`) and row terms `κ s` such that the cluster dissimilarity vanishes on the
diagonal and `D s t = ∑ x, ∑ y, α s x * α t y * d x y - κ s - κ t` for distinct current
clusters. Joining `a, b` takes `α (a ∪ b) = (α a + α b) / 2` and
`κ (a ∪ b) = (κ a + κ b + D a b) / 2`. -/
theorem NJRun.exists_avg {d : X → X → ℝ} (hsymm : ∀ x y, d x y = d y x)
    (h0 : ∀ x, d x x = 0) {S : Finset (Finset X)} {D : Finset X → Finset X → ℝ}
    {C : Finset (Finset X)} (hrun : NJRun d S D C) :
    ∃ (α : Finset X → X → ℝ) (κ : Finset X → ℝ),
      (∀ s ∈ S, ∀ x, 0 ≤ α s x) ∧ (∀ s ∈ S, ∀ x, x ∉ s → α s x = 0) ∧
      (∀ s ∈ S, ∑ x, α s x = 1) ∧ (∀ s ∈ S, D s s = 0) ∧
      ∀ s ∈ S, ∀ t ∈ S, s ≠ t → D s t = ∑ x, ∑ y, α s x * α t y * d x y - κ s - κ t := by
  classical
  have avg_symm (p q : X → ℝ) :
      (∑ x, ∑ y, p x * q y * d x y) = ∑ x, ∑ y, q x * p y * d x y := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro x _
    rw [hsymm x y]
    ring
  have avg_left (p q r : X → ℝ) :
      (∑ x, ∑ y, (p x + q x) / 2 * r y * d x y) =
        ((∑ x, ∑ y, p x * r y * d x y) +
          ∑ x, ∑ y, q x * r y * d x y) / 2 := by
    simp_rw [add_div, add_mul, div_mul_eq_mul_div]
    simp only [Finset.sum_add_distrib, Finset.sum_div]
  induction hrun with
  | init =>
    refine ⟨fun s x => if x ∈ s then 1 else 0, fun _ => 0, ?_, ?_, ?_, ?_, ?_⟩
    · intro s _ x
      change 0 ≤ if x ∈ s then (1 : ℝ) else 0
      split_ifs <;> norm_num
    · intro s _ x hx
      simp [hx]
    · intro s hs
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hs
      simp
    · intro s hs
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hs
      simp [initialDist, h0]
    · intro s hs t ht _
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp ht
      simp [initialDist, ite_mul, mul_ite]
  | @join S D C a b _ _ ha hb _ _ ih =>
    obtain ⟨α, κ, hnonneg, hsupp, hsum, hdiag, havg⟩ := ih
    let α' : Finset X → X → ℝ :=
      fun s x => if s = a ∪ b then (α a x + α b x) / 2 else α s x
    let κ' : Finset X → ℝ :=
      fun s => if s = a ∪ b then (κ a + κ b + D a b) / 2 else κ s
    have old_mem {s : Finset X} (hs : s ∈ insert (a ∪ b) ((S.erase a).erase b))
        (h : s ≠ a ∪ b) : s ∈ S ∧ s ≠ a ∧ s ≠ b := by
      have he : s ∈ (S.erase a).erase b := (Finset.mem_insert.mp hs).resolve_left h
      obtain ⟨hsb, hsa⟩ := Finset.mem_erase.mp he
      obtain ⟨hsa, hs⟩ := Finset.mem_erase.mp hsa
      exact ⟨hs, hsa, hsb⟩
    have joined_avg {t : Finset X} (ht : t ∈ insert (a ∪ b) ((S.erase a).erase b))
        (htu : t ≠ a ∪ b) :
        (D a t + D b t - D a b) / 2 =
          (∑ x, ∑ y, (α a x + α b x) / 2 * α t y * d x y) -
            (κ a + κ b + D a b) / 2 - κ t := by
      obtain ⟨ht, hta, htb⟩ := old_mem ht htu
      rw [havg a ha t ht hta.symm, havg b hb t ht htb.symm, avg_left]
      ring
    refine ⟨α', κ', ?_, ?_, ?_, ?_, ?_⟩
    · intro s hs x
      by_cases hsu : s = a ∪ b
      · simp only [α', hsu, ite_eq_left]
        exact div_nonneg (add_nonneg (hnonneg a ha x) (hnonneg b hb x)) (by norm_num)
      · simpa only [α', ite_eq_right hsu] using hnonneg s (old_mem hs hsu).1 x
    · intro s hs x hx
      by_cases hsu : s = a ∪ b
      · have hxa : x ∉ a := fun h => hx (hsu ▸ Finset.mem_union_left b h)
        have hxb : x ∉ b := fun h => hx (hsu ▸ Finset.mem_union_right a h)
        simp [α', hsu, hsupp a ha x hxa, hsupp b hb x hxb]
      · simpa only [α', ite_eq_right hsu] using hsupp s (old_mem hs hsu).1 x hx
    · intro s hs
      by_cases hsu : s = a ∪ b
      · simp only [α', hsu, ite_eq_left]
        rw [← Finset.sum_div, Finset.sum_add_distrib, hsum a ha, hsum b hb]
        norm_num
      · simpa only [α', ite_eq_right hsu] using hsum s (old_mem hs hsu).1
    · intro s hs
      by_cases hsu : s = a ∪ b
      · simp [joinDist, hsu]
      · simpa only [joinDist, ite_eq_right hsu] using hdiag s (old_mem hs hsu).1
    · intro s hs t ht hst
      by_cases hsu : s = a ∪ b
      · subst s
        have htu : t ≠ a ∪ b := Ne.symm hst
        simpa [joinDist, α', κ', htu] using joined_avg ht htu
      · by_cases htu : t = a ∪ b
        · subst t
          have heq := joined_avg hs hsu
          rw [avg_symm] at heq
          simpa [joinDist, α', κ', hsu] using heq.trans (by ring)
        · simpa only [joinDist, α', κ', ite_eq_right hsu, ite_eq_right htu] using
            havg s (old_mem hs hsu).1 t (old_mem ht htu).1 hst

omit [Fintype X] [DecidableEq X] in
/-- **The shifting lemma** (Mihaescu, Levy & Pachter 2009, Lemma 4): if `D'` agrees with `D` on
the diagonal of `S` and `D' s t = D s t + f s + f t` for distinct `s, t ∈ S`, then the
Q-criterion of every pair of distinct clusters drops by the same amount `2 ∑_{c ∈ S} f c`, so
both have the same minimizing pairs. -/
theorem qCriterion_eq_sub_of_shift (S : Finset (Finset X)) {D D' : Finset X → Finset X → ℝ}
    (f : Finset X → ℝ) (hdiag : ∀ s ∈ S, D' s s = D s s)
    (hoff : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → D' s t = D s t + f s + f t) {a b : Finset X}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    qCriterion S D' a b = qCriterion S D a b - 2 * ∑ c ∈ S, f c := by
  classical
  have h1card : 1 ≤ S.card := Finset.one_le_card.mpr ⟨a, ha⟩
  have key : ∀ x ∈ S, ∑ c ∈ S, D' x c
      = ∑ c ∈ S, D x c + ((S.card : ℝ) - 2) * f x + ∑ c ∈ S, f c := by
    intro x hx
    have hdiag_x : D' x x = D x x := hdiag x hx
    have hcongr : ∑ c ∈ S.erase x, D' x c
        = ∑ c ∈ S.erase x, (D x c + f x + f c) := by
      apply Finset.sum_congr rfl
      intro c hc
      exact hoff x hx c (Finset.mem_of_mem_erase hc)
        (Ne.symm (Finset.ne_of_mem_erase hc))
    have hconst : ∑ c ∈ S.erase x, f x = ((S.erase x).card : ℝ) * f x := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have hsplit : ∑ c ∈ S.erase x, (D x c + f x + f c)
        = ∑ c ∈ S.erase x, D x c
          + (((S.erase x).card : ℝ) * f x + ∑ c ∈ S.erase x, f c) := by
      simp only [Finset.sum_add_distrib]
      rw [hconst]
      ring
    have eD' : ∑ c ∈ S, D' x c
        = D' x x + ∑ c ∈ S.erase x, D' x c :=
      (Finset.add_sum_erase S _ hx).symm
    have eD : ∑ c ∈ S, D x c
        = D x x + ∑ c ∈ S.erase x, D x c :=
      (Finset.add_sum_erase S _ hx).symm
    have ef : ∑ c ∈ S, f c = f x + ∑ c ∈ S.erase x, f c :=
      (Finset.add_sum_erase S _ hx).symm
    have hcard : S.card = (S.erase x).card + 1 := by
      have h2 := Finset.card_erase_of_mem hx
      omega
    have hcardR : (S.card : ℝ) = ((S.erase x).card : ℝ) + 1 := by
      exact_mod_cast hcard
    rw [eD', hcongr, hsplit, hdiag_x, eD, ef, hcardR]
    ring
  have hab' : D' a b = D a b + f a + f b := hoff a ha b hb hab
  have sum_a := key a ha
  have sum_b := key b hb
  unfold qCriterion
  rw [hab', sum_a, sum_b]
  ring

omit [DecidableEq X] in
/-- A weighted average of entries each within `r` is within `r`. -/
private lemma abs_sum_sum_mul_lt {s t : Finset X} {α β : X → ℝ} {E : X → X → ℝ} {r : ℝ}
    (hα : ∀ x, 0 ≤ α x) (hβ : ∀ y, 0 ≤ β y) (hαs : ∀ x, x ∉ s → α x = 0)
    (hβt : ∀ y, y ∉ t → β y = 0) (hα1 : ∑ x, α x = 1) (hβ1 : ∑ y, β y = 1)
    (hE : ∀ x ∈ s, ∀ y ∈ t, |E x y| < r) :
    |∑ x, ∑ y, α x * β y * E x y| < r := by
  have avg {u : Finset X} {w f : X → ℝ} (hw : ∀ i, 0 ≤ w i)
      (hs : ∀ i, i ∉ u → w i = 0) (h1 : ∑ i, w i = 1) (hf : ∀ i ∈ u, |f i| < r) :
      |∑ i, w i * f i| < r := by
    have hu : ∑ i ∈ u, w i = 1 := (sum_subset u.subset_univ fun i _ => hs i).trans h1
    rw [← sum_subset u.subset_univ]
    · exact abs_lt.mpr ((convex_Ioo (-r) r).sum_mem (z := f) (fun i _ => hw i) hu
        fun i hi => abs_lt.mp (hf i hi))
    · intro i _ hi
      rw [hs i hi, zero_mul]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  exact avg hα hαs hα1 fun x hx => avg hβ hβt hβ1 (hE x hx)

/-- **Atteson's theorem: neighbor joining has `ℓ∞` radius `1/2`** (Atteson 1999). Let `d` be
the path-length metric of a binary phylogenetic `X`-tree `(G, ι)` with positive edge lengths
`w`, let `μ` be a lower bound on the lengths of its internal edges (edges with no taxon at
either end), and let `D` be a symmetric dissimilarity with zero diagonal such that
`|D x y - d x y| < μ / 2` for all distinct taxa. Then every complete run of neighbor joining on
`D` (stopped with at most three clusters) forms exactly the splits of the internal edges of the
tree: a set of taxa `A` or its complement is a formed cluster if and only if `A` is the set of
taxa on the `a`-side of an edge `{a, b}` with both endpoints internal.

Source: Atteson (1999); stated as Theorem 2 of Mihaescu, Levy and Pachter (2009). `NJRun` uses
the Studier–Keppler update. The proof was written for this formalization: up to row shifts,
which do not change the pairs neighbor joining selects, the cluster dissimilarity of a run is an
average of `D` (`NJRun.exists_avg`), so its errors against the tree metric of the current
clusters stay below `μ / 2`, and the cherry step
`exists_eq_pair_of_qCriterion_min_of_abs_sub_lt` applies at every join. -/
theorem njRun_splits_of_abs_sub_lt {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ι : X → V} (hT : IsBinaryPhylogeneticTree G ι) {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) {d : X → X → ℝ}
    (hd : ∀ x y (p : G.Walk (ι x) (ι y)), p.IsPath → d x y = (p.edges.map w).sum)
    {μ : ℝ} (hμ : ∀ a b, G.Adj a b → a ∉ Set.range ι → b ∉ Set.range ι → μ ≤ w s(a, b))
    {D : X → X → ℝ} (hDsymm : ∀ x y, D x y = D y x) (hD0 : ∀ x, D x x = 0)
    (hDd : ∀ x y, x ≠ y → |D x y - d x y| < μ / 2)
    {S : Finset (Finset X)} {Dc : Finset X → Finset X → ℝ} {C : Finset (Finset X)}
    (hrun : NJRun D S Dc C) (hS : S.card ≤ 3) (A : Finset X) :
    (A ∈ C ∨ univ \ A ∈ C) ↔
      ∃ a b, G.Adj a b ∧ a ∉ Set.range ι ∧ b ∉ Set.range ι ∧
        ∀ x, x ∈ A ↔ (G.deleteEdges {s(a, b)}).Reachable (ι x) a := by
  refine njRun_splits_of_join hT (fun {S Dc C a b} hr hside hdisj hcover h4 ha hb hab hmin => ?_)
    hrun hS A
  classical
  obtain ⟨α, κ, hα0, hαs, hα1, hdiag, hrep⟩ := NJRun.exists_avg hDsymm hD0 hr
  obtain ⟨E, _, A', w', ρ, hw', hne, hcompl, hcompat, hbin, hsingle, hint, hpair, hdec⟩ :=
    exists_splitSystem_of_partition hT hw hd hside hdisj hcover
  -- the row terms of the tree metric, averaged
  let ρbar : Finset X → ℝ := fun s => if h : s ∈ S then ∑ x, α s x * ρ ⟨s, h⟩ x else 0
  -- the cluster dissimilarity shifted to the average of `D` minus the averaged row terms
  let F : Finset X → Finset X → ℝ := fun s t =>
    if s = t then 0 else ∑ x, ∑ y, α s x * α t y * D x y - ρbar s - ρbar t
  let dY : {s // s ∈ S} → {s // s ∈ S} → ℝ := fun s t =>
    (1 / 2) * ∑ e, w' e * (if (s ∈ A' e ↔ t ∈ A' e) then 0 else 1)
  have hcardY : 4 ≤ Fintype.card {s // s ∈ S} := by
    rw [Fintype.card_coe]; exact h4
  have hμY : ∀ e, 2 ≤ (A' e).card → 2 ≤ (univ \ A' e).card → μ ≤ w' e := fun e h1 h2 => by
    obtain ⟨u, v, huv, hu, hv, he⟩ := hint e h1 h2
    rw [he]
    exact hμ u v huv hu hv
  have hFsymm : ∀ s t : {s // s ∈ S}, F s t = F t s := by
    intro s t
    by_cases h : (s : Finset X) = t
    · simp [F, h]
    · simp only [F, ite_eq_right h, ite_eq_right (Ne.symm h)]
      rw [Finset.sum_comm]
      simp only [hDsymm, mul_comm (α s _)]
      ring
  have hF0 : ∀ s : {s // s ∈ S}, F s s = 0 := fun s => by simp [F]
  have hFd : ∀ s t : {s // s ∈ S}, s ≠ t → |F s t - dY s t| < μ / 2 := by
    intro s t hst
    have hst' : (s : Finset X) ≠ t := fun h => hst (Subtype.ext h)
    have hρs : ρbar s = ∑ x, α s x * ρ s x := dite_eq_left s.2
    have hρt : ρbar t = ∑ y, α t y * ρ t y := dite_eq_left t.2
    have hFst : F s t = ∑ x, ∑ y, α s x * α t y * D x y - ρbar s - ρbar t := ite_eq_right hst'
    have hpt : ∀ x y, α s x * α t y * d x y =
        α s x * α t y * (dY s t + ρ s x + ρ t y) := by
      intro x y
      by_cases hx : x ∈ (s : Finset X)
      · by_cases hy : y ∈ (t : Finset X)
        · rw [hdec s t hst x hx y hy]
        · rw [hαs t t.2 y hy]
          ring
      · rw [hαs s s.2 x hx]
        ring
    have hrow : ∀ x, ∑ y, α s x * α t y * (dY s t + ρ s x + ρ t y) =
        α s x * (dY s t + ρ s x) + α s x * ∑ y, α t y * ρ t y := by
      intro x
      have h1 : ∀ y, α s x * α t y * (dY s t + ρ s x + ρ t y) =
          α s x * (dY s t + ρ s x) * α t y + α s x * (α t y * ρ t y) := fun y => by ring
      simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hα1 t t.2, mul_one]
    have hsum : ∑ x, ∑ y, α s x * α t y * d x y = dY s t + ρbar s + ρbar t := by
      rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hpt x y,
        Finset.sum_congr rfl fun x _ => hrow x, hρs, hρt]
      have h2 : ∀ x, α s x * (dY s t + ρ s x) + α s x * ∑ y, α t y * ρ t y =
          dY s t * α s x + α s x * ρ s x + (∑ y, α t y * ρ t y) * α s x := fun x => by ring
      rw [Finset.sum_congr rfl fun x _ => h2 x, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, hα1 s s.2]
      ring
    have hdiff : F s t - dY s t = ∑ x, ∑ y, α s x * α t y * (D x y - d x y) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [hsum, hFst]
      ring
    rw [hdiff]
    exact abs_sum_sum_mul_lt (hα0 s s.2) (hα0 t t.2) (hαs s s.2) (hαs t t.2) (hα1 s s.2)
      (hα1 t t.2) fun x hx y hy => hDd x y fun h =>
        Finset.disjoint_left.mp (hdisj s s.2 t t.2 hst') hx (h ▸ hy)
  have hQ : ∀ u v : {s // s ∈ S}, u ≠ v →
      ((Fintype.card {s // s ∈ S} : ℝ) - 2) * F u v - ∑ z : {s // s ∈ S}, F u z -
        ∑ z : {s // s ∈ S}, F v z = qCriterion S Dc u v - 2 * ∑ c ∈ S, (κ c - ρbar c) := by
    intro u v huv
    have h := qCriterion_eq_sub_of_shift S (D := Dc) (D' := F) (fun c => κ c - ρbar c)
      (fun s hs => by simp [F, hdiag s hs])
      (fun s hs t ht hst => by
        simp only [F, ite_eq_right hst, hrep s hs t ht hst]
        ring) u.2 v.2 (fun h => huv (Subtype.ext h))
    rw [← h]
    unfold qCriterion
    rw [Fintype.card_coe, Finset.sum_coe_sort S (fun c => F u c),
      Finset.sum_coe_sort S (fun c => F v c)]
  obtain ⟨e, he⟩ := exists_eq_pair_of_qCriterion_min_of_abs_sub_lt A' w' hw' hne hcompl hcompat
    hbin hsingle hcardY hμY (d := dY) (D := fun s t => F s t) (fun _ _ => rfl) hFsymm hF0 hFd
    (x := ⟨a, ha⟩) (y := ⟨b, hb⟩) (fun h => hab (congrArg Subtype.val h))
    (fun x' y' hxy' => by
      rw [hQ _ _ (fun h => hab (congrArg Subtype.val h)), hQ x' y' hxy']
      linarith [hmin x' x'.2 y' y'.2 (fun h => hxy' (Subtype.ext h))])
  exact hpair e _ _ he

end Cslib.Bioinformatics.Phylogenetics.NeighborJoining
