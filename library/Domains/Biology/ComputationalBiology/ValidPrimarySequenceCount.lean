/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.ValidPlaneTrees
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Words of length four with exactly one valid plane tree

Over a complementary alphabet with $2m$ letters, this module counts the words $w$ of length $4$
whose $P$-valid plane trees with $2$ edges number exactly $C_1 = 1$, for the sequences $P$ that
extend $w$: there are $4m(2m - 1)$ of them. The complementary alphabet, the edge sets of plane trees
and the sets `validTrees A P n` of $P$-valid plane trees are those of
`Domains.Biology.ComputationalBiology.ValidPlaneTrees`. A word `w : Fin 4 → α` is matched with the
sequences `P : ℕ → α` such that `P (i + 1) = w i` for every `i`.

Black, Drellich and Tymoczko give the number of words of length $2n$ with exactly $C_{n-1}$ valid
plane trees as $2m(2m - 1)(2n)$, with no range on $n$ (Corollary 4.5 of the reference below).

## Main results

* `count_words_with_catalan_pred_validTrees_two`: the count $4m(2m - 1)$ above.

## Implementation notes

The plane trees with $2$ edges are the two edge sets $\{(1, 2), (3, 4)\}$ and $\{(1, 4), (2, 3)\}$
(`isPlaneTree_two_iff`, checked over all subsets of the six pairs $(i, j)$ with
$1 \le i < j \le 4$). A sequence $P$ therefore has exactly one valid plane tree when exactly one of
the conditions $p_2 = \bar p_1 \wedge p_4 = \bar p_3$ and $p_4 = \bar p_1 \wedge p_3 = \bar p_2$
holds. Each condition alone fixes two letters of the word from the other two, so $(2m)^2$ words
satisfy it, and both together fix the word from its first letter, so $2m$ words satisfy both; the
count is $2 (2m)^2 - 2 \cdot 2m = 4m(2m - 1)$.

## References

* [F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: Combinatorial models for RNA
  secondary structures with Watson-Crick base pairs* (Corollary 4.5)][black2017validplanetrees]
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.ValidPlaneTrees

variable {α : Type*}

/-- `IsPlaneTree` as a conjunction of bounded statements, which `decide` can evaluate. -/
private theorem isPlaneTree_iff_and {n : ℕ} {S : Finset (ℕ × ℕ)} :
    IsPlaneTree n S ↔ (∀ e ∈ S, 1 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ 2 * n) ∧
      (∀ k ∈ Finset.Icc 1 (2 * n), ∃ e ∈ S, e.1 = k ∨ e.2 = k) ∧
      (∀ e ∈ S, ∀ f ∈ S, (e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2) → e = f) ∧
      (∀ e ∈ S, ∀ f ∈ S, ¬ (e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2)) :=
  ⟨fun h => ⟨h.bounds, h.covers, h.disjoint, h.noncrossing⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

/-- The six pairs `(i, j)` with `1 ≤ i < j ≤ 4`. -/
private def pairsFour : Finset (ℕ × ℕ) := {(1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)}

private theorem subset_pairsFour {S : Finset (ℕ × ℕ)} (hS : IsPlaneTree 2 S) :
    S ⊆ pairsFour := by
  rintro ⟨a, b⟩ he
  obtain ⟨h1, h2, h3⟩ := hS.bounds _ he
  simp only at h1 h2 h3
  have ha : a ≤ 3 := by omega
  interval_cases a <;> interval_cases b <;> simp [pairsFour]

private theorem isPlaneTree_two_iff_of_subset :
    ∀ S ∈ pairsFour.powerset,
      (IsPlaneTree 2 S ↔ S = {(1, 2), (3, 4)} ∨ S = {(1, 4), (2, 3)}) := by
  simp only [isPlaneTree_iff_and]
  decide

/-- The plane trees with two edges: `{(1, 2), (3, 4)}` and `{(1, 4), (2, 3)}`. -/
private theorem isPlaneTree_two_iff {S : Finset (ℕ × ℕ)} :
    IsPlaneTree 2 S ↔ S = {(1, 2), (3, 4)} ∨ S = {(1, 4), (2, 3)} := by
  constructor
  · intro hS
    exact (isPlaneTree_two_iff_of_subset S (Finset.mem_powerset.2 (subset_pairsFour hS))).1 hS
  · rintro (rfl | rfl)
    · exact (isPlaneTree_two_iff_of_subset _ (by decide)).2 (Or.inl rfl)
    · exact (isPlaneTree_two_iff_of_subset _ (by decide)).2 (Or.inr rfl)

private theorem ncard_validTrees_two_eq_one_iff (A : ComplementaryAlphabet α) (P : ℕ → α) :
    (validTrees A P 2).ncard = 1 ↔
      ((P 2 = A.compl (P 1) ∧ P 4 = A.compl (P 3)) ↔
        ¬ (P 4 = A.compl (P 1) ∧ P 3 = A.compl (P 2))) := by
  have hne : ({(1, 2), (3, 4)} : Finset (ℕ × ℕ)) ≠ {(1, 4), (2, 3)} := by decide
  have key : validTrees A P 2 =
      {S | (S = {(1, 2), (3, 4)} ∧ P 2 = A.compl (P 1) ∧ P 4 = A.compl (P 3)) ∨
        (S = {(1, 4), (2, 3)} ∧ P 4 = A.compl (P 1) ∧ P 3 = A.compl (P 2))} := by
    ext S
    simp only [validTrees, IsValid, Set.mem_ofPred_eq, isPlaneTree_two_iff]
    constructor
    · rintro ⟨rfl | rfl, hv⟩
      · exact Or.inl ⟨rfl, hv (1, 2) (by simp), hv (3, 4) (by simp)⟩
      · exact Or.inr ⟨rfl, hv (1, 4) (by simp), hv (2, 3) (by simp)⟩
    · rintro (⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩)
      · refine ⟨Or.inl rfl, ?_⟩
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact h1
        · exact h2
      · refine ⟨Or.inr rfl, ?_⟩
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact h1
        · exact h2
  rw [key]
  by_cases h1 : P 2 = A.compl (P 1) ∧ P 4 = A.compl (P 3) <;>
    by_cases h2 : P 4 = A.compl (P 1) ∧ P 3 = A.compl (P 2)
  · have : {S : Finset (ℕ × ℕ) | (S = {(1, 2), (3, 4)} ∧ P 2 = A.compl (P 1) ∧
        P 4 = A.compl (P 3)) ∨ (S = {(1, 4), (2, 3)} ∧ P 4 = A.compl (P 1) ∧
          P 3 = A.compl (P 2))} = {{(1, 2), (3, 4)}, {(1, 4), (2, 3)}} := by
      ext S
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [this, Set.ncard_pair hne]
    exact ⟨fun h => absurd h (by norm_num), fun h => absurd h2 (h.1 h1)⟩
  · have : {S : Finset (ℕ × ℕ) | (S = {(1, 2), (3, 4)} ∧ P 2 = A.compl (P 1) ∧
        P 4 = A.compl (P 3)) ∨ (S = {(1, 4), (2, 3)} ∧ P 4 = A.compl (P 1) ∧
          P 3 = A.compl (P 2))} = {{(1, 2), (3, 4)}} := by
      ext S
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      tauto
    rw [this, Set.ncard_singleton]
    exact ⟨fun _ => ⟨fun _ => h2, fun _ => h1⟩, fun _ => rfl⟩
  · have : {S : Finset (ℕ × ℕ) | (S = {(1, 2), (3, 4)} ∧ P 2 = A.compl (P 1) ∧
        P 4 = A.compl (P 3)) ∨ (S = {(1, 4), (2, 3)} ∧ P 4 = A.compl (P 1) ∧
          P 3 = A.compl (P 2))} = {{(1, 4), (2, 3)}} := by
      ext S
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      tauto
    rw [this, Set.ncard_singleton]
    exact ⟨fun _ => ⟨fun h => absurd h h1, fun h => absurd h2 h⟩, fun _ => rfl⟩
  · have : {S : Finset (ℕ × ℕ) | (S = {(1, 2), (3, 4)} ∧ P 2 = A.compl (P 1) ∧
        P 4 = A.compl (P 3)) ∨ (S = {(1, 4), (2, 3)} ∧ P 4 = A.compl (P 1) ∧
          P 3 = A.compl (P 2))} = ∅ := by
      ext S
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      tauto
    rw [this, Set.ncard_empty]
    exact ⟨fun h => absurd h (by norm_num), fun h => absurd (h.2 h2) h1⟩

/-- The words of length four with exactly one valid plane tree, described by their letters. -/
private theorem setOf_words_eq (A : ComplementaryAlphabet α) :
    {w : Fin (2 * 2) → α | ∀ P : ℕ → α, (∀ i : Fin (2 * 2), P ((i : ℕ) + 1) = w i) →
        (validTrees A P 2).ncard = catalan (2 - 1)} =
      {w : Fin 4 → α | (w 1 = A.compl (w 0) ∧ w 3 = A.compl (w 2)) ↔
        ¬ (w 3 = A.compl (w 0) ∧ w 2 = A.compl (w 1))} := by
  have hletters : ∀ (w : Fin 4 → α) (P : ℕ → α), (∀ i : Fin 4, P ((i : ℕ) + 1) = w i) →
      P 1 = w 0 ∧ P 2 = w 1 ∧ P 3 = w 2 ∧ P 4 = w 3 :=
    fun w P hP => ⟨hP 0, hP 1, hP 2, hP 3⟩
  ext w
  simp only [Set.mem_ofPred_eq, show catalan (2 - 1) = 1 from catalan_one]
  constructor
  · intro h
    let P : ℕ → α := fun k => w ⟨(k - 1) % 4, Nat.mod_lt _ (by norm_num)⟩
    have hP : ∀ i : Fin 4, P ((i : ℕ) + 1) = w i := by
      intro i
      simp only [P, Nat.add_sub_cancel, Nat.mod_eq_of_lt i.isLt]
    obtain ⟨h1, h2, h3, h4⟩ := hletters w P hP
    have := (ncard_validTrees_two_eq_one_iff A P).1 (h P hP)
    rwa [h1, h2, h3, h4] at this
  · intro h P hP
    obtain ⟨h1, h2, h3, h4⟩ := hletters w P hP
    rw [ncard_validTrees_two_eq_one_iff, h1, h2, h3, h4]
    exact h

/-- The words `w` with `w 1 = w̄ 0` and `w 3 = w̄ 2` are given by `w 0` and `w 2`. -/
private def equivFirst (A : ComplementaryAlphabet α) :
    {w : Fin 4 → α // w 1 = A.compl (w 0) ∧ w 3 = A.compl (w 2)} ≃ α × α where
  toFun w := (w.1 0, w.1 2)
  invFun p := ⟨![p.1, A.compl p.1, p.2, A.compl p.2], rfl, rfl⟩
  left_inv w := by
    obtain ⟨w, h1, h3⟩ := w
    ext i
    fin_cases i <;> simp [h1, h3]
  right_inv p := rfl

/-- The words `w` with `w 3 = w̄ 0` and `w 2 = w̄ 1` are given by `w 0` and `w 1`. -/
private def equivSecond (A : ComplementaryAlphabet α) :
    {w : Fin 4 → α // w 3 = A.compl (w 0) ∧ w 2 = A.compl (w 1)} ≃ α × α where
  toFun w := (w.1 0, w.1 1)
  invFun p := ⟨![p.1, p.2, A.compl p.2, A.compl p.1], rfl, rfl⟩
  left_inv w := by
    obtain ⟨w, h3, h2⟩ := w
    ext i
    fin_cases i <;> simp [h2, h3]
  right_inv p := rfl

/-- The words satisfying both conditions are given by their first letter. -/
private def equivBoth (A : ComplementaryAlphabet α) :
    {w : Fin 4 → α // (w 1 = A.compl (w 0) ∧ w 3 = A.compl (w 2)) ∧
      (w 3 = A.compl (w 0) ∧ w 2 = A.compl (w 1))} ≃ α where
  toFun w := w.1 0
  invFun a := ⟨![a, A.compl a, a, A.compl a], ⟨rfl, rfl⟩, rfl, (A.compl_compl a).symm⟩
  left_inv w := by
    obtain ⟨w, ⟨h1, h3⟩, h3', h2⟩ := w
    have h2' : w 2 = w 0 := by rw [h2, h1, A.compl_compl]
    ext i
    fin_cases i <;> simp [h1, h2', h3']
  right_inv a := rfl

/-- **Words of length four with exactly one valid plane tree.** Let $\alpha$ be a finite set of
$2m$ letters with a complementary alphabet $\mathcal A$ on it, that is, an involution
$B \mapsto \bar B$ of $\alpha$ without fixed points. For a sequence $P : \mathbb N \to \alpha$ with
letters $p_k = P(k)$, let $\mathcal V(P)$ be the set of $P$-valid plane trees with $2$ edges
(`validTrees A P 2`): the noncrossing perfect matchings of $\{1, 2, 3, 4\}$, as sets of pairs
$(i, j)$ with $i < j$, in which every pair has $p_j = \bar p_i$. A word of length $4$ is a map $w$
from $\{0, 1, 2, 3\}$ to $\alpha$, and $P$ extends $w$ when $p_{i+1} = w_i$ for $0 \le i < 4$. Then
the number of words $w$ of length $4$ such that $|\mathcal V(P)| = C_1$ for every $P$ extending $w$,
where $C_1 = 1$ is the Catalan number of index $1$, is $4m(2m - 1)$.

Source: derived here. -/
theorem count_words_with_catalan_pred_validTrees_two [Finite α] (A : ComplementaryAlphabet α)
    {m : ℕ} (hα : Nat.card α = 2 * m) :
    {w : Fin (2 * 2) → α | ∀ P : ℕ → α, (∀ i : Fin (2 * 2), P ((i : ℕ) + 1) = w i) →
        (validTrees A P 2).ncard = catalan (2 - 1)}.ncard = 4 * m * (2 * m - 1) := by
  rw [setOf_words_eq]
  set s : Set (Fin 4 → α) := {w | w 1 = A.compl (w 0) ∧ w 3 = A.compl (w 2)} with hs_def
  set t : Set (Fin 4 → α) := {w | w 3 = A.compl (w 0) ∧ w 2 = A.compl (w 1)} with ht_def
  have hxor : {w : Fin 4 → α | (w 1 = A.compl (w 0) ∧ w 3 = A.compl (w 2)) ↔
      ¬ (w 3 = A.compl (w 0) ∧ w 2 = A.compl (w 1))} = (s ∪ t) \ (s ∩ t) := by
    ext w
    simp only [hs_def, ht_def, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff]
    tauto
  have hs : s.ncard = 2 * m * (2 * m) := by
    rw [← Nat.card_coe_set_eq, hs_def, Set.coe_ofPred, Nat.card_congr (equivFirst A),
      Nat.card_prod, hα]
  have ht : t.ncard = 2 * m * (2 * m) := by
    rw [← Nat.card_coe_set_eq, ht_def, Set.coe_ofPred, Nat.card_congr (equivSecond A),
      Nat.card_prod, hα]
  have hst : (s ∩ t).ncard = 2 * m := by
    rw [← Nat.card_coe_set_eq, hs_def, ht_def, ← Set.ofPred_and, Set.coe_ofPred,
      Nat.card_congr (equivBoth A), hα]
  have hunion := Set.ncard_union_add_ncard_inter s t
  have hsdiff := Set.ncard_sdiff_add_ncard_of_subset (s := s ∩ t) (t := s ∪ t)
    (fun _ hx => Or.inl hx.1)
  have harith : 4 * m * (2 * m - 1) + 2 * m + 2 * m = 2 * m * (2 * m) + 2 * m * (2 * m) := by
    rcases m with _ | k
    · simp
    · rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
      ring
  rw [hxor]
  omega

end Domains.Biology.ComputationalBiology.ValidPlaneTrees
