/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import MathlibExt.LinearAlgebra.Matrix.SpecialLinearGroupTrace
public import MathlibExt.NumberTheory.GeneralizedMarkovCharacteristic
public import MathlibExt.NumberTheory.GeneralizedMarkovCongruence
public import MathlibExt.NumberTheory.GeneralizedMarkovDiscriminant
public import MathlibExt.NumberTheory.GeneralizedMarkovModuloFour
public import MathlibExt.NumberTheory.GeneralizedMarkovEquation
public import MathlibExt.NumberTheory.GeneralizedMarkovEvenParameter
public import MathlibExt.NumberTheory.GeneralizedMarkovTwoSquares
public import MathlibExt.NumberTheory.GeneralizedMarkovVietaEq
public import MathlibExt.NumberTheory.GeneralizedSecondMarkovVieta
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessMulEMul
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessPairwiseCoprime
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessExistsUniqueMemGenCohnTree
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessStep
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessVieta
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessParent
public import MathlibExt.NumberTheory.GeneralizedMarkovPrimePowerDiscriminant
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessHasUniqueMaxGenMarkovTripleOfCongruenceCountLeTwo
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessMarkovHasUniqueMaxTripleOddPrimePow
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessMarkovHasUniqueMaxTripleOfCongruenceCountLeTwo
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessGenCohnLabelInjectiveIndexStrictMono
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessGenCohnTreeNegSndEq
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessGenCohnTripleReachable
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessHasUniqueMaxGenMarkovTripleOddPrimePow
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessCardMaxGenMarkovTriplesLe
public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessHasUniqueMaxGenMarkovTripleIffExistsUniqueLabel

import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.GeneralizedMarkovTreeComputation

/-!
# Maximal triple uniqueness and label injectivity

`genMarkovUniqueness_iff_label_injective` identifies uniqueness of maximal
generalized Markov triples with injectivity of the fraction labeling on `[0, 1]`.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

private theorem genMarkovNumber_of_label {k m : ℕ} {q : ℕ × ℕ}
    (h : IsGenMarkovLabel k q m) : IsGenMarkovNumber k m := by
  obtain ⟨w, h | h | h⟩ := h
  · obtain ⟨ha, hb, hc, he⟩ := (genMarkovTree_isGenMarkovTriple_and_once k).1 w
    rw [← h.2]
    exact ⟨_, _, hb, ha, hc, by linear_combination he⟩
  · rw [← h.2]
    exact ⟨_, _, (genMarkovTree_isGenMarkovTriple_and_once k).1 w⟩
  · obtain ⟨ha, hb, hc, he⟩ := (genMarkovTree_isGenMarkovTriple_and_once k).1 w
    rw [← h.2]
    exact ⟨_, _, ha, hc, hb, by linear_combination he⟩

private theorem tree_entry_eq_one_or_middle (k b : ℕ) (w : List Bool) :
    (genMarkovTree k w).1 = b ∨ (genMarkovTree k w).2.1 = b ∨ (genMarkovTree k w).2.2 = b →
      b = 1 ∨ ∃ v, (genMarkovTree k v).2.1 = b := by
  induction w using List.reverseRecOn with
  | nil =>
    intro h
    rw [genMarkovTree_nil] at h
    rcases h with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr ⟨[], by rwa [genMarkovTree_nil]⟩
    · exact Or.inl h.symm
  | append_singleton w d ih =>
    rintro (h | h | h)
    · rw [genMarkovTree_append_singleton] at h
      cases d
      · exact ih (Or.inl h)
      · exact Or.inr ⟨w, h⟩
    · exact Or.inr ⟨w ++ [d], h⟩
    · rw [genMarkovTree_append_singleton] at h
      cases d
      · exact Or.inr ⟨w, h⟩
      · exact ih (Or.inr (Or.inr h))

private theorem genMarkovNumber_eq_one_or_middle {k b : ℕ} (hb : IsGenMarkovNumber k b) :
    b = 1 ∨ ∃ w, (genMarkovTree k w).2.1 = b := by
  obtain ⟨a, c, ht⟩ := hb
  obtain ⟨hab, hbc, hac⟩ := ht.pairwise_coprime
  by_cases hb1 : b = 1
  · exact Or.inl hb1
  have hab' : a ≠ b := by
    intro h
    rw [h, Nat.coprime_self] at hab
    exact hb1 hab
  have hbc' : b ≠ c := by
    intro h
    rw [← h, Nat.coprime_self] at hbc
    exact hb1 hbc
  have hac' (h : a = c) : c = 1 := by
    rwa [h, Nat.coprime_self] at hac
  have hmax : (a < b ∧ c < b) ∨ (b < a ∧ c < a) ∨ (a < c ∧ b < c) := by
    by_cases h : a = c
    · have := hac' h
      have := ht.2.1
      omega
    · omega
  rcases hmax with ⟨hablt, hcblt⟩ | ⟨hbalt, hcalt⟩ | ⟨haclt, hbclt⟩
  · obtain ⟨w, hw, _⟩ :=
      (genMarkovTree_isGenMarkovTriple_and_once k).2 a b c ht hablt hcblt
    exact Or.inr ⟨w, by rw [hw]⟩
  · have hperm : IsGenMarkovTriple k b a c :=
      ⟨ht.2.1, ht.1, ht.2.2.1, by linear_combination ht.2.2.2⟩
    obtain ⟨w, hw, _⟩ :=
      (genMarkovTree_isGenMarkovTriple_and_once k).2 b a c hperm hbalt hcalt
    exact tree_entry_eq_one_or_middle k b w (Or.inl (by rw [hw]))
  · have hperm : IsGenMarkovTriple k a c b :=
      ⟨ht.1, ht.2.2.1, ht.2.1, by linear_combination ht.2.2.2⟩
    obtain ⟨w, hw, _⟩ :=
      (genMarkovTree_isGenMarkovTriple_and_once k).2 a c b hperm haclt hbclt
    exact tree_entry_eq_one_or_middle k b w (Or.inr (Or.inr (by rw [hw])))

private theorem genMarkovTree_reflect (k : ℕ) (w : List Bool) :
    genMarkovTree k (w.map Bool.not) =
      ((genMarkovTree k w).2.2, (genMarkovTree k w).2.1, (genMarkovTree k w).1) := by
  induction w using List.reverseRecOn with
  | nil => simp only [List.map_nil, genMarkovTree_nil]
  | append_singleton w d ih =>
    rw [List.map_append, List.map_singleton, genMarkovTree_append_singleton,
      genMarkovTree_append_singleton, ih]
    generalize genMarkovTree k w = t
    obtain ⟨a, b, c⟩ := t
    cases d
    · simp only [Bool.not_false, genMarkovVieta_true, genMarkovVieta_false]
      ac_rfl
    · simp only [Bool.not_true, genMarkovVieta_false, genMarkovVieta_true]
      ac_rfl

private theorem fareyTree_reflect (w : List Bool) :
    fareyTree (w.map Bool.not) =
      ((fareyTree w).2.2.swap, (fareyTree w).2.1.swap, (fareyTree w).1.swap) := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w d ih =>
    rw [List.map_append, List.map_singleton, fareyTree_append_singleton,
      fareyTree_append_singleton, ih]
    generalize fareyTree w = t
    obtain ⟨x, y, z⟩ := t
    cases d
    · simp only [Bool.not_false, fareyTreeStep_true, fareyTreeStep_false, Prod.swap]
      ac_rfl
    · simp only [Bool.not_true, fareyTreeStep_false, fareyTreeStep_true, Prod.swap]
      ac_rfl

private theorem exists_label_of_genMarkovNumber {k b : ℕ} (hb : IsGenMarkovNumber k b) :
    ∃ q : ℕ × ℕ, q.1 ≤ q.2 ∧ IsGenMarkovLabel k q b := by
  obtain rfl | ⟨w, hw⟩ := genMarkovNumber_eq_one_or_middle hb
  · exact ⟨(0, 1), Nat.zero_le _, [], Or.inl ⟨by rw [fareyTree_nil], by rw [genMarkovTree_nil]⟩⟩
  · rcases le_total (fareyTree w).2.1.1 (fareyTree w).2.1.2 with hle | hle
    · exact ⟨_, hle, w, Or.inr (Or.inl ⟨rfl, hw⟩)⟩
    · refine ⟨(fareyTree w).2.1.swap, hle, w.map Bool.not, Or.inr (Or.inl ⟨?_, ?_⟩)⟩
      · rw [fareyTree_reflect]
      · rw [genMarkovTree_reflect]
        exact hw

end Helpers

/-- **Uniqueness of maximal triples and injectivity of the fraction labeling.** For every
natural number $k$, the following are equivalent: every $k$-generalized Markov number is the
maximum of a unique $k$-generalized Markov triple up to order (Conjecture 1.8 for $k$); and the
fraction labeling of $k$-generalized Markov numbers is injective on $[0, 1]$, that is, whenever
$(n, d)$ and $(n', d')$ are pairs of natural numbers with $n \le d$ and $n' \le d'$ and a number
$m$ is a label of both $n/d$ and $n'/d'$, then $(n, d) = (n', d')$.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Corollary 4.2. -/
public theorem genMarkovUniqueness_iff_label_injective (k : ℕ) :
    (∀ b, IsGenMarkovNumber k b → HasUniqueMaxGenMarkovTriple k b) ↔
      ∀ q q' m, q.1 ≤ q.2 → q'.1 ≤ q'.2 → IsGenMarkovLabel k q m → IsGenMarkovLabel k q' m →
        q = q'
    := by
  constructor
  · intro hunique q q' m hle hle' hlabel hlabel'
    have hm := genMarkovNumber_of_label hlabel
    obtain ⟨p, _, hp⟩ := (hasUniqueMaxGenMarkovTriple_iff_existsUnique_label hm).mp (hunique m hm)
    exact (hp q ⟨hle, hlabel⟩).trans (hp q' ⟨hle', hlabel'⟩).symm
  · intro hinjective b hb
    obtain ⟨q, hle, hlabel⟩ := exists_label_of_genMarkovNumber hb
    apply (hasUniqueMaxGenMarkovTriple_iff_existsUnique_label hb).mpr
    exact ⟨q, ⟨hle, hlabel⟩, fun q' hq' => hinjective q' q b hq'.1 hle hq'.2 hlabel⟩

end

end MetaMathlibExt
