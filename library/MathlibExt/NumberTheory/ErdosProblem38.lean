/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/38.lean` (Formal Conjectures), for the conjecture statement.
Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/
module

public import MathlibExt.NumberTheory.ErdosProblem38.Main
public import MathlibExt.Combinatorics.Additive.Basis
public import Mathlib.Combinatorics.Schnirelmann

/-!
# Erdős Problem 38

There is a set `B ⊆ ℕ` that is not a weak additive basis (of any order) such that, for every
`A ⊆ ℕ` and `N`, some `b ∈ B` makes the union of `A` and its translate `A + b` have at least
`(α + f α) * N` elements in `{1, …, N}`, where `α` is the Schnirelmann density of `A`. The count
need not exceed that of `A` itself on the interval. `conjecture_holds` derives the registered
statement from `ErdosProblem38.constructB` and `ErdosProblem38.density_increment`
(formalisation by Matteo Del Vecchio and Aristotle (Harmonic) of the solution referenced at
erdosproblems.com/38). The registered Lean statement uses `¬ B.IsWeakAddBasis`, whereas the source
asks for "not an asymptotic basis". Neither condition implies the other (the odd naturals are a weak
basis of order two, since `0` is the empty sum, but every exact `h`-fold sum has a fixed parity; all
naturals except `1` form an asymptotic basis of order one but cannot represent `1`). The same sparse
witness satisfies both negations: `constructB_not_basis` and
`not_weak_of_sparse (constructB_sparse d)`.
-/

@[expose] public section

open Set MathlibExt.NumberTheory.ErdosProblem38
open scoped Pointwise

namespace MathlibExt.NumberTheory.ErdosProblem38Wanted

open Classical in
/-- A set `B` that is not a weak additive basis and a function `f`, positive on `(0, 1)`, such that
for every `A` and `N` some `b ∈ B` gives `(A ∪ (A + b)) ∩ (0, N]` at least `(α + f α) * N`
elements, with `α` the Schnirelmann density of `A`.

Erdős Problem 38 (teorth/erdosproblems, data/problems.yaml at commit
bfc2381fd7300aad307d8899f26c81c616edbec8, as read on 8 December 2026: informal status "proved",
formal status "Lean"). -/
def conjecture : Prop :=
  ∃ B : Set ℕ, ¬ B.IsWeakAddBasis ∧ ∃ f : ℝ → ℝ, (∀ α, 0 < α → α < 1 → f α > 0) ∧
    ∀ (A : Set ℕ) (N : ℕ),
      let α := schnirelmannDensity A
      ∃ b ∈ B, (Ioc 0 N ∩ (A ∪ (A + {b}))).ncard ≥ (α + f α) * N

lemma hSumset_eq_nsmul (m : ℕ) (B : Set ℕ) : hSumset m B = m • B := by
  induction m with
  | zero => simp only [hSumset, zero_nsmul]; exact Set.singleton_zero
  | succ m ih => rw [hSumset, ih, succ_nsmul]

lemma nsmul_subset_succ {S : Set ℕ} (h0 : 0 ∈ S) (m : ℕ) : m • S ⊆ (m + 1) • S := by
  intro x hx
  rw [succ_nsmul]
  exact ⟨x, hx, 0, h0, by simp⟩

lemma nsmul_subset_of_le {S : Set ℕ} (h0 : 0 ∈ S) {m n : ℕ} (h : m ≤ n) :
    m • S ⊆ n • S := by
  induction n, h using Nat.le_induction with
  | base => exact subset_rfl
  | succ n _ ih => exact ih.trans (nsmul_subset_succ h0 n)

lemma nsmul_subset_mono {S T : Set ℕ} (h : S ⊆ T) (m : ℕ) : m • S ⊆ m • T := by
  induction m with
  | zero => simp
  | succ m ih =>
    intro x hx
    rw [succ_nsmul] at hx ⊢
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    exact ⟨y, ih hy, z, h hz, rfl⟩

lemma countIn_insert_zero (B : Set ℕ) (N : ℕ) : countIn (insert 0 B) N = countIn B N := by
  unfold countIn
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_Ioc, mem_insert_iff]
  constructor
  · rintro ⟨hx, h | h⟩
    · omega
    · exact ⟨hx, h⟩
  · rintro ⟨hx, h⟩
    exact ⟨hx, Or.inr h⟩

lemma not_weak_of_sparse {B : Set ℕ}
    (hsparse : ∀ h : ℕ, Filter.Tendsto (fun N => (countIn B N : ℝ) ^ h / N)
      Filter.atTop (nhds 0)) : ¬ B.IsWeakAddBasis := by
  rintro ⟨n, hn⟩
  have h0 : (0 : ℕ) ∈ insert 0 B := mem_insert _ _
  refine not_basis_of_sparse (B := insert 0 B) ?_ ⟨n, Filter.Eventually.of_forall fun a => ?_⟩
  · intro h
    simpa [countIn_insert_zero] using hsparse h
  · obtain ⟨m, hm, ha⟩ := hn a
    rw [hSumset_eq_nsmul]
    exact nsmul_subset_of_le h0 hm (nsmul_subset_mono (subset_insert 0 B) m ha)

lemma ncard_eq_unionTranslateCount (A : Set ℕ) (b N : ℕ) :
    (Ioc 0 N ∩ (A ∪ (A + {b}))).ncard = unionTranslateCount A b N := by
  unfold unionTranslateCount countIn translateSet
  rw [Set.add_singleton, ← Set.ncard_coe_finset]
  congr 1
  ext x
  simp only [Finset.coe_filter, Finset.mem_Ioc, mem_inter_iff, mem_Ioc, mem_ofPred_eq]

lemma one_mem_constructB (d : ShiftApproxData) : 1 ∈ constructB d := by
  simp [constructB]

open Classical in
/-- **Erdős Problem 38, as a statement.** There is a set `B` of natural numbers that is not a weak
additive basis, and a function `f`, positive on `(0, 1)`, such that for every set `A` of
Schnirelmann density `α` and every `N`, some `b ∈ B` gives
`|(A ∪ (A + b)) ∩ [1, N]| ≥ (α + f(α)) N`.

erdosproblems.com/38 (read on 8 December 2026 from a cached copy of erdosproblems.com/latex/38 dated
28 November 2026) states: "A positive solution was given by GPT 5.5 Pro (prompted by gebyjaff) in
the comments". The formalisation here is by Matteo Del Vecchio and Aristotle (Harmonic), credited as
provenance only.

Erdős Problem 38 (teorth/erdosproblems, data/problems.yaml at commit
bfc2381fd7300aad307d8899f26c81c616edbec8, as read on 8 December 2026: informal status "proved",
formal status "Lean"). -/
public theorem conjecture_holds : conjecture := by
  unfold conjecture
  obtain ⟨d⟩ := shift_approx_exists
  refine ⟨constructB d, not_weak_of_sparse (constructB_sparse d),
    fun α => if 0 < α ∧ α < 1 then erdos_f α else 0, ?_, ?_⟩
  · intro α h0 h1
    simp only [h0, h1, and_self, ite_true]
    exact erdos_f_pos h0 h1
  · intro A N α
    by_cases hin : 0 < α ∧ α < 1
    · rcases Nat.eq_zero_or_pos N with rfl | hN
      · refine ⟨1, one_mem_constructB d, ?_⟩
        simp
      · obtain ⟨b, hb, h⟩ := density_increment d A N hN hin.1 hin.2
        refine ⟨b, hb, ?_⟩
        rw [ncard_eq_unionTranslateCount]
        have e : (fun α : ℝ => if 0 < α ∧ α < 1 then erdos_f α else 0) α = erdos_f α := by
          simp [hin]
        rw [e]
        exact h
    · refine ⟨1, one_mem_constructB d, ?_⟩
      rw [ncard_eq_unionTranslateCount]
      have e : (fun α : ℝ => if 0 < α ∧ α < 1 then erdos_f α else 0) α = 0 := by
        simp [hin]
      rw [e, add_zero]
      have hα0 : 0 ≤ α := schnirelmannDensity_nonneg
      have hα1 : α ≤ 1 := schnirelmannDensity_le_one
      by_cases h : α = 1
      · have hA : ({0}ᶜ : Set ℕ) ⊆ A := schnirelmannDensity_eq_one_iff.1 h
        have hc : countIn A N = N := by
          unfold countIn
          have : (Finset.Ioc 0 N).filter (fun a => a ∈ A) = Finset.Ioc 0 N := by
            apply Finset.filter_true_of_mem
            intro a ha
            exact hA (by simp; have := (Finset.mem_Ioc.1 ha).1; omega)
          rw [this]; simp
        rw [h, one_mul]
        exact_mod_cast hc ▸ unionTranslateCount_ge_countIn A 1 N
      · have : α = 0 := by
          rcases not_and_or.1 hin with h' | h'
          · linarith
          · exact absurd (lt_of_le_of_ne hα1 h) h'
        rw [this]; simp

end MathlibExt.NumberTheory.ErdosProblem38Wanted
