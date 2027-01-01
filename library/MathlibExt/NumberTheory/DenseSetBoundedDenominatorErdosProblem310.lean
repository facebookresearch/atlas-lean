/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic
import MathlibExt.NumberTheory.UpperDensityUnitSumErdosProblem298

/-!
# Unit sums with bounded denominators in dense sets (Erdős Problem 310)

Erdős Problem 310: let `α > 0` and `N ≥ 1`. Is it true that every `A ⊆ {1, …, N}` with `|A| ≥ α N`
has `S ⊆ A` with `∑_{n ∈ S} 1/n = a/b`, `a ≤ b = O_α(1)`?

The answer is deduced here from the theorem that a set of positive integers of positive upper
density has a finite subset whose reciprocals sum to `1` (Erdős Problem 298). If the claim failed
for `α`, there would be a bad set for every bound `B`. Take bad sets `X₀, X₁, …`, where the bound
for `X_k` is `M_k!` and `M_k` bounds all elements of the earlier sets. Their union has upper
density at least `α`, so it has a finite subset with reciprocal sum `1`. Let `X_k` be the last set
that this subset meets. The part outside `X_k` has reciprocal sum `c / M_k!`, so the part inside
`X_k` has reciprocal sum `(M_k! - c) / M_k!`, which contradicts the choice of `X_k`. The argument
gives no explicit bound for `B`.
-/

namespace MathlibExt.NumberTheory.DenseSetBoundedDenominatorErdosProblem310Wanted

@[expose] public section

/-!
Source: T. F. Bloom, Erdős Problems, Problem #310, https://www.erdosproblems.com/310 (status PROVED
(LEAN)); P. Erdős and R. L. Graham, Old and new problems and results in combinatorial number theory
(1980). UnsolvedMath record UM-30006821 (`EP-310`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`S = ∅` would give `0 = 0/1`, so the sum is required to be positive (`0 < a`). `O_α(1)` is a bound
`B(α)` independent of `N`. Compared with the formal-conjectures statement `ErdosProblems/310.lean`
(identical statement; no code imported).
-/

/-- Erdős Problem 310: for every `α > 0` there is `B` such that for all `N ≥ 1`, every
`A ⊆ {1, …, N}` with `|A| ≥ α N` has `S ⊆ A` with `∑_{n ∈ S} 1/n = a/b`, `0 < a ≤ b ≤ B`. -/
def denseSetBoundedDenominatorSum : Prop :=
  ∀ α : ℝ, 0 < α → ∃ B : ℕ, ∀ N : ℕ, 1 ≤ N → ∀ A ⊆ Finset.Icc 1 N, α * N ≤ A.card →
    ∃ S ⊆ A, ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ B ∧ ∑ n ∈ S, (1 : ℚ) / n = a / b

end

/-- No nonempty reciprocal sum over a subset of `A` is a fraction `a / b` with
`0 < a ≤ b ≤ B`. -/
private def Bad (B : ℕ) (A : Finset ℕ) : Prop :=
  ∀ S ⊆ A, ∀ a b : ℕ, 0 < a → a ≤ b → b ≤ B → ∑ n ∈ S, (1 : ℚ) / n ≠ a / b

/-- A positive element of a bad set for the bound `B` exceeds `B`. -/
private lemma Bad.lt_of_mem {B n : ℕ} {A : Finset ℕ} (hA : Bad B A) (hn : n ∈ A)
    (hn0 : 0 < n) : B < n := by
  by_contra hle
  exact hA {n} (by simpa using hn) 1 n one_pos hn0 (not_lt.mp hle) (by simp)

/-- A sum of reciprocals of positive integers up to `M` has denominator dividing `M!`. -/
private lemma sum_one_div_eq_div_factorial (M : ℕ) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 0 < n ∧ n ≤ M) :
    ∑ n ∈ S, (1 : ℚ) / n = ((∑ n ∈ S, M.factorial / n : ℕ) : ℚ) / (M.factorial : ℚ) := by
  rw [Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨h0, hM⟩ := hS n hn
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast h0.ne'
  have hf : (M.factorial : ℚ) ≠ 0 := by exact_mod_cast M.factorial_ne_zero
  rw [Nat.cast_div (Nat.dvd_factorial h0 hM) hn']
  field_simp

/-- A finite set whose elements above `M` all lie in a bad set for the bound `M!`, with at least
one such element, does not have reciprocal sum `1`. -/
private lemma sum_ne_one_of_bad {M : ℕ} {X S : Finset ℕ} (hX : Bad M.factorial X)
    (h0 : ∀ n ∈ S, 0 < n) (hS : ∀ n ∈ S, M < n → n ∈ X) (hne : ∃ m ∈ S, M < m) :
    ∑ n ∈ S, (1 : ℚ) / n ≠ 1 := by
  intro hsum
  obtain ⟨m, hmS, hm⟩ := hne
  set c := ∑ n ∈ S.filter (fun n => ¬ M < n), M.factorial / n with hc
  have hlow : ∑ n ∈ S.filter (fun n => ¬ M < n), (1 : ℚ) / n = (c : ℚ) / (M.factorial : ℚ) :=
    sum_one_div_eq_div_factorial M _ fun n hn => by
      rw [Finset.mem_filter] at hn
      exact ⟨h0 n hn.1, not_lt.mp hn.2⟩
  have hf : (0 : ℚ) < M.factorial := by exact_mod_cast M.factorial_pos
  have hpos : 0 < ∑ n ∈ S.filter (fun n => M < n), (1 : ℚ) / n := by
    refine Finset.sum_pos (fun n hn => ?_) ⟨m, Finset.mem_filter.mpr ⟨hmS, hm⟩⟩
    have : (0 : ℚ) < n := by exact_mod_cast h0 n (Finset.mem_filter.mp hn).1
    positivity
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun n => M < n) fun n => (1 : ℚ) / n
  rw [hsum, hlow] at hsplit
  have hlt : c < M.factorial := by
    have h : (c : ℚ) / (M.factorial : ℚ) < 1 := by linarith
    rw [div_lt_one hf] at h
    exact_mod_cast h
  refine hX (S.filter fun n => M < n) (fun n hn => ?_) (M.factorial - c) M.factorial
    (by omega) (by omega) le_rfl ?_
  · rw [Finset.mem_filter] at hn
    exact hS n hn.1 hn.2
  · rw [Nat.cast_sub hlt.le, sub_div, div_self hf.ne']
    linarith

/-- Bad sets of density at least `α` cannot exist for every bound `B`. -/
private lemma false_of_bad (α : ℝ) (hα : 0 < α) (N : ℕ → ℕ) (A : ℕ → Finset ℕ)
    (hN : ∀ B, 1 ≤ N B) (hAN : ∀ B, A B ⊆ Finset.Icc 1 (N B))
    (hcard : ∀ B, α * N B ≤ (A B).card) (hbad : ∀ B, Bad B (A B)) : False := by
  -- `M k` bounds the first `k` blocks and `X k` is the next one.
  obtain ⟨M, hMsucc⟩ : ∃ M : ℕ → ℕ, ∀ k, M (k + 1) = N (M k).factorial :=
    ⟨fun k => Nat.rec 0 (fun _ m => N m.factorial) k, fun _ => rfl⟩
  let X : ℕ → Finset ℕ := fun k => A (M k).factorial
  have hXle : ∀ k, ∀ n ∈ X k, 0 < n ∧ n ≤ M (k + 1) := fun k n hn => by
    rw [hMsucc]
    exact Finset.mem_Icc.mp (hAN _ hn)
  have hXgt : ∀ k, ∀ n ∈ X k, M k < n := fun k n hn =>
    (Nat.self_le_factorial _).trans_lt ((hbad _).lt_of_mem hn (hXle k n hn).1)
  have hXne : ∀ k, (X k).Nonempty := by
    intro k
    rw [← Finset.card_pos]
    have h1 : (0 : ℝ) < N (M k).factorial := by exact_mod_cast hN _
    have h2 : (0 : ℝ) < (X k).card := (mul_pos hα h1).trans_le (hcard _)
    exact_mod_cast h2
  have hMmono : StrictMono M := strictMono_nat_of_lt_succ fun k => by
    obtain ⟨n, hn⟩ := hXne k
    exact (hXgt k n hn).trans_le (hXle k n hn).2
  let U : Set ℕ := {n | ∃ k, n ∈ X k}
  have hU0 : 0 ∉ U := fun ⟨k, hk⟩ => (hXle k 0 hk).1.false
  have hdens : ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ K : ℕ in Filter.atTop, δ * K ≤ (U ∩ Set.Icc 1 K).ncard := by
    refine ⟨α, hα, Filter.frequently_atTop.mpr fun K => ⟨M (K + 1), ?_, ?_⟩⟩
    · exact (Nat.le_succ K).trans (hMmono.id_le (K + 1))
    · rw [hMsucc]
      refine (hcard (M K).factorial).trans ?_
      rw [← hMsucc]
      have hsub : ((X K : Finset ℕ) : Set ℕ) ⊆ U ∩ Set.Icc 1 (M (K + 1)) := fun n hn =>
        ⟨⟨K, hn⟩, hXle K n hn⟩
      have h := Set.ncard_le_ncard hsub ((Set.finite_Icc _ _).inter_of_right _)
      rw [Set.ncard_coe_finset] at h
      exact_mod_cast h
  obtain ⟨S, hSU, hsum⟩ :=
    UpperDensityUnitSumErdosProblem298Wanted.positiveUpperDensityHasUnitSum_holds U hU0 hdens
  have hSne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hsum
  obtain ⟨k, hk⟩ := hSU (S.max'_mem hSne)
  refine sum_ne_one_of_bad (hbad (M k).factorial) (fun n hn => ?_) (fun n hn hlt => ?_)
    ⟨_, S.max'_mem hSne, hXgt k _ hk⟩ hsum
  · obtain ⟨j, hj⟩ := hSU hn
    exact (hXle j n hj).1
  · obtain ⟨j, hj⟩ := hSU hn
    have h1 : M k < M (j + 1) := hlt.trans_le (hXle j n hj).2
    have h2 : M j < M (k + 1) :=
      ((hXgt j n hj).trans_le (S.le_max' n hn)).trans_le (hXle k _ hk).2
    have h3 := hMmono.lt_iff_lt.mp h1
    have h4 := hMmono.lt_iff_lt.mp h2
    obtain rfl : j = k := by omega
    exact hj

/--
Resolved true: Liu and Sawhney observed that Bloom's density theorem implies the claim and proved it
with `b ≤ exp(O(1/α))`. erdosproblems.com/310 lists the problem as proved. Source: T. F. Bloom,
Erdős Problems, Problem #310, https://www.erdosproblems.com/310 (status PROVED (LEAN)); P. Erdős and
R. L. Graham, Old and new problems and results in combinatorial number theory (1980); resolution: Y.
P. Liu and M. Sawhney, On further questions regarding unit fractions, arXiv:2404.07113 (2024); T. F.
Bloom, On a density conjecture about unit fractions, arXiv:2112.03726 (2021); formalized in Lean 3
by T. F. Bloom and B. Mehta (github.com/b-mehta/unit-fractions), Proposition 1.4 and the remark
after it (a direct application of Proposition 1 of [Bl21] gives b = O_α(1)); erdosproblems.com/310:
Liu and Sawhney observed that the main result of Bloom [Bl21] implies a positive answer, and proved
b ≤ exp(O(1/α)) for (log N)^{-1/7+o(1)} ≤ α ≤ 1/2, https://www.erdosproblems.com/310.
-/
public theorem denseSetBoundedDenominatorSum_holds : denseSetBoundedDenominatorSum := by
  intro α hα
  by_contra! h
  choose N hN A hAN hcard hbad using h
  exact false_of_bad α hα N A hN hAN hcard hbad

end MathlibExt.NumberTheory.DenseSetBoundedDenominatorErdosProblem310Wanted
