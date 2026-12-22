/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1026.lean` (google-deepmind/formal-conjectures, commit
d84b4526a3216805f21a76456e93d47badb13a00):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Monotone.Basic
import MathlibExt.Combinatorics.Order.FinitePosets

/-!
# The lower bound for Erdős Problem 1026

* `MathlibExt.Combinatorics.ErdosProblem1026Wanted.lowerBoundSqrtTwo_holds`
-/

@[expose] public section

open Filter

namespace MathlibExt.Combinatorics.ErdosProblem1026Wanted

/-- The set of sums over the monotonic subsequences of the sequence `x`. -/
def monotonicSubsequenceSums {n : ℕ} (x : Fin n → ℝ) : Set ℝ :=
  {S | ∃ I : Finset (Fin n),
    (MonotoneOn x ↑I ∨ AntitoneOn x ↑I) ∧ (∑ i ∈ I, x i) = S}

/-- The set of admissible constants `c`. -/
def admissibleConstants : Set ℝ :=
  {c : ℝ | ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → ℝ,
    Function.Injective x → (∀ i, 0 < x i) →
    ∃ S ∈ monotonicSubsequenceSums x,
      (c - ε) / Real.sqrt (n : ℝ) * (∑ i, x i) ≤ S}

/-- `1 / √2` is admissible (established). -/
def lowerBoundSqrtTwo : Prop :=
  1 / Real.sqrt 2 ∈ admissibleConstants

section Helpers

open MathlibExt.Combinatorics.Order.FinitePosets

variable {n : ℕ} {x : Fin n → ℝ}

private lemma weight_le_of_small_chains (A : Finset (Fin n)) (k : ℕ) {M : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hM : 0 ≤ M)
    (hbound : ∀ B : Finset (Fin n), AntitoneOn x ↑B → (∑ i ∈ B, x i) ≤ M)
    (hchain : ∀ B ⊆ A, MonotoneOn x ↑B → B.card ≤ k) :
    (∑ i ∈ A, x i) ≤ (k : ℝ) * M := by
  classical
  let : PartialOrder (↑A : Type) :=
    PartialOrder.lift (fun i : (↑A : Type) => (i.val, x i.val))
      (fun _ _ h => Subtype.ext (congrArg Prod.fst h))
  let e : (↑A : Type) ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
  have hc : maxChainSize (↑A : Type) ≤ k := by
    obtain ⟨B, hB, hcard⟩ := exists_chain_card_eq_maxChainSize (α := (↑A : Type))
    rw [← hcard, ← Finset.card_map e]
    refine hchain (B.map e) (fun i hi => ?_) (fun i hi j hj hij => ?_)
    · obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hi
      exact a.property
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hi
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hj
      by_cases hab : a = b
      · subst b
        exact le_rfl
      · rcases hB ha hb hab with hab' | hba'
        · exact hab'.2
        · exact (hab (Subtype.ext (le_antisymm hij hba'.1))).elim
  obtain ⟨C, hC, hcard⟩ := exists_antichainCover_card_eq_minAntichainCoverSize
    (α := (↑A : Type))
  have hCk : C.card ≤ k := by
    rw [hcard, ← mirsky_dual_general]
    exact hc
  choose cover hcover using hC.2
  have hmaps : ∀ a ∈ (Finset.univ : Finset (↑A : Type)), cover a ∈ C :=
    fun a _ => (hcover a).1
  calc
    (∑ i ∈ A, x i) = ∑ a : (↑A : Type), x a.val := by
      rw [← Finset.sum_attach]
      rfl
    _ = ∑ B ∈ C, ∑ a ∈ Finset.univ.filter (fun a => cover a = B), x a.val :=
      (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ _B ∈ C, M := by
      refine Finset.sum_le_sum fun B hB => ?_
      calc
        _ ≤ ∑ a ∈ B, x a.val :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) (fun a _ _ => hx a.val)
        _ = ∑ i ∈ B.map e, x i := (Finset.sum_map B e x).symm
        _ ≤ M := by
          refine hbound _ (fun i hi j hj hij => ?_)
          obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hi
          obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hj
          by_cases hab : a = b
          · subst b
            exact le_rfl
          · exact le_of_not_ge (fun h => hC.1 B hB ha hb hab ⟨hij, h⟩)
      have ha' := (Finset.mem_filter.mp ha).2
      simpa only [ha'] using (hcover a).2
    _ = (C.card : ℝ) * M := by simp
    _ ≤ (k : ℝ) * M := mul_le_mul_of_nonneg_right (by exact_mod_cast hCk) hM

-- Remove a long increasing block when one exists. Otherwise Mirsky's theorem
-- bounds the number of decreasing blocks needed for the entire remainder.
private lemma weight_le_of_card (k : ℕ) (A : Finset (Fin n)) {M : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hM : 0 ≤ M)
    (hbound : ∀ B : Finset (Fin n), MonotoneOn x ↑B ∨ AntitoneOn x ↑B →
      (∑ i ∈ B, x i) ≤ M)
    (hcard : 2 * A.card ≤ k * (k + 1)) :
    (∑ i ∈ A, x i) ≤ (k : ℝ) * M := by
  induction k generalizing A with
  | zero =>
    have hA : A = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [hA]
  | succ k ih =>
    by_cases h : ∃ B ⊆ A, MonotoneOn x ↑B ∧ k + 1 ≤ B.card
    · obtain ⟨B, hBA, hmono, hB⟩ := h
      have hrem : 2 * (A \ B).card ≤ k * (k + 1) := by
        rw [Finset.card_sdiff_of_subset hBA]
        have heq : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
        change 2 * A.card ≤ (k + 1) * (k + 1 + 1) at hcard
        rw [heq] at hcard
        omega
      have hsum := Finset.sum_sdiff hBA (f := x)
      have hrest := ih (A \ B) hrem
      have hpart := hbound B (Or.inl hmono)
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith only [hsum, hrest, hpart]
    · have hsmall : ∀ B ⊆ A, MonotoneOn x ↑B → B.card ≤ k := by
        intro B hBA hmono
        exact Nat.lt_succ_iff.mp (lt_of_not_ge fun hB => h ⟨B, hBA, hmono, hB⟩)
      refine (weight_le_of_small_chains A k hx hM (fun B hB => hbound B (Or.inr hB))
        hsmall).trans ?_
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hM

end Helpers

/--
Resolved true: All five targets hold. weightedErdosSzekeres is the Tidor-Wang-Yang / Wagner
weighted Erdos-Szekeres theorem (k^2 distinct positive reals summing to 1 have a monotone
subsequence of sum >= 1/k). It gives 1 admissible for all n by padding to the next square with
tiny distinct trailing terms (1/ceil(sqrt n) >= (1-eps)/sqrt n eventually); lowerBoundSqrtTwo
follows by downward closure (also Hanani). upperBoundOne: at square n=k^2, k decreasing blocks
of k nearly equal increasing values have every monotone subsequence sum ~1/k, so no c>1 is
admissible. hananiPartition is Hanani's (sqrt2+o(1))sqrt n monotone partition bound. Encoding
matches upstream verbatim. This records external mathematics; no external Lean proof was
replayed or imported by this migration. This target holds: Target lowerBoundSqrtTwo holds. All
five targets hold. weightedErdosSzekeres is the Tidor-Wang-Yang / Wagner weighted Erdos-Szekeres
theorem (k^2 distinct positive reals summing to 1 have a monotone subsequence of sum >= 1/k). It
gives 1 admissible for all n by padding to the next square with tiny distinct trailing terms
(1/ceil(sqrt n) >= (1-eps)/sqrt n eventually); lowerBoundSqrtTwo follows by downward closure
(also Hanani). upperBoundOne: at square n=k^2, k decreasing blocks of k nearly equal increasing
values have every monotone subsequence sum ~1/k, so no c>1 is admissible. hananiPartition is
Hanani's (sqrt2+o(1))sqrt n monotone partition bound. Encoding matches upstream verbatim.
Source: Erdos Problems #1026, https://www.erdosproblems.com/1026; J. Tidor, V. Wang, B. Yang,
1-color-avoiding paths, special tournaments, and incidence geometry (2016),
https://arxiv.org/abs/1608.04153; formal-conjectures erdos_1026 and variants,
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1026.lean.
Moved from `OpenConjectures/Combinatorics/ErdosProblem1026`.
-/
public theorem lowerBoundSqrtTwo_holds : lowerBoundSqrtTwo
    := by
  classical
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 / ε) ^ 2)
  filter_upwards [eventually_ge_atTop N] with n hn x _ hx
  have hn' : (1 / ε) ^ 2 < (n : ℝ) := hN.trans_le (by exact_mod_cast hn)
  have hs : 0 < Real.sqrt (n : ℝ) :=
    Real.sqrt_pos.2 ((sq_nonneg (1 / ε)).trans_lt hn')
  have he : 1 / ε ≤ Real.sqrt (n : ℝ) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).2
    exact hn'.le
  let r := Real.sqrt 2
  have hr : 1 ≤ r := by
    dsimp [r]
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  let k := ⌈r * Real.sqrt (n : ℝ)⌉₊
  have hlow : r * Real.sqrt (n : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  have hupp : (k : ℝ) ≤ r * Real.sqrt (n : ℝ) + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg hrpos.le hs.le)).le
  have hk : (0 : ℝ) < k := (mul_pos hrpos hs).trans_le hlow
  have hcard : 2 * n ≤ k * (k + 1) := by
    have hsquare := mul_le_mul hlow hlow (mul_nonneg hrpos.le hs.le) hk.le
    have hr2 : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hn2 := Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity)
    have heq : (r * Real.sqrt (n : ℝ)) ^ 2 = 2 * (n : ℝ) := by
      rw [mul_pow, hr2, hn2]
    have hc : 2 * (n : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1) := by
      nlinarith only [hsquare, heq, hk]
    exact_mod_cast hc
  let candidates := (Finset.univ : Finset (Fin n)).powerset.filter
    (fun B : Finset (Fin n) => MonotoneOn x ↑B ∨ AntitoneOn x ↑B)
  have hempty : ∅ ∈ candidates := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), Or.inl ?_⟩
    intro i hi
    exact (Finset.notMem_empty i hi).elim
  obtain ⟨B, hB, hmax⟩ :=
    Finset.exists_max_image candidates (fun B => ∑ i ∈ B, x i) ⟨∅, hempty⟩
  let M := ∑ i ∈ B, x i
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => (hx i).le
  have hweight : (∑ i, x i) ≤ (k : ℝ) * M :=
    weight_le_of_card k Finset.univ (fun i => (hx i).le) hM
      (fun D hD => hmax D (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hD⟩))
      (by simpa using hcard)
  have hcoef : (1 / r - ε) * (k : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have hk' : Real.sqrt (n : ℝ) ≤ (k : ℝ) :=
      (le_mul_of_one_le_left hs.le hr).trans hlow
    have he' : 1 ≤ ε * (k : ℝ) := by
      rw [mul_comm]
      exact (div_le_iff₀ hε).mp (he.trans hk')
    have hc : (k : ℝ) / r ≤ Real.sqrt (n : ℝ) + 1 := by
      apply (div_le_iff₀ hrpos).2
      linarith only [hupp, hr]
    rw [sub_mul, one_div_mul_eq_div]
    linarith only [hc, he']
  refine ⟨M, ⟨B, (Finset.mem_filter.mp hB).2, rfl⟩, ?_⟩
  change (1 / r - ε) / Real.sqrt (n : ℝ) * (∑ i, x i) ≤ M
  have hdiv : (1 / r - ε) / Real.sqrt (n : ℝ) ≤ 1 / (k : ℝ) :=
    (div_le_div_iff₀ hs hk).2 (by simpa using hcoef)
  calc
    _ ≤ (1 / (k : ℝ)) * (∑ i, x i) :=
      mul_le_mul_of_nonneg_right hdiv (Finset.sum_nonneg fun i _ => (hx i).le)
    _ ≤ M := by
      rw [one_div, ← div_eq_inv_mul]
      exact (div_le_iff₀ hk).2 (by simpa only [mul_comm] using hweight)

end MathlibExt.Combinatorics.ErdosProblem1026Wanted
