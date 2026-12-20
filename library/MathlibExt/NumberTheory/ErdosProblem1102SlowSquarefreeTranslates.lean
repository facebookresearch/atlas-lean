/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1102.lean` (google-deepmind/formal-conjectures at
`d9f6ffa8dd7fc2b8b597dd1f7a824d27b12b88af`):
https://github.com/google-deepmind/formal-conjectures/blob/d9f6ffa8dd7fc2b8b597dd1f7a824d27b12b88af/FormalConjectures/ErdosProblems/1102.lean
Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
Adapted portions: `HasPropertyP`, `densityZeroOfP`, and the statement of `arbitrarilySlowP`.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.Linarith

/-!
# Erdős Problem 1102: density zero and arbitrarily slow growth with property P

For every strictly increasing sequence `A` of natural numbers with property P (each positive
shift gives only finitely many squarefree translates), `A j / j` tends to infinity. The proof
counts entries with small square divisors by row and entries with large square divisors by column,
using a telescoping bound for the reciprocal squares.

For every nowhere-zero $f : \mathbb{N} \to \mathbb{N}$ tending to infinity, we construct a
strictly increasing sequence $A$ with $A_j/j \le f(j)$ for every $j$. For each positive
shift $n$, all but finitely many $n + A_j$ are divisible by a fixed prime square. The
nowhere-zero hypothesis makes explicit the lower bound $1 \le f(j)$ needed for an all-index
growth bound, even when $f$ is not monotone. The Lean sequence starts at $A_0 = 0$,
and the quotient at $j = 0$ is zero by convention.

## References

* Wouter van Doorn and Terence Tao, *Growth rates of sequences governed by the squarefree
  properties of their translates*, Acta Arithmetica 224 (2026), 173–195, Theorem 1(i)–(ii), §3.
  https://doi.org/10.4064/aa251207-28-5
* The Formal Conjectures statement `Erdos1102.erdos_1102.density_zero_of_P` points to an
  independent Lean formalization of Theorem 1(i) in the same file linked below.
* The Formal Conjectures statement `Erdos1102.erdos_1102.exists_sequence_with_P` points to an
  independent Lean formalization of the same result:
  https://github.com/Woett/Lean-files/blob/1e075c4f6e8a907b924647fa88238f978e941742/ErdosProblem1102PropertyP.lean
-/

open Filter

namespace MathlibExt.NumberTheory.ErdosProblem1102Wanted

@[expose] public section

/-- **Property P for squarefree translates.** A set `A` of natural numbers has property P if,
for every shift `n ≥ 1`, only finitely many `a ∈ A` have `n + a` squarefree. -/
def HasPropertyP (A : Set ℕ) : Prop :=
  ∀ n ≥ 1, {a ∈ A | Squarefree (n + a)}.Finite

/-- Property-P sequences have density zero. -/
def densityZeroOfP : Prop :=
  ∀ (A : ℕ → ℕ) (_ : StrictMono A) (_ : HasPropertyP (Set.range A)),
    Tendsto (fun j => (A j / j : ℝ)) atTop atTop

/-- **Arbitrarily slow growth with property P.** Every nowhere-zero natural-valued rate `f`
tending to infinity admits a strictly increasing sequence `A` with property P whose growth
satisfies `A j / j ≤ f j` at every natural index `j` (the quotient is zero at `j = 0`). -/
def arbitrarilySlowP : Prop :=
  ∀ (f : ℕ → ℕ) (_ : Tendsto f atTop atTop) (_ : ∀ n, f n ≠ 0),
    ∃ A : ℕ → ℕ, StrictMono A ∧
    HasPropertyP (Set.range A) ∧
    ∀ j : ℕ, (A j : ℝ) / j ≤ f j

/-- **Successor shifts characterize property P.** A set `A` of natural numbers has property P if
and only if for every natural number `n`, only finitely many `a ∈ A` have `n + 1 + a` squarefree. -/
theorem hasPropertyP_iff_finite_succ_shift {A : Set ℕ} :
    HasPropertyP A ↔ ∀ n : ℕ, {a ∈ A | Squarefree (n + 1 + a)}.Finite := by
  constructor
  · intro h n
    exact h (n + 1) (Nat.succ_pos n)
  · intro h n hn
    simpa only [Nat.sub_add_cancel hn] using h (n - 1)

/-- **A division-free criterion for arbitrarily slow growth.** Equivalently, every nowhere-zero
natural-valued rate `f` tending to infinity admits a strictly increasing property-P sequence `A`
with `A j ≤ j * f j` at every positive index `j`. The quotient bound at zero is automatic. -/
theorem arbitrarilySlowP_iff_mul_bound :
    arbitrarilySlowP ↔
      ∀ (f : ℕ → ℕ) (_ : Tendsto f atTop atTop) (_ : ∀ n, f n ≠ 0),
        ∃ A : ℕ → ℕ, StrictMono A ∧ HasPropertyP (Set.range A) ∧
          ∀ j > 0, A j ≤ j * f j := by
  constructor
  · intro h f hf hpos
    obtain ⟨A, hmono, hP, hbound⟩ := h f hf hpos
    refine ⟨A, hmono, hP, fun j hj ↦ ?_⟩
    have h := (div_le_iff₀ (Nat.cast_pos.mpr hj : (0 : ℝ) < j)).mp (hbound j)
    rw [mul_comm] at h
    exact_mod_cast h
  · intro h f hf hpos
    obtain ⟨A, hmono, hP, hbound⟩ := h f hf hpos
    refine ⟨A, hmono, hP, fun j ↦ ?_⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    rw [div_le_iff₀ (Nat.cast_pos.mpr hj), mul_comm, ← Nat.cast_mul, Nat.cast_le]
    exact hbound j hj

end

private noncomputable def primeSquare (i : ℕ) : ℕ := (Nat.nth Nat.Prime i) ^ 2

private noncomputable def stageModulus (m : ℕ) : ℕ :=
  ∏ i ∈ Finset.range m, primeSquare i

private theorem primeSquare_pos (i : ℕ) : 0 < primeSquare i :=
  pow_pos (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i).pos _

private theorem stageModulus_mono : Monotone stageModulus := by
  intro m n hmn
  exact Finset.prod_le_prod_of_subset_of_one_le (Finset.range_mono hmn)
    (fun i _ _ ↦ primeSquare_pos i)

/-- The stage is the largest feasible index at most `j`, using the whole tail of `f`
so that feasibility persists when `j` increases. -/
private theorem exists_stages (f : ℕ → ℕ) (hf : Tendsto f atTop atTop)
    (hpos : ∀ j, f j ≠ 0) :
    ∃ s : ℕ → ℕ, Monotone s ∧ Tendsto s atTop atTop ∧ ∀ j, stageModulus (s j) ≤ f j := by
  classical
  let feasible (j : ℕ) := (Finset.range (j + 1)).filter (fun m ↦ ∀ k ≥ j, stageModulus m ≤ f k)
  have hne (j : ℕ) : (feasible j).Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), ?_⟩⟩
    intro k _
    have hk : 1 ≤ f k := Nat.pos_of_ne_zero (hpos k)
    simpa [stageModulus] using hk
  let s (j : ℕ) := (feasible j).max' (hne j)
  have hs (j : ℕ) : s j ∈ feasible j := Finset.max'_mem _ _
  refine ⟨s, ?_, tendsto_atTop_atTop.mpr ?_, fun j ↦ (Finset.mem_filter.mp (hs j)).2 j le_rfl⟩
  · intro j k hjk
    obtain ⟨hsize, hbound⟩ := Finset.mem_filter.mp (hs j)
    apply (feasible k).le_max'
    exact Finset.mem_filter.mpr
      ⟨Finset.range_mono (Nat.succ_le_succ hjk) hsize, fun l hl ↦ hbound l (hjk.trans hl)⟩
  · intro m
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hf (stageModulus m)
    refine ⟨max m N, fun j hj ↦ (feasible j).le_max' m (Finset.mem_filter.mpr ⟨?_, ?_⟩)⟩
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_max_left m N).trans hj))
    · exact fun k hk ↦ hN k (((le_max_right m N).trans hj).trans hk)

/-- Use CRT for the offset from `a + 1`, so the next term is strictly larger than `a`
and the gap is at most the product of the moduli. -/
private theorem exists_next (m a : ℕ) :
    ∃ b : ℕ, a < b ∧ b ≤ a + stageModulus m ∧ ∀ i < m, primeSquare i ∣ i + 1 + b := by
  let r (i : ℕ) := primeSquare i - (i + 1 + (a + 1)) % primeSquare i
  have hn (i : ℕ) (_ : i ∈ Finset.range m) : primeSquare i ≠ 0 := (primeSquare_pos i).ne'
  have hc : (↑(Finset.range m) : Set ℕ).Pairwise
      (fun i j ↦ (primeSquare i).Coprime (primeSquare j)) := by
    intro i _ j _ hij
    have hp := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime
    exact Nat.coprime_pow_primes 2 2 (hp i) (hp j)
      ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective.ne hij)
  let t := Nat.chineseRemainderOfFinset r primeSquare (Finset.range m) hn hc
  have ht : t.val < stageModulus m := Nat.chineseRemainderOfFinset_lt_prod r primeSquare hn hc
  refine ⟨a + 1 + t.val, by omega, by omega, fun i hi ↦ Nat.modEq_zero_iff_dvd.mp ?_⟩
  let x := i + 1 + (a + 1)
  rw [← add_assoc]
  calc
    x + t.val ≡ x + r i [MOD primeSquare i] :=
      (t.property i (Finset.mem_range.mpr hi)).add_left x
    _ ≡ x % primeSquare i + r i [MOD primeSquare i] :=
      (Nat.mod_modEq x (primeSquare i)).symm.add_right _
    _ = primeSquare i := by
      rw [add_comm, Nat.sub_add_cancel (Nat.mod_lt _ (primeSquare_pos i)).le]
    _ ≡ 0 [MOD primeSquare i] := Nat.modulus_modEq_zero

/-- **An all-index slow-growth sequence starting at zero.** For a nowhere-zero natural-valued
rate `f` tending to infinity, there is a strictly increasing property-P sequence `A` starting
at zero with `A j / j ≤ f j` at every natural index `j`. -/
public theorem exists_slow_propertyP_sequence_starting_zero (f : ℕ → ℕ)
    (hf : Tendsto f atTop atTop) (hpos : ∀ n, f n ≠ 0) :
    ∃ A : ℕ → ℕ, A 0 = 0 ∧ StrictMono A ∧ HasPropertyP (Set.range A) ∧
      ∀ j : ℕ, (A j : ℝ) / j ≤ f j := by
  obtain ⟨s, hsMono, hsTop, hsBound⟩ := exists_stages f hf hpos
  choose next hlt hgap hdiv using exists_next
  let A : ℕ → ℕ := Nat.rec 0 (fun j a ↦ next (s (j + 1)) a)
  have hA_succ (j : ℕ) : A (j + 1) = next (s (j + 1)) (A j) := rfl
  have hA_bound (j : ℕ) : A j ≤ j * stageModulus (s j) := by
    induction j with
    | zero => simp [A]
    | succ j ih =>
      rw [hA_succ, Nat.succ_mul]
      exact (hgap _ _).trans (Nat.add_le_add_right
        (ih.trans (Nat.mul_le_mul_left _ (stageModulus_mono (hsMono (Nat.le_succ j))))) _)
  refine ⟨A, rfl, strictMono_nat_of_lt_succ (fun j ↦ hA_succ j ▸ hlt _ _), ?_, ?_⟩
  · intro n hn
    obtain ⟨J, hJ⟩ := tendsto_atTop_atTop.mp hsTop n
    refine ((Finset.finite_toSet (Finset.range (J + 1))).image A).subset ?_
    rintro _ ⟨⟨j, rfl⟩, hsf⟩
    refine ⟨j, Finset.mem_range.mpr ?_, rfl⟩
    by_contra! hj
    have hn' : n - 1 + 1 = n := Nat.sub_add_cancel hn
    have hs_j : n ≤ s j := hJ j (by omega)
    cases j with
    | zero => omega
    | succ j =>
      rw [hA_succ] at hsf
      have hd := hdiv (s (j + 1)) (A j) (n - 1) (by omega)
      rw [hn'] at hd
      exact (Nat.squarefree_iff_prime_squarefree.mp hsf _
        (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)))
        (by simpa only [primeSquare, pow_two] using hd)
  · intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · rw [div_le_iff₀ (Nat.cast_pos.mpr hj), ← Nat.cast_mul, Nat.cast_le]
      calc
        A j ≤ j * stageModulus (s j) := hA_bound j
        _ ≤ j * f j := Nat.mul_le_mul_left j (hsBound j)
        _ = f j * j := Nat.mul_comm _ _

/-- **Arbitrarily slow growth with property P.** For every nowhere-zero `f : ℕ → ℕ` tending to
infinity, there is a strictly increasing sequence `A : ℕ → ℕ` with property P such that
`A j / j ≤ f j` at every natural index `j` (the quotient is zero at `j = 0`).

Wouter van Doorn and Terence Tao, *Growth rates of sequences governed by the squarefree properties
of their translates*, Acta Arithmetica 224 (2026), 173–195, Theorem 1(ii), §3,
https://doi.org/10.4064/aa251207-28-5.
Moved from `OpenConjectures/NumberTheory/ErdosProblem1102`. -/
public theorem arbitrarilySlowP_holds : arbitrarilySlowP := by
  intro f hf hpos
  obtain ⟨A, _, hmono, hP, hbound⟩ := exists_slow_propertyP_sequence_starting_zero f hf hpos
  exact ⟨A, hmono, hP, hbound⟩

open Finset

-- Bound the square-divisor tail by the telescoping consecutive reciprocals.
private theorem sum_inv_sq_succ_le (D N : ℕ) (hD : 0 < D) :
    ∑ k ∈ Ico D N, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 1 / (D : ℝ) := by
  by_cases hDN : D ≤ N
  · calc
      _ ≤ ∑ k ∈ Ico D N, ((1 : ℝ) / k - 1 / ((k : ℝ) + 1)) := by
        apply sum_le_sum
        intro k hk
        have hk' : 0 < (k : ℝ) := by exact_mod_cast hD.trans_le (mem_Ico.mp hk).1
        have h₁ : 0 < (k : ℝ) + 1 := by positivity
        have he : (1 : ℝ) / k - 1 / ((k : ℝ) + 1) = 1 / ((k : ℝ) * (k + 1)) := by
          field_simp
          ring
        rw [he]
        apply one_div_le_one_div_of_le (mul_pos hk' h₁)
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) h₁.le
      _ = 1 / (D : ℝ) - 1 / N := by
        simpa only [Nat.cast_add, Nat.cast_one, ← sum_neg_distrib, neg_sub, neg_neg] using
          congrArg Neg.neg (sum_Ico_sub (fun k ↦ (1 : ℝ) / k) hDN)
      _ ≤ _ := sub_le_self _ (by positivity)
  · have hempty : Ico D N = ∅ := Ico_eq_empty (by omega)
    rw [hempty, sum_empty]
    positivity

private theorem sum_inv_sq_succ_small (D : ℕ) (hD : 2 ≤ D) :
    ∑ k ∈ Ico 1 D, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 3 / 4 := by
  rw [sum_eq_sum_Ico_succ_bot (by omega : 1 < D)]
  have h := sum_inv_sq_succ_le 2 D (by decide)
  norm_num at h ⊢
  linarith

-- A translated divisibility condition is a single residue class on the shift interval.
private theorem card_shift_dvd_le (a H q : ℕ) (hq : 0 < q) :
    ((#{h ∈ range H | q ∣ a + h} : ℕ) : ℝ) ≤ H / (q : ℝ) + 1 := by
  let r := q - a % q
  have hr : a + r ≡ 0 [MOD q] := calc
    a + r ≡ a % q + r [MOD q] := (Nat.mod_modEq a q).symm.add_right r
    _ = q := by rw [add_comm, Nat.sub_add_cancel (Nat.mod_lt a hq).le]
    _ ≡ 0 [MOD q] := Nat.modulus_modEq_zero
  have heq : {h ∈ range H | q ∣ a + h} = {h ∈ range H | h ≡ r [MOD q]} := by
    ext h
    simp only [mem_filter, ← Nat.modEq_zero_iff_dvd]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ Nat.ModEq.add_left_cancel' a (h.trans hr.symm),
      fun h ↦ (h.add_left a).trans hr⟩
  rw [heq, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ hq, Nat.cast_add]
  apply add_le_add Nat.cast_div_le
  split_ifs <;> norm_num

private theorem eventually_no_squarefree_shifts {A : ℕ → ℕ} (hmono : StrictMono A)
    (hP : HasPropertyP (Set.range A)) (H : ℕ) :
    ∃ J : ℕ, ∀ i ≥ J, ∀ h ∈ range H, ¬ Squarefree (h + 1 + A i) := by
  have hf := hasPropertyP_iff_finite_succ_shift.mp hP
  have hu : (⋃ h ∈ (↑(range H) : Set ℕ), {a ∈ Set.range A | Squarefree (h + 1 + a)}).Finite :=
    (range H).finite_toSet.biUnion fun h _ ↦ hf h
  obtain ⟨B, hB⟩ := hu.bddAbove
  refine ⟨B + 1, fun i hi h hh hs ↦ ?_⟩
  have hAi : A i ≤ B := hB (Set.mem_iUnion₂.mpr ⟨h, hh, Set.mem_range_self i, hs⟩)
  have hle := hmono.id_le i
  exact (Nat.not_succ_le_self B) (hi.trans (hle.trans hAi))

private theorem card_small_square_shifts (a H D : ℕ) (hD : 2 ≤ D) :
    ((#{h ∈ range H | ∃ k ∈ Ico 1 D, (k + 1) ^ 2 ∣ h + 1 + a} : ℕ) : ℝ) ≤
      3 * H / 4 + D := by
  classical
  let bad (k : ℕ) := {h ∈ range H | (k + 1) ^ 2 ∣ h + 1 + a}
  have heq : {h ∈ range H | ∃ k ∈ Ico 1 D, (k + 1) ^ 2 ∣ h + 1 + a} =
      (Ico 1 D).biUnion bad := by
    ext h
    simp only [mem_filter, mem_biUnion, bad]
    aesop
  rw [heq]
  calc
    _ ≤ ∑ k ∈ Ico 1 D, ((bad k).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ k ∈ Ico 1 D, ((H : ℝ) / ((k : ℝ) + 1) ^ 2 + 1) := by
      apply sum_le_sum
      intro k _
      have hq : 0 < (k + 1) ^ 2 := by positivity
      have heq' : bad k = {h ∈ range H | (k + 1) ^ 2 ∣ (1 + a) + h} := by
        ext h
        simp only [bad, mem_filter]
        rw [show h + 1 + a = (1 + a) + h by ac_rfl]
      rw [heq']
      simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using
        card_shift_dvd_le (1 + a) H ((k + 1) ^ 2) hq
    _ ≤ _ := by
      simp_rw [div_eq_mul_inv, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
        mul_one, Nat.card_Ico]
      have hs := sum_inv_sq_succ_small D hD
      simp only [one_div] at hs
      have hsum := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg H : (0 : ℝ) ≤ H)
      have hcard : ((D - 1 : ℕ) : ℝ) ≤ D := by exact_mod_cast Nat.sub_le D 1
      linarith

private theorem card_large_square_rows {A : ℕ → ℕ} (hmono : StrictMono A)
    {J j H : ℕ} (D : ℕ) (hD : 0 < D) {h : ℕ} (hh : h ∈ range H) :
    ((#{i ∈ Icc J j | ∃ k ∈ Ico D (A j + H), (k + 1) ^ 2 ∣ h + 1 + A i} : ℕ) : ℝ) ≤
      (A j + H : ℝ) / D := by
  classical
  let N := A j + H
  let bad (k : ℕ) := {i ∈ Icc J j | (k + 1) ^ 2 ∣ h + 1 + A i}
  have heq : {i ∈ Icc J j | ∃ k ∈ Ico D N, (k + 1) ^ 2 ∣ h + 1 + A i} =
      (Ico D N).biUnion bad := by
    ext i
    simp only [mem_filter, mem_biUnion, bad]
    aesop
  rw [heq]
  change (((Ico D N).biUnion bad).card : ℝ) ≤ (A j + H : ℝ) / D
  have hterm (k : ℕ) : ((bad k).card : ℝ) ≤ (N : ℝ) / ((k : ℝ) + 1) ^ 2 := by
    have hb : (bad k).card ≤ #{t ∈ range N.succ | t ≠ 0 ∧ (k + 1) ^ 2 ∣ t} := by
      apply card_le_card_of_injOn (fun i ↦ h + 1 + A i)
      · intro i hi
        have ⟨hi, hd⟩ := mem_filter.mp hi
        have hA := hmono.monotone (mem_Icc.mp hi).2
        change h + 1 + A i ∈ {t ∈ range N.succ | t ≠ 0 ∧ (k + 1) ^ 2 ∣ t}
        refine mem_filter.mpr ⟨mem_range.mpr ?_, by omega, hd⟩
        have := mem_range.mp hh
        dsimp [N]
        omega
      · intro i _ k _ hik
        exact hmono.injective (Nat.add_left_cancel hik)
    rw [Nat.card_multiples'] at hb
    have hd : ((N / (k + 1) ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / (((k + 1) ^ 2 : ℕ) : ℝ) :=
      Nat.cast_div_le
    exact (Nat.cast_le.mpr hb).trans (by
      simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using hd)
  calc
    _ ≤ ∑ k ∈ Ico D N, ((bad k).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ k ∈ Ico D N, (N : ℝ) / ((k : ℝ) + 1) ^ 2 := sum_le_sum fun k _ ↦ hterm k
    _ ≤ _ := by
      simp_rw [div_eq_mul_inv, ← mul_sum]
      have h := mul_le_mul_of_nonneg_left (sum_inv_sq_succ_le D N hD)
        (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
      simpa [one_div, N] using h

-- Count the small-square entries row by row and the large-square entries column by column.
private theorem squarefree_matrix_bound {A : ℕ → ℕ} (hmono : StrictMono A)
    {J j H D : ℕ} (hD : 2 ≤ D)
    (hsf : ∀ i ∈ Icc J j, ∀ h ∈ range H, ¬ Squarefree (h + 1 + A i)) :
    ((Icc J j).card : ℝ) * H ≤
      ((Icc J j).card : ℝ) * (3 * H / 4 + D) + H * ((A j + H : ℝ) / D) := by
  classical
  let R := Icc J j
  let T := range H
  let small (i : ℕ) := {h ∈ T | ∃ k ∈ Ico 1 D, (k + 1) ^ 2 ∣ h + 1 + A i}
  let large (h : ℕ) := {i ∈ R | ∃ k ∈ Ico D (A j + H), (k + 1) ^ 2 ∣ h + 1 + A i}
  let P := R.biUnion fun i ↦ {i} ×ˢ small i
  let Q := T.biUnion fun h ↦ large h ×ˢ {h}
  have hcover : R ×ˢ T ⊆ P ∪ Q := by
    rintro ⟨i,h⟩ hih
    obtain ⟨hi, hh⟩ := mem_product.mp hih
    have hs := hsf i hi h hh
    rw [Nat.squarefree_iff_prime_squarefree] at hs
    push Not at hs
    obtain ⟨p, hp, hd⟩ := hs
    let k := p - 1
    have hk : k + 1 = p := Nat.sub_add_cancel hp.pos
    have hd' : (k + 1) ^ 2 ∣ h + 1 + A i := by simpa [hk, pow_two] using hd
    by_cases hlt : k < D
    · exact mem_union_left _ (mem_biUnion.mpr ⟨i, hi, mem_product.mpr
        ⟨mem_singleton_self _, mem_filter.mpr ⟨hh, k, mem_Ico.mpr ⟨by have := hp.two_le; omega,
          hlt⟩, hd'⟩⟩⟩)
    · have hdiv := Nat.le_of_dvd (show 0 < h + 1 + A i by omega) hd
      have hp' : p ≤ p * p := Nat.le_mul_of_pos_right _ hp.pos
      have hA : A i ≤ A j := hmono.monotone (mem_Icc.mp hi).2
      have hh' := mem_range.mp hh
      have hkn : k < A j + H := by omega
      exact mem_union_right _ (mem_biUnion.mpr ⟨h, hh, mem_product.mpr
        ⟨mem_filter.mpr ⟨hi, k, mem_Ico.mpr ⟨by omega, hkn⟩, hd'⟩, mem_singleton_self _⟩⟩)
  have hp : (P.card : ℝ) ≤ (R.card : ℝ) * (3 * H / 4 + D) := calc
    _ ≤ ∑ i ∈ R, (({i} ×ˢ small i : Finset (ℕ × ℕ)).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _ ∈ R, (3 * H / 4 + D : ℝ) := by
      apply sum_le_sum
      intro i _
      simpa [card_product, small, T] using card_small_square_shifts (A i) H D hD
    _ = _ := by simp
  have hq : (Q.card : ℝ) ≤ H * ((A j + H : ℝ) / D) := calc
    _ ≤ ∑ h ∈ T, ((large h ×ˢ {h} : Finset (ℕ × ℕ)).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _ ∈ T, ((A j + H : ℝ) / D) := by
      apply sum_le_sum
      intro h hh
      simpa [card_product, large, R] using card_large_square_rows hmono D (by omega) hh
    _ = _ := by simp [T]
  have hbound := (card_le_card hcover).trans (card_union_le P Q)
  have hbound' : (R.card : ℝ) * H ≤ (P.card : ℝ) + Q.card := by
    exact_mod_cast (by simpa [T, card_product] using hbound : R.card * H ≤ P.card + Q.card)
  exact hbound'.trans (add_le_add hp hq)

/-- **A division-free criterion for density zero of property-P sequences.** The proposition that
all strictly increasing property-P sequences have `A j / j` tending to infinity is equivalent
to the eventual bound `K * j ≤ A j` for every natural multiplier `K` and every such sequence. -/
public theorem densityZeroOfP_iff_eventually_mul_le :
    densityZeroOfP ↔ ∀ (A : ℕ → ℕ) (_ : StrictMono A) (_ : HasPropertyP (Set.range A))
      (K : ℕ), ∃ J, ∀ j ≥ J, K * j ≤ A j := by
  constructor
  · intro h A hmono hP K
    obtain ⟨J, hJ⟩ := tendsto_atTop_atTop.mp (h A hmono hP) (K : ℝ)
    refine ⟨max J 1, fun j hj ↦ ?_⟩
    have hpos : 0 < j := (le_max_right J 1).trans hj
    have hj' := hJ j ((le_max_left J 1).trans hj)
    exact_mod_cast (le_div_iff₀ (Nat.cast_pos.mpr hpos : (0 : ℝ) < j)).mp hj'
  · intro h A hmono hP
    apply tendsto_atTop_atTop.mpr
    intro r
    obtain ⟨K, hK⟩ := exists_nat_ge r
    obtain ⟨J, hJ⟩ := h A hmono hP K
    refine ⟨max J 1, fun j hj ↦ hK.trans ?_⟩
    have hpos : 0 < j := (le_max_right J 1).trans hj
    apply (le_div_iff₀ (Nat.cast_pos.mpr hpos : (0 : ℝ) < j)).mpr
    exact_mod_cast hJ j ((le_max_left J 1).trans hj)

/-- **Density zero of sequences with property P, as a statement.** If `A` is a strictly increasing
sequence of natural numbers and only finitely many of its terms have squarefree translates by each
fixed positive shift, then `A j / j` tends to infinity. This is van Doorn and Tao's Theorem 1(i) for
Erdős Problem 1102.

Source: Wouter van Doorn and Terence Tao, *Growth rates of sequences governed by the squarefree
properties of their translates*, Acta Arithmetica 224 (2026), 173–195, Theorem 1(i), §3,
https://doi.org/10.4064/aa251207-28-5. -/
public theorem densityZeroOfP_holds : densityZeroOfP := by
  apply densityZeroOfP_iff_eventually_mul_le.mpr
  intro A hmono hP K
  let D := 32 * (K + 1)
  let H := 8 * D
  have hD : 2 ≤ D := by dsimp [D]; omega
  obtain ⟨J, hJ⟩ := eventually_no_squarefree_shifts hmono hP H
  refine ⟨max (2 * J) H, fun j hj ↦ ?_⟩
  have hJj : 2 * J ≤ j := (le_max_left _ _).trans hj
  have hHj : H ≤ j := (le_max_right _ _).trans hj
  by_contra! hAj
  have hN : A j + H ≤ (K + 1) * j := calc
    _ ≤ K * j + j := Nat.add_le_add hAj.le hHj
    _ = _ := by rw [Nat.add_mul, Nat.one_mul]
  have hbound := squarefree_matrix_bound hmono (J := J) (j := j) (H := H) hD
    (fun i hi h hh ↦ hJ i (mem_Icc.mp hi).1 h hh)
  have hlarge : (A j + H : ℝ) / D ≤ (j : ℝ) / 32 := by
    apply (div_le_iff₀ (show (0 : ℝ) < D by exact_mod_cast (by omega : 0 < D))).mpr
    have hN' : (A j + H : ℝ) ≤ (K + 1) * (j : ℝ) := by exact_mod_cast hN
    convert hN' using 1
    dsimp [D]
    push_cast
    ring
  have hrows : (j : ℝ) ≤ 2 * ((Icc J j).card : ℝ) := by
    exact_mod_cast (show j ≤ 2 * (Icc J j).card by rw [Nat.card_Icc]; omega)
  have hHpos : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by dsimp [H]; omega)
  have hsmall : (3 * H / 4 + D : ℝ) = 7 * H / 8 := by
    have h : (H : ℝ) = 8 * (D : ℝ) := by exact_mod_cast (show H = 8 * D from rfl)
    linarith
  rw [hsmall] at hbound
  have hrow := mul_le_mul_of_nonneg_right hrows hHpos.le
  have hcol := mul_le_mul_of_nonneg_left hlarge hHpos.le
  have hpos : (0 : ℝ) < (j : ℝ) * H := mul_pos
    (Nat.cast_pos.mpr ((Nat.cast_pos.mp hHpos).trans_le hHj)) hHpos
  linarith

end MathlibExt.NumberTheory.ErdosProblem1102Wanted
