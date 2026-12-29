/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/419.lean` (google-deepmind/formal-conjectures, commit
0b434969fc19920d230197c53a5f7313353012ff):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.UniformSpace.Real
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Bases
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Factorial divisor-count ratios

`MathlibExt.NumberTheory.ErdosProblem419Wanted.conjecture_holds` classifies
the limit points of factorial divisor-count ratios.
-/

@[expose] public section

open Filter
open scoped ArithmeticFunction.sigma

namespace MathlibExt.NumberTheory.ErdosProblem419Wanted

/-- The factorial divisor-count ratio. -/
noncomputable def factorialDivisorRatio (n : ℕ) : ℝ :=
  (σ 0 (n + 1).factorial : ℝ) / (σ 0 n.factorial : ℝ)

/-- The harmonic staircase, including its endpoint. -/
def limitPointSet : Set ℝ :=
  {1} ∪ {x | ∃ k : ℕ, 1 ≤ k ∧ x = 1 + 1 / (k : ℝ)}

/-- The ratio's limit points are exactly the harmonic staircase. -/
def conjecture : Prop :=
  {x : ℝ | MapClusterPt x atTop factorialDivisorRatio} = limitPointSet

section Helpers

private lemma sigma_zero_prod {n : ℕ} (hn : n ≠ 0) :
    σ 0 n = ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
  rw [ArithmeticFunction.sigma_zero_apply, Nat.card_divisors hn]

private lemma sigma_zero_prod_of_subset {n : ℕ} (hn : n ≠ 0) {s : Finset ℕ}
    (hs : n.primeFactors ⊆ s) :
    σ 0 n = ∏ p ∈ s, (n.factorization p + 1) := by
  classical
  rw [sigma_zero_prod hn]
  apply Finset.prod_subset hs
  intro p _ hp
  have hz : n.factorization p = 0 := by
    apply Finsupp.notMem_support_iff.mp
    simpa only [Nat.support_factorization] using hp
  simp [hz]

private lemma sigma_zero_mul_ratio {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    (σ 0 (m * n) : ℝ) / (σ 0 n : ℝ) =
      ∏ p ∈ m.primeFactors,
        (1 + (m.factorization p : ℝ) / (n.factorization p + 1 : ℝ)) := by
  classical
  let s := m.primeFactors ∪ n.primeFactors
  have hmns : (m * n).primeFactors = s := Nat.primeFactors_mul hm hn
  have hnprod := sigma_zero_prod_of_subset hn (Finset.subset_union_right (s₁ := m.primeFactors))
  rw [sigma_zero_prod (mul_ne_zero hm hn), hmns, hnprod, Nat.cast_prod, Nat.cast_prod,
    ← Finset.prod_div_distrib]
  simp only [Nat.cast_add, Nat.cast_one]
  have hprod : (∏ p ∈ s, ((m * n).factorization p + 1 : ℝ) /
      (n.factorization p + 1 : ℝ)) =
      ∏ p ∈ s, (1 + (m.factorization p : ℝ) / (n.factorization p + 1 : ℝ)) := by
    apply Finset.prod_congr rfl
    intro p _
    simp only [Nat.factorization_mul hm hn, Finsupp.add_apply, Nat.cast_add]
    field_simp
    ring
  rw [hprod]
  symm
  apply Finset.prod_subset Finset.subset_union_left
  intro p _ hp
  have hz : m.factorization p = 0 := by
    apply Finsupp.notMem_support_iff.mp
    simpa only [Nat.support_factorization] using hp
  simp [hz]

private lemma factorialDivisorRatio_prod (n : ℕ) :
    factorialDivisorRatio n = ∏ p ∈ (n + 1).primeFactors,
      (1 + ((n + 1).factorization p : ℝ) / (n.factorial.factorization p + 1 : ℝ)) := by
  rw [factorialDivisorRatio, Nat.factorial_succ]
  exact sigma_zero_mul_ratio (Nat.succ_ne_zero n) (Nat.factorial_ne_zero n)

private lemma factorialDivisorRatio_ge_one (n : ℕ) : 1 ≤ factorialDivisorRatio n := by
  rw [factorialDivisorRatio_prod]
  apply Finset.one_le_prod₀
  intro p _
  have : (0 : ℝ) ≤ ((n + 1).factorization p : ℝ) /
      (n.factorial.factorization p + 1 : ℝ) := by positivity
  linarith

private lemma factorial_factorization_tendsto {q : ℕ} (hq : q.Prime) :
    Tendsto (fun n : ℕ => n.factorial.factorization q) atTop atTop := by
  refine tendsto_atTop.2 fun B => ?_
  filter_upwards [eventually_ge_atTop (q ^ B)] with n hn
  apply (hq.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero n)).mp
  exact Nat.dvd_factorial (pow_pos hq.pos _) hn

private lemma small_prime_factor_tendsto {q : ℕ} (hq : q.Prime) (c : ℕ) :
    Tendsto (fun n : ℕ => 1 + (c : ℝ) / (n.factorial.factorization q + 1 : ℝ))
      atTop (nhds 1) := by
  have hv : Tendsto (fun n : ℕ => (n.factorial.factorization q : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (factorial_factorization_tendsto hq)
  have hv' : Tendsto (fun n : ℕ => (n.factorial.factorization q : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ hv
  simpa only [add_zero] using tendsto_const_nhds.add (hv'.const_div_atTop (c : ℝ))

private lemma large_prime_factorial_valuation {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime)
    (hkp : k < p) : (k * p - 1).factorial.factorization p = k - 1 := by
  have hmul : 2 ≤ k * p := by simpa using Nat.mul_le_mul hk hp.two_le
  have hn : k * p - 1 ≠ 0 := by omega
  have hbound : k * p - 1 < p ^ 2 := (Nat.sub_le _ _).trans_lt (by
    simpa only [pow_two] using Nat.mul_lt_mul_of_pos_right hkp hp.pos)
  rw [Nat.factorization_factorial hp ((Nat.log_lt_iff_lt_pow hp.one_lt hn).mpr hbound)]
  rw [show Finset.Ico 1 2 = {1} from by decide, Finset.sum_singleton, pow_one]
  apply Nat.div_eq_of_lt_le
  · have he : k * p - 1 + 1 = k * p := Nat.sub_add_cancel (by nlinarith [hp.two_le])
    nlinarith [Nat.sub_add_cancel hk]
  · have he : k * p - 1 + 1 = k * p := Nat.sub_add_cancel (by nlinarith [hp.two_le])
    nlinarith [Nat.sub_add_cancel hk]

private lemma factorialDivisorRatio_prime_multiple {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime)
    (hkp : k < p) :
    factorialDivisorRatio (k * p - 1) = (1 + 1 / (k : ℝ)) *
      ∏ q ∈ k.primeFactors,
        (1 + (k.factorization q : ℝ) / ((k * p - 1).factorial.factorization q + 1 : ℝ)) := by
  classical
  have hk0 : k ≠ 0 := by omega
  have he : k * p - 1 + 1 = k * p := Nat.sub_add_cancel (by nlinarith [hp.two_le])
  have hnot : p ∉ k.primeFactors := by
    intro h
    exact (not_le_of_gt hkp) (Nat.le_of_mem_primeFactors h)
  have hfac : k.factorization p = 0 := Nat.factorization_eq_zero_of_lt hkp
  rw [factorialDivisorRatio_prod, he, Nat.primeFactors_mul hk0 hp.ne_zero,
    hp.primeFactors, Finset.union_singleton, Finset.prod_insert hnot]
  simp only [Nat.factorization_mul hk0 hp.ne_zero, Finsupp.add_apply,
    hp.factorization_self, hfac, zero_add, Nat.cast_one,
    large_prime_factorial_valuation hk hp hkp]
  have hkcast : ((k - 1 : ℕ) : ℝ) + 1 = k := by
    exact_mod_cast (Nat.sub_add_cancel hk)
  rw [hkcast]
  congr 1
  apply Finset.prod_congr rfl
  intro q hq
  have hqp : q ≠ p := by
    intro h
    exact hnot (h ▸ hq)
  have hpf : p.factorization q = 0 := by simp [hp.factorization, hqp]
  simp [hpf]

private lemma fixed_prime_product_tendsto (k : ℕ) :
    Tendsto (fun n : ℕ => ∏ q ∈ k.primeFactors,
      (1 + (k.factorization q : ℝ) / (n.factorial.factorization q + 1 : ℝ)))
      atTop (nhds 1) := by
  have h (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime) :
      Tendsto (fun n : ℕ => ∏ q ∈ s,
        (1 + (k.factorization q : ℝ) / (n.factorial.factorization q + 1 : ℝ)))
        atTop (nhds 1) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using tendsto_const_nhds
    | @insert q s hqs ih =>
      simp only [Finset.prod_insert hqs]
      have hq := small_prime_factor_tendsto (hs q (Finset.mem_insert_self q s))
        (k.factorization q)
      have ht := ih (fun r hr => hs r (Finset.mem_insert_of_mem hr))
      simpa only [one_mul] using hq.mul ht
  exact h k.primeFactors (fun _ hq => Nat.prime_of_mem_primeFactors hq)

private lemma cluster_staircase {k : ℕ} (hk : 1 ≤ k) :
    MapClusterPt (1 + 1 / (k : ℝ)) atTop factorialDivisorRatio := by
  let p : ℕ → ℕ := fun j => (Nat.exists_infinite_primes (j + k + 1)).choose
  have hp (j : ℕ) : (j + k + 1 ≤ p j) ∧ (p j).Prime :=
    (Nat.exists_infinite_primes (j + k + 1)).choose_spec
  have hkp (j : ℕ) : k < p j := by have := (hp j).1; omega
  have hj (j : ℕ) : j ≤ k * p j - 1 := by
    have hmul : p j ≤ k * p j := by simpa using Nat.mul_le_mul_right (p j) hk
    have := (hp j).1
    omega
  have ht : Tendsto (fun j => k * p j - 1) atTop atTop := by
    refine tendsto_atTop.2 fun B => ?_
    exact (eventually_ge_atTop B).mono (fun j hjB => hjB.trans (hj j))
  have hlim : Tendsto (fun j => factorialDivisorRatio (k * p j - 1)) atTop
      (nhds (1 + 1 / (k : ℝ))) := by
    simp_rw [factorialDivisorRatio_prime_multiple hk (hp _).2 (hkp _)]
    simpa only [mul_one, Function.comp_def] using
      tendsto_const_nhds.mul ((fixed_prime_product_tendsto k).comp ht)
  exact hlim.mapClusterPt.of_comp ht

private lemma cluster_one : MapClusterPt (1 : ℝ) atTop factorialDivisorRatio := by
  have hclosed : IsClosed {x : ℝ | MapClusterPt x atTop factorialDivisorRatio} :=
    isClosed_setOfPred_clusterPt
  have hlim : Tendsto (fun k : ℕ => 1 + 1 / (k + 1 : ℝ)) atTop (nhds 1) := by
    have ht : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa only [add_zero] using tendsto_const_nhds.add (ht.const_div_atTop 1)
  apply hclosed.mem_of_tendsto hlim
  exact Eventually.of_forall (fun k => by
    simpa only [Nat.cast_succ, Set.mem_ofPred_eq] using
      cluster_staircase (Nat.succ_le_succ k.zero_le))

private lemma staircase_subset_cluster :
    limitPointSet ⊆ {x : ℝ | MapClusterPt x atTop factorialDivisorRatio} := by
  rintro x (hx | ⟨k, hk, rfl⟩)
  · have he : x = 1 := hx
    rw [he]
    exact cluster_one
  · exact cluster_staircase hk

private lemma factorial_valuation_lower {q : ℕ} (hq : q.Prime) (n : ℕ) :
    n / q ≤ n.factorial.factorization q := by
  rw [Nat.factorization_factorial hq (by omega : Nat.log q n < Nat.log q n + 2)]
  have hmem : 1 ∈ Finset.Ico 1 (Nat.log q n + 2) := by simp
  simpa only [pow_one] using
    (Finset.single_le_sum (fun i _ => Nat.zero_le (n / q ^ i)) hmem)

private lemma prime_factor_increment_bound {q : ℕ} (hq : q.Prime) (n : ℕ) :
    ((n + 1).factorization q : ℝ) / (n.factorial.factorization q + 1 : ℝ) ≤
      ((n + 1).factorization q : ℝ) * q / (n + 1 : ℝ) := by
  have hquot := factorial_valuation_lower hq n
  have hmod := Nat.mod_lt n hq.pos
  have heq := Nat.div_add_mod n q
  have hbound : n + 1 ≤ q * (n.factorial.factorization q + 1) := by nlinarith
  have hr : (n + 1 : ℝ) ≤ (q : ℝ) * (n.factorial.factorization q + 1 : ℝ) := by
    exact_mod_cast hbound
  have hd : (0 : ℝ) < n.factorial.factorization q + 1 := by positivity
  have hn : (0 : ℝ) < n + 1 := by positivity
  apply (div_le_div_iff₀ hd hn).mpr
  nlinarith [Nat.cast_nonneg (α := ℝ) ((n + 1).factorization q)]

private lemma sum_prime_exponents_bound {N : ℕ} {s : Finset ℕ} (hs : s ⊆ N.primeFactors) :
    (∑ q ∈ s, (N.factorization q : ℝ)) ≤ Real.log N / Real.log 2 := by
  have htwo : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  apply (le_div_iff₀ htwo).mpr
  calc
    (∑ q ∈ s, (N.factorization q : ℝ)) * Real.log 2 =
        ∑ q ∈ s, (N.factorization q : ℝ) * Real.log 2 := Finset.sum_mul _ _ _
    _ ≤ ∑ q ∈ s, (N.factorization q : ℝ) * Real.log q := by
      apply Finset.sum_le_sum
      intro q hq
      have hq2 : (2 : ℝ) ≤ q := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (hs hq)).two_le
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hq2) (Nat.cast_nonneg _)
    _ ≤ ∑ q ∈ N.primeFactors, (N.factorization q : ℝ) * Real.log q := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hs
      intro q hq _
      apply mul_nonneg (Nat.cast_nonneg _)
      apply Real.log_nonneg
      exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_le
    _ = Real.log N := by
      rw [Real.log_nat_eq_sum_factorization]
      rfl

private lemma small_prime_product_bound (n : ℕ) {s : Finset ℕ}
    (hs : s ⊆ (n + 1).primeFactors)
    (hsmall : ∀ q ∈ s, (q : ℝ) ≤ Real.sqrt (n + 1)) :
    (∏ q ∈ s, (1 + ((n + 1).factorization q : ℝ) /
      (n.factorial.factorization q + 1 : ℝ))) ≤
      Real.exp (Real.log (n + 1) / (Real.log 2 * Real.sqrt (n + 1))) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hsqrt : (0 : ℝ) < Real.sqrt (n + 1) := Real.sqrt_pos.2 hn
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  calc
    _ ≤ ∏ q ∈ s, Real.exp (((n + 1).factorization q : ℝ) *
        Real.sqrt (n + 1) / (n + 1)) := by
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro q hq
      have hb := prime_factor_increment_bound (Nat.prime_of_mem_primeFactors (hs hq)) n
      have hmul : ((n + 1).factorization q : ℝ) * q / (n + 1) ≤
          ((n + 1).factorization q : ℝ) * Real.sqrt (n + 1) / (n + 1) := by
        gcongr
        exact hsmall q hq
      have hexp := Real.add_one_le_exp
        (((n + 1).factorization q : ℝ) * Real.sqrt (n + 1) / (n + 1))
      linarith
    _ = Real.exp ((∑ q ∈ s, ((n + 1).factorization q : ℝ)) *
        Real.sqrt (n + 1) / (n + 1)) := by
      simp_rw [div_eq_mul_inv]
      rw [← Real.exp_sum, ← Finset.sum_mul, ← Finset.sum_mul]
    _ ≤ Real.exp ((Real.log (n + 1) / Real.log 2) * Real.sqrt (n + 1) / (n + 1)) := by
      apply Real.exp_le_exp.mpr
      gcongr
      simpa only [Nat.cast_add, Nat.cast_one] using sum_prime_exponents_bound hs
    _ = _ := by
      congr 1
      have hsq := Real.sq_sqrt hn.le
      field_simp [hlog.ne', hsqrt.ne', hn.ne']
      rw [hsq]
      ring

private lemma small_prime_error_tendsto :
    Tendsto (fun n : ℕ => 2 * (Real.exp
      (Real.log (n + 1) / (Real.log 2 * Real.sqrt (n + 1))) - 1)) atTop (nhds 0) := by
  have h : Tendsto (fun x : ℝ => Real.log x / Real.sqrt x) atTop (nhds 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h' : Tendsto (fun n : ℕ =>
      Real.log (n + 1) / (Real.log 2 * Real.sqrt (n + 1))) atTop (nhds 0) := by
    simpa only [zero_div, div_div, mul_comm, Function.comp_def] using
      (h.comp hn).div_const (Real.log 2)
  have hc1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
  have hc2 : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (nhds 2) := tendsto_const_nhds
  simpa only [Real.exp_zero, sub_self, mul_zero] using hc2.mul (h'.rexp.sub hc1)

private lemma staircase_closed : IsClosed limitPointSet := by
  have hlim : Tendsto (fun k : ℕ => 1 + 1 / (k + 1 : ℝ)) atTop (nhds 1) := by
    have ht : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa only [add_zero] using tendsto_const_nhds.add (ht.const_div_atTop 1)
  have he : limitPointSet = insert 1 (Set.range (fun k : ℕ => 1 + 1 / (k + 1 : ℝ))) := by
    ext x
    constructor
    · rintro (hx | ⟨k, hk, rfl⟩)
      · exact Or.inl hx
      · right
        refine ⟨k - 1, ?_⟩
        have hcast : ((k - 1 : ℕ) : ℝ) + 1 = k := by exact_mod_cast Nat.sub_add_cancel hk
        change 1 + 1 / (((k - 1 : ℕ) : ℝ) + 1) = 1 + 1 / (k : ℝ)
        rw [hcast]
    · rintro (rfl | ⟨k, rfl⟩)
      · exact Or.inl rfl
      · right
        exact ⟨k + 1, by omega, by simp only [Nat.cast_add, Nat.cast_one]⟩
  rw [he]
  exact hlim.isCompact_insert_range.isClosed

private lemma ratio_approximates_staircase (n : ℕ) :
    ∃ y ∈ limitPointSet, |factorialDivisorRatio n - y| ≤
      2 * (Real.exp (Real.log (n + 1) / (Real.log 2 * Real.sqrt (n + 1))) - 1) := by
  classical
  let E := Real.exp (Real.log (n + 1) / (Real.log 2 * Real.sqrt (n + 1)))
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hsqrt : (0 : ℝ) < Real.sqrt (n + 1) := Real.sqrt_pos.2 hn
  have hE : 1 ≤ E := by
    apply Real.one_le_exp_iff.mpr
    apply div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    positivity
  by_cases hlarge : ∃ p ∈ (n + 1).primeFactors, Real.sqrt (n + 1) < (p : ℝ)
  · obtain ⟨p, hpN, hpbig⟩ := hlarge
    have hp := Nat.prime_of_mem_primeFactors hpN
    obtain ⟨k, hN⟩ := Nat.dvd_of_mem_primeFactors hpN
    have hk : 1 ≤ k := by
      by_contra! h
      have : k = 0 := by omega
      simp [this] at hN
    have hk0 : k ≠ 0 := by omega
    have hN' : k * p = n + 1 := by simpa only [Nat.mul_comm] using hN.symm
    have hprod : (k : ℝ) * p = n + 1 := by exact_mod_cast hN'
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    have hkroot : (k : ℝ) < Real.sqrt (n + 1) := by
      apply (mul_lt_mul_iff_right₀ hsqrt).mp
      rw [mul_comm (Real.sqrt (n + 1)) (k : ℝ)]
      calc
        (k : ℝ) * Real.sqrt (n + 1) < k * p := mul_lt_mul_of_pos_left hpbig hkpos
        _ = Real.sqrt (n + 1) * Real.sqrt (n + 1) := by
          rw [hprod, Real.mul_self_sqrt hn.le]
    have hkp : k < p := by exact_mod_cast hkroot.trans hpbig
    have he : k * p - 1 = n := by omega
    let P := ∏ q ∈ k.primeFactors,
      (1 + (k.factorization q : ℝ) / (n.factorial.factorization q + 1 : ℝ))
    have hr : factorialDivisorRatio n = (1 + 1 / (k : ℝ)) * P := by
      simpa only [he] using factorialDivisorRatio_prime_multiple hk hp hkp
    have hs : k.primeFactors ⊆ (n + 1).primeFactors := by
      intro q hq
      apply (Nat.prime_of_mem_primeFactors hq).mem_primeFactors
      · exact (Nat.dvd_of_mem_primeFactors hq).trans ⟨p, hN'.symm⟩
      · omega
    have hsmall : ∀ q ∈ k.primeFactors, (q : ℝ) ≤ Real.sqrt (n + 1) := by
      intro q hq
      have : (q : ℝ) ≤ k := by exact_mod_cast Nat.le_of_mem_primeFactors hq
      exact this.trans hkroot.le
    have hP : P ≤ E := by
      have hbound := small_prime_product_bound n hs hsmall
      have hval (q : ℕ) (hq : q ∈ k.primeFactors) :
          (n + 1).factorization q = k.factorization q := by
        have hqp : q ≠ p := ne_of_lt ((Nat.le_of_mem_primeFactors hq).trans_lt hkp)
        have hz : p.factorization q = 0 := by simp [hp.factorization, hqp]
        rw [← hN', Nat.factorization_mul hk0 hp.ne_zero, Finsupp.add_apply, hz, add_zero]
      have hprodEq : (∏ q ∈ k.primeFactors,
          (1 + ((n + 1).factorization q : ℝ) / (n.factorial.factorization q + 1 : ℝ))) = P := by
        apply Finset.prod_congr rfl
        intro q hq
        rw [hval q hq]
      rwa [hprodEq] at hbound
    have hP1 : 1 ≤ P := Finset.one_le_prod₀
      (fun _ _ => le_add_of_nonneg_right (by positivity))
    have hy1 : 1 ≤ 1 + 1 / (k : ℝ) := le_add_of_nonneg_right (by positivity)
    have hy2 : 1 + 1 / (k : ℝ) ≤ 2 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have := (div_le_one hkpos).mpr this
      linarith
    refine ⟨1 + 1 / (k : ℝ), Or.inr ⟨k, hk, rfl⟩, ?_⟩
    rw [hr, abs_of_nonneg (by nlinarith)]
    calc
      (1 + 1 / (k : ℝ)) * P - (1 + 1 / (k : ℝ)) =
          (1 + 1 / (k : ℝ)) * (P - 1) := by ring
      _ ≤ (1 + 1 / (k : ℝ)) * (E - 1) := by gcongr
      _ ≤ 2 * (E - 1) := mul_le_mul_of_nonneg_right hy2 (by linarith)
  · have hsmall : ∀ q ∈ (n + 1).primeFactors, (q : ℝ) ≤ Real.sqrt (n + 1) := by
      intro q hq
      exact le_of_not_gt (fun h => hlarge ⟨q, hq, h⟩)
    have hb := small_prime_product_bound n (Finset.Subset.refl _) hsmall
    rw [← factorialDivisorRatio_prod] at hb
    refine ⟨1, Or.inl rfl, ?_⟩
    rw [abs_of_nonneg (by linarith [factorialDivisorRatio_ge_one n])]
    change factorialDivisorRatio n - 1 ≤ 2 * (E - 1)
    linarith

private lemma cluster_subset_staircase :
    {x : ℝ | MapClusterPt x atTop factorialDivisorRatio} ⊆ limitPointSet := by
  intro x hx
  obtain ⟨φ, hφlim, hφtop⟩ := hx.exists_seq_tendsto
  choose y hy hbound using ratio_approximates_staircase
  have hdiff : Tendsto (fun n => factorialDivisorRatio (φ n) - y (φ n)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero (fun _ => abs_nonneg _) (fun n => hbound (φ n))
    exact small_prime_error_tendsto.comp hφtop
  have hyLim : Tendsto (fun n => y (φ n)) atTop (nhds x) := by
    have h := hφlim.sub hdiff
    simpa only [Function.comp_def, sub_sub_cancel, sub_zero] using h
  exact staircase_closed.mem_of_tendsto hyLim (Eventually.of_forall (fun n => hy (φ n)))

end Helpers

/--
**Limit points of $\tau((n+1)!)/\tau(n!)$.**

The statement that, with $\tau(n)$ the number of divisors of $n$, the limit points of
$\tau((n+1)!)/\tau(n!)$ are exactly $1$ and the numbers $1 + 1/k$ for $k \ge 1$. The Erdős Problems
record for Problem 419 records that "Mehtaab Sawhney has shared the following simple argument that
proves that the above limit points are in fact the only ones", adding that this "had already been
proved, with essentially the same argument, by Erdős, Graham, Ivić, and Pomerance [EGIP96]"
(erdosproblems.com/419, page read 10 December 2026, in a stored copy of 28 November 2026).

Source: Erdos Problems #419, https://www.erdosproblems.com/419; formal-conjectures erdos_419,
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/419.lean.
Moved from `OpenConjectures/NumberTheory/ErdosProblem419`.
-/
public theorem conjecture_holds : conjecture := by
  exact Set.Subset.antisymm cluster_subset_staircase staircase_subset_cluster

end MathlibExt.NumberTheory.ErdosProblem419Wanted
