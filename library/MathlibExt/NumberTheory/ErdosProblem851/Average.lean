/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ErdosProblem851.Convergence
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

/-! # Mean of the large-prime Euler factors of Mersenne numbers -/

namespace MathlibExt.NumberTheory.Romanoff

open Finset Filter

/-- **Large-prime correction factor.** For natural numbers $n,y$, this is the product of
$1+1/(p-1)$ over the distinct primes $p>y$ dividing $n$, with empty product $1$ at $n=0$. -/
@[expose] public noncomputable def correction (y n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors with y < p, (1 + (((p - 1 : ℕ) : ℝ)⁻¹))

private theorem correction_le_sum {y n H : ℕ} (hn : n ≠ 0) (hle : n ≤ H) :
    correction y n ≤ 1 + ∑ d ∈ (Ioc y H).filter (fun d ↦ Squarefree d ∧ d ∣ n),
      (d.totient : ℝ)⁻¹ := by
  classical
  let s := n.primeFactors.filter (y < ·)
  let sets := s.powerset.erase ∅
  let P (u : Finset ℕ) := ∏ p ∈ u, p
  let w (u : Finset ℕ) := ∏ p ∈ u, (((p - 1 : ℕ) : ℝ)⁻¹)
  have hset {u : Finset ℕ} (hu : u ∈ sets) : u ⊆ s := mem_powerset.mp (mem_erase.mp hu).2
  have hprime {u : Finset ℕ} (hu : u ∈ sets) : ∀ p ∈ u, Nat.Prime p := fun p hp ↦
    Nat.prime_of_mem_primeFactors (mem_filter.mp (hset hu hp)).1
  have hpf {u : Finset ℕ} (hu : u ∈ sets) : (P u).primeFactors = u :=
    Nat.primeFactors_prod (hprime hu)
  have hsq {u : Finset ℕ} (hu : u ∈ sets) : Squarefree (P u) := by
    simpa only [hpf hu] using Nat.squarefree_prod_primeFactors (P u)
  have hinj : Set.InjOn P (sets : Set (Finset ℕ)) := by
    intro a ha b hb he
    rw [← hpf ha, ← hpf hb, he]
  rw [correction, prod_one_add]
  change ∑ t ∈ s.powerset, w t ≤ _
  rw [← sum_erase_add _ _ (empty_mem_powerset s), add_comm]
  have hw : w ∅ = 1 := prod_empty
  rw [hw]
  apply add_le_add_right
  apply sum_le_sum_of_injOn P hinj
  · intro d hd
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hd
    have hdvd := (prod_dvd_prod_of_subset u n.primeFactors id
      ((hset hu).trans (filter_subset ..))).trans (Nat.prod_primeFactors_dvd n)
    obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.mpr (mem_erase.mp hu).1
    have hpP : p ≤ P u := Nat.le_of_dvd (Nat.pos_of_ne_zero (hsq hu).ne_zero)
      (dvd_prod_of_mem id hp)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_filter.mp (hset hu hp)).2.trans_le hpP,
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd).trans hle⟩, hsq hu, hdvd⟩
  · intro u hu
    rw [totient_inv_eq_prod (hsq hu), hpf hu]
  · intro d _ _
    positivity

private theorem divisor_average (L d : ℕ) :
    ∑ i ∈ range L, (if Squarefree d ∧ d ∣ 2 ^ (i + 1) - 1 then (d.totient : ℝ)⁻¹ else 0) ≤
      L * weight d := by
  classical
  by_cases h : Squarefree d
  · simp only [h, true_and, dvd_mersenne_iff, weight, ite_true, ← sum_filter, sum_const,
      nsmul_eq_mul, Nat.card_multiples]
    apply le_trans (mul_le_mul_of_nonneg_right Nat.cast_div_le (by positivity))
    exact le_of_eq (by ring)
  · simp [h, weight]

private theorem sum_weight_le_tail (y H : ℕ) :
    ∑ d ∈ Ioc y H, weight d ≤ ∑' k : ℕ, weight (k + (y + 1)) := by
  let t := (Ioc y H).image (· - (y + 1))
  have h : Set.InjOn (· - (y + 1)) (Ioc y H : Finset ℕ) := by
    intro a ha b hb he
    have ha' := (mem_Ioc.mp ha).1
    have hb' := (mem_Ioc.mp hb).1
    change a - (y + 1) = b - (y + 1) at he
    omega
  have he : ∑ k ∈ t, weight (k + (y + 1)) = ∑ d ∈ Ioc y H, weight d := by
    rw [show t = _ from rfl, sum_image h]
    apply sum_congr rfl
    intro d hd
    rw [Nat.sub_add_cancel (mem_Ioc.mp hd).1]
  rw [← he]
  apply ((summable_nat_add_iff _).mpr summable_weight).sum_le_tsum
  intro k _
  simp only [weight]
  split <;> positivity

/-- **Average correction for Mersenne numbers.** For all natural cutoffs $y,L$, the sum of
$\prod_{p\mid 2^m-1,\ p>y}(1+1/(p-1))$ for $1\le m\le L$ is bounded by $L$ times one plus
$L$ times the tail of the squarefree Romanoff series over $d>y$. -/
public theorem sum_correction_le (y L : ℕ) :
    ∑ i ∈ range L, correction y (2 ^ (i + 1) - 1) ≤
      L * (1 + ∑' k : ℕ, weight (k + (y + 1))) := by
  classical
  let H := 2 ^ L
  calc
    _ ≤ ∑ i ∈ range L, (1 + ∑ d ∈ Ioc y H,
          if Squarefree d ∧ d ∣ 2 ^ (i + 1) - 1 then (d.totient : ℝ)⁻¹ else 0) := by
      apply sum_le_sum
      intro i hi
      rw [← sum_filter]
      apply correction_le_sum
      · exact (Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (by omega))).ne'
      · exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (mem_range.mp hi))
    _ = L + ∑ d ∈ Ioc y H, ∑ i ∈ range L,
          if Squarefree d ∧ d ∣ 2 ^ (i + 1) - 1 then (d.totient : ℝ)⁻¹ else 0 := by
      rw [sum_add_distrib, sum_comm (s := range L) (t := Ioc y H)]
      simp
    _ ≤ L + ∑ d ∈ Ioc y H, L * weight d := by
      apply add_le_add_right (sum_le_sum (fun d _ ↦ divisor_average L d))
    _ ≤ _ := by
      rw [← mul_sum, mul_add, mul_one]
      gcongr
      exact sum_weight_le_tail y H

/-- **Uniform large-prime mean bound.** For each $\varepsilon>0$, some cutoff $y$ makes the sum
of the correction factors for $2^m-1$, $1\le m\le L$, at most $(1+\varepsilon)L$ for every $L$. -/
public theorem exists_cutoff_sum_correction_le (ε : ℝ) (hε : 0 < ε) :
    ∃ y : ℕ, ∀ L : ℕ, ∑ i ∈ range L, correction y (2 ^ (i + 1) - 1) ≤ L * (1 + ε) := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp ((tendsto_sum_nat_add weight).eventually_lt_const hε)
  refine ⟨k, fun L ↦ (sum_correction_le k L).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (by linarith [hk (k + 1) (by omega)]) (by positivity)

end MathlibExt.NumberTheory.Romanoff
