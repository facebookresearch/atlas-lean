/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import MathlibExt.NumberTheory.ErdosProblem851.PrimeProduct
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

/-! # Reciprocal totients of squarefree moduli of bounded order -/

namespace MathlibExt.NumberTheory.Romanoff

open Finset

/-- **Reciprocal totient of a squarefree integer.** For squarefree $d$,
$1/\varphi(d)=\prod_{p\mid d}1/(p-1)$, including the empty product at $d=1$. -/
public theorem totient_inv_eq_prod {d : ℕ} (hd : Squarefree d) :
    (d.totient : ℝ)⁻¹ = ∏ p ∈ d.primeFactors, (((p - 1 : ℕ) : ℝ)⁻¹) := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hd,
    Nat.div_self (Nat.pos_of_ne_zero hd.ne_zero), one_mul, Nat.cast_prod, prod_inv_distrib]

private theorem sum_totient_inv_le {s : Finset ℕ} {n : ℕ} (hn : n ≠ 0)
    (hs : ∀ d ∈ s, Squarefree d ∧ d ∣ n) :
    ∑ d ∈ s, (d.totient : ℝ)⁻¹ ≤ ∏ p ∈ n.primeFactors, ((p : ℝ) / (p - 1 : ℝ)) := by
  let w (t : Finset ℕ) := ∏ p ∈ t, (((p - 1 : ℕ) : ℝ)⁻¹)
  have hi : Set.InjOn Nat.primeFactors (s : Set ℕ) := by
    intro a ha b hb he
    rw [← Nat.prod_primeFactors_of_squarefree (hs a ha).1, ← Nat.prod_primeFactors_of_squarefree
      (hs b hb).1, he]
  calc
    _ = ∑ d ∈ s, w d.primeFactors := sum_congr rfl fun d hd ↦ totient_inv_eq_prod (hs d hd).1
    _ = ∑ t ∈ s.image Nat.primeFactors, w t := (sum_image hi).symm
    _ ≤ ∑ t ∈ n.primeFactors.powerset, w t := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro t ht
        obtain ⟨d, hd, rfl⟩ := mem_image.mp ht
        exact mem_powerset.mpr (Nat.primeFactors_mono (hs d hd).2 hn)
      · intro t _ _
        exact prod_nonneg fun _ _ ↦ by positivity
    _ = ∏ p ∈ n.primeFactors, (1 + (((p - 1 : ℕ) : ℝ)⁻¹)) := (prod_one_add _).symm
    _ = _ := by
      apply prod_congr rfl
      intro p hp
      have h := (Nat.prime_of_mem_primeFactors hp).one_lt
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hpos : (1 : ℝ) < p := by exact_mod_cast h
      field_simp
      ring

/-- **Order criterion for Mersenne divisibility.** For natural $d,h$, the integer $d$ divides
$2^h-1$ if and only if the multiplicative order of $2$ modulo $d$ divides $h$. The order
is taken to be zero when no positive power is one. -/
public theorem dvd_mersenne_iff {d h : ℕ} : d ∣ 2 ^ h - 1 ↔ orderOf (2 : ZMod d) ∣ h := by
  rw [← Nat.modEq_iff_dvd' (Nat.one_le_two_pow), ← ZMod.natCast_eq_natCast_iff,
    Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, eq_comm, orderOf_dvd_iff_pow_eq_one]

private def mersenneProduct (X : ℕ) : ℕ := ∏ i ∈ range X, (2 ^ (i + 1) - 1)

private theorem mersenneProduct_pos (X : ℕ) : 0 < mersenneProduct X := by
  apply prod_pos
  intro i _
  exact Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (by omega))

private theorem mersenneProduct_le (X : ℕ) : mersenneProduct X ≤ 2 ^ (X * X) := by
  calc
    _ ≤ ∏ _i ∈ range X, 2 ^ X := by
      apply prod_le_prod
      intro i hi
      exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (mem_range.mp hi))
    _ = _ := by rw [prod_const, card_range, pow_mul]

/-- **Logarithmic mass of moduli of bounded order.** For an absolute $C>0$ and every $X\ge 2$,
any finite set of squarefree integers $d$ with $1\le \operatorname{ord}_d(2)\le X$ has
$\sum_d1/\varphi(d)\le C\log X$. -/
public theorem sum_inv_totient_small_order : ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ), 2 ≤ X →
    ∀ s : Finset ℕ, (∀ d ∈ s, Squarefree d ∧ orderOf (2 : ZMod d) ∈ Icc 1 X) →
      ∑ d ∈ s, (d.totient : ℝ)⁻¹ ≤ C * Real.log X := by
  obtain ⟨C, hC, hprod⟩ := prod_primeFactors_le_log
  refine ⟨2 * C, by positivity, ?_⟩
  intro X hX s hs
  have h0 := (mersenneProduct_pos X).ne'
  refine (sum_totient_inv_le h0 (fun d hd ↦ ⟨(hs d hd).1, ?_⟩)).trans ?_
  · obtain ⟨hlo, hhi⟩ := mem_Icc.mp (hs d hd).2
    let h := orderOf (2 : ZMod d)
    have hsucc : h - 1 + 1 = h := Nat.sub_add_cancel hlo
    have hmem : h - 1 ∈ range X := mem_range.mpr (by dsimp [h]; omega)
    exact ((dvd_mersenne_iff (d := d) (h := h)).mpr dvd_rfl).trans (by
      have hh := dvd_prod_of_mem (fun i : ℕ ↦ (2 : ℕ) ^ (i + 1) - 1) hmem
      change 2 ^ (h - 1 + 1) - 1 ∣ mersenneProduct X at hh
      rwa [hsucc] at hh)
  · refine (hprod h0 (by nlinarith : 2 ≤ X * X) (mersenneProduct_le X)).trans ?_
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    linarith

end MathlibExt.NumberTheory.Romanoff
