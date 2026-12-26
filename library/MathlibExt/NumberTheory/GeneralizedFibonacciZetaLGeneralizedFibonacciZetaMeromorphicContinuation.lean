/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GeneralizedFibonacciZeta
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Lagrange
import MathlibExt.InformationTheory.MethodOfTypes
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Meromorphic continuation and residues of the ℓ-generalized Fibonacci zeta function

This module proves `MetaMathlibExt.lGeneralizedFibonacciZeta_meromorphicContinuation` and
`MetaMathlibExt.lGeneralizedFibonacciZeta_residue`.

The continuation built here is, near each point, a series holomorphic there plus finitely many
geometric layers, with one term for each word over the roots other than `α`. At a point `s₀`,
`(s - s₀) f(s)` tends to the sum, over the words whose denominators vanish at `s₀`, of their
amplitudes divided by `log α`. Such a word puts `s₀` at the possible pole indexed by its
multiplicities, so under the uniqueness hypothesis only the words with multiplicities `κ`
contribute, and there are `k! / ∏ κ(β)!` of them
(`MathlibExt.InformationTheory.MethodOfTypes.card_typeClass_mul_prod_factorial`). The
coefficients of the root expansion `F(j + 1) = ∑ c(β) β ^ j` are the Dresden–Du coefficients:
with `P` the characteristic polynomial, the Lagrange weight of a root `β` is `1 / P'(β)`
(`Lagrange.eval_nodal_derivative_eval_node_eq`), and differentiating
`P(X) (X - 1) = X ^ (ℓ + 1) - 2 X ^ ℓ + 1` at `β` gives
`β ^ (ℓ - 1) / P'(β) = (β - 1) / (2 + (ℓ + 1) (β - 2))`. The possible poles are countable and
only finitely many lie in each bounded set, so their complement is open and connected, and by
the identity theorem every function as in the statement agrees with the continuation off them.

The residue computation and its proof are derived here.

Source: Nabin Kumar Meher and Dilip Kumar Sahoo, *Analytic Continuation of the
ℓ-Generalized Fibonacci Zeta Function*, INTEGERS 24 (2024), Article A85, Theorem 1 (residue
formula) (not read; unverified).
-/

namespace MetaMathlibExt

@[expose] public section

open Filter Complex Finset
open scoped BigOperators Topology

section Helpers

open Polynomial

private lemma characteristic_degree (ℓ : ℕ) :
    (lGeneralizedFibonacciCharacteristic ℓ).degree = ℓ := by
  have h : (∑ i ∈ range ℓ, (X : ℂ[X]) ^ i).degree < ℓ :=
    (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_natCast ℓ)).mpr
      fun i hi => by simpa using (Finset.mem_range.mp hi))
  rw [lGeneralizedFibonacciCharacteristic, degree_sub_eq_left_of_degree_lt]
  · simp
  · simpa using h

private lemma characteristic_ne_zero (ℓ : ℕ) :
    lGeneralizedFibonacciCharacteristic ℓ ≠ 0 := by
  intro h
  have := characteristic_degree ℓ
  simp [h] at this

private lemma mem_characteristic_roots {ℓ : ℕ} {z : ℂ} :
    z ∈ (lGeneralizedFibonacciCharacteristic ℓ).roots ↔
      z ^ ℓ = ∑ i ∈ range ℓ, z ^ i := by
  rw [mem_roots (characteristic_ne_zero ℓ), IsRoot.def]
  simp [lGeneralizedFibonacciCharacteristic, eval_finsetSum, sub_eq_zero]

private lemma root_ne_zero {ℓ : ℕ} (hℓ : 0 < ℓ) {z : ℂ}
    (hz : z ^ ℓ = ∑ i ∈ range ℓ, z ^ i) : z ≠ 0 := by
  rintro rfl
  have hh : (∑ i ∈ range ℓ, (0 : ℂ) ^ i) = 1 := by
    rw [sum_eq_single 0]
    · simp
    · intro i _ hi
      simp [zero_pow hi]
    · simp [hℓ]
  simp [hh, zero_pow hℓ.ne'] at hz

private lemma root_inv_sum {ℓ : ℕ} {z : ℂ} (hz : z ^ ℓ = ∑ i ∈ range ℓ, z ^ i)
    (hn : z ≠ 0) : ∑ i ∈ range ℓ, z⁻¹ ^ (i + 1) = 1 := by
  apply (mul_left_inj' (pow_ne_zero ℓ hn)).mp
  calc
    _ = ∑ i ∈ range ℓ, z ^ (ℓ - 1 - i) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      calc
        _ = z⁻¹ ^ (i + 1) * (z ^ (i + 1) * z ^ (ℓ - 1 - i)) := by
          rw [← pow_add, show i + 1 + (ℓ - 1 - i) = ℓ by omega]
        _ = _ := by rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hn, one_pow, one_mul]
    _ = ∑ i ∈ range ℓ, z ^ i := sum_range_reflect (fun i => z ^ i) ℓ
    _ = 1 * z ^ ℓ := by rw [one_mul, hz]

private lemma other_root_norm_lt {ℓ : ℕ} (hℓ : 0 < ℓ) {α : ℝ} (hα : 1 < α)
    (ha : (α : ℂ) ^ ℓ = ∑ i ∈ range ℓ, (α : ℂ) ^ i) {z : ℂ}
    (hz : z ^ ℓ = ∑ i ∈ range ℓ, z ^ i) (hne : z ≠ (α : ℂ)) : ‖z‖ < α := by
  by_contra! h
  have hα0 : 0 < α := by positivity
  have hz0 := root_ne_zero hℓ hz
  have hp := root_inv_sum ha (ofReal_ne_zero.mpr hα0.ne')
  have hq := root_inv_sum hz hz0
  have hp' : ∑ i ∈ range ℓ, α⁻¹ ^ (i + 1) = 1 := by
    exact_mod_cast hp
  have hterm (i : ℕ) : (z⁻¹ ^ (i + 1)).re ≤ α⁻¹ ^ (i + 1) := by
    calc
      _ ≤ ‖z⁻¹ ^ (i + 1)‖ := re_le_norm _
      _ = ‖z‖⁻¹ ^ (i + 1) := by rw [norm_pow, norm_inv]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (inv_anti₀ hα0 h) _
  have heq : (z⁻¹).re = α⁻¹ := by
    apply le_antisymm (by simpa using hterm 0)
    by_contra! hc
    have hh := sum_lt_sum (fun i _ => hterm i)
      ⟨0, mem_range.mpr hℓ, by simpa using hc⟩
    have hs : (∑ i ∈ range ℓ, (z⁻¹ ^ (i + 1)).re) = 1 := by
      change (∑ i ∈ range ℓ, reAddGroupHom (z⁻¹ ^ (i + 1))) = 1
      rw [← map_sum, hq]
      rfl
    rw [hp', hs] at hh
    simp at hh
  have hni : ‖z⁻¹‖ ≤ α⁻¹ := by rw [norm_inv]; exact inv_anti₀ hα0 h
  have him : (z⁻¹).im = 0 :=
    abs_re_eq_norm.mp (by
      rw [heq, abs_of_nonneg (by positivity)]
      exact (le_antisymm hni (heq ▸ re_le_norm (z⁻¹))).symm)
  apply hne
  have hh : z⁻¹ = ((α : ℂ)⁻¹) := by
    rw [← Complex.ofReal_inv]
    exact Complex.ext (by simpa using heq) (by simpa using him)
  simpa using congrArg Inv.inv hh

private lemma characteristic_trinomial (ℓ : ℕ) :
    (lGeneralizedFibonacciCharacteristic ℓ) * (X - 1) =
      X ^ (ℓ + 1) - C (2 : ℂ) * X ^ ℓ + 1 := by
  rw [lGeneralizedFibonacciCharacteristic, sub_mul, geom_sum_mul, pow_succ]
  simp only [map_ofNat]
  ring

-- A repeated root of the characteristic polynomial would be a positive real root.
private lemma characteristic_simple {ℓ : ℕ} (hℓ : 0 < ℓ) {z : ℂ}
    (hz : IsRoot (lGeneralizedFibonacciCharacteristic ℓ) z) :
    ¬ IsRoot (lGeneralizedFibonacciCharacteristic ℓ).derivative z := by
  have he := mem_characteristic_roots.mp ((mem_roots (characteristic_ne_zero ℓ)).mpr hz)
  have hz0 := root_ne_zero hℓ he
  intro hd
  have hd' := congrArg (fun Q : ℂ[X] => Q.derivative.eval z) (characteristic_trinomial ℓ)
  simp only [derivative_mul, eval_add, eval_mul, IsRoot.def] at hd' hz hd
  rw [hz, hd] at hd'
  simp only [zero_mul, add_zero, derivative_add, derivative_sub, derivative_one,
    derivative_X_pow, derivative_C_mul, eval_sub, eval_mul, eval_C, eval_X, eval_pow,
    eval_zero, Nat.cast_add, Nat.cast_one] at hd'
  have hlin : ((ℓ : ℂ) + 1) * z = 2 * (ℓ : ℂ) := by
    have hpow : z ^ (ℓ - 1) ≠ 0 := pow_ne_zero _ hz0
    have hh : z ^ ℓ = z ^ (ℓ - 1) * z := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ ℓ)]
    simp only [Nat.add_sub_cancel] at hd'
    rw [hh] at hd'
    apply (mul_left_inj' hpow).mp
    linear_combination -hd'
  have hl : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hzpos : ∃ x : ℝ, 0 < x ∧ z = (x : ℂ) := by
    refine ⟨2 * (ℓ : ℝ) / ((ℓ : ℝ) + 1), by positivity, ?_⟩
    push_cast
    apply (eq_div_iff (by exact_mod_cast (show (ℓ : ℝ) + 1 ≠ 0 by positivity))).mpr
    simpa only [mul_comm z] using hlin
  obtain ⟨x, hx, rfl⟩ := hzpos
  have hp : x ^ ℓ = ∑ i ∈ range ℓ, x ^ i := by exact_mod_cast he
  simp only [lGeneralizedFibonacciCharacteristic, derivative_sub, derivative_sum,
    derivative_X_pow, eval_sub, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
    sub_eq_zero] at hd
  have hdR : (ℓ : ℝ) * x ^ (ℓ - 1) = ∑ i ∈ range ℓ, (i : ℝ) * x ^ (i - 1) := by
    exact_mod_cast hd
  have hm (i : ℕ) : (i : ℝ) * x ^ (i - 1) * x = i * x ^ i := by
    cases i with
    | zero => simp
    | succ i => simp [mul_assoc, ← pow_succ]
  have hdR' := congrArg (· * x) hdR
  simp only [sum_mul, hm, hp, mul_sum] at hdR'
  have hlt : ∑ i ∈ range ℓ, (i : ℝ) * x ^ i < ∑ i ∈ range ℓ, (ℓ : ℝ) * x ^ i := by
    apply sum_lt_sum
    · intro i hi
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_range.mp hi).le) (by positivity)
    · exact ⟨0, mem_range.mpr hℓ, by simpa using hl⟩
  linarith

private lemma characteristic_card (ℓ : ℕ) (hℓ : 0 < ℓ) :
    (lGeneralizedFibonacciCharacteristic ℓ).roots.toFinset.card = ℓ := by
  let P := lGeneralizedFibonacciCharacteristic ℓ
  have hs : P.Splits := IsAlgClosed.splits _
  have hnd : P.roots.Nodup := by
    apply Multiset.nodup_iff_count_le_one.mpr
    intro z
    rw [count_roots]
    by_contra! h
    obtain ⟨hz, hd⟩ := (one_lt_rootMultiplicity_iff_isRoot
      (characteristic_ne_zero ℓ)).mp h
    exact characteristic_simple hℓ hz hd
  rw [Multiset.toFinset_card_of_nodup hnd, ← hs.natDegree_eq_card_roots]
  exact natDegree_eq_of_degree_eq_some (characteristic_degree ℓ)


private lemma recurrence_nonneg {ℓ : ℕ} {F : ℤ → ℤ}
    (hF : IsLGeneralizedFibonacci ℓ F) (n : ℤ) (hn : 2 - (ℓ : ℤ) ≤ n) :
    0 ≤ F n := by
  obtain h | rfl | h := lt_trichotomy n 1
  · simp [hF.1 n hn h]
  · simp [hF.2.1]
  · rw [hF.2.2 n h]
    apply sum_nonneg
    intro i hi
    have hi' := mem_range.mp hi
    exact recurrence_nonneg hF _ (by omega)
termination_by n.toNat
decreasing_by omega

private noncomputable def rootWeight (R : Finset ℂ) (β : ℂ) : ℂ :=
  (∏ γ ∈ R.erase β, (β - γ))⁻¹

private lemma rootWeight_ne_zero {R : Finset ℂ} (β : ℂ) : rootWeight R β ≠ 0 := by
  apply inv_ne_zero
  exact prod_ne_zero_iff.mpr fun γ hγ => sub_ne_zero.mpr (ne_of_mem_erase hγ).symm

private lemma recurrence_root_sum {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {F : ℤ → ℤ}
    (hF : IsLGeneralizedFibonacci ℓ F) (n : ℕ) :
    (F ((n : ℤ) + 2 - (ℓ : ℤ)) : ℂ) =
      ∑ β ∈ (lGeneralizedFibonacciCharacteristic ℓ).roots.toFinset,
        rootWeight (lGeneralizedFibonacciCharacteristic ℓ).roots.toFinset β * β ^ n := by
  let R := (lGeneralizedFibonacciCharacteristic ℓ).roots.toFinset
  change _ = ∑ β ∈ R, rootWeight R β * β ^ n
  have hR : R.card = ℓ := characteristic_card ℓ (by omega)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < ℓ
    -- Interpolation gives the initial values by taking the top coefficient.
    · have hp : (X ^ n : ℂ[X]).degree < R.card := by
        rw [degree_X_pow, hR]
        exact_mod_cast hn
      have hh := Lagrange.coeff_eq_sum (fun _ _ _ _ h => h : Set.InjOn id (R : Set ℂ)) hp
      simp only [hR, coeff_X_pow, eval_pow, eval_X, id_eq] at hh
      have hsum : (∑ β ∈ R, rootWeight R β * β ^ n) =
        ∑ β ∈ R, β ^ n / ∏ γ ∈ R.erase β, (β - γ) := by
        simp only [rootWeight, div_eq_mul_inv, mul_comm]
      rw [hsum, ← hh]
      · split_ifs with heq
        · have hn' : (n : ℤ) + 2 - (ℓ : ℤ) = 1 := by omega
          simp [hn', hF.2.1]
        · rw [hF.1 _ (by omega) (by omega), Int.cast_zero]
    · let m := n - ℓ
      have hm : m + ℓ = n := by dsimp [m]; omega
      have hshift (i : ℕ) (hi : i ∈ range ℓ) :
          (n : ℤ) + 2 - (ℓ : ℤ) - 1 - (i : ℤ) =
            ((m + (ℓ - 1 - i) : ℕ) : ℤ) + 2 - (ℓ : ℤ) := by
        have hi' := mem_range.mp hi
        omega
      rw [hF.2.2 _ (by omega), Int.cast_sum]
      calc
        _ = ∑ i ∈ range ℓ, ∑ β ∈ R, rootWeight R β * β ^ (m + (ℓ - 1 - i)) := by
          apply sum_congr rfl
          intro i hi
          have hi' := mem_range.mp hi
          rw [hshift i hi, ih _ (by omega)]
        _ = ∑ β ∈ R, rootWeight R β * β ^ n := by
          rw [sum_comm]
          apply sum_congr rfl
          intro β hβ
          rw [sum_range_reflect (fun i => rootWeight R β * β ^ (m + i)), ← hm, pow_add,
            mem_characteristic_roots.mp (Multiset.mem_toFinset.mp hβ), mul_sum, mul_sum]
          exact sum_congr rfl fun i _ => by rw [pow_add]

-- The Lagrange weight of a root `β`, times `β ^ (ℓ - 1)`, is the Dresden–Du coefficient of `β`.
private lemma rootWeight_mul_pow_eq_coefficient {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {β : ℂ}
    (hβ : β ∈ (lGeneralizedFibonacciCharacteristic ℓ).roots.toFinset) :
    rootWeight (lGeneralizedFibonacciCharacteristic ℓ).roots.toFinset β * β ^ (ℓ - 1) =
      lGeneralizedFibonacciCoefficient ℓ β := by
  set P := lGeneralizedFibonacciCharacteristic ℓ with hP
  set R := P.roots.toFinset with hR
  have hroot : IsRoot P β :=
    (mem_roots (characteristic_ne_zero ℓ)).mp (Multiset.mem_toFinset.mp hβ)
  have hβ0 : β ≠ 0 := root_ne_zero (by omega) (mem_characteristic_roots.mp
    (Multiset.mem_toFinset.mp hβ))
  -- `P` is the nodal polynomial of its distinct roots, so its derivative at `β` is the product
  -- of the differences to the other roots
  have hnodal : P = Lagrange.nodal R id := by
    have hmonic : P.Monic := by
      rw [hP, lGeneralizedFibonacciCharacteristic]
      apply monic_X_pow_sub
      exact (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_natCast ℓ)).mpr
        fun i hi => by simpa using (Finset.mem_range.mp hi))
    have hnd : P.roots.Nodup := by
      apply Multiset.nodup_iff_count_le_one.mpr
      intro z
      rw [count_roots]
      by_contra! h
      obtain ⟨hz, hd⟩ := (one_lt_rootMultiplicity_iff_isRoot
        (characteristic_ne_zero ℓ)).mp h
      exact characteristic_simple (by omega) hz hd
    simpa [hR, Lagrange.nodal_eq, Finset.prod_eq_multiset_prod,
      Multiset.dedup_eq_self.mpr hnd] using (IsAlgClosed.splits P).eq_prod_roots_of_monic hmonic
  have hderiv : eval β (derivative P) = ∏ γ ∈ R.erase β, (β - γ) := by
    have h := Lagrange.eval_nodal_derivative_eval_node_eq (s := R) (v := id) hβ
    rw [← hnodal, Lagrange.eval_nodal] at h
    exact h
  have hsimple : eval β (derivative P) ≠ 0 := characteristic_simple (by omega) hroot
  -- differentiate `P (X - 1) = X ^ (ℓ + 1) - 2 X ^ ℓ + 1` at `β`
  have hd' := congrArg (fun Q : ℂ[X] => Q.derivative.eval β) (characteristic_trinomial ℓ)
  simp only [derivative_mul, eval_add, eval_mul, IsRoot.def] at hd' hroot
  rw [hroot] at hd'
  simp only [add_zero, derivative_add, derivative_sub, derivative_one, derivative_X_pow,
    derivative_C_mul, eval_sub, eval_mul, eval_C, eval_X, eval_pow, Nat.cast_add, Nat.cast_one,
    derivative_X, sub_zero, eval_one, mul_one] at hd'
  have hpow : β ^ ℓ = β * β ^ (ℓ - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ ℓ)]
  simp only [Nat.add_sub_cancel] at hd'
  rw [hpow] at hd'
  -- `P'(β) (β - 1) = β ^ (ℓ - 1) ((ℓ + 1) β - 2 ℓ)`
  have hkey : eval β (derivative P) * (β - 1) =
      β ^ (ℓ - 1) * (2 + ((ℓ : ℂ) + 1) * (β - 2)) := by
    linear_combination hd'
  have hβ1 : β - 1 ≠ 0 := by
    intro h1
    have hb : β = 1 := sub_eq_zero.mp h1
    rw [h1, mul_zero, hb, one_pow, one_mul] at hkey
    have : (2 : ℂ) + ((ℓ : ℂ) + 1) * (1 - 2) = 1 - ℓ := by ring
    rw [this] at hkey
    have hl' : (ℓ : ℝ) = 1 := by
      have := congrArg Complex.re hkey
      simp at this
      linarith
    have : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    linarith
  have hden : (2 + ((ℓ : ℂ) + 1) * (β - 2)) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hkey
    exact mul_ne_zero hsimple hβ1 hkey
  rw [rootWeight, ← hderiv, lGeneralizedFibonacciCoefficient, inv_mul_eq_div,
    div_eq_div_iff hsimple hden]
  linear_combination -hkey

private lemma recurrence_dominant {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {F : ℤ → ℤ}
    (hF : IsLGeneralizedFibonacci ℓ F) {α : ℝ} (hα : 1 < α)
    (ha : α ^ ℓ = ∑ i ∈ range ℓ, α ^ i) :
    ∃ d : ℝ, 0 < d ∧ (d : ℂ) = lGeneralizedFibonacciCoefficient ℓ (α : ℂ) ∧
      ∀ j : ℕ, (F ((j : ℤ) + 1) : ℂ) = (d : ℂ) * (α : ℂ) ^ j +
        ∑ β ∈ lGeneralizedFibonacciOtherRoots ℓ α,
          lGeneralizedFibonacciCoefficient ℓ β * β ^ j := by
  let R := (lGeneralizedFibonacciCharacteristic ℓ).roots.toFinset
  let B := lGeneralizedFibonacciOtherRoots ℓ α
  let c : ℂ → ℂ := fun β => rootWeight R β * β ^ (ℓ - 1)
  have ha0 : (α : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have ha' : (α : ℂ) ^ ℓ = ∑ i ∈ range ℓ, (α : ℂ) ^ i := by exact_mod_cast ha
  have hmem : (α : ℂ) ∈ R := Multiset.mem_toFinset.mpr (mem_characteristic_roots.mpr ha')
  have hsum (j : ℕ) : (F ((j : ℤ) + 1) : ℂ) = c α * (α : ℂ) ^ j +
      ∑ β ∈ B, c β * β ^ j := by
    have hj : ((ℓ - 1 + j : ℕ) : ℤ) + 2 - (ℓ : ℤ) = (j : ℤ) + 1 := by omega
    change _ = c α * (α : ℂ) ^ j + ∑ β ∈ R.erase (α : ℂ), c β * β ^ j
    rw [add_sum_erase R (fun β => c β * β ^ j) hmem]
    simpa only [hj, c, pow_add, mul_assoc] using recurrence_root_sum hℓ hF (ℓ - 1 + j)
  have hnorm (β : ℂ) (hβ : β ∈ B) : ‖β / (α : ℂ)‖ < 1 := by
    rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < α),
      div_lt_one (by positivity)]
    exact other_root_norm_lt (by omega) hα ha'
      (mem_characteristic_roots.mp (Multiset.mem_toFinset.mp (mem_of_mem_erase hβ)))
      (ne_of_mem_erase hβ)
  have ht : Tendsto (fun j : ℕ => (F ((j : ℤ) + 1) : ℂ) / (α : ℂ) ^ j)
      atTop (𝓝 (c α)) := by
    have h0 : Tendsto (fun j : ℕ => ∑ β ∈ B, c β * (β / (α : ℂ)) ^ j) atTop (𝓝 0) := by
      simpa using (tendsto_finsetSum B fun β hβ =>
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hnorm β hβ)).const_mul (c β))
    have hh := h0.const_add (c α)
    simp only [add_zero] at hh
    refine hh.congr fun j => ?_
    rw [hsum, add_div, sum_div, mul_div_cancel_right₀ _ (pow_ne_zero _ ha0)]
    simp only [div_pow, mul_div_assoc]
  have hpos : 0 ≤ (c α).re := by
    refine ge_of_tendsto (continuous_re.continuousAt.tendsto.comp ht) (Eventually.of_forall ?_)
    intro j
    have hj := recurrence_nonneg hF ((j : ℤ) + 1) (by omega)
    change 0 ≤ ((F ((j : ℤ) + 1) : ℂ) / (α : ℂ) ^ j).re
    rw [← Complex.ofReal_intCast, ← Complex.ofReal_pow, ← Complex.ofReal_div]
    exact div_nonneg (by exact_mod_cast hj) (by positivity)
  have him : (c α).im = 0 := by
    apply tendsto_nhds_unique (continuous_im.continuousAt.tendsto.comp ht)
    convert (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)) using 1
    ext j
    rw [Function.comp_apply, ← Complex.ofReal_intCast, ← Complex.ofReal_pow,
      ← Complex.ofReal_div, ofReal_im]
  have hc : ((c α).re : ℂ) = c α := Complex.ext rfl (by simpa using him.symm)
  have hcoef : ∀ β ∈ R, c β = lGeneralizedFibonacciCoefficient ℓ β :=
    fun β hβ => rootWeight_mul_pow_eq_coefficient hℓ hβ
  have hne : c α ≠ 0 := mul_ne_zero (rootWeight_ne_zero _) (pow_ne_zero _ ha0)
  refine ⟨(c α).re, hpos.lt_of_ne' fun h => hne (by rw [← hc, h, ofReal_zero]),
    by rw [hc, hcoef _ hmem], fun j => ?_⟩
  rw [hc, hsum j]
  congr 1
  exact sum_congr rfl fun β hβ => by rw [hcoef β (mem_of_mem_erase hβ)]


private lemma recurrence_pos {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {F : ℤ → ℤ}
    (hF : IsLGeneralizedFibonacci ℓ F) (j : ℕ) : 0 < F ((j : ℤ) + 1) := by
  induction j with
  | zero => simp [hF.2.1]
  | succ j ih =>
    rw [hF.2.2 _ (by omega)]
    apply lt_of_lt_of_le ih
    convert single_le_sum (f := fun i : ℕ => F (((j + 1 : ℕ) : ℤ) + 1 - 1 - (i : ℤ)))
      (fun i hi => recurrence_nonneg hF _ (by have := mem_range.mp hi; omega))
      (mem_range.mpr (by omega : 0 < ℓ)) using 1
    simp

private lemma choose_step (s : ℂ) (k : ℕ) :
    Ring.choose (-s) (k + 1) = Ring.choose (-s) k * (-s - (k : ℂ)) / (k + 1) := by
  have h := Ring.choose_smul_choose (-s) (n := k + 1) (k := k) (by omega)
  rw [Nat.choose_succ_self_right, ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul, Nat.cast_add,
    Nat.cast_one, Nat.add_sub_cancel_left, Ring.choose_one_right] at h
  exact (eq_div_iff (by exact_mod_cast (Nat.succ_ne_zero k))).mpr (by
    rw [mul_comm]
    exact h)

private lemma differentiable_choose (k : ℕ) :
    Differentiable ℂ (fun (s : ℂ) => Ring.choose (-s) k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp_rw [choose_step]
    exact (ih.mul (differentiable_id.neg.sub_const _)).div_const _

private lemma norm_choose_le {s : ℂ} {M : ℝ} (hM : 1 ≤ M) (hs : ‖s‖ ≤ M) (k : ℕ) :
    ‖Ring.choose (-s) k‖ ≤ M ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [choose_step, norm_div, norm_mul, ← Nat.cast_one, ← Nat.cast_add,
      norm_natCast, Nat.cast_add, Nat.cast_one, div_le_iff₀ (by positivity), pow_succ]
    have h : ‖-s - (k : ℂ)‖ ≤ M * ((k : ℝ) + 1) := by
      calc
        _ ≤ M + k := by simpa using (norm_sub_le (-s) (k : ℂ)).trans (by simpa using hs)
        _ ≤ _ := by nlinarith
    rw [mul_assoc]
    exact mul_le_mul ih h (norm_nonneg _) (by positivity)

private lemma binomial_remainder_bound (s x : ℂ) (N : ℕ) {M : ℝ} (hM : 1 ≤ M)
    (hs : ‖s‖ ≤ M) (hx : M * ‖x‖ ≤ 1 / 2) :
    ‖(1 + x) ^ (-s) - ∑ k ∈ range N, Ring.choose (-s) k * x ^ k‖ ≤
      2 * (M * ‖x‖) ^ N := by
  have hx' : ‖x‖ < 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hM) (norm_nonneg x)]
  have hsum : HasSum (fun k : ℕ => Ring.choose (-s) k * x ^ k) ((1 + x) ^ (-s)) := by
    have hb : x ∈ Metric.eball (0 : ℂ) 1 := by
      rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
      simpa using hx'
    simpa [binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using
      (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := -s)).hasSum hb
  rw [← hsum.tsum_eq, ← hsum.summable.sum_add_tsum_nat_add N, add_sub_cancel_left]
  let r := M * ‖x‖
  have hr : 0 ≤ r := by positivity
  have hr1 : r < 1 := by linarith
  have hbound (j : ℕ) : ‖Ring.choose (-s) (j + N) * x ^ (j + N)‖ ≤ r ^ (j + N) := by
    rw [norm_mul, norm_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right (norm_choose_le hM hs _) (by positivity)
  have hg : Summable (fun j : ℕ => r ^ (j + N)) :=
    (summable_nat_add_iff N).mpr (summable_geometric_of_lt_one hr hr1)
  calc
    _ ≤ ∑' j : ℕ, r ^ (j + N) := by
      exact (norm_tsum_le_tsum_norm (hg.of_nonneg_of_le (fun _ => norm_nonneg _) hbound))
        |>.trans (Summable.tsum_le_tsum hbound
          (hg.of_nonneg_of_le (fun _ => norm_nonneg _) hbound) hg)
    _ = r ^ N * (1 - r)⁻¹ := by
      simp only [pow_add, tsum_mul_right, tsum_geometric_of_lt_one hr hr1]
      exact mul_comm _ _
    _ ≤ _ := by
      rw [mul_comm (2 : ℝ)]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr _)
      rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr hr1)]
      linarith


private noncomputable def taylorTerm (D E : ℂ → ℂ) (u : ℕ → ℂ) (k j : ℕ) (s : ℂ) : ℂ :=
  D s * E s ^ j * (Ring.choose (-s) k * u j ^ k)

private noncomputable def remainder (G : ℕ → ℂ) (D E : ℂ → ℂ) (u : ℕ → ℂ)
    (N j : ℕ) (s : ℂ) : ℂ :=
  G j ^ (-s) - ∑ k ∈ range N, taylorTerm D E u k j s

private lemma differentiable_remainder {G : ℕ → ℂ} (hG : ∀ j, G j ≠ 0)
    {D E : ℂ → ℂ} (hD : Differentiable ℂ D) (hE : Differentiable ℂ E)
    (u : ℕ → ℂ) (N j : ℕ) : Differentiable ℂ (remainder G D E u N j) := by
  apply (differentiable_id.neg.const_cpow (.inl (hG j))).sub
  apply Differentiable.fun_sum
  intro k _
  exact (hD.mul (hE.pow j)).mul ((differentiable_choose k).mul_const _)

private lemma remainder_converges {G : ℕ → ℂ} (hG : ∀ j, G j ≠ 0)
    {D E : ℂ → ℂ} (hD : Differentiable ℂ D) (hE : Differentiable ℂ E)
    {u : ℕ → ℂ} {C q : ℝ} (hC : 0 ≤ C) (hq : 0 < q) (hq' : q < 1)
    (hu : ∀ j, ‖u j‖ ≤ C * q ^ j)
    (hfac : ∀ j s, G j ^ (-s) = D s * E s ^ j * (1 + u j) ^ (-s))
    (N : ℕ) (s : ℂ) (hs : ‖E s‖ * q ^ N < 1) :
    Summable (fun j => remainder G D E u N j s) ∧
      DifferentiableAt ℂ (fun z => ∑' j, remainder G D E u N j z) s := by
  obtain ⟨r, hr, hr'⟩ := exists_between hs
  let M := ‖s‖ + 1
  let K := ‖D s‖ + 1
  -- Bound the Taylor remainder uniformly in a neighborhood of the given point.
  let V : Set ℂ := {z | ‖z‖ < M ∧ ‖D z‖ < K ∧ ‖E z‖ * q ^ N < r}
  have hV : IsOpen V :=
    (isOpen_lt continuous_norm continuous_const).inter
      ((isOpen_lt hD.continuous.norm continuous_const).inter
        (isOpen_lt (hE.continuous.norm.mul continuous_const) continuous_const))
  have hVs : s ∈ V := ⟨by dsimp [M]; linarith, by dsimp [K]; linarith, hr⟩
  have hM : 1 ≤ M := by dsimp [M]; linarith [norm_nonneg s]
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hr0 : 0 ≤ r := le_trans (by positivity : 0 ≤ ‖E s‖ * q ^ N) hr.le
  have hsmall : ∀ᶠ j : ℕ in atTop, M * (C * q ^ j) < 1 / 2 := by
    have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').const_mul C).const_mul M
    apply (tendsto_order.mp ht).2 _ (by simp)
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hsmall
  let A := K * (2 * (M * C) ^ N)
  have hb (j : ℕ) (z : ℂ) (hz : z ∈ V) :
      ‖remainder G D E u N (j + J) z‖ ≤ A * r ^ (j + J) := by
    have hz' : ‖z‖ < M ∧ ‖D z‖ < K ∧ ‖E z‖ * q ^ N < r := hz
    have hMl : 0 ≤ M := by linarith
    have hx := (mul_le_mul_of_nonneg_left (hu (j + J)) hMl).trans
      (hJ _ (by omega)).le
    rw [remainder, hfac]
    simp only [taylorTerm]
    rw [← mul_sum, ← mul_sub, norm_mul, norm_mul, norm_pow]
    calc
      _ ≤ K * ‖E z‖ ^ (j + J) * (2 * (M * ‖u (j + J)‖) ^ N) := by
        gcongr
        · exact hz'.2.1.le
        · exact binomial_remainder_bound z _ N hM hz'.1.le hx
      _ ≤ K * ‖E z‖ ^ (j + J) * (2 * (M * (C * q ^ (j + J))) ^ N) := by
        gcongr
        exact hu _
      _ = A * (‖E z‖ * q ^ N) ^ (j + J) := by
        dsimp [A]
        simp only [mul_pow, ← pow_mul]
        rw [Nat.mul_comm N (j + J)]
        ring
      _ ≤ _ := by
        gcongr
        exact hz'.2.2.le
  have hmajor : Summable (fun j : ℕ => A * r ^ (j + J)) :=
    ((summable_nat_add_iff J).mpr (summable_geometric_of_lt_one hr0 hr')).mul_left A
  have hsummable (z : ℂ) (hz : z ∈ V) : Summable (fun j => remainder G D E u N j z) :=
    (summable_nat_add_iff J).mp (hmajor.of_norm_bounded fun j => hb j z hz)
  have htail : DifferentiableAt ℂ (fun z => ∑' j, remainder G D E u N (j + J) z) s :=
    (Complex.differentiableOn_tsum_of_summable_norm hmajor
      (fun j => (differentiable_remainder hG hD hE u N (j + J)).differentiableOn)
      hV hb).differentiableAt (hV.mem_nhds hVs)
  refine ⟨hsummable s hVs, ?_⟩
  have hprefix : Differentiable ℂ (fun z => ∑ j ∈ range J, remainder G D E u N j z) :=
    Differentiable.fun_sum fun j _ => differentiable_remainder hG hD hE u N j
  apply ((hprefix s).add htail).congr_of_eventuallyEq
  filter_upwards [hV.mem_nhds hVs] with z hz
  exact ((hsummable z hz).sum_add_tsum_nat_add J).symm


private noncomputable def exponentialRatio (L A s : ℂ) : ℂ := exp (A - L * s)

private noncomputable def correction {ι : Type*} [Fintype ι]
    (a b : ι → ℂ) (j : ℕ) : ℂ :=
  ∑ i, a i * exp (b i) ^ j

private noncomputable def wordAmplitude {ι : Type*} (D : ℂ → ℂ) (a : ι → ℂ)
    {k : ℕ} (w : Fin k → ι) (s : ℂ) : ℂ :=
  D s * Ring.choose (-s) k * ∏ i, a (w i)

private noncomputable def wordRate {ι : Type*} (b : ι → ℂ) {k : ℕ} (w : Fin k → ι) : ℂ :=
  ∑ i, b (w i)

private noncomputable def polarLayer {ι : Type*} [Fintype ι] (D : ℂ → ℂ) (L : ℂ)
    (a b : ι → ℂ) (k : ℕ) (s : ℂ) : ℂ :=
  ∑ w : Fin k → ι, wordAmplitude D a w s / (1 - exponentialRatio L (wordRate b w) s)

private lemma ratio_norm_le {ι : Type*} {b : ι → ℂ} {q : ℝ}
    (hb : ∀ i, ‖exp (b i)‖ ≤ q) {k : ℕ} (w : Fin k → ι) (L s : ℂ) :
    ‖exponentialRatio L (wordRate b w) s‖ ≤ ‖exponentialRatio L 0 s‖ * q ^ k := by
  simp only [exponentialRatio, wordRate, sub_eq_add_neg, exp_add, exp_sum,
    zero_add, norm_mul, norm_prod]
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ∏ _ : Fin k, q := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hb (w i))
    _ = _ := by simp

private lemma taylorTerm_sum {ι : Type*} [Fintype ι] (D : ℂ → ℂ) (L : ℂ)
    (a b : ι → ℂ) (k j : ℕ) (s : ℂ) :
    taylorTerm D (exponentialRatio L 0) (correction a b) k j s =
      ∑ w : Fin k → ι, wordAmplitude D a w s * exponentialRatio L (wordRate b w) s ^ j := by
  simp only [taylorTerm, correction, Fintype.sum_pow, mul_sum, wordAmplitude,
    exponentialRatio, wordRate, sub_eq_add_neg, exp_add, exp_sum, zero_add, mul_pow,
    prod_mul_distrib, Finset.prod_pow]
  apply sum_congr rfl
  intro w _
  ring

private lemma layer_hasSum {ι : Type*} [Fintype ι] (D : ℂ → ℂ) (L : ℂ)
    {a b : ι → ℂ} {q : ℝ} (hb : ∀ i, ‖exp (b i)‖ ≤ q)
    (k : ℕ) (s : ℂ) (hs : ‖exponentialRatio L 0 s‖ * q ^ k < 1) :
    HasSum (fun j => taylorTerm D (exponentialRatio L 0) (correction a b) k j s)
      (polarLayer D L a b k s) := by
  unfold polarLayer
  simp_rw [taylorTerm_sum, div_eq_mul_inv]
  apply hasSum_sum
  intro w _
  exact (hasSum_geometric_of_norm_lt_one ((ratio_norm_le hb w L s).trans_lt hs)).mul_left _

private lemma differentiable_exponentialRatio (L A : ℂ) :
    Differentiable ℂ (exponentialRatio L A) := by
  unfold exponentialRatio
  fun_prop

private lemma scaled_inverse_limit {L : ℂ} (hL : L ≠ 0) (A s₀ : ℂ) :
    Tendsto (fun s => (s - s₀) * (1 - exponentialRatio L A s)⁻¹)
      (𝓝[≠] s₀) (𝓝 (if exponentialRatio L A s₀ = 1 then L⁻¹ else 0)) := by
  let g : ℂ → ℂ := fun s => 1 - exponentialRatio L A s
  change Tendsto (fun s => (s - s₀) * (g s)⁻¹) (𝓝[≠] s₀) _
  by_cases h : g s₀ = 0
  · have he : exponentialRatio L A s₀ = 1 := (sub_eq_zero.mp h).symm
    simp only [he, ↓reduceIte]
    have hd : HasDerivAt g L s₀ := by
      have ha := (hasDerivAt_const s₀ A).sub (hasDerivAt_id s₀ |>.const_mul L)
      have hh := (hasDerivAt_const s₀ (1 : ℂ)).sub ha.cexp
      change exp (A - L * s₀) = 1 at he
      simpa [g, exponentialRatio, he, Pi.sub_def] using hh
    refine (hd.tendsto_slope.inv₀ hL).congr' ?_
    exact Eventually.of_forall fun s => by
      simp [slope_def_field, h, div_eq_mul_inv, mul_comm]
  · have he : exponentialRatio L A s₀ ≠ 1 := fun he => h (by simp [g, he])
    simp only [he, ↓reduceIte]
    have hg : ContinuousAt g s₀ :=
      (continuousAt_const.sub ((differentiable_exponentialRatio L A s₀).continuousAt))
    have hh : Tendsto (fun s : ℂ => s - s₀) (𝓝[≠] s₀) (𝓝 0) := by
      have hc : ContinuousAt (fun s : ℂ => s - s₀) s₀ := by fun_prop
      simpa only [sub_self] using hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa using hh.mul ((hg.tendsto.inv₀ h).mono_left nhdsWithin_le_nhds)

-- The residue contributed by one word: the amplitude at `s₀` over `L` when the denominator
-- vanishes there, and `0` otherwise.
private noncomputable def wordResidue {ι : Type*} (D : ℂ → ℂ) (L : ℂ) (a b : ι → ℂ)
    {k : ℕ} (w : Fin k → ι) (s₀ : ℂ) : ℂ :=
  wordAmplitude D a w s₀ * if exponentialRatio L (wordRate b w) s₀ = 1 then L⁻¹ else 0

private lemma word_limit {ι : Type*} {L : ℂ} (hL : L ≠ 0)
    {D : ℂ → ℂ} (hD : Differentiable ℂ D) (a b : ι → ℂ)
    {k : ℕ} (w : Fin k → ι) (s₀ : ℂ) :
    Tendsto
      (fun s => (s - s₀) * (wordAmplitude D a w s / (1 - exponentialRatio L (wordRate b w) s)))
      (𝓝[≠] s₀) (𝓝 (wordResidue D L a b w s₀)) := by
  have hr := scaled_inverse_limit hL (wordRate b w) s₀
  have hd : Differentiable ℂ (wordAmplitude D a w) :=
    (hD.mul (differentiable_choose k)).mul_const _
  have ht := ((hd s₀).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul hr
  exact ht.congr fun s => by simp only [div_eq_mul_inv]; ring

private lemma continuation_of_root_expansion {ι : Type*} [Fintype ι]
    {G : ℕ → ℂ} (hG : ∀ j, G j ≠ 0) {D : ℂ → ℂ} (hD : Differentiable ℂ D)
    {L : ℂ} (hL : L ≠ 0) (a b : ι → ℂ) {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hb : ∀ i, ‖exp (b i)‖ ≤ q)
    (hfac : ∀ j s, G j ^ (-s) =
      D s * exponentialRatio L 0 s ^ j * (1 + correction a b j) ^ (-s))
    (hE : ∀ s : ℂ, 0 < s.re → ‖exponentialRatio L 0 s‖ < 1) (S : Set ℂ)
    (hp : ∀ (k : ℕ) (w : Fin k → ι) (s : ℂ),
      exponentialRatio L (wordRate b w) s = 1 → s ∈ S) :
    ∃ f : ℂ → ℂ,
      (∀ s : ℂ, 0 < s.re → f s = ∑' j, G j ^ (-s)) ∧
      (∀ s : ℂ, s ∉ S → DifferentiableAt ℂ f s) ∧
      ∀ (s₀ : ℂ) (n : ℕ), ‖exponentialRatio L 0 s₀‖ * q ^ n < 1 →
        Tendsto (fun s => (s - s₀) * f s) (𝓝[≠] s₀)
          (𝓝 (∑ k ∈ range n, ∑ w : Fin k → ι, wordResidue D L a b w s₀)) := by
  classical
  -- Subtract the first N Taylor terms and add back their geometric continuations.
  let E := exponentialRatio L 0
  let U (N : ℕ) : Set ℂ := {s | ‖E s‖ * q ^ N < 1}
  let R (N : ℕ) := remainder G D E (correction a b) N
  let P := polarLayer D L a b
  let fN (N : ℕ) (s : ℂ) := (∑' j, R N j s) + ∑ k ∈ range N, P k s
  have hEd := differentiable_exponentialRatio L 0
  have hUopen (N : ℕ) : IsOpen (U N) :=
    isOpen_lt (hEd.continuous.norm.mul continuous_const) continuous_const
  have hUmono (n m : ℕ) (hnm : n ≤ m) : U n ⊆ U m := by
    intro s hs
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hq.le hq'.le hnm) (norm_nonneg (E s))).trans_lt hs
  have hcover (s : ℂ) : ∃ N, s ∈ U N := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').const_mul ‖E s‖
    have hev := (tendsto_order.mp ht).2 1 (by simp)
    exact (eventually_atTop.mp hev).imp fun n hn => hn n le_rfl
  have hu (j : ℕ) : ‖correction a b j‖ ≤ (∑ i, ‖a i‖) * q ^ j := by
    rw [correction, sum_mul]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro i _
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb i) _) (norm_nonneg _)
  have hR (N : ℕ) (s : ℂ) (hs : s ∈ U N) :
      Summable (fun j => R N j s) ∧ DifferentiableAt ℂ (fun z => ∑' j, R N j z) s :=
    remainder_converges hG hD hEd (sum_nonneg fun _ _ => norm_nonneg _) hq hq' hu hfac N s hs
  have hstep (N : ℕ) (s : ℂ) (hs : s ∈ U N) : fN (N + 1) s = fN N s := by
    have hT := layer_hasSum D L (a := a) hb N s hs
    have hsum := (hR N s hs).1.hasSum.sub hT
    have he (j : ℕ) : R N j s - taylorTerm D E (correction a b) N j s = R (N + 1) j s := by
      simp only [R, remainder, sum_range_succ]
      ring
    have ht : HasSum (fun j => R (N + 1) j s) ((∑' j, R N j s) - P N s) := by
      have hf' : (fun j => R N j s - taylorTerm D E (correction a b) N j s) =
          fun j => R (N + 1) j s := funext he
      rw [← hf']
      exact hsum
    simp only [fN, ht.tsum_eq, sum_range_succ]
    ring
  have hagree (n m : ℕ) (hnm : n ≤ m) (s : ℂ) (hs : s ∈ U n) : fN m s = fN n s := by
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hm ih => exact (hstep m s (hUmono n m hm hs)).trans ih
  -- Agreement on overlaps makes the choice of cutoff immaterial locally.
  let f (s : ℂ) := fN (Nat.find (hcover s)) s
  have hf (n : ℕ) (s : ℂ) (hs : s ∈ U n) : f s = fN n s :=
    (hagree _ _ (Nat.find_min' (hcover s) hs) s (Nat.find_spec (hcover s))).symm
  have hlocal (n : ℕ) (s : ℂ) (hs : s ∈ U n) : f =ᶠ[𝓝 s] fN n := by
    filter_upwards [(hUopen n).mem_nhds hs] with z hz
    exact hf n z hz
  refine ⟨f, ?_, ?_, ?_⟩
  · intro s hs
    have hs' : s ∈ U 0 := by simpa [U, E] using hE s hs
    rw [hf 0 s hs']
    simp [fN, R, remainder]
  · intro s hs
    obtain ⟨n, hn⟩ := hcover s
    apply ((hR n s hn).2.add ?_).congr_of_eventuallyEq (hlocal n s hn)
    apply DifferentiableAt.fun_sum
    intro k _
    apply DifferentiableAt.fun_sum
    intro w _
    have hnum : Differentiable ℂ (wordAmplitude D a w) :=
      (hD.mul (differentiable_choose k)).mul_const _
    have hden : DifferentiableAt ℂ (fun z => 1 - exponentialRatio L (wordRate b w) z) s := by
      unfold exponentialRatio
      fun_prop
    exact (hnum s).div hden (sub_ne_zero.mpr fun hh => hs (hp k w s hh.symm))
  · intro s₀ n hn
    have hRlim : Tendsto (fun s => (s - s₀) * ∑' j, R n j s) (𝓝[≠] s₀) (𝓝 0) := by
      have hsub : ContinuousAt (fun s : ℂ => s - s₀) s₀ := by fun_prop
      apply Tendsto.mono_left _ nhdsWithin_le_nhds
      simpa only [sub_self, zero_mul] using
        hsub.tendsto.mul (hR n s₀ hn).2.continuousAt.tendsto
    have hr : Tendsto (fun s => (s - s₀) * ∑ k ∈ range n, P k s) (𝓝[≠] s₀)
        (𝓝 (∑ k ∈ range n, ∑ w : Fin k → ι, wordResidue D L a b w s₀)) := by
      simp_rw [mul_sum]
      refine tendsto_finsetSum _ fun k _ => ?_
      simp_rw [P, polarLayer, mul_sum]
      exact tendsto_finsetSum _ fun w _ => word_limit hL hD a b w s₀
    have ht : Tendsto (fun s => (s - s₀) * fN n s) (𝓝[≠] s₀)
        (𝓝 (∑ k ∈ range n, ∑ w : Fin k → ι, wordResidue D L a b w s₀)) := by
      simpa only [fN, mul_add, zero_add] using hRlim.add hr
    apply ht.congr'
    filter_upwards [(hlocal n s₀ hn).filter_mono nhdsWithin_le_nhds] with s hs
    rw [hs]

-- Multiplicities of the roots in a word over a finite set of roots.
private noncomputable def wordCount {B : Finset ℂ} {k : ℕ} (w : Fin k → B) (β : ℂ) : ℕ :=
  (univ.filter fun i : Fin k => (w i : ℂ) = β).card

-- A vanishing denominator of a word puts `s` at the possible pole indexed by the
-- multiplicities of the word.
private lemma eq_pole_of_ratio_eq_one {ℓ : ℕ} {α : ℝ} (hα : 1 < α) {k : ℕ}
    (w : Fin k → lGeneralizedFibonacciOtherRoots ℓ α) {s : ℂ}
    (hs : exponentialRatio (Complex.log α)
      (wordRate (fun β : lGeneralizedFibonacciOtherRoots ℓ α =>
        Complex.log β - Complex.log α) w) s = 1) :
    ∃ m : ℤ, s = lGeneralizedFibonacciZetaPole ℓ α (wordCount w) m := by
  have hαpos : 0 < α := by linarith
  have hL : Complex.log (α : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_log hαpos.le]
    exact Complex.ofReal_ne_zero.mpr (Real.log_pos hα).ne'
  rw [exponentialRatio, ← Complex.exp_zero] at hs
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hs
  refine ⟨-m, ?_⟩
  have hk : ∑ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, wordCount w β = k := by
    simpa [wordCount] using (Finset.card_eq_sum_card_fiberwise (s := univ)
      (f := fun i : Fin k => (w i : ℂ)) fun i _ => (w i).property).symm
  have hrate : wordRate (fun β : lGeneralizedFibonacciOtherRoots ℓ α =>
      Complex.log β - Complex.log α) w =
      (∑ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, (wordCount w β : ℂ) * Complex.log β) -
        (k : ℂ) * Complex.log α := by
    simpa [wordRate, wordCount, sum_sub_distrib, nsmul_eq_mul] using
      (sum_fiberwise_of_maps_to' (s := univ) (t := lGeneralizedFibonacciOtherRoots ℓ α)
        (g := fun i : Fin k => (w i : ℂ)) (fun i _ => (w i).property) Complex.log).symm
  rw [lGeneralizedFibonacciZetaPole, hk, Int.cast_neg]
  rw [hrate] at hm
  apply (mul_right_cancel₀ hL)
  field_simp [hL]
  linear_combination -hm

-- Conversely, a word with the multiplicities `κ` has a vanishing denominator at each possible
-- pole indexed by `κ`.
private lemma ratio_eq_one_of_wordCount {ℓ : ℕ} {α : ℝ} (hα : 1 < α) {k : ℕ}
    (w : Fin k → lGeneralizedFibonacciOtherRoots ℓ α) (κ : ℂ → ℕ) (n : ℤ)
    (hκ : ∀ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, wordCount w β = κ β) :
    exponentialRatio (Complex.log α)
      (wordRate (fun β : lGeneralizedFibonacciOtherRoots ℓ α =>
        Complex.log β - Complex.log α) w) (lGeneralizedFibonacciZetaPole ℓ α κ n) = 1 := by
  have hαpos : 0 < α := by linarith
  have hL : Complex.log (α : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_log hαpos.le]
    exact Complex.ofReal_ne_zero.mpr (Real.log_pos hα).ne'
  have hw : ∑ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, wordCount w β = k := by
    simpa [wordCount] using (Finset.card_eq_sum_card_fiberwise (s := univ)
      (f := fun i : Fin k => (w i : ℂ)) fun i _ => (w i).property).symm
  have hk : ((∑ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, κ β : ℕ) : ℂ) = k := by
    rw [← hw, sum_congr rfl fun β hβ => (hκ β hβ).symm]
  have hlog : (∑ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, (wordCount w β : ℂ) * Complex.log β) =
      ∑ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, (κ β : ℂ) * Complex.log β :=
    sum_congr rfl fun β hβ => by rw [hκ β hβ]
  have hrate : wordRate (fun β : lGeneralizedFibonacciOtherRoots ℓ α =>
      Complex.log β - Complex.log α) w =
      (∑ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, (wordCount w β : ℂ) * Complex.log β) -
        (k : ℂ) * Complex.log α := by
    simpa [wordRate, wordCount, sum_sub_distrib, nsmul_eq_mul] using
      (sum_fiberwise_of_maps_to' (s := univ) (t := lGeneralizedFibonacciOtherRoots ℓ α)
        (g := fun i : Fin k => (w i : ℂ)) (fun i _ => (w i).property) Complex.log).symm
  rw [exponentialRatio, hrate, hlog, lGeneralizedFibonacciZetaPole, hk,
    Complex.exp_eq_one_iff]
  refine ⟨-n, ?_⟩
  field_simp [hL]
  push_cast
  ring

end Helpers

-- The continuation together with an explicit form of its residues: at every point, the limit of
-- `(s - s₀) f(s)` is the sum of the residues of the words whose denominators vanish there.
private theorem continuation_with_residue
    (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (F : ℤ → ℤ)
    (hF : IsLGeneralizedFibonacci ℓ F) (α : ℝ) (hα : 1 < α)
    (hαroot : α ^ ℓ = ∑ i ∈ Finset.range ℓ, α ^ i) :
    ∃ d : ℝ, 0 < d ∧ (d : ℂ) = lGeneralizedFibonacciCoefficient ℓ (α : ℂ) ∧
    ∃ f : ℂ → ℂ,
      (∀ s : ℂ, 0 < s.re →
        f s = ∑' j : ℕ, ((F ((j : ℤ) + 1) : ℂ) ^ (-s))) ∧
      (∀ s : ℂ, s ∉ lGeneralizedFibonacciZetaPoleSet ℓ α →
        DifferentiableAt ℂ f s) ∧
      ∀ s₀ : ℂ, ∃ N : ℕ, ∀ n ≥ N,
        Tendsto (fun s : ℂ => (s - s₀) * f s) (𝓝[≠] s₀)
          (𝓝 (∑ k ∈ range n, ∑ w : Fin k → lGeneralizedFibonacciOtherRoots ℓ α,
            wordResidue (fun s => (d : ℂ) ^ (-s)) (Complex.log α)
              (fun β : lGeneralizedFibonacciOtherRoots ℓ α =>
                lGeneralizedFibonacciCoefficient ℓ β / d)
              (fun β : lGeneralizedFibonacciOtherRoots ℓ α => Complex.log β - Complex.log α)
              w s₀)) := by
  classical
  obtain ⟨d, hd, hdC, hFexp⟩ := recurrence_dominant hℓ hF hα hαroot
  let c : ℂ → ℂ := lGeneralizedFibonacciCoefficient ℓ
  let B := lGeneralizedFibonacciOtherRoots ℓ α
  let G : ℕ → ℂ := fun j => F ((j : ℤ) + 1)
  let L := Complex.log (α : ℂ)
  let a : B → ℂ := fun β => c β / (d : ℂ)
  let b : B → ℂ := fun β => Complex.log β - L
  let D : ℂ → ℂ := fun s => (d : ℂ) ^ (-s)
  have hαpos : 0 < α := by positivity
  have hα0 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hαpos.ne'
  have hd0 : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have hLreal : L = (Real.log α : ℂ) := (Complex.ofReal_log hαpos.le).symm
  have hLpos : 0 < Real.log α := Real.log_pos hα
  have hL : L ≠ 0 := hLreal ▸ Complex.ofReal_ne_zero.mpr hLpos.ne'
  have hG (j : ℕ) : G j ≠ 0 := Int.cast_ne_zero.mpr (recurrence_pos hℓ hF j).ne'
  have hD : Differentiable ℂ D := differentiable_id.neg.const_cpow (.inl hd0)
  have haRoot : (α : ℂ) ^ ℓ = ∑ i ∈ range ℓ, (α : ℂ) ^ i := by
    exact_mod_cast hαroot
  have hroot (β : B) : (β : ℂ) ^ ℓ = ∑ i ∈ range ℓ, (β : ℂ) ^ i :=
    mem_characteristic_roots.mp (Multiset.mem_toFinset.mp (mem_of_mem_erase β.property))
  have hbexp (β : B) : Complex.exp (b β) = (β : ℂ) / (α : ℂ) := by
    dsimp only [b, L]
    rw [Complex.exp_sub, Complex.exp_log (root_ne_zero (by omega) (hroot β)),
      Complex.exp_log hα0]
  have hbnorm (β : B) : ‖Complex.exp (b β)‖ < 1 := by
    have h := other_root_norm_lt (by omega) hα haRoot (hroot β)
      (ne_of_mem_erase β.property)
    rw [hbexp, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hαpos,
      div_lt_one hαpos]
    exact h
  have hqexists : ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ β, ‖Complex.exp (b β)‖ ≤ q := by
    by_cases h : (univ : Finset B).Nonempty
    · obtain ⟨β, _, hβ⟩ := exists_max_image univ (fun β : B => ‖Complex.exp (b β)‖) h
      refine ⟨(‖Complex.exp (b β)‖ + 1) / 2, by linarith [norm_nonneg (Complex.exp (b β))],
        by linarith [hbnorm β], fun γ => (hβ γ (mem_univ γ)).trans ?_⟩
      linarith [hbnorm β]
    · exact ⟨1 / 2, by norm_num, by norm_num, fun β => (h ⟨β, mem_univ β⟩).elim⟩
  obtain ⟨q, hq, hq', hbq⟩ := hqexists
  have hfac (j : ℕ) (s : ℂ) : G j ^ (-s) =
      D s * exponentialRatio L 0 s ^ j * (1 + correction a b j) ^ (-s) := by
    have hprod : G j = ((d * α ^ j : ℝ) : ℂ) * (1 + correction a b j) := by
      have hc : correction a b j =
          ∑ β ∈ B, (c β / (d : ℂ)) * (β / (α : ℂ)) ^ j := by
        simp only [correction, a, hbexp]
        rw [univ_eq_attach]
        exact sum_attach B (fun β => (c β / (d : ℂ)) * (β / (α : ℂ)) ^ j)
      rw [hc, Complex.ofReal_mul, Complex.ofReal_pow, mul_add, mul_one, mul_sum]
      refine (hFexp j).trans (congrArg ((d : ℂ) * (α : ℂ) ^ j + ·) ?_)
      apply sum_congr rfl
      intro β _
      rw [div_pow]
      field_simp [hd0, hα0]
      exact mul_comm _ _
    have harg : ((d * α ^ j : ℝ) : ℂ).arg = 0 :=
      Complex.arg_ofReal_of_nonneg (by positivity)
    have hαarg : (α : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg hαpos.le
    have hαpow : ((α : ℂ) ^ j) ^ (-s) = exponentialRatio L 0 s ^ j := by
      rw [← Complex.cpow_nat_mul' (n := j) (by simp [hαarg, Real.pi_pos])
        (by simp [hαarg, Real.pi_nonneg]), Complex.cpow_nat_mul,
        Complex.cpow_def_of_ne_zero hα0, exponentialRatio, zero_sub, mul_neg]
    rw [hprod, Complex.mul_cpow (by
      simpa only [harg, zero_add] using
        ⟨Complex.neg_pi_lt_arg (1 + correction a b j),
          Complex.arg_le_pi (1 + correction a b j)⟩) (-s),
      Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hd.le (by positivity),
      Complex.ofReal_pow, hαpow]
  have hE (s : ℂ) (hs : 0 < s.re) : ‖exponentialRatio L 0 s‖ < 1 := by
    rw [exponentialRatio, zero_sub, Complex.norm_exp, Complex.neg_re, hLreal]
    simpa using Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hLpos hs))
  obtain ⟨f, hf₁, hf₂, hf₃⟩ := continuation_of_root_expansion hG hD hL a b hq hq' hbq hfac hE
    (lGeneralizedFibonacciZetaPoleSet ℓ α) fun k w s hs =>
      ⟨wordCount w, eq_pole_of_ratio_eq_one hα w hs⟩
  refine ⟨d, hd, hdC, f, hf₁, hf₂, fun s₀ => ?_⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ‖exponentialRatio L 0 s₀‖ * q ^ N < 1 := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').const_mul
      ‖exponentialRatio L 0 s₀‖
    have hev := (tendsto_order.mp ht).2 1 (by simp)
    exact (eventually_atTop.mp hev).imp fun n hn => hn n le_rfl
  refine ⟨N, fun n hn => hf₃ s₀ n ?_⟩
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq.le hq'.le hn)
    (norm_nonneg _)).trans_lt hN

/-- **Meromorphic continuation of the ℓ-generalized Fibonacci zeta function.** Let $\ell \ge 2$,
let $F$ be an $\ell$-generalized Fibonacci sequence, let $\alpha > 1$ be a real number with
$\alpha^\ell = \sum_{i=0}^{\ell-1} \alpha^i$, and let $S$ be the set of possible poles determined
by $\ell$ and $\alpha$. Then there is a function $f : \mathbb{C} \to \mathbb{C}$ such that
$f(s) = \sum_{n \ge 1} F(n)^{-s}$ for every complex $s$ with $\operatorname{Re} s > 0$, $f$ is
complex differentiable at every point outside $S$, and for every $s_0 \in S$ the limit of
$(s - s_0) f(s)$ as $s \to s_0$ with $s \ne s_0$ exists in $\mathbb{C}$.

The last clause says that $f$ has at most simple poles, all lying in $S$; the residues are
stated separately.

Source: Nabin Kumar Meher and Dilip Kumar Sahoo, *Analytic Continuation of the
ℓ-Generalized Fibonacci Zeta Function*, INTEGERS 24 (2024), Article A85, Theorem 1. -/
public theorem lGeneralizedFibonacciZeta_meromorphicContinuation
    (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (F : ℤ → ℤ)
    (hF : IsLGeneralizedFibonacci ℓ F) (α : ℝ) (hα : 1 < α)
    (hαroot : α ^ ℓ = ∑ i ∈ Finset.range ℓ, α ^ i) :
    ∃ f : ℂ → ℂ,
      (∀ s : ℂ, 0 < s.re →
        f s = ∑' j : ℕ, ((F ((j : ℤ) + 1) : ℂ) ^ (-s))) ∧
      (∀ s : ℂ, s ∉ lGeneralizedFibonacciZetaPoleSet ℓ α →
        DifferentiableAt ℂ f s) ∧
      ∀ s₀ : ℂ, s₀ ∈ lGeneralizedFibonacciZetaPoleSet ℓ α →
        ∃ r : ℂ,
          Tendsto (fun s : ℂ => (s - s₀) * f s) (𝓝[≠] s₀) (𝓝 r)
    := by
  obtain ⟨d, -, -, f, hf₁, hf₂, hf₃⟩ := continuation_with_residue ℓ hℓ F hF α hα hαroot
  refine ⟨f, hf₁, hf₂, fun s₀ _ => ?_⟩
  obtain ⟨N, hN⟩ := hf₃ s₀
  exact ⟨_, hN N le_rfl⟩

section Residue

-- Only the values of `κ` on the other roots enter a possible pole.
private lemma pole_congr {ℓ : ℕ} {α : ℝ} {κ κ' : ℂ → ℕ} (n : ℤ)
    (h : ∀ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, κ β = κ' β) :
    lGeneralizedFibonacciZetaPole ℓ α κ n = lGeneralizedFibonacciZetaPole ℓ α κ' n := by
  have h1 : ∑ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, κ β =
      ∑ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, κ' β := sum_congr rfl h
  have h2 : ∑ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, (κ β : ℂ) * Complex.log β =
      ∑ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, (κ' β : ℂ) * Complex.log β :=
    sum_congr rfl fun β hβ => by rw [h β hβ]
  simp only [lGeneralizedFibonacciZetaPole, h1, h2]

private lemma pole_re {ℓ : ℕ} {α : ℝ} (hα : 1 < α) (κ : ℂ → ℕ) (n : ℤ) :
    (lGeneralizedFibonacciZetaPole ℓ α κ n).re =
      ∑ β ∈ lGeneralizedFibonacciOtherRoots ℓ α,
        (κ β : ℝ) * (Real.log ‖β‖ / Real.log α - 1) := by
  have hLpos : 0 < Real.log α := Real.log_pos hα
  rw [lGeneralizedFibonacciZetaPole, ← Complex.ofReal_log (by linarith)]
  simp [Complex.div_ofReal_re, Complex.log_re, Complex.re_sum]
  simp only [mul_sub, mul_one, sum_sub_distrib, ← mul_div_assoc, ← sum_div]
  ring

private lemma pole_im {ℓ : ℕ} {α : ℝ} (hα : 1 < α) (κ : ℂ → ℕ) (n : ℤ) :
    (lGeneralizedFibonacciZetaPole ℓ α κ n).im * Real.log α =
      2 * n * Real.pi + ∑ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, (κ β : ℝ) * Complex.arg β := by
  have hLpos : 0 < Real.log α := Real.log_pos hα
  rw [lGeneralizedFibonacciZetaPole, ← Complex.ofReal_log (by linarith)]
  simp [Complex.div_ofReal_im, Complex.log_im, Complex.im_sum]
  field_simp

-- The possible poles in a closed ball of radius one are finitely many: the real part of a pole
-- is at most `-δ` times the sum of its multiplicities, and its imaginary part controls `n`.
private lemma finite_poleSet_inter_closedBall {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {α : ℝ} (hα : 1 < α)
    (hαroot : α ^ ℓ = ∑ i ∈ range ℓ, α ^ i) (z : ℂ) :
    (lGeneralizedFibonacciZetaPoleSet ℓ α ∩ Metric.closedBall z 1).Finite := by
  classical
  have hLpos : 0 < Real.log α := Real.log_pos hα
  have haRoot : (α : ℂ) ^ ℓ = ∑ i ∈ range ℓ, (α : ℂ) ^ i := by exact_mod_cast hαroot
  have hneg : ∀ β ∈ lGeneralizedFibonacciOtherRoots ℓ α,
      Real.log ‖β‖ / Real.log α - 1 < 0 := by
    intro β hβ
    have hroot := mem_characteristic_roots.mp (Multiset.mem_toFinset.mp (mem_of_mem_erase hβ))
    have hlt := other_root_norm_lt (by omega) hα haRoot hroot (ne_of_mem_erase hβ)
    have hβ0 : 0 < ‖β‖ := norm_pos_iff.mpr (root_ne_zero (by omega) hroot)
    rw [sub_neg, div_lt_one hLpos]
    exact Real.log_lt_log hβ0 hlt
  obtain ⟨δ, hδ, hδle⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ β ∈ lGeneralizedFibonacciOtherRoots ℓ α,
      Real.log ‖β‖ / Real.log α - 1 ≤ -δ := by
    by_cases hne : (lGeneralizedFibonacciOtherRoots ℓ α).Nonempty
    · obtain ⟨β₀, hβ₀, hmax⟩ :=
        exists_max_image _ (fun β : ℂ => Real.log ‖β‖ / Real.log α - 1) hne
      exact ⟨-(Real.log ‖β₀‖ / Real.log α - 1), by linarith [hneg β₀ hβ₀],
        fun β hβ => by linarith [hmax β hβ]⟩
    · exact ⟨1, one_pos, fun β hβ => absurd ⟨β, hβ⟩ hne⟩
  set ρ := ‖z‖ + 1 with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  set K₀ := ⌈ρ / δ⌉₊ with hK₀
  set N₀ := ⌈(ρ * Real.log α + Real.pi * (ρ / δ)) / (2 * Real.pi)⌉₊ with hN₀
  let T : Finset ((lGeneralizedFibonacciOtherRoots ℓ α → Fin (K₀ + 1)) × ℤ) :=
    univ ×ˢ Icc (-(N₀ : ℤ)) N₀
  let g : (lGeneralizedFibonacciOtherRoots ℓ α → Fin (K₀ + 1)) × ℤ → ℂ := fun p =>
    lGeneralizedFibonacciZetaPole ℓ α
      (fun x => if h : x ∈ lGeneralizedFibonacciOtherRoots ℓ α then (p.1 ⟨x, h⟩ : ℕ) else 0) p.2
  refine (T.image g).finite_toSet.subset ?_
  rintro s ⟨⟨κ, n, rfl⟩, hs⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hs
  set s := lGeneralizedFibonacciZetaPole ℓ α κ n with hsdef
  have hnorm : ‖s‖ ≤ ρ := by
    have := norm_sub_norm_le s z
    rw [hρ]; linarith
  set K : ℝ := ∑ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, (κ β : ℝ) with hKdef
  have hK0 : 0 ≤ K := sum_nonneg fun _ _ => Nat.cast_nonneg _
  -- the real part bounds the multiplicities
  have hre : -ρ ≤ s.re := by
    have := abs_re_le_norm s
    have := neg_abs_le s.re
    linarith
  have hreK : s.re ≤ -δ * K := by
    rw [hsdef, pole_re hα, hKdef, mul_sum]
    exact sum_le_sum fun β hβ => by
      have := mul_le_mul_of_nonneg_left (hδle β hβ) (Nat.cast_nonneg (κ β))
      linarith
  have hKρ : K ≤ ρ / δ := by
    rw [le_div_iff₀ hδ]
    nlinarith
  have hκle : ∀ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, κ β < K₀ + 1 := by
    intro β hβ
    have h1 : (κ β : ℝ) ≤ K := single_le_sum (f := fun β => (κ β : ℝ))
      (fun _ _ => Nat.cast_nonneg _) hβ
    have h2 : ρ / δ ≤ K₀ := Nat.le_ceil _
    have : (κ β : ℝ) ≤ K₀ := h1.trans (hKρ.trans h2)
    exact Nat.lt_succ_of_le (by exact_mod_cast this)
  -- the imaginary part bounds `n`
  have him : |s.im| ≤ ρ := (abs_im_le_norm s).trans hnorm
  have harg : |∑ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, (κ β : ℝ) * Complex.arg β| ≤
      Real.pi * K := by
    rw [hKdef, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun β _ => ?_)
    rw [abs_mul, Nat.abs_cast, mul_comm]
    exact mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi β) (Nat.cast_nonneg _)
  have hn : |(n : ℝ)| ≤ N₀ := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have h1 := pole_im (ℓ := ℓ) hα κ n
    rw [← hsdef] at h1
    have h2 : |2 * (n : ℝ) * Real.pi| ≤ ρ * Real.log α + Real.pi * (ρ / δ) := by
      have e : 2 * (n : ℝ) * Real.pi = s.im * Real.log α -
          ∑ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, (κ β : ℝ) * Complex.arg β := by
        linarith
      rw [e]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos hLpos]
      have := mul_le_mul_of_nonneg_right him hLpos.le
      have := mul_le_mul_of_nonneg_left hKρ hpi.le
      linarith
    have h3 : |(n : ℝ)| * (2 * Real.pi) ≤ ρ * Real.log α + Real.pi * (ρ / δ) := by
      rw [show |2 * (n : ℝ) * Real.pi| = |(n : ℝ)| * (2 * Real.pi) by
        rw [abs_mul, abs_mul, abs_of_pos hpi, abs_two]; ring] at h2
      exact h2
    have h4 : |(n : ℝ)| ≤ (ρ * Real.log α + Real.pi * (ρ / δ)) / (2 * Real.pi) := by
      rw [le_div_iff₀ (by positivity)]
      exact h3
    exact h4.trans (Nat.le_ceil _)
  have hnI : n ∈ Icc (-(N₀ : ℤ)) N₀ := by
    rw [mem_Icc]
    have := abs_le.mp hn
    constructor
    · have : (-(N₀ : ℝ)) ≤ n := this.1
      exact_mod_cast this
    · have : (n : ℝ) ≤ N₀ := this.2
      exact_mod_cast this
  refine mem_image.mpr ⟨(fun β => ⟨κ β, hκle β β.property⟩, n), mem_product.mpr
    ⟨mem_univ _, hnI⟩, ?_⟩
  exact pole_congr n fun β hβ => by simp [hβ]

private lemma isOpen_compl_poleSet {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {α : ℝ} (hα : 1 < α)
    (hαroot : α ^ ℓ = ∑ i ∈ range ℓ, α ^ i) :
    IsOpen (lGeneralizedFibonacciZetaPoleSet ℓ α)ᶜ := by
  refine isOpen_iff_mem_nhds.mpr fun s hs => ?_
  have hfin := finite_poleSet_inter_closedBall hℓ hα hαroot s
  have hs' : s ∉ lGeneralizedFibonacciZetaPoleSet ℓ α ∩ Metric.closedBall s 1 :=
    fun h => hs h.1
  filter_upwards [hfin.isClosed.compl_mem_nhds hs', Metric.closedBall_mem_nhds s one_pos]
    with z hz1 hz2 hzS
  exact hz1 ⟨hzS, hz2⟩

private lemma eventually_notMem_poleSet {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {α : ℝ} (hα : 1 < α)
    (hαroot : α ^ ℓ = ∑ i ∈ range ℓ, α ^ i) (z : ℂ) :
    ∀ᶠ s in 𝓝[≠] z, s ∉ lGeneralizedFibonacciZetaPoleSet ℓ α := by
  have hfin := (finite_poleSet_inter_closedBall hℓ hα hαroot z).sdiff (t := {z})
  have hz : z ∉ (lGeneralizedFibonacciZetaPoleSet ℓ α ∩ Metric.closedBall z 1) \ {z} :=
    fun h => h.2 rfl
  filter_upwards [nhdsWithin_le_nhds (hfin.isClosed.compl_mem_nhds hz),
    nhdsWithin_le_nhds (Metric.closedBall_mem_nhds z one_pos), self_mem_nhdsWithin]
    with s hs1 hs2 hs3 hsS
  exact hs1 ⟨⟨hsS, hs2⟩, hs3⟩

private lemma countable_poleSet (ℓ : ℕ) (α : ℝ) :
    (lGeneralizedFibonacciZetaPoleSet ℓ α).Countable := by
  classical
  refine (Set.countable_range fun p : (lGeneralizedFibonacciOtherRoots ℓ α → ℕ) × ℤ =>
    lGeneralizedFibonacciZetaPole ℓ α
      (fun x => if h : x ∈ lGeneralizedFibonacciOtherRoots ℓ α then p.1 ⟨x, h⟩ else 0)
      p.2).mono ?_
  rintro s ⟨κ, n, rfl⟩
  exact ⟨(fun β => κ β, n), pole_congr n fun β hβ => by simp [hβ]⟩

private lemma re_pole_nonpos {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {α : ℝ} (hα : 1 < α)
    (hαroot : α ^ ℓ = ∑ i ∈ range ℓ, α ^ i) (κ : ℂ → ℕ) (n : ℤ) :
    (lGeneralizedFibonacciZetaPole ℓ α κ n).re ≤ 0 := by
  have hLpos : 0 < Real.log α := Real.log_pos hα
  have haRoot : (α : ℂ) ^ ℓ = ∑ i ∈ range ℓ, (α : ℂ) ^ i := by exact_mod_cast hαroot
  rw [pole_re hα]
  refine sum_nonpos fun β hβ => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) ?_
  have hroot := mem_characteristic_roots.mp (Multiset.mem_toFinset.mp (mem_of_mem_erase hβ))
  have hlt := other_root_norm_lt (by omega) hα haRoot hroot (ne_of_mem_erase hβ)
  have hβ0 : 0 < ‖β‖ := norm_pos_iff.mpr (root_ne_zero (by omega) hroot)
  have := Real.log_lt_log hβ0 hlt
  rw [sub_nonpos, div_le_one hLpos]
  exact this.le

-- The words of length `k` over `B` with multiplicities `κ` number `k! / ∏ κ(β)!`.
private lemma card_words_mul_prod_factorial {B : Finset ℂ} (κ : ℂ → ℕ) {k : ℕ}
    (hk : ∑ β ∈ B, κ β = k) :
    (univ.filter fun w : Fin k → B => ∀ β ∈ B, wordCount w β = κ β).card *
      ∏ β ∈ B, (κ β).factorial = k.factorial := by
  classical
  let m : Multiset B := ∑ x : B, Multiset.replicate (κ x) x
  have hm : Multiset.card m = k := by
    simp only [m, Multiset.card_sum, Multiset.card_replicate]
    rw [← hk, ← Finset.sum_coe_sort B]
  let s : Sym B k := ⟨m, hm⟩
  have hcount (x : B) : (s : Multiset B).count x = κ x := by
    change m.count x = κ x
    simp only [m, Multiset.count_sum', Multiset.count_replicate]
    rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (fun h => absurd (mem_univ x) h)]
    simp
  have hwc (w : Fin k → B) (x : B) : wordCount w x = Fintype.card {i // w i = x} := by
    rw [wordCount, Fintype.card_subtype]
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and]
    exact Subtype.coe_inj
  have htype : (univ.filter fun w : Fin k → B => ∀ β ∈ B, wordCount w β = κ β) =
      MathlibExt.InformationTheory.MethodOfTypes.typeClass s := by
    ext w
    rw [mem_filter, MathlibExt.InformationTheory.MethodOfTypes.mem_typeClass]
    simp only [mem_univ, true_and]
    constructor
    · intro h
      apply Sym.ext
      ext x
      rw [MathlibExt.InformationTheory.MethodOfTypes.count_seqType, hcount, ← hwc]
      exact h x x.property
    · intro h β hβ
      have := congrArg (fun t : Sym B k => (t : Multiset B).count ⟨β, hβ⟩) h
      simp only [MathlibExt.InformationTheory.MethodOfTypes.count_seqType, hcount] at this
      rw [← hwc] at this
      exact this
  have hmain := MathlibExt.InformationTheory.MethodOfTypes.card_typeClass_mul_prod_factorial s
  rw [htype]
  rw [← hmain]
  congr 1
  rw [← Finset.prod_coe_sort B]
  exact prod_congr rfl fun x _ => by rw [hcount]

-- `α ^ s₀ α ^ k` is the product of the other roots raised to their multiplicities.
private lemma cpow_pole_mul_pow {ℓ : ℕ} {α : ℝ} (hα : 1 < α) (κ : ℂ → ℕ) (n : ℤ)
    (h0 : ∀ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, β ≠ 0) :
    (α : ℂ) ^ lGeneralizedFibonacciZetaPole ℓ α κ n *
        (α : ℂ) ^ (∑ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, κ β) =
      ∏ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, β ^ κ β := by
  have hαpos : 0 < α := by linarith
  have hα0 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hαpos.ne'
  have hL : Complex.log (α : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_log hαpos.le]
    exact Complex.ofReal_ne_zero.mpr (Real.log_pos hα).ne'
  have hαK : (α : ℂ) ^ (∑ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, κ β) =
      Complex.exp (((∑ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, κ β : ℕ) : ℂ) *
        Complex.log α) := by
    rw [Complex.exp_nat_mul, Complex.exp_log hα0]
  rw [Complex.cpow_def_of_ne_zero hα0, hαK, ← Complex.exp_add, lGeneralizedFibonacciZetaPole]
  have he : Complex.log (α : ℂ) * (-((∑ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, κ β : ℕ) : ℂ) +
      (2 * (n : ℂ) * (Real.pi : ℂ) * Complex.I +
        ∑ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, (κ β : ℂ) * Complex.log β) /
          Complex.log (α : ℂ)) +
      ((∑ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, κ β : ℕ) : ℂ) * Complex.log α =
      (n : ℂ) * (2 * Real.pi * Complex.I) +
        ∑ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, (κ β : ℂ) * Complex.log β := by
    field_simp
    ring
  rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_sum]
  exact prod_congr rfl fun β hβ => by rw [Complex.exp_nat_mul, Complex.exp_log (h0 β hβ)]

-- Rewriting the residue factor with `α ^ s₀ α ^ k = ∏ β ^ κ(β)`.
private lemma residue_factor {ℓ : ℕ} {α d : ℝ} (hα : 1 < α) (hd : 0 < d) (κ : ℂ → ℕ) (n : ℤ)
    (c : ℂ → ℂ) (h0 : ∀ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, β ≠ 0) :
    (d : ℂ) ^ (-lGeneralizedFibonacciZetaPole ℓ α κ n) *
        ∏ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, (c β / d) ^ κ β =
      ((d : ℂ) * (α : ℂ)⁻¹) ^ (-lGeneralizedFibonacciZetaPole ℓ α κ n) *
        ((d : ℂ) * (α : ℂ)⁻¹) ^
          (-((∑ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, κ β : ℕ) : ℂ)) *
        ∏ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, (c β * β⁻¹) ^ κ β := by
  set s₀ := lGeneralizedFibonacciZetaPole ℓ α κ n with hs₀
  set K := ∑ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, κ β with hK
  have hαpos : 0 < α := by linarith
  have hα0 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hαpos.ne'
  have hd0 : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have harg : (α : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hαpos.le]
    exact Real.pi_ne_zero.symm
  have hsplit : ((d : ℂ) * (α : ℂ)⁻¹) ^ (-s₀) = (d : ℂ) ^ (-s₀) * (α : ℂ) ^ s₀ := by
    rw [← Complex.ofReal_inv, Complex.mul_cpow_ofReal_nonneg hd.le (inv_nonneg.mpr hαpos.le),
      Complex.ofReal_inv, Complex.inv_cpow _ _ harg, Complex.cpow_neg (α : ℂ) s₀, inv_inv]
  have hKpow : ((d : ℂ) * (α : ℂ)⁻¹) ^ (-((K : ℕ) : ℂ)) = ((d : ℂ) ^ K)⁻¹ * (α : ℂ) ^ K := by
    rw [Complex.cpow_neg, Complex.cpow_natCast, mul_pow, inv_pow, mul_inv, inv_inv]
  have hprod1 : ∏ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, (c β / d) ^ κ β =
      (∏ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, c β ^ κ β) / (d : ℂ) ^ K := by
    simp only [div_pow]
    rw [prod_div_distrib, prod_pow_eq_pow_sum]
  have hprod2 : ∏ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, (c β * β⁻¹) ^ κ β =
      (∏ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, c β ^ κ β) *
        (∏ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, β ^ κ β)⁻¹ := by
    simp only [mul_pow, inv_pow]
    rw [prod_mul_distrib, prod_inv_distrib]
  have key := cpow_pole_mul_pow hα κ n h0
  rw [← hs₀, ← hK] at key
  have hβprod : ∏ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, β ^ κ β ≠ 0 :=
    prod_ne_zero_iff.mpr fun β hβ => pow_ne_zero _ (h0 β hβ)
  have hαs : (α : ℂ) ^ s₀ ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hα0]
    exact Complex.exp_ne_zero _
  rw [hsplit, hKpow, hprod1, hprod2, ← key]
  field_simp

end Residue

/-- **Residues of the ℓ-generalized Fibonacci zeta function.** Let $\ell \ge 2$, let $F$ be an
$\ell$-generalized Fibonacci sequence, and let $\alpha > 1$ be a real number with
$\alpha^\ell = \sum_{i<\ell} \alpha^i$. Let $R$ be the set of complex roots of
$X^\ell - \sum_{i<\ell} X^i$ other than $\alpha$, let $s_{\kappa,n}$ be the possible pole and
$\rho_{\kappa,n}$ the residue expression indexed by a function $\kappa$ from $\mathbb{C}$ to the
natural numbers and an integer $n$, and let $S$ be the set of all possible poles $s_{\kappa,n}$.
Fix $\kappa$ and $n$ such that whenever $s_{\kappa',n'} = s_{\kappa,n}$, we have $n' = n$ and
$\kappa'(\beta) = \kappa(\beta)$ for every $\beta \in R$. Let $f : \mathbb{C} \to \mathbb{C}$
satisfy $f(s) = \sum_{m \ge 1} F_m^{-s}$ (principal complex powers) for every $s$ with
$\operatorname{Re} s > 0$, and let $f$ be complex differentiable at every point outside $S$.
Then $(s - s_{\kappa,n}) f(s)$ tends to $\rho_{\kappa,n}$ as $s$ tends to $s_{\kappa,n}$ with
$s \ne s_{\kappa,n}$.

The hypothesis that $(\kappa, n)$ is the only index of its pole is not in the paper: when
different indices give the same pole, their residue contributions add up, a case the printed
formula does not address.

Source: Nabin Kumar Meher and Dilip Kumar Sahoo, *Analytic Continuation of the
ℓ-Generalized Fibonacci Zeta Function*, INTEGERS 24 (2024), Article A85, Theorem 1
(residue formula). -/
public theorem lGeneralizedFibonacciZeta_residue
    (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (F : ℤ → ℤ)
    (hF : IsLGeneralizedFibonacci ℓ F) (α : ℝ) (hα : 1 < α)
    (hαroot : α ^ ℓ = ∑ i ∈ Finset.range ℓ, α ^ i)
    (κ : ℂ → ℕ) (n : ℤ)
    (hunique : ∀ (κ' : ℂ → ℕ) (n' : ℤ),
      lGeneralizedFibonacciZetaPole ℓ α κ' n' =
          lGeneralizedFibonacciZetaPole ℓ α κ n →
        n' = n ∧
          ∀ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, κ' β = κ β)
    (f : ℂ → ℂ)
    (hseries : ∀ s : ℂ, 0 < s.re →
      f s = ∑' j : ℕ, ((F ((j : ℤ) + 1) : ℂ) ^ (-s)))
    (hregular : ∀ s : ℂ, s ∉ lGeneralizedFibonacciZetaPoleSet ℓ α →
      DifferentiableAt ℂ f s) :
    Tendsto
      (fun s : ℂ =>
        (s - lGeneralizedFibonacciZetaPole ℓ α κ n) * f s)
      (𝓝[≠] lGeneralizedFibonacciZetaPole ℓ α κ n)
      (𝓝 (lGeneralizedFibonacciZetaResidue ℓ α κ n)) := by
  classical
  obtain ⟨d, hd, hdC, f₀, hser₀, hdiff₀, hres₀⟩ :=
    continuation_with_residue ℓ hℓ F hF α hα hαroot
  set S := lGeneralizedFibonacciZetaPoleSet ℓ α with hS
  set s₀ := lGeneralizedFibonacciZetaPole ℓ α κ n with hs₀
  -- `f` agrees with the explicit continuation `f₀` off the possible poles.
  have hopen : IsOpen Sᶜ := isOpen_compl_poleSet hℓ hα hαroot
  have hconn : IsPreconnected Sᶜ :=
    ((countable_poleSet ℓ α).isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected
  have h1 : (1 : ℂ) ∈ Sᶜ := by
    rintro ⟨κ', n', h⟩
    have := re_pole_nonpos hℓ hα hαroot κ' n'
    rw [← h] at this
    norm_num at this
  have hfa : AnalyticOnNhd ℂ f Sᶜ :=
    DifferentiableOn.analyticOnNhd (fun s hs => (hregular s hs).differentiableWithinAt) hopen
  have hf₀a : AnalyticOnNhd ℂ f₀ Sᶜ :=
    DifferentiableOn.analyticOnNhd (fun s hs => (hdiff₀ s hs).differentiableWithinAt) hopen
  have hnear : f =ᶠ[𝓝 1] f₀ := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (0 : ℝ) < (1 : ℂ).re by norm_num)] with s hs
    rw [hseries s hs, hser₀ s hs]
  have heq : Set.EqOn f f₀ Sᶜ := hfa.eqOn_of_preconnected_of_eventuallyEq hf₀a hconn h1 hnear
  -- The limit for `f₀` is the sum of the residues of the words.
  obtain ⟨N, hN⟩ := hres₀ s₀
  set k := ∑ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, κ β with hk
  have hlim := hN (max N (k + 1)) (le_max_left _ _)
  have hval : (∑ k' ∈ range (max N (k + 1)),
      ∑ w : Fin k' → lGeneralizedFibonacciOtherRoots ℓ α,
        wordResidue (fun s => (d : ℂ) ^ (-s)) (Complex.log α)
          (fun β : lGeneralizedFibonacciOtherRoots ℓ α =>
            lGeneralizedFibonacciCoefficient ℓ β / d)
          (fun β : lGeneralizedFibonacciOtherRoots ℓ α => Complex.log β - Complex.log α)
          w s₀) = lGeneralizedFibonacciZetaResidue ℓ α κ n := by
    have h0 : ∀ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, β ≠ 0 := fun β hβ =>
      root_ne_zero (by omega)
        (mem_characteristic_roots.mp (Multiset.mem_toFinset.mp (mem_of_mem_erase hβ)))
    -- a word has a vanishing denominator at `s₀` exactly when its multiplicities are `κ`
    have hcond : ∀ {k' : ℕ} (w : Fin k' → lGeneralizedFibonacciOtherRoots ℓ α),
        exponentialRatio (Complex.log α)
            (wordRate (fun β : lGeneralizedFibonacciOtherRoots ℓ α =>
              Complex.log β - Complex.log α) w) s₀ = 1 ↔
          ∀ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, wordCount w β = κ β := by
      intro k' w
      constructor
      · intro h
        obtain ⟨m, hm⟩ := eq_pole_of_ratio_eq_one hα w h
        exact (hunique (wordCount w) m hm.symm).2
      · exact ratio_eq_one_of_wordCount hα w κ n
    -- only the words of length `k` contribute
    rw [Finset.sum_eq_single_of_mem k
      (mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right _ _)))]
    swap
    · intro k' _ hk'
      refine sum_eq_zero fun w _ => ?_
      have hw : ∑ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, wordCount w β = k' := by
        simpa [wordCount] using (Finset.card_eq_sum_card_fiberwise (s := univ)
          (f := fun i : Fin k' => (w i : ℂ)) fun i _ => (w i).property).symm
      have hc : ¬ exponentialRatio (Complex.log α)
          (wordRate (fun β : lGeneralizedFibonacciOtherRoots ℓ α =>
            Complex.log β - Complex.log α) w) s₀ = 1 := fun h =>
        hk' (hw.symm.trans (sum_congr rfl ((hcond w).mp h)))
      simp only [wordResidue, hc, ↓reduceIte, mul_zero]
    -- the words with multiplicities `κ` all contribute the same amount
    have hprodw : ∀ w : Fin k → lGeneralizedFibonacciOtherRoots ℓ α,
        (∀ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, wordCount w β = κ β) →
        ∏ i, lGeneralizedFibonacciCoefficient ℓ (w i) / d =
          ∏ β ∈ lGeneralizedFibonacciOtherRoots ℓ α,
            (lGeneralizedFibonacciCoefficient ℓ β / d) ^ κ β := by
      intro w hw
      rw [← Finset.prod_fiberwise univ w (fun i => lGeneralizedFibonacciCoefficient ℓ (w i) / d),
        ← Finset.prod_coe_sort (lGeneralizedFibonacciOtherRoots ℓ α)]
      refine prod_congr rfl fun x _ => ?_
      rw [prod_congr rfl fun i hi => by rw [(mem_filter.mp hi).2], prod_const]
      congr 1
      rw [← hw x x.property, wordCount]
      congr 1
      ext i
      simp only [mem_filter, mem_univ, true_and]
      exact Subtype.coe_inj.symm
    set X : ℂ := (d : ℂ) ^ (-s₀) * Ring.choose (-s₀) k *
      (∏ β ∈ lGeneralizedFibonacciOtherRoots ℓ α,
        (lGeneralizedFibonacciCoefficient ℓ β / d) ^ κ β) * (Complex.log α)⁻¹ with hX
    have hterm : ∀ w : Fin k → lGeneralizedFibonacciOtherRoots ℓ α,
        wordResidue (fun s => (d : ℂ) ^ (-s)) (Complex.log α)
            (fun β : lGeneralizedFibonacciOtherRoots ℓ α =>
              lGeneralizedFibonacciCoefficient ℓ β / d)
            (fun β : lGeneralizedFibonacciOtherRoots ℓ α => Complex.log β - Complex.log α)
            w s₀ =
          if ∀ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, wordCount w β = κ β then X else 0 := by
      intro w
      by_cases hw : ∀ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, wordCount w β = κ β
      · have hc := (hcond w).mpr hw
        rw [ite_eq_left_of_eq_true _ _ (eq_true hw)]
        simp only [wordResidue, wordAmplitude, hc, ↓reduceIte]
        rw [hprodw w hw, hX]
      · have hc : ¬ exponentialRatio (Complex.log α)
            (wordRate (fun β : lGeneralizedFibonacciOtherRoots ℓ α =>
              Complex.log β - Complex.log α) w) s₀ = 1 := fun h => hw ((hcond w).mp h)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hw)]
        simp only [wordResidue, hc, ↓reduceIte, mul_zero]
    rw [sum_congr rfl fun w _ => hterm w, Finset.sum_ite, sum_const_zero, add_zero, sum_const,
      nsmul_eq_mul]
    -- count the words and compare with the residue expression
    have hW : (((univ.filter fun w : Fin k → lGeneralizedFibonacciOtherRoots ℓ α =>
        ∀ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, wordCount w β = κ β).card : ℕ) : ℂ) =
        (k.factorial : ℂ) / ∏ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, ((κ β).factorial : ℂ) := by
      have h := card_words_mul_prod_factorial (B := lGeneralizedFibonacciOtherRoots ℓ α) κ hk.symm
      rw [eq_div_iff (prod_ne_zero_iff.mpr fun β _ =>
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
      exact_mod_cast h
    have hfac := residue_factor hα hd κ n (lGeneralizedFibonacciCoefficient ℓ) h0
    rw [← hs₀, ← hk] at hfac
    rw [hW, hX]
    simp only [lGeneralizedFibonacciZetaResidue]
    rw [← hs₀, ← hk, ← hdC]
    linear_combination ((k.factorial : ℂ) /
      (∏ β ∈ lGeneralizedFibonacciOtherRoots ℓ α, ((κ β).factorial : ℂ)) *
        Ring.choose (-s₀) k * (Complex.log α)⁻¹) * hfac
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_notMem_poleSet hℓ hα hαroot s₀] with s hs
  rw [heq hs]

end

end MetaMathlibExt
