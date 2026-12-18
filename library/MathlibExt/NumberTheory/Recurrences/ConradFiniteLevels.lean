/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.SkolemMahlerLech
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite level sets of a second-order integer recurrence

## References

* Keith Conrad, [*Strassmann’s theorem and an application*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/strassmannapplication.pdf), §1, equations (1.1)–(1.2), and §3, Theorem 3.9, pp. 5–6.
-/

open Filter
open scoped ComplexConjugate

namespace LinearRecurrence

private lemma no_constant_progression {u : ℕ → ℤ} (h₀ : u 0 = 1) (h₁ : u 1 = 1)
    (hr : ∀ n, u (n + 2) = 2 * u (n + 1) - 3 * u n) {r d : ℕ} (hd : 0 < d) {c : ℤ}
    (hc : ∀ t, u (r + d * t) = c) : False := by
  have hodd (n : ℕ) : u n % 2 = 1 := by
    induction n using Nat.twoStepInduction with
    | zero => rw [h₀]; decide
    | one => rw [h₁]; decide
    | more n h _ => rw [hr]; omega
  have hcn : c ≠ 0 := by have h := hodd (r + d * 0); rw [hc] at h; omega
  let z : ℂ := ⟨1, Real.sqrt 2⟩
  have hz : z ^ 2 - 2 * z + 3 = 0 := by
    apply Complex.ext <;> simp [z, pow_two, Complex.mul_re, Complex.mul_im, Real.mul_self_sqrt]
    <;> ring
  have hb : conj z ^ 2 - 2 * conj z + 3 = 0 := by
    simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] using congrArg conj hz
  have hpair (n : ℕ) : 2 * (u n : ℂ) = z ^ n + conj z ^ n := by
    induction n using Nat.twoStepInduction with
    | zero => simp [h₀]; norm_num
    | one => rw [h₁]; apply Complex.ext <;> norm_num [z]
    | more n ha hb' =>
      rw [hr]; push_cast; rw [pow_add, pow_add]
      linear_combination 2 * hb' - 3 * ha - z ^ n * hz - conj z ^ n * hb
  have hn : 1 < ‖z‖ := by
    have hnrm : ‖z‖ ^ 2 = 3 := by
      rw [Complex.sq_norm]; simp [z, Complex.normSq_apply, Real.mul_self_sqrt]
      norm_num
    nlinarith [norm_nonneg z]
  have hzn : z ^ d ≠ 1 := fun h ↦ (one_lt_pow₀ hn hd.ne').ne' (by simpa using congrArg norm h)
  have hbn : conj z ^ d ≠ 1 := fun h ↦ hzn (by simpa using congrArg conj h)
  have eval (t : ℕ) : 2 * (c : ℂ) = z ^ r * (z ^ d) ^ t + conj z ^ r * (conj z ^ d) ^ t := by
    simpa [hc, pow_add, pow_mul] using hpair (r + d * t)
  have e₀ := eval 0; have e₁ := eval 1; have e₂ := eval 2
  simp only [pow_zero, pow_one, mul_one] at e₀ e₁
  have eq : 2 * (c : ℂ) * (z ^ d - 1) * (conj z ^ d - 1) = 0 := by
    linear_combination e₂ - (z ^ d + conj z ^ d) * e₁ + z ^ d * conj z ^ d * e₀
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast hcn))
    (sub_ne_zero.mpr hzn)) (sub_ne_zero.mpr hbn)) eq

/-- **Escape of the recurrence with coefficients $2,-3$.** If $a_0=a_1=1$ and
$a_{n+2}=2a_{n+1}-3a_n$, then for each integer $c$ there are only finitely many $n\ge0$ with
$a_n=c$. Equivalently, $|a_n|$ tends to infinity.

Source: Keith Conrad, [*Strassmann’s theorem and an application*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/strassmannapplication.pdf),
§1, equations (1.1)–(1.2), and §3, Theorem 3.9, pp. 5–6. -/
public theorem conrad_finite_levels {u : ℕ → ℤ} (h₀ : u 0 = 1) (h₁ : u 1 = 1)
    (hr : ∀ n, u (n + 2) = 2 * u (n + 1) - 3 * u n) :
    (∀ c : ℤ, {n | u n = c}.Finite) ∧ Tendsto (fun n ↦ (u n).natAbs) atTop atTop := by
  classical
  have hfin (c : ℤ) : {n | u n = c}.Finite := by
    let v (n : ℕ) : ℚ := (u n : ℚ) - c
    let coef (i : ℕ) : ℚ := if i = 0 then 3 else if i = 1 then -5 else 3
    have hrec (n : ℕ) : v (n + 3) = ∑ i ∈ Finset.range 3, coef i * v (n + i) := by
      have ha : (u (n + 2) : ℚ) = 2 * u (n + 1) - 3 * u n := by exact_mod_cast hr n
      have hb : (u (n + 3) : ℚ) = 2 * u (n + 2) - 3 * u (n + 1) := by exact_mod_cast hr (n + 1)
      simp [Finset.sum_range_succ, v, coef]; linarith
    obtain ⟨S, P, hP, he⟩ := MetaMathlibExt.skolemMahlerLech 3 coef v hrec
    have hzero (n : ℕ) : v n = 0 ↔ u n = c := by simp [v, sub_eq_zero]
    have hnone : P = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact no_constant_progression h₀ h₁ hr (r := z.1) (hP z hz) (c := c) (fun t ↦ by
        apply (hzero _).mp
        change z.1 + z.2 * t ∈ {n | v n = 0}
        rw [he]; right; exact Set.mem_iUnion.mpr ⟨z, Set.mem_iUnion.mpr ⟨hz, ⟨t, rfl⟩⟩⟩)
    simp only [hnone, Finset.coe_empty, Set.mem_empty_iff_false, Set.iUnion_of_empty,
      Set.iUnion_empty, Set.union_empty, hzero] at he
    rw [he]; exact S.finite_toSet
  refine ⟨hfin, tendsto_atTop.mpr fun k ↦ ?_⟩
  have hh : (u ⁻¹' Set.Icc (-(k : ℤ)) (k : ℤ)).Finite :=
    (Set.finite_Icc _ _).preimage' (fun i _ ↦ hfin i)
  have ev := hh.compl_mem_cofinite
  rw [Nat.cofinite_eq_atTop] at ev
  filter_upwards [ev] with n hn
  simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_Icc] at hn
  omega

end LinearRecurrence
