/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsHasSumLogDerivZero

/-!
# Tests for `SelbergClassFunction.hasSum_logDeriv_zero`

The tests derive corollaries of the expansion of `F^(k+1)(s) / F^(k)(s)`:

* the leading term `l = 0`, `n_0 = ℓ` equals `-log ℓ`, so the other terms sum to
  `F^(k+1)(s) / F^(k)(s) + log ℓ`;
* the expansion as a sum over exactly the tuples with `n_0 ≥ ℓ` and `n_1, …, n_l ≥ ℓ + 1`;
* the case `k = 1`, `ℓ = 3`, where the hypothesis `a(2) = 0` is used, with the values of
  individual terms in both branches of the summand: `(3, 4)` contributes a nonzero term, while
  `(3, 3)` (whose formula is nonzero) and `(2)` lie outside the range of summation.
-/

namespace MathlibExtTest.NumberTheory.SelbergClassDerivativeAPointsHasSumLogDerivZero

open MetaMathlibExt

/-- **Leading term.** The term indexed by `l = 0`, `n_0 = ℓ` is `-log ℓ`, so the remaining terms
sum to `F^(k+1)(s) / F^(k)(s) + log ℓ`. -/
example (F : SelbergClassFunction) (k : ℕ) (hk : 1 ≤ k) (ℓ : ℕ) (hℓ : 2 ≤ ℓ)
    (hℓF : F.coeff ℓ ≠ 0) (hmin : ∀ n, 2 ≤ n → n < ℓ → F.coeff n = 0) :
    let Φ (s : ℂ) (p : Σ l : ℕ, Fin (l + 1) → ℕ) : ℂ :=
      if ℓ ≤ p.2 0 ∧ ∀ i : Fin p.1, ℓ + 1 ≤ p.2 i.succ then
        (-1 / (F.coeff ℓ * (Real.log ℓ : ℂ) ^ k)) ^ (p.1 + 1) *
          (Real.log (p.2 0 : ℝ) : ℂ) ^ (k + 1) *
          (∏ i : Fin p.1, (Real.log (p.2 i.succ : ℝ) : ℂ) ^ k) *
          (ℓ : ℂ) ^ (((p.1 + 1 : ℕ) : ℂ) * s) *
          (∏ i, F.coeff (p.2 i)) / ∏ i, ((p.2 i : ℕ) : ℂ) ^ s
      else 0
    ∃ E : ℝ, ∀ s : ℂ, E ≤ s.re →
      Φ s ⟨0, fun _ ↦ ℓ⟩ = -Real.log ℓ ∧
      HasSum (Function.update (Φ s) ⟨0, fun _ ↦ ℓ⟩ 0)
        (iteratedDeriv (k + 1) F.toFun s / iteratedDeriv k F.toFun s + Real.log ℓ) := by
  intro Φ
  obtain ⟨E, hE⟩ := F.hasSum_logDeriv_zero k hk ℓ hℓ hℓF hmin
  refine ⟨E, fun s hs ↦ ?_⟩
  have hlead : Φ s ⟨0, fun _ ↦ ℓ⟩ = -Real.log ℓ := by
    have hlog : (Real.log ℓ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast (by omega : 1 < ℓ))).ne'
    have hℓs : (ℓ : ℂ) ^ s ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]
      exact fun h ↦ by norm_cast at h; omega
    rw [show Φ s ⟨0, fun _ ↦ ℓ⟩ = _ from ite_eq_left ⟨le_rfl, fun i ↦ i.elim0⟩]
    simp only [zero_add, pow_one, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, Nat.cast_one,
      one_mul]
    field_simp
    ring
  refine ⟨hlead, ?_⟩
  have h : HasSum (Function.update (Φ s) ⟨0, fun _ ↦ ℓ⟩ 0)
      (0 - Φ s ⟨0, fun _ ↦ ℓ⟩ + iteratedDeriv (k + 1) F.toFun s / iteratedDeriv k F.toFun s) :=
    (hE s hs).update ⟨0, fun _ ↦ ℓ⟩ 0
  rwa [hlead, zero_sub, neg_neg, add_comm (Real.log ℓ : ℂ)] at h

/-- **The range of summation.** The expansion is a sum over exactly the tuples with `n_0 ≥ ℓ`
and `n_1, …, n_l ≥ ℓ + 1`. -/
example (F : SelbergClassFunction) (k : ℕ) (hk : 1 ≤ k) (ℓ : ℕ) (hℓ : 2 ≤ ℓ)
    (hℓF : F.coeff ℓ ≠ 0) (hmin : ∀ n, 2 ≤ n → n < ℓ → F.coeff n = 0) :
    let S : Set (Σ l : ℕ, Fin (l + 1) → ℕ) := {p | ℓ ≤ p.2 0 ∧ ∀ i : Fin p.1, ℓ + 1 ≤ p.2 i.succ}
    ∃ E : ℝ, ∀ s : ℂ, E ≤ s.re →
      HasSum (fun p : S ↦
          (-1 / (F.coeff ℓ * (Real.log ℓ : ℂ) ^ k)) ^ (p.1.1 + 1) *
            (Real.log (p.1.2 0 : ℝ) : ℂ) ^ (k + 1) *
            (∏ i : Fin p.1.1, (Real.log (p.1.2 i.succ : ℝ) : ℂ) ^ k) *
            (ℓ : ℂ) ^ (((p.1.1 + 1 : ℕ) : ℂ) * s) *
            (∏ i, F.coeff (p.1.2 i)) / ∏ i, ((p.1.2 i : ℕ) : ℂ) ^ s)
        (iteratedDeriv (k + 1) F.toFun s / iteratedDeriv k F.toFun s) := by
  intro S
  obtain ⟨E, hE⟩ := F.hasSum_logDeriv_zero k hk ℓ hℓ hℓF hmin
  refine ⟨E, fun s hs ↦ ((hasSum_subtype_iff_of_support_subset (s := S) fun p hp ↦ ?_).mpr
    (hE s hs)).congr_fun fun p ↦ (ite_eq_left p.2).symm⟩
  by_contra hS
  exact hp (ite_eq_right hS)

/-- **The case `k = 1`, `ℓ = 3`.** If `a(2) = 0` and `a(3) ≠ 0`, the expansion of
`F''(s) / F'(s)` holds for large `Re s`; the hypothesis `a(2) = 0` gives the minimality of
`ℓ = 3`. The tuple `(n_0, n_1) = (3, 4)` lies in the range of summation and contributes
`log 4 · a(4) · 3^s / (a(3) · 4^s)`; the tuple `(3, 3)` lies outside it (`n_1 < ℓ + 1`) and
contributes nothing, although the formula for its term is nonzero; the tuple `(2)` also lies
outside it (`n_0 < ℓ`). -/
example (F : SelbergClassFunction) (h2 : F.coeff 2 = 0) (h3 : F.coeff 3 ≠ 0) :
    let formula (s : ℂ) (p : Σ l : ℕ, Fin (l + 1) → ℕ) : ℂ :=
      (-1 / (F.coeff 3 * (Real.log 3 : ℂ) ^ 1)) ^ (p.1 + 1) *
        (Real.log (p.2 0 : ℝ) : ℂ) ^ (1 + 1) *
        (∏ i : Fin p.1, (Real.log (p.2 i.succ : ℝ) : ℂ) ^ 1) *
        ((3 : ℕ) : ℂ) ^ (((p.1 + 1 : ℕ) : ℂ) * s) *
        (∏ i, F.coeff (p.2 i)) / ∏ i, ((p.2 i : ℕ) : ℂ) ^ s
    let Φ (s : ℂ) (p : Σ l : ℕ, Fin (l + 1) → ℕ) : ℂ :=
      if 3 ≤ p.2 0 ∧ ∀ i : Fin p.1, 3 + 1 ≤ p.2 i.succ then formula s p else 0
    (∃ E : ℝ, ∀ s : ℂ, E ≤ s.re →
      HasSum (Φ s) (iteratedDeriv (1 + 1) F.toFun s / iteratedDeriv 1 F.toFun s)) ∧
    ∀ s : ℂ,
      Φ s ⟨1, ![3, 4]⟩ = (Real.log 4 : ℂ) * F.coeff 4 * (3 : ℂ) ^ s / (F.coeff 3 * (4 : ℂ) ^ s) ∧
      Φ s ⟨1, ![3, 3]⟩ = 0 ∧ formula s ⟨1, ![3, 3]⟩ ≠ 0 ∧
      Φ s ⟨0, ![2]⟩ = 0 := by
  intro formula Φ
  refine ⟨F.hasSum_logDeriv_zero 1 le_rfl 3 (by norm_num) h3 fun n hn hn3 ↦ ?_, fun s ↦ ?_⟩
  · obtain rfl : n = 2 := by omega
    exact h2
  have hlog : (Real.log 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'
  have hlog' : Complex.log 3 ≠ 0 := by simpa using hlog
  have hs3 : (3 : ℂ) ^ s ≠ 0 := by simp [Complex.cpow_eq_zero_iff]
  have hs4 : (4 : ℂ) ^ s ≠ 0 := by simp [Complex.cpow_eq_zero_iff]
  have h34 : 3 ≤ (![3, 4] : Fin 2 → ℕ) 0 ∧ ∀ i : Fin 1, 3 + 1 ≤ (![3, 4] : Fin 2 → ℕ) i.succ := by
    decide
  have h33 : ¬ (3 ≤ (![3, 3] : Fin 2 → ℕ) 0 ∧
      ∀ i : Fin 1, 3 + 1 ≤ (![3, 3] : Fin 2 → ℕ) i.succ) := by
    decide
  have h2' : ¬ (3 ≤ (![2] : Fin 1 → ℕ) 0 ∧ ∀ i : Fin 0, 3 + 1 ≤ (![2] : Fin 1 → ℕ) i.succ) := by
    decide
  refine ⟨?_, ite_eq_right h33, ?_, ite_eq_right h2'⟩
  · rw [show Φ s ⟨1, ![3, 4]⟩ = formula s ⟨1, ![3, 4]⟩ from ite_eq_left h34]
    simp only [formula, Fin.prod_univ_succ, Fin.prod_univ_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one, Complex.cpow_nat_mul,
      Nat.cast_ofNat, pow_one, mul_one, div_pow, mul_pow]
    field_simp
    ring
  · simp only [formula, Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Matrix.cons_val_fin_one, Complex.cpow_nat_mul, Nat.cast_ofNat,
      pow_one, mul_one]
    simp [hlog', hs3, h3]

end MathlibExtTest.NumberTheory.SelbergClassDerivativeAPointsHasSumLogDerivZero
