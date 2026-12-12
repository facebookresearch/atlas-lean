/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Rat.HasseMinkowski
import MathlibExt.NumberTheory.Padics.HilbertSymbol.Ternary
import Mathlib.NumberTheory.SumFourSquares

/-!
# Isotropy in at least five variables

## References

* R. Schulze-Pillot, *Lecture Notes on Quadratic Forms and their Arithmetic*,
  arXiv:2008.12847v2 (2021), Theorem 5.31, pp. 71–72, and Theorem 6.1 and Corollary 6.3,
  pp. 73–75. The dimension condition in Theorem 5.31 is needed in Corollary 6.3.
  https://arxiv.org/abs/2008.12847v2
-/

public section

namespace Padic

variable {p : ℕ} [Fact p.Prime]

-- If sums of two squares were squares, so would be every sum of four squares, including p.
private theorem exists_sum_sq_not_isSquare : ∃ x y : ℚ_[p], ¬IsSquare (x ^ 2 + y ^ 2) := by
  by_contra! h
  obtain ⟨a, b, c, d, habcd⟩ := Nat.sum_four_squares p
  obtain ⟨s, hs⟩ := h a b
  obtain ⟨t, ht⟩ := h c d
  obtain ⟨u, hu⟩ := h s t
  have he : (p : ℚ_[p]) = u ^ 2 := by
    have he' : (a : ℚ_[p]) ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = p := by exact_mod_cast habcd
    linear_combination -he' + hs + ht + hu
  have hv := congrArg Padic.valuation he
  rw [valuation_p, valuation_pow] at hv
  omega

-- A nondegenerate binary form cannot take all its values in a single square class.
private theorem exists_binary_nonsquare (a b : ℚ_[p]) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ x y : ℚ_[p], ¬IsSquare (a * x ^ 2 + b * y ^ 2) := by
  by_contra! h
  have h₁ : IsSquare a := by simpa using h 1 0
  have h₂ : IsSquare b := by simpa using h 0 1
  obtain ⟨s, rfl⟩ := h₁
  obtain ⟨t, rfl⟩ := h₂
  obtain ⟨x, y, hxy⟩ := exists_sum_sq_not_isSquare (p := p)
  apply hxy
  convert h (x / s) (y / t) using 1
  field_simp [left_ne_zero_of_mul ha, left_ne_zero_of_mul hb]

private theorem isotropic_five (a : Fin 5 → ℚ_[p]) (ha : ∀ i, a i ≠ 0) :
    ∃ x : Fin 5 → ℚ_[p], x ≠ 0 ∧ ∑ i, a i * x i ^ 2 = 0 := by
  let A (i : Fin 5) := Units.mk0 (a i) (ha i)
  let D := a 0 * a 1 * a 2
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero (ha 0) (ha 1)) (ha 2)
  obtain ⟨s, t, hst⟩ := exists_binary_nonsquare (D * a 3) (D * a 4)
    (mul_ne_zero hD (ha 3)) (mul_ne_zero hD (ha 4))
  let q := a 3 * s ^ 2 + a 4 * t ^ 2
  have hq : ¬IsSquare (D * q) := by simpa only [q, mul_add, mul_assoc] using hst
  have hq0 : q ≠ 0 := fun hz ↦ hq (by simp [hz])
  let u := Units.mk0 (-q) (neg_ne_zero.mpr hq0)
  obtain ⟨x, y, z, h⟩ := ((padicHilbertSymbol.ternary_criteria (A 0) (A 1) (A 2)).2 u).mpr
    (Or.inr (by simpa [u, A, D, mul_comm] using hq))
  change a 0 * x ^ 2 + a 1 * y ^ 2 + a 2 * z ^ 2 = -q at h
  refine ⟨![x, y, z, s, t], fun hz ↦ hq0 ?_, ?_⟩
  · have hs := congrFun hz 3
    have ht := congrFun hz 4
    change s = 0 at hs
    change t = 0 at ht
    simp [q, hs, ht]
  · simp [Fin.sum_univ_succ]
    linear_combination h

/-- **Isotropy over the $p$-adic numbers.** For every prime $p$, a diagonal quadratic form in
$n\ge5$ variables over $\mathbb Q_p$ with nonzero coefficients has a nontrivial zero.
Schulze-Pillot, *Lecture Notes on Quadratic Forms and their Arithmetic*, Theorem 5.31. -/
theorem exists_diagonal_eq_zero_of_five_le {n : ℕ} (hn : 5 ≤ n) (a : Fin n → ℚ_[p])
    (ha : ∀ i, a i ≠ 0) : ∃ x : Fin n → ℚ_[p], x ≠ 0 ∧ ∑ i, a i * x i ^ 2 = 0 := by
  induction n, hn using Nat.le_induction with
  | base => exact isotropic_five a ha
  | succ n hn ih =>
    obtain ⟨x, hx, h⟩ := ih (fun i ↦ a i.succ) (fun i ↦ ha i.succ)
    exact ⟨Fin.cons 0 x, fun h0 ↦ hx (funext fun i ↦ congrFun h0 i.succ), by
      simpa [Fin.sum_univ_succ] using h⟩

end Padic

/-- **Meyer's theorem for rational diagonal forms.** A rational diagonal quadratic form in at
least five variables with a positive coefficient and a negative coefficient has a nontrivial
rational zero. Schulze-Pillot, *Lecture Notes on Quadratic Forms and their Arithmetic*,
Theorems 5.31 and 6.1, and Corollary 6.3. -/
theorem Rat.exists_diagonal_eq_zero_of_indefinite_of_five_le {n : ℕ} (hn : 5 ≤ n) (a : Fin n → ℚ)
    (hpos : ∃ i, 0 < a i) (hneg : ∃ j, a j < 0) :
    ∃ x : Fin n → ℚ, x ≠ 0 ∧ ∑ i, a i * x i ^ 2 = 0 := by
  classical
  by_cases h : ∀ i, a i ≠ 0
  swap
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact ⟨Pi.single i 1, by simp, by simp [Pi.single_apply, hi]⟩
  apply (Rat.exists_diagonal_eq_zero_iff_forall_local a).mpr
  refine ⟨?_, fun p _ ↦ Padic.exists_diagonal_eq_zero_of_five_le hn _
    (fun i ↦ by exact_mod_cast h i)⟩
  obtain ⟨i, hi⟩ := hpos
  obtain ⟨j, hj⟩ := hneg
  have hij : i ≠ j := by rintro rfl; linarith
  let x (k : Fin n) := if k = i then Real.sqrt (-(a j : ℝ)) else
    if k = j then Real.sqrt (a i : ℝ) else 0
  have hs : 0 < -(a j : ℝ) := by exact_mod_cast neg_pos.mpr hj
  refine ⟨x, fun hz ↦ (Real.sqrt_pos.mpr hs).ne' (by simpa [x] using congrFun hz i), ?_⟩
  have hf (k : Fin n) : (a k : ℝ) * x k ^ 2 =
      (if k = i then (a i : ℝ) * -(a j) else 0) + (if k = j then (a j : ℝ) * a i else 0) := by
    by_cases hki : k = i
    · subst k; simp [x, hij, Real.sq_sqrt hs.le]
    by_cases hkj : k = j
    · subst k; simp [x, hij.symm, Real.sq_sqrt (show (0 : ℝ) ≤ a i by exact_mod_cast hi.le)]
    simp [x, hki, hkj]
  simp_rw [hf, Finset.sum_add_distrib]
  simp [mul_comm]
