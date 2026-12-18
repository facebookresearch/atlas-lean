/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.KamanoLandenPolyBernoulli

/-!
# Coefficients of generalized multiple polylogarithms

The coefficients at the index $(1)$ can be read off from the bottom row of $g_0$. The
transformation of Landen data swaps the two bases of powers in that formula, negating the series.
For the weighted forms in the higher-depth recursion, we also compute the constant and linear
coefficients when the upper-left entries are nonzero and columns with zero upper entry are
nonzero.

## References

* Ken Kamano, *A Generalization of the Landen Connection Formula and Generalized Poly-Bernoulli
  Numbers*, INTEGERS 24 (2024), Article A77, pp. 1–12, Section 2, Equation (6) and the definition
  of transformed data before Theorem 2.
-/

open PowerSeries

namespace MetaMathlibExt

/-- **Coefficients at the index $(1)$.** For any Landen data $g$ and real weights $\beta, \gamma$,
with $(c_0, d_0)$ the bottom row of $g_0$, the coefficient of $z^n$ in
$\mathrm{Li}_{(1)}(g; (\beta, \gamma); z)$ is $(c_0^n - (-d_0)^n)/n$ for all $n \ge 0$.
For $n = 0$ the quotient is read as zero. This is Kamano's Equation (6). -/
public theorem coeff_generalizedMultiplePolylog_one (D : LandenData) (β γ : Fin D.s → ℝ) (n : ℕ) :
    coeff n (generalizedMultiplePolylog D β γ [1]) =
      (D.c₀ ^ n - (-D.d₀) ^ n) / (n : ℝ) := by
  rw [generalizedMultiplePolylog_one]
  cases n <;> simp [integralDivX, landenFormSeries, linearFractionalPoleSeries, div_neg]

/-- **Coefficients at the index $(1)$ after the Landen data transformation.** For any Landen
data $g$ and real weights $\beta, \gamma$, the coefficient of $z^n$ in
$\mathrm{Li}_{(1)}(\tilde g; (\beta, \gamma); z)$ is $((-d_0)^n - c_0^n)/n$ for all $n \ge 0$,
with the quotient read as zero at $n = 0$. The bases in Kamano's Equation (6) are interchanged. -/
public theorem coeff_generalizedMultiplePolylog_one_tilde (D : LandenData)
    (β γ : Fin D.tilde.s → ℝ) (n : ℕ) :
    coeff n (generalizedMultiplePolylog D.tilde β γ [1]) =
      ((-D.d₀) ^ n - D.c₀ ^ n) / (n : ℝ) := by
  rw [coeff_generalizedMultiplePolylog_one]
  simp only [LandenData.tilde, neg_neg]

/-- **Constant and linear coefficients of the weighted Landen form.** If every upper-left
entry of $g_1,\ldots,g_s$ is nonzero and no second column is zero, the constant coefficient
sums the weights of the matrices with $b_i=0$, and the linear coefficient is the weighted sum
of $c_i/a_i-d_i/b_i$, with division by zero read as zero. -/
public theorem LandenData.formSeries_coeff_zero_one (D : LandenData) (w : Fin D.s → ℝ)
    (ha : ∀ i, D.a i ≠ 0) (hd : ∀ i, D.b i = 0 → D.d i ≠ 0) :
    constantCoeff (D.formSeries w) = ∑ i, (if D.b i = 0 then w i else 0) ∧
      coeff 1 (D.formSeries w) = ∑ i, w i * (D.c i / D.a i - D.d i / D.b i) := by
  have h (i : Fin D.s) :
      constantCoeff (landenFormSeries (D.a i) (D.b i) (D.c i) (D.d i)) =
        (if D.b i = 0 then 1 else 0) ∧
      coeff 1 (landenFormSeries (D.a i) (D.b i) (D.c i) (D.d i)) =
        D.c i / D.a i - D.d i / D.b i := by
    by_cases hb : D.b i = 0
    · simp [landenFormSeries, linearFractionalPoleSeries, ha i, hb, hd i hb,
        ← coeff_zero_eq_constantCoeff_apply, -coeff_zero_eq_constantCoeff]
    · simp [landenFormSeries, linearFractionalPoleSeries, ha i, hb,
        ← coeff_zero_eq_constantCoeff_apply, -coeff_zero_eq_constantCoeff]
  constructor
  · simp only [LandenData.formSeries, map_sum, map_mul, constantCoeff_C]
    apply Finset.sum_congr rfl
    intro i _
    rw [(h i).1]
    split_ifs <;> simp
  · simp only [LandenData.formSeries, map_sum, coeff_C_mul, (h _).2]

/-- **Constant and linear coefficients after transforming the weighted Landen form.** If every
upper-left entry of $g_1,\ldots,g_s$ is nonzero and no second column is zero, the constant
coefficient still sums the weights with $b_i=0$. For the linear coefficient, the transformed
bottom row is $((c_0-d_0)a_i-c_i, (c_0-d_0)b_i-d_i)$, and division by zero is read as zero. -/
public theorem LandenData.formSeries_tilde_coeff_zero_one (D : LandenData)
    (w : Fin D.tilde.s → ℝ) (ha : ∀ i, D.a i ≠ 0) (hd : ∀ i, D.b i = 0 → D.d i ≠ 0) :
    constantCoeff (D.tilde.formSeries w) = ∑ i : Fin D.s, (if D.b i = 0 then w i else 0) ∧
      coeff 1 (D.tilde.formSeries w) =
        ∑ i : Fin D.s, w i * (((D.c₀ - D.d₀) * D.a i - D.c i) / D.a i -
          ((D.c₀ - D.d₀) * D.b i - D.d i) / D.b i) := by
  exact D.tilde.formSeries_coeff_zero_one w ha fun i hi => by
    have hb : D.b i = 0 := hi
    simpa [LandenData.tilde, hb] using hd i hb

end MetaMathlibExt
