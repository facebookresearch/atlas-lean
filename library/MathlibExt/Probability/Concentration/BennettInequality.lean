/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Martingale.Freedman

/-!
# Bennett's inequality and its Bernstein relaxation

Let $X$ be a real random variable bounded above by $b > 0$ whose exponential moments satisfy
$\mathbb{E}[e^{tX}] \le \exp\big(\frac{v}{b^2}(e^{tb} - 1 - tb)\big)$ for every $t \ge 0$, for
some $v > 0$; this holds when $\mathbb{E}[X] \le 0$ and $\mathbb{E}[X^2] \le v$
(`integral_exp_le_of_le`). Then, with $h(u) = (1 + u)\log(1 + u) - u$, for every
$\varepsilon \ge 0$ (`measureReal_ge_le_bennett`)

$$
\Pr[X \ge \varepsilon] \le \exp\Big(-\frac{v}{b^2}\, h\Big(\frac{b\varepsilon}{v}\Big)\Big)
  \le \exp\Big(-\frac{\varepsilon^2}{2(v + b\varepsilon/3)}\Big).
$$

The deviation $\varepsilon = \sqrt{2 v \log(1/\delta)} + \frac23 b \log(1/\delta)$ makes the last
bound at most $\delta$ (`exp_bernstein_inversion_le`).

The first bound is Chernoff's bound at the exponential tilt of `Freedman.optimal_tilt`, and the
second is `Freedman.bernstein_le_klFun`, since $h(u)$ is `klFun (1 + u)`.

## References

* G. Bennett, *Probability inequalities for the sum of independent random variables*, Journal of
  the American Statistical Association 57 (1962).
* D. A. Freedman, *On tail probabilities for martingales*, The Annals of Probability 3 (1975).
-/

public section

open MeasureTheory Real InformationTheory

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **For a square-integrable $X \le b$ with $b > 0$, $\mathbb{E}[X] \le 0$ and
$\mathbb{E}[X^2] \le v$, every $t \ge 0$ has
$\mathbb{E}[e^{tX}] \le \exp\big(\frac{v}{b^2}(e^{tb} - 1 - tb)\big)$.** Let $X$ be a
square-integrable real random variable with $X \le b$ almost surely for some $b > 0$,
$\mathbb{E}[X] \le 0$ and $\mathbb{E}[X^2] \le v$. Then for every $t \ge 0$,

$$
\mathbb{E}\big[e^{tX}\big] \le \exp\Big(\frac{v}{b^2}\big(e^{tb} - 1 - tb\big)\Big).
$$

Source: in substance, G. Bennett, *Probability inequalities for the sum of independent random
variables*, Journal of the American Statistical Association 57 (1962). -/
theorem integral_exp_le_of_le {X : Ω → ℝ} (hX : MemLp X 2 μ) {b v t : ℝ} (hb : 0 < b)
    (ht : 0 ≤ t) (hcap : ∀ᵐ ω ∂μ, X ω ≤ b) (hmean : μ[X] ≤ 0)
    (hvar : μ[fun ω ↦ X ω ^ 2] ≤ v) :
    μ[fun ω ↦ exp (t * X ω)] ≤ exp (v / b ^ 2 * (exp (t * b) - 1 - t * b)) := by
  have hc0 : 0 ≤ Freedman.coefficient b t :=
    div_nonneg (by linarith [add_one_le_exp (t * b)]) (sq_nonneg _)
  -- The conditional bound at the trivial σ-algebra, where conditional means are means.
  have hle := Freedman.condExp_exp_jump (m := ⊥) bot_le hX
    (by rw [condExp_bot]; exact ae_of_all _ fun _ ↦ hmean) hb ht hcap
  simp only [condExp_bot] at hle
  obtain ⟨ω, hω⟩ := hle.exists
  calc μ[fun ω ↦ exp (t * X ω)] ≤ 1 + Freedman.coefficient b t * μ[fun ω ↦ X ω ^ 2] := hω
    _ ≤ Freedman.coefficient b t * v + 1 := by nlinarith
    _ ≤ exp (Freedman.coefficient b t * v) := add_one_le_exp _
    _ = exp (v / b ^ 2 * (exp (t * b) - 1 - t * b)) := by
      rw [Freedman.coefficient]
      ring_nf

/-- **Bennett's inequality and its Bernstein relaxation: for a random variable $X \le b$ with
$b > 0$ and $\mathbb{E}[e^{tX}] \le \exp\big(\frac{v}{b^2}(e^{tb} - 1 - tb)\big)$ for every
$t \ge 0$, with $v > 0$, every $\varepsilon \ge 0$ has
$\Pr[X \ge \varepsilon] \le \exp\big(-\frac{v}{b^2} h(\frac{b\varepsilon}{v})\big)$, which is at
most $\exp\big(-\frac{\varepsilon^2}{2(v + b\varepsilon/3)}\big)$, where
$h(u) = (1 + u)\log(1 + u) - u$.** Let $X$ be a real random variable, measurable up to a null set,
with $X \le b$ almost surely for some $b > 0$, and let $v > 0$ be such that
$\mathbb{E}[e^{tX}] \le \exp\big(\frac{v}{b^2}(e^{tb} - 1 - tb)\big)$ for every $t \ge 0$. Then
for every $\varepsilon \ge 0$, with the natural logarithm,

$$
\Pr[X \ge \varepsilon] \le \exp\Big(-\frac{v}{b^2}\, h\Big(\frac{b\varepsilon}{v}\Big)\Big)
  \le \exp\Big(-\frac{\varepsilon^2}{2(v + b\varepsilon/3)}\Big).
$$

Source: in substance, G. Bennett, *Probability inequalities for the sum of independent random
variables*, Journal of the American Statistical Association 57 (1962); D. A. Freedman, *On tail
probabilities for martingales*, The Annals of Probability 3 (1975). -/
theorem measureReal_ge_le_bennett {X : Ω → ℝ} (hXm : AEMeasurable X μ) {b v : ℝ} (hb : 0 < b)
    (hv : 0 < v) (hcap : ∀ᵐ ω ∂μ, X ω ≤ b)
    (hmgf : ∀ t, 0 ≤ t → μ[fun ω ↦ exp (t * X ω)] ≤ exp (v / b ^ 2 * (exp (t * b) - 1 - t * b)))
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ X ω} ≤
        exp (-(v / b ^ 2) * ((1 + b * ε / v) * log (1 + b * ε / v) - b * ε / v)) ∧
      exp (-(v / b ^ 2) * ((1 + b * ε / v) * log (1 + b * ε / v) - b * ε / v)) ≤
        exp (-ε ^ 2 / (2 * (v + b * ε / 3))) := by
  have hh : (1 + b * ε / v) * log (1 + b * ε / v) - b * ε / v = klFun (1 + b * ε / v) := by
    rw [klFun_apply]
    ring
  rw [hh]
  obtain ⟨ht₀, hval, -⟩ := Freedman.optimal_tilt hb hε hv
  set t₀ := log (1 + b * ε / v) / b with ht₀def
  constructor
  · have hint : Integrable (fun ω ↦ exp (t₀ * X ω)) μ := by
      refine Integrable.of_bound (continuous_exp.comp_aestronglyMeasurable
        (hXm.aestronglyMeasurable.const_mul t₀)) (exp (t₀ * b)) ?_
      filter_upwards [hcap] with ω hω
      rw [Real.norm_of_nonneg (exp_pos _).le]
      exact exp_le_exp.2 (mul_le_mul_of_nonneg_left hω ht₀)
    refine (measure_ge_le_exp_mul_mgf ε ht₀ hint).trans ?_
    have hm : mgf X μ t₀ ≤ exp (Freedman.coefficient b t₀ * v) := by
      refine (hmgf t₀ ht₀).trans_eq ?_
      rw [Freedman.coefficient]
      ring_nf
    calc exp (-t₀ * ε) * mgf X μ t₀ ≤ exp (-t₀ * ε) * exp (Freedman.coefficient b t₀ * v) :=
          mul_le_mul_of_nonneg_left hm (exp_pos _).le
      _ = exp (-(v / b ^ 2) * klFun (1 + b * ε / v)) := by rw [← exp_add, hval]
  · refine exp_le_exp.2 ?_
    have hu : 0 ≤ b * ε / v := div_nonneg (mul_nonneg hb.le hε) hv.le
    have hB := Freedman.bernstein_le_klFun hu
    have hk : ε ^ 2 / (2 * (v + b * ε / 3)) =
        v / b ^ 2 * ((b * ε / v) ^ 2 / (2 * (1 + b * ε / v / 3))) := by
      field_simp
    rw [neg_div, hk, neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left hB (by positivity))

/-- **For $b, v \ge 0$ not both zero and $0 < \delta < 1$, the deviation
$\varepsilon = \sqrt{2 v \log(1/\delta)} + \frac23 b \log(1/\delta)$ makes the Bernstein bound
$\exp\big(-\frac{\varepsilon^2}{2(v + b\varepsilon/3)}\big)$ at most $\delta$.** Let $b \ge 0$ and
$v \ge 0$, not both zero, and $0 < \delta < 1$. With the natural logarithm and
$\varepsilon = \sqrt{2 v \log(1/\delta)} + \frac23 b \log(1/\delta)$,

$$
\exp\Big(-\frac{\varepsilon^2}{2(v + b\varepsilon/3)}\Big) \le \delta.
$$

Source: in substance, D. A. Freedman, *On tail probabilities for martingales*, The Annals of
Probability 3 (1975). -/
theorem exp_bernstein_inversion_le {b v δ : ℝ} (hb : 0 ≤ b) (hv : 0 ≤ v) (hbv : b ≠ 0 ∨ v ≠ 0)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    exp (-(√(2 * v * log (1 / δ)) + 2 / 3 * b * log (1 / δ)) ^ 2 /
      (2 * (v + b * (√(2 * v * log (1 / δ)) + 2 / 3 * b * log (1 / δ)) / 3))) ≤ δ := by
  set L := log (1 / δ) with hL
  have hL0 : 0 < L := log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
  set r := √(2 * v * L) with hr
  have hr0 : 0 ≤ r := sqrt_nonneg _
  have hr2 : r ^ 2 = 2 * v * L := sq_sqrt (by positivity)
  set ε := r + 2 / 3 * b * L with hε
  have hD : 0 < 2 * (v + b * ε / 3) := by
    rcases hbv with hb' | hv'
    · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb')
      have : 0 < b * ε := mul_pos hbpos (by positivity)
      linarith
    · have hvpos : 0 < v := lt_of_le_of_ne hv (Ne.symm hv')
      have : 0 ≤ b * ε := mul_nonneg hb (by positivity)
      linarith
  have hkey : L * (2 * (v + b * ε / 3)) ≤ ε ^ 2 := by
    have : ε ^ 2 - L * (2 * (v + b * ε / 3)) = 2 / 3 * b * L * r := by
      rw [hε]
      nlinarith [hr2]
    nlinarith [mul_nonneg (mul_nonneg hb hL0.le) hr0]
  calc exp (-ε ^ 2 / (2 * (v + b * ε / 3))) ≤ exp (-L) := by
        refine exp_le_exp.2 ?_
        rw [neg_div, neg_le_neg_iff, le_div_iff₀ hD]
        exact hkey
    _ = δ := by rw [hL, log_div one_ne_zero hδ0.ne', log_one, zero_sub, neg_neg, exp_log hδ0]

end ProbabilityTheory
