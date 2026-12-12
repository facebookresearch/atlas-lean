/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The ratio of two correlated gamma variables

For a Wicksell–Kibble pair with common shape `α`, rates `p, q` and correlation `ρ`, the
ratio is **the first coordinate divided by the sum**, not the first divided by the second.
Its density depends on the rates through `θ = p / q`. At `ρ = 0` the ratio formula extends
continuously, although the Bessel expression for the joint density is singular there.

Source: L. Weinhold et al., BMC Bioinformatics 17 (2016), 480, Propositions 1–2,
Eqs. (6), (9)–(10), https://doi.org/10.1186/s12859-016-1347-4.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace ProbabilityTheory.WicksellKibble

@[expose] public noncomputable section

/-- For common shape $α>0$, rates $p,q>0$, and correlation $0<ρ<1$, the Wicksell–Kibble
joint density at $(m,u)$ is zero unless $m,u>0$. On the positive quadrant it is
$$\frac{(pq)^α}{(1-ρ)\Gamma(α)}\left(\frac{mu}{ρpq}\right)^{(α-1)/2}
  \exp\!\left(-\frac{pm+qu}{1-ρ}\right) I_{α-1}(2z),\quad z=\frac{\sqrt{ρpqmu}}{1-ρ}.$$
Here $I_{α-1}(2z)=\sum_{k=0}^\infty z^{2k+α-1}/(k!\,\Gamma(k+α))$ allows noninteger order.
Source: W. F. Kibble, “A two-variate gamma type distribution”, Sankhyā 5 (1941), 137–150.
The rate parametrization is Eq. (6) of Weinhold et al. (2016),
https://doi.org/10.1186/s12859-016-1347-4. -/
def jointPDF (α p q ρ : ℝ) (x : ℝ × ℝ) : ℝ≥0∞ :=
  if 0 < x.1 ∧ 0 < x.2 then
    let z := Real.sqrt (ρ * p * q * x.1 * x.2) / (1 - ρ)
    ENNReal.ofReal ((p * q) ^ α / ((1 - ρ) * Real.Gamma α) *
      (x.1 * x.2 / (ρ * p * q)) ^ ((α - 1) / 2) *
      Real.exp (-(p * x.1 + q * x.2) / (1 - ρ)) *
      ∑' k : ℕ, z ^ (2 * (k : ℝ) + α - 1) / ((k.factorial : ℝ) * Real.Gamma (k + α)))
  else 0

/-- For shape $α>0$, rates $p,q>0$, $θ=p/q$, and correlation $0<ρ<1$, the density formula
for the first coordinate over the sum, $b=M/(M+U)$, is zero outside $(0,1)$, endpoints included.
Inside, with $w=b(1-b)$ and $l=θb+1-b$, its value is
$$\frac{\Gamma(2α)}{\Gamma(α)^2}
  \frac{[θ(1-ρ)]^α\,w^{α-1}\,l}{(l^2-4ρθw)^{α+1/2}}.$$
At $ρ=0$ this expression gives the independent limit. -/
def ratioPDFReal (α θ ρ b : ℝ) : ℝ :=
  if 0 < b ∧ b < 1 then
    let w := b * (1 - b)
    let l := θ * b + (1 - b)
    1 / beta α α * (θ * (1 - ρ)) ^ α * w ^ (α - 1) * l /
      (l ^ 2 - 4 * ρ * θ * w) ^ (α + 1 / 2)
  else 0

/-- For `θ > 0`, `ρ < 1` and `0 ≤ b ≤ 1`, the discriminant
`(θb + 1-b)² - 4ρθb(1-b)` is strictly positive. It equals `(θb - (1-b))² + 4(1-ρ)θb(1-b)`;
at `b = 0` it is `1`, and at `b = 1` it is `θ²`. -/
theorem ratioDiscriminant_pos {θ ρ b : ℝ} (hθ : 0 < θ) (hρ : ρ < 1) (hb : b ∈ Icc 0 1) :
    0 < (θ * b + (1 - b)) ^ 2 - 4 * ρ * θ * (b * (1 - b)) := by
  rcases eq_or_lt_of_le hb.1 with rfl | h₀
  · norm_num
  rcases eq_or_lt_of_le hb.2 with rfl | h₁
  · simpa using sq_pos_of_pos hθ
  have hp := mul_pos (mul_pos (mul_pos (show 0 < (4 : ℝ) by norm_num) (sub_pos.mpr hρ)) hθ)
    (mul_pos h₀ (sub_pos.mpr h₁))
  nlinarith [sq_nonneg (θ * b - (1 - b))]

/-- For positive shape `α`, positive rate ratio `θ` and `ρ < 1`, the ratio density is
strictly positive exactly for `0 < b < 1`. Its chosen representative is zero elsewhere. -/
theorem ratioPDFReal_pos_iff {α θ ρ b : ℝ} (hα : 0 < α) (hθ : 0 < θ) (hρ : ρ < 1) :
    0 < ratioPDFReal α θ ρ b ↔ b ∈ Ioo 0 1 := by
  by_cases hb : b ∈ Ioo 0 1
  · rw [ratioPDFReal, ite_eq_left (show 0 < b ∧ b < 1 from hb)]
    have hb' := sub_pos.mpr hb.2
    have hb₀ := hb.1
    have hd := ratioDiscriminant_pos hθ hρ (Ioo_subset_Icc_self hb)
    have hp := beta_pos hα hα
    have hr := sub_pos.mpr hρ
    exact iff_of_true (by dsimp; positivity) hb
  · simp [ratioPDFReal, ite_eq_right (show ¬ (0 < b ∧ b < 1) from hb), hb]

/-- For positive rates $p,q$, $ρ<1$ and $0<b<1$, set $L=pb+q(1-b)$ and $w=b(1-b)$.
For any real $α$, the rate-ratio expression at $θ=p/q$ equals
$$\frac{\Gamma(2α)}{\Gamma(α)^2}
  \frac{(pq)^α(1-ρ)^α\,w^{α-1}\,L}{(L^2-4ρpqw)^{α+1/2}}.$$
For $α>0$ and $0<ρ<1$ this is Eq. (9) of Weinhold et al. (2016),
https://doi.org/10.1186/s12859-016-1347-4. -/
theorem ratioPDFReal_eq_rates {α p q ρ b : ℝ} (hp : 0 < p) (hq : 0 < q) (hρ : ρ < 1)
    (hb : b ∈ Ioo 0 1) :
    ratioPDFReal α (p / q) ρ b =
      let l := p * b + q * (1 - b)
      let w := b * (1 - b)
      Real.Gamma (2 * α) / Real.Gamma α ^ 2 * (p * q) ^ α * (1 - ρ) ^ α * w ^ (α - 1) * l /
        (l ^ 2 - 4 * ρ * p * q * w) ^ (α + 1 / 2) := by
  let θ := p / q
  let w := b * (1 - b)
  let l := θ * b + (1 - b)
  let d := l ^ 2 - 4 * ρ * θ * w
  have hθ : 0 < θ := div_pos hp hq
  have hd : 0 < d := ratioDiscriminant_pos hθ hρ (Ioo_subset_Icc_self hb)
  have hpq : p * q = q ^ 2 * θ := by dsimp [θ]; field_simp
  have hl : p * b + q * (1 - b) = q * l := by dsimp [l, θ]; field_simp
  have hdisc : (p * b + q * (1 - b)) ^ 2 - 4 * ρ * p * q * w = q ^ 2 * d := by
    rw [hl, show 4 * ρ * p * q = 4 * ρ * (p * q) by ring, hpq]; unfold d; ring
  have hc : 1 / beta α α = Real.Gamma (2 * α) / Real.Gamma α ^ 2 := by
    rw [two_mul]
    simp [beta, sq, div_eq_mul_inv, mul_comm]
  rw [ratioPDFReal, ite_eq_left (show 0 < b ∧ b < 1 from hb)]
  change 1 / beta α α * (θ * (1 - ρ)) ^ α * w ^ (α - 1) * l / d ^ (α + 1 / 2) =
    _ * (p * q) ^ α * (1 - ρ) ^ α * w ^ (α - 1) * (p * b + q * (1 - b)) / _
  rw [← hc, hdisc, hpq, hl, Real.mul_rpow hθ.le (sub_nonneg.mpr hρ.le),
    Real.mul_rpow (sq_nonneg q) hθ.le, Real.mul_rpow (sq_nonneg q) hd.le,
    Real.rpow_add (sq_pos_of_pos hq), ← Real.sqrt_eq_rpow, Real.sqrt_sq hq.le]
  field_simp [hq.ne', (Real.rpow_pos_of_pos (sq_pos_of_pos hq) α).ne']

/-- For `θ > 0` and `0 < b < 1`, the zero-correlation expression equals `betaPDFReal α α b`
times the full tilt `θ^α / (θb + 1-b)^(2α)`. For `α > 0` it is the density of the ratio
of the first of two independent common-shape gammas to their sum. -/
theorem ratioPDFReal_zero_corr {θ b : ℝ} (α : ℝ) (hθ : 0 < θ) (hb : b ∈ Ioo 0 1) :
    ratioPDFReal α θ 0 b = betaPDFReal α α b * θ ^ α /
      (θ * b + (1 - b)) ^ (2 * α) := by
  let l := θ * b + (1 - b)
  have hl : 0 < l := add_pos (mul_pos hθ hb.1) (sub_pos.mpr hb.2)
  have hd : (l ^ 2) ^ (α + 1 / 2 : ℝ) = l ^ (2 * α) * l := by
    rw [← Real.rpow_natCast l 2, ← Real.rpow_mul hl.le]
    norm_num1
    rw [show 2 * (α + 1 / 2) = 2 * α + 1 by ring, Real.rpow_add_one hl.ne']
  simp only [ratioPDFReal, betaPDFReal, ite_eq_left (show 0 < b ∧ b < 1 from hb), sub_zero,
    mul_one, mul_zero, zero_mul, Real.mul_rpow hb.1.le (sub_nonneg.mpr hb.2.le)]
  change _ * l / (l ^ 2) ^ (α + 1 / 2 : ℝ) = _ / l ^ (2 * α)
  rw [hd]
  field_simp [hl.ne', (Real.rpow_pos_of_pos hl (2 * α)).ne']

/-- At rate ratio `θ = 1` and `ρ = 0` the ratio formula equals `betaPDFReal α α` everywhere,
including the zero-valued endpoint representatives. For `α > 0` this is the symmetric beta
density for two independent gammas with equal rates. -/
theorem ratioPDFReal_one_zero (α b : ℝ) : ratioPDFReal α 1 0 b = betaPDFReal α α b := by
  by_cases hb : b ∈ Ioo 0 1
  · rw [ratioPDFReal_zero_corr α zero_lt_one hb]
    simp
  · simp [ratioPDFReal, betaPDFReal, ite_eq_right (show ¬ (0 < b ∧ b < 1) from hb)]

/-- For `θ > 0`, at each `b` the ratio formula converges as `ρ ↓ 0` to its value at `ρ = 0`.
For positive shape this value is the independent ratio density. This is a pointwise limit,
not substitution of zero into the singular expression for the joint density. -/
theorem tendsto_ratioPDFReal_zero_corr {θ : ℝ} (α b : ℝ) (hθ : 0 < θ) :
    Tendsto (fun ρ ↦ ratioPDFReal α θ ρ b) (𝓝[>] 0) (𝓝 (ratioPDFReal α θ 0 b)) := by
  apply ContinuousAt.continuousWithinAt
  by_cases hb : b ∈ Ioo 0 1
  · have hd := ratioDiscriminant_pos (ρ := 0) hθ zero_lt_one (Ioo_subset_Icc_self hb)
    have hn : ContinuousAt (fun r : ℝ ↦ (θ * (1 - r)) ^ α) 0 :=
      ContinuousAt.rpow_const (by fun_prop) (Or.inl (by simpa using hθ.ne'))
    have hden : ContinuousAt (fun r : ℝ ↦ ((θ * b + (1 - b)) ^ 2 -
        4 * r * θ * (b * (1 - b))) ^ (α + 1 / 2)) 0 :=
      ContinuousAt.rpow_const (by fun_prop) (Or.inl hd.ne')
    simp only [ratioPDFReal, ite_eq_left (show 0 < b ∧ b < 1 from hb)]
    exact (((continuousAt_const.mul hn).mul continuousAt_const).mul continuousAt_const).div
      hden (Real.rpow_pos_of_pos hd _).ne'
  · simp only [ratioPDFReal, ite_eq_right (show ¬ (0 < b ∧ b < 1) from hb)]
    exact continuousAt_const

end

end ProbabilityTheory.WicksellKibble
