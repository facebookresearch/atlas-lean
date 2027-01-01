/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Distributions.Bernoulli
import MathlibExt.Probability.Statistics.EstimationRisk
import MathlibExt.Probability.Combinatorics.SecondMomentMethod
import Mathlib.Algebra.Order.Module.Basic

/-!
# Best order for the worst demand $D \ge 0$ of mean $\mu > 0$ and standard deviation $\sigma \ge 0$

A seller orders $Q \ge 0$ units at the unit cost $c > 0$ before the demand $D \ge 0$ is observed,
sells $\min(Q, D)$ of them at the unit selling price $p > c$, receives nothing for unsold units and
pays no additional cost for unmet demand. The order is distribution-free: only the mean $\mu > 0$
and the standard deviation $\sigma \ge 0$ of the demand are given, and the seller maximizes the
expected profit $p\,E\min(Q, D) - cQ$ in the worst case over all nonnegative demand laws with this
mean and this standard deviation.

* `worstSales`: for real $\mu$, $\sigma$ and $Q$, with $x/0 = 0$, the function
  $S(Q) = Q\mu^2/(\mu^2 + \sigma^2)$ for $Q \le (\mu^2 + \sigma^2)/(2\mu)$ and
  $S(Q) = (Q + \mu - \sqrt{\sigma^2 + (Q - \mu)^2})/2$ beyond.
* `worstSales_le`: for $\mu > 0$, $Q \ge 0$ and every square-integrable demand $D \ge 0$ with mean
  $\mu$ and variance $\sigma^2$, $S(Q) \le E\min(Q, D)$.
* `worstSales_attained`: for $\mu > 0$, real $\sigma$ and $Q \ge 0$, a mixture
  $(1 - w)\delta_a + w\delta_b$ of point masses at $0 \le a \le b$, with $a = b$ when $\sigma = 0$,
  has mean $\mu$, variance $\sigma^2$ and expected sales $S(Q)$.
* `robust_order`: for nonnegative demand of mean $\mu > 0$ and standard deviation $\sigma \ge 0$ and
  unit prices $0 < c < p$, the least expected profit $p\,E\min(Q, D) - cQ$ over these laws, which is
  $pS(Q) - cQ$ by the two theorems above, is zero at $Q = 0$ and is largest over $Q \ge 0$: only at
  $Q = 0$ when $(p - c)/c < \sigma^2/\mu^2$; only at
  $Q^* = \mu + (\sigma/2)(\sqrt{(p - c)/c} - \sqrt{c/(p - c)}) > 0$ when
  $(p - c)/c > \sigma^2/\mu^2$; and, when $(p - c)/c = \sigma^2/\mu^2$, at the orders
  $0 \le Q \le (\mu^2 + \sigma^2)/(2\mu)$ and at no other, with the value $0$.

**Reading.** Suppose demand is nonnegative with mean and standard deviation $100$, and the unit cost
is $1$. At selling price $2$, worst expected profit is zero for $0 \le Q \le 100$ and negative for
$Q > 100$. At price $3/2$ it is negative for every $Q > 0$. At price $5$ the unique order maximizing
worst expected profit over $Q \ge 0$ is $175$.

## References

* H. Scarf, *A min-max solution of an inventory problem*, in K. J. Arrow, S. Karlin and H. Scarf
  (eds.), *Studies in the Mathematical Theory of Inventory and Production*, Stanford University
  Press (1958).
* G. Gallego and I. Moon, *The distribution free newsboy problem: review and extensions*, Journal of
  the Operational Research Society 44 (1993).
-/

@[expose] public section

namespace Domains.OperationsResearch.Inventory.DistributionFreeNewsvendor

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.EstimationRisk
  (meanSquaredError_eq_variance_add_sq_expectation_sub)
open MathlibExt.Probability.Combinatorics.SecondMomentMethod
  (sq_integral_le_integral_sq_mul_measureReal_pos)

/-- **A formula for the least expected sales of an order $Q \ge 0$ over nonnegative demand laws of
mean $\mu > 0$ and variance $\sigma^2$.** For real numbers $\mu$, $\sigma$ and $Q$,
$$
S(Q) = \frac{Q\mu^2}{\mu^2 + \sigma^2} \quad\text{if } Q \le \frac{\mu^2 + \sigma^2}{2\mu},
\qquad S(Q) = \frac{Q + \mu - \sqrt{\sigma^2 + (Q - \mu)^2}}{2} \quad\text{otherwise}.
$$
The function takes every real $\mu$, $\sigma$ and $Q$: a division by $0$ gives $0$, so that for
$\mu = 0$ the threshold $(\mu^2 + \sigma^2)/(2\mu)$ reads as $0$. For $\mu > 0$ and $Q \ge 0$ it
stands for the least expected sales over the demands $D \ge 0$ with mean $\mu$ and variance
$\sigma^2$ (the two theorems below); for other values it is this formula.

Source: the worst expected sales over the laws with given mean and variance are those of H. Scarf,
*A min-max solution of an inventory problem*, in K. J. Arrow, S. Karlin and H. Scarf (eds.),
*Studies in the Mathematical Theory of Inventory and Production*, Stanford University Press (1958),
in the form of G. Gallego and I. Moon, *The distribution free newsboy problem: review and
extensions*, Journal of the Operational Research Society 44 (1993). -/
noncomputable def worstSales (μ σ Q : ℝ) : ℝ :=
  if Q ≤ (μ ^ 2 + σ ^ 2) / (2 * μ) then Q * μ ^ 2 / (μ ^ 2 + σ ^ 2)
  else (Q + μ - √(σ ^ 2 + (Q - μ) ^ 2)) / 2

/-- **For $\mu > 0$ and an order $Q \ge 0$, every square-integrable demand $D \ge 0$ with mean $\mu$
and variance $\sigma^2$ has expected sales $E\min(Q, D)$ at least $S(Q)$.** Let $(\Omega, P)$ be a
probability space, $D$ a real random variable with $E D^2 < \infty$ and $D \ge 0$ almost surely, of
mean $\mu > 0$ and variance $\sigma^2$, and $Q \ge 0$. Then
$$
S(Q) \le E\min(Q, D),
$$
where $S(Q) = Q\mu^2/(\mu^2 + \sigma^2)$ for $Q \le (\mu^2 + \sigma^2)/(2\mu)$ and
$S(Q) = (Q + \mu - \sqrt{\sigma^2 + (Q - \mu)^2})/2$ beyond.

Source: H. Scarf, *A min-max solution of an inventory problem*, in K. J. Arrow, S. Karlin and H.
Scarf (eds.), *Studies in the Mathematical Theory of Inventory and Production*, Stanford University
Press (1958); G. Gallego and I. Moon, *The distribution free newsboy problem: review and
extensions*, Journal of the Operational Research Society 44 (1993). Derived here: the statement in
this form, with its proof. -/
theorem worstSales_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Ω → ℝ} (hD : MemLp D 2 P) (hnn : ∀ᵐ ω ∂P, 0 ≤ D ω) {μ σ : ℝ} (hμ : 0 < μ)
    (hmean : P[D] = μ) (hvar : variance D P = σ ^ 2) {Q : ℝ} (hQ : 0 ≤ Q) :
    worstSales μ σ Q ≤ ∫ ω, min Q (D ω) ∂P := by
  have hDi : Integrable D P := hD.integrable one_le_two
  have hD2i : Integrable (fun ω => D ω ^ 2) P := hD.integrable_sq
  have hmin : Integrable (fun ω => min Q (D ω)) P := (integrable_const Q).inf hDi
  -- The second moment of the demand.
  have hsq : ∫ ω, D ω ^ 2 ∂P = μ ^ 2 + σ ^ 2 := by
    have h := variance_eq_sub hD
    rw [hvar, hmean] at h
    have : P[D ^ 2] = ∫ ω, D ω ^ 2 ∂P := rfl
    linarith
  have hpos : 0 < μ ^ 2 + σ ^ 2 := by positivity
  unfold worstSales
  split_ifs with hQt
  · -- Below `t / 2`, with `t = (μ² + σ²)/μ`, sales are at least `Q (2x/t - x²/t²)`.
    set t := (μ ^ 2 + σ ^ 2) / μ with ht
    have htpos : 0 < t := by positivity
    have hQt' : Q ≤ t / 2 := by
      rw [ht, div_div]
      linarith [show (μ ^ 2 + σ ^ 2) / (2 * μ) = (μ ^ 2 + σ ^ 2) / (μ * 2) by ring_nf]
    have hle : ∀ x : ℝ, 0 ≤ x → Q * (2 * x / t - x ^ 2 / t ^ 2) ≤ min Q x := by
      intro x hx
      refine le_min ?_ ?_
      · have : 2 * x / t - x ^ 2 / t ^ 2 = 1 - (1 - x / t) ^ 2 := by
          field_simp
          ring
        rw [this]
        nlinarith [sq_nonneg (1 - x / t)]
      · have h1 : 2 * x / t - x ^ 2 / t ^ 2 ≤ 2 * x / t := by
          have : 0 ≤ x ^ 2 / t ^ 2 := by positivity
          linarith
        have h2 : 0 ≤ 2 * x / t := by positivity
        calc Q * (2 * x / t - x ^ 2 / t ^ 2) ≤ Q * (2 * x / t) := by nlinarith
          _ ≤ t / 2 * (2 * x / t) := by nlinarith
          _ = x := by field_simp
    have hmono : ∫ ω, Q * (2 * D ω / t - D ω ^ 2 / t ^ 2) ∂P ≤ ∫ ω, min Q (D ω) ∂P :=
      integral_mono_ae ((((hDi.const_mul 2).div_const t).sub (hD2i.div_const _)).const_mul Q)
        hmin (by filter_upwards [hnn] with ω hω using hle (D ω) hω)
    have hval : ∫ ω, Q * (2 * D ω / t - D ω ^ 2 / t ^ 2) ∂P = Q * μ ^ 2 / (μ ^ 2 + σ ^ 2) := by
      rw [integral_const_mul, integral_sub ((hDi.const_mul 2).div_const t) (hD2i.div_const _),
        integral_div, integral_div, integral_const_mul, hsq]
      change Q * (2 * P[D] / t - (μ ^ 2 + σ ^ 2) / t ^ 2) = _
      rw [hmean, ht]
      field_simp
      ring
    linarith
  · -- Beyond, sales are `(Q + x - |x - Q|)/2`, and `E|D - Q| ≤ √(E (D - Q)²)`.
    have hpt : ∀ x : ℝ, min Q x = (Q + x - |x - Q|) / 2 := fun x => by
      have h := inf_eq_half_smul_add_sub_abs_sub' ℝ Q x
      rw [smul_eq_mul] at h
      change min Q x = _ at h
      rw [h]
      ring
    have hX : MemLp (fun ω => |D ω - Q|) 2 P := (hD.sub (memLp_const Q)).norm
    have hXi : Integrable (fun ω => |D ω - Q|) P := hX.integrable one_le_two
    -- The mean squared error of `D` about `Q` is its variance plus the squared bias.
    have hX2 : ∫ ω, (D ω - Q) ^ 2 ∂P = σ ^ 2 + (Q - μ) ^ 2 := by
      have h := meanSquaredError_eq_variance_add_sq_expectation_sub (μ := ⟨P, inferInstance⟩)
        (θ := Q) hD
      change ∫ ω, (D ω - Q) ^ 2 ∂P = variance D P + ((∫ ω, D ω ∂P) - Q) ^ 2 at h
      rw [h, hvar]
      change σ ^ 2 + (P[D] - Q) ^ 2 = _
      rw [hmean]
      ring
    have hjensen : ∫ ω, |D ω - Q| ∂P ≤ √(σ ^ 2 + (Q - μ) ^ 2) := by
      have h := sq_integral_le_integral_sq_mul_measureReal_pos
        (ae_of_all _ fun ω => abs_nonneg (D ω - Q)) hX
      simp only [sq_abs, hX2] at h
      have h1 : P.real {ω | 0 < |D ω - Q|} ≤ 1 := measureReal_le_one
      exact Real.le_sqrt_of_sq_le (h.trans (by nlinarith))
    have h1 : ∫ ω, Q + D ω - |D ω - Q| ∂P = ∫ ω, Q + D ω ∂P - ∫ ω, |D ω - Q| ∂P :=
      integral_sub ((integrable_const Q).add hDi) hXi
    have h2 : ∫ ω, Q + D ω ∂P = ∫ _ω, Q ∂P + ∫ ω, D ω ∂P :=
      integral_add (integrable_const Q) hDi
    rw [integral_congr_ae (ae_of_all _ fun ω => hpt (D ω)), integral_div, h1, h2,
      integral_const, probReal_univ, one_smul, hmean]
    linarith

-- The mixture `(1 - w)δ_a + wδ_b`, for `0 ≤ w ≤ 1`, is Mathlib's Bernoulli law
-- `bernoulliMeasure b a w`, also when `a = b`.
private theorem twoPoint_eq {a b w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    ENNReal.ofReal (1 - w) • Measure.dirac a + ENNReal.ofReal w • Measure.dirac b =
      bernoulliMeasure b a ⟨w, hw0, hw1⟩ := by
  rw [bernoulliMeasure_def, add_comm]
  have e1 : unitInterval.toNNReal ⟨w, hw0, hw1⟩ = w.toNNReal :=
    NNReal.eq (by simp [Real.coe_toNNReal _ hw0])
  have e2 : unitInterval.toNNReal (unitInterval.symm ⟨w, hw0, hw1⟩) = (1 - w).toNNReal :=
    NNReal.eq (by simp [Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ 1 - w)])
  rw [e1, e2]
  rfl

-- Without spread, the worst sales are the sales `min(Q, μ)` of the mean.
private theorem worstSales_zero {μ Q : ℝ} (hμ : 0 < μ) :
    worstSales μ 0 Q = min Q μ := by
  unfold worstSales
  split_ifs with h
  · have : Q ≤ μ := by
      have : (μ ^ 2 + 0 ^ 2) / (2 * μ) = μ / 2 := by field_simp; ring
      linarith
    rw [min_eq_left this]
    field_simp
    ring
  · rw [show (0 : ℝ) ^ 2 + (Q - μ) ^ 2 = (Q - μ) ^ 2 by ring, Real.sqrt_sq_eq_abs]
    rcases le_total Q μ with h' | h'
    · rw [min_eq_left h', abs_of_nonpos (by linarith)]
      ring
    · rw [min_eq_right h', abs_of_nonneg (by linarith)]
      ring

/-- **For $\mu > 0$, real $\sigma$ and an order $Q \ge 0$, the bound $S(Q)$ on the expected sales
is attained by a law on at most two points of $[0, \infty)$ with mean $\mu$ and variance
$\sigma^2$, one point when $\sigma = 0$.** Let $\mu > 0$, $\sigma$ real and $Q \ge 0$. There are
real numbers $0 \le a \le b$ and $w \in [0, 1]$, with $a = b$ when $\sigma = 0$, such that the
mixture $\nu = (1 - w)\delta_a + w\delta_b$ of the point masses at $a$ and $b$ is a probability law
with a finite second moment, mean $\mu$, variance $\sigma^2$ and
$$
\int \min(Q, x)\, d\nu(x) = S(Q),
$$
where $S(Q) = Q\mu^2/(\mu^2 + \sigma^2)$ for $Q \le (\mu^2 + \sigma^2)/(2\mu)$ and
$S(Q) = (Q + \mu - \sqrt{\sigma^2 + (Q - \mu)^2})/2$ beyond.

Source: H. Scarf, *A min-max solution of an inventory problem*, in K. J. Arrow, S. Karlin and H.
Scarf (eds.), *Studies in the Mathematical Theory of Inventory and Production*, Stanford University
Press (1958); G. Gallego and I. Moon, *The distribution free newsboy problem: review and
extensions*, Journal of the Operational Research Society 44 (1993). Derived here: the statement in
this form, with its proof. -/
theorem worstSales_attained {μ σ Q : ℝ} (hμ : 0 < μ) (hQ : 0 ≤ Q) :
    ∃ a b w : ℝ, 0 ≤ a ∧ a ≤ b ∧ 0 ≤ w ∧ w ≤ 1 ∧ (σ = 0 → a = b) ∧
      let ν : Measure ℝ :=
        ENNReal.ofReal (1 - w) • Measure.dirac a + ENNReal.ofReal w • Measure.dirac b
      IsProbabilityMeasure ν ∧ MemLp id 2 ν ∧ ν[id] = μ ∧ variance id ν = σ ^ 2 ∧
        ∫ x, min Q x ∂ν = worstSales μ σ Q := by
  -- Mean, variance and sales of the law with mass `1 - w` at `a` and `w` at `b`.
  have key : ∀ a b w : ℝ, 0 ≤ w → w ≤ 1 → (1 - w) * a + w * b = μ →
      (1 - w) * a ^ 2 + w * b ^ 2 = μ ^ 2 + σ ^ 2 →
      (1 - w) * min Q a + w * min Q b = worstSales μ σ Q →
      let ν : Measure ℝ :=
        ENNReal.ofReal (1 - w) • Measure.dirac a + ENNReal.ofReal w • Measure.dirac b
      IsProbabilityMeasure ν ∧ MemLp id 2 ν ∧ ν[id] = μ ∧ variance id ν = σ ^ 2 ∧
        ∫ x, min Q x ∂ν = worstSales μ σ Q := by
    intro a b w hw0 hw1 hm hs hsales ν
    have hν : ν = bernoulliMeasure b a ⟨w, hw0, hw1⟩ := twoPoint_eq hw0 hw1
    have hprob : IsProbabilityMeasure ν := by
      rw [hν]
      infer_instance
    have hL2 : MemLp id 2 ν := by
      rw [hν, memLp_two_iff_integrable_sq aestronglyMeasurable_id]
      exact integrable_bernoulliMeasure b a _ _
    have hint : ∀ f : ℝ → ℝ, ∫ x, f x ∂ν = (1 - w) * f a + w * f b := fun f => by
      rw [hν, integral_bernoulliMeasure, smul_eq_mul, smul_eq_mul]
      ring
    have hmean : ν[id] = μ := by
      rw [hint id]
      exact hm
    refine ⟨hprob, hL2, hmean, ?_, by rw [hint (fun x => min Q x)]; exact hsales⟩
    rw [variance_eq_sub hL2, hmean]
    change ∫ x, (fun x : ℝ => x ^ 2) x ∂ν - μ ^ 2 = σ ^ 2
    rw [hint (fun x : ℝ => x ^ 2)]
    linarith
  by_cases hσ : σ = 0
  · -- One point at the mean.
    subst hσ
    refine ⟨μ, μ, 1, hμ.le, le_rfl, zero_le_one, le_rfl, fun _ => rfl,
      key μ μ 1 zero_le_one le_rfl (by ring) (by ring) ?_⟩
    rw [worstSales_zero hμ]
    ring
  have hσ2 : 0 < σ ^ 2 := by positivity
  set t := (μ ^ 2 + σ ^ 2) / μ with ht
  have htpos : 0 < t := by positivity
  by_cases hQt : Q ≤ (μ ^ 2 + σ ^ 2) / (2 * μ)
  · -- Below `t / 2`: the points `0` and `t = (μ² + σ²)/μ`.
    have hQt' : Q ≤ t := by
      have : (μ ^ 2 + σ ^ 2) / (2 * μ) ≤ t := by
        rw [ht]
        exact div_le_div_of_nonneg_left (by positivity) hμ (by linarith)
      linarith
    have hw : μ ^ 2 / (μ ^ 2 + σ ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    refine ⟨0, t, μ ^ 2 / (μ ^ 2 + σ ^ 2), le_rfl, htpos.le, by positivity, hw,
      fun h => absurd h hσ, key 0 t _ (by positivity) hw ?_ ?_ ?_⟩
    · rw [ht]
      field_simp
      ring
    · rw [ht]
      field_simp
      ring
    · unfold worstSales
      simp only [hQt, ↓reduceIte]
      rw [min_eq_right hQ, min_eq_left hQt']
      ring
  · -- Beyond: the points `Q ± r`, `r = √(σ² + (Q - μ)²)`.
    push Not at hQt
    set r := √(σ ^ 2 + (Q - μ) ^ 2) with hr
    have hr2 : r ^ 2 = σ ^ 2 + (Q - μ) ^ 2 := Real.sq_sqrt (by positivity)
    have hrpos : 0 < r := Real.sqrt_pos.2 (by positivity)
    have hrge : |Q - μ| ≤ r := by
      rw [hr]
      exact Real.abs_le_sqrt (by nlinarith)
    have hQr : r ≤ Q := by
      have h2 : μ ^ 2 + σ ^ 2 < 2 * μ * Q := by
        rw [div_lt_iff₀ (by positivity)] at hQt
        linarith
      nlinarith
    set w := (1 + (μ - Q) / r) / 2 with hw
    have hdiv : (μ - Q) / r * r = μ - Q := div_mul_cancel₀ _ hrpos.ne'
    have habs := abs_le.1 hrge
    have hw0 : 0 ≤ w := by
      have : -1 ≤ (μ - Q) / r := by
        rw [le_div_iff₀ hrpos]
        linarith
      rw [hw]
      linarith
    have hw1 : w ≤ 1 := by
      have : (μ - Q) / r ≤ 1 := by
        rw [div_le_iff₀ hrpos]
        linarith
      rw [hw]
      linarith
    refine ⟨Q - r, Q + r, w, by linarith, by linarith, hw0, hw1, fun h => absurd h hσ,
      key (Q - r) (Q + r) w hw0 hw1 ?_ ?_ ?_⟩
    · rw [hw]
      nlinarith
    · rw [hw]
      nlinarith
    · unfold worstSales
      have hn : ¬Q ≤ (μ ^ 2 + σ ^ 2) / (2 * μ) := not_le.2 hQt
      simp only [hn, ↓reduceIte]
      rw [min_eq_right (by linarith), min_eq_left (by linarith), hw]
      nlinarith

-- Cauchy–Schwarz in the plane: `σ² + uv ≤ √(σ² + u²) √(σ² + v²)`, strictly when `σ ≠ 0`
-- and `u ≠ v`.
private theorem cs_le (σ u v : ℝ) : σ ^ 2 + u * v ≤ √(σ ^ 2 + u ^ 2) * √(σ ^ 2 + v ^ 2) := by
  simpa [Fin.sum_univ_two, sq] using
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ ![σ, u] ![σ, v]

private theorem cs_lt {σ u v : ℝ} (hσ : σ ≠ 0) (huv : u ≠ v) :
    σ ^ 2 + u * v < √(σ ^ 2 + u ^ 2) * √(σ ^ 2 + v ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  by_cases h : σ ^ 2 + u * v < 0
  · exact lt_of_lt_of_le h (Real.sqrt_nonneg _)
  · push Not at h
    rw [Real.lt_sqrt h]
    have : 0 < (σ * (u - v)) ^ 2 := by
      have : σ * (u - v) ≠ 0 := mul_ne_zero hσ (sub_ne_zero.2 huv)
      positivity
    nlinarith

-- The worst sales are `Q μ²/(μ² + σ²)` up to `t = (μ² + σ²)/(2μ)` and
-- `(Q + μ - √(σ² + (Q - μ)²))/2` from `t` on; at `t` both are `μ/2`.
private theorem worstSales_low {μ σ Q : ℝ} (hQ : Q ≤ (μ ^ 2 + σ ^ 2) / (2 * μ)) :
    worstSales μ σ Q = Q * μ ^ 2 / (μ ^ 2 + σ ^ 2) := by
  unfold worstSales
  simp only [hQ, ↓reduceIte]

private theorem sqrt_at_threshold {μ σ : ℝ} (hμ : 0 < μ) :
    √(σ ^ 2 + ((μ ^ 2 + σ ^ 2) / (2 * μ) - μ) ^ 2) = (μ ^ 2 + σ ^ 2) / (2 * μ) := by
  have h : σ ^ 2 + ((μ ^ 2 + σ ^ 2) / (2 * μ) - μ) ^ 2 = ((μ ^ 2 + σ ^ 2) / (2 * μ)) ^ 2 := by
    field_simp
    ring
  rw [h, Real.sqrt_sq (by positivity)]

private theorem worstSales_high {μ σ Q : ℝ} (hμ : 0 < μ) (hQ : (μ ^ 2 + σ ^ 2) / (2 * μ) ≤ Q) :
    worstSales μ σ Q = (Q + μ - √(σ ^ 2 + (Q - μ) ^ 2)) / 2 := by
  rcases eq_or_lt_of_le hQ with h | h
  · subst h
    rw [worstSales_low le_rfl, sqrt_at_threshold hμ]
    have : 0 < μ ^ 2 + σ ^ 2 := by positivity
    field_simp
    ring
  · unfold worstSales
    have hn : ¬Q ≤ (μ ^ 2 + σ ^ 2) / (2 * μ) := not_le.2 h
    simp only [hn, ↓reduceIte]

-- The worst sales never exceed the line `Q μ²/(μ² + σ²)`, and for `σ ≠ 0` meet it only up to
-- `(μ² + σ²)/(2μ)`.
private theorem worstSales_le_line {μ σ Q : ℝ} (hμ : 0 < μ) :
    worstSales μ σ Q ≤ Q * μ ^ 2 / (μ ^ 2 + σ ^ 2) ∧
      (σ ≠ 0 → worstSales μ σ Q = Q * μ ^ 2 / (μ ^ 2 + σ ^ 2) →
        Q ≤ (μ ^ 2 + σ ^ 2) / (2 * μ)) := by
  set t := (μ ^ 2 + σ ^ 2) / (2 * μ) with ht
  have hpos : 0 < μ ^ 2 + σ ^ 2 := by positivity
  have htpos : 0 < t := by positivity
  -- The tangent line of `√(σ² + (Q - μ)²)` at `t`, where its value is `t`.
  have hline : (σ ^ 2 + (Q - μ) * (t - μ)) / t =
      Q + μ - 2 * (Q * μ ^ 2 / (μ ^ 2 + σ ^ 2)) := by
    rw [ht]
    field_simp
    ring
  have htan : σ ^ 2 + (Q - μ) * (t - μ) ≤ √(σ ^ 2 + (Q - μ) ^ 2) * t := by
    have h := cs_le σ (Q - μ) (t - μ)
    rw [ht, sqrt_at_threshold hμ] at h
    rw [ht]
    exact h
  rcases le_or_gt Q t with hQ | hQ
  · refine ⟨(worstSales_low hQ).le, fun _ _ => hQ⟩
  · rw [worstSales_high hμ hQ.le]
    have hge : Q + μ - 2 * (Q * μ ^ 2 / (μ ^ 2 + σ ^ 2)) ≤ √(σ ^ 2 + (Q - μ) ^ 2) := by
      rw [← hline, div_le_iff₀ htpos]
      exact htan
    refine ⟨by linarith, fun hσ heq => ?_⟩
    have hlt : σ ^ 2 + (Q - μ) * (t - μ) < √(σ ^ 2 + (Q - μ) ^ 2) * t := by
      have h := cs_lt hσ (show Q - μ ≠ t - μ by intro h; linarith)
      rw [ht, sqrt_at_threshold hμ] at h
      rw [ht]
      exact h
    have hgt : Q + μ - 2 * (Q * μ ^ 2 / (μ ^ 2 + σ ^ 2)) < √(σ ^ 2 + (Q - μ) ^ 2) := by
      rw [← hline, div_lt_iff₀ htpos]
      exact hlt
    linarith

-- Beyond the threshold the worst profit is `g(Q) = p (Q + μ - √(σ² + (Q - μ)²))/2 - c Q`. When
-- the tangent line of `√(σ² + u²)` at `v`, of value `r`, gives `g` a zero slope, `g` is largest
-- at `μ + v`, strictly for `σ ≠ 0`.
private theorem tangent_max {p c σ μ v r : ℝ} (hp : 0 < p) (hσ : σ ≠ 0) (hr : 0 < r)
    (hr_eq : √(σ ^ 2 + v ^ 2) = r) (hslope : p * (1 - v / r) / 2 - c = 0) (Q : ℝ) :
    p * ((Q + μ - √(σ ^ 2 + (Q - μ) ^ 2)) / 2) - c * Q ≤
        p * (((μ + v) + μ - r) / 2) - c * (μ + v) ∧
      (Q ≠ μ + v → p * ((Q + μ - √(σ ^ 2 + (Q - μ) ^ 2)) / 2) - c * Q <
        p * (((μ + v) + μ - r) / 2) - c * (μ + v)) := by
  have hr2 : r ^ 2 = σ ^ 2 + v ^ 2 := by
    rw [← hr_eq, Real.sq_sqrt (by positivity)]
  have hcs := cs_le σ (Q - μ) v
  rw [hr_eq] at hcs
  -- The tangent line, as a function of `Q`, is constant.
  have hA : p * ((Q + μ - (σ ^ 2 + (Q - μ) * v) / r) / 2) - c * Q =
      p * (((μ + v) + μ - r) / 2) - c * (μ + v) := by
    have hlin : p * ((Q + μ - (σ ^ 2 + (Q - μ) * v) / r) / 2) - c * Q -
        (p * (((μ + v) + μ - (σ ^ 2 + v * v) / r) / 2) - c * (μ + v)) =
        (Q - (μ + v)) * (p * (1 - v / r) / 2 - c) := by
      ring
    have hrr : (σ ^ 2 + v * v) / r = r := by
      rw [div_eq_iff hr.ne']
      nlinarith
    rw [hslope, mul_zero, sub_eq_zero, hrr] at hlin
    exact hlin
  have hdiv : (σ ^ 2 + (Q - μ) * v) / r ≤ √(σ ^ 2 + (Q - μ) ^ 2) := by
    rw [div_le_iff₀ hr]
    exact hcs
  refine ⟨by nlinarith, fun hne => ?_⟩
  have hcs' := cs_lt hσ (show Q - μ ≠ v by intro h; apply hne; linarith)
  rw [hr_eq] at hcs'
  have hdiv' : (σ ^ 2 + (Q - μ) * v) / r < √(σ ^ 2 + (Q - μ) ^ 2) := by
    rw [div_lt_iff₀ hr]
    exact hcs'
  nlinarith

-- With `a = √((p - c)/c)`, the tangent at `v = σ(a - 1/a)/2`, of value `r = σ(a + 1/a)/2`, has
-- the zero slope `p (1 - v/r)/2 - c`.
private theorem scarf_slope {p c σ a : ℝ} (hc : 0 < c) (hσ : σ ≠ 0) (ha : 0 < a)
    (ha2 : a ^ 2 = (p - c) / c) :
    p * (1 - σ / 2 * (a - a⁻¹) / (σ / 2 * (a + a⁻¹))) / 2 - c = 0 := by
  have hp : p = c * (a ^ 2 + 1) := by
    rw [ha2]
    field_simp
    ring
  rw [hp]
  field_simp
  ring

-- The order of Scarf's rule lies beyond the threshold `(μ² + σ²)/(2μ)` when
-- `σ²/μ² < (p - c)/c`.
private theorem scarf_beyond {μ σ a : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) (ha : 0 < a)
    (hσμ : σ < a * μ) : (μ ^ 2 + σ ^ 2) / (2 * μ) < μ + σ / 2 * (a - a⁻¹) := by
  have hkey : (σ ^ 2 - μ ^ 2) / (2 * μ) < σ / 2 * (a - a⁻¹) := by
    rw [div_lt_iff₀ (by positivity)]
    have : σ / 2 * (a - a⁻¹) * (2 * μ) = σ * μ * (a ^ 2 - 1) / a := by
      field_simp
    rw [this, lt_div_iff₀ ha]
    nlinarith [mul_pos hσ ha, mul_pos ha hμ]
  have : (μ ^ 2 + σ ^ 2) / (2 * μ) = μ + (σ ^ 2 - μ ^ 2) / (2 * μ) := by
    field_simp
    ring
  linarith

-- Above the threshold, with a positive spread, Scarf's order is the unique best order.
private theorem robust_order_spread {μ σ p c : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) (hc : 0 < c)
    (hcp : c < p) (hgt : σ ^ 2 / μ ^ 2 < (p - c) / c) {Qs : ℝ}
    (hQs : Qs = μ + σ / 2 * (√((p - c) / c) - √(c / (p - c)))) :
    0 < Qs ∧ ∀ Q, 0 ≤ Q → Q ≠ Qs →
      p * worstSales μ σ Q - c * Q < p * worstSales μ σ Qs - c * Qs := by
  have hp : 0 < p := by linarith
  have hρpos : 0 < (p - c) / c := div_pos (by linarith) hc
  obtain ⟨a, ha, hapos⟩ : ∃ a, a = √((p - c) / c) ∧ 0 < a := ⟨_, rfl, Real.sqrt_pos.2 hρpos⟩
  have ha2 : a ^ 2 = (p - c) / c := by rw [ha, Real.sq_sqrt hρpos.le]
  have hinv : √(c / (p - c)) = a⁻¹ := by
    rw [ha, ← Real.sqrt_inv, inv_div]
  rw [← ha, hinv] at hQs
  have hr : 0 < σ / 2 * (a + a⁻¹) := by positivity
  have hr_eq : √(σ ^ 2 + (σ / 2 * (a - a⁻¹)) ^ 2) = σ / 2 * (a + a⁻¹) := by
    have : σ ^ 2 + (σ / 2 * (a - a⁻¹)) ^ 2 = (σ / 2 * (a + a⁻¹)) ^ 2 := by
      field_simp
      ring
    rw [this, Real.sqrt_sq hr.le]
  have hσμ : σ < a * μ := by
    have h1 : σ ^ 2 / μ ^ 2 < a ^ 2 := by rw [ha2]; exact hgt
    rw [div_lt_iff₀ (by positivity)] at h1
    nlinarith [mul_pos hapos hμ]
  have hbeyond := scarf_beyond hμ hσ hapos hσμ
  rw [← hQs] at hbeyond
  have htpos : 0 < (μ ^ 2 + σ ^ 2) / (2 * μ) := by positivity
  have hmax := tangent_max (μ := μ) hp hσ.ne' hr hr_eq (scarf_slope hc hσ.ne' hapos ha2)
  have hQsv : μ + σ / 2 * (a - a⁻¹) = Qs := hQs.symm
  rw [hQsv] at hmax
  have hval : p * worstSales μ σ Qs - c * Qs =
      p * ((Qs + μ - σ / 2 * (a + a⁻¹)) / 2) - c * Qs := by
    rw [worstSales_high hμ hbeyond.le]
    congr 3
    rw [hQs, show μ + σ / 2 * (a - a⁻¹) - μ = σ / 2 * (a - a⁻¹) by ring, hr_eq]
  refine ⟨htpos.trans hbeyond, fun Q hQ hne => ?_⟩
  rw [hval]
  rcases le_or_gt ((μ ^ 2 + σ ^ 2) / (2 * μ)) Q with hQt | hQt
  · rw [worstSales_high hμ hQt]
    exact (hmax Q).2 hne
  · -- Below the threshold the worst profit grows along the line up to the threshold.
    have hk0 : 0 < p * (μ ^ 2 / (μ ^ 2 + σ ^ 2)) - c := by
      have hpos : 0 < μ ^ 2 + σ ^ 2 := by positivity
      rw [div_lt_div_iff₀ (by positivity) hc] at hgt
      rw [sub_pos, ← mul_div_assoc, lt_div_iff₀ hpos]
      nlinarith
    have h1 := (hmax ((μ ^ 2 + σ ^ 2) / (2 * μ))).1
    rw [← worstSales_high hμ le_rfl, worstSales_low le_rfl] at h1
    rw [worstSales_low hQt.le]
    have : Q * μ ^ 2 / (μ ^ 2 + σ ^ 2) = μ ^ 2 / (μ ^ 2 + σ ^ 2) * Q := by ring
    have : (μ ^ 2 + σ ^ 2) / (2 * μ) * μ ^ 2 / (μ ^ 2 + σ ^ 2) =
        μ ^ 2 / (μ ^ 2 + σ ^ 2) * ((μ ^ 2 + σ ^ 2) / (2 * μ)) := by ring
    nlinarith

/-- **Over all nonnegative demand laws of mean $\mu > 0$ and standard deviation $\sigma \ge 0$, for
a unit cost $c > 0$ and a price $p > c$, the worst expected profit $pS(Q) - cQ$ over orders
$Q \ge 0$ is largest only at $0$ when $(p - c)/c < \sigma^2/\mu^2$, only at
$Q^* = \mu + (\sigma/2)(\sqrt{(p - c)/c} - \sqrt{c/(p - c)}) > 0$ when $(p - c)/c > \sigma^2/\mu^2$,
and exactly on $[0, (\mu^2 + \sigma^2)/(2\mu)]$, where it is $0$, when they are equal.** Let
$\mu > 0$, $\sigma \ge 0$ and $0 < c < p$, and for $Q \ge 0$ let $\pi(Q) = pS(Q) - cQ$, where
$S(Q) = Q\mu^2/(\mu^2 + \sigma^2)$ for $Q \le (\mu^2 + \sigma^2)/(2\mu)$ and
$S(Q) = (Q + \mu - \sqrt{\sigma^2 + (Q - \mu)^2})/2$ beyond; since $p > 0$, the two theorems above
make $\pi(Q)$ the least value of $p\,E\min(Q, D) - cQ$ over the square-integrable demands $D \ge 0$
with mean $\mu$ and variance $\sigma^2$. Then $\pi(0) = 0$ and:

1. if $(p - c)/c < \sigma^2/\mu^2$, then $\pi(Q) < \pi(0)$ for every $Q > 0$;
2. if $(p - c)/c > \sigma^2/\mu^2$, then $Q^* > 0$ and $\pi(Q) < \pi(Q^*)$ for every $Q \ge 0$ other
   than $Q^*$;
3. if $(p - c)/c = \sigma^2/\mu^2$, then $\pi(Q) \le \pi(0)$ for every $Q \ge 0$, with equality
   exactly when $Q \le (\mu^2 + \sigma^2)/(2\mu)$.

Source: the order $Q^*$ and the rule to order nothing below the threshold are those of H. Scarf, *A
min-max solution of an inventory problem*, in K. J. Arrow, S. Karlin and H. Scarf (eds.), *Studies
in the Mathematical Theory of Inventory and Production*, Stanford University Press (1958); G.
Gallego and I. Moon, *The distribution free newsboy problem: review and extensions*, Journal of the
Operational Research Society 44 (1993). Derived here: the case of equality and the statement in this
form, with their proofs. -/
theorem robust_order {μ σ p c : ℝ} (hμ : 0 < μ) (hσ : 0 ≤ σ) (hc : 0 < c) (hcp : c < p) :
    let profit : ℝ → ℝ := fun Q => p * worstSales μ σ Q - c * Q
    let Qstar : ℝ := μ + σ / 2 * (√((p - c) / c) - √(c / (p - c)))
    profit 0 = 0 ∧ ((p - c) / c < σ ^ 2 / μ ^ 2 → ∀ Q, 0 < Q → profit Q < profit 0) ∧
    (σ ^ 2 / μ ^ 2 < (p - c) / c → 0 < Qstar ∧ ∀ Q, 0 ≤ Q → Q ≠ Qstar → profit Q < profit Qstar) ∧
    ((p - c) / c = σ ^ 2 / μ ^ 2 → ∀ Q, 0 ≤ Q →
      profit Q ≤ profit 0 ∧ (profit Q = profit 0 ↔ Q ≤ (μ ^ 2 + σ ^ 2) / (2 * μ))) := by
  intro profit Qstar
  have hp : 0 < p := by linarith
  have hpos : 0 < μ ^ 2 + σ ^ 2 := by positivity
  set t := (μ ^ 2 + σ ^ 2) / (2 * μ) with ht
  have htpos : 0 < t := by positivity
  set k := μ ^ 2 / (μ ^ 2 + σ ^ 2) with hk
  have hkQ : ∀ Q, Q * μ ^ 2 / (μ ^ 2 + σ ^ 2) = k * Q := fun Q => by rw [hk]; ring
  have hprofit0 : profit 0 = 0 := by
    simp only [profit]
    rw [worstSales_low htpos.le]
    ring
  -- The sign of `p k - c` is that of `(p - c)/c - σ²/μ²`.
  have hsign : (p - c) / c - σ ^ 2 / μ ^ 2 = (p * k - c) * (μ ^ 2 + σ ^ 2) / (c * μ ^ 2) := by
    rw [hk]
    field_simp
    ring
  have hfac : 0 < (μ ^ 2 + σ ^ 2) / (c * μ ^ 2) := by positivity
  have hsign' : (p - c) / c - σ ^ 2 / μ ^ 2 = (p * k - c) * ((μ ^ 2 + σ ^ 2) / (c * μ ^ 2)) := by
    rw [hsign]
    ring
  -- The worst profit lies below the line `(p k - c) Q`, which it follows up to `t`.
  have hline : ∀ Q, profit Q ≤ (p * k - c) * Q := fun Q => by
    have h := (worstSales_le_line (σ := σ) (Q := Q) hμ).1
    rw [hkQ] at h
    simp only [profit]
    nlinarith
  have hlow : ∀ Q, Q ≤ t → profit Q = (p * k - c) * Q := fun Q hQ => by
    simp only [profit]
    rw [worstSales_low hQ, hkQ]
    ring
  refine ⟨hprofit0, fun hlt Q hQ => ?_, fun hgt => ?_, fun heq Q hQ => ?_⟩
  · -- Below the threshold every positive order loses.
    have hneg : p * k - c < 0 := by
      by_contra h
      push Not at h
      have : 0 ≤ (p * k - c) * ((μ ^ 2 + σ ^ 2) / (c * μ ^ 2)) := mul_nonneg h hfac.le
      linarith
    rw [hprofit0]
    nlinarith [hline Q]
  · rcases eq_or_lt_of_le hσ with h0 | hσpos
    · -- Without spread the order is the mean.
      subst h0
      have hQs : Qstar = μ := by simp [Qstar]
      have hprof : ∀ Q, profit Q = p * min Q μ - c * Q := fun Q => by
        simp only [profit]
        rw [worstSales_zero hμ]
      refine ⟨by rw [hQs]; exact hμ, fun Q hQ hne => ?_⟩
      rw [hQs] at hne ⊢
      rw [hprof, hprof, min_self]
      rcases lt_or_gt_of_ne hne with h | h
      · rw [min_eq_left h.le]
        nlinarith
      · rw [min_eq_right h.le]
        nlinarith
    · exact robust_order_spread hμ hσpos hc hcp hgt rfl
  · -- At the threshold every order up to `t` breaks even, and larger orders lose.
    have hk0 : p * k - c = 0 := by
      have : (p * k - c) * ((μ ^ 2 + σ ^ 2) / (c * μ ^ 2)) = 0 := by rw [← hsign', heq]; ring
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h hfac.ne'
    have hσ0 : σ ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero, zero_div] at heq
      have : 0 < (p - c) / c := div_pos (by linarith) hc
      linarith
    rw [hprofit0]
    refine ⟨by linarith [hline Q, show (p * k - c) * Q = 0 by rw [hk0, zero_mul]], ?_⟩
    constructor
    · intro h
      have hS : worstSales μ σ Q = Q * μ ^ 2 / (μ ^ 2 + σ ^ 2) := by
        simp only [profit] at h
        rw [hkQ]
        have : p * worstSales μ σ Q = p * (k * Q) := by nlinarith
        exact mul_left_cancel₀ hp.ne' this
      exact (worstSales_le_line hμ).2 hσ0 hS
    · intro h
      rw [hlow Q h, hk0, zero_mul]

end Domains.OperationsResearch.Inventory.DistributionFreeNewsvendor
