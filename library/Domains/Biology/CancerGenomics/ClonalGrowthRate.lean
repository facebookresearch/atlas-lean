/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.CancerCellFraction
public import MathlibExt.Analysis.ODE.ConstantInputRelaxation
public import MathlibExt.Analysis.ODE.ExponentialGrowth
public import MathlibExt.Probability.FiniteProbability

/-!
# Clonal growth rates from serial cancer cell fractions

A cancer cell fraction is a share, not a count. Multiplying it by the circulating tumor-cell
count per unit volume and by the volume gives an estimated absolute size. Under exponential
growth at a constant net rate, the log of a positive size is affine in time. Thus noiseless
log-size data at two different times identify the rate. A common positive volume changes
only the log intercept; the count per unit volume, even if it varies with time, also cancels
when comparing the fitted rates of two clones at the same visits with positive measurements.

`clonalGrowthFromSerialCCF` combines the continuous corrected-fraction point estimate with
these fits. It propagates uncertainty separately by fitting draws from a supplied joint CCF
posterior. It neither derives that posterior from the point estimate nor asserts coverage.

## Reference

J. A. Burger, D. A. Landau, A. Taylor-Weiner et al., *Clonal evolution in patients with chronic
lymphocytic leukaemia developing resistance to BTK inhibition*, Nature Communications **7**, 11589
(2016), Methods, “ABSOLUTE analysis and clonal evolution mapping” and “Mathematical analysis of
clonal kinetics”. <https://doi.org/10.1038/ncomms11589>.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.ClonalGrowthRate

open MathlibExt.Analysis.ODE.ExponentialGrowth (expGrowthPath)
open MathlibExt.Biology.Biophysics.CompartmentKinetics (halfLife)
open MathlibExt.Biology.CancerGenomics.CancerCellFraction (ccfMLE)
open MathlibExt.Probability.FiniteProbability

/-- Absolute clone size `N = c * A * V`, where `c` is its fraction, `A` the circulating
cell count per unit volume and `V` the volume in matching units. The product is defined for
all real inputs; the count interpretation uses `0 ≤ c ≤ 1`, `0 ≤ A` and `0 < V`. -/
noncomputable def cloneSize (fraction countPerVolume volume : ℝ) : ℝ :=
  fraction * countPerVolume * volume

/-- If `c > 0`, `A > 0` and `V > 0`, the absolute size `c * A * V` is positive. -/
theorem cloneSize_pos {c A V : ℝ} (hc : 0 < c) (hA : 0 < A) (hV : 0 < V) :
    0 < cloneSize c A V := mul_pos (mul_pos hc hA) hV

/-- If `n₀ > 0`, the path `N(t) = n₀ * exp (r * t)` satisfies
`log (N(t)) = log n₀ + r * t` for every real rate `r` and time `t`. -/
theorem log_expGrowthPath {n₀ : ℝ} (h₀ : 0 < n₀) (r t : ℝ) :
    Real.log (expGrowthPath n₀ r t) = Real.log n₀ + r * t := by
  rw [expGrowthPath, Real.log_mul h₀.ne' (Real.exp_pos _).ne', Real.log_exp]

/-- Two-point log-size slope `(log n₂ - log n₁) / (t₂ - t₁)`. It estimates a growth rate
for `n₁, n₂ > 0` and `t₁ ≠ t₂`. At coincident times it is zero by division convention. -/
noncomputable def twoPointRate (t₁ t₂ n₁ n₂ : ℝ) : ℝ :=
  (Real.log n₂ - Real.log n₁) / (t₂ - t₁)

/-- For `n₀ > 0` and `t₁ ≠ t₂` in either order, the log-size secant of
`N(t) = n₀ * exp (r * t)` is `(log (N(t₂)) - log (N(t₁))) / (t₂ - t₁) = r`. -/
theorem twoPointRate_expGrowthPath {n₀ t₁ t₂ : ℝ} (h₀ : 0 < n₀) (ht : t₁ ≠ t₂) (r : ℝ) :
    twoPointRate t₁ t₂ (expGrowthPath n₀ r t₁) (expGrowthPath n₀ r t₂) = r := by
  rw [twoPointRate, log_expGrowthPath h₀, log_expGrowthPath h₀,
    div_eq_iff (sub_ne_zero.mpr ht.symm)]
  ring

/-- For `t₁ < t₂` and `n₁, n₂ > 0`, `(log n₂ - log n₁) / (t₂ - t₁) > 0` iff `n₁ < n₂`. -/
theorem twoPointRate_pos_iff {t₁ t₂ n₁ n₂ : ℝ} (ht : t₁ < t₂) (h₁ : 0 < n₁) (h₂ : 0 < n₂) :
    0 < twoPointRate t₁ t₂ n₁ n₂ ↔ n₁ < n₂ := by
  rw [twoPointRate, div_pos_iff_of_pos_right (sub_pos.mpr ht), sub_pos, Real.log_lt_log_iff h₁ h₂]

/-- For `t₁ < t₂` and `n₁, n₂ > 0`, `(log n₂ - log n₁) / (t₂ - t₁) < 0` iff `n₂ < n₁`. -/
theorem twoPointRate_neg_iff {t₁ t₂ n₁ n₂ : ℝ} (ht : t₁ < t₂) (h₁ : 0 < n₁) (h₂ : 0 < n₂) :
    twoPointRate t₁ t₂ n₁ n₂ < 0 ↔ n₂ < n₁ := by
  rw [twoPointRate, div_lt_iff₀ (sub_pos.mpr ht), zero_mul, sub_neg, Real.log_lt_log_iff h₂ h₁]

/-- For `t₁ ≠ t₂` in either order and `n₁, n₂ > 0`,
`(log n₂ - log n₁) / (t₂ - t₁) = 0` iff `n₂ = n₁`. -/
theorem twoPointRate_eq_zero_iff {t₁ t₂ n₁ n₂ : ℝ} (ht : t₁ ≠ t₂) (h₁ : 0 < n₁) (h₂ : 0 < n₂) :
    twoPointRate t₁ t₂ n₁ n₂ = 0 ↔ n₂ = n₁ := by
  simp [twoPointRate, div_eq_zero_iff, sub_ne_zero.mpr ht.symm, sub_eq_zero,
    Real.log_injOn_pos.eq_iff h₂ h₁]

/-- For positive fractions `c₁, c₂`, counts per volume `A₁, A₂` and common volume `V > 0`,
`twoPointRate t₁ t₂ (c₁*A₁*V) (c₂*A₂*V) = twoPointRate t₁ t₂ (c₁*A₁) (c₂*A₂)` at any times. -/
theorem twoPointRate_volume_invariant {c₁ c₂ A₁ A₂ V : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hV : 0 < V) (t₁ t₂ : ℝ) :
    twoPointRate t₁ t₂ (cloneSize c₁ A₁ V) (cloneSize c₂ A₂ V) =
      twoPointRate t₁ t₂ (c₁ * A₁) (c₂ * A₂) := by
  rw [twoPointRate, twoPointRate, cloneSize, cloneSize,
    Real.log_mul (mul_pos hc₂ hA₂).ne' hV.ne', Real.log_mul (mul_pos hc₁ hA₁).ne' hV.ne']
  ring

/-- For `c, d, A, V > 0`, `log (c * A * V) - log (d * A * V) = log (c / d)`. -/
private theorem log_cloneSize_sub_log_cloneSize {c d A V : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hA : 0 < A) (hV : 0 < V) :
    Real.log (cloneSize c A V) - Real.log (cloneSize d A V) = Real.log (c / d) := by
  rw [← Real.log_div (cloneSize_pos hc hA hV).ne' (cloneSize_pos hd hA hV).ne', cloneSize,
    cloneSize, mul_div_mul_right _ _ hV.ne', mul_div_mul_right _ _ hA.ne']

/-- For two clones with positive fractions `cᵢ, dᵢ`, common positive counts `Aᵢ` and common
`V > 0`, the two-point rate of `cᵢ*Aᵢ*V` minus that of `dᵢ*Aᵢ*V` equals
`(log (c₂/d₂) - log (c₁/d₁)) / (t₂ - t₁)` on any pair of visit times. -/
theorem twoPointRate_sub_eq_fractionRatio {c₁ c₂ d₁ d₂ A₁ A₂ V : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hV : 0 < V) (t₁ t₂ : ℝ) :
    twoPointRate t₁ t₂ (cloneSize c₁ A₁ V) (cloneSize c₂ A₂ V) -
      twoPointRate t₁ t₂ (cloneSize d₁ A₁ V) (cloneSize d₂ A₂ V) =
      twoPointRate t₁ t₂ (c₁ / d₁) (c₂ / d₂) := by
  rw [twoPointRate, twoPointRate, twoPointRate, ← sub_div, sub_sub_sub_comm,
    log_cloneSize_sub_log_cloneSize hc₂ hd₂ hA₂ hV, log_cloneSize_sub_log_cloneSize hc₁ hd₁ hA₁ hV]

/-- OLS slope of `yᵢ = log nᵢ` on visit times `tᵢ`: `S_ty / S_tt`, with `S` the centered
sum of products. A growth estimate requires every `nᵢ > 0` and two different times. When
all times coincide the quotient is zero, not an identified rate. -/
noncomputable def logLinearRate {m : ℕ} (t n : Fin m → ℝ) : ℝ :=
  olsSlope t fun i => Real.log (n i)

private theorem timeSpread_ne_zero {m : ℕ} {t : Fin m → ℝ} (ht : ∃ i j, t i ≠ t j) :
    sxy t t ≠ 0 := by
  obtain ⟨i, j, hij⟩ := ht
  intro h
  exact hij ((sub_eq_zero.mp (sub_sampleMean_eq_zero_of_sxy_self_eq_zero h i)).trans
    (sub_eq_zero.mp (sub_sampleMean_eq_zero_of_sxy_self_eq_zero h j)).symm)

/-- For `n₀ > 0` and a grid with some `tᵢ ≠ tⱼ`, the fitted log-size slope for
`Nᵢ = n₀ * exp (r * tᵢ)` is `logLinearRate t N = r`; no time ordering is required. -/
theorem logLinearRate_expGrowthPath {m : ℕ} {t : Fin m → ℝ} (ht : ∃ i j, t i ≠ t j)
    {n₀ : ℝ} (h₀ : 0 < n₀) (r : ℝ) :
    logLinearRate t (fun i => expGrowthPath n₀ r (t i)) = r := by
  simpa only [logLinearRate, log_expGrowthPath h₀] using
    olsSlope_affine (timeSpread_ne_zero ht) (Real.log n₀) r

/-- For `n₀ > 0` and some `tᵢ ≠ tⱼ`, if `Nᵢ = n₀ * exp (r * tᵢ)` then the OLS intercept
`a` of `log Nᵢ` on `tᵢ` satisfies `exp a = n₀`. No observation at time zero is needed. -/
theorem exp_olsIntercept_expGrowthPath {m : ℕ} {t : Fin m → ℝ} (ht : ∃ i j, t i ≠ t j)
    {n₀ : ℝ} (h₀ : 0 < n₀) (r : ℝ) :
    Real.exp (olsIntercept t (fun i => Real.log (expGrowthPath n₀ r (t i)))) = n₀ := by
  simp only [log_expGrowthPath h₀, olsIntercept_affine (timeSpread_ne_zero ht), Real.exp_log h₀]

/-- For any visit times, if each fraction `cᵢ > 0`, each count per volume `Aᵢ > 0` and
`V > 0` is constant, the OLS slope of `log (cᵢ*Aᵢ*V)` equals that of `log (cᵢ*Aᵢ)`. -/
theorem logLinearRate_volume_invariant {m : ℕ} (t : Fin m → ℝ) {c A : Fin m → ℝ}
    (hc : ∀ i, 0 < c i) (hA : ∀ i, 0 < A i) {V : ℝ} (hV : 0 < V) :
    logLinearRate t (fun i => cloneSize (c i) (A i) V) =
      logLinearRate t (fun i => c i * A i) := by
  simp only [logLinearRate, cloneSize, Real.log_mul (mul_pos (hc _) (hA _)).ne' hV.ne', olsSlope]
  congr 1
  simp only [sxy_eq_sum_sub_mul, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_sub_sampleMean, zero_mul, add_zero]

private theorem sxy_pair (x y : Fin 2 → ℝ) :
    sxy x y = (x 1 - x 0) * (y 1 - y 0) / 2 := by
  simp only [sxy_eq_sum_sub_mul, sampleMean_eq_sum_div, Fin.sum_univ_two, Fintype.card_fin,
    Nat.cast_ofNat]
  ring

/-- For any two times and sizes, `logLinearRate t n = (log n₁ - log n₀) / (t₁ - t₀)`.
No order or positivity is needed for the algebraic identity; at equal times both sides are zero. -/
theorem logLinearRate_pair (t n : Fin 2 → ℝ) :
    logLinearRate t n = twoPointRate (t 0) (t 1) (n 0) (n 1) := by
  rw [logLinearRate, olsSlope, sxy_pair, sxy_pair, twoPointRate]
  by_cases h : t 1 = t 0
  · simp [h]
  · field_simp [sub_ne_zero.mpr h]

/-- For any matched visit times, positive fractions `cᵢ, dᵢ`, common counts `Aᵢ > 0` and common
volume `V > 0`, the OLS log-size slope of `cᵢ*Aᵢ*V` minus that of `dᵢ*Aᵢ*V` is the OLS slope
of `log (cᵢ/dᵢ)` on the same times, whether or not either series is exactly exponential. -/
theorem logLinearRate_sub_eq_fractionRatio {m : ℕ} (t : Fin m → ℝ) {c d A : Fin m → ℝ}
    (hc : ∀ i, 0 < c i) (hd : ∀ i, 0 < d i) (hA : ∀ i, 0 < A i) {V : ℝ} (hV : 0 < V) :
    logLinearRate t (fun i => cloneSize (c i) (A i) V) -
      logLinearRate t (fun i => cloneSize (d i) (A i) V) =
      logLinearRate t (fun i => c i / d i) := by
  simp only [logLinearRate, olsSlope, ← sub_div, sxy_eq_sum_sub_mul,
    ← Finset.sum_sub_distrib, ← mul_sub, log_cloneSize_sub_log_cloneSize (hc _) (hd _) (hA _) hV]

/-- Carry the observed size `n` at time `t` back to time zero under constant rate `r`:
`n * exp (-(r * t))`. The identity is defined for all reals; sizes in the log model are positive. -/
noncomputable def backExtrapolatedSize (n r t : ℝ) : ℝ := n * Real.exp (-(r * t))

/-- For all real `n₀, r, t`, back-extrapolation along `N(t) = n₀ * exp (r * t)` recovers
`N(t) * exp (-(r * t)) = n₀`, with time zero as the anchor of the exponential path. -/
theorem backExtrapolatedSize_expGrowthPath (n₀ r t : ℝ) :
    backExtrapolatedSize (expGrowthPath n₀ r t) r t = n₀ := by
  rw [backExtrapolatedSize, expGrowthPath, mul_assoc, ← Real.exp_add]
  simp

/-- Factor-two time `log 2 / |r|`: the half-life at decay magnitude `|r|`. For `r > 0` it is
the doubling time and for `r < 0` the halving time. At `r = 0` it is zero by division
convention, not a finite time to change size by a factor of two. -/
noncomputable def factorTwoTime (r : ℝ) : ℝ := halfLife |r|

/-- For `r > 0`, any `n₀` and any `t`, the path `N(t) = n₀ * exp (r * t)` satisfies
`N(t + log 2 / |r|) = 2 * N(t)`. -/
theorem expGrowthPath_double (n₀ t : ℝ) {r : ℝ} (hr : 0 < r) :
    expGrowthPath n₀ r (t + factorTwoTime r) = 2 * expGrowthPath n₀ r t := by
  have h : r * factorTwoTime r = Real.log 2 := by
    rw [factorTwoTime, halfLife, abs_of_pos hr, ← mul_div_assoc, mul_div_cancel_left₀ _ hr.ne']
  rw [expGrowthPath, mul_add, h, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2),
    expGrowthPath]
  ring

/-- For `r < 0`, any `n₀` and any `t`, the path `N(t) = n₀ * exp (r * t)` satisfies
`N(t + log 2 / |r|) = N(t) / 2`. -/
theorem expGrowthPath_halve (n₀ t : ℝ) {r : ℝ} (hr : r < 0) :
    expGrowthPath n₀ r (t + factorTwoTime r) = expGrowthPath n₀ r t / 2 := by
  have h : r * factorTwoTime r = -Real.log 2 := by
    rw [factorTwoTime, halfLife, abs_of_neg hr, div_neg, mul_neg, ← mul_div_assoc,
      mul_div_cancel_left₀ _ hr.ne]
  rw [expGrowthPath, mul_add, h, Real.exp_add, Real.exp_neg,
    Real.exp_log (by norm_num : (0 : ℝ) < 2), expGrowthPath]
  ring

/-- For `m > 2`, positive sizes `nᵢ` and positive time spread `S_tt = ∑ (tᵢ - mean t)²`,
return `some (sqrt (RSS / ((m - 2) * S_tt)))`, where `RSS` is the residual sum of squares
from the OLS line of `log nᵢ` on `tᵢ` with intercept. Otherwise return `none`.
This is a residual standard error, not a posterior interval. -/
noncomputable def logRateStdError {m : ℕ} (t n : Fin m → ℝ) : Option ℝ := by
  classical
  let y := fun i => Real.log (n i)
  exact if 2 < m ∧ 0 < sxy t t ∧ ∀ i, 0 < n i then
    some (Real.sqrt (rssLine t y (olsIntercept t y) (olsSlope t y) / (((m : ℝ) - 2) * sxy t t)))
  else none

/-- Let `p` be any joint law of fraction draws, with `cᵢ(ω) > 0` for every draw and visit,
counts `Aᵢ > 0`, and common volume `V > 0`. Write `Nᵢ = cᵢ(ω)*Aᵢ`, `r = logLinearRate t N`
and `rᵥ = logLinearRate t (V*N)`. For any chosen visit `j = first`, pushing `p` forward by
`(rᵥ, V*Nⱼ * exp (-rᵥ*tⱼ))` gives the same joint law as by `(r, V*(Nⱼ * exp (-r*tⱼ)))`.
No independence, time order or distinctness is required. To interpret the rate as identified
and extrapolate from the earliest visit to treatment start, use two distinct times and choose
that visit as `first`, measuring time from treatment start. -/
theorem posterior_rate_initialSize_volume {Ω : Type*} {m : ℕ} (p : PMF Ω) (t : Fin m → ℝ)
    (first : Fin m) {c : Ω → Fin m → ℝ} {A : Fin m → ℝ} {V : ℝ}
    (hc : ∀ ω i, 0 < c ω i) (hA : ∀ i, 0 < A i) (hV : 0 < V) :
    (p.map fun ω =>
      let n := fun i => cloneSize (c ω i) (A i) V
      let r := logLinearRate t n
      (r, backExtrapolatedSize (n first) r (t first))) =
      (p.map fun ω =>
        let n := fun i => c ω i * A i
        let r := logLinearRate t n
        (r, V * backExtrapolatedSize (n first) r (t first))) := by
  congr 1
  funext ω
  dsimp only
  rw [logLinearRate_volume_invariant t (hc ω) hA hV]
  congr 1
  unfold backExtrapolatedSize cloneSize
  ring

/-- Outputs of a serial clone-size fit. On positive sizes `Nᵢ` at `m ≥ 2` increasing times,
`r` is the log-size slope, the anchor is the earliest sampled size and time, and the trajectory
runs through that observation, not necessarily through all noisy observations. -/
structure ClonalGrowthEstimate (m : ℕ) where
  /-- Absolute sizes `Nᵢ = cᵢ * Aᵢ * V`, from a fraction, count per unit volume and volume. -/
  sizes : Fin m → ℝ
  /-- For positive sizes at two or more distinct times, `r = S_ty / S_tt` with `yᵢ = log Nᵢ`;
  at two visits this is the log-size secant `(y₂ - y₁) / (t₂ - t₁)`. -/
  rate : ℝ
  /-- `some (sqrt (RSS / ((m - 2) * S_tt)))` for the fitted log-size line with intercept if
  `m > 2`, all sizes are positive and `S_tt > 0`; otherwise `none`. -/
  standardError : Option ℝ
  /-- `N₁ * exp (-r * t₁)`, extrapolating from the earliest observation to treatment start
  at time zero under the constant-rate model. -/
  initialSize : ℝ
  /-- `some (log 2 / |r|)` for `r ≠ 0`: time to double for `r > 0` or halve for `r < 0`.
  A constant size (`r = 0`) gives `none`. -/
  factorTwo : Option ℝ
  /-- Constant-rate path `s ↦ B * exp (r * s)`, with `B = N₁ * exp (-r * t₁)` from the
  earliest visit at time `t₁`, measured from treatment start. -/
  trajectory : ℝ → ℝ

/-- Estimate clonal growth from `m = k + 2` strictly increasing visits measured from treatment
start. The point fraction is `cᵢ = ccfMLE αᵢ qᵢ depthᵢ altᵢ`: its likelihood interpretation
requires `0 < αᵢ ≤ 1`, `qᵢ ≥ 1`, `depthᵢ > 0` and `altᵢ ≤ depthᵢ`. With counts per unit volume
`Aᵢ > 0` and volume `V > 0`, set `Nᵢ = cᵢ * Aᵢ * V`. The kinetic interpretation requires
`0 < cᵢ ≤ 1` for point estimates and posterior draws; the formulas use total real arithmetic.

For two visits `r = (log N₂ - log N₁) / (t₂ - t₁)`; for more, `r = S_ty / S_tt` is the OLS
slope of `yᵢ = log Nᵢ` on `tᵢ`. Its residual standard error is `sqrt (RSS / ((m - 2) * S_tt))`
when `m > 2`, `S_tt > 0` and all `Nᵢ > 0`, and is absent otherwise. From the earliest visit
`(t₁,N₁)` the estimated initial size is `B = N₁ * exp (-r * t₁)`, giving the constant-rate
path `s ↦ B * exp (r * s)`. The factor-two time `log 2 / |r|` is reported only for `r ≠ 0`.

The second result is the joint law of `(r, B)` obtained by applying the same fit to each
fraction series drawn from `posterior`, not by treating the point estimates as posterior draws.
No independence across visits is assumed. -/
noncomputable def clonalGrowthFromSerialCCF {k : ℕ} (t : Fin (k + 2) ↪o ℝ)
    (α q : Fin (k + 2) → ℝ) (depth alt : Fin (k + 2) → ℕ) (A : Fin (k + 2) → ℝ) (V : ℝ)
    (posterior : PMF (Fin (k + 2) → ℝ)) : ClonalGrowthEstimate (k + 2) × PMF (ℝ × ℝ) :=
  let fit (c : Fin (k + 2) → ℝ) : ClonalGrowthEstimate (k + 2) :=
    let n := fun i => cloneSize (c i) (A i) V
    let r := if k = 0 then twoPointRate (t 0) (t 1) (n 0) (n 1) else logLinearRate t n
    let b := backExtrapolatedSize (n 0) r (t 0)
    { sizes := n, rate := r, standardError := logRateStdError t n, initialSize := b,
      factorTwo := if r = 0 then none else some (factorTwoTime r), trajectory := expGrowthPath b r }
  (fit (fun i => ccfMLE (α i) (q i) (depth i) (alt i)),
    posterior.map fun c => let f := fit c; (f.rate, f.initialSize))

end Domains.Biology.CancerGenomics.ClonalGrowthRate
