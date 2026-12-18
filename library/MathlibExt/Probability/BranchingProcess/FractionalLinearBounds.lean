/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LinearFractional

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Fractional-linear bounds on Galton–Watson extinction probabilities

Let `φ = pgf id ν` be the offspring generating function of a Galton–Watson process whose
extinction probability `q = extinctionProb ν` lies in `(0, 1)`, and let `γ = φ'(q)`
(`extinctionRate`). A *fractional-linear* function `φ_FL(x; π, ρ) = (ρ + x (1 - π - ρ)) / (1 - x π)`
(`fracLinear`) is, for `0 ≤ π < 1` and `0 ≤ ρ ≤ 1`, the generating function on `[0, 1]` of a
modified geometric law (`pgf_linearFractional`). For `q, γ ∈ (0, 1)` exactly one of them has
`φ_FL q = q` and `φ_FL' q = γ` (`fracLinearMatch`, with `fracLinearMatch_self`,
`hasDerivAt_fracLinearMatch_self` and `eq_fracLinearMatch_of_hasDerivAt`), it is such a generating
function (`pgf_fracLinearMatch`), and its iterates at `0` are `q (1 - γ ^ n) / (1 - γ ^ n q)`
(`iterate_fracLinearMatch_zero`). Seneta's comparison argument
then gives Bürger's basic result: if `φ_FL ≤ φ` on `[0, q]`, the probability `P⁽ⁿ⁾ = P(Z_n = 0)` of
extinction by generation `n` satisfies `q (1 - γ ^ n) / (1 - γ ^ n q) ≤ P⁽ⁿ⁾ ≤ q`
(`law_real_zero_mem_Icc_of_fracLinearMatch_le`).

## Main definitions

* `fracLinear π ρ x`: the fractional-linear function `(ρ + x (1 - π - ρ)) / (1 - x π)`.
* `fracLinearMatch q γ`: the fractional-linear function with fixed point `q` and slope `γ` there,
  `fracLinear π (q π)` with `π = (1 - γ) / (1 - q γ)`.
* `extinctionRate ν`: the slope `γ = φ'(q)` of the offspring generating function at the
  extinction probability.

## Main results

* `pgf_linearFractional`: for `0 ≤ π < 1` and `0 ≤ ρ ≤ 1`, `fracLinear π ρ` is, on `[0, 1]`, the
  generating function of the linear-fractional law `linearFractional (1 - π) (1 - ρ)`.
* `fracLinearMatch_self`, `hasDerivAt_fracLinearMatch_self`, `eq_fracLinearMatch_of_hasDerivAt`:
  for `q ∉ {0, 1}` and `q γ ≠ 1`, `fracLinearMatch q γ` is the unique fractional-linear function
  with value `q` and slope `γ` at `q`.
* `pgf_fracLinearMatch`: for `q, γ ∈ (0, 1)`, `fracLinearMatch q γ` is, on `[0, 1]`, the generating
  function of a linear-fractional law.
* `iterate_fracLinearMatch_zero`: its iterates at `0` are `q (1 - γ ^ n) / (1 - γ ^ n q)`.
* `hasDerivAt_pgf`: on `(-1, 1)` the generating function of a finite measure has the termwise
  derivative.
* `extinctionRate_mem_Ioo`: `0 < γ < 1` when `0 < q < 1`.
* `tendsto_extinctionRate`: `(q - P⁽ⁿ⁺¹⁾) / (q - P⁽ⁿ⁾) → γ`, so `γ` is the geometric rate at
  which `P⁽ⁿ⁾` increases to `q`.
* `law_real_zero_mem_Icc_of_fracLinearMatch_le`: Bürger's Proposition 3.1.

## References

* R. Bürger, *Bounds for survival probabilities in supercritical Galton–Watson processes and
  applications to population genetics*, J. Math. Biol. 92 (2026), article 40, Section 2.3,
  eqs. (3.1)–(3.5) and Proposition 3.1.
* E. Seneta, *On the transient behaviour of a Poisson branching process*, J. Aust. Math. Soc. 7
  (1967), 465–480 (the comparison argument).
* K. B. Athreya and P. E. Ney, *Branching Processes*, Springer (1972), ch. I.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace MathlibExt.Probability.GaltonWatson

/-! ### Fractional-linear functions -/

/-- The **fractional-linear function** `φ_FL(x; π, ρ) = (ρ + x (1 - π - ρ)) / (1 - x π)`, with
Lean's division (`x / 0 = 0`). For `0 ≤ π < 1` and `0 ≤ ρ ≤ 1` it is, on `[0, 1]`, the generating
function of the modified geometric law with mass `ρ` at `0` and `(1 - ρ) (1 - π) π ^ (k - 1)` at
`k ≥ 1`, the linear-fractional law `linearFractional (1 - π) (1 - ρ)` (`pgf_linearFractional`). -/
noncomputable def fracLinear (π ρ x : ℝ) : ℝ :=
  (ρ + x * (1 - π - ρ)) / (1 - x * π)

/-- The fractional-linear function with fixed point `q` and slope `γ` at `q`: `fracLinear π ρ`
with `π = (1 - γ) / (1 - q γ)` and `ρ = q π` (Bürger 2026, eq. (3.4)). For `q ∉ {0, 1}` and
`q γ ≠ 1` it is the unique fractional-linear function with value `q` and slope `γ` at `q`
(`fracLinearMatch_self`, `hasDerivAt_fracLinearMatch_self`, `eq_fracLinearMatch_of_hasDerivAt`).
For `0 < q < 1` and `0 ≤ γ < 1` its iterates at `0` are `q (1 - γ ^ n) / (1 - γ ^ n q)`
(`iterate_fracLinearMatch_zero`). -/
noncomputable def fracLinearMatch (q γ : ℝ) : ℝ → ℝ :=
  fracLinear ((1 - γ) / (1 - q * γ)) (q * ((1 - γ) / (1 - q * γ)))

/-- **The linear-fractional law has a fractional-linear generating function.** For `0 ≤ π < 1`,
`0 ≤ ρ ≤ 1` and `x ∈ [0, 1]`, the generating function at `x` of the law with mass `ρ` at `0` and
`(1 - ρ) (1 - π) π ^ (k - 1)` at `k ≥ 1` (`linearFractional (1 - π) (1 - ρ)`) is
`fracLinear π ρ x`. -/
theorem pgf_linearFractional {π ρ : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    pgf id (linearFractional (1 - π) (1 - ρ)).toMeasure x = fracLinear π ρ x := by
  have hp : 0 < 1 - π := by linarith
  have hp1 : 1 - π ≤ 1 := by linarith
  have hr : 0 ≤ 1 - ρ := by linarith
  have hr1 : 1 - ρ ≤ 1 := by linarith
  have hπx : 0 ≤ π * x := mul_nonneg hπ0 hx.1
  have hπx1 : π * x < 1 := by nlinarith [hx.2]
  -- the series of the masses against `x ^ k`
  have hg := (hasSum_geometric_of_lt_one hπx hπx1).mul_left ((1 - ρ) * (1 - π) * x)
  have hS : HasSum (fun k => linearFractionalMass (1 - π) (1 - ρ) k * x ^ k)
      (fracLinear π ρ x) := by
    refine (hasSum_nat_add_iff' 1).1 ?_
    have h0 : fracLinear π ρ x - ∑ i ∈ Finset.range 1,
        linearFractionalMass (1 - π) (1 - ρ) i * x ^ i =
          (1 - ρ) * (1 - π) * x * (1 - π * x)⁻¹ := by
      simp only [Finset.range_one, Finset.sum_singleton, linearFractionalMass, pow_zero, mul_one,
        sub_sub_cancel, fracLinear]
      have hd : 1 - x * π ≠ 0 := by nlinarith
      have hd' : 1 - π * x ≠ 0 := by nlinarith
      rw [div_sub' hd, mul_comm π x, div_eq_mul_inv]
      ring
    rw [h0]
    convert hg using 1
    funext n
    simp only [linearFractionalMass, sub_sub_cancel, mul_pow, pow_succ]
    ring
  have hint : Integrable (fun k : ℕ => x ^ k) (linearFractional (1 - π) (1 - ρ)).toMeasure :=
    integrable_pow_of_abs_le_one measurable_id (by rw [abs_of_nonneg hx.1]; exact hx.2)
  rw [pgf_def]
  simp only [id_eq]
  rw [PMF.integral_eq_tsum _ _ hint, ← hS.tsum_eq]
  refine tsum_congr fun k => ?_
  rw [linearFractional_apply hp hp1 hr hr1, ENNReal.toReal_ofReal
    (linearFractionalMass_nonneg hp.le hp1 hr hr1 k), smul_eq_mul]

/-- For `1 - q γ ≠ 0` and `(1 - γ) (1 - x) + γ (1 - q) ≠ 0`,
`fracLinearMatch q γ x = q + γ (1 - q) (x - q) / ((1 - γ) (1 - x) + γ (1 - q))`. -/
theorem fracLinearMatch_eq {q γ x : ℝ} (hqγ : 1 - q * γ ≠ 0)
    (hD : (1 - γ) * (1 - x) + γ * (1 - q) ≠ 0) :
    fracLinearMatch q γ x = q + γ * (1 - q) * (x - q) / ((1 - γ) * (1 - x) + γ * (1 - q)) := by
  set π := (1 - γ) / (1 - q * γ) with hπ
  have hπc : π * (1 - q * γ) = 1 - γ := div_mul_cancel₀ _ hqγ
  have hden : (1 - x * π) * (1 - q * γ) = (1 - γ) * (1 - x) + γ * (1 - q) := by
    linear_combination (-x) * hπc
  have hden' : 1 - x * π ≠ 0 := by
    intro h
    apply hD
    rw [← hden, h, zero_mul]
  rw [fracLinearMatch, fracLinear, ← hπ, add_div' _ _ _ hD, div_eq_div_iff hden' hD]
  linear_combination (-(x - q) * (1 - x)) * hπc

/-- `fracLinearMatch q γ` fixes `q` (for `q ≠ 1` and `1 - q γ ≠ 0`). -/
theorem fracLinearMatch_self {q γ : ℝ} (hq : q ≠ 1) (hqγ : 1 - q * γ ≠ 0) :
    fracLinearMatch q γ q = q := by
  set π := (1 - γ) / (1 - q * γ) with hπ
  have hπc : π * (1 - q * γ) = 1 - γ := div_mul_cancel₀ _ hqγ
  have hD : 1 - q * π ≠ 0 := by
    intro h
    have : (1 - q * π) * (1 - q * γ) = 1 - q := by linear_combination (-q) * hπc
    rw [h, zero_mul] at this
    exact hq (by linarith)
  rw [fracLinearMatch, fracLinear, ← hπ, div_eq_iff hD]
  ring

/-- `fracLinearMatch q γ` has slope `γ` at `q` (for `q ≠ 1` and `1 - q γ ≠ 0`). -/
theorem hasDerivAt_fracLinearMatch_self {q γ : ℝ} (hq : q ≠ 1) (hqγ : 1 - q * γ ≠ 0) :
    HasDerivAt (fracLinearMatch q γ) γ q := by
  obtain ⟨π, hπ⟩ : ∃ π : ℝ, π = (1 - γ) / (1 - q * γ) := ⟨_, rfl⟩
  have hπc : π * (1 - q * γ) = 1 - γ := by rw [hπ]; exact div_mul_cancel₀ _ hqγ
  have hD : 1 - q * π ≠ 0 := by
    intro h
    have : (1 - q * π) * (1 - q * γ) = 1 - q := by linear_combination (-q) * hπc
    rw [h, zero_mul] at this
    exact hq (by linarith)
  have hnum : HasDerivAt (fun x => q * π + x * (1 - π - q * π)) (1 - π - q * π) q := by
    simpa using ((hasDerivAt_id q).mul_const (1 - π - q * π)).const_add (q * π)
  have hden : HasDerivAt (fun x => 1 - x * π) (-π) q := by
    simpa using ((hasDerivAt_id q).mul_const π).const_sub 1
  have h := hnum.div hden hD
  have hfun : fracLinearMatch q γ = fun x => (q * π + x * (1 - π - q * π)) / (1 - x * π) := by
    funext x
    rw [fracLinearMatch, fracLinear, ← hπ]
  rw [hfun]
  convert h using 1
  rw [eq_div_iff (pow_ne_zero 2 hD)]
  linear_combination (1 - q * π) * hπc

/-- **Uniqueness of the matching fractional-linear function** (Bürger 2026, eqs. (3.3)–(3.4)).
For `q ≠ 0`, `q ≠ 1` and `1 - q γ ≠ 0`, if the fractional-linear function `fracLinear π ρ` has
value `q` and derivative `γ` at `q`, then `π = (1 - γ) / (1 - q γ)` and `ρ = q π`, so it is
`fracLinearMatch q γ`. -/
theorem eq_fracLinearMatch_of_hasDerivAt {q γ π ρ : ℝ} (hq0 : q ≠ 0) (hq : q ≠ 1)
    (hqγ : 1 - q * γ ≠ 0) (hfix : fracLinear π ρ q = q)
    (hder : HasDerivAt (fracLinear π ρ) γ q) :
    π = (1 - γ) / (1 - q * γ) ∧ ρ = q * π ∧ fracLinear π ρ = fracLinearMatch q γ := by
  have hq1 : 1 - q ≠ 0 := sub_ne_zero.2 (Ne.symm hq)
  -- with Lean's division, a vanishing denominator would give the value `0 ≠ q`
  have hqπ : 1 - q * π ≠ 0 := by
    intro h
    rw [fracLinear, h, div_zero] at hfix
    exact hq0 hfix.symm
  -- the value at `q`
  have hρ : ρ = q * π := by
    rw [fracLinear, div_eq_iff (by simpa [mul_comm] using hqπ)] at hfix
    have : (1 - q) * (ρ - q * π) = 0 := by linear_combination hfix
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hq1
    · linarith
  -- the derivative at `q`
  have hnum : HasDerivAt (fun x => ρ + x * (1 - π - ρ)) (1 - π - ρ) q := by
    simpa using ((hasDerivAt_id q).mul_const (1 - π - ρ)).const_add ρ
  have hden : HasDerivAt (fun x => 1 - x * π) (-π) q := by
    simpa using ((hasDerivAt_id q).mul_const π).const_sub 1
  have hqπ' : 1 - q * π ≠ 0 := hqπ
  have h := hnum.div hden (by simpa [mul_comm] using hqπ)
  have hγ := hder.unique h
  rw [eq_div_iff (pow_ne_zero 2 (by simpa [mul_comm] using hqπ)), hρ] at hγ
  have hγ' : (1 - q * π) * (γ * (1 - q * π) - (1 - π)) = 0 := by linear_combination hγ
  have hπ : π = (1 - γ) / (1 - q * γ) := by
    rw [eq_div_iff hqγ]
    rcases mul_eq_zero.1 hγ' with h | h
    · exact absurd h hqπ'
    · linarith
  refine ⟨hπ, hρ, ?_⟩
  rw [fracLinearMatch, ← hπ, ← hρ]

/-- **The matched fractional-linear function is a generating function.** For `q, γ ∈ (0, 1)` and
`x ∈ [0, 1]`, `fracLinearMatch q γ x` is the generating function at `x` of the linear-fractional
law `linearFractional (1 - π) (1 - q π)` with `π = (1 - γ) / (1 - q γ)`. -/
theorem pgf_fracLinearMatch {q γ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    pgf id (linearFractional (1 - (1 - γ) / (1 - q * γ))
      (1 - q * ((1 - γ) / (1 - q * γ)))).toMeasure x = fracLinearMatch q γ x := by
  have hc : 0 < 1 - q * γ := by nlinarith
  have hπ0 : 0 < (1 - γ) / (1 - q * γ) := div_pos (by linarith) hc
  have hπ1 : (1 - γ) / (1 - q * γ) < 1 := by
    rw [div_lt_one hc]
    nlinarith
  rw [pgf_linearFractional hπ0.le hπ1 (mul_nonneg hq0.le hπ0.le)
    (by nlinarith [mul_lt_mul_of_pos_right hq1 hπ0]) hx, fracLinearMatch]

/-- The iterates of `fracLinearMatch q γ` at `0`, for `0 < q < 1` and `0 ≤ γ < 1`, are
`q (1 - γ ^ n) / (1 - γ ^ n q)` (Bürger 2026, eqs. (2.13) and (3.5)). -/
theorem iterate_fracLinearMatch_zero {q γ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (n : ℕ) :
    (fracLinearMatch q γ)^[n] 0 = q * (1 - γ ^ n) / (1 - γ ^ n * q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ]
    set g := γ ^ n with hg
    have hg0 : 0 ≤ g := pow_nonneg hγ0 n
    have hg1 : g ≤ 1 := pow_le_one₀ hγ0 hγ1.le
    have hgγ : g * γ ≤ 1 := by nlinarith
    have hqγ : 0 < 1 - q * γ := by nlinarith
    have hA : 0 < 1 - g * q := by nlinarith
    have hB : 0 < 1 - g * γ * q := by nlinarith
    set x := q * (1 - g) / (1 - g * q) with hx
    have hxA : x * (1 - g * q) = q * (1 - g) := div_mul_cancel₀ _ hA.ne'
    have hxq : x ≤ q := by
      rw [hx, div_le_iff₀ hA]
      nlinarith [mul_nonneg (mul_nonneg hg0 hq0.le) (sub_nonneg.2 hq1.le)]
    set D := (1 - γ) * (1 - x) + γ * (1 - q) with hD
    have hDpos : 0 < D := by
      have : 0 < (1 - γ) * (1 - x) := mul_pos (by linarith) (by linarith)
      nlinarith
    have hDA : D * (1 - g * q) = (1 - q) * (1 - g * γ * q) := by
      rw [hD]
      linear_combination (-(1 - γ)) * hxA
    have key : γ * (1 - q) * (x - q) / D * (1 - g * γ * q) =
        γ * (x * (1 - g * q) - q * (1 - g * q)) := by
      rw [div_mul_eq_mul_div, div_eq_iff hDpos.ne']
      linear_combination (-(γ * (x - q))) * hDA
    rw [fracLinearMatch_eq hqγ.ne' hDpos.ne', eq_div_iff hB.ne', add_mul, key]
    linear_combination γ * hxA

/-! ### The slope of the generating function at the extinction probability -/

/-- **The generating function is differentiable on `(-1, 1)`.** For a finite measure `ν`
on `ℕ` and `|x| < 1`, the generating function `pgf id ν` has at `x` the termwise derivative
`∑ₖ ν{k} k x ^ (k - 1)`. -/
theorem hasDerivAt_pgf (ν : Measure ℕ) [IsFiniteMeasure ν] {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (pgf id ν) (∑' k : ℕ, ν.real {k} * (k * x ^ (k - 1))) x := by
  obtain ⟨r, hr0, hr1, hxr⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ |x| < r :=
    ⟨(|x| + 1) / 2, by positivity, by linarith, by linarith⟩
  have hC : 0 ≤ ν.real univ := measureReal_nonneg
  have hmass : ∀ k : ℕ, ν.real {k} ≤ ν.real univ := fun k => measureReal_mono (subset_univ _)
  -- the dominating series `∑ C k r ^ (k - 1)`
  have hsumr : Summable (fun k : ℕ => (k : ℝ) * r ^ (k - 1)) := by
    have hr' : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hr0]; exact hr1
    have h := ((hasSum_coe_mul_geometric_of_norm_lt_one hr').summable).div_const r
    refine h.congr fun k => ?_
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]
      field_simp
      ring
  have hsum : Summable (fun k : ℕ => ν.real univ * ((k : ℝ) * r ^ (k - 1))) :=
    hsumr.mul_left _
  have hg : ∀ (k : ℕ) (y : ℝ), y ∈ Ioo (-r) r →
      HasDerivAt (fun z : ℝ => ν.real {k} * z ^ k) (ν.real {k} * (k * y ^ (k - 1))) y :=
    fun k y _ => (hasDerivAt_pow k y).const_mul _
  have hg' : ∀ (k : ℕ) (y : ℝ), y ∈ Ioo (-r) r →
      ‖ν.real {k} * (k * y ^ (k - 1))‖ ≤ ν.real univ * ((k : ℝ) * r ^ (k - 1)) := by
    intro k y hy
    have hy' : |y| ≤ r := abs_le.2 ⟨hy.1.le, hy.2.le⟩
    have h1 : |y| ^ (k - 1) ≤ r ^ (k - 1) := pow_le_pow_left₀ (abs_nonneg y) hy' _
    have h2 : ‖ν.real {k} * (k * y ^ (k - 1))‖ = ν.real {k} * (k * |y| ^ (k - 1)) := by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg measureReal_nonneg,
        abs_of_nonneg (Nat.cast_nonneg k)]
    rw [h2]
    have h3 : (k : ℝ) * |y| ^ (k - 1) ≤ k * r ^ (k - 1) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
    have h4 : 0 ≤ (k : ℝ) * |y| ^ (k - 1) :=
      mul_nonneg (Nat.cast_nonneg k) (pow_nonneg (abs_nonneg y) _)
    calc ν.real {k} * (k * |y| ^ (k - 1)) ≤ ν.real univ * (k * |y| ^ (k - 1)) :=
          mul_le_mul_of_nonneg_right (hmass k) h4
      _ ≤ ν.real univ * (k * r ^ (k - 1)) := mul_le_mul_of_nonneg_left h3 hC
  have hxt : x ∈ Ioo (-r) r := ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  have hg0 : Summable fun k : ℕ => ν.real {k} * x ^ k := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (abs_nonneg x) hx).mul_left
      (ν.real univ)) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg measureReal_nonneg]
    exact mul_le_mul_of_nonneg_right (hmass k) (pow_nonneg (abs_nonneg x) _)
  have hderiv := hasDerivAt_tsum_of_isPreconnected hsum isOpen_Ioo isPreconnected_Ioo hg hg' hxt
    hg0 hxt
  refine hderiv.congr_of_eventuallyEq ?_
  have hnhds : Ioo (-1 : ℝ) 1 ∈ 𝓝 x :=
    Ioo_mem_nhds (by linarith [neg_abs_le x]) (by linarith [le_abs_self x])
  filter_upwards [hnhds] with z hz
  rw [pgf_eq_tsum id ν measurable_id (abs_le.2 ⟨hz.1.le, hz.2.le⟩)]
  refine tsum_congr fun k => ?_
  simp only [id_eq, Set.ofPred_eq_eq_singleton, mul_comm]

/-- The slope `γ = φ'(q)` of the offspring generating function `φ = pgf id ν` at the extinction
probability `q = extinctionProb ν` (Bürger 2026, eq. (3.1)), as `deriv`. For an offspring law
`ν` with `0 < q < 1` it is the derivative there (`hasDerivAt_pgf`), it lies in `(0, 1)`
(`extinctionRate_mem_Ioo`), and it is the limit of the ratios `(q - P⁽ⁿ⁺¹⁾) / (q - P⁽ⁿ⁾)` of the
distances to `q` of the probabilities `P⁽ⁿ⁾ = P(Z_n = 0)` of extinction by generation `n`
(`tendsto_extinctionRate`). -/
noncomputable def extinctionRate (ν : Measure ℕ) : ℝ :=
  deriv (pgf id ν) (extinctionProb ν)

section Rate

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]

private lemma pgf_mono' : MonotoneOn (pgf id ν) (Icc (0 : ℝ) 1) := by
  intro s hs t ht hst
  exact integral_mono
    (integrable_pow_of_abs_le_one measurable_id (by simpa [abs_of_nonneg hs.1] using hs.2))
    (integrable_pow_of_abs_le_one measurable_id (by simpa [abs_of_nonneg ht.1] using ht.2))
    (fun k => pow_le_pow_left₀ hs.1 hst k)

private lemma pgf_eq_tsum' {x : ℝ} (hx : |x| ≤ 1) :
    pgf id ν x = ∑' k : ℕ, ν.real {k} * x ^ k := by
  rw [pgf_eq_tsum id ν measurable_id hx]
  refine tsum_congr fun k => ?_
  simp only [id_eq, Set.ofPred_eq_eq_singleton, mul_comm]

private lemma summable_mass_mul_pow {x : ℝ} (hx : |x| ≤ 1) :
    Summable (fun k : ℕ => ν.real {k} * x ^ k) := by
  have hs : Summable (fun k : ℕ => ν.real {k}) :=
    summable_measure_toReal (fun k => measurableSet_singleton k)
      (fun i j hij => Set.disjoint_singleton.2 hij)
  refine Summable.of_norm_bounded hs fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg, abs_pow]
  exact mul_le_of_le_one_right measureReal_nonneg (pow_le_one₀ (abs_nonneg x) hx)

private lemma summable_mass_mul_deriv {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable (fun k : ℕ => ν.real {k} * (k * x ^ (k - 1))) := by
  have hsumr : Summable (fun k : ℕ => (k : ℝ) * x ^ (k - 1)) := by
    rcases hx0.eq_or_lt with rfl | hx0
    · refine summable_of_ne_finset_zero (s := {1}) fun k hk => ?_
      rcases k with _ | _ | k
      · simp
      · simp at hk
      · simp
    have hx' : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hx0]; exact hx1
    have h := ((hasSum_coe_mul_geometric_of_norm_lt_one hx').summable).div_const x
    refine h.congr fun k => ?_
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]
      field_simp
      ring
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg measureReal_nonneg
    (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hx0 _))) (fun k => ?_) hsumr
  exact mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hx0 _))
    measureReal_le_one

/-- `k x ^ (k - 1) (1 - x) ≤ 1 - x ^ k` on `[0, 1]`, strictly for `k ≥ 2` and `0 < x < 1`. -/
private lemma nat_mul_pow_mul_le (k : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    k * x ^ (k - 1) * (1 - x) ≤ 1 - x ^ k := by
  have hgeom := geom_sum_mul x k
  have hle : (k : ℝ) * x ^ (k - 1) ≤ ∑ i ∈ Finset.range k, x ^ i := by
    have : ∑ _i ∈ Finset.range k, x ^ (k - 1) ≤ ∑ i ∈ Finset.range k, x ^ i :=
      Finset.sum_le_sum fun i hi =>
        pow_le_pow_of_le_one hx0 hx1 (by have := Finset.mem_range.1 hi; omega)
    simpa using this
  nlinarith

private lemma nat_mul_pow_mul_lt {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    k * x ^ (k - 1) * (1 - x) < 1 - x ^ k := by
  have hgeom := geom_sum_mul x k
  have hlt : (k : ℝ) * x ^ (k - 1) < ∑ i ∈ Finset.range k, x ^ i := by
    have : ∑ _i ∈ Finset.range k, x ^ (k - 1) < ∑ i ∈ Finset.range k, x ^ i := by
      refine Finset.sum_lt_sum (fun i hi =>
        pow_le_pow_of_le_one hx0.le hx1.le (by have := Finset.mem_range.1 hi; omega))
        ⟨0, Finset.mem_range.2 (by omega), ?_⟩
      rw [pow_zero]
      exact pow_lt_one₀ hx0.le hx1 (by omega)
    simpa using this
  nlinarith

/-- When `0 < q < 1`, the offspring law charges some `k ≥ 2`. -/
private lemma exists_two_le_mass_ne_zero (hq0 : 0 < extinctionProb ν) (hq1 : extinctionProb ν < 1) :
    ∃ k, 2 ≤ k ∧ ν {k} ≠ 0 := by
  by_contra! h
  set q := extinctionProb ν
  have hlin : ∀ x, |x| ≤ 1 → pgf id ν x = ν.real {0} + ν.real {1} * x := by
    intro x hx
    rw [pgf_eq_tsum' hx, tsum_eq_sum (s := Finset.range 2)]
    · simp [Finset.sum_range_succ]
    · intro k hk
      rw [Finset.mem_range, not_lt] at hk
      simp [measureReal_def, h k hk]
  have hone := hlin 1 (by norm_num)
  rw [pgf_one, mul_one] at hone
  have hfix := (isLeast_extinctionProb ν).1
  have hfq := hfix.2
  rw [hlin q (by rw [abs_of_pos hq0]; exact hq1.le)] at hfq
  have h0 : ν.real {0} = 0 := by
    have : ν.real {0} * (1 - q) = 0 := by linear_combination hfq + q * hone
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h (by linarith)
  -- then `φ 0 = 0`, so extinction never happens
  have hit : ∀ n, (pgf id ν)^[n] 0 = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, hlin 0 (by norm_num), h0]
      ring
  have : q = 0 := by
    change extinctionProb ν = 0
    simp only [extinctionProb, law_real_zero, hit, ciSup_const]
  linarith

/-- **The slope at the extinction probability lies in `(0, 1)`** (Bürger 2026, Sect. 3.1). For an
offspring law `ν` with extinction probability `q = extinctionProb ν ∈ (0, 1)`, the slope
`γ = φ'(q)` of the generating function at `q` satisfies `0 < γ < 1`. -/
theorem extinctionRate_mem_Ioo (hq0 : 0 < extinctionProb ν) (hq1 : extinctionProb ν < 1) :
    extinctionRate ν ∈ Ioo 0 1 := by
  set q := extinctionProb ν with hqdef
  have habs : |q| < 1 := by rw [abs_of_pos hq0]; exact hq1
  have hγ : extinctionRate ν = ∑' k : ℕ, ν.real {k} * (k * q ^ (k - 1)) :=
    (hasDerivAt_pgf ν habs).deriv
  obtain ⟨k₀, hk₀, hν⟩ := exists_two_le_mass_ne_zero hq0 hq1
  have hνpos : 0 < ν.real {k₀} := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hν (measure_ne_top _ _)
  have hsd := summable_mass_mul_deriv (ν := ν) hq0.le hq1
  constructor
  · rw [hγ]
    refine lt_of_lt_of_le ?_ (hsd.le_tsum k₀ fun j _ => mul_nonneg measureReal_nonneg
      (mul_nonneg (Nat.cast_nonneg j) (pow_nonneg hq0.le _)))
    exact mul_pos hνpos (mul_pos (by exact_mod_cast (by omega : 0 < k₀)) (pow_pos hq0 _))
  · -- `γ (1 - q) < φ(1) - φ(q) = 1 - q`
    have hfix : pgf id ν q = q := (isLeast_extinctionProb ν).1.2
    have hs1 := summable_mass_mul_pow (ν := ν) (x := 1) (by norm_num)
    have hsq := summable_mass_mul_pow (ν := ν) (x := q) habs.le
    have h1 : ∑' k : ℕ, ν.real {k} * (1 : ℝ) ^ k = 1 := by
      rw [← pgf_eq_tsum' (by norm_num), pgf_one]
    have hq : ∑' k : ℕ, ν.real {k} * q ^ k = q := by rw [← pgf_eq_tsum' habs.le, hfix]
    have hlt : ∑' k : ℕ, ν.real {k} * (k * q ^ (k - 1)) * (1 - q) <
        ∑' k : ℕ, (ν.real {k} * (1 : ℝ) ^ k - ν.real {k} * q ^ k) := by
      refine Summable.tsum_lt_tsum (i := k₀) (fun k => ?_) ?_ (hsd.mul_right _) (hs1.sub hsq)
      · simp only [one_pow, mul_one]
        rw [mul_assoc, ← mul_one_sub]
        exact mul_le_mul_of_nonneg_left (nat_mul_pow_mul_le k hq0.le hq1.le) measureReal_nonneg
      · simp only [one_pow, mul_one]
        rw [mul_assoc, ← mul_one_sub]
        exact mul_lt_mul_of_pos_left (nat_mul_pow_mul_lt hk₀ hq0 hq1) hνpos
    rw [tsum_mul_right, hs1.tsum_sub hsq, h1, hq, ← hγ] at hlt
    nlinarith

/-- The generating function is strictly increasing on `[0, 1]` when the offspring law charges
some `k ≥ 1`. -/
private lemma pgf_strictMonoOn {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hν : ν {k₀} ≠ 0) :
    StrictMonoOn (pgf id ν) (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hνpos : 0 < ν.real {k₀} := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hν (measure_ne_top _ _)
  rw [pgf_eq_tsum' (by rw [abs_of_nonneg hx.1]; exact hx.2),
    pgf_eq_tsum' (by rw [abs_of_nonneg hy.1]; exact hy.2)]
  refine Summable.tsum_lt_tsum (i := k₀) (fun k => ?_) ?_
    (summable_mass_mul_pow (by rw [abs_of_nonneg hx.1]; exact hx.2))
    (summable_mass_mul_pow (by rw [abs_of_nonneg hy.1]; exact hy.2))
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hxy.le k) measureReal_nonneg
  · exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx.1 (by omega)) hνpos

/-- **`γ` is the geometric rate at which `P⁽ⁿ⁾` increases to `q`** (Athreya–Ney 1972, ch. I,
§11; Bürger 2026, eq. (3.1)). For an offspring law `ν` with extinction probability
`q = extinctionProb ν ∈ (0, 1)`, the probabilities `P⁽ⁿ⁾ = P(Z_n = 0)` of extinction by generation
`n` stay below `q`, and the ratios `(q - P⁽ⁿ⁺¹⁾) / (q - P⁽ⁿ⁾)` tend to the slope
`γ = extinctionRate ν` of the generating function at `q`. -/
theorem tendsto_extinctionRate (hq0 : 0 < extinctionProb ν) (hq1 : extinctionProb ν < 1) :
    (∀ n, (law ν n).real {0} < extinctionProb ν) ∧
      Tendsto (fun n => (extinctionProb ν - (law ν (n + 1)).real {0}) /
        (extinctionProb ν - (law ν n).real {0})) atTop (𝓝 (extinctionRate ν)) := by
  set q := extinctionProb ν with hqdef
  have habs : |q| < 1 := by rw [abs_of_pos hq0]; exact hq1
  have hder : HasDerivAt (pgf id ν) (extinctionRate ν) q :=
    (hasDerivAt_pgf ν habs).differentiableAt.hasDerivAt
  obtain ⟨k₀, hk₀, hν⟩ := exists_two_le_mass_ne_zero hq0 hq1
  have hmono := pgf_strictMonoOn (ν := ν) (by omega : 1 ≤ k₀) hν
  have hfix : pgf id ν q = q := (isLeast_extinctionProb ν).1.2
  have hP : ∀ k, (law ν k).real {0} = (pgf id ν)^[k] 0 := law_real_zero ν
  -- `P⁽ⁿ⁾ < q`
  have hlt : ∀ n, (law ν n).real {0} < q := by
    intro n
    induction n with
    | zero => rw [hP]; exact hq0
    | succ n ih =>
      rw [hP, Function.iterate_succ_apply', ← hP]
      have hPn := iterate_pgf_mem_Icc ν n unitInterval.zero_mem
      rw [← hP] at hPn
      calc pgf id ν ((law ν n).real {0}) < pgf id ν q :=
            hmono hPn ⟨hq0.le, hq1.le⟩ ih
        _ = q := hfix
  refine ⟨hlt, ?_⟩
  have hslope := (hasDerivAt_iff_tendsto_slope.1 hder)
  have hP' : Tendsto (fun n => (law ν n).real {0}) atTop (𝓝[≠] q) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_law_real_zero ν,
      Eventually.of_forall fun n => (hlt n).ne⟩
  refine (hslope.comp hP').congr fun n => ?_
  have hne : (law ν n).real {0} - q ≠ 0 := sub_ne_zero.2 (hlt n).ne
  simp only [Function.comp_apply, slope_def_field]
  rw [hfix, hP (n + 1), Function.iterate_succ_apply', ← hP n, ← neg_sub q, ← neg_sub q,
    neg_div_neg_eq]

end Rate

/-! ### Bürger's basic result -/

section Bounds

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]

/-- **Fractional-linear bounds on the extinction probabilities** (Bürger 2026, Proposition 3.1,
by Seneta's comparison argument). Let `ν` be an offspring law whose Galton–Watson process has
extinction probability `q = extinctionProb ν ∈ (0, 1)`, let `γ = extinctionRate ν` be the slope
of its generating function `φ = pgf id ν` at `q`, and let `φ_FL = fracLinearMatch q γ` be the
fractional-linear function with value `q` and slope `γ` at `q`. If `φ_FL x ≤ φ x` for every
`x ∈ [0, q]`, then for every `n` the probability `P⁽ⁿ⁾ = P(Z_n = 0)` of extinction by generation
`n` satisfies `q (1 - γ ^ n) / (1 - γ ^ n q) ≤ P⁽ⁿ⁾ ≤ q`, and equivalently the probability
`S⁽ⁿ⁾ = 1 - P⁽ⁿ⁾` of survival to generation `n` satisfies `S ≤ S⁽ⁿ⁾ ≤ S / (1 - γ ^ n (1 - S))`
with `S = 1 - q`. -/
theorem law_real_zero_mem_Icc_of_fracLinearMatch_le (hq0 : 0 < extinctionProb ν)
    (hq1 : extinctionProb ν < 1)
    (hle : ∀ x ∈ Icc 0 (extinctionProb ν),
      fracLinearMatch (extinctionProb ν) (extinctionRate ν) x ≤ pgf id ν x) (n : ℕ) :
    (law ν n).real {0} ∈ Icc (extinctionProb ν * (1 - extinctionRate ν ^ n) /
        (1 - extinctionRate ν ^ n * extinctionProb ν)) (extinctionProb ν) ∧
      1 - (law ν n).real {0} ∈ Icc (1 - extinctionProb ν)
        ((1 - extinctionProb ν) / (1 - extinctionRate ν ^ n * (1 - (1 - extinctionProb ν)))) := by
  set q := extinctionProb ν with hqdef
  set γ := extinctionRate ν with hγdef
  obtain ⟨hγ0, hγ1⟩ := extinctionRate_mem_Ioo hq0 hq1
  have hP : ∀ k, (law ν k).real {0} = (pgf id ν)^[k] 0 := law_real_zero ν
  -- the upper bound
  have hupper : ∀ k, (law ν k).real {0} ≤ q := fun k =>
    le_ciSup (f := fun k => (law ν k).real {0})
      ⟨1, by rintro _ ⟨j, rfl⟩; exact measureReal_le_one⟩ k
  -- the iterates of the fractional-linear function
  set a : ℕ → ℝ := fun k => q * (1 - γ ^ k) / (1 - γ ^ k * q) with ha
  have ha_iter : ∀ k, a k = (fracLinearMatch q γ)^[k] 0 := fun k =>
    (iterate_fracLinearMatch_zero hq0 hq1 hγ0.le hγ1 k).symm
  have ha_mem : ∀ k, a k ∈ Icc 0 q := by
    intro k
    have hg0 : 0 ≤ γ ^ k := pow_nonneg hγ0.le k
    have hg1 : γ ^ k ≤ 1 := pow_le_one₀ hγ0.le hγ1.le
    have hgq : 0 < 1 - γ ^ k * q := by nlinarith
    refine ⟨div_nonneg (mul_nonneg hq0.le (by linarith)) hgq.le, ?_⟩
    rw [div_le_iff₀ hgq]
    nlinarith [mul_nonneg (mul_nonneg hg0 hq0.le) (sub_nonneg.2 hq1.le)]
  -- Seneta's comparison
  have hlower : ∀ k, a k ≤ (law ν k).real {0} := by
    intro k
    induction k with
    | zero => simp [ha, hP]
    | succ k ih =>
      rw [ha_iter, Function.iterate_succ_apply', ← ha_iter, hP, Function.iterate_succ_apply', ← hP]
      have hPk := (iterate_pgf_mem_Icc ν k unitInterval.zero_mem)
      rw [← hP] at hPk
      have hak := ha_mem k
      calc fracLinearMatch q γ (a k) ≤ pgf id ν (a k) := hle _ hak
        _ ≤ pgf id ν ((law ν k).real {0}) :=
          pgf_mono' ⟨hak.1, hak.2.trans hq1.le⟩ hPk ih
  refine ⟨⟨hlower n, hupper n⟩, ⟨by linarith [hupper n], ?_⟩⟩
  have hg0 : 0 ≤ γ ^ n := pow_nonneg hγ0.le n
  have hg1 : γ ^ n ≤ 1 := pow_le_one₀ hγ0.le hγ1.le
  have hgq : 0 < 1 - γ ^ n * q := by nlinarith
  have h1 : (1 - q) / (1 - γ ^ n * (1 - (1 - q))) = 1 - a n := by
    simp only [ha]
    rw [sub_sub_cancel, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hgq.ne']
    ring
  rw [h1]
  linarith [hlower n]

end Bounds

end MathlibExt.Probability.GaltonWatson
