/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LinearBirthDeath
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Clone sizes under general wild-type growth

A wild-type population grows deterministically with size `n τ` at time `τ`. Mutant clones are
initiated as a Poisson process of rate `μ n τ`; each clone grows as a birth–death process with
birth rate `1` and death rate `β ∈ [0, 1)`, so the mutant fitness is `1 - β > 0`. A clone sampled
uniformly among those initiated by time `t` has size `Y_t` with law and generating function
(Nicholson–Antal, Eqs. (7)–(9))

* `P(Y_t = k) = a_t⁻¹ ∫₀ᵗ n_τ P(Z_{t-τ} = k) dτ` (`clonePmf`),
* `E[s^{Y_t}] = a_t⁻¹ ∫₀ᵗ n_τ 𝒵_{t-τ}(s) dτ` (`cloneGF`), with `a_t = ∫₀ᵗ n_τ dτ`
  (`cloneMass`),

where `P(Z_u = k)` is Kendall's law `prob 1 β u k` of the birth–death process started from one
cell and `𝒵_u(s) = 1 - (1 - β) / (1 - ξ e^{-(1 - β) u})`, `ξ = (β - s) / (1 - s)`, is its
generating function (`bdGF`, Eq. (2)). The mutation rate `μ` does not enter.

The growth function satisfies Assumption 1 of the source (`IsGrowthFunction`): `n τ = 0` for
`τ < 0`; `n` is positive, continuous and monotone on `(0, ∞)`; and for every `x ≥ 0` the limit of
`n (t - x) / n t` as `t → ∞` exists and is positive.

## Main results

* `IsGrowthFunction.exists_tendsto_log_div`, `IsGrowthFunction.tendsto_ratio` (Lemma 1): the
  growth exponent `δ = lim log n_t / t` exists, is nonnegative, and `n (t - x) / n t → e^{-δ x}`.
* `hasSum_prob_mul_pow_eq_bdGF`, `hasSum_clonePmf`, `hasSum_clonePmf_mul_pow`: Kendall's law has
  generating function `𝒵`, `clonePmf` is a probability law on `ℕ`, and `cloneGF` is its
  generating function.
* `tendsto_cloneGF` (Theorem 3, integral form): for `|s| < 1`,
  `(a_t / n_t) (E[s^{Y_t}] - β) → ∫₀^∞ e^{-δ x} (𝒵_x(s) - β) dx` (`limitGF`), and
  `tendsto_clonePmf`: for `k ≥ 1`, `(a_t / n_t) P(Y_t = k) → ∫₀^∞ e^{-δ x} P(Z_x = k) dx`
  (`limitMass`).
* Closed forms of the limit: `limitGF_zero` (`log (1 - ξ)` when `δ = 0`), `hasSum_limitGF`
  (`-∑_{k ≥ 1} ξ^k / (γ + k)` when `|ξ| < 1`, `γ = δ / (1 - β)`), `limitGF_eq_hypergeometric`
  (`γ⁻¹ (1 - ₂F₁(1, γ; 1 + γ; ξ))` when `γ > 0`, `|ξ| < 1`), and `limitMass_zero` (`1 / k` when
  `δ = 0`).
* Corollary 1: `tendsto_cloneMass_div` (`a_t / n_t → 1 / δ` when `δ > 0`), hence
  `tendsto_clonePmf_of_pos` (the limit of each `P(Y_t = k)`, `k ≥ 1`, for exponential-type
  growth), `tendsto_cloneGF_of_pos` (with
  `E[s^{Y_t}] - β → (1 - β) (1 - ₂F₁(1, γ; 1 + γ; ξ))` when `|ξ| < 1`), and
  `tendsto_clonePmf_of_zero` (`P(Y_t = k) ∼ n_t / (a_t k)` for subexponential growth).

## References

* M. D. Nicholson, T. Antal, *Universal asymptotic clone size distribution for general population
  growth*, Bull. Math. Biol. 78 (2016) 2243–2276, <https://doi.org/10.1007/s11538-016-0221-x>;
  numbering from arXiv:1604.04936v2: Section 2 (Eqs. (2), (3), (6)–(9)), Section 5.1
  (Assumption 1, Lemma 1, Definition 1), Section 5.3 (Theorem 3, Corollary 1) and Appendix D
  (Lemmas D1, D2).
* D. G. Kendall, *On the generalized "birth-and-death" process*, Ann. Math. Statist. 19 (1948),
  1–15.
-/

@[expose] public section

open Real Filter Topology Set MeasureTheory
open MathlibExt.Probability.LinearBirthDeath

namespace Domains.Biology.CancerGenomics.UniversalCloneSize

/-- **The variable ξ of the birth–death generating function.** `xi β s = (β - s) / (1 - s)`;
by Lean's convention `x / 0 = 0`, `xi β 1 = 0`.

Source: M. D. Nicholson, T. Antal, Bull. Math. Biol. 78 (2016) 2243–2276, arXiv:1604.04936v2,
Eq. (2). -/
noncomputable def xi (β s : ℝ) : ℝ := (β - s) / (1 - s)

/-- **Generating function of the birth–death process.** For birth rate `1` and death rate `β`,
`bdGF β t s = 1 - (1 - β) / (1 - ξ e^{-(1 - β) t})` with `ξ = xi β s`; by Lean's convention
`x / 0 = 0` its value is `1` where the denominator vanishes.

Source: M. D. Nicholson, T. Antal, Bull. Math. Biol. 78 (2016) 2243–2276, arXiv:1604.04936v2,
Eq. (2). -/
noncomputable def bdGF (β t s : ℝ) : ℝ := 1 - (1 - β) / (1 - xi β s * exp (-(1 - β) * t))

/-- **Expected number of clones at unit mutation rate.** `cloneMass n t = a_t = ∫₀ᵗ n_τ dτ`
(an interval integral, so `cloneMass n t = -∫ₜ⁰ n_τ dτ` for `t < 0`).

Source: M. D. Nicholson, T. Antal, Bull. Math. Biol. 78 (2016) 2243–2276, arXiv:1604.04936v2,
Eq. (7). -/
noncomputable def cloneMass (n : ℝ → ℝ) (t : ℝ) : ℝ := ∫ τ in (0 : ℝ)..t, n τ

/-- **Clone size law.** `clonePmf n β t k = a_t⁻¹ ∫₀ᵗ n_τ P(Z_{t-τ} = k) dτ` with
`a_t = cloneMass n t` and `P(Z_u = k) = prob 1 β u k`, Kendall's law of the birth–death process
with birth rate `1` and death rate `β` started from one cell; its value is `0` when `a_t = 0`.

Source: M. D. Nicholson, T. Antal, Bull. Math. Biol. 78 (2016) 2243–2276, arXiv:1604.04936v2,
Eq. (8). -/
noncomputable def clonePmf (n : ℝ → ℝ) (β t : ℝ) (k : ℕ) : ℝ :=
  (cloneMass n t)⁻¹ * ∫ τ in (0 : ℝ)..t, n τ * prob 1 β (t - τ) k

/-- **Clone size generating function.** `cloneGF n β t s = a_t⁻¹ ∫₀ᵗ n_τ 𝒵_{t-τ}(s) dτ` with
`𝒵_u(s) = bdGF β u s` and `a_t = cloneMass n t`; its value is `0` when `a_t = 0`.

Source: M. D. Nicholson, T. Antal, Bull. Math. Biol. 78 (2016) 2243–2276, arXiv:1604.04936v2,
Eq. (9). -/
noncomputable def cloneGF (n : ℝ → ℝ) (β t s : ℝ) : ℝ :=
  (cloneMass n t)⁻¹ * ∫ τ in (0 : ℝ)..t, n τ * bdGF β (t - τ) s

/-- **General wild-type growth function.** `n τ = 0` for `τ < 0`; `n` is positive, continuous
and monotone on `(0, ∞)`; and for every `x ≥ 0` the ratio `n (t - x) / n t` converges, as
`t → ∞`, to a positive real number. The value `n 0` is unconstrained.

Source: M. D. Nicholson, T. Antal, Bull. Math. Biol. 78 (2016) 2243–2276, arXiv:1604.04936v2,
Assumption 1. -/
structure IsGrowthFunction (n : ℝ → ℝ) : Prop where
  eq_zero_of_neg : ∀ τ < 0, n τ = 0
  pos : ∀ τ, 0 < τ → 0 < n τ
  continuousOn : ContinuousOn n (Ioi 0)
  monotoneOn : MonotoneOn n (Ioi 0)
  exists_tendsto_ratio :
    ∀ x, 0 ≤ x → ∃ c, 0 < c ∧ Tendsto (fun t => n (t - x) / n t) atTop (𝓝 c)

/-- **Integral limit of the scaled clone generating function.**
`limitGF β δ s = ∫₀^∞ e^{-δ x} (𝒵_x(s) - β) dx` with `𝒵_x(s) = bdGF β x s` (a Bochner integral
over `(0, ∞)`, so `0` when the integrand is not integrable).

Source: M. D. Nicholson, T. Antal, Bull. Math. Biol. 78 (2016) 2243–2276, arXiv:1604.04936v2,
proof of Theorem 3 (Appendix D). -/
noncomputable def limitGF (β δ s : ℝ) : ℝ := ∫ x in Ioi 0, exp (-δ * x) * (bdGF β x s - β)

/-- **Integral limit of the scaled clone size probabilities.**
`limitMass β δ k = ∫₀^∞ e^{-δ x} P(Z_x = k) dx` with `P(Z_x = k) = prob 1 β x k` (a Bochner
integral over `(0, ∞)`, so `0` when the integrand is not integrable).

Source: M. D. Nicholson, T. Antal, Bull. Math. Biol. 78 (2016) 2243–2276, arXiv:1604.04936v2,
Eq. (8) and proof of Theorem 3 (Appendix D). -/
noncomputable def limitMass (β δ : ℝ) (k : ℕ) : ℝ := ∫ x in Ioi 0, exp (-δ * x) * prob 1 β x k

/-! ### The birth–death process -/

section BirthDeath

variable {β s : ℝ}

private lemma xi_lt_one (hβ : β < 1) (hs : s < 1) : xi β s < 1 := by
  unfold xi
  rw [div_lt_one (by linarith)]
  linarith

private lemma min_le_den {E : ℝ} (hE0 : 0 ≤ E) (hE1 : E ≤ 1) :
    min 1 (1 - xi β s) ≤ 1 - xi β s * E := by
  rcases le_or_gt 0 (xi β s) with h | h
  · have : xi β s * E ≤ xi β s := mul_le_of_le_one_right h hE1
    exact (min_le_right _ _).trans (by linarith)
  · have : xi β s * E ≤ 0 := by nlinarith
    exact (min_le_left _ _).trans (by linarith)

private lemma min_den_pos (hβ : β < 1) (hs : s < 1) : 0 < min 1 (1 - xi β s) :=
  lt_min one_pos (by linarith [xi_lt_one hβ hs])

private lemma exp_le_one' (hβ : β < 1) {x : ℝ} (hx : 0 ≤ x) : exp (-(1 - β) * x) ≤ 1 :=
  exp_le_one_iff.2 (by nlinarith)

private lemma den_pos (hβ : β < 1) (hs : s < 1) {x : ℝ} (hx : 0 ≤ x) :
    0 < 1 - xi β s * exp (-(1 - β) * x) :=
  (min_den_pos hβ hs).trans_le
    (min_le_den (exp_pos _).le (exp_le_one' hβ hx))

private lemma bdGF_sub (hβ : β < 1) (hs : s < 1) {x : ℝ} (hx : 0 ≤ x) :
    bdGF β x s - β = -((1 - β) * (xi β s * exp (-(1 - β) * x))) /
      (1 - xi β s * exp (-(1 - β) * x)) := by
  have h := (den_pos hβ hs hx).ne'
  unfold bdGF
  generalize exp (-(1 - β) * x) = E at h ⊢
  field_simp
  ring

private lemma abs_bdGF_sub_le (hβ : β < 1) (hs : s < 1) {x : ℝ} (hx : 0 ≤ x) :
    |bdGF β x s - β| ≤ (1 - β) * |xi β s| / min 1 (1 - xi β s) * exp (-(1 - β) * x) := by
  have hd := den_pos hβ hs hx
  have hm := min_le_den (β := β) (s := s) (exp_pos (-(1 - β) * x)).le (exp_le_one' hβ hx)
  have hm0 := min_den_pos hβ hs
  have h1 : 0 < 1 - β := by linarith
  rw [bdGF_sub hβ hs hx, abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos h1,
    abs_of_pos (exp_pos _), abs_of_pos hd, div_le_iff₀ hd]
  have hK : 0 ≤ (1 - β) * |xi β s| * exp (-(1 - β) * x) / min 1 (1 - xi β s) :=
    div_nonneg (mul_nonneg (mul_nonneg h1.le (abs_nonneg _)) (exp_pos _).le) hm0.le
  calc (1 - β) * (|xi β s| * exp (-(1 - β) * x))
      = (1 - β) * |xi β s| * exp (-(1 - β) * x) / min 1 (1 - xi β s) *
          min 1 (1 - xi β s) := by field_simp
    _ ≤ (1 - β) * |xi β s| * exp (-(1 - β) * x) / min 1 (1 - xi β s) *
          (1 - xi β s * exp (-(1 - β) * x)) := mul_le_mul_of_nonneg_left hm hK
    _ = _ := by ring

private lemma continuousOn_bdGF (hβ : β < 1) (hs : s < 1) :
    ContinuousOn (fun x => bdGF β x s) (Ici 0) := by
  unfold bdGF
  exact continuousOn_const.sub (continuousOn_const.div (by fun_prop)
    fun x hx => (den_pos hβ hs (mem_Ici.1 hx)).ne')

private lemma integrableOn_bdGF_sub (hβ : β < 1) (hs : s < 1) :
    IntegrableOn (fun x => bdGF β x s - β) (Ioi 0) := by
  have hint : IntegrableOn
      (fun x => (1 - β) * |xi β s| / min 1 (1 - xi β s) * exp (-(1 - β) * x)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : -(1 - β) < 0) 0).const_mul _
  refine hint.mono' ?_ ?_
  · exact (((continuousOn_bdGF hβ hs).sub continuousOn_const).mono
      Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs]
    exact abs_bdGF_sub_le hβ hs (le_of_lt hx)

/-- **Generating function of Kendall's law.** For death rate `0 ≤ β < 1`, time `t ≥ 0` and
`|s| < 1`, the law `P(Z_t = k) = prob 1 β t k` of the birth–death process with birth rate `1`
started from one cell has generating function `∑_k P(Z_t = k) s^k = bdGF β t s`, where
`bdGF β t s = 1 - (1 - β) / (1 - ξ e^{-(1 - β) t})` and `ξ = (β - s) / (1 - s)`.

Source: M. D. Nicholson, T. Antal, Bull. Math. Biol. 78 (2016) 2243–2276, arXiv:1604.04936v2,
Eqs. (2)–(3); D. G. Kendall, Ann. Math. Statist. 19 (1948) 1–15. -/
theorem hasSum_prob_mul_pow_eq_bdGF (hβ0 : 0 ≤ β) (hβ : β < 1) {t : ℝ} (ht : 0 ≤ t)
    (hs : |s| < 1) : HasSum (fun k : ℕ => prob 1 β t k * s ^ k) (bdGF β t s) := by
  have hne : (1 : ℝ) ≠ β := by intro h; linarith
  convert hasSum_prob_mul_pow_of_ne zero_le_one hβ0 ht hne hs.le using 1
  have hs1 : s < 1 := (abs_lt.1 hs).2
  have hE : 1 ≤ exp ((1 - β) * t) := one_le_exp (mul_nonneg (by linarith) ht)
  have hE0 := exp_pos ((1 - β) * t)
  have hD : 0 < (1 - s) * exp ((1 - β) * t) - (β - s) := by nlinarith
  have hs0 : (1 - s) ≠ 0 := by linarith
  unfold bdGF xi
  rw [show -(1 - β) * t = -((1 - β) * t) by ring, exp_neg]
  generalize exp ((1 - β) * t) = E at hE hE0 hD ⊢
  have e1 : 1 - (β - s) / (1 - s) * E⁻¹ = ((1 - s) * E - (β - s)) / ((1 - s) * E) := by
    field_simp
  rw [e1, div_div_eq_mul_div,
    show 1 * (1 - s) * E + 1 * s - β = (1 - s) * E - (β - s) by ring]
  ring

private lemma continuousAt_prob (hβ0 : 0 ≤ β) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    ContinuousAt (fun y => prob 1 β y k) x := by
  rcases k with _ | j
  · exact (hasDerivAt_prob_zero zero_le_one hβ0 hx).continuousAt
  · exact (hasDerivAt_prob_succ zero_le_one hβ0 hx j).continuousAt

private lemma geomRatio_eq (hβ : β < 1) (x : ℝ) :
    geomRatio 1 β x = (exp ((1 - β) * x) - 1) / (exp ((1 - β) * x) - β) := by
  have hne : (1 : ℝ) ≠ β := by intro h; linarith
  simp [geomRatio, hne]

private lemma prob_succ_le (hβ0 : 0 ≤ β) (hβ : β < 1) {x : ℝ} (hx : 0 ≤ x) (j : ℕ) :
    prob 1 β x (j + 1) ≤ exp (-(1 - β) * x) := by
  have hE : 1 ≤ exp ((1 - β) * x) := one_le_exp (mul_nonneg (by linarith) hx)
  have hEb : 0 < exp ((1 - β) * x) - β := by linarith
  have hg0 : 0 ≤ geomRatio 1 β x := by
    rw [geomRatio_eq hβ]; exact div_nonneg (by linarith) hEb.le
  have hg1 : 1 - geomRatio 1 β x = (1 - β) / (exp ((1 - β) * x) - β) := by
    rw [geomRatio_eq hβ]; field_simp; ring
  have hg1' : geomRatio 1 β x ≤ 1 := by
    have : 0 ≤ (1 - β) / (exp ((1 - β) * x) - β) := div_nonneg (by linarith) hEb.le
    linarith
  have hne : (1 : ℝ) ≠ β := by intro h; linarith
  have hα : 1 - extinctionProb 1 β x =
      (1 - β) * exp ((1 - β) * x) / (exp ((1 - β) * x) - β) := by
    simp only [extinctionProb, hne, ↓reduceIte]
    field_simp
    ring
  have hα1 : 1 - extinctionProb 1 β x ≤ 1 := by
    rw [hα, div_le_one hEb]
    nlinarith
  have hp := pow_le_one₀ hg0 hg1' (n := j)
  have hEE : exp (-(1 - β) * x) * exp ((1 - β) * x) = 1 := by
    rw [← exp_add, show -(1 - β) * x + (1 - β) * x = 0 by ring, exp_zero]
  have hle := exp_le_one' hβ hx
  simp only [prob]
  calc (1 - extinctionProb 1 β x) * (1 - geomRatio 1 β x) * geomRatio 1 β x ^ j
      ≤ 1 * (1 - geomRatio 1 β x) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hα1 (by linarith)) hp
          (pow_nonneg hg0 _) (by linarith)
    _ = (1 - β) / (exp ((1 - β) * x) - β) := by rw [hg1]; ring
    _ ≤ exp (-(1 - β) * x) := by
        rw [div_le_iff₀ hEb]
        nlinarith [exp_pos (-(1 - β) * x)]

end BirthDeath

/-! ### General growth functions -/

namespace IsGrowthFunction

variable {n : ℝ → ℝ}

/-- **A growth function is integrable on bounded intervals.** For a general growth function
`n` and `t ≥ 0`, `n` is interval integrable on `[0, t]`.

Source: M. D. Nicholson, T. Antal, Bull. Math. Biol. 78 (2016) 2243–2276, arXiv:1604.04936v2,
Assumption 1 and Eq. (7). -/
theorem intervalIntegrable (hn : IsGrowthFunction n) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable n volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have hc : IntegrableOn (fun _ : ℝ => n t) (Ioc 0 t) :=
    (continuous_const.integrableOn_Icc (a := 0) (b := t)).mono_set Ioc_subset_Icc_self
  refine hc.mono' ?_ ?_
  · exact (hn.continuousOn.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_of_nonneg (hn.pos x hx.1).le]
    exact hn.monotoneOn (mem_Ioi.2 hx.1) (mem_Ioi.2 ht) hx.2

/-- **The expected number of clones is positive.** For a general growth function `n` and
`t > 0`, `a_t = ∫₀ᵗ n_τ dτ > 0`.

Source: M. D. Nicholson, T. Antal, Bull. Math. Biol. 78 (2016) 2243–2276, arXiv:1604.04936v2,
Eq. (7). -/
theorem cloneMass_pos (hn : IsGrowthFunction n) {t : ℝ} (ht : 0 < t) : 0 < cloneMass n t :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (hn.intervalIntegrable ht.le)
    (fun x hx => hn.pos x hx.1) ht

private lemma tendsto_div_of_tendsto_sub {h : ℝ → ℝ} {x e : ℝ} (hx : 0 < x)
    (hb : ∀ T, 1 ≤ T → ∃ M, ∀ t ∈ Icc T (T + x), |h t| ≤ M)
    (hd : Tendsto (fun t => h t - h (t - x)) atTop (𝓝 e)) :
    Tendsto (fun t => h t / t) atTop (𝓝 (e / x)) := by
  set g : ℝ → ℝ := fun t => h t - e / x * t with hg
  have hgd : Tendsto (fun t => g t - g (t - x)) atTop (𝓝 0) := by
    have : (fun t => g t - g (t - x)) = fun t => (h t - h (t - x)) - e := by
      funext t; simp only [hg]; field_simp; ring
    rw [this, ← sub_self e]
    exact hd.sub_const e
  have hgb : ∀ T, 1 ≤ T → ∃ M, ∀ t ∈ Icc T (T + x), |g t| ≤ M := by
    intro T hT
    obtain ⟨M, hM⟩ := hb T hT
    refine ⟨M + |e / x| * (T + x), fun t ht => ?_⟩
    have h1 := hM t ht
    have h2 : |e / x * t| ≤ |e / x| * (T + x) := by
      rw [abs_mul, abs_of_nonneg (by linarith [ht.1] : (0 : ℝ) ≤ t)]
      exact mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)
    calc |g t| = |h t - e / x * t| := rfl
      _ ≤ |h t| + |e / x * t| := abs_sub _ _
      _ ≤ _ := add_le_add h1 h2
  have key : Tendsto (fun t => g t / t) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.1 hgd (ε * x / 2) (by positivity)
    set T := max T₁ 1
    have hT1 : 1 ≤ T := le_max_right _ _
    obtain ⟨M, hM⟩ := hgb T hT1
    have step : ∀ m : ℕ, ∀ t, T + m * x ≤ t → |g t - g (t - m * x)| ≤ m * (ε * x / 2) := by
      intro m
      induction m with
      | zero => intro t _; simp
      | succ m ih =>
        intro t ht
        have e0 : ((m + 1 : ℕ) : ℝ) * x = m * x + x := by push_cast; ring
        rw [e0] at ht
        have h1 := ih t (by linarith)
        have h2 : |g (t - m * x) - g (t - m * x - x)| ≤ ε * x / 2 := by
          have := hT₁ (t - m * x) (by linarith [le_max_left T₁ 1])
          rw [Real.dist_eq, sub_zero] at this
          exact this.le
        have e1 : t - ((m + 1 : ℕ) : ℝ) * x = t - m * x - x := by push_cast; ring
        rw [e1]
        calc |g t - g (t - m * x - x)|
            = |(g t - g (t - m * x)) + (g (t - m * x) - g (t - m * x - x))| := by ring_nf
          _ ≤ |g t - g (t - m * x)| + |g (t - m * x) - g (t - m * x - x)| := abs_add_le _ _
          _ ≤ m * (ε * x / 2) + ε * x / 2 := add_le_add h1 h2
          _ = ((m + 1 : ℕ) : ℝ) * (ε * x / 2) := by push_cast; ring
    refine ⟨max T (2 * |M| / ε + 1), fun t ht => ?_⟩
    have hTt : T ≤ t := (le_max_left _ _).trans ht
    have ht0 : 0 < t := by linarith
    set m := ⌊(t - T) / x⌋₊
    have hm1 : (m : ℝ) ≤ (t - T) / x := Nat.floor_le (div_nonneg (by linarith) hx.le)
    have hm2 : (t - T) / x < m + 1 := Nat.lt_floor_add_one _
    have hm1' : (m : ℝ) * x ≤ t - T := by rwa [le_div_iff₀ hx] at hm1
    have hm2' : t - T < (m + 1) * x := by rwa [div_lt_iff₀ hx] at hm2
    have hmem : t - m * x ∈ Icc T (T + x) := ⟨by linarith, by nlinarith⟩
    have hb1 := hM _ hmem
    have hs := step m t (by linarith)
    have hmx : (m : ℝ) * (ε * x / 2) ≤ t * (ε / 2) := by
      have : (m : ℝ) * x ≤ t := by linarith
      calc (m : ℝ) * (ε * x / 2) = (m * x) * (ε / 2) := by ring
        _ ≤ t * (ε / 2) := mul_le_mul_of_nonneg_right this (by positivity)
    have hgt : |g t| ≤ |M| + t * (ε / 2) := by
      calc |g t| = |(g t - g (t - m * x)) + g (t - m * x)| := by ring_nf
        _ ≤ |g t - g (t - m * x)| + |g (t - m * x)| := abs_add_le _ _
        _ ≤ m * (ε * x / 2) + M := add_le_add hs hb1
        _ ≤ t * (ε / 2) + |M| := add_le_add hmx (le_abs_self M)
        _ = _ := by ring
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos ht0, div_lt_iff₀ ht0]
    have h3 : 2 * |M| / ε + 1 ≤ t := (le_max_right _ _).trans ht
    have h2M : 2 * |M| < t * ε := by
      have := (div_lt_iff₀ hε).1 (by linarith : 2 * |M| / ε < t)
      linarith
    linarith
  have hfin : (fun t => g t / t + e / x) =ᶠ[atTop] fun t => h t / t := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp only [hg]
    field_simp
    ring
  simpa using (key.add_const (e / x)).congr' hfin

private lemma log_sub_tendsto (hn : IsGrowthFunction n) {x c : ℝ} (hx : 0 ≤ x) (hc : 0 < c)
    (h : Tendsto (fun t => n (t - x) / n t) atTop (𝓝 c)) :
    Tendsto (fun t => log (n t) - log (n (t - x))) atTop (𝓝 (-log c)) := by
  have hl : Tendsto (fun t => log (n (t - x) / n t)) atTop (𝓝 (log c)) :=
    (continuousAt_log hc.ne').tendsto.comp h
  refine hl.neg.congr' ?_
  filter_upwards [eventually_gt_atTop x] with t ht
  have h1 : 0 < n (t - x) := hn.pos _ (by linarith)
  have h2 : 0 < n t := hn.pos _ (by linarith)
  rw [log_div h1.ne' h2.ne']
  ring

private lemma log_bdd (hn : IsGrowthFunction n) {x : ℝ} (hx : 0 < x) :
    ∀ T, 1 ≤ T → ∃ M, ∀ t ∈ Icc T (T + x), |log (n t)| ≤ M := by
  intro T hT
  refine ⟨|log (n T)| + |log (n (T + x))|, fun t ht => ?_⟩
  have hT0 : 0 < T := by linarith
  have ht0 : 0 < t := by linarith [ht.1]
  have h1 : n T ≤ n t := hn.monotoneOn (mem_Ioi.2 hT0) (mem_Ioi.2 ht0) ht.1
  have h2 : n t ≤ n (T + x) :=
    hn.monotoneOn (mem_Ioi.2 ht0) (mem_Ioi.2 (by linarith)) ht.2
  have l1 := log_le_log (hn.pos T hT0) h1
  have l2 := log_le_log (hn.pos t ht0) h2
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (log (n T)), abs_nonneg (log (n (T + x)))]
  · linarith [le_abs_self (log (n (T + x))), abs_nonneg (log (n T))]

/-- **Existence of the growth exponent.** For a general growth function `n`, the limit
`δ = lim_{t → ∞} log n_t / t` exists and is nonnegative.

Source: M. D. Nicholson, T. Antal, Bull. Math. Biol. 78 (2016) 2243–2276, arXiv:1604.04936v2,
Lemma 1. -/
theorem exists_tendsto_log_div (hn : IsGrowthFunction n) :
    ∃ δ, 0 ≤ δ ∧ Tendsto (fun t => log (n t) / t) atTop (𝓝 δ) := by
  obtain ⟨c, hc, hlim⟩ := hn.exists_tendsto_ratio 1 zero_le_one
  have hc1 : c ≤ 1 := by
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_gt_atTop 1] with t ht
    rw [div_le_one (hn.pos t (by linarith))]
    exact hn.monotoneOn (mem_Ioi.2 (by linarith)) (mem_Ioi.2 (by linarith)) (by linarith)
  refine ⟨-log c, by linarith [log_nonpos hc.le hc1], ?_⟩
  simpa using tendsto_div_of_tendsto_sub one_pos (log_bdd hn one_pos)
    (log_sub_tendsto hn zero_le_one hc hlim)

/-- **Exponential form of the growth ratio.** For a general growth function `n` with growth
exponent `δ = lim_{t → ∞} log n_t / t` and every `x ≥ 0`, `n (t - x) / n t → e^{-δ x}` as
`t → ∞`.

Source: M. D. Nicholson, T. Antal, Bull. Math. Biol. 78 (2016) 2243–2276, arXiv:1604.04936v2,
Lemma 1. -/
theorem tendsto_ratio (hn : IsGrowthFunction n) {δ : ℝ}
    (hδ : Tendsto (fun t => log (n t) / t) atTop (𝓝 δ)) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun t => n (t - x) / n t) atTop (𝓝 (exp (-δ * x))) := by
  obtain ⟨c, hc, hlim⟩ := hn.exists_tendsto_ratio x hx
  rcases hx.eq_or_lt with rfl | hx0
  · simp only [sub_zero, mul_zero, exp_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [div_self (hn.pos t ht).ne']
  · have h2 := tendsto_div_of_tendsto_sub hx0 (log_bdd hn hx0) (log_sub_tendsto hn hx hc hlim)
    have heq : -log c / x = δ := tendsto_nhds_unique h2 hδ
    have hx' := hx0.ne'
    have : c = exp (-δ * x) := by
      rw [← heq, show -(-log c / x) * x = log c by field_simp, exp_log hc]
    rwa [this] at hlim

private lemma ratio_le (hn : IsGrowthFunction n) {δ : ℝ}
    (hδ : Tendsto (fun t => log (n t) / t) atTop (𝓝 δ)) {δ' : ℝ} (hδ'0 : 0 ≤ δ')
    (hδ' : δ' < δ) :
    ∃ C T, 0 < C ∧ 1 ≤ T ∧ ∀ t, T ≤ t → ∀ x ∈ Ioo 0 t, n (t - x) / n t ≤ C * exp (-δ' * x) := by
  have h1 := hn.tendsto_ratio hδ zero_le_one
  set q := exp (-δ')
  have hq : exp (-δ * 1) < q := exp_lt_exp.2 (by linarith)
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds hq))
  set T := max T₁ 2
  have hT2 : 2 ≤ T := le_max_right _ _
  have hstep : ∀ t, T ≤ t → n (t - 1) ≤ q * n t := by
    intro t ht
    have := hT₁ t ((le_max_left _ _).trans ht)
    have hnt : 0 < n t := hn.pos t (by linarith)
    rw [div_lt_iff₀ hnt] at this
    exact this.le
  have hq0 : 0 ≤ q := (exp_pos _).le
  have hind : ∀ m : ℕ, ∀ t, T + m ≤ t → n (t - m) ≤ q ^ m * n t := by
    intro m
    induction m with
    | zero => intro t _; simp
    | succ m ih =>
      intro t ht
      push_cast at ht ⊢
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have := ih (t - 1) (by linarith)
      rw [show t - (m + 1) = t - 1 - m by ring]
      calc n (t - 1 - m) ≤ q ^ m * n (t - 1) := this
        _ ≤ q ^ m * (q * n t) :=
          mul_le_mul_of_nonneg_left (hstep t (by linarith)) (pow_nonneg hq0 _)
        _ = q ^ (m + 1) * n t := by ring
  have hqpow : ∀ m : ℕ, q ^ m = exp (-δ' * m) := fun m => by
    rw [← exp_nat_mul]; congr 1; ring
  refine ⟨exp (δ' * (T + 1)), T, exp_pos _, by linarith, fun t ht x hx => ?_⟩
  have hnt : 0 < n t := hn.pos t (by linarith)
  rw [div_le_iff₀ hnt]
  rcases le_or_gt x (t - T) with hxT | hxT
  · set m := ⌊x⌋₊
    have hm1 : (m : ℝ) ≤ x := Nat.floor_le hx.1.le
    have hm2 : x < m + 1 := Nat.lt_floor_add_one x
    have hmono : n (t - x) ≤ n (t - m) :=
      hn.monotoneOn (mem_Ioi.2 (by linarith)) (mem_Ioi.2 (by linarith)) (by linarith)
    have hm := hind m t (by linarith)
    have hexp : exp (-δ' * m) ≤ exp (δ' * (T + 1)) * exp (-δ' * x) := by
      rw [← exp_add]
      apply exp_le_exp.2
      nlinarith [mul_le_mul_of_nonneg_left (show x - m ≤ T + 1 by linarith) hδ'0]
    calc n (t - x) ≤ q ^ m * n t := hmono.trans hm
      _ = exp (-δ' * m) * n t := by rw [hqpow]
      _ ≤ exp (δ' * (T + 1)) * exp (-δ' * x) * n t := mul_le_mul_of_nonneg_right hexp hnt.le
  · set m := ⌊t - T⌋₊
    have hm1 : (m : ℝ) ≤ t - T := Nat.floor_le (by linarith)
    have hm2 : t - T < m + 1 := Nat.lt_floor_add_one _
    have hmono1 : n (t - x) ≤ n T :=
      hn.monotoneOn (mem_Ioi.2 (by linarith [hx.2])) (mem_Ioi.2 (by linarith)) (by linarith)
    have hmono2 : n T ≤ n (t - m) :=
      hn.monotoneOn (mem_Ioi.2 (by linarith)) (mem_Ioi.2 (by linarith)) (by linarith)
    have hm := hind m t (by linarith)
    have hexp : exp (-δ' * m) ≤ exp (δ' * (T + 1)) * exp (-δ' * x) := by
      rw [← exp_add]
      apply exp_le_exp.2
      nlinarith [mul_le_mul_of_nonneg_left (show x - m ≤ T + 1 by linarith [hx.2]) hδ'0]
    calc n (t - x) ≤ q ^ m * n t := hmono1.trans (hmono2.trans hm)
      _ = exp (-δ' * m) * n t := by rw [hqpow]
      _ ≤ exp (δ' * (T + 1)) * exp (-δ' * x) * n t := mul_le_mul_of_nonneg_right hexp hnt.le

private lemma tendsto_integral_ratio (hn : IsGrowthFunction n) {δ : ℝ}
    (hδ : Tendsto (fun t => log (n t) / t) atTop (𝓝 δ)) {G B : ℝ → ℝ}
    (hG : ContinuousOn G (Ici 0)) (hB : IntegrableOn B (Ioi 0))
    (hB0 : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ B x)
    (hbd : ∀ᶠ t in atTop, ∀ x ∈ Ioo 0 t, ‖n (t - x) / n t * G x‖ ≤ B x) :
    Tendsto (fun t => ∫ x in (0 : ℝ)..t, n (t - x) / n t * G x) atTop
      (𝓝 (∫ x in Ioi 0, exp (-δ * x) * G x)) := by
  let F : ℝ → ℝ → ℝ := fun t => (Iio t).indicator (fun x => n (t - x) / n t * G x)
  have hF : (fun t => ∫ x in Ioi 0, F t x) =ᶠ[atTop]
      fun t => ∫ x in (0 : ℝ)..t, n (t - x) / n t * G x := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [intervalIntegral.integral_of_le ht.le, setIntegral_indicator measurableSet_Iio,
      Ioi_inter_Iio, integral_Ioc_eq_integral_Ioo]
  refine Tendsto.congr' hF ?_
  refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hB ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht
    refine (aestronglyMeasurable_indicator_iff measurableSet_Iio).2 ?_
    rw [Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi]
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    refine ContinuousOn.mul ?_ (hG.mono fun x hx => le_of_lt hx.1)
    refine ContinuousOn.div_const ?_ _
    exact hn.continuousOn.comp (by fun_prop : ContinuousOn (fun x : ℝ => t - x) (Ioo 0 t))
      fun x hx => mem_Ioi.2 (by linarith [hx.2])
  · filter_upwards [hbd, eventually_gt_atTop 0] with t ht ht0
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    by_cases hxt : x < t
    · simp only [F, indicator_of_mem (mem_Iio.2 hxt)]
      exact ht x ⟨hx, hxt⟩
    · simp only [F, indicator_of_notMem (show x ∉ Iio t from hxt), norm_zero]
      exact hB0 x hx
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    refine ((hn.tendsto_ratio hδ (le_of_lt hx)).mul_const (G x)).congr' ?_
    filter_upwards [eventually_gt_atTop x] with t ht
    simp only [F, indicator_of_mem (mem_Iio.2 ht)]

private lemma integral_ratio_eq (n G : ℝ → ℝ) (t : ℝ) :
    ∫ x in (0 : ℝ)..t, n (t - x) / n t * G x =
      (n t)⁻¹ * ∫ τ in (0 : ℝ)..t, n τ * G (t - τ) := by
  have h := intervalIntegral.integral_comp_sub_left (fun x => n (t - x) * G x)
    (a := 0) (b := t) t
  simp only [sub_sub_cancel, sub_self, sub_zero] at h
  rw [h, ← intervalIntegral.integral_const_mul]
  congr 1
  funext x
  ring

private lemma ratio_bound (hn : IsGrowthFunction n) {t x : ℝ} (hx : x ∈ Ioo 0 t) (g : ℝ) :
    ‖n (t - x) / n t * g‖ ≤ |g| := by
  have h1 : 0 < n (t - x) := hn.pos _ (by linarith [hx.2])
  have h2 : 0 < n t := hn.pos _ (by linarith [hx.1, hx.2])
  have h3 : n (t - x) ≤ n t :=
    hn.monotoneOn (mem_Ioi.2 (by linarith [hx.2])) (mem_Ioi.2 (by linarith [hx.1, hx.2]))
      (by linarith [hx.1])
  rw [norm_mul, Real.norm_of_nonneg (div_pos h1 h2).le, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one h2).2 h3)

private lemma hasSum_integral_prob (hn : IsGrowthFunction n) {β : ℝ} (hβ0 : 0 ≤ β) {t : ℝ}
    (ht : 0 < t) {c : ℕ → ℝ} (hc : ∀ k, |c k| ≤ 1) {G : ℝ → ℝ}
    (hG : ∀ x, 0 ≤ x → HasSum (fun k => prob 1 β x k * c k) (G x)) :
    HasSum (fun k => ∫ τ in (0 : ℝ)..t, n τ * prob 1 β (t - τ) k * c k)
      (∫ τ in (0 : ℝ)..t, n τ * G (t - τ)) := by
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun k τ => n t * prob 1 β (t - τ) k) ?_ ?_ ?_ ?_ ?_
  · intro k
    rw [uIoc_of_le ht.le]
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    refine ((hn.continuousOn.mono Ioc_subset_Ioi_self).mul ?_).mul continuousOn_const
    intro τ hτ
    exact ((continuousAt_prob hβ0 (by linarith [hτ.2]) k).comp
      (by fun_prop : ContinuousAt (fun τ : ℝ => t - τ) τ)).continuousWithinAt
  · intro k
    refine Eventually.of_forall fun τ hτ => ?_
    rw [uIoc_of_le ht.le] at hτ
    have h0 := hn.pos τ hτ.1
    have hle : n τ ≤ n t := hn.monotoneOn (mem_Ioi.2 hτ.1) (mem_Ioi.2 ht) hτ.2
    have hp := prob_nonneg zero_le_one hβ0 (by linarith [hτ.2] : 0 ≤ t - τ) k
    rw [norm_mul, norm_mul, Real.norm_of_nonneg h0.le, Real.norm_of_nonneg hp,
      Real.norm_eq_abs]
    calc n τ * prob 1 β (t - τ) k * |c k| ≤ n t * prob 1 β (t - τ) k * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hle hp) (hc k) (abs_nonneg _)
            (mul_nonneg (h0.le.trans hle) hp)
      _ = _ := mul_one _
  · refine Eventually.of_forall fun τ hτ => ?_
    rw [uIoc_of_le ht.le] at hτ
    exact ((hasSum_prob zero_le_one hβ0 (by linarith [hτ.2])).mul_left (n t)).summable
  · refine (intervalIntegrable_const (c := n t)).congr ?_
    rw [uIoc_of_le ht.le]
    intro τ hτ
    simp only
    rw [tsum_mul_left, (hasSum_prob zero_le_one hβ0 (by linarith [hτ.2])).tsum_eq, mul_one]
  · refine Eventually.of_forall fun τ hτ => ?_
    rw [uIoc_of_le ht.le] at hτ
    have := (hG (t - τ) (by linarith [hτ.2])).mul_left (n τ)
    convert this using 2 with k
    ring

end IsGrowthFunction

open IsGrowthFunction

variable {n : ℝ → ℝ} {β s δ t : ℝ}

/-- **The clone size law is a probability law.** For a general growth function `n`, death rate
`0 ≤ β` and `t > 0`, `∑_k P(Y_t = k) = 1`.

Source: M. D. Nicholson, T. Antal, Bull. Math. Biol. 78 (2016) 2243–2276, arXiv:1604.04936v2,
Eqs. (6)–(8). -/
theorem hasSum_clonePmf (hn : IsGrowthFunction n) (hβ0 : 0 ≤ β) (ht : 0 < t) :
    HasSum (fun k => clonePmf n β t k) 1 := by
  have h := hn.hasSum_integral_prob hβ0 ht (c := fun _ => 1) (fun _ => by simp) (G := fun _ => 1)
    (fun x hx => by simpa using hasSum_prob zero_le_one hβ0 hx)
  have ha := hn.cloneMass_pos ht
  have h2 := h.mul_left (cloneMass n t)⁻¹
  simp only [mul_one] at h2
  convert h2 using 1
  · funext k
    simp only [clonePmf]
  · exact (inv_mul_cancel₀ ha.ne').symm

/-- **Generating function of the clone size law.** For a general growth function `n`, death
rate `0 ≤ β < 1`, `t > 0` and `|s| < 1`, `∑_k P(Y_t = k) s^k = cloneGF n β t s`, where
`cloneGF n β t s = a_t⁻¹ ∫₀ᵗ n_τ 𝒵_{t-τ}(s) dτ`.

Source: M. D. Nicholson, T. Antal, Bull. Math. Biol. 78 (2016) 2243–2276, arXiv:1604.04936v2,
Eqs. (8)–(9). -/
theorem hasSum_clonePmf_mul_pow (hn : IsGrowthFunction n) (hβ0 : 0 ≤ β) (hβ : β < 1)
    (ht : 0 < t) (hs : |s| < 1) :
    HasSum (fun k => clonePmf n β t k * s ^ k) (cloneGF n β t s) := by
  have h := hn.hasSum_integral_prob hβ0 ht (c := fun k => s ^ k)
    (fun k => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hs.le)
    (G := fun x => bdGF β x s) (fun x hx => hasSum_prob_mul_pow_eq_bdGF hβ0 hβ hx hs)
  convert h.mul_left (cloneMass n t)⁻¹ using 1
  · funext k
    unfold clonePmf
    rw [mul_assoc, ← intervalIntegral.integral_mul_const]
  · rfl

/-- **Universal large-time limit of the clone generating function.** For a general growth
function `n` with growth exponent `δ = lim_{t → ∞} log n_t / t`, death rate `β < 1` and
`|s| < 1`, `(a_t / n_t) (E[s^{Y_t}] - β) → ∫₀^∞ e^{-δ x} (𝒵_x(s) - β) dx = limitGF β δ s` as
`t → ∞`.

Source: M. D. Nicholson, T. Antal, Bull. Math. Biol. 78 (2016) 2243–2276, arXiv:1604.04936v2,
Theorem 3 and its proof (Appendix D). -/
theorem tendsto_cloneGF (hn : IsGrowthFunction n)
    (hδ : Tendsto (fun t => log (n t) / t) atTop (𝓝 δ)) (hβ : β < 1) (hs : |s| < 1) :
    Tendsto (fun t => cloneMass n t / n t * (cloneGF n β t s - β)) atTop
      (𝓝 (limitGF β δ s)) := by
  have hs1 : s < 1 := (abs_lt.1 hs).2
  have hG : ContinuousOn (fun x => bdGF β x s - β) (Ici 0) :=
    (continuousOn_bdGF hβ hs1).sub continuousOn_const
  have key := hn.tendsto_integral_ratio hδ hG (B := fun x => |bdGF β x s - β|)
    (integrableOn_bdGF_sub hβ hs1).abs (fun x _ => abs_nonneg _)
    (Eventually.of_forall fun t x hx => hn.ratio_bound hx _)
  refine key.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [integral_ratio_eq]
  have ha := hn.cloneMass_pos ht
  have hc : ContinuousOn (fun τ => bdGF β (t - τ) s) (uIcc 0 t) :=
    (continuousOn_bdGF hβ hs1).comp (by fun_prop) fun τ hτ => by
      rw [uIcc_of_le ht.le] at hτ; exact mem_Ici.2 (by linarith [hτ.2])
  have hI1 : IntervalIntegrable (fun τ => n τ * bdGF β (t - τ) s) volume 0 t :=
    (hn.intervalIntegrable ht.le).mul_continuousOn hc
  have hI2 : IntervalIntegrable (fun τ => n τ * β) volume 0 t :=
    (hn.intervalIntegrable ht.le).mul_const β
  simp only [mul_sub]
  rw [intervalIntegral.integral_sub hI1 hI2, intervalIntegral.integral_mul_const]
  have hA : (∫ τ in (0 : ℝ)..t, n τ) ≠ 0 := ha.ne'
  have hnt : n t ≠ 0 := (hn.pos t ht).ne'
  simp only [cloneGF, cloneMass]
  field_simp

/-- **Large-time limit of the scaled clone size probabilities.** For a general growth function
`n` with growth exponent `δ = lim_{t → ∞} log n_t / t`, death rate `0 ≤ β < 1` and `k ≥ 1`,
`(a_t / n_t) P(Y_t = k) → ∫₀^∞ e^{-δ x} P(Z_x = k) dx = limitMass β δ k` as `t → ∞`.

Source: M. D. Nicholson, T. Antal, Bull. Math. Biol. 78 (2016) 2243–2276, arXiv:1604.04936v2,
Corollary 1 and the proof of Theorem 3 (Appendix D). -/
theorem tendsto_clonePmf (hn : IsGrowthFunction n)
    (hδ : Tendsto (fun t => log (n t) / t) atTop (𝓝 δ)) (hβ0 : 0 ≤ β) (hβ : β < 1) {k : ℕ}
    (hk : 1 ≤ k) :
    Tendsto (fun t => cloneMass n t / n t * clonePmf n β t k) atTop (𝓝 (limitMass β δ k)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hG : ContinuousOn (fun x => prob 1 β x (j + 1)) (Ici 0) := fun x hx =>
    (continuousAt_prob hβ0 (mem_Ici.1 hx) _).continuousWithinAt
  have key := hn.tendsto_integral_ratio hδ hG (B := fun x => exp (-(1 - β) * x))
    (integrableOn_exp_mul_Ioi (by linarith : -(1 - β) < 0) 0) (fun x _ => (exp_pos _).le)
    (Eventually.of_forall fun t x hx => (hn.ratio_bound hx _).trans (by
      rw [abs_of_nonneg (prob_nonneg zero_le_one hβ0 hx.1.le _)]
      exact prob_succ_le hβ0 hβ hx.1.le j))
  refine key.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [integral_ratio_eq]
  have hA : cloneMass n t ≠ 0 := (hn.cloneMass_pos ht).ne'
  have hnt : n t ≠ 0 := (hn.pos t ht).ne'
  simp only [clonePmf]
  field_simp

/-! ### Closed forms of the limits -/

private lemma hyp_coeff {γ : ℝ} (hγ : 0 < γ) (k : ℕ) :
    (k.factorial : ℝ)⁻¹ * (ascPochhammer ℝ k).eval 1 * (ascPochhammer ℝ k).eval γ *
      ((ascPochhammer ℝ k).eval (1 + γ))⁻¹ = γ / (γ + k) := by
  have key : ∀ k : ℕ, (ascPochhammer ℝ k).eval γ * (γ + k) =
      γ * (ascPochhammer ℝ k).eval (1 + γ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]
      push_cast
      ring
  have hp : 0 < (ascPochhammer ℝ k).eval (1 + γ) := ascPochhammer_pos k _ (by linarith)
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  have hγk : γ + k ≠ 0 := by positivity
  rw [ascPochhammer_eval_one, eq_div_iff hγk]
  field_simp
  linear_combination key k

/-- **The limit for subexponential growth.** For death rate `β < 1` and `s < 1`, the limit
with growth exponent `δ = 0` is `limitGF β 0 s = ∫₀^∞ (𝒵_x(s) - β) dx = log (1 - ξ)`,
`ξ = (β - s) / (1 - s)`.

Source: M. D. Nicholson, T. Antal, Bull. Math. Biol. 78 (2016) 2243–2276, arXiv:1604.04936v2,
Corollary 1 (case `γ* = 0`). -/
theorem limitGF_zero (hβ : β < 1) (hs : s < 1) : limitGF β 0 s = log (1 - xi β s) := by
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt
      (fun x => -log (1 - xi β s * exp (-(1 - β) * x)))
      (exp (-0 * x) * (bdGF β x s - β)) x := by
    intro x hx
    have hd := den_pos hβ hs (mem_Ici.1 hx)
    have h1 := ((((hasDerivAt_id' x).const_mul (-(1 - β))).exp.const_mul (xi β s)).const_sub
      1).log hd.ne'
    refine h1.neg.congr_deriv ?_
    rw [bdGF_sub hβ hs (mem_Ici.1 hx)]
    simp only [neg_zero, zero_mul, exp_zero, one_mul, mul_one]
    generalize exp (-(1 - β) * x) = E at hd ⊢
    field_simp
  have hint : IntegrableOn (fun x => exp (-0 * x) * (bdGF β x s - β)) (Ioi 0) := by
    simpa using integrableOn_bdGF_sub hβ hs
  have hE : Tendsto (fun x : ℝ => exp (-(1 - β) * x)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
  have hlim : Tendsto (fun x => -log (1 - xi β s * exp (-(1 - β) * x))) atTop
      (𝓝 (-log (1 - xi β s * 0))) :=
    ((continuousAt_log (by simp)).tendsto.comp ((hE.const_mul (xi β s)).const_sub 1)).neg
  rw [limitGF, integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim]
  simp

/-- **Series form of the limit.** For death rate `β < 1`, growth exponent `δ ≥ 0`, `|s| < 1`
and `|ξ| < 1`, `ξ = (β - s) / (1 - s)`, with `γ = δ / (1 - β)`,
`limitGF β δ s = -∑_{k ≥ 1} ξ^k / (γ + k)`.

Source: M. D. Nicholson, T. Antal, Bull. Math. Biol. 78 (2016) 2243–2276, arXiv:1604.04936v2,
Theorem 3. -/
theorem hasSum_limitGF (hβ : β < 1) (hδ : 0 ≤ δ) (hs : |s| < 1) (hξ : |xi β s| < 1) :
    HasSum (fun k : ℕ => xi β s ^ (k + 1) / (δ / (1 - β) + (k + 1))) (-limitGF β δ s) := by
  have hs1 : s < 1 := (abs_lt.1 hs).2
  have h1β : 0 < 1 - β := by linarith
  have hr : ∀ x : ℝ, 0 ≤ x → |xi β s| * exp (-(1 - β) * x) < 1 := fun x hx =>
    calc |xi β s| * exp (-(1 - β) * x) ≤ |xi β s| * 1 :=
          mul_le_mul_of_nonneg_left (exp_le_one' hβ hx) (abs_nonneg _)
      _ < 1 := by linarith
  have hsum : ∀ x : ℝ, 0 ≤ x → HasSum
      (fun k : ℕ => exp (-δ * x) * ((1 - β) * (xi β s * exp (-(1 - β) * x)) ^ (k + 1)))
      (exp (-δ * x) * -(bdGF β x s - β)) := by
    intro x hx
    have hr' : |xi β s * exp (-(1 - β) * x)| < 1 := by
      rw [abs_mul, abs_of_pos (exp_pos _)]; exact hr x hx
    have hg := (((hasSum_geometric_of_abs_lt_one hr').mul_left
      (xi β s * exp (-(1 - β) * x))).mul_left (1 - β)).mul_left (exp (-δ * x))
    convert hg using 1
    · funext k
      ring
    · rw [bdGF_sub hβ hs1 hx]
      have hd := den_pos hβ hs1 hx
      generalize exp (-(1 - β) * x) = E at hd ⊢
      field_simp
  have hterm : ∀ k : ℕ, ∫ x in Ioi 0,
      exp (-δ * x) * ((1 - β) * (xi β s * exp (-(1 - β) * x)) ^ (k + 1)) =
      xi β s ^ (k + 1) / (δ / (1 - β) + (k + 1)) := by
    intro k
    have hk : 0 < ((k : ℝ) + 1) * (1 - β) := mul_pos (by positivity) h1β
    have hc : -(δ + ((k : ℝ) + 1) * (1 - β)) < 0 := by linarith
    have heq : (fun x => exp (-δ * x) * ((1 - β) * (xi β s * exp (-(1 - β) * x)) ^ (k + 1))) =
        fun x => (1 - β) * xi β s ^ (k + 1) * exp (-(δ + ((k : ℝ) + 1) * (1 - β)) * x) := by
      funext x
      rw [mul_pow, ← exp_nat_mul]
      have : exp (-δ * x) * exp (((k + 1 : ℕ) : ℝ) * (-(1 - β) * x)) =
          exp (-(δ + ((k : ℝ) + 1) * (1 - β)) * x) := by
        rw [← exp_add]
        congr 1
        push_cast
        ring
      rw [← this]
      ring
    rw [heq, integral_const_mul, integral_exp_mul_Ioi hc 0]
    simp only [mul_zero, exp_zero]
    have h2 : δ + ((k : ℝ) + 1) * (1 - β) ≠ 0 := by linarith
    have h3 : δ / (1 - β) + ((k : ℝ) + 1) ≠ 0 := by
      have : 0 ≤ δ / (1 - β) := div_nonneg hδ h1β.le
      positivity
    field_simp
  have hint := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioi 0))
    (F := fun (k : ℕ) x => exp (-δ * x) * ((1 - β) * (xi β s * exp (-(1 - β) * x)) ^ (k + 1)))
    (f := fun x => exp (-δ * x) * -(bdGF β x s - β))
    (fun k x => (1 - β) * ((|xi β s| * exp (-(1 - β) * x)) * (|xi β s| * exp (-(1 - β) * x)) ^ k))
    (fun k => (Continuous.aestronglyMeasurable (by fun_prop)))
    (fun k => by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hδx : exp (-δ * x) ≤ 1 := exp_le_one_iff.2 (by nlinarith [le_of_lt (mem_Ioi.1 hx)])
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (exp_pos _).le, Real.norm_of_nonneg h1β.le,
        norm_pow, Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos (-(1 - β) * x)), ← pow_succ']
      have h0 : 0 ≤ (1 - β) * (|xi β s| * exp (-(1 - β) * x)) ^ (k + 1) := by positivity
      calc exp (-δ * x) * ((1 - β) * (|xi β s| * exp (-(1 - β) * x)) ^ (k + 1))
          ≤ 1 * ((1 - β) * (|xi β s| * exp (-(1 - β) * x)) ^ (k + 1)) :=
            mul_le_mul_of_nonneg_right hδx h0
        _ = _ := one_mul _)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact (((hasSum_geometric_of_lt_one (by positivity) (hr x (le_of_lt hx))).mul_left
        (|xi β s| * exp (-(1 - β) * x))).mul_left (1 - β)).summable)
    (by
      have hcl : IntegrableOn (fun x => (1 - β) * ((|xi β s| * exp (-(1 - β) * x)) *
          (1 - |xi β s| * exp (-(1 - β) * x))⁻¹)) (Ioi 0) := by
        refine ((integrableOn_exp_mul_Ioi (by linarith : -(1 - β) < 0) 0).const_mul
          ((1 - β) * |xi β s| / (1 - |xi β s|))).mono' ?_ ?_
        · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
          refine continuousOn_const.mul (ContinuousOn.mul (by fun_prop) ?_)
          exact ContinuousOn.inv₀ (by fun_prop) fun x hx => (sub_pos.2 (hr x (le_of_lt hx))).ne'
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          have h1 := hr x (le_of_lt hx)
          have h2 : |xi β s| * exp (-(1 - β) * x) ≤ |xi β s| :=
            mul_le_of_le_one_right (abs_nonneg _) (exp_le_one' hβ (le_of_lt hx))
          have h3 : 0 < 1 - |xi β s| := by linarith
          rw [Real.norm_of_nonneg (by
            have := sub_pos.2 h1
            positivity)]
          rw [← div_eq_mul_inv, mul_div_assoc', div_le_iff₀ (sub_pos.2 h1)]
          have h4 : 0 ≤ (1 - β) * |xi β s| / (1 - |xi β s|) * exp (-(1 - β) * x) := by
            positivity
          calc (1 - β) * (|xi β s| * exp (-(1 - β) * x))
              = (1 - β) * |xi β s| / (1 - |xi β s|) * exp (-(1 - β) * x) * (1 - |xi β s|) := by
                field_simp
            _ ≤ (1 - β) * |xi β s| / (1 - |xi β s|) * exp (-(1 - β) * x) *
                (1 - |xi β s| * exp (-(1 - β) * x)) := mul_le_mul_of_nonneg_left (by linarith) h4
      refine hcl.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact ((((hasSum_geometric_of_lt_one (by positivity) (hr x (le_of_lt hx))).mul_left
        (|xi β s| * exp (-(1 - β) * x))).mul_left (1 - β)).tsum_eq).symm)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact hsum x (le_of_lt hx))
  have hval : ∫ x in Ioi 0, exp (-δ * x) * -(bdGF β x s - β) = -limitGF β δ s := by
    simp only [mul_neg, integral_neg, limitGF]
  rw [← hval]
  convert hint using 1
  funext k
  exact (hterm k).symm

/-- **Hypergeometric form of the limit.** For death rate `β < 1`, growth exponent `δ > 0`,
`|s| < 1` and `|ξ| < 1`, `ξ = (β - s) / (1 - s)`, with `γ = δ / (1 - β)`,
`limitGF β δ s = γ⁻¹ (1 - ₂F₁(1, γ; 1 + γ; ξ))`.

Source: M. D. Nicholson, T. Antal, Bull. Math. Biol. 78 (2016) 2243–2276, arXiv:1604.04936v2,
Theorem 3. -/
theorem limitGF_eq_hypergeometric (hβ : β < 1) (hδ : 0 < δ) (hs : |s| < 1)
    (hξ : |xi β s| < 1) :
    limitGF β δ s = (δ / (1 - β))⁻¹ *
      (1 - ordinaryHypergeometric (1 : ℝ) (δ / (1 - β)) (1 + δ / (1 - β)) (xi β s)) := by
  have hγ0 : 0 < δ / (1 - β) := div_pos hδ (by linarith)
  have h := (hasSum_limitGF hβ hδ.le hs hξ).mul_left (δ / (1 - β))
  have hF : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ * (ascPochhammer ℝ k).eval 1 *
      (ascPochhammer ℝ k).eval (δ / (1 - β)) *
      ((ascPochhammer ℝ k).eval (1 + δ / (1 - β)))⁻¹ * xi β s ^ k)
      (1 + δ / (1 - β) * -limitGF β δ s) := by
    refine (hasSum_nat_add_iff' 1).1 ?_
    simp only [hyp_coeff hγ0, Finset.sum_range_one, Nat.cast_zero, add_zero,
      div_self hγ0.ne', pow_zero, mul_one, add_sub_cancel_left]
    convert h using 2 with k
    push_cast
    ring
  have hFeq : ordinaryHypergeometric (1 : ℝ) (δ / (1 - β)) (1 + δ / (1 - β)) (xi β s) =
      1 + δ / (1 - β) * -limitGF β δ s := by
    rw [ordinaryHypergeometric_eq_tsum]
    simp only [smul_eq_mul]
    exact hF.tsum_eq
  rw [hFeq]
  field_simp
  ring

/-- **The limiting clone size law for subexponential growth.** For death rate `0 ≤ β < 1` and
`k ≥ 1`, the limit with growth exponent `δ = 0` is
`limitMass β 0 k = ∫₀^∞ P(Z_x = k) dx = 1 / k`.

Source: M. D. Nicholson, T. Antal, Bull. Math. Biol. 78 (2016) 2243–2276, arXiv:1604.04936v2,
Corollary 1 (case `γ* = 0`). -/
theorem limitMass_zero (hβ0 : 0 ≤ β) (hβ : β < 1) {k : ℕ} (hk : 1 ≤ k) :
    limitMass β 0 k = 1 / k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hne : (1 : ℝ) ≠ β := by intro h; linarith
  have hgd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt
      (fun x => ((exp ((1 - β) * x) - 1) / (exp ((1 - β) * x) - β)) ^ (j + 1) / ((j : ℝ) + 1))
      (exp (-0 * x) * prob 1 β x (j + 1)) x := by
    intro x hx
    have hE : 1 ≤ exp ((1 - β) * x) := one_le_exp (mul_nonneg (by linarith) (mem_Ici.1 hx))
    have hEb : exp ((1 - β) * x) - β ≠ 0 := by linarith
    have hdE : HasDerivAt (fun x => exp ((1 - β) * x)) (exp ((1 - β) * x) * (1 - β)) x := by
      simpa using ((hasDerivAt_id' x).const_mul (1 - β)).exp
    have h2 := ((((hdE.sub_const 1).div (hdE.sub_const β) hEb).pow (j + 1)).div_const
      ((j : ℝ) + 1))
    refine h2.congr_deriv ?_
    simp only [Pi.div_apply, prob, extinctionProb, geomRatio, hne, ↓reduceIte, neg_zero, zero_mul,
      exp_zero, one_mul, Nat.add_sub_cancel]
    generalize exp ((1 - β) * x) = E at hE hEb ⊢
    push_cast
    field_simp
    ring
  have hE : Tendsto (fun x : ℝ => exp ((1 - β) * x) - β) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by linarith)))
  have hg : Tendsto (fun x => (exp ((1 - β) * x) - 1) / (exp ((1 - β) * x) - β)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun x => 1 - (1 - β) / (exp ((1 - β) * x) - β)) atTop (𝓝 (1 - 0)) :=
      (tendsto_const_nhds.div_atTop hE).const_sub 1
    rw [sub_zero] at h0
    refine h0.congr' ?_
    filter_upwards [hE.eventually_gt_atTop 0] with x hx
    field_simp
    ring
  have hlim := (hg.pow (j + 1)).div_const ((j : ℝ) + 1)
  rw [limitMass, integral_Ioi_of_hasDerivAt_of_nonneg' hgd
    (fun x hx => mul_nonneg (exp_pos _).le (prob_nonneg zero_le_one hβ0 (le_of_lt hx) _)) hlim]
  simp

/-! ### Exponential-type and subexponential growth -/

/-- **The expected number of clones for exponential-type growth.** For a general growth function
`n` with growth exponent `δ = lim_{t → ∞} log n_t / t > 0`, `a_t / n_t → 1 / δ` as `t → ∞`.

Source: M. D. Nicholson, T. Antal, Bull. Math. Biol. 78 (2016) 2243–2276, arXiv:1604.04936v2,
Section 5.3 and Lemma D1. -/
theorem tendsto_cloneMass_div (hn : IsGrowthFunction n)
    (hδ : Tendsto (fun t => log (n t) / t) atTop (𝓝 δ)) (hδ0 : 0 < δ) :
    Tendsto (fun t => cloneMass n t / n t) atTop (𝓝 δ⁻¹) := by
  obtain ⟨C, T, hC, hT, hCT⟩ := hn.ratio_le hδ (δ' := δ / 2) (by linarith) (by linarith)
  have key := hn.tendsto_integral_ratio hδ (G := fun _ => 1) continuousOn_const
    (B := fun x => C * exp (-(δ / 2) * x))
    ((integrableOn_exp_mul_Ioi (by linarith : -(δ / 2) < 0) 0).const_mul C)
    (fun x _ => (mul_pos hC (exp_pos _)).le)
    (eventually_atTop.2 ⟨T, fun t ht x hx => by
      rw [mul_one, Real.norm_of_nonneg (div_pos (hn.pos _ (by linarith [hx.2]))
        (hn.pos _ (by linarith [hx.1, hx.2]))).le]
      exact hCT t ht x hx⟩)
  have hval : ∫ x in Ioi 0, exp (-δ * x) * 1 = δ⁻¹ := by
    simp only [mul_one]
    rw [integral_exp_mul_Ioi (by linarith : -δ < 0) 0]
    simp
  rw [hval] at key
  refine key.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [integral_ratio_eq]
  simp only [mul_one, cloneMass]
  ring

/-- **Large-time clone size probabilities for exponential-type growth.** For a general growth
function `n` with growth exponent `δ = lim_{t → ∞} log n_t / t > 0`, death rate `0 ≤ β < 1` and
`k ≥ 1`, `P(Y_t = k) → δ ∫₀^∞ e^{-δ x} P(Z_x = k) dx = δ · limitMass β δ k` as `t → ∞`.

Source: M. D. Nicholson, T. Antal, Bull. Math. Biol. 78 (2016) 2243–2276, arXiv:1604.04936v2,
Corollary 1 (case `γ* > 0`). -/
theorem tendsto_clonePmf_of_pos (hn : IsGrowthFunction n)
    (hδ : Tendsto (fun t => log (n t) / t) atTop (𝓝 δ)) (hδ0 : 0 < δ) (hβ0 : 0 ≤ β)
    (hβ : β < 1) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun t => clonePmf n β t k) atTop (𝓝 (δ * limitMass β δ k)) := by
  have h1 := (tendsto_cloneMass_div hn hδ hδ0).inv₀ (inv_ne_zero hδ0.ne')
  rw [inv_inv] at h1
  refine (h1.mul (tendsto_clonePmf hn hδ hβ0 hβ hk)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have := (hn.cloneMass_pos ht).ne'
  have := (hn.pos t ht).ne'
  field_simp

/-- **Limit of the generating function for exponential-type growth.** For a general growth
function `n` with growth exponent `δ = lim_{t → ∞} log n_t / t > 0`, death rate `β < 1` and
`|s| < 1`, `E[s^{Y_t}] - β → δ · limitGF β δ s` as `t → ∞`; if moreover `|ξ| < 1`,
`ξ = (β - s) / (1 - s)`, the limit is `(1 - β) (1 - ₂F₁(1, γ; 1 + γ; ξ))` with
`γ = δ / (1 - β)`.

Source: M. D. Nicholson, T. Antal, Bull. Math. Biol. 78 (2016) 2243–2276, arXiv:1604.04936v2,
Corollary 1 (case `γ* > 0`). -/
theorem tendsto_cloneGF_of_pos (hn : IsGrowthFunction n)
    (hδ : Tendsto (fun t => log (n t) / t) atTop (𝓝 δ)) (hδ0 : 0 < δ) (hβ : β < 1)
    (hs : |s| < 1) :
    Tendsto (fun t => cloneGF n β t s - β) atTop (𝓝 (δ * limitGF β δ s)) ∧
      (|xi β s| < 1 → Tendsto (fun t => cloneGF n β t s - β) atTop
        (𝓝 ((1 - β) * (1 - ordinaryHypergeometric (1 : ℝ) (δ / (1 - β))
          (1 + δ / (1 - β)) (xi β s))))) := by
  have h1 := (tendsto_cloneMass_div hn hδ hδ0).inv₀ (inv_ne_zero hδ0.ne')
  rw [inv_inv] at h1
  have hlim : Tendsto (fun t => cloneGF n β t s - β) atTop (𝓝 (δ * limitGF β δ s)) := by
    refine (h1.mul (tendsto_cloneGF hn hδ hβ hs)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have := (hn.cloneMass_pos ht).ne'
    have := (hn.pos t ht).ne'
    field_simp
  refine ⟨hlim, fun hξ => ?_⟩
  rw [limitGF_eq_hypergeometric hβ hδ0 hs hξ] at hlim
  convert hlim using 2
  have : 1 - β ≠ 0 := by linarith
  field_simp

/-- **Harmonic clone size law for subexponential growth.** For a general growth function `n`
with growth exponent `lim_{t → ∞} log n_t / t = 0`, death rate `0 ≤ β < 1` and `k ≥ 1`,
`(a_t / n_t) P(Y_t = k) → 1 / k`, i.e. `P(Y_t = k) ∼ n_t / (a_t k)`, and for `|s| < 1`,
`(a_t / n_t) (E[s^{Y_t}] - β) → log (1 - ξ)` with `ξ = (β - s) / (1 - s)`, as `t → ∞`.

Source: M. D. Nicholson, T. Antal, Bull. Math. Biol. 78 (2016) 2243–2276, arXiv:1604.04936v2,
Corollary 1 (case `γ* = 0`). -/
theorem tendsto_clonePmf_of_zero (hn : IsGrowthFunction n)
    (hδ : Tendsto (fun t => log (n t) / t) atTop (𝓝 0)) (hβ0 : 0 ≤ β) (hβ : β < 1) :
    (∀ k : ℕ, 1 ≤ k →
      Tendsto (fun t => cloneMass n t / n t * clonePmf n β t k) atTop (𝓝 (1 / k))) ∧
      (|s| < 1 → Tendsto (fun t => cloneMass n t / n t * (cloneGF n β t s - β)) atTop
        (𝓝 (log (1 - xi β s)))) := by
  refine ⟨fun k hk => ?_, fun hs => ?_⟩
  · rw [← limitMass_zero hβ0 hβ hk]
    exact tendsto_clonePmf hn hδ hβ0 hβ hk
  · rw [← limitGF_zero hβ (abs_lt.1 hs).2]
    exact tendsto_cloneGF hn hδ hβ hs

end Domains.Biology.CancerGenomics.UniversalCloneSize
