/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Scaling the glucocorticoid receptor model

`WantedExt.Biology.GlucocorticoidReceptorWanted.Parameters` and
`WantedExt.Biology.GlucocorticoidReceptorWanted.ScaledParameters` describe the
dimensional and dimensionless constants, positive apart from nonnegative stress.
`WantedExt.Biology.GlucocorticoidReceptorWanted.IsDimensionalSolution` and
`WantedExt.Biology.GlucocorticoidReceptorWanted.IsScaledSolution` specify the
four equations and nonnegative concentrations on forward time, including zero.

A private helper, `scaled_deriv`, transfers derivatives under a nonzero time dilation
and a constant concentration scaling.

## Main results

`WantedExt.Biology.GlucocorticoidReceptorWanted.exists_scaledParameters` gives, for each
dimensional parameter set, one dimensionless parameter set, with the three stated
degradation ratios, that the scaled trajectories of every dimensional solution satisfy.

## References

S. Gupta, E. Aslakson, B. M. Gurbaxani and S. D. Vernon,
"Inclusion of the glucocorticoid receptor in a hypothalamic pituitary adrenal axis
model reveals bistability", Theoretical Biology and Medical Modelling 4 (2007),
8, Model, Eqs. (5)–(8), quasi-equilibrium assumptions, scaled variables and
Eqs. (9)–(12), https://doi.org/10.1186/1742-4682-4-8.
-/

@[expose] public section

namespace WantedExt.Biology.GlucocorticoidReceptorWanted

/-- Positive dimensional constants of the receptor model: production `K_c`, `K_a`,
`K_o`, `K_r`, `K_cr`; degradation `K_cd`, `K_ad`, `K_od`, `K_rd`; inhibition
`K_i1`, `K_i2`; dimer affinity `K`; and a nonnegative external stress `F`. -/
structure Parameters where
  K_c : ℝ
  K_a : ℝ
  K_o : ℝ
  K_r : ℝ
  K_cr : ℝ
  K_cd : ℝ
  K_ad : ℝ
  K_od : ℝ
  K_rd : ℝ
  K_i1 : ℝ
  K_i2 : ℝ
  K : ℝ
  F : ℝ
  production_pos : 0 < K_c ∧ 0 < K_a ∧ 0 < K_o ∧ 0 < K_r ∧ 0 < K_cr
  degradation_pos : 0 < K_cd ∧ 0 < K_ad ∧ 0 < K_od ∧ 0 < K_rd
  inhibition_pos : 0 < K_i1 ∧ 0 < K_i2
  affinity_pos : 0 < K
  stress_nonneg : 0 ≤ F

/-- Dimensionless constants, with nonnegative stress and positive rate,
inhibition, affinity and basal-production constants. -/
structure ScaledParameters where
  f : ℝ
  k_i1 : ℝ
  k_i2 : ℝ
  k : ℝ
  k_cr : ℝ
  k_cd : ℝ
  k_ad : ℝ
  k_rd : ℝ
  stress_nonneg : 0 ≤ f
  inhibition_pos : 0 < k_i1 ∧ 0 < k_i2
  affinity_pos : 0 < k
  basal_pos : 0 < k_cr
  degradation_pos : 0 < k_cd ∧ 0 < k_ad ∧ 0 < k_rd

/-- The dimensional HPA axis model with pituitary glucocorticoid receptor, on
forward time: for every `T ≥ 0` the concentrations `C`, `A`, `O`, `R` of CRH,
ACTH, cortisol and pituitary glucocorticoid receptor are nonnegative (initial data
at `T = 0` included) and have derivatives
`C' = (K_c + F) / (1 + O / K_i1) - K_cd * C`,
`A' = K_a * C / (1 + O * R / K_i2) - K_ad * A`,
`R' = K_r * (O * R) ^ 2 / (K + (O * R) ^ 2) + K_cr - K_rd * R` and
`O' = K_o * A - K_od * O`, with the constants of `p`.

Source: S. Gupta, E. Aslakson, B. M. Gurbaxani and S. D. Vernon, Theoretical
Biology and Medical Modelling 4 (2007), 8, Eqs. (5)–(8). -/
structure IsDimensionalSolution (p : Parameters) (C A O R : ℝ → ℝ) : Prop where
  nonneg : ∀ T : ℝ, 0 ≤ T → 0 ≤ C T ∧ 0 ≤ A T ∧ 0 ≤ O T ∧ 0 ≤ R T
  crh : ∀ T : ℝ, 0 ≤ T →
    HasDerivAt C ((p.K_c + p.F) / (1 + O T / p.K_i1) - p.K_cd * C T) T
  acth : ∀ T : ℝ, 0 ≤ T →
    HasDerivAt A (p.K_a * C T / (1 + O T * R T / p.K_i2) - p.K_ad * A T) T
  receptor : ∀ T : ℝ, 0 ≤ T →
    HasDerivAt R
      (p.K_r * (O T * R T) ^ 2 / (p.K + (O T * R T) ^ 2) +
        p.K_cr - p.K_rd * R T) T
  cortisol : ∀ T : ℝ, 0 ≤ T → HasDerivAt O (p.K_o * A T - p.K_od * O T) T

/-- The dimensionless form of the receptor model, on forward time: for every
`t ≥ 0` the scaled concentrations `c`, `a`, `o`, `r` of CRH, ACTH, cortisol and
pituitary glucocorticoid receptor are nonnegative (initial data at `t = 0`
included) and have derivatives
`c' = (1 + f) / (1 + o / k_i1) - k_cd * c`,
`a' = c / (1 + o * r / k_i2) - k_ad * a`,
`r' = (o * r) ^ 2 / (k + (o * r) ^ 2) + k_cr - k_rd * r` and `o' = a - o`,
with the constants of `q`.

Source: S. Gupta, E. Aslakson, B. M. Gurbaxani and S. D. Vernon, Theoretical
Biology and Medical Modelling 4 (2007), 8, scaled equations (9)–(12). -/
structure IsScaledSolution (q : ScaledParameters) (c a o r : ℝ → ℝ) : Prop where
  nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ c t ∧ 0 ≤ a t ∧ 0 ≤ o t ∧ 0 ≤ r t
  crh : ∀ t : ℝ, 0 ≤ t →
    HasDerivAt c ((1 + q.f) / (1 + o t / q.k_i1) - q.k_cd * c t) t
  acth : ∀ t : ℝ, 0 ≤ t →
    HasDerivAt a (c t / (1 + o t * r t / q.k_i2) - q.k_ad * a t) t
  receptor : ∀ t : ℝ, 0 ≤ t →
    HasDerivAt r
      ((o t * r t) ^ 2 / (q.k + (o t * r t) ^ 2) + q.k_cr - q.k_rd * r t) t
  cortisol : ∀ t : ℝ, 0 ≤ t → HasDerivAt o (a t - o t) t

private theorem scaled_deriv (F f : ℝ → ℝ) (s b d t v : ℝ) (hd : d ≠ 0)
    (hF : HasDerivAt F v (t / d))
    (hf : ∀ T : ℝ, f (d * T) = s * F T / b) :
    HasDerivAt f (s * v / b / d) t := by
  have heq : f = fun x => s * F (x / d) / b := by
    funext x
    simpa only [mul_div_cancel₀ _ hd] using hf (x / d)
  rw [heq]
  simpa only [Function.comp_def, div_eq_mul_inv, mul_one, one_mul, id_eq, mul_assoc] using
    ((hF.const_mul s).div_const b).comp t ((hasDerivAt_id t).div_const d)

/-- The four-variable hypothalamic–pituitary–adrenal receptor model admits the
source's dimensionless form under `t = K_od * T` and the displayed concentration
scalings. For every admissible dimensional parameter set, one dimensionless
parameter set works for every solution and its scaled trajectories. The three
degradation constants are the stated ratios; the source leaves the expressions
for `f`, `k_i1`, `k_i2`, `k`, and `k_cr` unspecified, so they are existential here.

Fast cortisol–receptor binding and receptor dimerization are assumed to be in
quasi-equilibrium: their effect is represented by `O * R`, its inhibition of ACTH
production, and the saturating squared-product receptor-synthesis term. No
separate binding-state equations are imposed. Nonnegative initial data are
included by taking time zero in the solution predicates.

Source: S. Gupta, E. Aslakson, B. M. Gurbaxani and S. D. Vernon,
"Inclusion of the glucocorticoid receptor in a hypothalamic pituitary adrenal axis
model reveals bistability", Theoretical Biology and Medical Modelling 4 (2007),
8, Model, Eqs. (5)–(8), quasi-equilibrium assumptions, scaled variables and
Eqs. (9)–(12), https://doi.org/10.1186/1742-4682-4-8. -/
public theorem exists_scaledParameters (p : Parameters) :
    ∃ q : ScaledParameters,
      q.k_cd = p.K_cd / p.K_od ∧
      q.k_ad = p.K_ad / p.K_od ∧
      q.k_rd = p.K_rd / p.K_od ∧
      ∀ C A O R c a o r : ℝ → ℝ,
        (hsolution : IsDimensionalSolution p C A O R) →
        (hscale : ∀ T : ℝ,
          c (p.K_od * T) = p.K_od * C T / p.K_c ∧
          a (p.K_od * T) = p.K_od ^ 2 * A T / (p.K_c * p.K_a) ∧
          o (p.K_od * T) = p.K_od ^ 3 * O T / (p.K_c * p.K_a * p.K_o) ∧
          r (p.K_od * T) = p.K_od * R T / p.K_r) →
        IsScaledSolution q c a o r
    := by
  rcases p.production_pos with ⟨hc, ha, ho, hr, hcr⟩
  rcases p.degradation_pos with ⟨hcd, had, hd, hrd⟩
  rcases p.inhibition_pos with ⟨hi1, hi2⟩
  let q : ScaledParameters := {
    f := p.F / p.K_c
    k_i1 := p.K_od ^ 3 * p.K_i1 / (p.K_c * p.K_a * p.K_o)
    k_i2 := p.K_od ^ 4 * p.K_i2 / (p.K_c * p.K_a * p.K_o * p.K_r)
    k := p.K_od ^ 8 * p.K / (p.K_c * p.K_a * p.K_o * p.K_r) ^ 2
    k_cr := p.K_cr / p.K_r
    k_cd := p.K_cd / p.K_od
    k_ad := p.K_ad / p.K_od
    k_rd := p.K_rd / p.K_od
    stress_nonneg := div_nonneg p.stress_nonneg hc.le
    inhibition_pos := ⟨by positivity, by positivity⟩
    affinity_pos := by have := p.affinity_pos; positivity
    basal_pos := div_pos hcr hr
    degradation_pos := ⟨div_pos hcd hd, div_pos had hd, div_pos hrd hd⟩ }
  refine ⟨q, rfl, rfl, rfl, ?_⟩
  intro C A O R c a o r hsolution hscale
  have hscaled : ∀ t : ℝ,
      c t = p.K_od * C (t / p.K_od) / p.K_c ∧
      a t = p.K_od ^ 2 * A (t / p.K_od) / (p.K_c * p.K_a) ∧
      o t = p.K_od ^ 3 * O (t / p.K_od) / (p.K_c * p.K_a * p.K_o) ∧
      r t = p.K_od * R (t / p.K_od) / p.K_r := by
    intro t
    simpa only [mul_div_cancel₀ _ hd.ne'] using hscale (t / p.K_od)
  have hinhib : ∀ t : ℝ,
      o t / q.k_i1 = O (t / p.K_od) / p.K_i1 ∧
      o t * r t / q.k_i2 = O (t / p.K_od) * R (t / p.K_od) / p.K_i2 := by
    intro t
    rw [(hscaled t).2.2.1, (hscaled t).2.2.2]
    dsimp [q]
    constructor <;> field_simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have hT := div_nonneg ht hd.le
    rcases hsolution.nonneg (t / p.K_od) hT with ⟨hC, hA, hO, hR⟩
    rw [(hscaled t).1, (hscaled t).2.1, (hscaled t).2.2.1, (hscaled t).2.2.2]
    exact ⟨by positivity, by positivity, by positivity, by positivity⟩
  · intro t ht
    have hT := div_nonneg ht hd.le
    have hden : 0 < 1 + O (t / p.K_od) / p.K_i1 := by
      have := (hsolution.nonneg (t / p.K_od) hT).2.2.1
      positivity
    apply (scaled_deriv C c p.K_od p.K_c p.K_od t _ hd.ne'
      (hsolution.crh _ hT) (fun T => (hscale T).1)).congr_deriv
    rw [(hinhib t).1, (hscaled t).1]
    dsimp [q]
    field_simp [hc.ne', hd.ne', hi1.ne', hden.ne']
  · intro t ht
    have hT := div_nonneg ht hd.le
    have hden : 0 < 1 + O (t / p.K_od) * R (t / p.K_od) / p.K_i2 := by
      have := (hsolution.nonneg (t / p.K_od) hT).2.2.1
      have := (hsolution.nonneg (t / p.K_od) hT).2.2.2
      positivity
    apply (scaled_deriv A a (p.K_od ^ 2) (p.K_c * p.K_a) p.K_od t _ hd.ne'
      (hsolution.acth _ hT) (fun T => (hscale T).2.1)).congr_deriv
    rw [(hinhib t).2, (hscaled t).1, (hscaled t).2.1]
    dsimp [q]
    field_simp [hc.ne', ha.ne', hd.ne', hi2.ne', hden.ne']
  · intro t ht
    have hT := div_nonneg ht hd.le
    have hden : 0 < p.K + (O (t / p.K_od) * R (t / p.K_od)) ^ 2 := by
      have := p.affinity_pos
      positivity
    apply (scaled_deriv R r p.K_od p.K_r p.K_od t _ hd.ne'
      (hsolution.receptor _ hT) (fun T => (hscale T).2.2.2)).congr_deriv
    rw [(hscaled t).2.2.1, (hscaled t).2.2.2]
    dsimp [q]
    field_simp [hc.ne', ha.ne', ho.ne', hr.ne', hd.ne', hden.ne']
  · intro t ht
    have hT := div_nonneg ht hd.le
    apply (scaled_deriv O o (p.K_od ^ 3) (p.K_c * p.K_a * p.K_o) p.K_od t _ hd.ne'
      (hsolution.cortisol _ hT) (fun T => (hscale T).2.2.1)).congr_deriv
    rw [(hscaled t).2.1, (hscaled t).2.2.1]
    field_simp [hc.ne', ha.ne', ho.ne', hd.ne']

end WantedExt.Biology.GlucocorticoidReceptorWanted
