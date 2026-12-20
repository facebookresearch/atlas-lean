/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Real.Sqrt

/-!
# Electron self-exchange diffusion in a redox-active framework film

In the Fickian model, `k_e > 0` is the second-order self-exchange rate constant, `C₀ > 0` is the
**total** concentration of redox-active sites, and `d > 0` is the average hopping distance. The
applied potential drops in the double layer; counterion infiltration leaves no bulk electric field.
Interactions between sites and between sites and counterions are neglected, so the concentration
gradient of the charged species alone drives net charge transport.

The model assigns these parameters the intrinsic coefficient `D_e = (k_e / 6) * C₀ * d²`.
This is a constitutive formula, not a derivation from a stochastic process. It need not equal an
apparent coefficient inferred from a transient experiment: pores can impede counterion motion.
The definition extends the polynomial to all real inputs. Identities outside the positive regime
are algebraic statements, not predictions for films with nonphysical parameters.

## Reference

- J. Li and S. Ott, *The Molecular Nature of Redox-Conductive Metal–Organic Frameworks*,
  *Accounts of Chemical Research* **57** (2024), 2836, “Transient Charge Transport Models and
  Their Limitations”, unnumbered display for the electron diffusion coefficient.
  <https://doi.org/10.1021/acs.accounts.4c00430>
-/

@[expose] public section

namespace Domains.Chemistry.Kinetics.ElectronSelfExchangeDiffusion

/-- The intrinsic electron diffusion coefficient of a Fickian redox-hopping film is
`D_e = (k_e / 6) C₀ d²`. The model assumes positive self-exchange rate `k_e`, total site
concentration `C₀`, and mean hopping distance `d`.
The potential drop is confined to the double layer, counterion infiltration removes the bulk
field, and negligible site–site and site–counterion interactions leave only the concentration
gradient to drive charge transport. The polynomial is defined for all real triples; outside this
regime it is only an algebraic extension.

Source: J. Li and S. Ott, *The Molecular Nature of Redox-Conductive Metal–Organic Frameworks*,
“Transient Charge Transport Models and Their Limitations”,
<https://doi.org/10.1021/acs.accounts.4c00430>. -/
noncomputable def electronDiffusionCoeff (k_e C₀ d : ℝ) : ℝ := (k_e / 6) * C₀ * d ^ 2

/-- In the physical regime `k_e > 0`, `C₀ > 0`, `d > 0`, the intrinsic coefficient is positive.
Unrestricted real inputs need not give a positive value. -/
theorem electronDiffusionCoeff_pos {k_e C₀ d : ℝ} (hk : 0 < k_e) (hC : 0 < C₀) (hd : 0 < d) :
    0 < electronDiffusionCoeff k_e C₀ d :=
  mul_pos (mul_pos (div_pos hk (by norm_num)) hC) (sq_pos_of_pos hd)

/-- Fix positive `C₀` and `d`. The coefficient increases strictly with the self-exchange rate
throughout the physical regime and, by linearity, even across all real rates. -/
theorem electronDiffusionCoeff_strictMono_rate {C₀ d : ℝ} (hC : 0 < C₀) (hd : 0 < d) :
    StrictMono (fun k_e ↦ electronDiffusionCoeff k_e C₀ d) := by
  intro x y hxy
  have h : x / 6 < y / 6 := div_lt_div_of_pos_right hxy (by norm_num)
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h hC) (sq_pos_of_pos hd)

/-- Fix positive `k_e` and `d`. The coefficient increases strictly with total site concentration,
not only at positive physical concentrations but on the entire real extension. -/
theorem electronDiffusionCoeff_strictMono_concentration {k_e d : ℝ} (hk : 0 < k_e) (hd : 0 < d) :
    StrictMono (fun C₀ ↦ electronDiffusionCoeff k_e C₀ d) := by
  intro x y hxy
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hxy (div_pos hk (by norm_num)))
    (sq_pos_of_pos hd)

/-- Fix positive `k_e` and `C₀`. The coefficient increases strictly with hopping distance on the
nonnegative half-line, including the endpoint `d = 0` beyond the positive physical regime.
It is not strictly increasing on the whole real line because it depends on `d²`. -/
theorem electronDiffusionCoeff_strictMonoOn_distance {k_e C₀ : ℝ} (hk : 0 < k_e) (hC : 0 < C₀) :
    StrictMonoOn (electronDiffusionCoeff k_e C₀) (Set.Ici 0) := by
  intro x hx y _ hxy
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx two_ne_zero)
    (mul_pos (div_pos hk (by norm_num)) hC)

/-- Factoring out the hop frequency `k_e * C₀` gives `D_e = (k_e C₀) d² / 6`
for all real `k_e`, `C₀`, `d`.
For positive parameters in the Fickian film, `1/6 = 1/(2·3)` is the isotropic three-dimensional
random-walk interpretation; the identity does not derive the model from a random walk. -/
theorem electronDiffusionCoeff_eq_hopRate_mul_sq_div_six (k_e C₀ d : ℝ) :
    electronDiffusionCoeff k_e C₀ d = (k_e * C₀) * d ^ 2 / 6 := by
  unfold electronDiffusionCoeff
  ring

/-- Scaling the rate, concentration and distance by `a`, `b` and `c` multiplies the coefficient
by `a * b * c²`. This identity has no sign hypotheses; positive parameters and positive scale
factors keep both triples in the physical regime. -/
theorem electronDiffusionCoeff_scale (k_e C₀ d a b c : ℝ) :
    electronDiffusionCoeff (a * k_e) (b * C₀) (c * d) =
      a * b * c ^ 2 * electronDiffusionCoeff k_e C₀ d := by
  unfold electronDiffusionCoeff
  ring

/-- At fixed `C₀` and `d`, scaling `k_e` by `a` scales the coefficient by `a` for all real inputs.
For positive `k_e`, `C₀`, `d`, a positive `a` preserves the physical regime. -/
theorem electronDiffusionCoeff_scale_rate (k_e C₀ d a : ℝ) :
    electronDiffusionCoeff (a * k_e) C₀ d = a * electronDiffusionCoeff k_e C₀ d := by
  simpa using electronDiffusionCoeff_scale k_e C₀ d a 1 1

/-- At fixed `k_e` and `d`, scaling `C₀` by `b` scales the coefficient by `b` for all real inputs.
For positive `k_e`, `C₀`, `d`, a positive `b` preserves the physical regime. -/
theorem electronDiffusionCoeff_scale_concentration (k_e C₀ d b : ℝ) :
    electronDiffusionCoeff k_e (b * C₀) d = b * electronDiffusionCoeff k_e C₀ d := by
  simpa using electronDiffusionCoeff_scale k_e C₀ d 1 b 1

/-- At fixed `k_e` and `C₀`, scaling `d` by `c` scales the coefficient by `c²` for all real inputs.
For positive `k_e`, `C₀`, `d`, a positive `c` preserves the physical regime. -/
theorem electronDiffusionCoeff_scale_distance (k_e C₀ d c : ℝ) :
    electronDiffusionCoeff k_e C₀ (c * d) = c ^ 2 * electronDiffusionCoeff k_e C₀ d := by
  simpa using electronDiffusionCoeff_scale k_e C₀ d 1 1 c

/-- Doubling `d` at fixed `k_e` and `C₀` quadruples the coefficient. This holds for positive
physical parameters and for the polynomial at every real triple, with no sign hypotheses. -/
theorem electronDiffusionCoeff_double_distance (k_e C₀ d : ℝ) :
    electronDiffusionCoeff k_e C₀ (2 * d) = 4 * electronDiffusionCoeff k_e C₀ d := by
  simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using
    electronDiffusionCoeff_scale_distance k_e C₀ d 2

/-- If `D_e` is the model coefficient, `C₀ ≠ 0` and `d ≠ 0`, the rate is `6 D_e / (C₀ d²)`.
The inversion applies to the positive physical regime but needs no sign condition on the rate,
concentration or distance in the real extension. -/
theorem rate_eq_of_electronDiffusionCoeff {D_e k_e C₀ d : ℝ}
    (hD : D_e = electronDiffusionCoeff k_e C₀ d) (hC : C₀ ≠ 0) (hd : d ≠ 0) :
    k_e = 6 * D_e / (C₀ * d ^ 2) := by
  apply (eq_div_iff (mul_ne_zero hC (pow_ne_zero 2 hd))).2
  rw [hD, electronDiffusionCoeff]
  ring

/-- If `D_e` is the model coefficient, `k_e ≠ 0` and `d ≠ 0`, then `C₀ = 6 D_e / (k_e d²)`.
The inversion applies to the positive physical regime but needs no sign condition on the rate,
concentration or distance in the real extension. -/
theorem concentration_eq_of_electronDiffusionCoeff {D_e k_e C₀ d : ℝ}
    (hD : D_e = electronDiffusionCoeff k_e C₀ d) (hk : k_e ≠ 0) (hd : d ≠ 0) :
    C₀ = 6 * D_e / (k_e * d ^ 2) := by
  apply (eq_div_iff (mul_ne_zero hk (pow_ne_zero 2 hd))).2
  rw [hD, electronDiffusionCoeff]
  ring

/-- If `D_e` is the model coefficient with `k_e > 0`, `C₀ > 0` and `d ≥ 0`, the hopping distance
is the principal square root `d = √(6 D_e / (k_e C₀))`. This includes the physical regime and its
zero-distance boundary; without the sign restriction the polynomial cannot distinguish `d` from
`-d`. -/
theorem distance_eq_of_electronDiffusionCoeff {D_e k_e C₀ d : ℝ}
    (hD : D_e = electronDiffusionCoeff k_e C₀ d) (hk : 0 < k_e) (hC : 0 < C₀) (hd : 0 ≤ d) :
    d = Real.sqrt (6 * D_e / (k_e * C₀)) := by
  have hs : 6 * D_e / (k_e * C₀) = d ^ 2 := by
    apply (div_eq_iff (mul_ne_zero hk.ne' hC.ne')).2
    rw [hD, electronDiffusionCoeff]
    ring
  rw [hs, Real.sqrt_sq hd]

end Domains.Chemistry.Kinetics.ElectronSelfExchangeDiffusion
