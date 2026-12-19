/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Orthotropic active strain with sheetlet thickening

In the active-strain approach to cardiac mechanics, the deformation gradient splits as
$\mathbf F = \mathbf F_E \mathbf F_A$. Rossi, Lassila, Ruiz-Baier, Sequeira and Quarteroni take the
active part orthotropic in the fibre, sheetlet and sheetlet-normal directions $\mathbf f_0$,
$\mathbf s_0$, $\mathbf n_0$, with coefficients driven by the cellular shortening $\xi_f$ and a
constant $\kappa$. `ActiveStrain.orthotropic` defines these coefficients and the active part for
all data, and `orthotropicActiveStrain` gives them, with their defining equations, for orthonormal
directions, $\kappa > 0$ and $(1 + \xi_f)(1 + \kappa \xi_f) > 0$.

## Implementation notes

* `orthotropicActiveStrain` is `ActiveStrain.orthotropic`, so its defining equations hold by
  unfolding. It keeps the orthonormality of the directions, the sign of $\kappa$ and the positivity
  of $(1 + \xi_f)(1 + \kappa \xi_f)$ as part of its statement without using them.

## References

* [S. Rossi, T. Lassila, R. Ruiz-Baier, A. Sequeira and A. Quarteroni, *Thermodynamically
  consistent orthotropic activation model capturing ventricular systolic wall thickening in cardiac
  electromechanics* (Sections 2.2–2.3, equations (7) and (9),
  pp. 131–133)][rossi2014thermodynamically].
-/

@[expose] public section

namespace WantedExt.Biology.OrthotropicActiveStrainWanted

open Matrix

@[nolint docBlame]
structure ActiveStrain where
  γf : ℝ
  γs : ℝ
  γn : ℝ
  FA : Matrix (Fin 3) (Fin 3) ℝ

attribute [nolint docBlame] ActiveStrain.γf ActiveStrain.γs ActiveStrain.γn ActiveStrain.FA

/-- **Orthotropic active strain with sheetlet thickening, for any data.** For vectors
$\mathbf f_0, \mathbf s_0, \mathbf n_0 \in \mathbb R^3$ and real numbers $\xi_f$ and $\kappa$, the
active strain has the coefficients $\gamma_f = \xi_f$, $\gamma_n = \kappa \, \xi_f$ and
$\gamma_s = \frac{1}{(1 + \gamma_f)(1 + \gamma_n)} - 1$, where a quotient by $0$ is $0$, and the
active deformation gradient
$$\mathbf F_A = \mathbf I + \gamma_f \, \mathbf f_0 \otimes \mathbf f_0
  + \gamma_s \, \mathbf s_0 \otimes \mathbf s_0 + \gamma_n \, \mathbf n_0 \otimes \mathbf n_0 .$$
It is defined for all such vectors and numbers.

Source: introduced here, for the activation of [S. Rossi, T. Lassila, R. Ruiz-Baier, A. Sequeira
and A. Quarteroni, *Thermodynamically consistent orthotropic activation model capturing
ventricular systolic wall thickening in cardiac electromechanics* (Section 2.2, equation (7),
p. 132, and Section 2.3, equation (9), p. 133)][rossi2014thermodynamically], stated there for
the material fibre, sheetlet and sheetlet-normal frame (orthonormal, as its volume-conservation
step requires) and $\kappa > 0$. -/
noncomputable def ActiveStrain.orthotropic (f0 s0 n0 : Fin 3 → ℝ) (ξf κ : ℝ) : ActiveStrain where
  γf := ξf
  γs := 1 / ((1 + ξf) * (1 + κ * ξf)) - 1
  γn := κ * ξf
  FA := 1 + ξf • vecMulVec f0 f0 + (1 / ((1 + ξf) * (1 + κ * ξf)) - 1) • vecMulVec s0 s0 +
    (κ * ξf) • vecMulVec n0 n0

-- The three hypotheses describe the setting and are not used: the active strain is
-- `ActiveStrain.orthotropic`, which is defined for all data.
set_option linter.unusedVariables false in
/-- **Orthotropic active strain with sheetlet thickening.** In the active-strain split
`F = FE * FA`, the active part for cardiac tissue with orthonormal material fibre, sheetlet
and sheetlet-normal vectors `f0`, `s0`, `n0` is
`FA = 1 + γf • vecMulVec f0 f0 + γs • vecMulVec s0 s0 + γn • vecMulVec n0 n0`,
with `γf = ξf`, `γn = κ * ξf` and `γs = 1 / ((1 + γf) * (1 + γn)) - 1`,
for cellular shortening `ξf` and coupling constant `κ > 0` with
`0 < (1 + ξf) * (1 + κ * ξf)`. On this page `f0`, `s0`, `n0` are orthonormal and
`(1 + γf) * (1 + γn) > 0`.

Source: S. Rossi, T. Lassila, R. Ruiz-Baier, A. Sequeira and A. Quarteroni,
"Thermodynamically consistent orthotropic activation model capturing ventricular systolic wall
thickening in cardiac electromechanics", European Journal of Mechanics A/Solids 48 (2014),
129–142, https://doi.org/10.1016/j.euromechsol.2013.10.009, pp. 131–133, Sections 2.2–2.3,
equation (9). -/
@[nolint unusedArguments]
noncomputable def orthotropicActiveStrain (f0 s0 n0 : Fin 3 → ℝ)
    (horth : dotProduct f0 f0 = 1 ∧ dotProduct s0 s0 = 1 ∧ dotProduct n0 n0 = 1 ∧
      dotProduct f0 s0 = 0 ∧ dotProduct f0 n0 = 0 ∧ dotProduct s0 n0 = 0)
    (ξf κ : ℝ) (hκ : 0 < κ) (hpos : 0 < (1 + ξf) * (1 + κ * ξf)) :
    { result : ActiveStrain //
      result.γf = ξf ∧
      result.γn = κ * ξf ∧
      result.γs = 1 / ((1 + result.γf) * (1 + result.γn)) - 1 ∧
      result.FA = 1 + result.γf • vecMulVec f0 f0 +
        result.γs • vecMulVec s0 s0 + result.γn • vecMulVec n0 n0 } :=
  ⟨ActiveStrain.orthotropic f0 s0 n0 ξf κ, rfl, rfl, rfl, rfl⟩

end WantedExt.Biology.OrthotropicActiveStrainWanted
