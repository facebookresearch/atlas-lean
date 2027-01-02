/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.PlanarStability
public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import MathlibExt.Analysis.ODE.LinearizedStabilityExistence
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases

/-!
# Transcritical and Hopf thresholds in a predator–prey model with inducible defence

Prey `u` grow logistically and predators `v` eat them through a Holling type II response whose
attack rate is lowered by an inducible defence, the factor `1 - ω v / (φ + v)` with `0 ≤ ω < 1`.
With the half-saturation constant `m` as the bifurcation parameter, this module differentiates the
vector field and proves the transcritical threshold at the prey-only equilibrium `(1, 0)`: the
predator's invasion rate `ξ / (m + 1) - δ` changes sign transversally at `m = ξ / δ - 1`, the
prey-only equilibrium is locally exponentially stable above the threshold and has an unstable
direction below it, where a coexistence equilibrium exists. The Hopf bifurcation at the
coexistence equilibrium and the invariance and boundedness of the positive quadrant are not
proved here.

## Conventions

- The parameters `ω`, `φ`, `ξ`, `δ` form a `Params`; the half-saturation constant `m` is a
  separate argument, the bifurcation parameter. States are `x : Fin 2 → ℝ` with `x 0 = u` and
  `x 1 = v`.
- Division by zero is zero, as in Mathlib; the theorems assume the denominators they need are
  nonzero.
- Local exponential stability is `MathlibExt.Analysis.ODE.IsLocallyExponentiallyStable`, and
  spectra of `2 × 2` matrices are read through `MathlibExt.Biology.Dynamics.PlanarStability`.

## References

* [S. Saha, S. Pal and R. Melnik, *The Role of Inducible Defence in Ecological Models: Effects of
  Nonlocal Intraspecific Competition*][saha2026role] (not read; unverified).
-/

public section

open Matrix Filter Topology
open MathlibExt.Biology.Dynamics.PlanarStability MathlibExt.Analysis.ODE

namespace Domains.Biology.PopulationDynamics.InducibleDefence

/-- **Parameters of the predator–prey model with inducible defence.** The parameters are the
maximal defence strength $\omega$, the half-saturation constant $\phi$ of the defence, the
conversion rate $\xi$ of eaten prey into predators and the predator death rate $\delta$; the model
takes $0 \le \omega < 1$ and $\phi, \xi, \delta > 0$ (see the admissibility condition). Keeping the
half-saturation constant $m$ of the functional response out of the parameters, as the bifurcation
parameter, is introduced here.

Source: as defined on the repository page
[Transcritical and Hopf thresholds in a predator–prey model with inducible defence](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/deterministic-population-and-community-models/predator-prey-with-generalized-holling-response-and-mutual-interference/inducible-prey-defence-in-predator-prey-models/transcritical-and-hopf-thresholds-in-a-predator-prey-model-with-inducible-defence.md),
which credits [S. Saha, S. Pal and R. Melnik, *The Role of Inducible Defence in Ecological Models:
Effects of Nonlocal Intraspecific Competition* (Section 2 (system (eq:det1), Theorems 2.1–2.2),
Sections 3–5)][saha2026role] (not read; unverified). -/
structure Params where
  /-- The maximal defence strength $\omega$. -/
  defence : ℝ
  /-- The half-saturation constant $\phi$ of the defence. -/
  defenceSat : ℝ
  /-- The conversion rate $\xi$ of eaten prey into predators. -/
  conversion : ℝ
  /-- The death rate $\delta$ of the predators. -/
  death : ℝ

/-- **Admissible parameters.** Parameters $\omega$, $\phi$, $\xi$, $\delta$ of the predator–prey
model with inducible defence, with $\omega$ the maximal defence strength, $\phi$ the
half-saturation constant of the defence, $\xi$ the conversion rate and $\delta$ the predator death
rate, are admissible when $0 \le \omega < 1$ and $\phi > 0$, $\xi > 0$, $\delta > 0$.

Source: as defined on the repository page
[Transcritical and Hopf thresholds in a predator–prey model with inducible defence](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/deterministic-population-and-community-models/predator-prey-with-generalized-holling-response-and-mutual-interference/inducible-prey-defence-in-predator-prey-models/transcritical-and-hopf-thresholds-in-a-predator-prey-model-with-inducible-defence.md),
which credits [S. Saha, S. Pal and R. Melnik, *The Role of Inducible Defence in Ecological Models:
Effects of Nonlocal Intraspecific Competition* (Section 2 (system (eq:det1), Theorems 2.1–2.2),
Sections 3–5)][saha2026role] (not read; unverified). -/
def Params.Admissible (P : Params) : Prop :=
  0 ≤ P.defence ∧ P.defence < 1 ∧ 0 < P.defenceSat ∧ 0 < P.conversion ∧ 0 < P.death

variable (P : Params)

-- Unfolds the unexposed definition, for the tests.
private theorem Params.admissible_iff : P.Admissible ↔
    0 ≤ P.defence ∧ P.defence < 1 ∧ 0 < P.defenceSat ∧ 0 < P.conversion ∧ 0 < P.death := by
  rw [Params.Admissible]

/-- **Defence factor.** For a maximal defence strength $\omega$ and a half-saturation constant
$\phi$ of the defence, the factor $1 - \omega v / (\phi + v)$ by which a predator density $v$
lowers the attack rate of the predators. Reading a quotient with zero denominator as $0$ is
introduced here.

Source: as defined on the repository page
[Transcritical and Hopf thresholds in a predator–prey model with inducible defence](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/deterministic-population-and-community-models/predator-prey-with-generalized-holling-response-and-mutual-interference/inducible-prey-defence-in-predator-prey-models/transcritical-and-hopf-thresholds-in-a-predator-prey-model-with-inducible-defence.md),
which credits [S. Saha, S. Pal and R. Melnik, *The Role of Inducible Defence in Ecological Models:
Effects of Nonlocal Intraspecific Competition* (Section 2 (system (eq:det1), Theorems 2.1–2.2),
Sections 3–5)][saha2026role] (not read; unverified). -/
noncomputable def defenceFactor (v : ℝ) : ℝ := 1 - P.defence * v / (P.defenceSat + v)

/-- **Vector field of the predator–prey model with inducible defence.** For parameters $\omega$,
$\phi$, $\xi$, $\delta$ (maximal defence strength, half-saturation constant of the defence,
conversion rate, predator death rate), a half-saturation constant $m$ of the functional response
and a state $(u, v)$ of prey and predator densities, write $a = 1 - \omega v / (\phi + v)$ for the
defence factor. The vector field is

$$\bigl(u \bigl[(1 - u) - a v / (m + a u)\bigr],\;
v \bigl[\xi a u / (m + a u) - \delta\bigr]\bigr).$$

Reading a quotient with zero denominator as $0$ is introduced here.

Source: as defined on the repository page
[Transcritical and Hopf thresholds in a predator–prey model with inducible defence](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/deterministic-population-and-community-models/predator-prey-with-generalized-holling-response-and-mutual-interference/inducible-prey-defence-in-predator-prey-models/transcritical-and-hopf-thresholds-in-a-predator-prey-model-with-inducible-defence.md),
which credits [S. Saha, S. Pal and R. Melnik, *The Role of Inducible Defence in Ecological Models:
Effects of Nonlocal Intraspecific Competition* (Section 2 (system (eq:det1), Theorems 2.1–2.2),
Sections 3–5)][saha2026role] (not read; unverified). -/
noncomputable def field (m : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 0 * ((1 - x 0) - defenceFactor P (x 1) * x 1 / (m + defenceFactor P (x 1) * x 0)),
    x 1 * (P.conversion * defenceFactor P (x 1) * x 0 / (m + defenceFactor P (x 1) * x 0) -
      P.death)]

/-- **Jacobian matrix of the predator–prey model with inducible defence.** For parameters
$\omega$, $\phi$, $\xi$, $\delta$ (maximal defence strength, half-saturation constant of the
defence, conversion rate, predator death rate), a half-saturation constant $m$ and a state
$(u, v)$, write $a = 1 - \omega v / (\phi + v)$ for the defence factor,
$a' = -\omega \phi / (\phi + v)^2$ and $D = m + a u$. The matrix is

$$\begin{pmatrix} 1 - 2u - v a m / D^2 & -u (a D + v a' m) / D^2 \\
\xi v a m / D^2 & \xi u (a D + v a' m) / D^2 - \delta \end{pmatrix}.$$

Reading a quotient with zero denominator as $0$ is introduced here.

Source: as defined on the repository page
[Transcritical and Hopf thresholds in a predator–prey model with inducible defence](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/deterministic-population-and-community-models/predator-prey-with-generalized-holling-response-and-mutual-interference/inducible-prey-defence-in-predator-prey-models/transcritical-and-hopf-thresholds-in-a-predator-prey-model-with-inducible-defence.md),
which credits [S. Saha, S. Pal and R. Melnik, *The Role of Inducible Defence in Ecological Models:
Effects of Nonlocal Intraspecific Competition* (Section 2 (system (eq:det1), Theorems 2.1–2.2),
Sections 3–5)][saha2026role] (not read; unverified). -/
noncomputable def jacobian (m : ℝ) (x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let a := defenceFactor P (x 1)
  let a' := -(P.defence * P.defenceSat / (P.defenceSat + x 1) ^ 2)
  let D := m + a * x 0
  !![1 - 2 * x 0 - x 1 * a * m / D ^ 2, -(x 0 * (a * D + x 1 * a' * m) / D ^ 2);
    P.conversion * x 1 * a * m / D ^ 2,
      P.conversion * x 0 * (a * D + x 1 * a' * m) / D ^ 2 - P.death]

/-- **Derivative of the vector field.** For parameters $\omega$, $\phi$, $\xi$, $\delta$ of the
predator–prey model with inducible defence (maximal defence strength, half-saturation constant of
the defence, conversion rate, predator death rate), every half-saturation constant $m$ and every
state $(u, v)$ with $\phi + v \ne 0$ and $m + a u \ne 0$, where $a = 1 - \omega v / (\phi + v)$ is
the defence factor, write $a' = -\omega \phi / (\phi + v)^2$ and $D = m + a u$. Then the vector
field is differentiable at $(u, v)$ and its derivative is the linear map of the Jacobian matrix

$$\begin{pmatrix} 1 - 2u - v a m / D^2 & -u (a D + v a' m) / D^2 \\
\xi v a m / D^2 & \xi u (a D + v a' m) / D^2 - \delta \end{pmatrix}.$$

Source: Derived here from the repository page
[Transcritical and Hopf thresholds in a predator–prey model with inducible defence](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/deterministic-population-and-community-models/predator-prey-with-generalized-holling-response-and-mutual-interference/inducible-prey-defence-in-predator-prey-models/transcritical-and-hopf-thresholds-in-a-predator-prey-model-with-inducible-defence.md),
which credits [S. Saha, S. Pal and R. Melnik, *The Role of Inducible Defence in Ecological Models:
Effects of Nonlocal Intraspecific Competition* (Section 2 (system (eq:det1), Theorems 2.1–2.2),
Sections 3–5)][saha2026role] (not read; unverified). -/
theorem hasFDerivAt_field (m : ℝ) (x : Fin 2 → ℝ) (hφ : P.defenceSat + x 1 ≠ 0)
    (hD : m + defenceFactor P (x 1) * x 0 ≠ 0) :
    HasFDerivAt (field P m) (LinearMap.toContinuousLinearMap (toLin' (jacobian P m x))) x := by
  have hu := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) x
  have hv := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) x
  have hda : HasDerivAt (defenceFactor P)
      (-(P.defence * P.defenceSat / (P.defenceSat + x 1) ^ 2)) (x 1) := by
    have h := (((hasDerivAt_id (x 1)).const_mul P.defence).div
      ((hasDerivAt_id (x 1)).const_add P.defenceSat) hφ).const_sub 1
    convert h using 1
    · funext w
      simp [defenceFactor]
    · simp only [id]
      field_simp
      ring
  have ha := hda.comp_hasFDerivAt x hv
  have hDen := (ha.mul hu).const_add m
  have hinv := (hasDerivAt_inv hD).comp_hasFDerivAt x hDen
  have hq := (ha.mul hv).mul hinv
  have hr := (ha.mul hu).mul hinv
  have hD' : m + x 0 * defenceFactor P (x 1) ≠ 0 := by rwa [mul_comm (x 0)]
  apply hasFDerivAt_pi'.2
  intro i
  fin_cases i
  · refine ((hu.mul ((hu.const_sub 1).sub hq)).congr_fderiv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => ?_)
    · refine ContinuousLinearMap.ext fun w => ?_
      change _ = (jacobian P m x *ᵥ w) 0
      rw [mulVec, dotProduct, Fin.sum_univ_two]
      simp [jacobian, smul_eq_mul]
      field_simp
      ring
    · simp [field, div_eq_mul_inv]
  · refine ((hv.mul ((hr.const_mul P.conversion).sub_const P.death)).congr_fderiv
      ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    · refine ContinuousLinearMap.ext fun w => ?_
      change _ = (jacobian P m x *ᵥ w) 1
      rw [mulVec, dotProduct, Fin.sum_univ_two]
      simp [jacobian, smul_eq_mul]
      field_simp
      ring
    · simp [field, div_eq_mul_inv, mul_assoc]

/-- **Invasion rate of the predators at the prey-only equilibrium.** For parameters $\omega$,
$\phi$, $\xi$, $\delta$ of the predator–prey model with inducible defence (maximal defence
strength, half-saturation constant of the defence, conversion rate, predator death rate) and a
half-saturation constant $m$ of the functional response, the invasion rate $\xi / (m + 1) - \delta$
of the predators at the prey-only equilibrium $(1, 0)$. Reading a quotient with zero denominator as
$0$ is introduced here.

Source: as defined on the repository page
[Transcritical and Hopf thresholds in a predator–prey model with inducible defence](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/deterministic-population-and-community-models/predator-prey-with-generalized-holling-response-and-mutual-interference/inducible-prey-defence-in-predator-prey-models/transcritical-and-hopf-thresholds-in-a-predator-prey-model-with-inducible-defence.md),
which credits [S. Saha, S. Pal and R. Melnik, *The Role of Inducible Defence in Ecological Models:
Effects of Nonlocal Intraspecific Competition* (Section 2 (system (eq:det1), Theorems 2.1–2.2),
Sections 3–5)][saha2026role] (not read; unverified). -/
noncomputable def invasionRate (m : ℝ) : ℝ := P.conversion / (m + 1) - P.death

-- Unfolds the unexposed definition, for the tests.
private theorem invasionRate_eq (m : ℝ) : invasionRate P m = P.conversion / (m + 1) - P.death := by
  rw [invasionRate]

/-- **Transcritical threshold.** For parameters $\omega$, $\phi$, $\xi$, $\delta$ of the
predator–prey model with inducible defence (maximal defence strength, half-saturation constant of
the defence, conversion rate, predator death rate), the value $m_{tc} = \xi / \delta - 1$ of the
half-saturation constant $m$ of the functional response. Reading a quotient with zero denominator
as $0$ is introduced here.

Source: as defined on the repository page
[Transcritical and Hopf thresholds in a predator–prey model with inducible defence](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/deterministic-population-and-community-models/predator-prey-with-generalized-holling-response-and-mutual-interference/inducible-prey-defence-in-predator-prey-models/transcritical-and-hopf-thresholds-in-a-predator-prey-model-with-inducible-defence.md),
which credits [S. Saha, S. Pal and R. Melnik, *The Role of Inducible Defence in Ecological Models:
Effects of Nonlocal Intraspecific Competition* (Section 2 (system (eq:det1), Theorems 2.1–2.2),
Sections 3–5)][saha2026role] (not read; unverified). -/
noncomputable def transcriticalThreshold : ℝ := P.conversion / P.death - 1

-- Unfolds the unexposed definition, for the tests.
private theorem transcriticalThreshold_eq :
    transcriticalThreshold P = P.conversion / P.death - 1 := by
  rw [transcriticalThreshold]

/-- **Linearization at the prey-only equilibrium.** For parameters $\omega$, $\phi$, $\xi$, $\delta$
of the predator–prey model with inducible defence (maximal defence strength, half-saturation
constant of the defence, conversion rate, predator death rate) with $\phi > 0$, and a
half-saturation constant $m > 0$, the prey-only state $(1, 0)$ is an equilibrium of the vector
field, and the derivative of the vector field there is the linear map of the upper triangular
matrix

$$\begin{pmatrix} -1 & -1/(m + 1) \\ 0 & \xi / (m + 1) - \delta \end{pmatrix}.$$

Its diagonal entries are $-1$ and the invasion rate $\xi / (m + 1) - \delta$ of the predators. The
defence does not enter, since its factor equals $1$ when there are no predators.

Source: as stated on the repository page
[Transcritical and Hopf thresholds in a predator–prey model with inducible defence](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/deterministic-population-and-community-models/predator-prey-with-generalized-holling-response-and-mutual-interference/inducible-prey-defence-in-predator-prey-models/transcritical-and-hopf-thresholds-in-a-predator-prey-model-with-inducible-defence.md),
which credits [S. Saha, S. Pal and R. Melnik, *The Role of Inducible Defence in Ecological Models:
Effects of Nonlocal Intraspecific Competition* (Section 2 (system (eq:det1), Theorems 2.1–2.2),
Sections 3–5)][saha2026role] (not read; unverified). -/
theorem preyOnly_linearization (hφ : 0 < P.defenceSat) {m : ℝ} (hm : 0 < m) :
    field P m ![1, 0] = 0 ∧
      HasFDerivAt (field P m)
        (LinearMap.toContinuousLinearMap (toLin' !![-1, -(1 / (m + 1)); 0, invasionRate P m]))
        ![1, 0] := by
  have ha : defenceFactor P 0 = 1 := by simp [defenceFactor]
  have hφ0 : P.defenceSat + (![1, 0] : Fin 2 → ℝ) 1 ≠ 0 := by simpa using hφ.ne'
  have hD : m + defenceFactor P ((![1, 0] : Fin 2 → ℝ) 1) * (![1, 0] : Fin 2 → ℝ) 0 ≠ 0 := by
    simp only [cons_val_one, cons_val_zero, ha]
    linarith
  refine ⟨?_, ?_⟩
  · funext i
    fin_cases i <;> simp [field]
  · convert hasFDerivAt_field P m ![1, 0] hφ0 hD using 3
    have hm1 : m + 1 ≠ 0 := by linarith
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [jacobian, invasionRate, ha, one_div, Fin.zero_eta, Fin.isValue, Fin.mk_one,
        of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one] <;>
      first | (norm_num; done) | (field_simp; done) | (field_simp; ring)

/-- **Transcritical threshold of the predator–prey model with inducible defence.** Consider
parameters $\omega$, $\phi$, $\xi$, $\delta$ (maximal defence strength, half-saturation constant of
the defence, conversion rate, predator death rate) with $0 \le \omega < 1$, $\phi > 0$ and
$\xi > \delta > 0$, and let $m_{tc} = \xi / \delta - 1$. Then $m_{tc} > 0$, and for every
half-saturation constant $m > 0$ the invasion rate $\xi / (m + 1) - \delta$ of the predators at
the prey-only equilibrium is negative exactly when $m > m_{tc}$ and positive exactly when
$m < m_{tc}$; it vanishes at $m_{tc}$, where its derivative in $m$ is
$-\xi / (m_{tc} + 1)^2 < 0$, so that it changes sign transversally. The derivative of the invasion
rate in $m$ is derived here.

Source: as stated on the repository page
[Transcritical and Hopf thresholds in a predator–prey model with inducible defence](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/deterministic-population-and-community-models/predator-prey-with-generalized-holling-response-and-mutual-interference/inducible-prey-defence-in-predator-prey-models/transcritical-and-hopf-thresholds-in-a-predator-prey-model-with-inducible-defence.md),
which credits [S. Saha, S. Pal and R. Melnik, *The Role of Inducible Defence in Ecological Models:
Effects of Nonlocal Intraspecific Competition* (Section 2 (system (eq:det1), Theorems 2.1–2.2),
Sections 3–5)][saha2026role] (not read; unverified). -/
theorem transcriticalThreshold_spec (hP : P.Admissible) (hξδ : P.death < P.conversion) :
    0 < transcriticalThreshold P ∧
      (∀ m, 0 < m → (invasionRate P m < 0 ↔ transcriticalThreshold P < m)) ∧
      (∀ m, 0 < m → (0 < invasionRate P m ↔ m < transcriticalThreshold P)) ∧
      invasionRate P (transcriticalThreshold P) = 0 ∧
      HasDerivAt (invasionRate P) (-(P.conversion / (transcriticalThreshold P + 1) ^ 2))
        (transcriticalThreshold P) ∧
      -(P.conversion / (transcriticalThreshold P + 1) ^ 2) < 0 := by
  obtain ⟨-, -, -, hξ, hδ⟩ := hP
  have hc : 1 < P.conversion / P.death := (one_lt_div hδ).2 hξδ
  have hmc1 : transcriticalThreshold P + 1 = P.conversion / P.death := by
    rw [transcriticalThreshold]; ring
  have hpos : 0 < transcriticalThreshold P + 1 := by rw [hmc1]; positivity
  have key : ∀ m, 0 < m → (invasionRate P m < 0 ↔ transcriticalThreshold P < m) ∧
      (0 < invasionRate P m ↔ m < transcriticalThreshold P) := by
    intro m hm
    have hm1 : 0 < m + 1 := by linarith
    rw [invasionRate, transcriticalThreshold, sub_neg, sub_pos, div_lt_iff₀ hm1, lt_div_iff₀ hm1,
      sub_lt_iff_lt_add, lt_sub_iff_add_lt, div_lt_iff₀ hδ, lt_div_iff₀ hδ]
    constructor <;> constructor <;> intro h <;> nlinarith
  refine ⟨by linarith, fun m hm ↦ (key m hm).1, fun m hm ↦ (key m hm).2, ?_, ?_, ?_⟩
  · rw [invasionRate, hmc1, div_div_eq_mul_div, mul_div_cancel_left₀ _ hξ.ne', sub_self]
  · have h := ((hasDerivAt_id (transcriticalThreshold P)).add_const 1).inv hpos.ne'
    have h2 := (h.const_mul P.conversion).sub_const P.death
    convert h2 using 1
    · funext m
      simp [invasionRate, div_eq_mul_inv]
    · simp [div_eq_mul_inv]
  · exact neg_neg_of_pos (div_pos hξ (pow_pos hpos 2))

/-- **Stability of the prey-only equilibrium above the threshold.** Consider parameters $\omega$,
$\phi$, $\xi$, $\delta$ of the predator–prey model with inducible defence (maximal defence
strength, half-saturation constant of the defence, conversion rate, predator death rate) with
$0 \le \omega < 1$, $\phi > 0$ and $\xi > \delta > 0$, and a half-saturation constant
$m > \xi / \delta - 1$. Then the prey-only equilibrium $(1, 0)$ is locally exponentially stable:
there are $r, C, \alpha > 0$ such that every solution on $[0, \infty)$ starting within distance $r$
of $(1, 0)$ stays within $C e^{-\alpha t}$ times its initial distance at every time $t \ge 0$; and
every initial state close enough to $(1, 0)$ has a solution on $[0, \infty)$. So predators cannot
invade. The existence of solutions near $(1, 0)$ is derived here.

Source: as stated on the repository page
[Transcritical and Hopf thresholds in a predator–prey model with inducible defence](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/deterministic-population-and-community-models/predator-prey-with-generalized-holling-response-and-mutual-interference/inducible-prey-defence-in-predator-prey-models/transcritical-and-hopf-thresholds-in-a-predator-prey-model-with-inducible-defence.md),
which credits [S. Saha, S. Pal and R. Melnik, *The Role of Inducible Defence in Ecological Models:
Effects of Nonlocal Intraspecific Competition* (Section 2 (system (eq:det1), Theorems 2.1–2.2),
Sections 3–5)][saha2026role] (not read; unverified). -/
theorem stable_preyOnly (hP : P.Admissible) (hξδ : P.death < P.conversion) {m : ℝ}
    (hm : transcriticalThreshold P < m) :
    IsLocallyExponentiallyStable (field P m) ![1, 0] ∧
      ∃ r > 0, ∀ y, ‖y - ![1, 0]‖ < r → ∃ x, x 0 = y ∧ IsForwardSolution (field P m) x := by
  have hspec := transcriticalThreshold_spec P hP hξδ
  have hm0 : 0 < m := hspec.1.trans hm
  have hφ := hP.2.2.1
  obtain ⟨h0, hD⟩ := preyOnly_linearization P hφ hm0
  have hJ : (!![-1, -(1 / (m + 1)); 0, invasionRate P m] : Matrix (Fin 2) (Fin 2) ℝ).IsHurwitz := by
    rw [isHurwitz_iff_trace_neg_and_det_pos]
    have hneg := (hspec.2.1 m hm0).2 hm
    simp [trace_fin_two, det_fin_two]
    constructor <;> linarith
  have hC : ContDiffAt ℝ 1 (field P m) ![1, 0] := by
    have hφ' : P.defenceSat + (![1, 0] : Fin 2 → ℝ) 1 ≠ 0 := by simpa using hφ.ne'
    have hD' : m + (1 - P.defence * (![1, 0] : Fin 2 → ℝ) 1 / (P.defenceSat +
        (![1, 0] : Fin 2 → ℝ) 1)) * (![1, 0] : Fin 2 → ℝ) 0 ≠ 0 := by
      simp only [cons_val_one, cons_val_zero]
      simp only [mul_zero, zero_div, sub_zero, mul_one]
      linarith
    apply contDiffAt_pi.2
    intro i
    fin_cases i
    · change ContDiffAt ℝ 1 (fun z : Fin 2 → ℝ => z 0 * ((1 - z 0) -
        (1 - P.defence * z 1 / (P.defenceSat + z 1)) * z 1 /
          (m + (1 - P.defence * z 1 / (P.defenceSat + z 1)) * z 0))) _
      fun_prop (disch := assumption)
    · change ContDiffAt ℝ 1 (fun z : Fin 2 → ℝ => z 1 * (P.conversion *
        (1 - P.defence * z 1 / (P.defenceSat + z 1)) * z 0 /
          (m + (1 - P.defence * z 1 / (P.defenceSat + z 1)) * z 0) - P.death)) _
      fun_prop (disch := assumption)
  obtain ⟨δ, C, α, hδ, hC', hα, h⟩ :=
    MathlibExt.Analysis.ODE.LinearizedStability.exists_solution_and_decay_of_contDiffAt h0 hD hJ hC
  exact ⟨⟨δ, C, α, hδ, hC', hα, fun x hx hx₀ ↦ (h _ hx₀).2 x hx rfl⟩,
    δ, hδ, fun y hy ↦ (h y hy).1⟩

/-- **Unstable direction at the prey-only equilibrium below the threshold.** Consider parameters
$\omega$, $\phi$, $\xi$, $\delta$ of the predator–prey model with inducible defence (maximal
defence strength, half-saturation constant of the defence, conversion rate, predator death rate)
with $0 \le \omega < 1$, $\phi > 0$ and $\xi > \delta > 0$, and a half-saturation constant $m$ with
$0 < m < \xi / \delta - 1$. Then the derivative of the vector field at the prey-only equilibrium
$(1, 0)$ is the linear map of the matrix

$$\begin{pmatrix} -1 & -1/(m + 1) \\ 0 & \xi / (m + 1) - \delta \end{pmatrix},$$

and this matrix has an eigenvalue with positive real part, the invasion rate
$\xi / (m + 1) - \delta > 0$.

Source: as stated on the repository page
[Transcritical and Hopf thresholds in a predator–prey model with inducible defence](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/deterministic-population-and-community-models/predator-prey-with-generalized-holling-response-and-mutual-interference/inducible-prey-defence-in-predator-prey-models/transcritical-and-hopf-thresholds-in-a-predator-prey-model-with-inducible-defence.md),
which credits [S. Saha, S. Pal and R. Melnik, *The Role of Inducible Defence in Ecological Models:
Effects of Nonlocal Intraspecific Competition* (Section 2 (system (eq:det1), Theorems 2.1–2.2),
Sections 3–5)][saha2026role] (not read; unverified). -/
theorem exists_eigenvalue_re_pos_preyOnly (hP : P.Admissible) (hξδ : P.death < P.conversion)
    {m : ℝ} (hm : 0 < m) (hmc : m < transcriticalThreshold P) :
    HasFDerivAt (field P m)
        (LinearMap.toContinuousLinearMap (toLin' !![-1, -(1 / (m + 1)); 0, invasionRate P m]))
        ![1, 0] ∧
      ∃ z ∈ spectrum ℂ ((!![-1, -(1 / (m + 1)); 0, invasionRate P m] :
        Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)), 0 < z.re := by
  refine ⟨(preyOnly_linearization P hP.2.2.1 hm).2, ?_⟩
  have hpos := ((transcriticalThreshold_spec P hP hξδ).2.2.1 m hm).2 hmc
  rw [exists_spectrum_re_pos_iff]
  right
  simp [det_fin_two]
  linarith

/-- **Coexistence equilibrium below the threshold.** Consider parameters $\omega$, $\phi$, $\xi$,
$\delta$ of the predator–prey model with inducible defence (maximal defence strength,
half-saturation constant of the defence, conversion rate, predator death rate) with
$0 \le \omega < 1$, $\phi > 0$ and $\xi > \delta > 0$, and a half-saturation constant $m$ with
$0 < m < \xi / \delta - 1$. Then the vector field has an equilibrium $(u^*, v^*)$ with
$0 < u^* < 1$ and $v^* > 0$, at which prey and predators coexist.

Source: as stated on the repository page
[Transcritical and Hopf thresholds in a predator–prey model with inducible defence](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/deterministic-population-and-community-models/predator-prey-with-generalized-holling-response-and-mutual-interference/inducible-prey-defence-in-predator-prey-models/transcritical-and-hopf-thresholds-in-a-predator-prey-model-with-inducible-defence.md),
which credits [S. Saha, S. Pal and R. Melnik, *The Role of Inducible Defence in Ecological Models:
Effects of Nonlocal Intraspecific Competition* (Section 2 (system (eq:det1), Theorems 2.1–2.2),
Sections 3–5)][saha2026role] (not read; unverified). -/
theorem exists_coexistence (hP : P.Admissible) (hξδ : P.death < P.conversion) {m : ℝ}
    (hm : 0 < m) (hmc : m < transcriticalThreshold P) :
    ∃ x : Fin 2 → ℝ, field P m x = 0 ∧ 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 := by
  obtain ⟨hω0, hω1, hφ, hξ, hδ⟩ := hP
  set c := P.conversion - P.death with hc_def
  have hc : 0 < c := sub_pos.2 hξδ
  have hlb : ∀ v, 0 ≤ v → 1 - P.defence ≤ defenceFactor P v := by
    intro v hv
    have hden : 0 < P.defenceSat + v := by linarith
    have : P.defence * v / (P.defenceSat + v) ≤ P.defence := by
      rw [div_le_iff₀ hden]
      nlinarith
    rw [defenceFactor]
    linarith
  have hapos : ∀ v, 0 ≤ v → 0 < defenceFactor P v := fun v hv ↦ by linarith [hlb v hv]
  let g : ℝ → ℝ := fun v ↦
    1 - P.death * m / (c * defenceFactor P v) - defenceFactor P v * v * c / (m * P.conversion)
  have ha0 : defenceFactor P 0 = 1 := by simp [defenceFactor]
  have hg0 : 0 < g 0 := by
    have h1 : m + 1 < P.conversion / P.death := by rw [transcriticalThreshold] at hmc; linarith
    rw [lt_div_iff₀ hδ] at h1
    have h2 : P.death * m < c := by rw [hc_def]; linarith
    simp only [g, ha0, mul_one, mul_zero, zero_mul, zero_div, sub_zero]
    exact sub_pos.2 ((div_lt_one hc).2 h2)
  set V := m * P.conversion / ((1 - P.defence) * c) + 1 with hV_def
  have hω : 0 < 1 - P.defence := by linarith
  have hV : 0 < V := by positivity
  have hgV : g V < 0 := by
    have ht1 : 0 ≤ P.death * m / (c * defenceFactor P V) := by
      have := hapos V hV.le
      positivity
    have ht2 : (1 - P.defence) * V * c / (m * P.conversion) ≤
        defenceFactor P V * V * c / (m * P.conversion) := by
      gcongr
      exact hlb V hV.le
    have ht3 : 1 < (1 - P.defence) * V * c / (m * P.conversion) := by
      rw [one_lt_div (by positivity)]
      have : (1 - P.defence) * V * c = m * P.conversion + (1 - P.defence) * c := by
        rw [hV_def]
        field_simp
      nlinarith
    simp only [g]
    linarith
  have hcont : ContinuousOn g (Set.Icc 0 V) := by
    intro v hv
    apply ContinuousAt.continuousWithinAt
    have hden : P.defenceSat + v ≠ 0 := by linarith [hv.1]
    have ha' : c * (1 - P.defence * v / (P.defenceSat + v)) ≠ 0 := by
      have := hapos v hv.1
      rw [defenceFactor] at this
      positivity
    have hmξ : m * P.conversion ≠ 0 := by positivity
    change ContinuousAt (fun v ↦ 1 - P.death * m / (c * (1 - P.defence * v / (P.defenceSat + v))) -
      (1 - P.defence * v / (P.defenceSat + v)) * v * c / (m * P.conversion)) v
    fun_prop (disch := assumption)
  obtain ⟨v, ⟨hv0, -⟩, hgv⟩ := intermediate_value_Ioo' hV.le hcont ⟨hgV, hg0⟩
  set A := defenceFactor P v with hA_def
  have hA : 0 < A := hapos v hv0.le
  set u := P.death * m / (c * A) with hu_def
  have hAu : A * u = P.death * m / c := by
    rw [hu_def]
    field_simp
  have hden : m + A * u = m * P.conversion / c := by
    rw [hAu, hc_def]
    field_simp
    ring
  have hgv' : 1 - u - A * v * c / (m * P.conversion) = 0 := hgv
  have hc0 : c ≠ 0 := hc.ne'
  have hm0 : m ≠ 0 := hm.ne'
  have hξ0 : P.conversion ≠ 0 := hξ.ne'
  have h0 : u * ((1 - u) - A * v / (m + A * u)) = 0 := by
    rw [hden, div_div_eq_mul_div, hgv', mul_zero]
  have h1 : v * (P.conversion * A * u / (m + A * u) - P.death) = 0 := by
    rw [hden, show P.conversion * A * u = P.conversion * (A * u) by ring, hAu]
    field_simp
    ring
  refine ⟨![u, v], ?_, div_pos (mul_pos hδ hm) (mul_pos hc hA), ?_, hv0⟩
  · funext i
    fin_cases i
    · simpa [field] using h0
    · simpa [field] using h1
  · have : 0 < A * v * c / (m * P.conversion) := by positivity
    change u < 1
    linarith

end Domains.Biology.PopulationDynamics.InducibleDefence
