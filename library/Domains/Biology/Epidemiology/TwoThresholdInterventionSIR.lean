/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SEIRGlobalStability
public import MathlibExt.Analysis.Control.NonIdealRelay
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
import MathlibExt.Analysis.Control.Barbalat
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Endemic equilibria of the SIR model with a two-threshold intervention policy

Rescale time in the SIR model with demography so that the exit rate `γ + μ` from the infected
class is `1`. With total population `1`, the infected and susceptible densities satisfy

  `I' = R₀ S I - I`,   `S' = -R₀ S I - ρ S + ρ`,

where `R₀ = β / (γ + μ)` and `ρ = μ / (γ + μ) ∈ (0, 1)` (`infectedRate`, `susceptibleRate`).
For constant `R₀ > 1` the endemic equilibrium is `E = ((1 - 1/R₀) ρ, 1/R₀)` (`endemic`).

A two-threshold intervention policy (`Policy`) switches the basic reproduction number between
`R₀nat > R₀int > 1` with a non-ideal relay with thresholds `0 < Inat < Iint < 1`: the
intervention starts when `I` reaches `Iint` and is revoked when `I` falls to `Inat`
(`IsIntervening`, `reproductionNumber`). The relay state is part of the state of the switched
system, so solutions (`IsSwitchedSolution`) and equilibria (`IsSwitchedEquilibrium`) carry the
initial relay state `r₀`; with `r₀ = false` the relay is the source's switching rule (7)
(`MathlibExt.Analysis.Control.NonIdealRelay.not_isOn_iff`). Solutions are taken in the sense of
right derivatives at every `t ≥ 0`, so that the reproduction number may jump.

## Main results

* `isEquilibrium_iff`, `isEquilibrium_endemic`: the equilibria of the smooth flow are `(0, 1)`
  and `E`.
* `IsSolutionWith.mapsTo_domain`: the domain `I, S ≥ 0`, `I + S ≤ 1` is forward invariant.
* `endemic_lyapunovStable`, `IsSolutionWith.tendsto_endemic`: for `R₀ > 1`, `E` is Lyapunov stable
  and attracts every solution starting in the open positive quadrant.
* `trace_jacobian_endemic`, `forall_det_jacobian_endemic_sub_ne_zero_iff`: the linearization at
  `E` has trace `-ρ R₀ < 0` and no real eigenvalue exactly when `ρ R₀² < 4 (R₀ - 1)` (focus).
* `jacobian_infectionFree_mulVec_unstable`, `jacobian_infectionFree_mulVec_stable`: the
  infection-free equilibrium `(0, 1)` is a saddle, with eigenvalues `R₀ - 1 > 0` and `-ρ < 0`.
* `isSwitchedEquilibrium_iff`, `mem_endemicEquilibria_iff`: `E_nat` is an equilibrium of the
  switched system exactly when `I*_nat < Iint`, and `E_int` exactly when `Inat < I*_int`.
* `endemicEquilibria_eq_empty`, `endemicEquilibria_eq_nat`, `endemicEquilibria_eq_int`,
  `endemicEquilibria_eq_pair`: the four cases of the proposition.
* `stable_of_mem_endemicEquilibria`: every endemic equilibrium of the switched system is Lyapunov
  stable and locally attractive, relative to its relay state.
* `endemic_int_compare`: `E_int` has more susceptible and fewer infected and recovered
  individuals than `E_nat`.
* `switchedSystem_equilibria`: the proposition in one statement: the infection-free saddle, the
  four cases, the stability of every endemic equilibrium and the comparison of `E_int` with
  `E_nat`.
-/

@[expose] public section

open Set Filter Real MeasureTheory
open scoped Topology Matrix
open MathlibExt.Analysis.Control.NonIdealRelay
open MathlibExt.Biology.Epidemiology.SEIRVital (volterra volterra_nonneg hasDerivAt_volterra
  le_of_volterra_le le_two_mul_of_volterra_le sq_le_volterra)

namespace Domains.Biology.Epidemiology.TwoThresholdInterventionSIR

/-! ### The normalized SIR model -/

/-- **Infection rate of the normalized SIR model.** With reproduction number `R₀`, infected
density `I` and susceptible density `S`, the infected density changes at the rate
`R₀ S I - I`.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.1, system (2). -/
def infectedRate (R₀ I S : ℝ) : ℝ := R₀ * S * I - I

/-- **Susceptible rate of the normalized SIR model.** With reproduction number `R₀` and
`ρ = μ / (γ + μ)`, the susceptible density changes at the rate `-R₀ S I - ρ S + ρ`.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.1, system (2). -/
def susceptibleRate (R₀ ρ I S : ℝ) : ℝ := -(R₀ * S * I) - ρ * S + ρ

/-- **Solutions with a time-varying reproduction number.** `(I, S)` solves the normalized SIR
model with reproduction number `R t` at time `t` if both densities are continuous on `[0, ∞)`
and, at every `t ≥ 0`, have the right derivatives `I' = R(t) S I - I` and
`S' = -R(t) S I - ρ S + ρ`.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.1, system (2). -/
structure IsSolutionWith (R : ℝ → ℝ) (ρ : ℝ) (I S : ℝ → ℝ) : Prop where
  /-- The infected density is continuous on `[0, ∞)`. -/
  continuousOn_infected : ContinuousOn I (Ici 0)
  /-- The susceptible density is continuous on `[0, ∞)`. -/
  continuousOn_susceptible : ContinuousOn S (Ici 0)
  /-- `I' = R(t) S I - I`, as a right derivative at every `t ≥ 0`. -/
  hasDerivWithinAt_infected :
    ∀ t, 0 ≤ t → HasDerivWithinAt I (infectedRate (R t) (I t) (S t)) (Ici t) t
  /-- `S' = -R(t) S I - ρ S + ρ`, as a right derivative at every `t ≥ 0`. -/
  hasDerivWithinAt_susceptible :
    ∀ t, 0 ≤ t → HasDerivWithinAt S (susceptibleRate (R t) ρ (I t) (S t)) (Ici t) t

/-- **Infected density at the endemic equilibrium.** `I* = (1 - 1/R₀) ρ`.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.1, equilibrium (3). -/
noncomputable def endemicInfected (R₀ ρ : ℝ) : ℝ := (1 - 1 / R₀) * ρ

/-- **Susceptible density at the endemic equilibrium.** `S* = 1/R₀`.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.1, equilibrium (3). -/
noncomputable def endemicSusceptible (R₀ : ℝ) : ℝ := 1 / R₀

/-- **Endemic equilibrium of the normalized SIR model.** `E = (I*, S*) = ((1 - 1/R₀) ρ, 1/R₀)`,
written as a point `(I, S)` of the plane.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.1, equilibrium (3). -/
noncomputable def endemic (R₀ ρ : ℝ) : ℝ × ℝ := (endemicInfected R₀ ρ, endemicSusceptible R₀)

/-- **Equilibria of the normalized SIR model.** `(I, S)` is an equilibrium of the flow with
constant reproduction number `R₀` if both rates vanish there.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.1, equilibrium (3). -/
def IsEquilibrium (R₀ ρ I S : ℝ) : Prop :=
  infectedRate R₀ I S = 0 ∧ susceptibleRate R₀ ρ I S = 0

/-- **The endemic infected density is positive.** For `R₀ > 1` and `ρ > 0`, `0 < I*`.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.1, equilibrium (3). -/
theorem endemicInfected_pos {R₀ ρ : ℝ} (hR₀ : 1 < R₀) (hρ : 0 < ρ) :
    0 < endemicInfected R₀ ρ := by
  have : 1 / R₀ < 1 := (div_lt_one (zero_lt_one.trans hR₀)).2 hR₀
  unfold endemicInfected
  exact mul_pos (by linarith) hρ

/-- **The endemic susceptible density is positive.** For `R₀ > 0`, `0 < S*`.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.1, equilibrium (3). -/
theorem endemicSusceptible_pos {R₀ : ℝ} (hR₀ : 0 < R₀) : 0 < endemicSusceptible R₀ :=
  one_div_pos.2 hR₀

/-- **The endemic equilibrium satisfies `I* + S* ≤ 1`.** For `R₀ > 1` and `ρ ≤ 1`,
`I* + S* ≤ 1`, so with `endemicInfected_pos` and `endemicSusceptible_pos` it lies in the domain.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.1, invariant domain of (2). -/
theorem endemicInfected_add_endemicSusceptible_le {R₀ ρ : ℝ} (hR₀ : 1 < R₀) (hρ : ρ ≤ 1) :
    endemicInfected R₀ ρ + endemicSusceptible R₀ ≤ 1 := by
  have : 1 / R₀ < 1 := (div_lt_one (zero_lt_one.trans hR₀)).2 hR₀
  unfold endemicInfected endemicSusceptible
  nlinarith

/-- **The endemic point is an equilibrium.** For `R₀ ≠ 0`, both rates vanish at `E`.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.1, equilibrium (3). -/
theorem isEquilibrium_endemic {R₀ : ℝ} (ρ : ℝ) (hR₀ : R₀ ≠ 0) :
    IsEquilibrium R₀ ρ (endemicInfected R₀ ρ) (endemicSusceptible R₀) := by
  constructor
  · simp only [infectedRate, endemicInfected, endemicSusceptible]
    field_simp
    ring
  · simp only [susceptibleRate, endemicInfected, endemicSusceptible]
    field_simp
    ring

/-- **The infection-free point is an equilibrium.** Both rates vanish at `(I, S) = (0, 1)`, for
every `R₀` and `ρ`.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.1, infection-free equilibrium (0, 1). -/
theorem isEquilibrium_infectionFree (R₀ ρ : ℝ) : IsEquilibrium R₀ ρ 0 1 := by
  constructor <;> simp [infectedRate, susceptibleRate]

/-- **The equilibria are the infection-free and endemic points.** For `R₀ ≠ 0` and `ρ ≠ 0`, the
only equilibria are the infection-free point `(0, 1)` and the endemic point `E`.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.1, equilibrium (3). -/
theorem isEquilibrium_iff {R₀ ρ I S : ℝ} (hR₀ : R₀ ≠ 0) (hρ : ρ ≠ 0) :
    IsEquilibrium R₀ ρ I S ↔ (I, S) = ((0 : ℝ), (1 : ℝ)) ∨ (I, S) = endemic R₀ ρ := by
  constructor
  · rintro ⟨h1, h2⟩
    simp only [infectedRate, susceptibleRate] at h1 h2
    have h1' : I * (R₀ * S - 1) = 0 := by rw [← h1]; ring
    rcases mul_eq_zero.1 h1' with hI | hS
    · left
      have h2' : ρ * (1 - S) = 0 := by rw [← h2, hI]; ring
      rcases mul_eq_zero.1 h2' with h | h
      · exact absurd h hρ
      · rw [hI, show S = 1 by linarith]
    · right
      have hS' : S = 1 / R₀ := by rw [eq_div_iff hR₀]; linarith
      have hI' : I = ρ - ρ * S := by linear_combination (-1 : ℝ) * h2 - I * hS
      rw [endemic, endemicInfected, endemicSusceptible, hI', hS']
      congr 1
      ring
  · rintro (h | h)
    · simp only [Prod.mk.injEq] at h
      rw [h.1, h.2]
      exact isEquilibrium_infectionFree R₀ ρ
    · simp only [endemic, Prod.mk.injEq] at h
      rw [h.1, h.2]
      exact isEquilibrium_endemic ρ hR₀

/-! ### Linearization -/

/-- **Jacobian of the normalized SIR model.** The matrix of partial derivatives of
`(I, S) ↦ (R₀ S I - I, -R₀ S I - ρ S + ρ)` at `(I, S)`, with rows the two rates and columns
the variables `I` and `S` (`hasDerivAt_jacobian`).

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.1, focus condition (4). -/
def jacobian (R₀ ρ I S : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![R₀ * S - 1, R₀ * I; -(R₀ * S), -(R₀ * I) - ρ]

/-- **The Jacobian holds the partial derivatives of the rates.** Its entries are the partial
derivatives of `infectedRate` and `susceptibleRate` in `I` (first column) and `S` (second
column).

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.1, focus condition (4). -/
theorem hasDerivAt_jacobian (R₀ ρ I S : ℝ) :
    HasDerivAt (fun x => infectedRate R₀ x S) (jacobian R₀ ρ I S 0 0) I ∧
      HasDerivAt (fun y => infectedRate R₀ I y) (jacobian R₀ ρ I S 0 1) S ∧
      HasDerivAt (fun x => susceptibleRate R₀ ρ x S) (jacobian R₀ ρ I S 1 0) I ∧
      HasDerivAt (fun y => susceptibleRate R₀ ρ I y) (jacobian R₀ ρ I S 1 1) S := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (((hasDerivAt_id' I).const_mul (R₀ * S)).sub (hasDerivAt_id' I)).congr_deriv
      (by simp [jacobian])
  · exact ((((hasDerivAt_id' S).const_mul R₀).mul_const I).sub_const I).congr_deriv
      (by simp [jacobian])
  · exact ((((hasDerivAt_id' I).const_mul (R₀ * S)).neg.sub_const (ρ * S)).add_const
      ρ).congr_deriv (by simp [jacobian])
  · exact (((((hasDerivAt_id' S).const_mul R₀).mul_const I).neg.sub
      ((hasDerivAt_id' S).const_mul ρ)).add_const ρ).congr_deriv (by simp [jacobian])

/-- **Trace of the linearization at the endemic equilibrium.** For `R₀ ≠ 0`, the Jacobian at `E`
has trace `-ρ R₀`, which is negative for `ρ, R₀ > 0`.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.1, focus condition (4). -/
theorem trace_jacobian_endemic {R₀ : ℝ} (ρ : ℝ) (hR₀ : R₀ ≠ 0) :
    (jacobian R₀ ρ (endemicInfected R₀ ρ) (endemicSusceptible R₀)).trace = -(ρ * R₀) := by
  rw [Matrix.trace_fin_two]
  simp only [jacobian, endemicInfected, endemicSusceptible, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  field_simp
  ring

/-- **Characteristic polynomial at the endemic equilibrium.** For `R₀ ≠ 0` and every real `z`,
`det (J(E) - z) = z² + ρ R₀ z + ρ (R₀ - 1)`.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.1, focus condition (4). -/
theorem det_jacobian_endemic_sub {R₀ : ℝ} (ρ : ℝ) (hR₀ : R₀ ≠ 0) (z : ℝ) :
    (jacobian R₀ ρ (endemicInfected R₀ ρ) (endemicSusceptible R₀) - z • 1).det =
      z ^ 2 + ρ * R₀ * z + ρ * (R₀ - 1) := by
  rw [Matrix.det_fin_two]
  simp only [jacobian, endemicInfected, endemicSusceptible, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.one_apply_eq, smul_eq_mul]
  rw [Matrix.one_apply_ne (by decide), Matrix.one_apply_ne (by decide)]
  field_simp
  ring

/-- **Focus criterion at the endemic equilibrium.** For `R₀ ≠ 0` and `ρ > 0`, the linearization at
`E` has no real eigenvalue exactly when `ρ R₀² < 4 (R₀ - 1)`. Its trace `-ρ R₀` is nonzero
(`trace_jacobian_endemic`), which rules out a center, so non-real eigenvalues make `E` a focus.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.1, focus condition (4). -/
theorem forall_det_jacobian_endemic_sub_ne_zero_iff {R₀ ρ : ℝ} (hR₀ : R₀ ≠ 0) (hρ : 0 < ρ) :
    (∀ z : ℝ, (jacobian R₀ ρ (endemicInfected R₀ ρ) (endemicSusceptible R₀) - z • 1).det ≠ 0) ↔
      ρ * R₀ ^ 2 < 4 * (R₀ - 1) := by
  simp only [det_jacobian_endemic_sub ρ hR₀]
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have hD : 0 ≤ (ρ * R₀) ^ 2 - 4 * (ρ * (R₀ - 1)) := by nlinarith
    have hs := Real.sq_sqrt hD
    refine h ((-(ρ * R₀) + √((ρ * R₀) ^ 2 - 4 * (ρ * (R₀ - 1)))) / 2) ?_
    linear_combination (1 / 4 : ℝ) * hs
  · intro h z hz
    have h4 : ρ * (ρ * R₀ ^ 2) < ρ * (4 * (R₀ - 1)) := mul_lt_mul_of_pos_left h hρ
    nlinarith [sq_nonneg (z + ρ * R₀ / 2)]

/-- **The infection-free equilibrium has an unstable direction.** For `R₀ > 1` the Jacobian at
`(0, 1)` has the eigenvalue `R₀ - 1 > 0` with eigenvector `(R₀ - 1 + ρ, -R₀)`.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.3, saddle (0, 1) of the switched
system. -/
theorem jacobian_infectionFree_mulVec_unstable (R₀ ρ : ℝ) :
    jacobian R₀ ρ 0 1 *ᵥ ![R₀ - 1 + ρ, -R₀] = (R₀ - 1) • ![R₀ - 1 + ρ, -R₀] := by
  ext i
  fin_cases i <;> simp [jacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- **The infection-free equilibrium has a stable direction.** The Jacobian at `(0, 1)` has the
eigenvalue `-ρ`, negative for `ρ > 0`, with eigenvector `(0, 1)`; with
`jacobian_infectionFree_mulVec_unstable`, for `R₀ > 1` and `ρ > 0` the linearization at `(0, 1)` has
eigenvalues of opposite signs (a saddle).

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.3, saddle (0, 1) of the switched
system. -/
theorem jacobian_infectionFree_mulVec_stable (R₀ ρ : ℝ) :
    jacobian R₀ ρ 0 1 *ᵥ ![0, 1] = (-ρ) • ![0, 1] := by
  ext i
  fin_cases i <;> simp [jacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-! ### Calculus with right derivatives -/

/-- A function continuous on `[a, b]` with nonpositive right derivative on `[a, b)` satisfies
`f b ≤ f a`. -/
private theorem le_of_hasDerivWithinAt_Ici_nonpos {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ico a b, HasDerivWithinAt f (f' x) (Ici x) x)
    (hf' : ∀ x ∈ Ico a b, f' x ≤ 0) : f b ≤ f a :=
  image_le_of_deriv_right_le_deriv_boundary hc hd (B := fun _ => f a) (B' := fun _ => 0) le_rfl
    continuousOn_const (fun _ _ => hasDerivWithinAt_const _ _ _) hf' ⟨hab, le_rfl⟩

/-- A function continuous on `[0, ∞)` whose right derivative is bounded there is uniformly
continuous there. -/
private theorem uniformContinuousOn_Ici_of_hasDerivWithinAt {f f' : ℝ → ℝ} {C : ℝ}
    (hc : ContinuousOn f (Ici 0)) (hd : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici t) t)
    (hb : ∀ t, 0 ≤ t → |f' t| ≤ C) : UniformContinuousOn f (Ici 0) := by
  have hlip : ∀ s t, 0 ≤ s → s ≤ t → |f t - f s| ≤ C * (t - s) := by
    intro s t hs hst
    have := norm_image_sub_le_of_norm_deriv_right_le_segment (f := f) (f' := f') (C := C)
      (hc.mono fun x hx => hs.trans hx.1) (fun x hx => hd x (hs.trans hx.1))
      (fun x hx => by simpa only [Real.norm_eq_abs] using hb x (hs.trans hx.1)) t ⟨hst, le_rfl⟩
    simpa only [Real.norm_eq_abs] using this
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  refine ⟨ε / (|C| + 1), by positivity, fun x hx y hy hxy => ?_⟩
  rw [Real.dist_eq] at hxy ⊢
  have key : |f x - f y| ≤ |C| * |x - y| := by
    rcases le_total y x with hyx | hxy'
    · rw [abs_of_nonneg (sub_nonneg.2 hyx)]
      exact (hlip y x hy hyx).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
        (sub_nonneg.2 hyx))
    · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 hxy')]
      exact (hlip x y hx hxy').trans (mul_le_mul_of_nonneg_right (le_abs_self C)
        (sub_nonneg.2 hxy'))
  calc |f x - f y| ≤ |C| * |x - y| := key
    _ ≤ |C| * (ε / (|C| + 1)) := mul_le_mul_of_nonneg_left hxy.le (abs_nonneg C)
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg C]

/-- Two uniformly continuous real functions give a uniformly continuous map into the plane. -/
private theorem uniformContinuousOn_prodMk {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : UniformContinuousOn f s) (hg : UniformContinuousOn g s) :
    UniformContinuousOn (fun t => (f t, g t)) s := by
  rw [Metric.uniformContinuousOn_iff] at hf hg ⊢
  intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := hf ε hε
  obtain ⟨δ₂, hδ₂, h₂⟩ := hg ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx y hy hxy => ?_⟩
  rw [Prod.dist_eq]
  exact max_lt (h₁ x hx y hy (hxy.trans_le (min_le_left _ _)))
    (h₂ x hx y hy (hxy.trans_le (min_le_right _ _)))

/-- A function continuous at `τ > 0` takes a value in a closed set `K` if it does on `(0, τ)`. -/
private theorem mem_of_forall_mem_Ioo {f : ℝ → ℝ} {τ : ℝ} {K : Set ℝ} (hK : IsClosed K)
    (hτ : 0 < τ) (hc : ContinuousAt f τ) (hb : ∀ s ∈ Ioo 0 τ, f s ∈ K) : f τ ∈ K :=
  hK.mem_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds)
    (Filter.mem_of_superset (Ioo_mem_nhdsLT hτ) hb)

/-- The coordinates of two points of the plane differ by less than their distance bound. -/
private theorem abs_sub_lt_of_dist_lt {x y : ℝ × ℝ} {r : ℝ} (h : dist x y < r) :
    |x.1 - y.1| < r ∧ |x.2 - y.2| < r := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at h
  exact ⟨(le_max_left _ _).trans_lt h, (le_max_right _ _).trans_lt h⟩

/-- **Changing the reproduction number off the solution's times.** A solution for the
reproduction number `R` is a solution for every `R'` that agrees with `R` on `[0, ∞)`.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous
response to intervention policy*, arXiv:2103.07989 (2021), Section 2.1, system (2). -/
theorem IsSolutionWith.congr_rate {R R' : ℝ → ℝ} {ρ : ℝ} {I S : ℝ → ℝ}
    (h : IsSolutionWith R ρ I S) (hR : ∀ t, 0 ≤ t → R t = R' t) : IsSolutionWith R' ρ I S :=
  ⟨h.continuousOn_infected, h.continuousOn_susceptible,
    fun t ht => hR t ht ▸ h.hasDerivWithinAt_infected t ht,
    fun t ht => hR t ht ▸ h.hasDerivWithinAt_susceptible t ht⟩

/-! ### Forward invariance of the domain -/

/-- **The domain of the SIR model is forward invariant.** Let `(I, S)` solve the normalized SIR
model with a reproduction number bounded by `K` on `[0, ∞)`, with `0 < ρ ≤ 1`. If
`I(0), S(0) ≥ 0` and `I(0) + S(0) ≤ 1`, then `I(t), S(t) ≥ 0` and `I(t) + S(t) ≤ 1` for all
`t ≥ 0`.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.1, invariant domain of (2). -/
theorem IsSolutionWith.mapsTo_domain {R : ℝ → ℝ} {ρ K : ℝ} {I S : ℝ → ℝ}
    (h : IsSolutionWith R ρ I S) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hK : ∀ t, 0 ≤ t → |R t| ≤ K)
    (hI0 : 0 ≤ I 0) (hS0 : 0 ≤ S 0) (h10 : I 0 + S 0 ≤ 1) :
    ∀ t, 0 ≤ t → 0 ≤ I t ∧ 0 ≤ S t ∧ I t + S t ≤ 1 := by
  -- `S ≥ 0`: at `S = 0` the susceptible rate is `ρ > 0`.
  have hS : ∀ t, 0 ≤ t → 0 ≤ S t := by
    intro t ht
    have := image_le_of_deriv_right_lt_deriv_boundary' (f := fun s => -S s)
      (f' := fun s => -susceptibleRate (R s) ρ (I s) (S s)) (a := 0) (b := t)
      (h.continuousOn_susceptible.neg.mono Icc_subset_Ici_self)
      (fun s hs => (h.hasDerivWithinAt_susceptible s hs.1).neg) (B := fun _ => 0)
      (B' := fun _ => 0) (by simpa using hS0) continuousOn_const
      (fun _ _ => hasDerivWithinAt_const _ _ _)
      (fun s _ hs => by
        have hs0 : S s = 0 := by simpa using hs
        simp [susceptibleRate, hs0, hρ]) ⟨ht, le_rfl⟩
    simpa using this
  -- `I ≥ 0`: by Grönwall, `I` cannot leave `0` towards negative values.
  have hI : ∀ t, 0 ≤ t → 0 ≤ I t := by
    intro t₁ ht₁
    by_contra hneg
    push Not at hneg
    set A : Set ℝ := Icc 0 t₁ ∩ I ⁻¹' Ici 0 with hA
    have hAc : IsClosed A := (h.continuousOn_infected.mono
      Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hbdd : BddAbove A := ⟨t₁, fun x hx => hx.1.2⟩
    have hmem := hAc.csSup_mem ⟨0, ⟨le_rfl, ht₁⟩, hI0⟩ hbdd
    set τ := sSup A with hτ
    have hτt : τ < t₁ := lt_of_le_of_ne hmem.1.2 fun h' => by
      have : (0 : ℝ) ≤ I τ := hmem.2
      rw [h'] at this
      linarith
    have hafter : ∀ s ∈ Ioc τ t₁, I s < 0 := fun s hs => not_le.1 fun h' =>
      not_le.2 hs.1 (le_csSup hbdd ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, h'⟩)
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := τ) (b := t₁)).exists_bound_of_continuousOn
      (h.continuousOn_susceptible.mono fun x hx => hmem.1.1.trans hx.1)
    have hIτ : I τ = 0 := by
      refine le_antisymm ?_ hmem.2
      have hcw : ContinuousWithinAt I (Ioi τ) τ :=
        (h.continuousOn_infected τ hmem.1.1).mono fun x hx => hmem.1.1.trans hx.le
      exact le_of_tendsto hcw (Filter.mem_of_superset (Ioo_mem_nhdsGT hτt)
        fun s hs => (hafter s ⟨hs.1, hs.2.le⟩).le)
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (f := I)
      (f' := fun s => infectedRate (R s) (I s) (S s)) (δ := 0) (K := K * M + 1) (ε := 0)
      (a := τ) (b := t₁) (h.continuousOn_infected.mono fun x hx => hmem.1.1.trans hx.1)
      (fun s hs => h.hasDerivWithinAt_infected s (hmem.1.1.trans hs.1)) (by simp [hIτ])
      (fun s hs => by
        have hs0 : 0 ≤ s := hmem.1.1.trans hs.1
        have hMs : |S s| ≤ M := by simpa [Real.norm_eq_abs] using hM s (Ico_subset_Icc_self hs)
        have hRs := hK s hs0
        simp only [infectedRate, Real.norm_eq_abs]
        have hK0 : 0 ≤ K := (abs_nonneg _).trans hRs
        calc |R s * S s * I s - I s| = |R s * S s - 1| * |I s| := by rw [← abs_mul]; ring_nf
          _ ≤ (|R s| * |S s| + 1) * |I s| := by
            gcongr
            calc |R s * S s - 1| ≤ |R s * S s| + |(1 : ℝ)| := abs_sub _ _
              _ = |R s| * |S s| + 1 := by rw [abs_mul, abs_one]
          _ ≤ (K * M + 1) * |I s| := by gcongr
          _ = (K * M + 1) * |I s| + 0 := by ring) t₁ ⟨hτt.le, le_rfl⟩
    rw [gronwallBound_ε0_δ0, Real.norm_eq_abs] at hgr
    have := abs_nonneg (I t₁)
    have h0 : I t₁ = 0 := abs_eq_zero.1 (le_antisymm hgr this)
    linarith
  -- `I + S ≤ 1`: `e^{ρ t} (1 - I - S)` is nondecreasing.
  intro t ht
  refine ⟨hI t ht, hS t ht, ?_⟩
  have hmono := image_le_of_deriv_right_le_deriv_boundary
    (f := fun s => -(exp (ρ * s) * (1 - I s - S s)))
    (f' := fun s => -(ρ * exp (ρ * s) * (1 - I s - S s) +
      exp (ρ * s) * (-infectedRate (R s) (I s) (S s) - susceptibleRate (R s) ρ (I s) (S s))))
    (a := 0) (b := t)
    (((continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((continuousOn_const.sub h.continuousOn_infected).sub
        h.continuousOn_susceptible)).neg.mono Icc_subset_Ici_self)
    (fun s hs => by
      have hE : HasDerivAt (fun s => exp (ρ * s)) (ρ * exp (ρ * s)) s := by
        have := (Real.hasDerivAt_exp (ρ * s)).comp s ((hasDerivAt_id s).const_mul ρ)
        exact this.congr_deriv (by simp only [mul_one]; ring)
      have := (hE.hasDerivWithinAt.fun_mul (((hasDerivWithinAt_const s (Ici s) (1 : ℝ)).fun_sub
        (h.hasDerivWithinAt_infected s hs.1)).fun_sub
          (h.hasDerivWithinAt_susceptible s hs.1))).fun_neg
      convert this using 1
      ring)
    (B := fun _ => -(1 - I 0 - S 0)) (B' := fun _ => 0) (by simp) continuousOn_const
    (fun _ _ => hasDerivWithinAt_const _ _ _)
    (fun s hs => by
      have hIs := hI s hs.1
      simp only [infectedRate, susceptibleRate]
      have : 0 ≤ exp (ρ * s) * ((1 - ρ) * I s) := mul_nonneg (exp_pos _).le
        (mul_nonneg (by linarith) hIs)
      nlinarith) ⟨ht, le_rfl⟩
  have hE := exp_pos (ρ * t)
  have : 0 ≤ exp (ρ * t) * (1 - I t - S t) := by linarith
  have := (mul_nonneg_iff_of_pos_left hE).1 this
  linarith

/-! ### Lyapunov function -/

/-- **Lyapunov function of the endemic equilibrium.** With the Volterra function
`g(a, x) = x - a - a log (x / a)`, `V(I, S) = g(I*, I) + g(S*, S)`.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.1, global stability of (3). -/
noncomputable def lyapunov (R₀ ρ I S : ℝ) : ℝ :=
  volterra (endemicInfected R₀ ρ) I + volterra (endemicSusceptible R₀) S

/-- **The Lyapunov function vanishes at the endemic equilibrium.** For `R₀ > 1` and `ρ > 0`,
`V(I*, S*) = 0`.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.1, global stability of (3). -/
theorem lyapunov_endemic {R₀ ρ : ℝ} (hR₀ : 1 < R₀) (hρ : 0 < ρ) :
    lyapunov R₀ ρ (endemicInfected R₀ ρ) (endemicSusceptible R₀) = 0 := by
  have hi := endemicInfected_pos hR₀ hρ
  have hs := endemicSusceptible_pos (zero_lt_one.trans hR₀)
  simp [lyapunov, volterra, div_self hi.ne', div_self hs.ne']

/-- **The Lyapunov function is nonnegative.** For `R₀ > 1`, `ρ > 0` and `I, S > 0`,
`0 ≤ V(I, S)`.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.1, global stability of (3). -/
theorem lyapunov_nonneg {R₀ ρ I S : ℝ} (hR₀ : 1 < R₀) (hρ : 0 < ρ) (hI : 0 < I) (hS : 0 < S) :
    0 ≤ lyapunov R₀ ρ I S :=
  add_nonneg (volterra_nonneg (endemicInfected_pos hR₀ hρ) hI)
    (volterra_nonneg (endemicSusceptible_pos (zero_lt_one.trans hR₀)) hS)

/-- **Derivative of the Lyapunov function along solutions.** Let `(I, S)` solve the normalized
SIR model with reproduction number `R`, with `R₀ > 1` and `ρ > 0`. At a time `t ≥ 0` with
`R(t) = R₀` and `I(t), S(t) > 0`, `V(I, S)` has the right derivative
`-ρ R₀ (S(t) - S*)² / S(t)`.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.1, global stability of (3). -/
theorem IsSolutionWith.hasDerivWithinAt_lyapunov {R : ℝ → ℝ} {R₀ ρ : ℝ} {I S : ℝ → ℝ}
    (h : IsSolutionWith R ρ I S) (hR₀ : 1 < R₀) (hρ : 0 < ρ) {t : ℝ} (ht : 0 ≤ t)
    (hRt : R t = R₀) (hIt : 0 < I t) (hSt : 0 < S t) :
    HasDerivWithinAt (fun s => lyapunov R₀ ρ (I s) (S s))
      (-(ρ * R₀ * (S t - endemicSusceptible R₀) ^ 2 / S t)) (Ici t) t := by
  have hi := endemicInfected_pos hR₀ hρ
  have hs := endemicSusceptible_pos (zero_lt_one.trans hR₀)
  have hR0 : R₀ ≠ 0 := (zero_lt_one.trans hR₀).ne'
  have dI := (hasDerivAt_volterra hi.ne' hIt.ne').comp_hasDerivWithinAt t
    (h.hasDerivWithinAt_infected t ht)
  have dS := (hasDerivAt_volterra hs.ne' hSt.ne').comp_hasDerivWithinAt t
    (h.hasDerivWithinAt_susceptible t ht)
  refine (dI.add dS).congr_deriv ?_
  rw [hRt]
  have := hIt.ne'
  have := hSt.ne'
  simp only [infectedRate, susceptibleRate, endemicInfected, endemicSusceptible]
  field_simp
  ring

/-- `V` along a solution is continuous on `[0, t]` while the solution stays positive. -/
private theorem IsSolutionWith.continuousOn_lyapunov {R : ℝ → ℝ} {R₀ ρ : ℝ} {I S : ℝ → ℝ}
    (h : IsSolutionWith R ρ I S) (hR₀ : 1 < R₀) (hρ : 0 < ρ) {t : ℝ}
    (hpos : ∀ s ∈ Icc 0 t, 0 < I s ∧ 0 < S s) :
    ContinuousOn (fun s => lyapunov R₀ ρ (I s) (S s)) (Icc 0 t) := by
  intro s hs
  have hi := endemicInfected_pos hR₀ hρ
  have hS := endemicSusceptible_pos (zero_lt_one.trans hR₀)
  exact ((hasDerivAt_volterra hi.ne' (hpos s hs).1.ne').continuousAt.comp_continuousWithinAt
      ((h.continuousOn_infected s hs.1).mono Icc_subset_Ici_self)).add
    ((hasDerivAt_volterra hS.ne' (hpos s hs).2.ne').continuousAt.comp_continuousWithinAt
      ((h.continuousOn_susceptible s hs.1).mono Icc_subset_Ici_self))

/-- **The Lyapunov function does not increase.** Let `(I, S)` solve the normalized SIR model
with reproduction number `R`, with `R₀ > 1` and `ρ > 0`. If `t ≥ 0`, `R = R₀` on `[0, t]` and
`I, S > 0` on `[0, t]`, then `V(I(t), S(t)) ≤ V(I(0), S(0))`.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.1, global stability of (3). -/
theorem IsSolutionWith.lyapunov_le_of_forall {R : ℝ → ℝ} {R₀ ρ : ℝ} {I S : ℝ → ℝ}
    (h : IsSolutionWith R ρ I S) (hR₀ : 1 < R₀) (hρ : 0 < ρ) {t : ℝ} (ht : 0 ≤ t)
    (hR : ∀ s ∈ Icc 0 t, R s = R₀) (hpos : ∀ s ∈ Icc 0 t, 0 < I s ∧ 0 < S s) :
    lyapunov R₀ ρ (I t) (S t) ≤ lyapunov R₀ ρ (I 0) (S 0) :=
  le_of_hasDerivWithinAt_Ici_nonpos ht (h.continuousOn_lyapunov hR₀ hρ hpos)
    (fun s hs => h.hasDerivWithinAt_lyapunov hR₀ hρ hs.1 (hR s (Ico_subset_Icc_self hs))
      (hpos s (Ico_subset_Icc_self hs)).1 (hpos s (Ico_subset_Icc_self hs)).2)
    (fun s hs => by
      have := (hpos s (Ico_subset_Icc_self hs)).2
      exact neg_nonpos.2 (by positivity))

/-- **Sublevel sets of the Lyapunov function are bounded away from the axes.** For `R₀ > 1`,
`ρ > 0` and every `c`, there are `m > 0` and `M` such that every `I, S > 0` with `V(I, S) ≤ c`
lies in the box `[m, M]²`.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.1, global stability of (3). -/
theorem exists_box {R₀ ρ : ℝ} (hR₀ : 1 < R₀) (hρ : 0 < ρ) (c : ℝ) :
    ∃ m M : ℝ, 0 < m ∧ ∀ x y, 0 < x → 0 < y → lyapunov R₀ ρ x y ≤ c →
      (m ≤ x ∧ x ≤ M) ∧ (m ≤ y ∧ y ≤ M) := by
  have hi := endemicInfected_pos hR₀ hρ
  have hs := endemicSusceptible_pos (zero_lt_one.trans hR₀)
  refine ⟨min (endemicInfected R₀ ρ * exp (-(c + endemicInfected R₀ ρ) / endemicInfected R₀ ρ))
      (endemicSusceptible R₀ * exp (-(c + endemicSusceptible R₀) / endemicSusceptible R₀)),
    2 * (c + endemicInfected R₀ ρ + endemicSusceptible R₀),
    lt_min (mul_pos hi (exp_pos _)) (mul_pos hs (exp_pos _)), fun x y hx hy hV => ?_⟩
  have vI := volterra_nonneg hi hx
  have vS := volterra_nonneg hs hy
  have hV' : volterra (endemicInfected R₀ ρ) x + volterra (endemicSusceptible R₀) y ≤ c := hV
  have h1 : volterra (endemicInfected R₀ ρ) x ≤ c := by linarith
  have h2 : volterra (endemicSusceptible R₀) y ≤ c := by linarith
  have u1 := le_two_mul_of_volterra_le hi hx h1
  have u2 := le_two_mul_of_volterra_le hs hy h2
  exact ⟨⟨(min_le_left _ _).trans (le_of_volterra_le hi hx h1), by linarith⟩,
    ⟨(min_le_right _ _).trans (le_of_volterra_le hs hy h2), by linarith⟩⟩

/-- A small Volterra value pins `x` near `a`: if `0 < a, x`, `c ≤ 1`, `c ≤ r² / (4 (1 + a))`
and `g(a, x) ≤ c`, then `|x - a| ≤ r`. -/
private theorem abs_sub_le_of_volterra_le {a x c r : ℝ} (ha : 0 < a) (hx : 0 < x) (hr : 0 < r)
    (hc1 : c ≤ 1) (hc : c ≤ r ^ 2 / (4 * (1 + a))) (h : volterra a x ≤ c) : |x - a| ≤ r := by
  have hM : 0 < 4 * (1 + a) := by positivity
  have ux : x ≤ 2 * (1 + a) := by have := le_two_mul_of_volterra_le ha hx h; linarith
  have sx := sq_le_volterra ha hx (by linarith : a ≤ 2 * (1 + a)) ux
  have h1 : volterra a x * (4 * (1 + a)) ≤ r ^ 2 := (le_div_iff₀ hM).1 (h.trans hc)
  exact abs_le_of_sq_le_sq (by linarith) hr.le

/-- **Confinement by the Lyapunov function.** Let `(I, S)` solve the normalized SIR model with
reproduction number `R`, with `R₀ > 1` and `ρ > 0`. Let every `I, S > 0` with `V(I, S) ≤ c` lie in
the box `[a₁, b₁] × [a₂, b₂]`, with `0 < η < a₁, a₂`. Suppose `I(0), S(0) > 0`,
`V(I(0), S(0)) ≤ c`, and `R(s) = R₀` whenever the solution has stayed in the open box
`(a₁ - η, b₁ + η) × (a₂ - η, b₂ + η)` on `[0, s]`. Then the solution stays in the closed box and
`V(I(t), S(t)) ≤ V(I(0), S(0))` for all `t ≥ 0`.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.1, global stability of (3). -/
theorem IsSolutionWith.confine {R : ℝ → ℝ} {R₀ ρ : ℝ} {I S : ℝ → ℝ}
    (h : IsSolutionWith R ρ I S) (hR₀ : 1 < R₀) (hρ : 0 < ρ)
    {a₁ b₁ a₂ b₂ η c : ℝ} (hη : 0 < η) (ha₁ : η < a₁) (ha₂ : η < a₂)
    (hsub : ∀ x y, 0 < x → 0 < y → lyapunov R₀ ρ x y ≤ c →
      (a₁ ≤ x ∧ x ≤ b₁) ∧ (a₂ ≤ y ∧ y ≤ b₂))
    (hI0 : 0 < I 0) (hS0 : 0 < S 0) (hV0 : lyapunov R₀ ρ (I 0) (S 0) ≤ c)
    (hR : ∀ s, 0 ≤ s → (∀ u ∈ Icc 0 s, I u ∈ Ioo (a₁ - η) (b₁ + η) ∧
      S u ∈ Ioo (a₂ - η) (b₂ + η)) → R s = R₀) :
    ∀ t, 0 ≤ t → ((a₁ ≤ I t ∧ I t ≤ b₁) ∧ (a₂ ≤ S t ∧ S t ≤ b₂)) ∧
      lyapunov R₀ ρ (I t) (S t) ≤ lyapunov R₀ ρ (I 0) (S 0) := by
  have key : ∀ t, 0 ≤ t → (∀ u ∈ Icc 0 t, I u ∈ Ioo (a₁ - η) (b₁ + η) ∧
      S u ∈ Ioo (a₂ - η) (b₂ + η)) → ((a₁ ≤ I t ∧ I t ≤ b₁) ∧ (a₂ ≤ S t ∧ S t ≤ b₂)) ∧
        lyapunov R₀ ρ (I t) (S t) ≤ lyapunov R₀ ρ (I 0) (S 0) := by
    intro t ht hP
    have hpos : ∀ u ∈ Icc 0 t, 0 < I u ∧ 0 < S u := fun u hu =>
      ⟨by linarith [(hP u hu).1.1], by linarith [(hP u hu).2.1]⟩
    have hV := h.lyapunov_le_of_forall hR₀ hρ ht
      (fun s hs => hR s hs.1 fun u hu => hP u ⟨hu.1, hu.2.trans hs.2⟩) hpos
    exact ⟨hsub _ _ (hpos t ⟨ht, le_rfl⟩).1 (hpos t ⟨ht, le_rfl⟩).2 (hV.trans hV0), hV⟩
  have hP0 : I 0 ∈ Ioo (a₁ - η) (b₁ + η) ∧ S 0 ∈ Ioo (a₂ - η) (b₂ + η) := by
    have hb := hsub _ _ hI0 hS0 hV0
    exact ⟨⟨by linarith [hb.1.1], by linarith [hb.1.2]⟩,
      ⟨by linarith [hb.2.1], by linarith [hb.2.2]⟩⟩
  have hall : ∀ t, 0 ≤ t → I t ∈ Ioo (a₁ - η) (b₁ + η) ∧ S t ∈ Ioo (a₂ - η) (b₂ + η) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨t₀, ht₀, hnot⟩ := hcon
    set A : Set ℝ := Ici 0 ∩ I ⁻¹' (Ioo (a₁ - η) (b₁ + η))ᶜ ∪
      Ici 0 ∩ S ⁻¹' (Ioo (a₂ - η) (b₂ + η))ᶜ with hA
    have hAc : IsClosed A :=
      (h.continuousOn_infected.preimage_isClosed_of_isClosed isClosed_Ici
        isOpen_Ioo.isClosed_compl).union
      (h.continuousOn_susceptible.preimage_isClosed_of_isClosed isClosed_Ici
        isOpen_Ioo.isClosed_compl)
    have memA : ∀ s, s ∈ A ↔ 0 ≤ s ∧ ¬ (I s ∈ Ioo (a₁ - η) (b₁ + η) ∧
        S s ∈ Ioo (a₂ - η) (b₂ + η)) := by
      intro s
      simp only [hA, mem_union, mem_inter_iff, mem_Ici, mem_preimage, mem_compl_iff]
      tauto
    have hbdd : BddBelow A := ⟨0, fun s hs => ((memA s).1 hs).1⟩
    have hτA := hAc.csInf_mem ⟨t₀, (memA t₀).2 ⟨ht₀, fun hc => hnot hc.1 hc.2⟩⟩ hbdd
    set τ := sInf A with hτdef
    have hτ0 : 0 ≤ τ := ((memA τ).1 hτA).1
    have hbefore : ∀ s, 0 ≤ s → s < τ → I s ∈ Ioo (a₁ - η) (b₁ + η) ∧
        S s ∈ Ioo (a₂ - η) (b₂ + η) := fun s hs hsτ =>
      by_contra fun hn => not_le.2 hsτ (csInf_le hbdd ((memA s).2 ⟨hs, hn⟩))
    have hτpos : 0 < τ := by
      rcases hτ0.lt_or_eq with h0 | h0
      · exact h0
      · rw [← h0] at hτA
        exact absurd hP0 ((memA 0).1 hτA).2
    have hbox : ∀ s ∈ Ioo 0 τ, (a₁ ≤ I s ∧ I s ≤ b₁) ∧ (a₂ ≤ S s ∧ S s ≤ b₂) := fun s hs =>
      (key s hs.1.le fun u hu => hbefore u hu.1 (hu.2.trans_lt hs.2)).1
    have hIτ := mem_of_forall_mem_Ioo (K := Icc a₁ b₁) isClosed_Icc hτpos
      (h.continuousOn_infected.continuousAt (Ici_mem_nhds hτpos)) fun s hs => (hbox s hs).1
    have hSτ := mem_of_forall_mem_Ioo (K := Icc a₂ b₂) isClosed_Icc hτpos
      (h.continuousOn_susceptible.continuousAt (Ici_mem_nhds hτpos)) fun s hs => (hbox s hs).2
    exact ((memA τ).1 hτA).2 ⟨⟨by linarith [hIτ.1], by linarith [hIτ.2]⟩,
      ⟨by linarith [hSτ.1], by linarith [hSτ.2]⟩⟩
  exact fun t ht => key t ht fun u hu => hall u hu.1

/-- **Local stability estimate.** For `R₀ > 1`, `ρ > 0` and `ε > 0` there is `δ > 0` with the
following property. Let `(I, S)` solve the normalized SIR model with reproduction number `R`,
start within `δ` of `E`, and have `R(s) = R₀` whenever it has stayed within `ε` of `E` on
`[0, s]`. Then it stays within `ε` of `E` for all `t ≥ 0`.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.1, global stability of (3). -/
theorem exists_forall_dist_lt {R₀ ρ : ℝ} (hR₀ : 1 < R₀) (hρ : 0 < ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ R I S : ℝ → ℝ, IsSolutionWith R ρ I S →
      dist (I 0, S 0) (endemic R₀ ρ) < δ →
      (∀ s, 0 ≤ s → (∀ u ∈ Icc 0 s, dist (I u, S u) (endemic R₀ ρ) < ε) → R s = R₀) →
      ∀ t, 0 ≤ t → dist (I t, S t) (endemic R₀ ρ) < ε := by
  obtain ⟨a, ha⟩ : ∃ a, endemicInfected R₀ ρ = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, endemicSusceptible R₀ = b := ⟨_, rfl⟩
  have hi : 0 < a := ha ▸ endemicInfected_pos hR₀ hρ
  have hs : 0 < b := hb ▸ endemicSusceptible_pos (zero_lt_one.trans hR₀)
  have hE : endemic R₀ ρ = (a, b) := by rw [endemic, ha, hb]
  have hVdef : ∀ x y, lyapunov R₀ ρ x y = volterra a x + volterra b y := by
    intro x y; rw [lyapunov, ha, hb]
  rw [hE]
  obtain ⟨r, hr⟩ : ∃ r, r = min ε (min a b) / 3 := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hrε : 3 * r ≤ ε := by rw [hr]; linarith [min_le_left ε (min a b)]
  have hra : 3 * r ≤ a := by
    rw [hr]; linarith [min_le_right ε (min a b), min_le_left a b]
  have hrb : 3 * r ≤ b := by
    rw [hr]; linarith [min_le_right ε (min a b), min_le_right a b]
  obtain ⟨c, hc⟩ : ∃ c, c = min 1 (min (r ^ 2 / (4 * (1 + a))) (r ^ 2 / (4 * (1 + b)))) :=
    ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hc1 : c ≤ 1 := hc ▸ min_le_left _ _
  have hca : c ≤ r ^ 2 / (4 * (1 + a)) := hc ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hcb : c ≤ r ^ 2 / (4 * (1 + b)) := hc ▸ (min_le_right _ _).trans (min_le_right _ _)
  have hsub : ∀ x y, 0 < x → 0 < y → lyapunov R₀ ρ x y ≤ c →
      (a - r ≤ x ∧ x ≤ a + r) ∧ (b - r ≤ y ∧ y ≤ b + r) := by
    intro x y hx hy hV
    rw [hVdef] at hV
    have vI := volterra_nonneg hi hx
    have vS := volterra_nonneg hs hy
    have h1 := abs_le.1 (abs_sub_le_of_volterra_le hi hx hr0 hc1 hca (by linarith))
    have h2 := abs_le.1 (abs_sub_le_of_volterra_le hs hy hr0 hc1 hcb (by linarith))
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩
  have hcont : ContinuousAt (fun p : ℝ × ℝ => lyapunov R₀ ρ p.1 p.2) (a, b) := by
    simp only [hVdef]
    exact ((hasDerivAt_volterra hi.ne' hi.ne').continuousAt.comp (x := (a, b))
      continuousAt_fst).add
      ((hasDerivAt_volterra hs.ne' hs.ne').continuousAt.comp (x := (a, b)) continuousAt_snd)
  have hV0 : lyapunov R₀ ρ a b = 0 := by
    simp [hVdef, volterra, div_self hi.ne', div_self hs.ne']
  obtain ⟨δ₀, hδ₀, hδ₀c⟩ := Metric.continuousAt_iff.1 hcont c hc0
  refine ⟨min δ₀ r, lt_min hδ₀ hr0, fun R I S hsol hd0 hRε t ht => ?_⟩
  have hd0' := abs_sub_lt_of_dist_lt (hd0.trans_le (min_le_right _ _))
  have hI0 : 0 < I 0 := by linarith [(abs_lt.1 hd0'.1).1]
  have hS0 : 0 < S 0 := by linarith [(abs_lt.1 hd0'.2).1]
  have hVI0 : lyapunov R₀ ρ (I 0) (S 0) ≤ c := by
    have := hδ₀c (hd0.trans_le (min_le_left _ _))
    rw [hV0, Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans this.le
  have hconf := hsol.confine hR₀ hρ (a₁ := a - r) (b₁ := a + r) (a₂ := b - r) (b₂ := b + r)
    (η := r) hr0 (by linarith) (by linarith) hsub hI0 hS0 hVI0 (fun s hs hP => hRε s hs
      fun u hu => by
        have h1 := (hP u hu).1
        have h2 := (hP u hu).2
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        refine max_lt (abs_lt.2 ⟨?_, ?_⟩) (abs_lt.2 ⟨?_, ?_⟩)
        · linarith [h1.1]
        · linarith [h1.2]
        · linarith [h2.1]
        · linarith [h2.2]) t ht
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  refine max_lt (abs_lt.2 ⟨?_, ?_⟩) (abs_lt.2 ⟨?_, ?_⟩)
  · linarith [hconf.1.1.1]
  · linarith [hconf.1.1.2]
  · linarith [hconf.1.2.1]
  · linarith [hconf.1.2.2]

/-- **Lyapunov stability of the endemic equilibrium.** For constant `R₀ > 1` and `ρ > 0`: for every
`ε > 0` there is `δ > 0` such that every solution starting within `δ` of `E` stays within `ε` of
`E` for all `t ≥ 0` (distance: maximum of the coordinate distances).

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.1, global stability of (3). -/
theorem endemic_lyapunovStable {R₀ ρ : ℝ} (hR₀ : 1 < R₀) (hρ : 0 < ρ) :
    ∀ ε > 0, ∃ δ > 0, ∀ I S : ℝ → ℝ, IsSolutionWith (fun _ => R₀) ρ I S →
      dist (I 0, S 0) (endemic R₀ ρ) < δ →
      ∀ t, 0 ≤ t → dist (I t, S t) (endemic R₀ ρ) < ε := by
  intro ε hε
  obtain ⟨δ, hδ, hst⟩ := exists_forall_dist_lt hR₀ hρ hε
  exact ⟨δ, hδ, fun I S h h0 => hst _ I S h h0 fun _ _ _ => rfl⟩

/-- **Attractivity of the endemic equilibrium.** For constant `R₀ > 1` and `ρ > 0`, every solution
starting in the open positive quadrant (`I(0), S(0) > 0`) converges to `E` as `t → ∞`.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.1, global stability of (3). -/
theorem IsSolutionWith.tendsto_endemic {R₀ ρ : ℝ} {I S : ℝ → ℝ}
    (h : IsSolutionWith (fun _ => R₀) ρ I S) (hR₀ : 1 < R₀) (hρ : 0 < ρ) (hI0 : 0 < I 0)
    (hS0 : 0 < S 0) : Tendsto (fun t => (I t, S t)) atTop (𝓝 (endemic R₀ ρ)) := by
  -- The Lyapunov function confines the solution to a box `[m, M]²` with `m > 0`. Since
  -- `V' ≤ -(ρ R₀ / M) (S - S*)²`, the integral of `(S - S*)²` over `[0, ∞)` converges, and
  -- Barbălat's lemma gives `S → S*`. Then `∫₀ᵗ S' = S(t) - S(0)` converges, Barbălat's lemma
  -- gives `S' → 0`, and solving `S' = -R₀ S I - ρ S + ρ` for `I` gives `I → I*`.
  have hi := endemicInfected_pos hR₀ hρ
  have hs := endemicSusceptible_pos (zero_lt_one.trans hR₀)
  have hR0 : 0 < R₀ := zero_lt_one.trans hR₀
  obtain ⟨m, M, hm, hbox⟩ := exists_box hR₀ hρ (lyapunov R₀ ρ (I 0) (S 0))
  have hconf := h.confine hR₀ hρ (η := m / 2) (by positivity) (by linarith) (by linarith) hbox
    hI0 hS0 le_rfl fun _ _ _ => rfl
  have hM : 0 < M := hm.trans_le ((hconf 0 le_rfl).1.1.1.trans (hconf 0 le_rfl).1.1.2)
  set K : Set (ℝ × ℝ) := Icc m M ×ˢ Icc m M with hKdef
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hmaps : MapsTo (fun t => (I t, S t)) (Ici 0) K := fun t ht =>
    ⟨⟨(hconf t ht).1.1.1, (hconf t ht).1.1.2⟩, ⟨(hconf t ht).1.2.1, (hconf t ht).1.2.2⟩⟩
  have hpos : ∀ t, 0 ≤ t → 0 < I t ∧ 0 < S t := fun t ht =>
    ⟨hm.trans_le (hconf t ht).1.1.1, hm.trans_le (hconf t ht).1.2.1⟩
  -- Uniform continuity of the trajectory on `[0, ∞)`.
  have hφI : Continuous fun p : ℝ × ℝ => infectedRate R₀ p.1 p.2 := by
    simp only [infectedRate]; fun_prop
  have hφS : Continuous fun p : ℝ × ℝ => susceptibleRate R₀ ρ p.1 p.2 := by
    simp only [susceptibleRate]; fun_prop
  obtain ⟨CI, hCI⟩ := hK.exists_bound_of_continuousOn hφI.continuousOn
  obtain ⟨CS, hCS⟩ := hK.exists_bound_of_continuousOn hφS.continuousOn
  have huI : UniformContinuousOn I (Ici 0) :=
    uniformContinuousOn_Ici_of_hasDerivWithinAt h.continuousOn_infected
      h.hasDerivWithinAt_infected fun t ht => by
        simpa only [Real.norm_eq_abs] using hCI _ (hmaps ht)
  have huS : UniformContinuousOn S (Ici 0) :=
    uniformContinuousOn_Ici_of_hasDerivWithinAt h.continuousOn_susceptible
      h.hasDerivWithinAt_susceptible fun t ht => by
        simpa only [Real.norm_eq_abs] using hCS _ (hmaps ht)
  have hu := uniformContinuousOn_prodMk huI huS
  -- Step 1: `S → S*`.
  set g : ℝ → ℝ := fun t => (S t - endemicSusceptible R₀) ^ 2 with hg
  have hgc : ContinuousOn g (Ici 0) := (h.continuousOn_susceptible.sub continuousOn_const).pow 2
  have hgi : ∀ t, 0 ≤ t → IntervalIntegrable g volume 0 t := fun t ht =>
    (hgc.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable
  have hgbound : ∀ t, 0 ≤ t → ρ * R₀ / M * ∫ u in (0 : ℝ)..t, g u ≤ lyapunov R₀ ρ (I 0) (S 0) := by
    intro t ht
    have hF := le_of_hasDerivWithinAt_Ici_nonpos (f := fun s =>
        lyapunov R₀ ρ (I s) (S s) + ρ * R₀ / M * ∫ u in (0 : ℝ)..s, g u)
      (f' := fun s => -(ρ * R₀ * (S s - endemicSusceptible R₀) ^ 2 / S s) + ρ * R₀ / M * g s) ht
      ((h.continuousOn_lyapunov hR₀ hρ fun s hs => hpos s hs.1).add
        (continuousOn_const.mul (by
          have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0)
            (b := t) (f := g) ((hgc.mono (by rw [uIcc_of_le ht]; exact
              Icc_subset_Ici_self)).integrableOn_compact isCompact_uIcc)
          rwa [uIcc_of_le ht] at this)))
      (fun s hs => (h.hasDerivWithinAt_lyapunov hR₀ hρ hs.1 rfl (hpos s hs.1).1
        (hpos s hs.1).2).add ((intervalIntegral.integral_hasDerivWithinAt_right (s := Ici s)
          (t := Ioi s) (hgi s hs.1)
          ((hgc.mono fun x hx => hs.1.trans (le_of_lt hx)).stronglyMeasurableAtFilter_nhdsWithin
            measurableSet_Ioi s)
          ((hgc s hs.1).mono fun x hx => hs.1.trans (le_of_lt hx))).const_mul (ρ * R₀ / M)))
      (fun s hs => by
        have hSs := (hpos s hs.1).2
        have hSM : S s ≤ M := (hconf s hs.1).1.2.2
        have hq : 0 ≤ (S s - endemicSusceptible R₀) ^ 2 := sq_nonneg _
        have hk : 0 ≤ ρ * R₀ := by positivity
        have : ρ * R₀ / M * (S s - endemicSusceptible R₀) ^ 2 ≤
            ρ * R₀ * (S s - endemicSusceptible R₀) ^ 2 / S s := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ hM hSs]
          nlinarith [mul_nonneg hk hq]
        simp only [hg]
        linarith)
    have hV := lyapunov_nonneg hR₀ hρ (hpos t ht).1 (hpos t ht).2
    simp only [intervalIntegral.integral_same, mul_zero, add_zero] at hF
    linarith
  have hGlim : ∃ L, Tendsto (fun t => ∫ u in (0 : ℝ)..t, g u) atTop (𝓝 L) := by
    have hmono : Monotone fun t => ∫ u in (0 : ℝ)..max t 0, g u := by
      intro s t hst
      have h1 := intervalIntegral.integral_interval_sub_left (hgi (max t 0) (le_max_right _ _))
        (hgi (max s 0) (le_max_right _ _))
      have h2 : 0 ≤ ∫ u in max s 0..max t 0, g u :=
        intervalIntegral.integral_nonneg (max_le_max hst le_rfl) fun u _ => sq_nonneg _
      simp only at h1 ⊢
      linarith
    have hbdd : BddAbove (range fun t => ∫ u in (0 : ℝ)..max t 0, g u) := by
      refine ⟨lyapunov R₀ ρ (I 0) (S 0) / (ρ * R₀ / M), ?_⟩
      rintro _ ⟨t, rfl⟩
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact hgbound _ (le_max_right _ _)
    refine ⟨_, (tendsto_atTop_ciSup hmono hbdd).congr' ?_⟩
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [max_eq_left ht]
  obtain ⟨L, hL⟩ := hGlim
  have hgu : UniformContinuousOn g (Ici 0) := by
    have : UniformContinuousOn (fun p : ℝ × ℝ => (p.2 - endemicSusceptible R₀) ^ 2) K :=
      hK.uniformContinuousOn_of_continuous (by fun_prop)
    exact this.comp hu hmaps
  have hg0 := MetaMathlibExt.tendsto_zero_of_uniformContinuousOn_Ici_of_integral_tendsto hgu hL
  have hSlim : Tendsto S atTop (𝓝 (endemicSusceptible R₀)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have := ((continuous_sqrt.tendsto 0).comp hg0)
    rw [sqrt_zero] at this
    refine this.congr fun t => ?_
    simp only [Function.comp, hg, Real.norm_eq_abs, sqrt_sq_eq_abs]
  -- Step 2: `S' → 0`.
  set dS : ℝ → ℝ := fun t => susceptibleRate R₀ ρ (I t) (S t) with hdS
  have hdSc : ContinuousOn dS (Ici 0) := hφS.comp_continuousOn
    (h.continuousOn_infected.prodMk h.continuousOn_susceptible)
  have hdSint : Tendsto (fun t => ∫ u in (0 : ℝ)..t, dS u) atTop
      (𝓝 (endemicSusceptible R₀ - S 0)) := by
    refine ((hSlim.sub_const (S 0))).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right
      (h.continuousOn_susceptible.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self))
      (fun x hx => by
        rw [min_eq_left ht, max_eq_right ht] at hx
        exact (h.hasDerivWithinAt_susceptible x hx.1.le).mono Ioi_subset_Ici_self)
      (hdSc.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable]
  have hdSu : UniformContinuousOn dS (Ici 0) :=
    (hK.uniformContinuousOn_of_continuous hφS.continuousOn).comp hu hmaps
  have hdS0 := MetaMathlibExt.tendsto_zero_of_uniformContinuousOn_Ici_of_integral_tendsto hdSu
    hdSint
  -- Step 3: `I → I*`.
  have hIlim : Tendsto I atTop (𝓝 (endemicInfected R₀ ρ)) := by
    have hlim : Tendsto (fun t => (ρ - ρ * S t - dS t) / (R₀ * S t)) atTop
        (𝓝 ((ρ - ρ * endemicSusceptible R₀ - 0) / (R₀ * endemicSusceptible R₀))) :=
      (((tendsto_const_nhds.sub (hSlim.const_mul ρ)).sub hdS0)).div (hSlim.const_mul R₀)
        (mul_pos hR0 hs).ne'
    have hval : (ρ - ρ * endemicSusceptible R₀ - 0) / (R₀ * endemicSusceptible R₀) =
        endemicInfected R₀ ρ := by
      simp only [endemicSusceptible, endemicInfected]
      field_simp
      ring
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have hSt := (hpos t ht).2
    simp only [hdS, susceptibleRate]
    field_simp
    ring
  exact hIlim.prodMk_nhds hSlim

/-! ### The two-threshold intervention policy -/

/-- **Two-threshold intervention policy.** The parameters of the switched system: `ρ ∈ (0, 1)`,
the basic reproduction numbers `R₀nat > R₀int > 1` without and with intervention, and the
thresholds `0 < Inat < Iint < 1` at which the intervention is revoked and started.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.2, conditions (5), (6) and switching
rule (7). -/
structure Policy where
  /-- `ρ = μ / (γ + μ)`, the departure share of the exit rate from the infected class. -/
  ρ : ℝ
  /-- Basic reproduction number without intervention. -/
  R₀nat : ℝ
  /-- Basic reproduction number under intervention. -/
  R₀int : ℝ
  /-- Lower threshold: the intervention is revoked when `I` falls to `Inat`. -/
  Inat : ℝ
  /-- Upper threshold: the intervention starts when `I` reaches `Iint`. -/
  Iint : ℝ
  /-- `0 < ρ`. -/
  ρ_pos : 0 < ρ
  /-- `ρ < 1`. -/
  ρ_lt_one : ρ < 1
  /-- `1 < R₀int`. -/
  one_lt_R₀int : 1 < R₀int
  /-- `R₀int < R₀nat`. -/
  R₀int_lt_R₀nat : R₀int < R₀nat
  /-- `0 < Inat`. -/
  Inat_pos : 0 < Inat
  /-- `Inat < Iint`. -/
  Inat_lt_Iint : Inat < Iint
  /-- `Iint < 1`. -/
  Iint_lt_one : Iint < 1

/-- **Intervention state.** For a policy `p`, an initial relay state `r₀` and an infected density
`I`, the intervention is on at time `t` if the non-ideal relay with thresholds `Inat < Iint`
driven by `I` is on.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.2, conditions (5), (6) and switching
rule (7). -/
def IsIntervening (p : Policy) (r₀ : Bool) (I : ℝ → ℝ) (t : ℝ) : Prop :=
  IsOn p.Inat p.Iint r₀ I t

open scoped Classical in
/-- **Switched basic reproduction number.** `R₀(t) = R₀int` while the intervention is on and
`R₀(t) = R₀nat` otherwise.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.2, conditions (5), (6) and switching
rule (7). -/
noncomputable def reproductionNumber (p : Policy) (r₀ : Bool) (I : ℝ → ℝ) (t : ℝ) : ℝ :=
  if IsIntervening p r₀ I t then p.R₀int else p.R₀nat

/-- **Solutions of the switched system.** `(I, S)` solves the SIR model with the two-threshold
intervention policy `p` and initial relay state `r₀` if it solves the normalized SIR model with
the switched reproduction number driven by its own infected density.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.2, conditions (5), (6) and switching
rule (7). -/
def IsSwitchedSolution (p : Policy) (r₀ : Bool) (I S : ℝ → ℝ) : Prop :=
  IsSolutionWith (reproductionNumber p r₀ I) p.ρ I S

/-- **Reproduction number in a relay state.** `R₀int` in the intervention state `true` and
`R₀nat` in the state `false`.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.2, conditions (5), (6) and switching
rule (7). -/
def activeR₀ (p : Policy) (r : Bool) : ℝ := if r then p.R₀int else p.R₀nat

/-- **Equilibria of the switched system.** `(I, S)` with relay state `r` is an equilibrium if the
constant trajectory at `(I, S)`, started in relay state `r`, solves the switched system and keeps
the relay in state `r`.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.3, Proposition 1. -/
def IsSwitchedEquilibrium (p : Policy) (r : Bool) (I S : ℝ) : Prop :=
  IsSwitchedSolution p r (fun _ => I) (fun _ => S) ∧
    ∀ t, 0 ≤ t → (IsIntervening p r (fun _ => I) t ↔ r = true)

/-- **Endemic equilibria of the switched system.** The points `(I, S)` with `I > 0` that are
equilibria of the switched system in some relay state.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.3, Proposition 1. -/
def endemicEquilibria (p : Policy) : Set (ℝ × ℝ) :=
  {x | 0 < x.1 ∧ ∃ r, IsSwitchedEquilibrium p r x.1 x.2}

/-- **The switched reproduction number in a constant relay state.** If the intervention is on at
time `t` exactly when `r = true`, then `R₀(t)` is the reproduction number of the relay state
`r`.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.2, conditions (5), (6) and switching
rule (7). -/
theorem reproductionNumber_of_iff {p : Policy} {r : Bool} {I : ℝ → ℝ} {t : ℝ}
    (h : IsIntervening p r I t ↔ r = true) : reproductionNumber p r I t = activeR₀ p r := by
  unfold reproductionNumber activeR₀
  cases r <;> simp_all

/-- **Admissibility criterion for equilibria of the switched system.** `(I, S)` with relay state
`r` is an equilibrium exactly when it is an equilibrium of the flow with reproduction number
`activeR₀ p r` and the relay can stay in state `r` at `I`: `Inat < I` in the intervention state
and `I < Iint` otherwise.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.3, Proposition 1. -/
theorem isSwitchedEquilibrium_iff (p : Policy) (r : Bool) (I S : ℝ) :
    IsSwitchedEquilibrium p r I S ↔ IsEquilibrium (activeR₀ p r) p.ρ I S ∧
      (r = true → p.Inat < I) ∧ (r = false → I < p.Iint) := by
  have hrelay : ∀ t, 0 ≤ t → (IsIntervening p r (fun _ => I) t ↔
      (p.Iint ≤ I ∨ (r = true ∧ p.Inat < I))) := fun t ht => isOn_const_iff ht
  constructor
  · rintro ⟨hsol, hrel⟩
    have h0 := (hrelay 0 le_rfl).symm.trans (hrel 0 le_rfl)
    have hadm : (r = true → p.Inat < I) ∧ (r = false → I < p.Iint) := by
      refine ⟨fun hr => ?_, fun hr => ?_⟩
      · rcases h0.2 hr with h | h
        · exact p.Inat_lt_Iint.trans_le h
        · exact h.2
      · refine not_le.1 fun h => ?_
        have := h0.1 (Or.inl h)
        rw [hr] at this
        exact Bool.false_ne_true this
    have hR := reproductionNumber_of_iff (hrel 0 le_rfl)
    have e1 := (uniqueDiffWithinAt_Ici 0).eq_deriv _ (hsol.hasDerivWithinAt_infected 0 le_rfl)
      (hasDerivWithinAt_const 0 (Ici 0) I)
    have e2 := (uniqueDiffWithinAt_Ici 0).eq_deriv _ (hsol.hasDerivWithinAt_susceptible 0 le_rfl)
      (hasDerivWithinAt_const 0 (Ici 0) S)
    rw [hR] at e1 e2
    exact ⟨⟨e1, e2⟩, hadm⟩
  · rintro ⟨heq, hadm⟩
    have hrel : ∀ t, 0 ≤ t → (IsIntervening p r (fun _ => I) t ↔ r = true) := by
      intro t ht
      rw [hrelay t ht]
      cases r
      · simp only [Bool.false_eq_true, false_and, or_false, iff_false, not_le]
        exact hadm.2 rfl
      · simp only [true_and, iff_true]
        exact Or.inr (hadm.1 rfl)
    refine ⟨⟨continuousOn_const, continuousOn_const, fun t ht => ?_, fun t ht => ?_⟩, hrel⟩
    · simp only [reproductionNumber_of_iff (hrel t ht), heq.1]
      exact hasDerivWithinAt_const _ _ _
    · simp only [reproductionNumber_of_iff (hrel t ht), heq.2]
      exact hasDerivWithinAt_const _ _ _

/-- **The infection-free equilibrium of the switched system.** `(0, 1)` is an equilibrium of the
switched system with the intervention off.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.3, infection-free equilibrium (0, 1)
of the switched system. -/
theorem isSwitchedEquilibrium_infectionFree (p : Policy) : IsSwitchedEquilibrium p false 0 1 :=
  (isSwitchedEquilibrium_iff p false 0 1).2 ⟨isEquilibrium_infectionFree _ _,
    fun h => absurd h Bool.false_ne_true, fun _ => p.Inat_pos.trans p.Inat_lt_Iint⟩

/-- **Which endemic equilibria the switched system has.** A point is an endemic equilibrium of
the switched system exactly when it is `E_nat` and `I*_nat < Iint`, or it is `E_int` and
`Inat < I*_int`.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.3, equilibria (8) and Proposition 1. -/
theorem mem_endemicEquilibria_iff (p : Policy) (x : ℝ × ℝ) :
    x ∈ endemicEquilibria p ↔
      (x = endemic p.R₀nat p.ρ ∧ endemicInfected p.R₀nat p.ρ < p.Iint) ∨
        (x = endemic p.R₀int p.ρ ∧ p.Inat < endemicInfected p.R₀int p.ρ) := by
  have hnat : 1 < p.R₀nat := p.one_lt_R₀int.trans p.R₀int_lt_R₀nat
  have hint := p.one_lt_R₀int
  constructor
  · rintro ⟨hx, r, heq⟩
    rw [isSwitchedEquilibrium_iff] at heq
    obtain ⟨he, h1, h2⟩ := heq
    cases r
    · have he' : IsEquilibrium p.R₀nat p.ρ x.1 x.2 := he
      rcases (isEquilibrium_iff (zero_lt_one.trans hnat).ne' p.ρ_pos.ne').1 he' with h | h
      · exact absurd (congrArg Prod.fst h ▸ hx) (lt_irrefl 0)
      · refine Or.inl ⟨h, ?_⟩
        have := h2 rfl
        rwa [show x.1 = endemicInfected p.R₀nat p.ρ from congrArg Prod.fst h] at this
    · have he' : IsEquilibrium p.R₀int p.ρ x.1 x.2 := he
      rcases (isEquilibrium_iff (zero_lt_one.trans hint).ne' p.ρ_pos.ne').1 he' with h | h
      · exact absurd (congrArg Prod.fst h ▸ hx) (lt_irrefl 0)
      · refine Or.inr ⟨h, ?_⟩
        have := h1 rfl
        rwa [show x.1 = endemicInfected p.R₀int p.ρ from congrArg Prod.fst h] at this
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact ⟨endemicInfected_pos hnat p.ρ_pos, false, (isSwitchedEquilibrium_iff _ _ _ _).2
        ⟨isEquilibrium_endemic p.ρ (zero_lt_one.trans hnat).ne',
          fun h' => absurd h' Bool.false_ne_true, fun _ => h⟩⟩
    · exact ⟨endemicInfected_pos hint p.ρ_pos, true, (isSwitchedEquilibrium_iff _ _ _ _).2
        ⟨isEquilibrium_endemic p.ρ (zero_lt_one.trans hint).ne', fun _ => h,
          fun h' => absurd h' (by decide)⟩⟩

/-- **Comparison of the two endemic equilibria.** `E_int` has more susceptible and fewer infected
and recovered individuals than `E_nat`: `S*_nat < S*_int`, `I*_int < I*_nat` and
`1 - I*_int - S*_int < 1 - I*_nat - S*_nat`.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.3, remark after Proposition 1. -/
theorem endemic_int_compare (p : Policy) :
    endemicSusceptible p.R₀nat < endemicSusceptible p.R₀int ∧
      endemicInfected p.R₀int p.ρ < endemicInfected p.R₀nat p.ρ ∧
      1 - endemicInfected p.R₀int p.ρ - endemicSusceptible p.R₀int <
        1 - endemicInfected p.R₀nat p.ρ - endemicSusceptible p.R₀nat := by
  have h1 : 1 / p.R₀nat < 1 / p.R₀int :=
    one_div_lt_one_div_of_lt (zero_lt_one.trans p.one_lt_R₀int) p.R₀int_lt_R₀nat
  have hρ := p.ρ_pos
  have hρ1 := p.ρ_lt_one
  simp only [endemicSusceptible, endemicInfected]
  refine ⟨h1, by nlinarith, by nlinarith⟩

/-- **No endemic equilibrium.** If `I*_int < Inat` and `Iint < I*_nat` (so that
`I*_int < Inat < Iint < I*_nat`), the switched system has no endemic equilibrium.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.3, Proposition 1. -/
theorem endemicEquilibria_eq_empty (p : Policy) (h₁ : endemicInfected p.R₀int p.ρ < p.Inat)
    (h₂ : p.Iint < endemicInfected p.R₀nat p.ρ) : endemicEquilibria p = ∅ := by
  ext x
  simp only [mem_endemicEquilibria_iff, mem_empty_iff_false, iff_false, not_or, not_and]
  exact ⟨fun _ h => absurd h₂ (not_lt.2 h.le), fun _ h => absurd h₁ (not_lt.2 h.le)⟩

/-- **Only the endemic equilibrium without intervention.** If `I*_int < Inat` and
`I*_nat < Iint`, the only endemic equilibrium of the switched system is `E_nat`.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.3, Proposition 1. -/
theorem endemicEquilibria_eq_nat (p : Policy) (h₁ : endemicInfected p.R₀int p.ρ < p.Inat)
    (h₂ : endemicInfected p.R₀nat p.ρ < p.Iint) :
    endemicEquilibria p = {endemic p.R₀nat p.ρ} := by
  ext x
  simp only [mem_endemicEquilibria_iff, mem_singleton_iff]
  exact ⟨fun h => h.elim And.left fun h' => absurd h₁ (not_lt.2 h'.2.le),
    fun h => Or.inl ⟨h, h₂⟩⟩

/-- **Only the endemic equilibrium under intervention.** If `Inat < I*_int` and
`Iint < I*_nat`, the only endemic equilibrium of the switched system is `E_int`.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.3, Proposition 1. -/
theorem endemicEquilibria_eq_int (p : Policy) (h₁ : p.Inat < endemicInfected p.R₀int p.ρ)
    (h₂ : p.Iint < endemicInfected p.R₀nat p.ρ) :
    endemicEquilibria p = {endemic p.R₀int p.ρ} := by
  ext x
  simp only [mem_endemicEquilibria_iff, mem_singleton_iff]
  exact ⟨fun h => h.elim (fun h' => absurd h₂ (not_lt.2 h'.2.le)) And.left,
    fun h => Or.inr ⟨h, h₁⟩⟩

/-- **Bistability.** If `Inat < I*_int` and `I*_nat < Iint` (so that
`Inat < I*_int < I*_nat < Iint`), the switched system has exactly the two endemic equilibria
`E_nat` and `E_int`, and they are distinct.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.3, Proposition 1. -/
theorem endemicEquilibria_eq_pair (p : Policy) (h₁ : p.Inat < endemicInfected p.R₀int p.ρ)
    (h₂ : endemicInfected p.R₀nat p.ρ < p.Iint) :
    endemicEquilibria p = {endemic p.R₀nat p.ρ, endemic p.R₀int p.ρ} ∧
      endemic p.R₀nat p.ρ ≠ endemic p.R₀int p.ρ := by
  refine ⟨?_, fun h => ?_⟩
  · ext x
    simp only [mem_endemicEquilibria_iff, mem_insert_iff, mem_singleton_iff]
    exact ⟨fun h => h.elim (fun h' => Or.inl h'.1) fun h' => Or.inr h'.1,
      fun h => h.elim (fun h' => Or.inl ⟨h', h₂⟩) fun h' => Or.inr ⟨h', h₁⟩⟩
  · have := congrArg Prod.snd h
    simp only [endemic] at this
    exact absurd this (endemic_int_compare p).1.ne

/-! ### Stability of the endemic equilibria of the switched system -/

/-- **Stability of `E_nat` in the switched system.** If `I*_nat < Iint`, then for every `ε > 0`
there is `δ > 0` such that every solution of the switched system with the intervention initially
off that starts within `δ` of `E_nat` stays within `ε` of `E_nat` for all `t ≥ 0`.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.3, Proposition 1. -/
theorem lyapunovStable_nat (p : Policy) (h : endemicInfected p.R₀nat p.ρ < p.Iint) :
    ∀ ε > 0, ∃ δ > 0, ∀ I S : ℝ → ℝ, IsSwitchedSolution p false I S →
      dist (I 0, S 0) (endemic p.R₀nat p.ρ) < δ →
      ∀ t, 0 ≤ t → dist (I t, S t) (endemic p.R₀nat p.ρ) < ε := by
  intro ε hε
  obtain ⟨δ, hδ, hst⟩ := exists_forall_dist_lt (p.one_lt_R₀int.trans p.R₀int_lt_R₀nat)
    p.ρ_pos (lt_min hε (sub_pos.2 h))
  refine ⟨δ, hδ, fun I S hsol h0 t ht => ?_⟩
  refine (hst _ I S hsol h0 (fun s _ hball => ?_) t ht).trans_le (min_le_left _ _)
  have hoff : ¬ IsIntervening p false I s := not_isOn_false_of_forall_lt fun u hu => by
    have h1 := (abs_lt.1 (abs_sub_lt_of_dist_lt (hball u hu)).1).2
    have h2 := min_le_right ε (p.Iint - endemicInfected p.R₀nat p.ρ)
    simp only [endemic] at h1
    linarith
  simp [reproductionNumber, hoff]

/-- **Stability of `E_int` in the switched system.** If `Inat < I*_int`, then for every `ε > 0`
there is `δ > 0` such that every solution of the switched system with the intervention initially
on that starts within `δ` of `E_int` stays within `ε` of `E_int` for all `t ≥ 0`.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.3, Proposition 1. -/
theorem lyapunovStable_int (p : Policy) (h : p.Inat < endemicInfected p.R₀int p.ρ) :
    ∀ ε > 0, ∃ δ > 0, ∀ I S : ℝ → ℝ, IsSwitchedSolution p true I S →
      dist (I 0, S 0) (endemic p.R₀int p.ρ) < δ →
      ∀ t, 0 ≤ t → dist (I t, S t) (endemic p.R₀int p.ρ) < ε := by
  intro ε hε
  obtain ⟨δ, hδ, hst⟩ := exists_forall_dist_lt p.one_lt_R₀int p.ρ_pos
    (lt_min hε (sub_pos.2 h))
  refine ⟨δ, hδ, fun I S hsol h0 t ht => ?_⟩
  refine (hst _ I S hsol h0 (fun s _ hball => ?_) t ht).trans_le (min_le_left _ _)
  have hon : IsIntervening p true I s := isOn_true_of_forall_lt fun u hu => by
    have h1 := (abs_lt.1 (abs_sub_lt_of_dist_lt (hball u hu)).1).1
    have h2 := min_le_right ε (endemicInfected p.R₀int p.ρ - p.Inat)
    simp only [endemic] at h1
    linarith
  simp [reproductionNumber, hon]

/-- **Attractivity of `E_nat` in the switched system.** If `I*_nat < Iint`, there is `δ > 0` such
that every solution of the switched system with the intervention initially off that starts
within `δ` of `E_nat` never starts the intervention and converges to `E_nat`.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.3, Proposition 1. -/
theorem tendsto_nat (p : Policy) (h : endemicInfected p.R₀nat p.ρ < p.Iint) :
    ∃ δ > 0, ∀ I S : ℝ → ℝ, IsSwitchedSolution p false I S →
      dist (I 0, S 0) (endemic p.R₀nat p.ρ) < δ →
      (∀ t, 0 ≤ t → ¬ IsIntervening p false I t) ∧
        Tendsto (fun t => (I t, S t)) atTop (𝓝 (endemic p.R₀nat p.ρ)) := by
  have hR := p.one_lt_R₀int.trans p.R₀int_lt_R₀nat
  have hi := endemicInfected_pos hR p.ρ_pos
  have hs := endemicSusceptible_pos (zero_lt_one.trans hR)
  obtain ⟨δ, hδ, hst⟩ := exists_forall_dist_lt hR p.ρ_pos (sub_pos.2 h)
  have hoff : ∀ (I S : ℝ → ℝ) (s : ℝ), (∀ u ∈ Icc 0 s, dist (I u, S u) (endemic p.R₀nat p.ρ) <
      p.Iint - endemicInfected p.R₀nat p.ρ) → ¬ IsIntervening p false I s :=
    fun I S s hball => not_isOn_false_of_forall_lt fun u hu => by
      have h1 := (abs_lt.1 (abs_sub_lt_of_dist_lt (hball u hu)).1).2
      simp only [endemic] at h1
      linarith
  refine ⟨min δ (min (endemicInfected p.R₀nat p.ρ) (endemicSusceptible p.R₀nat)),
    lt_min hδ (lt_min hi hs), fun I S hsol h0 => ?_⟩
  have hball := hst _ I S hsol (h0.trans_le (min_le_left _ _)) fun s _ hb => by
    simp [reproductionNumber, hoff I S s hb]
  have hoff' : ∀ t, 0 ≤ t → ¬ IsIntervening p false I t := fun t _ =>
    hoff I S t fun u hu => hball u hu.1
  have h0' := abs_sub_lt_of_dist_lt (h0.trans_le (min_le_right _ _))
  simp only [endemic] at h0'
  have hI0 : 0 < I 0 := by
    linarith [(abs_lt.1 h0'.1).1, min_le_left (endemicInfected p.R₀nat p.ρ)
      (endemicSusceptible p.R₀nat)]
  have hS0 : 0 < S 0 := by
    linarith [(abs_lt.1 h0'.2).1, min_le_right (endemicInfected p.R₀nat p.ρ)
      (endemicSusceptible p.R₀nat)]
  refine ⟨hoff', ?_⟩
  have hsol' : IsSolutionWith (fun _ => p.R₀nat) p.ρ I S :=
    hsol.congr_rate fun t ht => by simp [reproductionNumber, hoff' t ht]
  exact hsol'.tendsto_endemic hR p.ρ_pos hI0 hS0

/-- **Attractivity of `E_int` in the switched system.** If `Inat < I*_int`, there is `δ > 0` such
that every solution of the switched system with the intervention initially on that starts
within `δ` of `E_int` never revokes the intervention and converges to `E_int`.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.3, Proposition 1. -/
theorem tendsto_int (p : Policy) (h : p.Inat < endemicInfected p.R₀int p.ρ) :
    ∃ δ > 0, ∀ I S : ℝ → ℝ, IsSwitchedSolution p true I S →
      dist (I 0, S 0) (endemic p.R₀int p.ρ) < δ →
      (∀ t, 0 ≤ t → IsIntervening p true I t) ∧
        Tendsto (fun t => (I t, S t)) atTop (𝓝 (endemic p.R₀int p.ρ)) := by
  have hR := p.one_lt_R₀int
  have hi := endemicInfected_pos hR p.ρ_pos
  have hs := endemicSusceptible_pos (zero_lt_one.trans hR)
  obtain ⟨δ, hδ, hst⟩ := exists_forall_dist_lt hR p.ρ_pos (sub_pos.2 h)
  have hon : ∀ (I S : ℝ → ℝ) (s : ℝ), (∀ u ∈ Icc 0 s, dist (I u, S u) (endemic p.R₀int p.ρ) <
      endemicInfected p.R₀int p.ρ - p.Inat) → IsIntervening p true I s :=
    fun I S s hball => isOn_true_of_forall_lt fun u hu => by
      have h1 := (abs_lt.1 (abs_sub_lt_of_dist_lt (hball u hu)).1).1
      simp only [endemic] at h1
      linarith
  refine ⟨min δ (min (endemicInfected p.R₀int p.ρ) (endemicSusceptible p.R₀int)),
    lt_min hδ (lt_min hi hs), fun I S hsol h0 => ?_⟩
  have hball := hst _ I S hsol (h0.trans_le (min_le_left _ _)) fun s _ hb => by
    simp [reproductionNumber, hon I S s hb]
  have hon' : ∀ t, 0 ≤ t → IsIntervening p true I t := fun t _ =>
    hon I S t fun u hu => hball u hu.1
  have h0' := abs_sub_lt_of_dist_lt (h0.trans_le (min_le_right _ _))
  simp only [endemic] at h0'
  have hI0 : 0 < I 0 := by
    linarith [(abs_lt.1 h0'.1).1, min_le_left (endemicInfected p.R₀int p.ρ)
      (endemicSusceptible p.R₀int)]
  have hS0 : 0 < S 0 := by
    linarith [(abs_lt.1 h0'.2).1, min_le_right (endemicInfected p.R₀int p.ρ)
      (endemicSusceptible p.R₀int)]
  refine ⟨hon', ?_⟩
  have hsol' : IsSolutionWith (fun _ => p.R₀int) p.ρ I S :=
    hsol.congr_rate fun t ht => by simp [reproductionNumber, hon' t ht]
  exact hsol'.tendsto_endemic hR p.ρ_pos hI0 hS0

/-- **Every endemic equilibrium of the switched system is stable.** For every endemic equilibrium
`x` of the switched system there is a relay state `r` such that `x` with relay state `r` is an
equilibrium, every solution started in relay state `r` close to `x` stays close to `x`, and every
solution started in relay state `r` close enough to `x` converges to `x`.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.3, Proposition 1. -/
theorem stable_of_mem_endemicEquilibria (p : Policy) {x : ℝ × ℝ} (hx : x ∈ endemicEquilibria p) :
    ∃ r, IsSwitchedEquilibrium p r x.1 x.2 ∧
      (∀ ε > 0, ∃ δ > 0, ∀ I S : ℝ → ℝ, IsSwitchedSolution p r I S →
        dist (I 0, S 0) x < δ → ∀ t, 0 ≤ t → dist (I t, S t) x < ε) ∧
      ∃ δ > 0, ∀ I S : ℝ → ℝ, IsSwitchedSolution p r I S → dist (I 0, S 0) x < δ →
        Tendsto (fun t => (I t, S t)) atTop (𝓝 x) := by
  rcases (mem_endemicEquilibria_iff p x).1 hx with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · obtain ⟨δ, hδ, hδ'⟩ := tendsto_nat p h
    refine ⟨false, ?_, lyapunovStable_nat p h, δ, hδ, fun I S hs h0 => (hδ' I S hs h0).2⟩
    exact (isSwitchedEquilibrium_iff _ _ _ _).2 ⟨isEquilibrium_endemic p.ρ
      (zero_lt_one.trans (p.one_lt_R₀int.trans p.R₀int_lt_R₀nat)).ne',
      fun h' => absurd h' Bool.false_ne_true, fun _ => h⟩
  · obtain ⟨δ, hδ, hδ'⟩ := tendsto_int p h
    refine ⟨true, ?_, lyapunovStable_int p h, δ, hδ, fun I S hs h0 => (hδ' I S hs h0).2⟩
    exact (isSwitchedEquilibrium_iff _ _ _ _).2 ⟨isEquilibrium_endemic p.ρ
      (zero_lt_one.trans p.one_lt_R₀int).ne', fun _ => h,
      fun h' => absurd h' (by decide)⟩

/-- **Endemic equilibria of the SIR model with a two-threshold intervention switch.** Take a
two-threshold intervention policy: `0 < ρ < 1`, basic reproduction numbers `R₀nat > R₀int > 1`
without and with intervention, and thresholds `0 < Inat < Iint < 1`. The switched system follows
`I' = R₀ S I - I`, `S' = -R₀ S I - ρ S + ρ` (right derivatives at every `t ≥ 0`, with `I` and `S`
continuous), where `R₀` is `R₀int` while the intervention is on and `R₀nat` otherwise. The
intervention starts when `I` reaches `Iint` and is revoked when `I` falls to `Inat`. An
equilibrium is a point `(I, S)` with a relay state whose constant trajectory solves the system
and keeps that state; it is endemic when `I > 0`. Write `E_nat = (I*_nat, S*_nat)` and
`E_int = (I*_int, S*_int)` for the endemic equilibria `((1 - 1/R₀) ρ, 1/R₀)` of the flows with
constant `R₀ = R₀nat` and `R₀ = R₀int`. Then:

* `(0, 1)` is an equilibrium with the intervention off, and the linearization of the flow with
  `R₀ = R₀nat` there has the eigenvalue `R₀nat - 1 > 0`, with eigenvector
  `(R₀nat - 1 + ρ, -R₀nat) ≠ 0`, and the eigenvalue `-ρ < 0`, with eigenvector `(0, 1)`: a saddle;
* there is no endemic equilibrium if `I*_int < Inat` and `Iint < I*_nat`;
* `E_nat` is the only one if `I*_int < Inat` and `I*_nat < Iint`;
* `E_int` is the only one if `Inat < I*_int` and `Iint < I*_nat`;
* `E_nat` and `E_int` are the two endemic equilibria, and they differ, if `Inat < I*_int` and
  `I*_nat < Iint`;
* every endemic equilibrium `x` is stable in a relay state `r` that it is an equilibrium with:
  for every `ε > 0` there is `δ > 0` such that each solution started in state `r` within `δ` of
  `x` stays within `ε` of `x` for all `t ≥ 0`, and each solution started in state `r` close
  enough to `x` converges to `x`;
* `E_int` has more susceptible and fewer infected and recovered individuals than `E_nat`:
  `S*_nat < S*_int`, `I*_int < I*_nat` and `1 - I*_int - S*_int < 1 - I*_nat - S*_nat`.

Distances are the larger of the two coordinate distances.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.3: the saddle `(0, 1)`,
Proposition 1, and the remark after it. -/
theorem switchedSystem_equilibria (p : Policy) :
    (IsSwitchedEquilibrium p false 0 1 ∧
      jacobian p.R₀nat p.ρ 0 1 *ᵥ ![p.R₀nat - 1 + p.ρ, -p.R₀nat] =
        (p.R₀nat - 1) • ![p.R₀nat - 1 + p.ρ, -p.R₀nat] ∧
      ![p.R₀nat - 1 + p.ρ, -p.R₀nat] ≠ 0 ∧ 0 < p.R₀nat - 1 ∧
      jacobian p.R₀nat p.ρ 0 1 *ᵥ ![0, 1] = (-p.ρ) • ![0, 1] ∧ -p.ρ < 0) ∧
    (endemicInfected p.R₀int p.ρ < p.Inat → p.Iint < endemicInfected p.R₀nat p.ρ →
      endemicEquilibria p = ∅) ∧
    (endemicInfected p.R₀int p.ρ < p.Inat → endemicInfected p.R₀nat p.ρ < p.Iint →
      endemicEquilibria p = {endemic p.R₀nat p.ρ}) ∧
    (p.Inat < endemicInfected p.R₀int p.ρ → p.Iint < endemicInfected p.R₀nat p.ρ →
      endemicEquilibria p = {endemic p.R₀int p.ρ}) ∧
    (p.Inat < endemicInfected p.R₀int p.ρ → endemicInfected p.R₀nat p.ρ < p.Iint →
      endemicEquilibria p = {endemic p.R₀nat p.ρ, endemic p.R₀int p.ρ} ∧
        endemic p.R₀nat p.ρ ≠ endemic p.R₀int p.ρ) ∧
    (∀ x ∈ endemicEquilibria p, ∃ r, IsSwitchedEquilibrium p r x.1 x.2 ∧
      (∀ ε > 0, ∃ δ > 0, ∀ I S : ℝ → ℝ, IsSwitchedSolution p r I S →
        dist (I 0, S 0) x < δ → ∀ t, 0 ≤ t → dist (I t, S t) x < ε) ∧
      ∃ δ > 0, ∀ I S : ℝ → ℝ, IsSwitchedSolution p r I S → dist (I 0, S 0) x < δ →
        Tendsto (fun t => (I t, S t)) atTop (𝓝 x)) ∧
    (endemicSusceptible p.R₀nat < endemicSusceptible p.R₀int ∧
      endemicInfected p.R₀int p.ρ < endemicInfected p.R₀nat p.ρ ∧
      1 - endemicInfected p.R₀int p.ρ - endemicSusceptible p.R₀int <
        1 - endemicInfected p.R₀nat p.ρ - endemicSusceptible p.R₀nat) := by
  have hnat : 1 < p.R₀nat := p.one_lt_R₀int.trans p.R₀int_lt_R₀nat
  refine ⟨⟨isSwitchedEquilibrium_infectionFree p, jacobian_infectionFree_mulVec_unstable _ _,
    fun h => ?_, by linarith, jacobian_infectionFree_mulVec_stable _ _, by linarith [p.ρ_pos]⟩,
    fun h₁ h₂ => endemicEquilibria_eq_empty p h₁ h₂, fun h₁ h₂ => endemicEquilibria_eq_nat p h₁ h₂,
    fun h₁ h₂ => endemicEquilibria_eq_int p h₁ h₂, fun h₁ h₂ => endemicEquilibria_eq_pair p h₁ h₂,
    fun _ hx => stable_of_mem_endemicEquilibria p hx, endemic_int_compare p⟩
  have h1 : p.R₀nat = 0 := by simpa using congrFun h 1
  linarith

/-- **The switched system keeps the domain invariant.** For a policy `p`, every solution of the
switched system that starts in `I, S ≥ 0`, `I + S ≤ 1` stays there for all `t ≥ 0`.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous response
to intervention policy*, arXiv:2103.07989 (2021), Section 2.2, invariant domain of the switched
system. -/
theorem IsSwitchedSolution.mapsTo_domain {p : Policy} {r₀ : Bool} {I S : ℝ → ℝ}
    (h : IsSwitchedSolution p r₀ I S) (hI0 : 0 ≤ I 0) (hS0 : 0 ≤ S 0) (h10 : I 0 + S 0 ≤ 1) :
    ∀ t, 0 ≤ t → 0 ≤ I t ∧ 0 ≤ S t ∧ I t + S t ≤ 1 :=
  IsSolutionWith.mapsTo_domain h p.ρ_pos p.ρ_lt_one.le (K := p.R₀nat) (fun t _ => by
    have h1 := p.one_lt_R₀int
    have h2 := p.R₀int_lt_R₀nat
    unfold reproductionNumber
    split_ifs <;> exact abs_le.2 ⟨by linarith, by linarith⟩) hI0 hS0 h10

end Domains.Biology.Epidemiology.TwoThresholdInterventionSIR
