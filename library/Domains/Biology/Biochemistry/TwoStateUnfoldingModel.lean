/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp

/-!
# Two-state unimolecular unfolding equilibrium

In ideal dilute solution a macromolecule is either native or unfolded. The standard unfolding
enthalpy and entropy determine the Gibbs free-energy difference, hence the ratio of unfolded to
native populations. Relative to the native baseline, only the unfolded fraction contributes to
excess enthalpy. The excess heat capacity is the temperature derivative of this excess enthalpy.

## References

* J. Seelig and A. Seelig, *Protein unfolding—thermodynamic perspectives and unfolding models*,
  International Journal of Molecular Sciences 24(6), 5457 (2023),
  [doi:10.3390/ijms24065457](https://doi.org/10.3390/ijms24065457), §2.1 and §2.2.1.
* P. Masson and S. Lushchekina, *Conformational stability and denaturation processes of proteins
  investigated by electrophoresis under extreme conditions*, Molecules 27(20), 6861 (2022),
  [doi:10.3390/molecules27206861](https://doi.org/10.3390/molecules27206861), §4 and §6.1.
-/

@[expose] public section

noncomputable section

open Set

namespace Domains.Biology.Biochemistry

/-- The ideal dilute-solution two-state unimolecular unfolding equilibrium $N\rightleftharpoons U$
has a positive molar gas constant $R$ and standard unfolding enthalpy and entropy functions
$\Delta H^\circ$ and $\Delta S^\circ$, each continuously differentiable for $T>0$. The functions are
represented by real functions whose values outside the positive-temperature domain do not specify
physical data. Use the same energy units for $R$, enthalpy and free energy.

Source: Seelig and Seelig (2023), §2.2.1; Masson and Lushchekina (2022), §4 and §6.1. -/
structure TwoStateUnfoldingModel where
  /-- The molar gas constant $R$. -/
  gasConstant : ℝ
  /-- Positivity of the molar gas constant. -/
  gasConstant_pos : 0 < gasConstant
  /-- The standard unfolding enthalpy $\Delta H^\circ(T)$. -/
  enthalpy : ℝ → ℝ
  /-- The standard unfolding entropy $\Delta S^\circ(T)$. -/
  entropy : ℝ → ℝ
  /-- The unfolding enthalpy is continuously differentiable at positive temperatures. -/
  contDiffOn_enthalpy : ContDiffOn ℝ 1 enthalpy (Ioi 0)
  /-- The unfolding entropy is continuously differentiable at positive temperatures. -/
  contDiffOn_entropy : ContDiffOn ℝ 1 entropy (Ioi 0)

namespace TwoStateUnfoldingModel

variable (M : TwoStateUnfoldingModel)

/-- The standard unfolding free energy at $T>0$ is $\Delta H^\circ(T)-T\,\Delta S^\circ(T)$.
Source: Masson and Lushchekina (2022), Eq. (22). -/
def freeEnergy (T : ℝ) : ℝ := M.enthalpy T - T * M.entropy T

/-- The equilibrium constant at $T>0$ is $\exp(-\Delta G^\circ(T)/(RT))$.
Source: Seelig and Seelig (2023), Eq. (7); Masson and Lushchekina (2022), Eq. (4). -/
def equilibriumConstant (T : ℝ) : ℝ := Real.exp (-M.freeEnergy T / (M.gasConstant * T))

/-- The equilibrium constant is strictly positive. The exponential formula has this property
also for its formal extension to all real $T$. Source: Seelig and Seelig (2023), Eq. (7). -/
theorem equilibriumConstant_pos (T : ℝ) : 0 < M.equilibriumConstant T := Real.exp_pos _

/-- The fraction of unfolded molecules at $T>0$ is $\Theta_U=K_{NU}/(1+K_{NU})$.
Source: Seelig and Seelig (2023), Eq. (11). -/
def unfoldedFraction (T : ℝ) : ℝ := M.equilibriumConstant T / (1 + M.equilibriumConstant T)

/-- The fraction of native molecules at $T>0$ is $1/(1+K_{NU})$; the two populations exhaust the
model. Source: Seelig and Seelig (2023), Eqs. (4), (11). -/
def nativeFraction (T : ℝ) : ℝ := 1 / (1 + M.equilibriumConstant T)

/-- The unfolded fraction is strictly between zero and one, including for the formal extension
of the formula to all real $T$. Source: Seelig and Seelig (2023), Eq. (11). -/
theorem unfoldedFraction_mem_Ioo (T : ℝ) : M.unfoldedFraction T ∈ Ioo 0 1 := by
  have hK := M.equilibriumConstant_pos T
  have hden : 0 < 1 + M.equilibriumConstant T := add_pos zero_lt_one hK
  exact ⟨div_pos hK hden, (div_lt_one hden).2 (lt_one_add _)⟩

/-- After normalizing the total concentration to one, the two state concentrations are
$K_{NU}/(1+K_{NU})$ and $1/(1+K_{NU})$. Their sum is one and their ratio (unfolded over native)
is $K_{NU}$. The identities hold wherever the formula is evaluated.
Source: Seelig and Seelig (2023), Eqs. (4), (11). -/
theorem equilibriumPopulation_spec (T : ℝ) :
    M.unfoldedFraction T + M.nativeFraction T = 1 ∧
      M.unfoldedFraction T / M.nativeFraction T = M.equilibriumConstant T := by
  have hden : 0 < 1 + M.equilibriumConstant T := add_pos zero_lt_one (M.equilibriumConstant_pos T)
  constructor
  · unfold unfoldedFraction nativeFraction
    rw [← add_div, add_comm (M.equilibriumConstant T), div_self hden.ne']
  · unfold unfoldedFraction nativeFraction
    field_simp [hden.ne']

/-- The constant heat-capacity-change assumption says that the fixed difference $c=C_p^U-C_p^N$
is the derivative of standard unfolding enthalpy, and $c/T$ is the derivative of standard unfolding
entropy, for every $T>0$. There is no sign restriction on $c$.
Source: Seelig and Seelig (2023), Eqs. (8)–(9); Masson and Lushchekina (2022), Eq. (25). -/
def HasConstantHeatCapacityChange (c : ℝ) : Prop :=
  ∀ T > 0, HasDerivAt M.enthalpy c T ∧ HasDerivAt M.entropy (c / T) T

/-- In the $\Delta C_p=0$ (van 't Hoff) specialization, the standard unfolding enthalpy and entropy
are constant on positive temperatures. No melting midpoint is assumed.
Source: Seelig and Seelig (2023), §2.2.1, Eqs. (8)–(9) with $\Delta C_p=0$. -/
theorem enthalpy_entropy_constant_of_zero (h : M.HasConstantHeatCapacityChange 0) :
    ∃ H S : ℝ, ∀ T > 0, M.enthalpy T = H ∧ M.entropy T = S := by
  have hconn := (convex_Ioi (0 : ℝ)).isPreconnected
  obtain ⟨H, hH⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero hconn
    M.contDiffOn_enthalpy.differentiableOn_one (fun t ht => (h t ht).1.deriv)
  obtain ⟨S, hS⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero hconn
    M.contDiffOn_entropy.differentiableOn_one (fun t ht => by simpa using (h t ht).2.deriv)
  exact ⟨H, S, fun T hT => ⟨hH T hT, hS T hT⟩⟩

/-- Relative to the native baseline the excess enthalpy at $T>0$ is
$\Delta H_{\mathrm{ex}}(T)=\Theta_U(T)\Delta H^\circ(T)$.
Source: Seelig and Seelig (2023), Eqs. (12), (15). -/
def excessEnthalpy (T : ℝ) : ℝ := M.unfoldedFraction T * M.enthalpy T

/-- The excess enthalpy is differentiable at each positive absolute temperature, since the
standard unfolding enthalpy and entropy are continuously differentiable there and both denominators
in the unfolded fraction are nonzero. This justifies the derivative in Seelig and Seelig (2023),
Eq. (12). -/
theorem differentiableAt_excessEnthalpy (T : ℝ) (hT : 0 < T) :
    DifferentiableAt ℝ M.excessEnthalpy T := by
  have hH := (M.contDiffOn_enthalpy.differentiableOn_one T hT).differentiableAt (Ioi_mem_nhds hT)
  have hS := (M.contDiffOn_entropy.differentiableOn_one T hT).differentiableAt (Ioi_mem_nhds hT)
  have hG : DifferentiableAt ℝ M.freeEnergy T := hH.sub (differentiableAt_id.mul hS)
  have hRT : DifferentiableAt ℝ (fun t => M.gasConstant * t) T :=
    (differentiableAt_const M.gasConstant).mul differentiableAt_id
  have hK : DifferentiableAt ℝ M.equilibriumConstant T :=
    (hG.neg.div hRT (mul_ne_zero M.gasConstant_pos.ne' hT.ne')).exp
  have hden : 0 < 1 + M.equilibriumConstant T := add_pos zero_lt_one (M.equilibriumConstant_pos T)
  have hθ : DifferentiableAt ℝ M.unfoldedFraction T :=
    hK.div ((differentiableAt_const (1 : ℝ)).add hK) hden.ne'
  exact hθ.mul hH

/-- The native-baseline excess heat capacity at $T>0$ is the temperature derivative of
$\Theta_U(T)\Delta H^\circ(T)$. Source: Seelig and Seelig (2023), Eq. (12). -/
def excessHeatCapacity (T : ℝ) : ℝ := deriv M.excessEnthalpy T

end TwoStateUnfoldingModel

end Domains.Biology.Biochemistry
