/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Two-state unimolecular unfolding equilibrium

In ideal dilute solution a macromolecule is either native or unfolded. The standard unfolding
enthalpy and entropy determine the Gibbs free-energy difference, hence the ratio of unfolded to
native populations. Relative to the native baseline, only the unfolded fraction contributes to
excess enthalpy. The excess heat capacity is the temperature derivative of this excess enthalpy.

When the heat-capacity change vanishes, the unfolding enthalpy and entropy are constant. The van 't
Hoff equation then integrates in closed form, and the melting temperature and the slope of the
unfolded fraction there are explicit.

## References

* J. Seelig and A. Seelig, *Protein unfolding—thermodynamic perspectives and unfolding models*,
  International Journal of Molecular Sciences 24(6), 5457 (2023),
  [doi:10.3390/ijms24065457](https://doi.org/10.3390/ijms24065457), §2.1 and §2.2.1.
* P. Masson and S. Lushchekina, *Conformational stability and denaturation processes of proteins
  investigated by electrophoresis under extreme conditions*, Molecules 27(20), 6861 (2022),
  [doi:10.3390/molecules27206861](https://doi.org/10.3390/molecules27206861), §4 and §6.1.
* A. Tokmakoff, *Concepts in Biophysical Chemistry*, LibreTexts, Section 18.2 "Two-State
  Thermodynamics".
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

/-- The fraction of unfolded molecules at $T>0$ is $\Theta_U=K_{NU}/(1+K_{NU})$.
Source: Seelig and Seelig (2023), Eq. (11). -/
def unfoldedFraction (T : ℝ) : ℝ := M.equilibriumConstant T / (1 + M.equilibriumConstant T)

/-- The fraction of native molecules at $T>0$ is $1/(1+K_{NU})$; the two populations exhaust the
model. Source: Seelig and Seelig (2023), Eqs. (4), (11). -/
def nativeFraction (T : ℝ) : ℝ := 1 / (1 + M.equilibriumConstant T)

/-- The unfolded fraction is strictly between zero and one, including for the formal extension
of the formula to all real $T$. Source: Seelig and Seelig (2023), Eq. (11). -/
theorem unfoldedFraction_mem_Ioo (T : ℝ) : M.unfoldedFraction T ∈ Ioo 0 1 := by
  have hK : 0 < M.equilibriumConstant T := Real.exp_pos _
  have hden : 0 < 1 + M.equilibriumConstant T := add_pos zero_lt_one hK
  exact ⟨div_pos hK hden, (div_lt_one hden).2 (lt_one_add _)⟩

/-- After normalizing the total concentration to one, the two state concentrations are
$K_{NU}/(1+K_{NU})$ and $1/(1+K_{NU})$. Their sum is one and their ratio (unfolded over native)
is $K_{NU}$. The identities hold wherever the formula is evaluated.
Source: Seelig and Seelig (2023), Eqs. (4), (11). -/
theorem equilibriumPopulation_spec (T : ℝ) :
    M.unfoldedFraction T + M.nativeFraction T = 1 ∧
      M.unfoldedFraction T / M.nativeFraction T = M.equilibriumConstant T := by
  have hden : 0 < 1 + M.equilibriumConstant T := add_pos zero_lt_one (Real.exp_pos _)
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

section VantHoff

variable {M} {H S T : ℝ}

private theorem log_equilibriumConstant_eq (hHS : ∀ T > 0, M.enthalpy T = H ∧ M.entropy T = S)
    (hT : 0 < T) :
    Real.log (M.equilibriumConstant T) = -(H / M.gasConstant) * T⁻¹ + S / M.gasConstant := by
  have hR := M.gasConstant_pos.ne'
  have hT' := hT.ne'
  rw [equilibriumConstant, Real.log_exp, freeEnergy, (hHS T hT).1, (hHS T hT).2]
  field_simp
  ring

private theorem hasDerivAt_log_equilibriumConstant
    (hHS : ∀ T > 0, M.enthalpy T = H ∧ M.entropy T = S) (hT : 0 < T) :
    HasDerivAt (fun t => Real.log (M.equilibriumConstant t)) (H / (M.gasConstant * T ^ 2)) T := by
  have hval : -(H / M.gasConstant) * -(T ^ 2)⁻¹ = H / (M.gasConstant * T ^ 2) := by
    rw [neg_mul_neg, ← div_eq_mul_inv, div_div]
  have hderiv := ((hasDerivAt_inv hT.ne').const_mul (-(H / M.gasConstant))).add_const
    (S / M.gasConstant)
  rw [hval] at hderiv
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hT] with t ht using log_equilibriumConstant_eq hHS ht

private theorem hasDerivAt_unfoldedFraction
    (hHS : ∀ T > 0, M.enthalpy T = H ∧ M.entropy T = S) (hT : 0 < T) :
    HasDerivAt M.unfoldedFraction
      (M.unfoldedFraction T * (1 - M.unfoldedFraction T) * (H / (M.gasConstant * T ^ 2))) T := by
  have hpos : ∀ t, 0 < M.equilibriumConstant t := fun t => Real.exp_pos _
  have hden : 1 + M.equilibriumConstant T ≠ 0 := (add_pos zero_lt_one (hpos T)).ne'
  have hK : HasDerivAt M.equilibriumConstant
      (M.equilibriumConstant T * (H / (M.gasConstant * T ^ 2))) T := by
    simpa only [Real.exp_log (hpos _)] using (hasDerivAt_log_equilibriumConstant hHS hT).exp
  refine (hK.div (hK.const_add 1) hden).congr_deriv ?_
  unfold unfoldedFraction
  field_simp

private theorem equilibriumConstant_eq_mul_exp
    (hHS : ∀ T > 0, M.enthalpy T = H ∧ M.entropy T = S) {Tref : ℝ} (hT : 0 < T)
    (hTref : 0 < Tref) :
    M.equilibriumConstant T = M.equilibriumConstant Tref *
      Real.exp (-(H / M.gasConstant) * (1 / T - 1 / Tref)) := by
  have hpos : ∀ t, 0 < M.equilibriumConstant t := fun t => Real.exp_pos _
  rw [← Real.exp_log (hpos T), ← Real.exp_log (hpos Tref), ← Real.exp_add,
    log_equilibriumConstant_eq hHS hT, log_equilibriumConstant_eq hHS hTref]
  congr 1
  ring

private theorem equilibriumConstant_eq_one_iff (hT : 0 < T) :
    M.equilibriumConstant T = 1 ↔ M.freeEnergy T = 0 := by
  rw [equilibriumConstant, Real.exp_eq_one_iff, div_eq_zero_iff, neg_eq_zero,
    or_iff_left (mul_pos M.gasConstant_pos hT).ne']

end VantHoff

/-- **The van 't Hoff equation and the melting temperature.** Suppose that $\Delta C_p=0$. Then the
standard unfolding enthalpy and entropy have constant values $\Delta H^\circ$ and $\Delta S^\circ$
at positive temperatures, and the following hold. A *midpoint* is a temperature $T>0$ with
$\Theta_U(T)=1/2$.

1. For every $T>0$, the derivative of $\ln K_{NU}$ at $T$ is $\Delta H^\circ/(RT^2)$, and that of
   $\Theta_U$ is $\Theta_U(T)(1-\Theta_U(T))\,\Delta H^\circ/(RT^2)$. For all $T>0$ and
   $T_{\mathrm{ref}}>0$,
   $K_{NU}(T)=K_{NU}(T_{\mathrm{ref}})\exp(-(\Delta H^\circ/R)(1/T-1/T_{\mathrm{ref}}))$.
2. A temperature $T>0$ is a midpoint if and only if $K_{NU}(T)=1$, and if and only if
   $\Delta G^\circ(T)=0$. There is exactly one midpoint if and only if $\Delta S^\circ\ne0$ and
   $\Delta H^\circ/\Delta S^\circ>0$. If $\Delta H^\circ=\Delta S^\circ=0$, every $T>0$ is a
   midpoint. If $\Delta S^\circ=0\ne\Delta H^\circ$, or if $\Delta S^\circ\ne0$ and
   $\Delta H^\circ/\Delta S^\circ\le0$, there is no midpoint.
3. If $T_m$ is the only midpoint, then $T_m=\Delta H^\circ/\Delta S^\circ$, the derivative of
   $\Theta_U$ at $T_m$ is $\Delta H^\circ/(4RT_m^2)$, and
   $K_{NU}(T)=\exp(-(\Delta H^\circ/R)(1/T-1/T_m))$ for every $T>0$.

Source: Seelig and Seelig (2023), §2.2.1, Eqs. (4)–(7) and (11); Masson and Lushchekina (2022),
§6.1, Eqs. (18), (23) and (24); Tokmakoff, Section 18.2, for the slope at the midpoint, stated there
for the folded fraction $1-\Theta_U$ in the folding direction. -/
theorem vantHoff_midpoint_of_zero (h : M.HasConstantHeatCapacityChange 0) :
    ∃ H S : ℝ, (∀ T > 0, M.enthalpy T = H ∧ M.entropy T = S) ∧
      (∀ T > 0,
        HasDerivAt (fun t => Real.log (M.equilibriumConstant t)) (H / (M.gasConstant * T ^ 2)) T ∧
        HasDerivAt M.unfoldedFraction
          (M.unfoldedFraction T * (1 - M.unfoldedFraction T) * (H / (M.gasConstant * T ^ 2))) T ∧
        ∀ Tref > 0, M.equilibriumConstant T = M.equilibriumConstant Tref *
          Real.exp (-(H / M.gasConstant) * (1 / T - 1 / Tref))) ∧
      (∀ T > 0, (M.unfoldedFraction T = 1 / 2 ↔ M.equilibriumConstant T = 1) ∧
        (M.unfoldedFraction T = 1 / 2 ↔ M.freeEnergy T = 0)) ∧
      ((∃! Tm : ℝ, 0 < Tm ∧ M.unfoldedFraction Tm = 1 / 2) ↔ S ≠ 0 ∧ 0 < H / S) ∧
      (H = 0 ∧ S = 0 → ∀ T > 0, M.unfoldedFraction T = 1 / 2) ∧
      ((S = 0 ∧ H ≠ 0) ∨ (S ≠ 0 ∧ H / S ≤ 0) → ∀ T > 0, M.unfoldedFraction T ≠ 1 / 2) ∧
      ∀ Tm > 0, (∀ T > 0, M.unfoldedFraction T = 1 / 2 ↔ T = Tm) →
        Tm = H / S ∧
        (∀ T > 0, M.equilibriumConstant T =
          Real.exp (-(H / M.gasConstant) * (1 / T - 1 / Tm))) ∧
        HasDerivAt M.unfoldedFraction (H / (4 * M.gasConstant * Tm ^ 2)) Tm := by
  obtain ⟨H, S, hHS⟩ := M.enthalpy_entropy_constant_of_zero h
  have hone (T : ℝ) : M.unfoldedFraction T = 1 / 2 ↔ M.equilibriumConstant T = 1 := by
    have hden : 0 < 1 + M.equilibriumConstant T := add_pos zero_lt_one (Real.exp_pos _)
    rw [unfoldedFraction, div_eq_div_iff hden.ne' two_ne_zero]
    constructor <;> intro hK <;> linarith
  have hhalf : ∀ T > 0, (M.unfoldedFraction T = 1 / 2 ↔ H = T * S) := fun T hT => by
    rw [hone, equilibriumConstant_eq_one_iff hT, freeEnergy, (hHS T hT).1, (hHS T hT).2,
      sub_eq_zero]
  refine ⟨H, S, hHS, fun T hT => ⟨hasDerivAt_log_equilibriumConstant hHS hT,
    hasDerivAt_unfoldedFraction hHS hT, fun Tref hTref =>
    equilibriumConstant_eq_mul_exp hHS hT hTref⟩, fun T hT => ⟨hone T,
    (hone T).trans (equilibriumConstant_eq_one_iff hT)⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨Tm, ⟨hTm, hTmhalf⟩, huniq⟩
    have hTmS := (hhalf Tm hTm).1 hTmhalf
    have hS : S ≠ 0 := by
      rintro rfl
      have hnext := huniq (Tm + 1) ⟨by linarith, (hhalf _ (by linarith)).2 (by simpa using hTmS)⟩
      linarith
    exact ⟨hS, by rwa [hTmS, mul_div_cancel_right₀ _ hS]⟩
  · rintro ⟨hS, hpos⟩
    refine ⟨H / S, ⟨hpos, (hhalf _ hpos).2 (div_mul_cancel₀ H hS).symm⟩, ?_⟩
    rintro T ⟨hT, hThalf⟩
    rw [(hhalf T hT).1 hThalf, mul_div_cancel_right₀ _ hS]
  · rintro ⟨rfl, rfl⟩ T hT
    exact (hhalf T hT).2 (mul_zero T).symm
  · rintro (⟨rfl, hH⟩ | ⟨hS, hle⟩) T hT hThalf
    · exact hH (((hhalf T hT).1 hThalf).trans (mul_zero T))
    · rw [(hhalf T hT).1 hThalf, mul_div_cancel_right₀ _ hS] at hle
      exact hle.not_gt hT
  · intro Tm hTm huniq
    have hTmhalf := (huniq Tm hTm).2 rfl
    have hTmS := (hhalf Tm hTm).1 hTmhalf
    have hS : S ≠ 0 := by
      rintro rfl
      have hnext := (huniq (Tm + 1) (by linarith)).1
        ((hhalf _ (by linarith)).2 (by simpa using hTmS))
      linarith
    refine ⟨by rw [hTmS, mul_div_cancel_right₀ _ hS], fun T hT => ?_, ?_⟩
    · rw [equilibriumConstant_eq_mul_exp hHS hT hTm, (hone Tm).1 hTmhalf, one_mul]
    · refine (hasDerivAt_unfoldedFraction hHS hTm).congr_deriv ?_
      rw [hTmhalf]
      field_simp
      ring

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
  have hden : 0 < 1 + M.equilibriumConstant T := add_pos zero_lt_one (Real.exp_pos _)
  have hθ : DifferentiableAt ℝ M.unfoldedFraction T :=
    hK.div ((differentiableAt_const (1 : ℝ)).add hK) hden.ne'
  exact hθ.mul hH

/-- The native-baseline excess heat capacity at $T>0$ is the temperature derivative of
$\Theta_U(T)\Delta H^\circ(T)$. Source: Seelig and Seelig (2023), Eq. (12). -/
def excessHeatCapacity (T : ℝ) : ℝ := deriv M.excessEnthalpy T

end TwoStateUnfoldingModel

end Domains.Biology.Biochemistry
