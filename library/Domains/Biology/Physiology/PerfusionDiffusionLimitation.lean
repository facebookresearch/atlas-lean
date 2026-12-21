/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Physiology.FickAlveolarCapillaryDiffusion
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Perfusion-versus-diffusion limitation criterion

The Henry's-law reduction of the Fick model gives an exponential pressure profile
on `[0, 1]`. An integrating factor proves uniqueness with derivatives within the
closed interval, and the exponential derivative gives the diffusion-limited limit.

## Main results

* `WantedExt.Biology.PerfusionDiffusionLimitationWanted.perfusion_diffusion_limitation_criterion`
  characterizes admissible solutions under positive flow, diffusing capacity,
  alveolar pressure and solubility, nonnegative initial content, nonnegative venous
  pressure below alveolar pressure, an increasing C¹ dissociation law with a left inverse,
  compatible initial content, a pressure domain containing venous and alveolar
  pressures, linear solubility on that domain, and domain
  membership of the equilibration curve. It gives terminal disequilibrium, uptake,
  both normalized uptake identities and the perfusion- and diffusion-limited limits.
  The conclusion does not depend on nonnegative venous pressure; that hypothesis
  is retained because the source states it.

* `WantedExt.Biology.PerfusionDiffusionLimitationWanted.curve_derivative` privately
  differentiates the equilibration curve.
* `WantedExt.Biology.PerfusionDiffusionLimitationWanted.pressure_unique` privately
  proves uniqueness using a constant integrating factor product.

## References

* J. Piiper and P. Scheid, "Model for capillary-alveolar equilibration with
special reference to O₂ uptake in hypoxia", Respiration Physiology 46(3) (1981),
193–208, Section 2, https://doi.org/10.1016/0034-5687(81)90121-3;
J. Keener and J. Sneyd, Mathematical Physiology II: Systems Physiology, 2nd ed.,
Springer (2009), Chapter 14, https://doi.org/10.1007/978-0-387-79388-7.
-/

@[expose] public section

namespace WantedExt.Biology.PerfusionDiffusionLimitationWanted

open Set

private lemma curve_derivative (PA Pv Y x : ℝ) :
    HasDerivAt (fun t => PA - (PA - Pv) * Real.exp (-Y * t))
      (Y * (PA - (PA - (PA - Pv) * Real.exp (-Y * x)))) x := by
  convert (((hasDerivAt_id x).const_mul (-Y)).exp.const_mul (PA - Pv)).const_sub PA
    using 1 <;> simp only [id_eq]
  ring

private lemma pressure_unique (PA Pv Y : ℝ) (P : ℝ → ℝ)
    (h0 : P 0 = Pv)
    (hd : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt P (Y * (PA - P x)) (Icc 0 1) x) :
    ∀ x ∈ Icc (0 : ℝ) 1, P x = PA - (PA - Pv) * Real.exp (-Y * x) := by
  let F : ℝ → ℝ := fun x => (PA - P x) * Real.exp (Y * x)
  have hF : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt F 0 (Icc 0 1) x := by
    intro x hx
    have he : HasDerivWithinAt (fun t : ℝ => Real.exp (Y * t))
        (Real.exp (Y * x) * Y) (Icc 0 1) x := by
      simpa using ((hasDerivAt_id x).const_mul Y).exp.hasDerivWithinAt
    convert ((hd x hx).const_sub PA).mul he using 1
    ring
  have hconst : ∀ x ∈ Icc (0 : ℝ) 1, F x = PA - Pv := by
    apply eq_of_derivWithin_eq (fun x hx => (hF x hx).differentiableWithinAt)
      (differentiableOn_const (PA - Pv))
    · intro x hx
      rw [(hF x (mem_Icc_of_Ico hx)).derivWithin
        (uniqueDiffOn_Icc zero_lt_one x (mem_Icc_of_Ico hx))]
      simp
    · simp [F, h0]
  intro x hx
  have h := congrArg (fun t => t * Real.exp (-Y * x)) (hconst x hx)
  have he : Real.exp (Y * x) * Real.exp (-Y * x) = 1 := by
    rw [← Real.exp_add]
    simp [neg_mul]
  dsimp [F] at h
  rw [mul_assoc, he, mul_one] at h
  linarith

/-- **Piiper–Scheid equilibration law (perfusion-versus-diffusion limitation criterion).**
In the linear-solubility specialization (`C = β * P`, `β > 0`) of the Fick
alveolar–capillary diffusion model with blood flow `Q > 0`, diffusing capacity `DL > 0`,
alveolar pressure `PA > 0` and mixed-venous pressure `Pv` with `PA > Pv ≥ 0`, write
`Y = DL / (β * Q) > 0` for the dimensionless diffusion–perfusion conductance ratio.
On normalized axial distance `x ∈ [0, 1]`, the unique pressure profile `P` with
`IsFickCapillarySolution Q DL PA Cv s Φ Ψ (fun x => β * P x)` and `MapsTo P (Icc 0 1) s`
is `P x = PA - (PA - Pv) * Real.exp (-Y * x)`; hence the fractional end-capillary
disequilibrium is `(PA - P 1) / (PA - Pv) = Real.exp (-Y)` and total uptake is
`Q * β * (P 1 - Pv) = β * Q * (PA - Pv) * (1 - Real.exp (-Y))`. For fixed `PA - Pv > 0`,
`1 - Real.exp (-Y) → 1` as `Y → ∞` (perfusion-limited, proportional to `Q`) and
`(1 - Real.exp (-Y)) / Y → 1` as `Y → 0⁺` (diffusion-limited, proportional to `DL`),
with the uptake ratios `(Q * β * (P 1 - Pv)) / (β * Q * (PA - Pv)) = 1 - Real.exp (-Y)`
and `(Q * β * (P 1 - Pv)) / (DL * (PA - Pv)) = (1 - Real.exp (-Y)) / Y`.
We add the explicit domain hypothesis that the equilibration curve stays in `s`.

Sources: J. Piiper and P. Scheid, "Model for capillary-alveolar equilibration with
special reference to O₂ uptake in hypoxia", Respiration Physiology 46(3) (1981),
193–208, Section 2, https://doi.org/10.1016/0034-5687(81)90121-3;
J. Keener and J. Sneyd, Mathematical Physiology II: Systems Physiology, 2nd ed.,
Springer (2009), Chapter 14, https://doi.org/10.1007/978-0-387-79388-7. -/
public theorem perfusion_diffusion_limitation_criterion
    (Q DL PA Cv Pv β : ℝ) (s : Set ℝ) (Φ Ψ : ℝ → ℝ)
    (hQ : 0 < Q) (hDL : 0 < DL) (hPA : 0 < PA)
    (hCv : 0 ≤ Cv) (hPv : Pv < PA) (hPv_nonneg : 0 ≤ Pv)
    (hPv_mem : Pv ∈ s) (hPA_mem : PA ∈ s) (hCv_eq : Cv = Φ Pv)
    (hΦ_mono : StrictMonoOn Φ s) (hΦ_smooth : ContDiffOn ℝ 1 Φ s)
    (hInv : LeftInvOn Ψ Φ s)
    (hβ : 0 < β) (hΦ_lin : ∀ p ∈ s, Φ p = β * p)
    (hCurve : ∀ x ∈ Icc (0:ℝ) 1, PA - (PA - Pv) * Real.exp (-(DL/(β*Q)) * x) ∈ s) :
    0 < DL/(β*Q) ∧
    (∀ P : ℝ → ℝ, MapsTo P (Icc (0:ℝ) 1) s →
      (FickAlveolarCapillaryDiffusionWanted.IsFickCapillarySolution
        Q DL PA Cv s Φ Ψ (fun x => β * P x) ↔
        ∀ x ∈ Icc (0:ℝ) 1, P x = PA - (PA - Pv) * Real.exp (-(DL/(β*Q)) * x))) ∧
    (∀ P : ℝ → ℝ, MapsTo P (Icc (0:ℝ) 1) s →
      FickAlveolarCapillaryDiffusionWanted.IsFickCapillarySolution
        Q DL PA Cv s Φ Ψ (fun x => β * P x) →
        (PA - P 1) / (PA - Pv) = Real.exp (-(DL/(β*Q)))) ∧
    (∀ P : ℝ → ℝ, MapsTo P (Icc (0:ℝ) 1) s →
      FickAlveolarCapillaryDiffusionWanted.IsFickCapillarySolution
        Q DL PA Cv s Φ Ψ (fun x => β * P x) →
        Q * β * (P 1 - Pv) = β * Q * (PA - Pv) * (1 - Real.exp (-(DL/(β*Q))))) ∧
    (∀ P : ℝ → ℝ, MapsTo P (Icc (0:ℝ) 1) s →
      FickAlveolarCapillaryDiffusionWanted.IsFickCapillarySolution
        Q DL PA Cv s Φ Ψ (fun x => β * P x) →
        (Q * β * (P 1 - Pv)) / (β * Q * (PA - Pv)) = 1 - Real.exp (-(DL/(β*Q)))) ∧
    (∀ P : ℝ → ℝ, MapsTo P (Icc (0:ℝ) 1) s →
      FickAlveolarCapillaryDiffusionWanted.IsFickCapillarySolution
        Q DL PA Cv s Φ Ψ (fun x => β * P x) →
        (Q * β * (P 1 - Pv)) / (DL * (PA - Pv)) =
          (1 - Real.exp (-(DL/(β*Q)))) / (DL/(β*Q))) ∧
    Filter.Tendsto (fun Y => 1 - Real.exp (-Y)) Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun Y => (1 - Real.exp (-Y)) / Y)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)
    := by
  have hβQ : β * Q ≠ 0 := ne_of_gt (mul_pos hβ hQ)
  have hgap : PA - Pv ≠ 0 := ne_of_gt (sub_pos.mpr hPv)
  have hDLne : DL ≠ 0 := ne_of_gt hDL
  have hmodel := (FickAlveolarCapillaryDiffusionWanted.fick_alveolar_capillary_diffusion_model
    Q DL PA Cv Pv s Φ Ψ hQ hDL hPA hCv hPv hPv_mem hPA_mem hCv_eq
    hΦ_mono hΦ_smooth hInv).2 β hβ hΦ_lin
  have hchar : ∀ P : ℝ → ℝ, MapsTo P (Icc (0 : ℝ) 1) s →
      (FickAlveolarCapillaryDiffusionWanted.IsFickCapillarySolution
        Q DL PA Cv s Φ Ψ (fun x => β * P x) ↔
        ∀ x ∈ Icc (0 : ℝ) 1, P x = PA - (PA - Pv) * Real.exp (-(DL / (β * Q)) * x)) := by
    intro P hP
    constructor
    · intro hsol
      obtain ⟨h0, hd⟩ := (hmodel P hP).mp hsol
      apply pressure_unique PA Pv (DL / (β * Q)) P h0
      intro x hx
      obtain ⟨p', hp', heq⟩ := hd x hx
      have he : p' = DL / (β * Q) * (PA - P x) := by
        apply (mul_left_cancel₀ hβQ)
        rw [heq]
        field_simp [hβQ, hgap, hDLne, ne_of_gt hβ, ne_of_gt hQ]
      rwa [he] at hp'
    · intro heq
      apply (hmodel P (fun x hx => (heq x hx) ▸ hCurve x hx)).mpr
      refine ⟨?_, fun x hx => ?_⟩
      · simpa using heq 0 (by norm_num)
      · refine ⟨DL / (β * Q) * (PA - P x), ?_, ?_⟩
        · rw [heq x hx]
          exact (curve_derivative PA Pv (DL / (β * Q)) x).hasDerivWithinAt.congr heq
            (heq x hx)
        · field_simp
  have hterminal : ∀ P : ℝ → ℝ, MapsTo P (Icc (0 : ℝ) 1) s →
      FickAlveolarCapillaryDiffusionWanted.IsFickCapillarySolution
        Q DL PA Cv s Φ Ψ (fun x => β * P x) →
      P 1 = PA - (PA - Pv) * Real.exp (-(DL / (β * Q))) := by
    intro P hP hsol
    simpa using (hchar P hP).mp hsol 1 (by norm_num)
  refine ⟨div_pos hDL (mul_pos hβ hQ), hchar, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P hP hsol
    rw [hterminal P hP hsol]
    field_simp [hβQ, hgap, hDLne, ne_of_gt hβ, ne_of_gt hQ]
    ring
  · intro P hP hsol
    rw [hterminal P hP hsol]
    ring
  · intro P hP hsol
    rw [hterminal P hP hsol]
    field_simp [hβQ, hgap, hDLne, ne_of_gt hβ, ne_of_gt hQ]
    ring
  · intro P hP hsol
    rw [hterminal P hP hsol]
    field_simp [hβQ, hgap, hDLne, ne_of_gt hβ, ne_of_gt hQ]
    ring
  · simpa using (tendsto_const_nhds.sub
      (Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot))
  · have hd : HasDerivAt (fun Y : ℝ => 1 - Real.exp (-Y)) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp.const_sub 1)
    simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using hd.tendsto_slope_zero_right

end WantedExt.Biology.PerfusionDiffusionLimitationWanted
