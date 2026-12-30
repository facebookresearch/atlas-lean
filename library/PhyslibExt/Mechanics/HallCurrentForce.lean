/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Hall thruster axial force transfer

## i. Overview

The acceleration zone is modeled by a measurable space with an arbitrary measure, interpreted
physically as volume. The fields are steady (functions of position alone), and the magnetic
field is nonzero. Axial quantities are dot products with an arbitrary vector, not necessarily
a unit vector. The ions feel only the electric force. The electron drift is `E × B / |B|²`;
neither the magnetic field nor the drift is required to be perpendicular to the axis.
Quasi-neutrality and pointwise zero net axial electron force make the axial ion and Hall-current
force densities equal. Integrating these integrable scalar components gives the same signed
force on the ions as on the Hall current.

The steady reaction model assumes both that the axial force on the magnets is equal and opposite
to the axial force on the Hall current and that the magnets transmit that force to the body.
Neither assumption is derived from the absence of axial field-momentum storage alone. The signed
body force is therefore the negative of the ion force, and thrust is its magnitude.

This is an axial identity for spatially varying steady fields, not a vector force equality, a
plasma-transport prediction, or an electrical port or efficiency model.

## ii. References

- Dan M. Goebel and Ira Katz, *Fundamentals of Electric Propulsion: Ion and Hall Thrusters*,
  JPL Space Science and Technology Series, 2008, §2.2, pp. 20–21, equations (2.2-10)–(2.2-15).
  <https://descanso.jpl.nasa.gov/SciTechBook/series1/Goebel__cmprsd_opt.pdf>
  The source uses physical charge and density inputs, spatially uniform fields, and cylindrical
  volume `2π r dr dz`. The identity here allows signed real inputs, spatially varying steady
  fields, and any measure on the acceleration zone, subject to the stated balance and
  integrability assumptions.
-/

namespace PhyslibExt.Mechanics.ElectricPropulsion

open MeasureTheory Matrix

/-- **Hall thruster thrust equals the Hall-current force.** Give the acceleration zone $\Omega$
an arbitrary measure $\mu$ and take steady fields $E,B$ with values in $\mathbb R^3$. Write
$A(f)=a\cdot f$ for the axial component with respect to any $a\in\mathbb R^3$, even zero.
Use signed real charges $q,-e$ and real density fields $n_i,n_e$. At every point assume
$B\ne 0$, so the drift $v_e=(E\times B)/|B|^2$ has a nonzero denominator. Neither $B$ nor
$v_e$ need be perpendicular to $a$. Put $J=-e n_e v_e$.

Assume pointwise quasi-neutrality $q n_i=e n_e$, ion force density $f_i=q n_i E$ and axial
electron balance $A(-e n_e E+J\times B)=0$. Let $F_i$ and $F_H$ be the integrals of
$A(f_i)$ and $A(J\times B)$ against $\mu$, respectively, and assume both integrands are
integrable. Assume that the signed forces on the magnets and body satisfy
$F_{\mathrm{mag}}+F_H=0$ and $F_{\mathrm{body}}=F_{\mathrm{mag}}$.

Then $F_i=\int_\Omega A(q n_i E)\,d\mu=F_H$, $F_{\mathrm{body}}=-F_i=-F_H$ and the thrust
magnitude is $|F_{\mathrm{body}}|=|F_i|$.

Source: Dan M. Goebel and Ira Katz, *Fundamentals of Electric Propulsion: Ion and Hall
Thrusters*, §2.2, pp. 20–21, equations (2.2-10)–(2.2-15). The source treats a transverse
magnetic field and azimuthal drift (not read; unverified). The identity for arbitrary axis
vectors without these geometric assumptions is proved here. -/
public theorem hall_current_axial_force_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {axis : Fin 3 → ℝ} {E B ionForceDensity : Ω → Fin 3 → ℝ} {ni ne : Ω → ℝ}
    {q e magnetForce bodyForce : ℝ} (_hNonzero : ∀ x, B x ≠ 0)
    (hNeutral : ∀ x, q * ni x = e * ne x)
    (hIon : ∀ x, ionForceDensity x = (q * ni x) • E x)
    (hIonIntegrable : Integrable (fun x => axis ⬝ᵥ ionForceDensity x) μ) :
    let ve (x : Ω) := (B x ⬝ᵥ B x)⁻¹ • (E x ⨯₃ B x)
    let J (x : Ω) := (-(e * ne x)) • ve x
    let axialHall (x : Ω) := axis ⬝ᵥ (J x ⨯₃ B x)
    let Fion := ∫ x, axis ⬝ᵥ ionForceDensity x ∂μ
    let Felectric := ∫ x, axis ⬝ᵥ ((q * ni x) • E x) ∂μ
    let Fhall := ∫ x, axialHall x ∂μ
    (∀ x, axis ⬝ᵥ ((-(e * ne x)) • E x + J x ⨯₃ B x) = 0) →
    Integrable axialHall μ →
    magnetForce + Fhall = 0 →
    bodyForce = magnetForce →
    Fion = Felectric ∧ Felectric = Fhall ∧ bodyForce = -Fion ∧ bodyForce = -Fhall ∧
      |bodyForce| = |Fion| := by
  intro ve J axialHall Fion Felectric Fhall hBalance hHallIntegrable hReaction hTransfer
  have hElectric : Fion = Felectric :=
    integral_congr_ae <| .of_forall fun x => congrArg (axis ⬝ᵥ ·) (hIon x)
  have hZero : (∫ x, (-(axis ⬝ᵥ ionForceDensity x) + axialHall x) ∂μ) = 0 := by
    calc
      _ = ∫ _ : Ω, (0 : ℝ) ∂μ := by
        apply integral_congr_ae
        exact .of_forall fun x => by
          simpa only [dotProduct_add, ← hNeutral x, neg_smul, dotProduct_neg, ← hIon x]
            using hBalance x
      _ = 0 := by simp
  have hSum : (∫ x, (-(axis ⬝ᵥ ionForceDensity x) + axialHall x) ∂μ) = -Fion + Fhall := by
    simpa only [Pi.neg_apply, integral_neg] using integral_add hIonIntegrable.neg hHallIntegrable
  have hHall : Fhall = Fion := by
    exact sub_eq_zero.mp (by simpa only [neg_add_eq_sub] using hSum.symm.trans hZero)
  have hBody : bodyForce = -Fhall := hTransfer.trans (add_eq_zero_iff_eq_neg.mp hReaction)
  have hBodyIon : bodyForce = -Fion := hBody.trans (congrArg Neg.neg hHall)
  exact ⟨hElectric, hElectric.symm.trans hHall.symm, hBodyIon, hBody, by rw [hBodyIon, abs_neg]⟩

end PhyslibExt.Mechanics.ElectricPropulsion
