/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PhyslibExt.FluidDynamics.Hydraulics.PoiseuilleScaling

/-! # Fixed-direction hematocrit transport in a three-node capillary network -/

namespace WantedExt.Biology.Physiology.HematocritTransportNetworkWanted

open MeasureTheory Set
open FluidDynamics.Hydraulics.PoiseuilleSeries

private abbrev Vessel := Fin 6
private abbrev Pressure := Fin 6 → ℝ → ℝ
private abbrev Flows := Vessel → ℝ → ℝ
private abbrev Hematocrit := Vessel → ℝ → ℝ → ℝ

private def Model (L D α H₀ ΔP : ℝ) (μ : ℝ → ℝ → ℝ) (F Fstar : ℝ → ℝ)
    (hL : 0 < L) (hD : 0 < D) (hα : 0 < α) : Type :=
  { IsSolution : ENNReal → Bool → Pressure → Flows → Hematocrit → Prop //
    ∀ tEnd fromSecond p Q H, IsSolution tEnd fromSecond p Q H ↔
      let time := {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t ≤ tEnd}
      let up : Vessel → Fin 6 := ![0, 1, if fromSecond then 3 else 2, 2, 3, 4]
      let down : Vessel → Fin 6 := ![2, 3, if fromSecond then 2 else 3, 4, 4, 5]
      let positiveDiameter (j : Vessel) : {d : ℝ // 0 < d} :=
        if j = 0 ∨ j = 3 then ⟨α * D, mul_pos hα hD⟩ else ⟨D, hD⟩
      let diameter (j : Vessel) := (positiveDiameter j).val
      let velocity (j : Vessel) (t : ℝ) := 4 * Q j t / (Real.pi * diameter j ^ 2)
      let average (j : Vessel) (t : ℝ) := (∫ x in 0..L, μ (H j x t) (diameter j)) / L
      let inlet (j : Vessel) (t : ℝ) := H j 0 t
      let outlet (j : Vessel) (t : ℝ) := H j L t
      let flux (j : Vessel) (t : ℝ) := Q j t * outlet j t
      (∀ j x, x ∈ Icc 0 L → H j x 0 = outlet j 0) ∧
      (∀ j t, t ∈ time →
        IntervalIntegrable (velocity j) volume 0 t ∧
        ∀ x ∈ Icc 0 L,
          ((∫ u in 0..t, velocity j u) < x → H j x t = H j x 0) ∧
          (x ≤ (∫ u in 0..t, velocity j u) → ∃ τ, 0 ≤ τ ∧ τ ≤ t ∧
            (∫ u in t - τ..t, velocity j u) = x ∧ H j x t = inlet j (t - τ))) ∧
      (∀ t, t ∈ time →
        (∀ x ∈ Icc 0 L, H 0 x t = H₀ ∧ H 1 x t = H₀) ∧
        p 0 t - p 5 t = ΔP ∧ p 1 t - p 5 t = ΔP ∧
        (∀ j, 0 < Q j t ∧
          (∀ x ∈ Icc 0 L, 0 < μ (H j x t) (diameter j)) ∧
          IntervalIntegrable (fun x ↦ μ (H j x t) (diameter j)) volume 0 L) ∧
        ∃ havg : ∀ j, 0 < average j t,
          let tube (j : Vessel) : Tube :=
            ⟨average j t, L, diameter j / 2, havg j, hL, half_pos (positiveDiameter j).property⟩
          (∀ j, p (up j) t - p (down j) t = (tube j).resistance * Q j t) ∧
          let K (j : Vessel) := ((tube j).resistance)⁻¹
          p 2 t = (K 0 * p 0 t + K 2 * p 3 t + K 3 * p 4 t) / (K 0 + K 2 + K 3) ∧
          p 3 t = (K 1 * p 1 t + K 2 * p 2 t + K 4 * p 4 t) / (K 1 + K 2 + K 4) ∧
          p 4 t = (K 3 * p 2 t + K 4 * p 3 t + K 5 * p 5 t) / (K 3 + K 4 + K 5) ∧
          Q 3 t + Q 4 t = Q 5 t ∧
          (0 < t → inlet 5 t = (flux 3 t + flux 4 t) / Q 5 t) ∧
          if fromSecond then
            let f := F (Q 2 t / Q 1 t)
            Q 0 t + Q 2 t = Q 3 t ∧ Q 1 t = Q 2 t + Q 4 t ∧
              (0 < t → f ∈ Icc 0 1 ∧
                inlet 3 t = (flux 0 t + flux 2 t) / Q 3 t ∧
                inlet 2 t = flux 1 t / Q 2 t * f ∧
                inlet 4 t = flux 1 t / Q 4 t * (1 - f))
          else
            let f := Fstar (Q 2 t / Q 0 t)
            Q 1 t + Q 2 t = Q 4 t ∧ Q 0 t = Q 2 t + Q 3 t ∧
              (0 < t → f ∈ Icc 0 1 ∧
                inlet 4 t = (flux 1 t + flux 2 t) / Q 4 t ∧
                inlet 2 t = flux 0 t / Q 2 t * f ∧
                inlet 3 t = flux 0 t / Q 3 t * (1 - f))) }

/-- The fixed-direction, six-vessel hematocrit transport model. The common length `L`, base
diameter `D` and diameter ratio `α` are positive; vessels 1 and 4 have diameter `α * D`, and
the others have diameter `D`. The two inlet vessels carry `H₀`, and each inlet is at the same
constant pressure difference `ΔP` from the outlet. The time horizon `tEnd` may be infinite.

Use `0` for the entrance coordinate of each vessel and `L` for its end. Vessel `k` is
index `k - 1`. Enumerate the nodes in this order: first inlet, second inlet, the junction
of 1–3–4, the junction of 2–3–5, the junction of 4–5–6, and the outlet. Vessels 1 and 2
enter the first two junctions from their respective inlets; 4 and 5 go from those junctions
to the third, and 6 joins the third to the outlet. The orientation parameter is true when
vessel 3 runs from the 2–3–5 junction to the 1–3–4 junction. It stays fixed, and all six flows
in these oriented coordinates are positive.

At every time considered the pressure drop is `R * Q`, using Poiseuille resistance at radius
half the diameter and viscosity equal to the spatial average of the apparent viscosity
`μ(H, diameter)`, required to be positive at the hematocrit and diameter values taken by the
solution. The viscosity and velocity must be integrable on the intervals used in their formulas.

Each vessel starts with spatially uniform hematocrit, not determined by the junction rules at
time zero. At every position `x ∈ [0, L]` and time `t` under consideration, let the travelled
distance be the integral of `U = 4 * Q / (π * diameter²)` from `0` to `t`. If it is less than
`x`, the hematocrit at `x` is its initial value. Otherwise, the hematocrit is the entrance value
at `t - τ`, where `0 ≤ τ ≤ t` and the integral of `U` from `t - τ` to `t` is `x`. The outlet
rule is the case `x = L`. No classical derivative is required at a transported discontinuity.

The three junctions balance volume flow at every time considered. Pressure is the mean of the
three neighboring pressures weighted by the reciprocal vessel resistances. The entrance rules
for red-cell flux at the junctions apply only at positive times. At a merge, the entrance
hematocrit is total incoming red-cell flux divided by outgoing volume flow. At the junction
from which vessel 3 leaves, its fraction of the parent's red-cell flux is `F` if the parent is
vessel 2, and `Fstar` if the parent is vessel 1. The argument is the ratio of vessel 3's flow
to the parent's flow, and the other daughter receives the complementary fraction. The fractions
lie in `[0, 1]` at the ratios used by the model.

Source: Y. Ben-Ami, G. W. Atkinson, J. M. Pitt-Francis, P. K. Maini and H. M. Byrne,
“Structural features of microvascular networks trigger blood flow oscillations”, *Bulletin of
Mathematical Biology* 84 (2022), 85, §§2.1–2.2, Eqs. (1), (2), (4), (7)–(13) and Fig. 1,
https://doi.org/10.1007/s11538-022-01046-y. The source does not prove the characteristic rule
under the exact regularity and initial-data conventions here. It motivates the rule by following
characteristics; this definition includes it as a condition on solutions, as the page specifies.
Neither existence of trajectories nor a zero-flow or flow-reversal closure is asserted. -/
public def_wanted threeNodeHematocritNetwork (L D α H₀ ΔP : ℝ) (μ : ℝ → ℝ → ℝ)
    (F Fstar : ℝ → ℝ) (hL : 0 < L) (hD : 0 < D) (hα : 0 < α) :
    Model L D α H₀ ΔP μ F Fstar hL hD hα

end WantedExt.Biology.Physiology.HematocritTransportNetworkWanted
