/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.BlackHoles.Common

/-! # Carter–Robinson–Mazur uniqueness of Kerr–Newman

The black hole is a `bhStationaryBlackHole`: a region `U ⊆ ℝ⁴` regular across the future horizon
in which the stationary Killing field is `ξ = ∂₀`, with domain of outer communications `D` and
event horizon `∂D ∩ U`.
-/

@[expose] public section

open Set Filter Topology Matrix Real
open scoped ContDiff
open KaluzaKlein (pd)

noncomputable section

namespace WantedExt.Physics.BlackHoles

/-- The source-free Maxwell equations for a 2-form `F` on `U`: `F` is antisymmetric with smooth
components, `dF = 0`, i.e. `∂ᵢ Fⱼₖ + ∂ⱼ Fₖᵢ + ∂ₖ Fᵢⱼ = 0`, and `d⋆F = 0`, i.e.
`∂ᵢ (√(-det g) Fⁱʲ) = 0` with `Fⁱʲ = (g⁻¹ F g⁻¹)ᵢⱼ`. -/
def bhIsMaxwellOn (g F : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (U : Set (Fin 4 → ℝ)) :
    Prop :=
  (∀ i j, ContDiffOn ℝ ∞ (fun x => F x i j) U) ∧ (∀ x ∈ U, (F x)ᵀ = -F x) ∧
  (∀ x ∈ U, ∀ i j k, pd i (fun y => F y j k) x +
    pd j (fun y => F y k i) x + pd k (fun y => F y i j) x = 0) ∧
  ∀ x ∈ U, ∀ j, ∑ i, pd i (fun y => √(-(g y).det) * ((g y)⁻¹ * F y * (g y)⁻¹) i j) x = 0

/-- **Carter–Robinson–Mazur theorem (Carter 1971; Robinson 1975; Mazur 1982).** Let `B` be a
stationary asymptotically flat black hole (`bhStationaryBlackHole`: smooth, `ξ = ∂₀` Killing and
timelike near infinity, globally hyperbolic domain of outer communications `D` with one
asymptotically flat end, event horizon `H = ∂D ∩ U` with compact cross-sections) and `F` a
Maxwell field on `U` such that the Einstein–Maxwell equations
`Rᵢⱼ - ½ R gᵢⱼ = 2 (Fᵢₐ Fⱼᵃ - ¼ gᵢⱼ Fₐᵦ Fᵃᵇ)` hold. Assume:
* `η` is a Killing field commuting with `ξ`, both preserve `F` (`𝓛_ξ F = 𝓛_η F = 0`), and `η`
  generates an effective `2π`-periodic action on `closure D ∩ U` with non-empty axis `{η = 0}`:
  the flow of `η` is not the identity at any time in `(0, 2π)`, which excludes `η = 0` and
  multiples of the axial field;
* the horizon `H = {Φ = 0} ∩ U` is connected and a non-degenerate Killing horizon of
  `K = ξ + Ω_H η` for some constant `Ω_H`, with constant surface gravity `κ ≠ 0`.
Then there are `M > 0`, `a`, `Q` with `a² + Q² < M²` such that the domain of outer
communications is isometric to the Kerr–Newman exterior `{r > r₊}`,
`r₊ = M + √(M² - a² - Q²)`: a smooth map `Ψ` from the Boyer–Lindquist region
`{r > r₊, θ ∈ (0, π)}` onto `D` minus the axis identifies exactly the points whose `φ`
differ by `2π ℤ`, pulls back `g` to `bhKerrNewmanMetric M a Q`, sends `∂_t` to `ξ` and `∂_φ` to
`η`, and pulls back `F` to a constant duality rotation `cos α dA + sin α ⋆dA` of the field
`dA` of the potential `A = -(Qr/Σ)(dt - a sin²θ dφ)`. Here `M` is the ADM mass, `J = aM` the
angular momentum and `Q` the charge; `Q = 0` is the vacuum Kerr case of Carter and Robinson.

Sources: B. Carter, Axisymmetric black hole has only two degrees of freedom, Phys. Rev. Lett.
26 (1971), 331–333; D. C. Robinson, Uniqueness of the Kerr black hole, Phys. Rev. Lett. 34
(1975), 905–906; P. O. Mazur, Proof of uniqueness of the Kerr–Newman black hole solution,
J. Phys. A 15 (1982), 3173; P. T. Chruściel, J. Lopes Costa and M. Heusler, Living Rev.
Relativ. 15 (2012), 7. -/
public theorem_wanted carter_robinson_mazur_kerr_newman_uniqueness
    (B : bhStationaryBlackHole) (F : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (hMax : bhIsMaxwellOn B.g F B.U)
    (hEM : ∀ x ∈ B.U, bhCoordEinstein B.g x = 2 • bhMaxwellStress (B.g x) (F x))
    (η : (Fin 4 → ℝ) → Fin 4 → ℝ) (hηs : ∀ i, ContDiffOn ℝ ∞ (fun x => η x i) B.U)
    (hηK : bhIsKillingFieldOn B.g η B.U)
    (hcomm : ∀ x ∈ B.U, bhLieBracket (fun _ => Pi.single 0 1) η x = 0)
    (hFξ : ∀ x ∈ B.U, ∀ i j, bhLieDerivTensor F (fun _ => Pi.single 0 1) x i j = 0)
    (hFη : ∀ x ∈ B.U, ∀ i j, bhLieDerivTensor F η x i j = 0)
    (hperiod : bhIsPeriodicFlowOn η (closure B.D ∩ B.U) (2 * π))
    (heff : ∀ s ∈ Ioo 0 (2 * π), ¬ bhIsPeriodicFlowOn η (closure B.D ∩ B.U) s)
    (haxis : ∃ x ∈ closure B.D ∩ B.U, η x = 0)
    (Φ : (Fin 4 → ℝ) → ℝ) (hH : frontier B.D ∩ B.U = {x ∈ B.U | Φ x = 0})
    (hHconn : IsConnected (frontier B.D ∩ B.U)) (ΩH κ : ℝ) (hκ : κ ≠ 0)
    (hKH : bhIsKillingHorizon B.g B.U (fun x => Pi.single 0 1 + ΩH • η x) Φ)
    (hsg : bhSurfaceGravity B.g B.U (fun x => Pi.single 0 1 + ΩH • η x) Φ (fun _ => κ)) :
    ∃ M a Q : ℝ, 0 < M ∧ a ^ 2 + Q ^ 2 < M ^ 2 ∧
      let rp := M + √(M ^ 2 - a ^ 2 - Q ^ 2)
      let BL : Set (Fin 4 → ℝ) := {x | rp < x 1 ∧ x 2 ∈ Ioo 0 π}
      ∃ Ψ : (Fin 4 → ℝ) → Fin 4 → ℝ, (∀ i, ContDiffOn ℝ ∞ (fun x => Ψ x i) BL) ∧
        Ψ '' BL = B.D \ {x | η x = 0} ∧
        (∀ x ∈ BL, ∀ y ∈ BL, Ψ x = Ψ y ↔
          x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 ∧ ∃ k : ℤ, y 3 = x 3 + 2 * π * k) ∧
        (∀ x ∈ BL, (bhJacobian Ψ x)ᵀ * B.g (Ψ x) * bhJacobian Ψ x = bhKerrNewmanMetric M a Q x) ∧
        (∀ x ∈ BL, bhJacobian Ψ x *ᵥ Pi.single 0 1 = Pi.single 0 1 ∧
          bhJacobian Ψ x *ᵥ Pi.single 3 1 = η (Ψ x)) ∧
        ∃ α : ℝ, ∀ x ∈ BL, (bhJacobian Ψ x)ᵀ * F (Ψ x) * bhJacobian Ψ x =
          Real.cos α • bhFieldStrength (bhKerrNewmanPotential a Q) x +
            Real.sin α • bhHodgeDual (bhKerrNewmanMetric M a Q x)
              (bhFieldStrength (bhKerrNewmanPotential a Q) x)

end WantedExt.Physics.BlackHoles
