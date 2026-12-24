/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Biophysics.Pharmacodynamics
public import Domains.Biology.Biophysics.Pharmacodynamics.EffectCompartment

/-! # Three-compartment mammillary model with an effect site

The predicate
`WantedExt.Biology.ThreeCompartmentMammillaryWanted.threeCompartmentMammillaryModel` of a
three-compartment mammillary pharmacokinetic model with an effect site and a Hill response,
bundled with its defining characterization. The declaration keeps the full name under which it
was stated as a wanted definition, so its page stays linked.
-/

@[expose] public section

open MathlibExt.Biology.Biophysics.Pharmacodynamics
open MathlibExt.Biology.Biophysics.Pharmacodynamics.EffectCompartment

namespace WantedExt.Biology.ThreeCompartmentMammillaryWanted

/-- The predicate recognizing a three-compartment mammillary pharmacokinetic model with an
 effect site and a Hill response. `A1`, `A2`, and `A3` are the central, fast peripheral, and
 slow peripheral amounts, nonnegative at every nonnegative time; their concentrations
 `C1 = A1 / V1`, `C2 = A2 / V2` and `C3 = A3 / V3` are the amounts divided by the positive
 volumes `V1`, `V2`, and `V3`. `CL` is elimination clearance, `Q2` and `Q3` are exchange
 clearances, and the nonnegative infusion `u` enters the central compartment: the amounts solve
 `A1' = u - CL * C1 - Q2 * (C1 - C2) - Q3 * (C1 - C3)`, `A2' = Q2 * (C1 - C2)` and
 `A3' = Q3 * (C1 - C3)`.

 Plasma concentration `Cp` is the central concentration. The effect-site concentration `Ce`
 is the existing `effectConc` with positive lag rate `ke0` and nonnegative initial value `Ce0`,
 and satisfies the lag equation. The effect `E` is the existing Hill `response` at `Ce`, with
 positive half-saturation `K` and exponent `h`; `Emax` is the increment above baseline `E0`.

 All conditions concern nonnegative time. Derivatives are taken within that domain, including
 the right derivative at zero. The amount equations therefore enforce continuity there,
 ensuring that the plasma input in `effectConc` is integrable on every bounded interval of
 nonnegative time. No sign condition on the clearances or the response increment is imposed by
 this definition.

 Source: M. M. Sahinovic, M. M. R. F. Struys and A. R. Absalom,
 *Clinical pharmacokinetics and pharmacodynamics of propofol*, Clinical Pharmacokinetics 57
 (2018), 1539–1558, sections “Compartmental Modelling” (Fig. 2) and “Pharmacodynamics (PD)”.
 https://doi.org/10.1007/s40262-018-0672-3 -/
noncomputable def threeCompartmentMammillaryModel
    (V1 V2 V3 CL Q2 Q3 ke0 Ce0 E0 Emax K h : ℝ) (u : ℝ → ℝ) :
    { isModel : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) →
        (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → Prop //
      ∀ A1 A2 A3 Cp Ce E, isModel A1 A2 A3 Cp Ce E ↔
        0 < V1 ∧ 0 < V2 ∧ 0 < V3 ∧ 0 < ke0 ∧ 0 ≤ Ce0 ∧ 0 < K ∧ 0 < h ∧
        (∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ u t ∧ 0 ≤ A1 t ∧ 0 ≤ A2 t ∧ 0 ≤ A3 t) ∧
        (∀ t ∈ Set.Ici (0 : ℝ),
          let C1 := A1 t / V1
          let C2 := A2 t / V2
          let C3 := A3 t / V3
          Cp t = C1 ∧
          HasDerivWithinAt A1
            (u t - CL * C1 - Q2 * (C1 - C2) - Q3 * (C1 - C3)) (Set.Ici 0) t ∧
          HasDerivWithinAt A2 (Q2 * (C1 - C2)) (Set.Ici 0) t ∧
          HasDerivWithinAt A3 (Q3 * (C1 - C3)) (Set.Ici 0) t ∧
          Ce t = effectConc ke0 Ce0 Cp t ∧
          HasDerivWithinAt Ce (ke0 * (Cp t - Ce t)) (Set.Ici 0) t ∧
          E t = response E0 Emax K h (Ce t)) } :=
  ⟨fun A1 A2 A3 Cp Ce E =>
      0 < V1 ∧ 0 < V2 ∧ 0 < V3 ∧ 0 < ke0 ∧ 0 ≤ Ce0 ∧ 0 < K ∧ 0 < h ∧
      (∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ u t ∧ 0 ≤ A1 t ∧ 0 ≤ A2 t ∧ 0 ≤ A3 t) ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        let C1 := A1 t / V1
        let C2 := A2 t / V2
        let C3 := A3 t / V3
        Cp t = C1 ∧
        HasDerivWithinAt A1
          (u t - CL * C1 - Q2 * (C1 - C2) - Q3 * (C1 - C3)) (Set.Ici 0) t ∧
        HasDerivWithinAt A2 (Q2 * (C1 - C2)) (Set.Ici 0) t ∧
        HasDerivWithinAt A3 (Q3 * (C1 - C3)) (Set.Ici 0) t ∧
        Ce t = effectConc ke0 Ce0 Cp t ∧
        HasDerivWithinAt Ce (ke0 * (Cp t - Ce t)) (Set.Ici 0) t ∧
        E t = response E0 Emax K h (Ce t)),
    fun _ _ _ _ _ _ => Iff.rfl⟩

end WantedExt.Biology.ThreeCompartmentMammillaryWanted
