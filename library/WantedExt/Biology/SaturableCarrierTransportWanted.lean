/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Biophysics.BloodBrainBarrier.RenkinCrone
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Saturable carrier-mediated blood–brain barrier transport
-/

@[expose] public section

namespace WantedExt.Biology.SaturableCarrierTransportWanted

open Filter Set Topology
open scoped BigOperators
open Domains.Biology.Biophysics.BloodBrainBarrier

/-- **Apparent half-saturation constant for competitive substrates.**
`apparentHalfSaturation Km competitors K C = Km * (1 + ∑ i ∈ competitors, C i / K i)`,
the competitive-inhibition replacement of `Km` (Pardridge Equation (6)). The definition accepts
arbitrary real parameters with Lean's total division (`x / 0 = 0`) when some `K i = 0`;
positivity of the constants and nonnegativity of the concentrations are physical conditions
imposed by the theorem. -/
noncomputable def apparentHalfSaturation {ι : Type*} (Km : ℝ)
    (competitors : Finset ι) (K C : ι → ℝ) : ℝ :=
  Km * (1 + ∑ i ∈ competitors, C i / K i)

/-- **Permeability–surface area product for parallel saturable and nonsaturable transport.**
`carrierPS Vmax Km KNS S = Vmax / (Km + S) + KNS` (Pardridge Equation (5)), with Lean's total
real division (`x / 0 = 0`) when `Km + S = 0`. The definition is unrestricted; the theorem
imposes the physical parameter conditions. -/
noncomputable def carrierPS (Vmax Km KNS S : ℝ) : ℝ :=
  Vmax / (Km + S) + KNS

/-- **Unidirectional influx at plasma concentration `S`.**
`carrierInflux Vmax Km KNS S = carrierPS Vmax Km KNS S * S`, that is
`Vmax / (Km + S) * S + KNS * S`, i.e. `Vmax * S / (Km + S) + KNS * S` when `Km + S ≠ 0`. -/
noncomputable def carrierInflux (Vmax Km KNS S : ℝ) : ℝ :=
  carrierPS Vmax Km KNS S * S

/-- **Saturable carrier-mediated transport with competing substrates.**
The permeability–surface area product is `Vmax / (Km + S) + KNS`, and influx is
its product with `S`. Competitive substrates replace the absolute `Km` by
`Km * (1 + ∑ i, C i / K i)`. Concentrations and capacities are nonnegative,
half-saturation constants are positive, and the competitor family is finite.

The permeability–surface area product `PS` is nonincreasing in the target and
each competitor concentration, strictly decreasing when `Vmax > 0`. With
`ρ = S / Km + ∑ i, C i / K i`, the difference from the dilute `PS` is exactly
`(Vmax / Km) * ρ / (1 + ρ)` and lies between zero and `(Vmax / Km) * ρ`.
It tends to zero when all these concentration ratios tend to zero. Increasing
one shared-carrier substrate strictly lowers influx of every other substrate
having positive concentration and capacity. The source illustrates this with
LAT1 amino acids and elevated phenylalanine in phenylketonuria; the algebraic
competition conclusion does not require a comparability threshold.

For the brain uptake index method, `brainUptakeIndex brainTest brainRef injTest injRef * Eref * F`
is exactly `F * (1 - exp (-PS / F))` under the unbound single-pass model of
`renkin_crone_extraction`. Its ratio to `PS` tends to one as flow tends to infinity at fixed
positive `PS`.

Source: W. M. Pardridge, "A historical review of brain drug delivery",
Pharmaceutics 14(6) (2022), 1283, Section 11.4.1, Equations (5)–(6),
https://doi.org/10.3390/pharmaceutics14061283. -/
theorem_wanted saturable_carrier_transport (n : ℕ) (Vmax Km KNS : ℝ)
    (K : Fin n → ℝ) (hVmax : 0 ≤ Vmax) (hKm : 0 < Km) (hKNS : 0 ≤ KNS)
    (hK : ∀ i, 0 < K i) :
    let PS := fun S C =>
      carrierPS Vmax (apparentHalfSaturation Km Finset.univ K C) KNS S
    let J := fun S C =>
      carrierInflux Vmax (apparentHalfSaturation Km Finset.univ K C) KNS S
    let ρ := fun S C => S / Km + ∑ i, C i / K i
    (∀ S : ℝ, 0 ≤ S →
      PS S (fun _ => 0) = Vmax / (Km + S) + KNS ∧
      J S (fun _ => 0) = PS S (fun _ => 0) * S ∧
      J S (fun _ => 0) = Vmax * S / (Km + S) + KNS * S) ∧
    (∀ (S : ℝ) (C : Fin n → ℝ), 0 ≤ S → (∀ i, 0 ≤ C i) →
      apparentHalfSaturation Km Finset.univ K C = Km * (1 + ∑ i, C i / K i) ∧
      PS S C = Vmax / (Km * (1 + ∑ i, C i / K i) + S) + KNS ∧
      J S C = PS S C * S ∧
      J S C = Vmax * S / (Km * (1 + ∑ i, C i / K i) + S) + KNS * S) ∧
    (∀ C : Fin n → ℝ, (∀ i, 0 ≤ C i) →
      AntitoneOn (fun S => PS S C) (Ici 0) ∧
      (0 < Vmax → StrictAntiOn (fun S => PS S C) (Ici 0))) ∧
    (∀ (S : ℝ) (C D : Fin n → ℝ), 0 ≤ S → (∀ i, 0 ≤ C i) →
      (∀ i, 0 ≤ D i) → (∀ i, C i ≤ D i) →
      PS S D ≤ PS S C ∧
      (0 < Vmax → (∃ i, C i < D i) → PS S D < PS S C)) ∧
    (∀ (S : ℝ) (C : Fin n → ℝ), 0 ≤ S → (∀ i, 0 ≤ C i) →
      (Vmax / Km + KNS) - PS S C = (Vmax / Km) * ρ S C / (1 + ρ S C) ∧
      0 ≤ (Vmax / Km + KNS) - PS S C ∧
      (Vmax / Km + KNS) - PS S C ≤ (Vmax / Km) * ρ S C) ∧
    (∀ {α : Type*} (l : Filter α) (S : α → ℝ) (C : α → Fin n → ℝ),
      Tendsto (fun a => S a / Km) l (𝓝 0) →
      (∀ i, Tendsto (fun a => C a i / K i) l (𝓝 0)) →
      Tendsto (fun a => PS (S a) (C a)) l (𝓝 (Vmax / Km + KNS))) ∧
    (∀ (W N C D : Fin n → ℝ) (k : Fin n),
      (∀ i, 0 ≤ W i) → (∀ i, 0 ≤ N i) → (∀ i, 0 ≤ C i) →
      (∀ i, 0 ≤ D i) → C k < D k → (∀ i, i ≠ k → D i = C i) →
      ∀ j : Fin n, j ≠ k → 0 < C j → 0 < W j →
        carrierInflux (W j) (apparentHalfSaturation (K j) (Finset.univ.erase j) K D)
            (N j) (D j) <
          carrierInflux (W j) (apparentHalfSaturation (K j) (Finset.univ.erase j) K C)
            (N j) (C j)) ∧
    (∀ (S F L KD Eref q injTest injRef brainTest brainRef : ℝ) (nSites : ℕ),
      0 ≤ S → 0 < F → 0 < L → 0 < KD → 0 < nSites →
      Eref ≠ 0 → q ≠ 0 → injTest ≠ 0 → injRef ≠ 0 →
      ∀ T : CapillaryTransit F (carrierPS Vmax Km KNS S) L nSites KD 0,
        T.free 0 + T.bound 0 ≠ 0 →
        brainTest = T.extraction * (q * injTest) →
        brainRef = Eref * (q * injRef) →
        brainUptakeIndex brainTest brainRef injTest injRef * Eref * F =
          F * (1 - Real.exp (-(carrierPS Vmax Km KNS S / F)))) ∧
    (∀ S : ℝ, 0 ≤ S → 0 < carrierPS Vmax Km KNS S →
      Tendsto (fun F : ℝ =>
        F * (1 - Real.exp (-(carrierPS Vmax Km KNS S / F))) /
          carrierPS Vmax Km KNS S) atTop (𝓝 1))

end WantedExt.Biology.SaturableCarrierTransportWanted
