/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.ContinuumMechanics.ControlVolumes

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Open first law with kinetic and potential energy

## i. Overview

At a fixed control volume, take the instantaneous balance of stored internal, kinetic and
potential energy as a model input. There is no moving-boundary work. The inlet and outlet
families are finite and may be empty; the mass-flow magnitudes are nonnegative and the stream
densities are positive. Group the pressure work at each port with the transported internal
energy to obtain the specific enthalpy. Neither the stored nor the transported kinetic and
potential terms are dropped. Heat is positive into the volume; engineering shaft work is
positive out, the opposite of work on the contents.

The steady case sets the storage derivative to zero, not the stream energies to zero. For
example, a steady nozzle can still need its kinetic terms. The theorem also gives the no-flow
and adiabatic cases. No accuracy claim is made about neglecting a small term. The separate
stored-enthalpy calculation assumes derivatives of `U` and `PV`; replacing `U'` by `H'` is
valid exactly when `(PV)' = 0`. For positive fixed `V`, a nonzero pressure derivative gives a
nonzero correction.

## ii. Key results

- `OpenControlVolume.open_first_law`: group the finite-port balance into enthalpy form, then
  specialize it to steady, no-flow and adiabatic conditions. The same theorem records the
  pressure–volume correction to the stored-enthalpy derivative.

## iii. Table of contents

- A. Open first law

## iv. References

- James B. Rawlings and John G. Ekerdt, *Chemical Reactor Analysis and Design Fundamentals*,
  2nd edition, paperback, 7th printing, Nob Hill Publishing, November 2026,
  §6.1, Eqs. (6.2)–(6.5), pp. 273–275, and §6.2, from Eq. (6.7) to Eq. (6.8), p. 276.
  <https://sites.engineering.ucsb.edu/~jbraw/chemreacfun/>
-/

namespace OpenControlVolume

open ControlVolumes
open scoped BigOperators

/-! ## A. Open first law -/

/-- **Open first law with kinetic and potential energy.** For a fixed control volume at time `t`,
let `E = U + K + Φ` be the stored internal, kinetic and potential energy. Take finite families
of inlet and outlet streams with mass-flow magnitudes `ṁ ≥ 0` and densities `ρ > 0`. Assume
`E'` equals the inlet sum minus the outlet sum of `ṁ * (e + v² / 2 + g * z) + ṁ * (p / ρ)`,
plus signed heat input `Q` and signed shaft power `w` done on the contents. Here `e` is specific
internal energy, `p` pressure, `v` speed, `z` elevation and `g` gravitational acceleration. The
port pressure work is counted once, and no moving-boundary work is included. The balance
hypothesis expresses each rate through `ControlVolumes.portEnergyRate`: the product of area
and normal speed is supplied as `ṁ / ρ` using factors `1` and `ṁ / ρ`, and the velocity is
represented by a singleton vector of length `|v|`. This algebraic parametrization imposes
no geometric or velocity-profile assumption beyond the stated lumped port rates.

Then `E' = inlet - outlet + Q - W`, where the sums now use `ṁ * (h + v² / 2 + g * z)` with
specific enthalpy `h = e + p / ρ`, and `W = workOut w` is shaft power done by the contents on
the surroundings. Empty sums are zero. Steady operation (`E' = 0`) balances the net stream,
heat and shaft terms without omitting any stream energies. If every mass flow vanishes then
`E' = Q - W`; if `Q = 0` then `E' = inlet - outlet - W`.

For separately supplied derivatives of `U` and `PV` at `t`, `H = U + PV` has derivative
`U' + (PV)'`, so `H' = U'` exactly when `(PV)' = 0`. At constant positive volume `V`, if
`P` has derivative `P'`, the product has derivative `V * P'`, which is nonzero if `P' ≠ 0`.
Here `P` is the pressure in the volume, not a port pressure. Constant volume by itself does
not justify replacing `U'` by `H'`.

Source: James B. Rawlings and John G. Ekerdt, *Chemical Reactor Analysis and Design Fundamentals*,
2nd edition, paperback, 7th printing, §6.1, Eqs. (6.2)–(6.5), pp. 273–275, and §6.2,
Eqs. (6.7)–(6.8), p. 276. The port sums extend the source's one-inlet/one-outlet equation (and
allow arbitrary real port
mass flows $\dot m_k$); its work-on convention is converted to shaft work out, with boundary work
set to zero. -/
public theorem open_first_law {ι ο : Type*} [Fintype ι] [Fintype ο]
    {mi ei pi ρi vi zi : ι → ℝ} {mo eo po ρo vo zo : ο → ℝ} {g Q w t : ℝ}
    {U K Φ : ℝ → ℝ}
    (hρi : ∀ i, 0 < ρi i) (hρo : ∀ o, 0 < ρo o)
    (hbalance : HasDerivAt (fun τ => U τ + K τ + Φ τ)
      ((∑ i, portEnergyRate (ρi i) 1 (mi i / ρi i) (ei i) (pi i) g (zi i)
          (fun _ : Fin 1 => vi i)) -
        (∑ o, portEnergyRate (ρo o) 1 (mo o / ρo o) (eo o) (po o) g (zo o)
          (fun _ : Fin 1 => vo o)) + Q + w) t) :
    let inlet := ∑ i, mi i * (specificEnthalpy (ei i) (pi i) (ρi i) + vi i ^ 2 / 2 + g * zi i)
    let outlet := ∑ o, mo o * (specificEnthalpy (eo o) (po o) (ρo o) + vo o ^ 2 / 2 + g * zo o)
    let W := ProcessPorts.workOut w
    HasDerivAt (fun τ => U τ + K τ + Φ τ) (inlet - outlet + Q - W) t ∧
      (HasDerivAt (fun τ => U τ + K τ + Φ τ) 0 t → inlet - outlet + Q - W = 0) ∧
      ((∀ i, mi i = 0) → (∀ o, mo o = 0) → HasDerivAt (fun τ => U τ + K τ + Φ τ) (Q - W) t) ∧
      (Q = 0 → HasDerivAt (fun τ => U τ + K τ + Φ τ) (inlet - outlet - W) t) ∧
      (∀ {P V : ℝ → ℝ} {U' PV' : ℝ}, HasDerivAt U U' t →
        HasDerivAt (fun τ => P τ * V τ) PV' t →
        HasDerivAt (fun τ => U τ + P τ * V τ) (U' + PV') t ∧
          (HasDerivAt (fun τ => U τ + P τ * V τ) U' t ↔ PV' = 0)) ∧
      (∀ {P : ℝ → ℝ} {V P' : ℝ}, 0 < V → HasDerivAt P P' t →
        HasDerivAt (fun τ => P τ * V) (V * P') t ∧
          (P' ≠ 0 → ¬ HasDerivAt (fun τ => P τ * V) 0 t)) := by
  intro inlet outlet W
  have group (m e p ρ v z : ℝ) (hρ : ρ ≠ 0) :
      portEnergyRate ρ 1 (m / ρ) e p g z (fun _ : Fin 1 => v) =
        m * (specificEnthalpy e p ρ + v ^ 2 / 2 + g * z) := by
    simp only [portEnergyRate_eq_massFlow hρ, mul_one, mul_div_cancel₀ _ hρ, dotProduct,
      Fin.sum_univ_one, pow_two]
  have hin :
      (∑ i, portEnergyRate (ρi i) 1 (mi i / ρi i) (ei i) (pi i) g (zi i) (fun _ : Fin 1 => vi i)) =
        inlet :=
    Finset.sum_congr rfl fun i _ => group (mi i) (ei i) (pi i) (ρi i) (vi i) (zi i) (hρi i).ne'
  have hout :
      (∑ o, portEnergyRate (ρo o) 1 (mo o / ρo o) (eo o) (po o) g (zo o) (fun _ : Fin 1 => vo o)) =
        outlet :=
    Finset.sum_congr rfl fun o _ => group (mo o) (eo o) (po o) (ρo o) (vo o) (zo o) (hρo o).ne'
  rw [hin, hout] at hbalance
  have hsign : inlet - outlet + Q + w = inlet - outlet + Q - W :=
    (ProcessPorts.firstLaw_iff_workOut _ (inlet - outlet + Q) w).mp rfl
  rw [hsign] at hbalance
  refine ⟨hbalance, hbalance.unique, ?_, ?_, ?_, ?_⟩
  · intro hmi hmo
    simpa only [inlet, outlet, hmi, hmo, zero_mul, Finset.sum_const_zero, sub_zero, zero_add]
      using hbalance
  · intro hQ
    simpa only [hQ, add_zero] using hbalance
  · intro P V U' PV' hU hPV
    have hH : HasDerivAt (fun τ => U τ + P τ * V τ) (U' + PV') t := hU.add hPV
    refine ⟨hH, ?_⟩
    constructor
    · intro h
      exact add_left_cancel ((hH.unique h).trans (add_zero U').symm)
    · intro h
      simpa only [h, add_zero] using hH
  · intro P V P' hV hP
    have hPV : HasDerivAt (fun τ => P τ * V) (V * P') t := by
      simpa only [mul_comm P' V] using hP.mul_const V
    exact ⟨hPV, fun hP' hzero => (mul_ne_zero hV.ne' hP') (hPV.unique hzero)⟩

end OpenControlVolume
