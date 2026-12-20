/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import PhyslibExt.EarthScience.Compartments

/-!
# External solute balance of an open gas-liquid contactor

A single solute is stored in two phases, gas and liquid, with no generation,
consumption, or other storage. At a real time `t`, the real-valued amounts `n_g`
and `n_l` have supplied derivatives `G_in - G_out - N` and `L_in - L_out + N`.
The four port rates are external solute amounts per unit time, measured in the
same units as the signed interphase rate `N` (positive from gas to liquid).
Inlets and outlets enter their balances with opposite signs. Neither the amounts
nor the port rates have sign constraints in the Lean statement, and the rates
are specified only at `t`, not assumed constant over time.

The total derivative is the net external feed, since the same `N` leaves one
phase and enters the other. If both phase derivatives vanish, total inflow equals
total outflow. A nonzero net feed gives a nonzero total derivative; in particular,
net feed `1` gives derivative `1`. No constitutive transfer law, closed-vessel
relaxation, or design by transfer units is asserted.

## References

- Monica Lamm and Laura Jarboe, *Chemical Engineering Separations: A Handbook for Students*,
  LibreTexts, §1.4, “Absorption and Stripping,” Equation (9.1), the absorber operating line.
  The steady balance corresponds to this line at the bottom stage, with the solute rates
  `V′Y_(N+1)`, `L′X_0`, `V′Y_1`, and `L′X_N` at the four ports. The supplied transient
  phase balances extend that steady balance; Equation (9.1) does not state them.
- `EarthScience.hasDerivAt_total_stock` supplies the finite-compartment cancellation.
-/

namespace Domains.Chemistry.Separations.OpenGasLiquidContactor

/-- **External balance of an open gas-liquid contactor.** Let `n_g` and `n_l` be the
real-valued stored amounts of one solute in the gas and liquid phases. At a real time `t`,
let `G_in`, `G_out`, `L_in`, and `L_out` be the external solute inlet and outlet rates of
the respective phases, and `N` the signed internal solute rate (positive from gas to liquid).
All rates are in the same solute amount per unit time; no signs are imposed on the amounts
or external rates. The supplied derivatives at `t` are `G_in - G_out - N` for the gas and
`L_in - L_out + N` for the liquid; there is no other exchange or solute production or loss.

The derivative of the sum is `G_in + L_in - G_out - L_out`, regardless of `N`. If both
phase derivatives vanish at `t`, then `G_in + L_in = G_out + L_out`. A nonzero net external
feed gives a nonzero total derivative, and net feed `1` gives total derivative `1`.
No balances away from `t` or transfer law are required.

The steady conclusion corresponds to the absorber operating line at the bottom stage in
Monica Lamm and Laura Jarboe, *Chemical Engineering Separations: A Handbook for Students*,
LibreTexts, §1.4, “Absorption and Stripping,” Equation (9.1). The transient hypotheses
and conclusions are the extension to time-dependent inventories, not claims of (9.1). -/
public theorem external_balance (n_g n_l : ℝ → ℝ) (t G_in G_out L_in L_out N : ℝ)
    (hGas : HasDerivAt n_g (G_in - G_out - N) t)
    (hLiquid : HasDerivAt n_l (L_in - L_out + N) t) :
    HasDerivAt (fun s => n_g s + n_l s) (G_in + L_in - G_out - L_out) t ∧
    (deriv n_g t = 0 → deriv n_l t = 0 → G_in + L_in = G_out + L_out) ∧
    (G_in + L_in - G_out - L_out ≠ 0 → deriv (fun s => n_g s + n_l s) t ≠ 0) ∧
    (G_in + L_in - G_out - L_out = 1 → HasDerivAt (fun s => n_g s + n_l s) 1 t) := by
  have hTotal : HasDerivAt (fun s => n_g s + n_l s) (G_in + L_in - G_out - L_out) t := by
    -- Index gas by 0 and liquid by 1, and use the instantaneous rates at t.
    let stock : Fin 2 → ℝ → ℝ := ![n_g, n_l]
    let transfer : Fin 2 → Fin 2 → ℝ := ![![0, N], ![0, 0]]
    let external : Fin 2 → ℝ := ![G_in - G_out, L_in - L_out]
    have hPhases : ∀ i : Fin 2, HasDerivAt (stock i)
        ((∑ j : Fin 2, (transfer j i - transfer i j)) + external i) t := by
      simp only [Fin.forall_fin_two, Fin.sum_univ_two, stock, transfer, external,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor
      · convert hGas using 1
        ring
      · convert hLiquid using 1
        ring
    have h := EarthScience.hasDerivAt_total_stock Finset.univ stock
      (fun i j _ => transfer i j) (fun i _ => external i) t (fun i _ => hPhases i)
    simp only [Fin.sum_univ_two, stock, external, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    convert h using 1
    ring
  refine ⟨hTotal, ?_, ?_, ?_⟩
  · intro hg hl
    apply sub_eq_zero.mp
    calc
      G_in + L_in - (G_out + L_out) = deriv n_g t + deriv n_l t := by
        rw [hGas.deriv, hLiquid.deriv]
        ring
      _ = 0 := by rw [hg, hl, zero_add]
  · intro hNonzero
    rwa [hTotal.deriv]
  · intro hUnit
    exact hUnit ▸ hTotal

end Domains.Chemistry.Separations.OpenGasLiquidContactor
