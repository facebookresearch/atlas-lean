/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic

import PhyslibExt.EarthScience.PorousEnergyPorts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Inventory balance for a nonperiodic finite-volume chain

One explicit step changes the inventory by boundary inflow and cell sources.

## i. Overview

Multiply each cell's average and source rate by its width. The resulting amounts obey the
unit-width stock ledger: shared interior fluxes cancel, leaving the two boundary fluxes and the
sum of the width-weighted sources. No relation between the two boundary fluxes is assumed.

## ii. Key results

* `FluidDynamics.FiniteVolumeInventory.nonperiodic_inventory_balance`: the one-step balance.

## iii. Table of contents

* A. Width-weighted inventory

## iv. References

* University of Münster, *Numerical Methods I*, Chapter 2, §2.2: the conservative upwind update.
* `EarthScience.stock_add_mul_wellCellRate`: the stock ledger used here with unit width.
-/

namespace FluidDynamics.FiniteVolumeInventory

open scoped BigOperators

/-! ## A. Width-weighted inventory -/

/-- **Inventory of a nonperiodic finite-volume scheme.** For positive cell widths, one explicit
step with shared face fluxes and cellwise source rates changes the width-weighted sum of the
cell averages by the time step times the sum of the net boundary inflow and the width-weighted
source total. This identity concerns conservation only, not stability or convergence. -/
public theorem nonperiodic_inventory_balance {n : ℕ} (width u r : Fin n → ℝ)
    (F : Fin (n + 1) → ℝ) (dt : ℝ) (hwidth : ∀ i, 0 < width i) :
    (∑ i, width i * (u i - dt / width i * (F i.succ - F i.castSucc) + dt * r i)) -
      (∑ i, width i * u i) =
        dt * (F 0 - F (Fin.last n)) + dt * ∑ i, width i * r i := by
  let unitWidth : {x : ℝ // 0 < x} := ⟨1, zero_lt_one⟩
  have hcell (i : Fin n) :
      width i * (u i - dt / width i * (F i.succ - F i.castSucc) + dt * r i) =
        width i * u i + dt * EarthScience.wellCellRate unitWidth F (fun j => width j * r j) i := by
    rw [EarthScience.wellCellRate_apply]
    change _ = width i * u i + dt * (-(F i.succ - F i.castSucc) / 1 + (width i * r i) / 1)
    simp only [div_one]
    field_simp [ne_of_gt (hwidth i)]
    ring
  simp_rw [hcell]
  have hstock := (EarthScience.stock_add_mul_wellCellRate unitWidth dt
    (fun i => width i * u i) F (fun i => width i * r i)).2
  change 1 * (∑ i, (width i * u i +
    dt * EarthScience.wellCellRate unitWidth F (fun j => width j * r j) i)) = _ at hstock
  simp only [one_mul] at hstock
  rw [hstock]
  ring

end FluidDynamics.FiniteVolumeInventory
