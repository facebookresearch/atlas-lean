/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.IntertemporalChoice.QuasiHyperbolic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for quasi-hyperbolic discounted utility

The value at the final period is the utility of that period, the case $\beta = 1$ is exponential
discounted utility, which at the final period is also the utility of that period, and a
three-period stream evaluated at period zero with $\beta = 2/3$ and $\delta = 1$ gives every
future period the weight $2/3$. The ranking is reflexive, at the final period one stream is
weakly preferred to another exactly when its last utility is at least as large, and at period
zero with $\beta = 2/3$ and $\delta = 1$ the stream $(1, 0, 3)$, worth $3$, is weakly preferred to
the stream $(0, 3, 0)$, worth $2$.
-/

namespace DomainsTest.Economics.IntertemporalChoice.QuasiHyperbolic

open Domains.Economics.IntertemporalChoice

-- At the final period the sum is empty: $U_T^{\beta, \delta}(u) = u_T$.
example (T : ℕ) (β δ : ℝ) (u : Fin (T + 1) → ℝ) :
    quasiHyperbolicUtility β δ u (Fin.last T) = u (Fin.last T) := by
  have h : Finset.Ioi (Fin.last T) = ∅ := Finset.Ioi_eq_empty.mpr fun b _ => Fin.le_last b
  simp [quasiHyperbolicUtility, h]

-- With $\beta = 1$ the value is exponential discounted utility.
example (T : ℕ) (δ : ℝ) (u : Fin (T + 1) → ℝ) (t : Fin (T + 1)) :
    quasiHyperbolicUtility 1 δ u t = exponentialDiscountedUtility δ u t := by
  rw [exponentialDiscountedUtility, ← Finset.insert_Ioi, Finset.sum_insert Finset.notMem_Ioi_self]
  simp [quasiHyperbolicUtility]

-- At the final period exponential discounted utility is the utility of that period.
example (T : ℕ) (δ : ℝ) (u : Fin (T + 1) → ℝ) :
    exponentialDiscountedUtility δ u (Fin.last T) = u (Fin.last T) := by
  have h : Finset.Ici (Fin.last T) = {Fin.last T} := by
    ext s
    simp only [Finset.mem_Ici, Finset.mem_singleton]
    exact ⟨fun hs => le_antisymm (Fin.le_last s) hs, fun hs => hs ▸ le_rfl⟩
  simp [exponentialDiscountedUtility, h]

-- Three periods evaluated at period zero, with $\beta = 2/3$ and $\delta = 1$: the current
-- period gets weight one and each later period the weight $2/3$.
example (u : Fin 3 → ℝ) :
    quasiHyperbolicUtility (2 / 3) 1 u 0 = u 0 + 2 / 3 * u 1 + 2 / 3 * u 2 := by
  have h : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
  simp [quasiHyperbolicUtility, h]
  ring

-- At the final period the ranking compares the last utilities only.
example (T : ℕ) (β δ : ℝ) (u v : Fin (T + 1) → ℝ) :
    QuasiHyperbolicWeaklyPrefers β δ (Fin.last T) u v ↔ v (Fin.last T) ≤ u (Fin.last T) := by
  have h : Finset.Ioi (Fin.last T) = ∅ := Finset.Ioi_eq_empty.mpr fun b _ => Fin.le_last b
  simp [QuasiHyperbolicWeaklyPrefers, quasiHyperbolicUtility, h]

-- Every stream is weakly preferred to itself.
example (T : ℕ) (β δ : ℝ) (t : Fin (T + 1)) (u : Fin (T + 1) → ℝ) :
    QuasiHyperbolicWeaklyPrefers β δ t u u :=
  le_refl _

-- At period zero with $\beta = 2/3$ and $\delta = 1$: $(1, 0, 3)$ is worth
-- $1 + \frac23 (0 + 3) = 3$ and $(0, 3, 0)$ is worth $0 + \frac23 (3 + 0) = 2$.
example : QuasiHyperbolicWeaklyPrefers (2 / 3) 1 (0 : Fin 3) ![1, 0, 3] ![0, 3, 0] := by
  have h : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
  simp [QuasiHyperbolicWeaklyPrefers, quasiHyperbolicUtility, h]

end DomainsTest.Economics.IntertemporalChoice.QuasiHyperbolic
