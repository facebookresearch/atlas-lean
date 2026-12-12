/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.Separations.CountercurrentBalance
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace WantedExt.Chemistry.KremserWanted

open scoped Topology

/-- For a natural number of stages $N$ and a real absorption factor $A$, the Kremser transfer
coefficient is $N/(N+1)$ when $A=1$ and $(A^{N+1}-A)/(A^{N+1}-1)$ otherwise. In the latter branch, a
quotient with zero denominator is assigned the value zero. -/
public noncomputable def kremserCoefficient (N : ℕ) (A : ℝ) : ℝ :=
  if A = 1 then (N : ℝ) / ((N : ℝ) + 1)
  else (A ^ (N + 1) - A) / (A ^ (N + 1) - 1)

/-- With solute-free entering liquid, the outgoing liquid solute flow is the
loss of solute flow from the gas, by the external component balance. -/
private theorem absorbed_component_flow (N : ℕ) (hN : 0 < N) (L V : ℝ)
    (hL : 0 < L) (hV : 0 < V) (x y : ℕ → ℝ) (hzero : x 0 = 0)
    (hstage : ∀ k < N, L * x k + V * y (k + 2) =
      L * x (k + 1) + V * y (k + 1)) :
    L * x N = V * y (N + 1) - V * y 1 := by
  have h := Domains.Chemistry.Separations.CountercurrentBalance.external_component_balance
    N hN (fun _ => L) (fun _ => V) x y (fun _ _ => hL) (fun _ _ => hV) hstage
  simp only [hzero, mul_zero, zero_add] at h
  linarith only [h]

/-- **Kremser equation for a dilute countercurrent absorber.** There are `N ≥ 1`
equilibrium stages, constant positive liquid and gas carrier flows `L` and `V`,
and a linear equilibrium law of positive slope `m`. Liquid enters at `x 0 = 0`,
gas enters at `y (N + 1)`, and the stages satisfy component balances.

For `A = L / (m * V)`, the absorbed solute flow is `kremserCoefficient N A`
times the entering gas solute flow. For positive entering solute flow, the absorbed
fraction is `(A^(N+1) - A) / (A^(N+1) - 1)` when `A ≠ 1`, and `N / (N+1)`
when `A = 1`. For zero entering solute flow, every liquid and gas solute flow
in the finite cascade is zero; the coefficient still describes linear transfer.
The coefficient belongs to `[0, 1]`, and `N / (N+1)` is the punctured limit
of the rational expression at `A = 1`.

Source: L. Lamm and L. Jarboe, *Chemical Engineering Separations: A Handbook
for Students*, LibreTexts, §1.4, “Absorption and Stripping,” absorption factor
Equation 8.1 and operating line Equation 9.1.
https://eng.libretexts.org/Bookshelves/Chemical_Engineering/Chemical_Engineering_Separations%3A_A_Handbook_for_Students_(Lamm_and_Jarboe)/01%3A_Chapters/1.04%3A_Absorption_and_Stripping -/
public theorem_wanted kremser_equation (N : ℕ) (hN : 0 < N) (L V m : ℝ)
    (hL : 0 < L) (hV : 0 < V) (hm : 0 < m) (x y : ℕ → ℝ)
    (hzero : x 0 = 0)
    (hstage : ∀ k < N, L * x k + V * y (k + 2) =
      L * x (k + 1) + V * y (k + 1))
    (heq : ∀ k < N, y (k + 1) = m * x (k + 1)) :
    let A := L / (m * V)
    let qIn := V * y (N + 1)
    L * x N = kremserCoefficient N A * qIn ∧
    (0 < qIn →
      (A ≠ 1 → L * x N / qIn = (A ^ (N + 1) - A) / (A ^ (N + 1) - 1)) ∧
      (A = 1 → L * x N / qIn = (N : ℝ) / ((N : ℝ) + 1))) ∧
    (qIn = 0 →
      (∀ k ≤ N, L * x k = 0) ∧ (∀ k ≤ N, V * y (k + 1) = 0)) ∧
    kremserCoefficient N A ∈ Set.Icc (0 : ℝ) 1 ∧
    Filter.Tendsto (fun a : ℝ => (a ^ (N + 1) - a) / (a ^ (N + 1) - 1))
      (𝓝[≠] (1 : ℝ)) (𝓝 ((N : ℝ) / ((N : ℝ) + 1)))

end WantedExt.Chemistry.KremserWanted
