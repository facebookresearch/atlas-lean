/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Ribosome flow on a ring

The cyclic flow conserves total occupancy. For a common edge flux, equality of the
occupancy and vacancy products determines the $n$th power of that flux.
-/

@[expose] public section

namespace Biology.RibosomeFlowRing

open Set

variable {n : ℕ} [NeZero n]

/-- For a nonempty ring with real rates and occupancies, the flux out of site $i$ is
$\lambda_i x_i (1-x_{i+1})$, with the successor taken modulo $n$.

Source: ATLAS, *Optimal total density of the ribosome flow model on a ring* (model). -/
noncomputable def flux (rates x : Fin n → ℝ) (i : Fin n) : ℝ :=
  rates i * x i * (1 - x (i + 1))

/-- For a nonempty ring, the velocity at site $i$ is the flux out of its cyclic predecessor
minus the flux out of $i$. Both rates and occupancies are real vectors.

Source: ATLAS, *Optimal total density of the ribosome flow model on a ring* (model). -/
noncomputable def vectorField (rates x : Fin n → ℝ) (i : Fin n) : ℝ :=
  flux rates x (i - 1) - flux rates x i

/-- On a nonempty ring with arbitrary real rates, every solution on $[0,\infty)$ has
the same sum of occupancies at every nonnegative time as at time zero. No bounds on the
occupancies are needed. This unrestricted version is derived here.

Source: ATLAS, *Optimal total density of the ribosome flow model on a ring* (model). -/
theorem sum_eq_initial {rates : Fin n → ℝ} {x : ℝ → Fin n → ℝ}
    (hx : IsIntegralCurveOn x (fun _ => vectorField rates) (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    ∑ i, x t i = ∑ i, x 0 i := by
  have hd : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt (fun v => ∑ i, x v i) 0 (Ici 0) u := by
    intro u hu
    have hsum : ∑ i, vectorField rates (x u) i = 0 := by
      simp only [vectorField, Finset.sum_sub_distrib, sub_eq_zero]
      exact Equiv.sum_comp (Equiv.subRight 1) (flux rates (x u))
    have h : HasDerivWithinAt (fun v => ∑ i, x v i) (∑ i, vectorField rates (x u) i)
        (Ici 0) u :=
      HasDerivWithinAt.fun_sum fun i _ => hasDerivWithinAt_pi.mp (hx u hu) i
    rwa [hsum] at h
  refine (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
    (fun u hu => (hd u hu).differentiableWithinAt) ?_ ht self_mem_Ici
  intro u hu
  rw [← toSpanSingleton_derivWithin, (hd u hu).derivWithin (uniqueDiffOn_Ici _ _ hu)]
  simp

/-- On a nonempty ring with real rates and occupancies, if all edge fluxes equal $R$ and
$\prod_i x_i = \prod_i (1-x_i)$, then $R^n = (\prod_i \lambda_i)(\prod_i x_i)^2$.

This identity for arbitrary balanced profiles is derived here.

Source: ATLAS, *Optimal total density of the ribosome flow model on a ring* (Expansion). -/
theorem pow_eq_of_balance {rates x : Fin n → ℝ} {R : ℝ}
    (hflux : ∀ i, flux rates x i = R) (hbal : ∏ i, x i = ∏ i, (1 - x i)) :
    R ^ n = (∏ i, rates i) * (∏ i, x i) ^ 2 := by
  have hshift : (∏ i, (1 - x (i + 1))) = ∏ i, (1 - x i) :=
    Equiv.prod_comp (Equiv.addRight 1) (fun i => 1 - x i)
  calc
    R ^ n = ∏ i, flux rates x i := by simp [hflux]
    _ = (∏ i, rates i) * (∏ i, x i) ^ 2 := by
      simp only [flux, Finset.prod_mul_distrib, hshift, ← hbal, mul_assoc, sq]

end Biology.RibosomeFlowRing
