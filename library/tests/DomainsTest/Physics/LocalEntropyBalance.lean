/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Physics.LocalEntropyBalance
import Batteries.Tactic.Lint.Misc
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear

open WantedExt.Physics
open scoped BigOperators

local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Event" => ℝ × Space

-- A scalar field linear in time and in the first coordinate sees both transport terms.
example (z : Event) (v : Space) :
    entropyMaterialDeriv (fun _ => v) (fun w => w.1 + w.2 0) z = 1 + v 0 := by
  let coord := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) 0
  have hx : HasFDerivAt (fun x : Space => z.1 + x 0) coord z.2 := coord.hasFDerivAt.const_add z.1
  have ht : HasDerivAt (fun t : ℝ => t + z.2 0) 1 z.1 := (hasDerivAt_id z.1).add_const _
  simp [entropyMaterialDeriv, ht.deriv, inner_gradient_right, hx.fderiv, coord]

-- The direction of differentiation is the second stress index, not the first.
example (z : Event) (stress : Fin 3 → Fin 3 → ℝ) :
    entropyViscousPower (fun w => w.2 1 • EuclideanSpace.single 0 1) (fun _ => stress) z =
      stress 0 1 := by
  let shear := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) 1).smulRight
    (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  change (∑ i, ∑ j, stress i j * (fderiv ℝ shear z.2 (EuclideanSpace.single j 1)) i) = _
  rw [shear.fderiv]
  simp [shear, Fin.sum_univ_three, PiLp.single_apply]

-- Opposite species fluxes have zero total mass flux. If only the first chemical potential
-- is nonzero, the gradient of μ/T still enters with the opposite sign to the heat term.
example (z : Event) (T μ : Event → ℝ) (q j : Space) (hT : 0 < T z)
    (hd : DifferentiableAt ℝ T z) (hμ : DifferentiableAt ℝ μ z) :
    entropyDivergence (fun w => (1 / T w) • (q - μ w • j)) z =
      inner ℝ q (gradient (fun x => 1 / T (z.1, x)) z.2) -
        inner ℝ j (gradient (fun x => μ (z.1, x) / T (z.1, x)) z.2) := by
  let potentials (α : Fin 2) : Event → ℝ := if α = 0 then μ else fun _ => 0
  have hp (α) : DifferentiableAt ℝ (potentials α) z := by
    by_cases h : α = 0 <;> simp [potentials, h, hμ]
  have h := local_entropy_balance 2 (by decide) z (fun _ => 1) (fun _ => 0) (fun _ => 0) T
    (fun _ => 0) (fun _ => 0) (fun _ _ => 1 / 2) potentials
    (fun α _ => if α = 0 then j else -j) (fun _ => q) (fun _ _ _ => 0)
    zero_lt_one hT (differentiableAt_const _) (differentiableAt_const _) (differentiableAt_const _)
    hd (differentiableAt_const _) (differentiableAt_const _) (fun _ => differentiableAt_const _) hp
    (fun _ => differentiableAt_const _) (differentiableAt_const _) (differentiableAt_const _)
    (by norm_num [Fin.sum_univ_two]) (by simp [Fin.sum_univ_two]) (by simp [entropyDivergence])
    (by simp [entropyMaterialDeriv, entropyDivergence])
    (by simp [entropyMaterialDeriv, entropyDivergence, entropyViscousPower])
    (by simp [entropyMaterialDeriv])
  simpa [Fin.sum_univ_two, potentials, entropyViscousPower] using h.2.1

-- Inspect the proof term directly: the wrapper's `nolint` exempts it from ordinary `#lint`.
/--
info: 7 unused arguments:
  argument 2: (hK : 0 < K)
  argument 18: (he_diff : DifferentiableAt ℝ e z)
  argument 21: (hP_diff : DifferentiableAt ℝ P z)
  argument 23: (hc_diff : ∀ (α : Fin K), DifferentiableAt ℝ (c α) z)
  argument 27: (hstress_diff : DifferentiableAt ℝ stress z)
  argument 28: (hc_sum : ∑ α, c α z = 1)
  argument 29: (hJ_sum : ∑ α, J α z = 0)
-/
#guard_msgs in
run_meta (← Batteries.Tactic.Lint.unusedArguments.test ``local_entropy_balance).forM Lean.logInfo
