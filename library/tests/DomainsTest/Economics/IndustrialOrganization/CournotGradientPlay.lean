/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.IndustrialOrganization.CournotGradientPlay
import Mathlib.Tactic

/-!
# Tests for gradient play and partial adjustment in a linear Cournot market

* The market with price $2 - \sum_j q_j$ and unit cost $1$: $A = 1/2$, and the gradient step
  $\eta = 1/4$ is the partial adjustment of speed $\kappa = 1/2$.
* Three firms with $A = 1/2$, so $q^* = 1/4$:
  * speed $\kappa = 1/2$ from the output $0.7$ for every firm: every firm produces $1/4$ after one
    round;
  * speed $\kappa = 1/4$ from the outputs $(1, 0, 0)$: every output converges to $1/4$;
  * speed $\kappa = 1$, the simultaneous best reply, from the outputs $1/4 + 1/10$: the outputs do
    not converge to $1/4$.

The runs are defined by the rule of the adjustment itself, so every hypothesis of the theorems is
proved; no hypothesis is assumed.
-/

namespace DomainsTest.Economics.IndustrialOrganization.CournotGradientPlay

open Finset Filter Topology MathlibExt.Economics.Cournot MathlibExt.Economics.Cournot.GradientPlay

-- The run of partial adjustment of three firms with `A = 1/2` and speed `κ` from `q₀`.
private noncomputable def run (κ : ℝ) (q₀ : Fin 3 → ℝ) : ℕ → Fin 3 → ℝ
  | 0 => q₀
  | t + 1 => (1 - κ) • run κ q₀ t + κ • Adjustment.linearResponse (1 / 2) (run κ q₀ t)

-- The run follows the rule of the adjustment.
private theorem run_succ (κ : ℝ) (q₀ : Fin 3 → ℝ) (t : ℕ) : run κ q₀ (t + 1) =
    (1 - κ) • run κ q₀ t + κ • Adjustment.linearResponse (1 / 2) (run κ q₀ t) :=
  rfl

-- The equilibrium output of three firms with `A = 1/2` is `1/4`.
private theorem eqOutput_three : Adjustment.eqOutput 3 (1 / 2) = 1 / 4 := by
  norm_num [Adjustment.eqOutput]

-- The profit `x (2 - (x + r)) - x` has the derivative `1 - r - 2x`.
example (r x : ℝ) : HasDerivAt (fun y => profit 2 1 1 y r) (1 - r - 2 * x) x := by
  have h := hasDerivAt_profit 2 1 1 r x
  convert h using 1
  ring

-- With `a = 2`, `b = 1` and `c = 1`, the gradient step `1/4` moves every firm half of the way to
-- its best reply.
example (p : Fin 3 → ℝ) (i : Fin 3) :
    p i + 1 / 4 * (2 - 1 - 1 * (∑ j, p j - p i) - 2 * 1 * p i) =
      (1 - 1 / 2) * p i + 1 / 2 * Adjustment.linearResponse (1 / 2) p i := by
  have h := gradientStep_eq (a := 2) (b := 1) (c := 1) one_ne_zero (1 / 4) p i
  norm_num at h ⊢
  linarith

-- At the speed `1/2`, from the output `0.7` for every firm, every firm produces `1/4` after one
-- round.
example (i : Fin 3) : run (1 / 2) (fun _ => 0.7) 1 i = 1 / 4 := by
  rw [play_eq (run_succ _ _) 1 i, eqOutput_three]
  simp [run]
  norm_num

-- At the speed `1/4`, from the outputs `(1, 0, 0)`, every output converges to `1/4`.
example (i : Fin 3) : Tendsto (fun t => run (1 / 4) ![1, 0, 0] t i) atTop (𝓝 (1 / 4)) := by
  have h := tendsto_play (run_succ (1 / 4) ![1, 0, 0]) (by norm_num) (by norm_num) i
  rwa [eqOutput_three] at h

-- At the speed `1`, from the outputs `1/4 + 1/10`, the outputs do not converge to `1/4`.
example (i : Fin 3) :
    ¬ Tendsto (fun t => run 1 (fun _ => 1 / 4 + 1 / 10) t i) atTop (𝓝 (1 / 4)) := by
  rw [← eqOutput_three]
  refine not_tendsto_play (run_succ _ _) (Or.inr (by norm_num)) (ε := 1 / 10) (by norm_num)
    (fun j => ?_) i
  rw [eqOutput_three]
  rfl

end DomainsTest.Economics.IndustrialOrganization.CournotGradientPlay
