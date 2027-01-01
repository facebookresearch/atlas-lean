/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.IndustrialOrganization.CournotFictitiousPlay
import Mathlib.Tactic

/-!
# Tests for fictitious play in a linear Cournot market

* Three firms with $A = 1/2$, so $q^* = 1/4$, from the output $0.7$ for every firm: the first round
  gives $-0.2$, and every round from the second on gives $1/4$.
* Three firms with $A = 1/2$ from the outputs $(1, 0, 0)$: the first two outputs differ by $P_t/2$
  after $t + 1$ rounds, and every output converges to $1/4$.
* The factor $P_1 = 3/4$ lies between $1/\sqrt 2$ and $\sqrt{2/3}$.

The runs are defined by the rule of fictitious play itself, so every hypothesis of the theorems is
proved; no hypothesis is assumed.
-/

namespace DomainsTest.Economics.IndustrialOrganization.CournotFictitiousPlay

open Finset Filter Topology MathlibExt.Economics.Cournot MathlibExt.Economics.Cournot.FictitiousPlay

-- The run of fictitious play of three firms with `A = 1/2` from the profile `q₀`.
private noncomputable def run (q₀ : Fin 3 → ℝ) : ℕ → Fin 3 → ℝ
  | 0 => q₀
  | t + 1 => Adjustment.linearResponse (1 / 2)
      (((t : ℝ) + 1)⁻¹ • ∑ s : Fin (t + 1), run q₀ s)
  decreasing_by exact s.isLt

-- The run starts at `q₀`.
private theorem run_zero (q₀ : Fin 3 → ℝ) : run q₀ 0 = q₀ := by
  rw [run]

-- The run follows the rule of fictitious play.
private theorem run_succ (q₀ : Fin 3 → ℝ) (t : ℕ) : run q₀ (t + 1) =
    Adjustment.linearResponse (1 / 2) ((t + 1 : ℝ)⁻¹ • ∑ s ∈ range (t + 1), run q₀ s) := by
  rw [run, Fin.sum_univ_eq_sum_range (fun s => run q₀ s)]

-- The equilibrium output of three firms with `A = 1/2` is `1/4`.
private theorem eqOutput_three : Adjustment.eqOutput 3 (1 / 2) = 1 / 4 := by
  norm_num [Adjustment.eqOutput]

-- From the output `0.7` for every firm, the first round gives `-0.2`.
example (i : Fin 3) : run (fun _ => 0.7) 1 i = -0.2 := by
  rw [run_succ]
  simp [Adjustment.linearResponse, run_zero]
  norm_num

-- From the output `0.7` for every firm, every round from the second on gives `1/4`.
example {t : ℕ} (ht : 2 ≤ t) : run (fun _ => 0.7) t = fun _ => 1 / 4 := by
  rw [play_eq_eqOutput_of_odd (run_succ _) ⟨1, rfl⟩
    (fun _ _ => by rw [run_zero]) ht, eqOutput_three]

-- From the outputs `(1, 0, 0)`, the first two outputs differ by `P_t / 2` after `t + 1` rounds.
example (t : ℕ) : run ![1, 0, 0] (t + 1) 0 - run ![1, 0, 0] (t + 1) 1 =
    (∏ s ∈ range t, (s + 3 / 2 : ℝ) / (s + 2)) / 2 := by
  rw [play_sub_play (run_succ _), run_zero]
  simp

-- From the outputs `(1, 0, 0)`, every output converges to `1/4`.
example (i : Fin 3) : Tendsto (fun t => run ![1, 0, 0] t i) atTop (𝓝 (1 / 4)) := by
  rw [← eqOutput_three]
  exact tendsto_play (run_succ _) i

-- The factor `P_1 = 3/4` lies between `1/√2` and `√(2/3)`.
example : 1 / √2 ≤ (3 / 4 : ℝ) ∧ (3 / 4 : ℝ) ≤ √(2 / 3) := by
  have h := prod_bounds 1
  norm_num at h
  norm_num
  exact h

end DomainsTest.Economics.IndustrialOrganization.CournotFictitiousPlay
