/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.SystemsBiology.LckAutophosphorylation

/-!
# Tests for bistability from autophosphorylation at a single site

* For the reduced equation with $A = k_1 = k_4 = 1$, $k_8 = 13$, $B = 5$ and $K_{M1} = 1/6$, the
  steady states $1/6$ and $1/3$ are Lyapunov stable, and $1/5$, which lies between two steady
  states, is not a steady state.
* With an external kinase, all rates equal to $1$ and the reaction $X + Y \to 2Y$ absent,
  $(x, y, c, d, e, f) = (1, 2, 2, 1, 2, 2)$ is a steady state with all concentrations positive and
  totals $A = 6$, $B = 4$ and $C = 3$, and it is the only one with these totals.
-/

namespace DomainsTest.Biology.SystemsBiology.LckAutophosphorylation

open MathlibExt.Analysis.ODE Domains.Biology.SystemsBiology.LckAutophosphorylation

/-- The two stable steady states of the reduced equation are Lyapunov stable. -/
theorem lyapunovStable_outer :
    IsLyapunovStable (fun y : ℝ => 1 * (1 - y) ^ 2 + 13 * (1 - y) * y - 5 * 1 * y / (1 / 6 + y))
        (1 / 6) ∧
      IsLyapunovStable
        (fun y : ℝ => 1 * (1 - y) ^ 2 + 13 * (1 - y) * y - 5 * 1 * y / (1 / 6 + y)) (1 / 3) := by
  obtain ⟨-, -, -, ⟨h6, h3⟩, -⟩ := reduced_bistable
  exact ⟨h6.isLyapunovStable, h3.isLyapunovStable⟩

/-- The value $1/5$, between the steady states $1/6$ and $1/4$, is not a steady state of the
reduced equation. -/
theorem not_steadyState_one_fifth :
    1 * (1 - (1 / 5 : ℝ)) ^ 2 + 13 * (1 - 1 / 5) * (1 / 5) - 5 * 1 * (1 / 5) / (1 / 6 + 1 / 5) ≠
      0 := by
  obtain ⟨-, hzero, -⟩ := reduced_bistable
  intro h
  rcases (hzero (1 / 5) (by norm_num)).1 h with h1 | h1 | h1 <;> norm_num at h1

/-- With all rates equal to $1$, the positive steady state with totals $A = 6$, $B = 4$, $C = 3$ is
$(1, 2, 2, 1, 2, 2)$. -/
theorem steadyState_rates_one {x y c d e f : ℝ}
    (hpos : 0 < x ∧ 0 < y ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧ 0 < f)
    (hss : -1 * x ^ 2 + 1 * c - 1 * e * x + 1 * d = 0 ∧ 1 * e * x - (1 + 1) * d = 0 ∧
      -1 * e * x + (1 + 1) * d = 0 ∧ 1 * f * y - (1 + 1) * c = 0 ∧
      -1 * f * y + (1 + 1) * c = 0 ∧ 1 * x ^ 2 - 1 * f * y + 1 * c + 1 * d = 0)
    (hA : x + y + c + d = 6) (hB : c + f = 4) (hC : d + e = 3) :
    x = 1 ∧ y = 2 ∧ c = 2 ∧ d = 1 ∧ e = 2 ∧ f = 2 :=
  externalKinase_steadyState_unique one_pos one_pos one_pos one_pos one_pos one_pos one_pos hpos
    (by norm_num) hss (by norm_num) (by linarith) (by linarith) (by linarith)

end DomainsTest.Biology.SystemsBiology.LckAutophosphorylation
