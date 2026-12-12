/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Ecology.TwoPatchDiffusionSteadyStates

/-! # Tests for Richards growth and two-patch steady states

`richards_uniqueness_conditions` on concrete parameters: logistic growth ($p^\pm = 1$, $r^\pm = 1$,
$K^- = 1$, $K^+ = 2$, $d^+ = 1$) meets $\mathbf{C2}^+$ for every $\kappa \in (0, 2)$, while for
$p^+ = 1/2$ the condition fails for some $\kappa$; $\mathbf M^-$ and the sign of $f^+$ beyond its
carrying capacity are read off at single points.
-/

namespace DomainsTest.Biology.Ecology.TwoPatchDiffusionSteadyStates

open Domains.Biology.Ecology.TwoPatchDiffusionSteadyStates Set

/-- Logistic growth on both sides meets $\mathbf{C2}^+$ for every $\kappa \in (0, 2)$. -/
example : ∀ κ ∈ Ioo (0 : ℝ) 2, ∀ u ∈ Ioo κ 2,
    0 ≤ deriv (deriv fun v =>
      (∫ s in (0 : ℝ)..v, 1 * s * (1 - (s / 2) ^ (1 : ℝ))) / 1 /
        deriv (fun w => (∫ s in (0 : ℝ)..w, 1 * s * (1 - (s / 2) ^ (1 : ℝ))) / 1) v ^ 2) u :=
  ((richards_uniqueness_conditions (rm := 1) (Km := 1) (pm := 1) (rp := 1) (Kp := 2) (pp := 1)
    (dp := 1) one_pos one_pos one_pos one_pos one_lt_two one_pos one_pos).2.2.2).2 le_rfl

/-- For $p^+ = 1/2$, $\mathbf{C2}^+$ fails for some $\kappa \in (0, 2)$. -/
example : ¬ ∀ κ ∈ Ioo (0 : ℝ) 2, ∀ u ∈ Ioo κ 2,
    0 ≤ deriv (deriv fun v =>
      (∫ s in (0 : ℝ)..v, 1 * s * (1 - (s / 2) ^ (1 / 2 : ℝ))) / 1 /
        deriv (fun w => (∫ s in (0 : ℝ)..w, 1 * s * (1 - (s / 2) ^ (1 / 2 : ℝ))) / 1) v ^ 2) u :=
  fun h => absurd ((richards_uniqueness_conditions (rm := 1) (Km := 1) (pm := 1) (rp := 1)
    (Kp := 2) (pp := 1 / 2) (dp := 1) one_pos one_pos one_pos one_pos one_lt_two (by norm_num)
    one_pos).2.2.2.1 h) (by norm_num)

/-- $\mathbf M^-$ at the left carrying capacity: the logistic $f^-$ is decreasing at $u = 1$. -/
example : deriv (fun u : ℝ => 1 * u * (1 - (u / 1) ^ (1 : ℝ))) 1 < 0 :=
  (richards_uniqueness_conditions (rm := 1) (Km := 1) (pm := 1) (rp := 1) (Kp := 2) (pp := 1)
    (dp := 1) one_pos one_pos one_pos one_pos one_lt_two one_pos one_pos).2.1 1
    ⟨le_rfl, one_le_two⟩

/-- Beyond its carrying capacity $K^+ = 2$ the logistic $f^+$ is negative, at $u = 3$. -/
example : (1 : ℝ) * 3 * (1 - (3 / 2) ^ (1 : ℝ)) < 0 :=
  ((richards_uniqueness_conditions (rm := 1) (Km := 1) (pm := 1) (rp := 1) (Kp := 2) (pp := 1)
    (dp := 1) one_pos one_pos one_pos one_pos one_lt_two one_pos one_pos).1 1 2 1 one_pos
    two_pos one_pos).2.2.2.2.2.2 3 (by norm_num)

end DomainsTest.Biology.Ecology.TwoPatchDiffusionSteadyStates
