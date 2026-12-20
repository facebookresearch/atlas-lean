/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.Log.PazukiLogarithmicComparison

open Real

-- The two conclusions, Corollary 1.3 (1) and the form of Remark 1.5, for any `g ≥ 1`, `r ≥ 2`.
example (g r : ℕ) (hg : 1 ≤ g) (hr : 2 ≤ r) (hΘ hF P : ℝ) (h0 : 0 ≤ hΘ)
    (hbost : -((g : ℝ) / 2) * log (2 * π) ≤ hF)
    (hlow : Pazuki.m r g ≤ hΘ - hF / 2 - P / 4) (hup : hΘ - hF / 2 - P / 4 ≤ Pazuki.M r g)
    (hP : |P| ≤ Pazuki.C g * log (max hΘ 1 + 2)) :
    |hΘ - hF / 2| ≤ Pazuki.C₁ g r * log (max hΘ 1 + 2) :=
  (Pazuki.abs_sub_le_C₁_mul_log_of_bounds g r hg hr hΘ hF P h0 hbost hlow hup hP).1

example (g r : ℕ) (hg : 1 ≤ g) (hr : 2 ≤ r) (hΘ hF P : ℝ) (h0 : 0 ≤ hΘ)
    (hbost : -((g : ℝ) / 2) * log (2 * π) ≤ hF)
    (hlow : Pazuki.m r g ≤ hΘ - hF / 2 - P / 4) (hup : hΘ - hF / 2 - P / 4 ≤ Pazuki.M r g)
    (hP : |P| ≤ Pazuki.C g * log (max hΘ 1 + 2)) :
    |max hΘ 1 - max hF 1 / 2| ≤ Pazuki.C₁ g r * log (max hΘ 1 + 2) :=
  (Pazuki.abs_sub_le_C₁_mul_log_of_bounds g r hg hr hΘ hF P h0 hbost hlow hup hP).2

-- With a vanishing period term (`P = 0`, e.g. all `det(Im τ_σ) = 1`), the matrix-lemma
-- hypothesis is automatic once `C(g) ≥ 0`.
example (g r : ℕ) (hg : 1 ≤ g) (hr : 2 ≤ r) (hΘ hF : ℝ) (h0 : 0 ≤ hΘ)
    (hbost : -((g : ℝ) / 2) * log (2 * π) ≤ hF)
    (hlow : Pazuki.m r g ≤ hΘ - hF / 2) (hup : hΘ - hF / 2 ≤ Pazuki.M r g) :
    |hΘ - hF / 2| ≤ Pazuki.C₁ g r * log (max hΘ 1 + 2) := by
  have hC : 0 ≤ Pazuki.C g := by
    have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
    have : 0 ≤ log (4 * (g : ℝ)) := log_nonneg (by linarith)
    unfold Pazuki.C
    positivity
  have hL : 0 ≤ log (max hΘ 1 + 2) := log_nonneg (by linarith [le_max_right hΘ 1])
  exact (Pazuki.abs_sub_le_C₁_mul_log_of_bounds g r hg hr hΘ hF 0 h0 hbost (by simpa using hlow)
    (by simpa using hup) (by simpa using mul_nonneg hC hL)).1

#print axioms Pazuki.abs_sub_le_C₁_mul_log_of_bounds
