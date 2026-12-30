/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeClosure.TruncatedExpansion
import Mathlib.Tactic

open Finset MathlibExt.NumberTheory.PrimeClosure

-- When all the required divisibility frequencies are exact, only the
-- relative error remains, with constants independent of the order.
example : ∃ a L : ℝ, 1 < a ∧ 0 < L ∧ ∀ (X S : Finset ℕ) (k : ℕ) {Y : ℝ},
    1 ≤ Y → (∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ Y) →
    (∀ t ⊆ S, (∏ p ∈ t, (p : ℝ)) ≤ Y ^ (2 * k + 4) →
      ((hits X t).card : ℝ) = weight t * X.card) →
    |((sift X S).card : ℝ) - (∏ p ∈ S, (1 - (p : ℝ)⁻¹)) * X.card| ≤
      L / a ^ k * (∏ p ∈ S, (1 - (p : ℝ)⁻¹)) * X.card := by
  obtain ⟨a, L, ha, hl, h⟩ := weighted_sieve
  refine ⟨a, L, ha, hl, fun X S k Y hy hs he => ?_⟩
  have hb := h X S (fun _ => 1) X.card k (M := X.card) hy hs (le_refl 0)
    (by simp) (by simp) (by
      intro t ht hk
      have hh := he t ht hk
      have h' := congrArg (fun x : ℝ => (x : ℂ)) hh
      push_cast at h'
      simp [h', hh])
  simpa [-Complex.ofReal_prod, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Real.norm_eq_abs] using hb
