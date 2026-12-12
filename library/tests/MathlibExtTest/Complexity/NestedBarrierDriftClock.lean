/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.NestedBarrierDriftClock
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (p c : ℕ → ℝ) (obs : ∀ n, ∃ h u : ℕ → ℝ,
    h 0=0 ∧ h (n+1)=1 ∧ h 1=1/((n:ℝ)+1)^2 ∧ u 0=0 ∧ u (n+1)=0 ∧
    u 1=(((n:ℝ)+1)^3-(n+1))/((n:ℝ)+1)^2 ∧ ∀ j<n,
      h (j+1)=(1-p j)*h j+p j*h (j+2) ∧ u (j+1)=c j+(1-p j)*u j+p j*u (j+2)) :
    p 0=1/4 ∧ c 0=3/2 := by
  let s := fun n : ℕ => (n:ℝ)^2
  let b := fun n : ℕ => (n:ℝ)^3-n
  have inc : StrictMono s := fun i j h => pow_lt_pow_left₀ (by exact_mod_cast h)
    (Nat.cast_nonneg i) (by decide)
  have h := (nested_barrier_drift_clock_inverse s b (by norm_num [s]) (by norm_num [s])
    (by norm_num [b]) (by norm_num [b]) inc).1 p c
  obtain ⟨rfl,rfl⟩ := h.mp (by simpa [s,b] using obs)
  norm_num [s,b]
