/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.RegularOverpartitionDyadicDensity.PeriodicSieve

open MetaMathlibExt.RegularOverpartitionDyadicDensity Filter Finset
open scoped Topology

-- Zero has no prime factor of exponent one.
example : Tendsto (fun X : ℕ => (((range (X + 1)).filter (· ≠ 0)).card : ℝ) / X)
    atTop (𝓝 1) := by
  apply simple_prime_density 1
  intro n P hk hP hn
  obtain ⟨p, hp⟩ := card_pos.mp hk
  exact (hP p hp).2.2.2 (hn ▸ dvd_zero _)

-- With threshold zero the numerator includes both endpoints.
example : Tendsto (fun X : ℕ => ((X : ℝ) + 1) / X) atTop (𝓝 1) := by
  simpa using simple_prime_density 0 (fun _ => True) (by simp)
