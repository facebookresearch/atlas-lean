/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.AsymptoticHammingBound

open Filter Real
open scoped Topology
open MathlibExt.Combinatorics.Coding.HammingSpherePacking

-- A binary family whose relative distance tends to one cannot have positive limiting rate.
example {n d : ℕ → ℕ} {R : ℝ} (hn : Tendsto n atTop atTop)
    (hd : ∀ j, 0 < d j) (hdn : ∀ j, d j ≤ n j) (C : ∀ j, Finset (Fin (n j) → Fin 2))
    (hC : ∀ j, (C j).Nonempty)
    (hsep : ∀ j, ∀ a ∈ C j, ∀ b ∈ C j, a ≠ b → d j ≤ hammingDist a b)
    (hR : Tendsto (fun j ↦ log (C j).card / (n j * log 2)) atTop (𝓝 R))
    (hδ : Tendsto (fun j ↦ (d j : ℝ) / n j) atTop (𝓝 1)) : R ≤ 0 := by
  have h := asymptotic_hamming_bound (q := 2) (by decide) hn hd hdn C hC hsep hR hδ
  simpa [Real.qaryEntropy_two, Real.binEntropy_two_inv, Real.log_pos one_lt_two |>.ne'] using h
