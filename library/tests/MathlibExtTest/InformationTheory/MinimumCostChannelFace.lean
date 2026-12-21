/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.MinimumCostChannelFace

open InformationTheory

-- With cost c(a)=a on natural symbols, every admissible block is all zeros.
-- Even a randomized encoder cannot improve the uniform two-message success probability.
example {n : ℕ} {Y : Type*} (W : (Fin n → ℕ) → PMF Y) (D : Y → PMF (Fin 2)) := by
  have h := minimum_cost_channel_face (n := n) (fun a : ℕ => (a : ℝ)) 0
    (fun a => Nat.cast_nonneg a) W D
  exact h.2.2 0 (by simp) (fun a ha => by exact_mod_cast ha) 1
