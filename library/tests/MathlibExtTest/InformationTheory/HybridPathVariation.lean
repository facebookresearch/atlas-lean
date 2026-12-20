/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.HybridPathVariation

open InformationTheory Finset

-- Histories under a deterministic all-false process compete against independent fair bits.
example (n : ℕ) := (hybrid_path_variation (fun _ (x : Bool) => if x then (0 : ℝ) else 1)
  (fun _ _ => (1 : ℝ) / 2) (by intro _ x; cases x <;> norm_num) (by norm_num)
  (by simp) (by norm_num) n []).2.2
