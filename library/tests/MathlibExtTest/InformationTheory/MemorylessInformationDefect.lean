/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.MemorylessInformationDefect

open InformationTheory

-- A correlated law on two binary inputs, with independent fair channel noise at each use.
example (p : (Fin 2 → Bool) → ℝ) (hp : ∀ x, 0 ≤ p x) (pn : ∑ x, p x = 1) :=
  memoryless_information_defect (Y := Bool) (fun _ _ _ => (1:ℝ)/2) (by norm_num)
    (by norm_num) p hp pn
