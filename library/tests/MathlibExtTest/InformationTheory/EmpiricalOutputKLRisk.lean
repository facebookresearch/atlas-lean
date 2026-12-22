/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.EmpiricalOutputKLRisk

open InformationTheory

-- The empirical risk formula includes a deterministic channel: its rows can have zero atoms.
example (n : ℕ) (hn : 0 < n) := empirical_output_kl_risk (X := Bool) (Y := Bool)
  (fun _ => 1/2) (fun x y => if x = y then 1 else 0) (by norm_num) (by norm_num)
  (fun x y => by split <;> norm_num) (by simp) (by intro y; cases y <;> norm_num) n hn
