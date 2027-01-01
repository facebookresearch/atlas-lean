/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Omics.TwoFactorDesign

/-!
# Boundary cases for two-factor designs
-/

namespace DomainsTest.Biology.TwoFactorDesign

open Domains.Biology.Omics.TwoFactorDesign

example (X : Matrix (Fin 0) (Fin 3) ℝ) : X.rank < 3 :=
  ((two_factor_design X).2.1 (fun i => Fin.elim0 i)).1

example : ![-1, 1, 0] ∈ (!![1, 1, 1] : Matrix (Fin 1) (Fin 3) ℝ).mulVecLin.ker := by
  apply (((two_factor_design _).2.2.1 (by decide) (by intro i; fin_cases i; rfl)).1 _).mpr
  simp

example : (!![1, 0, 0; 1, 1, 0; 1, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ).rank = 3 :=
  ((two_factor_design _).2.2.2 0 1 2 rfl rfl rfl).2.2.1

end DomainsTest.Biology.TwoFactorDesign
