/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.FadingFlashEnergy

open InformationTheory Real Finset

-- The cutoff estimate applies even when one of the transmitted symbols is idle.
example := (fading_flash_energy (N := 2) (by norm_num)).2.2.2
  (fun b : Bool => if b then (4:ℝ) else 0) (by intro b; cases b <;> norm_num)
  (by norm_num) 1 (by norm_num)
