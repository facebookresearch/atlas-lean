/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SobolevMorrey.BoxKernel

/-! # Pure derivatives and one-sided boxes -/

open MeasureTheory Set MathlibExt.Analysis.BoxKernel
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (E partialDeriv mixedDeriv)

example (f : E 3 → ℝ) : mixedDeriv (Pi.single 1 0) f = f := mixedDeriv_pure 1 0 f

example (f : E 2 → ℝ) : mixedDeriv (Pi.single 0 2) f = partialDeriv 0 (partialDeriv 0 f) :=
  mixedDeriv_pure 0 2 f

example : ∃ (K : E 3 → ℝ) (H : Fin 3 → E 3 → ℝ), (∫ x, K x) = 1 ∧
    (∀ i, BoxTest (fun _ => -2) (fun _ => -1 / 2) (partialDeriv i (H i))) ∧
    ∀ x, K x - 2 ^ 3 * K ((2 : ℝ) • x) = ∑ i, mixedDeriv (Pi.single i 4) (H i) x := by
  obtain ⟨K, H, _, hm, hs, hd, _⟩ := exists_kernel (n := 3) (a := fun _ => -2)
    (b := fun _ => -1) (by intro; norm_num) 4 (by decide)
  refine ⟨K, H, hm, fun i => ?_, hd⟩
  convert (hs i).partial i using 1 <;> funext <;> norm_num
