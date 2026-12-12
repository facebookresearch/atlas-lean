/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SubsampleThirdMomentNullSize
import Mathlib.Tactic

open Finset InformationTheory

-- At half sampling, a four-record centered population has zero cubic readout
-- even if the population itself is skewed.
example {Ω : Type*} [Fintype Ω] (x : Fin 4 → ℝ) (cx : ∑ i, x i = 0) (w : Ω → ℝ)
    (b : Ω → Fin 4 → ℝ)
    (inc : ∀ i j k, (∑ s,w s*(b s i*b s j*b s k)) =
      if i=j ∧ j=k then 1/2 else if i=j ∨ j=k ∨ i=k then 1/6 else 0) :
    (∑ s,w s*(∑ i,x i*b s i)^3)=0 := by
  have h := subsample_third_moment_null_size x cx w b 2 (by decide) (by decide) (by decide)
  have z := h (by intro i j k; convert inc i j k using 1; norm_num)
  have e := z.1; norm_num at e; exact e
