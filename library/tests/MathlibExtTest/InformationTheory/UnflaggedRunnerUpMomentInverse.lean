/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UnflaggedRunnerUpMomentInverse
import Mathlib.Tactic

open InformationTheory MeasureTheory Real

-- For batches of two, raw moments 1 and 4/3 force support endpoint 2 and an
-- equal mixture of the two order statistics.
example (d t : ℝ) (tp : 0<t) (di : d∈Set.Icc (0:ℝ) 1) :
    let M := fun j : ℕ => ∫ x in (0:ℝ)..1,((1-d)*2*x+d*2*(1-x))*(t*x)^j
    M 1=1 → M 2=4/3 → d=1/2 ∧ t=2 := by
  intro M a b
  have z := ((unflagged_runner_up_moment_inverse 0 1 (4/3) (by norm_num)).1 d t).mp
    ⟨tp,di,by convert a using 1; norm_num [M],by convert b using 1; norm_num [M]⟩
  convert z.2 using 1 <;> norm_num [Real.sqrt_div]
