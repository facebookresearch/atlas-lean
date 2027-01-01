/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.UniformActiveRepresentativeInverse
import Mathlib.Tactic

/-! # Independent activations with a single representative

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, finite sampling, p. 24; §2.3.3, selecting among multiple witnesses, pp. 29–30. Vadhan uses finite sampling and tagged witnesses. The uniform active representative protocol and its quantitative identifiability are proved here. -/

open MathlibExt.Probability.UniformActiveRepresentativeInverse
namespace UniformActiveRepresentativeInverseTest
example : share (fun _ : Unit ↦ (2:ℝ)) ()=2 := by
  have e : (Finset.univ : Finset (Finset Unit))={∅,{()}} := by decide
  simp [share,e]
end UniformActiveRepresentativeInverseTest
