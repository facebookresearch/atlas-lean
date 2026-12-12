/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.EdgeSourceAbortComponents
import Mathlib.Tactic

/-! # Exact bit extraction with abstention on edge sources

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.2, Definition 6.9, k-sources, p. 173; deterministic extraction, p. 175. Vadhan considers deterministic extraction from finite weak sources. The maximal accepting support and component classification for a family of two-point sources are proved here. -/

namespace EdgeSourceAbortComponentsTest
open MathlibExt.InformationTheory.EdgeSourceAbortComponents
example : fair (fun i j : Bool ↦ i≠j) some := by
  intro i j h; cases i <;> cases j <;> simp_all

example : ¬ fair (fun _ _ : Unit ↦ True) (fun _ ↦ some true) := by
  intro h; have := h () () trivial; norm_num at this
end EdgeSourceAbortComponentsTest
