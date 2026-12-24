/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.MonochromeTripleColorRisk
import Mathlib.Tactic

/-! # Joint monochromatic triple events

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.4, Definition 2.37 and random coloring, pp. 31–32; §3.5.4, second moments, pp. 68–69. Vadhan averages a random bipartition over edges. The calculations here concern three-vertex constraints under random vertex colors, not edge-color Ramsey existence or a worst-case triangle bound. -/

open MathlibExt.Combinatorics.MonochromeTripleColorRisk Finset
namespace MonochromeTripleColorRiskTest
-- Two triples sharing an edge force all four of their vertices to have the same
-- color. Exactly two of the sixteen colorings satisfy both constraints.
example : #{c : Fin 4 → Bool | mono {0,1,2} c ∧ mono {0,1,3} c}=2 := by decide +kernel
end MonochromeTripleColorRiskTest
