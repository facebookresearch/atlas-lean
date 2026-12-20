/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.LocalRepairErasureTransversals
import Mathlib.Tactic

/-! # Erasures hitting every local repair

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(2)–(4), pp. 160–161; §7.5.1, Definition 7.37, p. 243. Vadhan asks about weight and systematic coordinates and defines randomized correction under errors. The deterministic erasure transversal and packing statements are derived here. -/

open MathlibExt.InformationTheory.LocalRepairErasureTransversals Finset Submodule
namespace LocalRepairErasureTransversalsTest
-- Three copies of one generator column: either helper repairs the target on its own.
-- Erasing just one cannot block it, but erasing both leaves a genuine obstruction.
private def g (_ : Fin 3) : ℚ := 1
example : Blocks (K := ℚ) g 0 {1,2} := by
  apply (obstruction g 0 _).mpr; refine ⟨LinearMap.id,by norm_num [g],?_⟩
  intro i hi _; fin_cases i <;> simp_all
example : ¬Blocks (K := ℚ) g 0 {1} := by
  intro bad; obtain ⟨f,nz,cover⟩ := (obstruction g 0 _).mp bad
  have e := cover 2 (by decide) nz; simp at e
end LocalRepairErasureTransversalsTest
