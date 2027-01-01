/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CappedSourceVariationRadius
import Mathlib.Tactic

/-! # Statistical distance to atom caps

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1, Definition 6.2 and Lemma 6.3(7), p. 169; Definition 6.9, p. 173. Vadhan defines statistical distance and a min-entropy source by a uniform atom cap. The exact projection cost, nonuniform caps and minimizer characterization are derived here. -/

open MathlibExt.Probability.CappedSourceVariationRadius Finset
namespace CappedSourceVariationRadiusTest
open MathlibExt.Combinatorics.Coding.LosslessCondenserExpansion renaming tv → moved

-- One atom exceeds the half-mass cap by 1/4. The two small atoms have unused capacities
-- in ratio 1:2, so proportional refill yields the vector (1/2,1/3,1/6).
private noncomputable def p : Fin 3 → ℝ := ![3/4,1/4,0]
private noncomputable def c (_ : Fin 3) : ℝ := 1/2
example : moved p c = 1/4 ∧ refill p c = ![1/2,1/3,1/6] := by
  constructor
  · norm_num [moved,p,c,Fin.sum_univ_succ]
  · funext i; fin_cases i <;> norm_num [refill,moved,p,c,Fin.sum_univ_succ]

-- When the caps already equal the source, both excess and slack vanish.
example : refill p p = p := by funext i; simp [refill]

end CappedSourceVariationRadiusTest
