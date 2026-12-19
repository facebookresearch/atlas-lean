/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PosteriorListBudgets
import Mathlib.Tactic

/-! # A larger list on the more informative observation

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012, §5.1, Definition 5.3, p. 133, imposes a per-word list cap. The finite example contrasts it with a cap on the mean. -/

open InformationTheory.PosteriorListBudgets Finset
namespace PosteriorListBudgetsTest

private noncomputable def law (a : Fin 3 × Bool) : ℝ :=
  if a.2 then (if a.1 = 2 then 0 else 1/4) else 1/6

-- Both observations have mass one half. At the first observation the posterior is uniform
-- on three messages, whereas at the other it is uniform on two. The best average-size-one
-- decoder spends both slots on the latter observation and none on the former.
example : size law (threshold law (1/2) 1) = 1 ∧ success law (threshold law (1/2) 1) = 1/2 := by
  norm_num [size,success,threshold,Fintype.sum_prod_type,Fin.sum_univ_three,law]

-- Under a per-observation cap of one, even randomized policies cannot beat 5/12.
example (u : Fin 3 × Bool → ℝ) (hu : ∀ a, 0 ≤ u a)
    (cap : ∀ b, (∑ i, u (i,b)) ≤ 1) : success law u ≤ 5/12 := by
  have f := cap false; have t := cap true; have z := hu (2,true)
  simp only [Fin.sum_univ_three] at f t
  norm_num [success,Fintype.sum_prod_type,Fin.sum_univ_three,law]
  linarith

-- A fractional budget of 3/4 mixes the inclusive two-element list with the empty list.
-- Its success is 3/8, equal to the price bound; a deterministic policy cannot attain
-- mean size 3/4 when both observations have mass one half.
example : size law (threshold law (1/2) (3/4)) = 3/4 ∧
    success law (threshold law (1/2) (3/4)) = 3/8 := by
  norm_num [size,success,threshold,Fintype.sum_prod_type,Fin.sum_univ_three,law]

end PosteriorListBudgetsTest
