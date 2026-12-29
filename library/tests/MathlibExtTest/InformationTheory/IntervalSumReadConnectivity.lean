/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.IntervalSumReadConnectivity
import Mathlib.Tactic

/-! # Reconstruction from interval-sum reads

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.1, Definition 5.2 and Proposition 5.5, pp. 133–134. Vadhan describes ambiguity through received observations. These noiseless interval counts are not aligned substitution errors; the connectivity characterization is derived here. -/

open MathlibExt.InformationTheory.IntervalSumReadConnectivity
namespace IntervalSumReadConnectivityTest
-- A lone total-count read cannot tell 01 from 10. Their prefix paths agree at the
-- endpoints and disagree at the isolated middle boundary.
private def x (i : Fin 3) : ℤ := if i=2 then 1 else 0
private def y (i : Fin 3) : ℤ := if i=0 then 0 else 1
example : binary x ∧ binary y ∧ same (fun i j ↦ i=0 ∧ j=2) x y ∧ x ≠ y := by
  refine ⟨⟨rfl,?_⟩,⟨rfl,?_⟩,?_,?_⟩
  · intro i; fin_cases i <;> decide +kernel
  · intro i; fin_cases i <;> decide +kernel
  · rintro _ _ ⟨rfl,rfl⟩; decide +kernel
  · intro e; have h := congrFun e 1; norm_num [x,y] at h
end IntervalSumReadConnectivityTest
