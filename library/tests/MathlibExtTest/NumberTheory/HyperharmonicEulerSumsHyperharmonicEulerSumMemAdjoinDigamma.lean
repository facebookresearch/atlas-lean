/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HyperharmonicEulerSumsHyperharmonicEulerSumMemAdjoinDigamma

namespace MathlibExtTest.NumberTheory.HyperharmonicEulerSumsHyperharmonicEulerSumMemAdjoinDigamma

open MetaMathlibExt

private lemma shift_not_int (m : ℤ) : ((-3 : ℂ) + Complex.I) ≠ m := by
  intro h
  have him := congrArg Complex.im h
  norm_num at him

-- The shift lies to the left of the real-part bound in the duality theorem.
example :
    Summable (fun n : ℕ =>
      ‖generalizedHyperharmonic (n + 2) 2 2 /
        (((n + 2 : ℕ) : ℂ) + ((-3 : ℂ) + Complex.I)) ^ (4 : ℤ)‖) := by
  exact
    (hyperharmonicEulerSum_mem_adjoin_digamma 2 3 2 (by decide) (by decide)
      _ shift_not_int).1.norm

example :
    let a := (-3 : ℂ) + Complex.I
    (hyperharmonicEulerSum 2 2 4 a) ^ 2 + (Complex.digamma a + Real.eulerMascheroniConstant) ∈
      Algebra.adjoin (IntermediateField.adjoin ℚ {a})
        ({Complex.digamma a + Real.eulerMascheroniConstant} ∪
          Set.range (fun j : ℕ => iteratedDeriv (j + 1) Complex.digamma a) ∪
          Set.range fun j : ℕ => riemannZeta (j + 2)) := by
  dsimp only
  apply add_mem
  · apply pow_mem
    exact
      (hyperharmonicEulerSum_mem_adjoin_digamma 2 3 2 (by decide) (by decide)
        _ shift_not_int).2
  · exact Algebra.subset_adjoin (Or.inl (Or.inl rfl))

end MathlibExtTest.NumberTheory.HyperharmonicEulerSumsHyperharmonicEulerSumMemAdjoinDigamma
