/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CyclicNumberGapsCyclicCountingFunctionsRegularlyVaryingIndexOne

open Filter Topology MetaMathlibExt

namespace MathlibExtTest.NumberTheory
namespace CyclicNumberGapsCyclicCountingFunctionsRegularlyVaryingIndexOne

open Classical in
example :
    let A (x : ℝ) : ℝ := ((Finset.Icc 1 ⌊x⌋₊).filter IsCyclicNumber).card
    let P (x : ℝ) : ℝ := Nat.primeCounting ⌊x⌋₊
    let C (x : ℝ) : ℝ := ((Finset.Icc 1 ⌊x⌋₊).filter fun n =>
      IsCyclicNumber n ∧ 1 < n ∧ ¬n.Prime).card
    Tendsto (fun x => (A (3 / 2 * x) / A x, P (3 / 2 * x) / P x, C (3 / 2 * x) / C x))
      atTop (𝓝 (3 / 2, 3 / 2, (3 / 2 : ℝ))) := by
  obtain ⟨hA, hP, hC⟩ := cyclicCountingFunctions_regularlyVarying_index_one (3 / 2) (by norm_num)
  exact hA.prodMk_nhds (hP.prodMk_nhds hC)

end CyclicNumberGapsCyclicCountingFunctionsRegularlyVaryingIndexOne
end MathlibExtTest.NumberTheory
