/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.NeutralYieldThreeLabelFlattening
import Mathlib.Tactic

/-! # Equal-yield filtering under two conditional atom caps

Vadhan bounds source atoms for min-entropy. This joint filter design equalizes yields, not the two
conditional laws, and enforces the cap on both.

Source: [Salil P. Vadhan, *Pseudorandomness* (§6.1.2, Definition 6.9, p.
173)][vadhan2012pseudorandomness]. -/

namespace NeutralYieldThreeLabelFlatteningTest
open MathlibExt.InformationTheory.NeutralYieldThreeLabelFlattening

example : fits ![1/2,1/4,1/4] ![1/4,1/2,1/4] (4/9) (3/4) ![2/3,2/3,1] := by
  refine ⟨by norm_num,by norm_num [Fin.sum_univ_three],by norm_num [Fin.sum_univ_three],?_⟩
  intro i; fin_cases i <;> norm_num

end NeutralYieldThreeLabelFlatteningTest
