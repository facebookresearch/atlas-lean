/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.CommonGraphsChromaticNumberOpenGardenProblem59952

/-! # A consequence of unbounded chromatic number for common graphs -/

namespace MathlibExtTest.GraphTheory.CommonGraphsChromaticNumberOpenGardenProblem59952

open MathlibExt.GraphTheory.CommonGraphsChromaticNumberOpenGardenProblem59952Wanted

example : ∃ (k : ℕ) (G : SimpleGraph (Fin k)), IsCommon G ∧ 17 < G.chromaticNumber := by
  by_contra! h
  exact commonGraphsBoundedChromatic_refuted ⟨17, h⟩

end MathlibExtTest.GraphTheory.CommonGraphsChromaticNumberOpenGardenProblem59952
