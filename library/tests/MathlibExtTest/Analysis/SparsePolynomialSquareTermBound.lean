/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SparsePolynomialSquareTermBound

namespace MathlibExtTest.Analysis.SparsePolynomialSquareTermBound

open MathlibExt.Analysis.SparsePolynomialSquareTermBoundWanted

example : ∃ b : ℕ, ∀ p : Polynomial ℂ, (p ^ 2).support.card ≤ 5 → p.support.card < b := by
  obtain ⟨f, hf⟩ := conjecture_holds
  exact ⟨f 6, fun p hp ↦ lt_of_not_ge fun h ↦ by have := hf 6 (by decide) p h; omega⟩

end MathlibExtTest.Analysis.SparsePolynomialSquareTermBound
