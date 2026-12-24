/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OneBitCountVariation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open ProbabilityTheory

example {n : ℕ} (p : Fin n → ℝ) (ok : ∀ i,p i∈Set.Icc (0:ℝ) 1) :
    ∃ k≤n,(∑ j∈range (n+2),|poissonBinomialPMF (Fin.cons 1 p) j-
      poissonBinomialPMF (Fin.cons 0 p) j|)/2=poissonBinomialPMF p k := by
  obtain ⟨_,k,h,_,e,_⟩ := one_bit_count_variation p ok 0 1 ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩
  exact ⟨k,h,by simpa using e⟩
