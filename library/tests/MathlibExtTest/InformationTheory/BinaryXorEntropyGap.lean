/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BinaryXorEntropyGap
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! # Diagnostics for XOR entropy: independent bits and equality at the boundary -/

namespace MathlibExtTest.InformationTheory.BinaryXorEntropyGap

open MathlibExt.InformationTheory.BinaryXorEntropyGap
open scoped NNReal ENNReal

-- Check the parameter against two independent Bernoulli draws, not a coupled pair.
example (p q : PMF Bool) :
    ((p.bind (fun a ↦ q.map (fun b ↦ a ^^ b))) true).toReal = xorProb (p true).toReal (q true).toReal := by
  have hfalse (r : PMF Bool) : (r false).toReal = 1 - (r true).toReal := by
    have h := congrArg ENNReal.toReal r.tsum_coe
    rw [tsum_fintype, Fintype.sum_bool, ENNReal.toReal_add (r.apply_ne_top _) (r.apply_ne_top _),
      ENNReal.toReal_one] at h
    linarith
  simp [PMF.bind_apply, PMF.map_apply, tsum_fintype, ENNReal.toReal_add, ENNReal.mul_ne_top,
    PMF.apply_ne_top, hfalse, xorProb]

-- A constant first bit changes nothing, even if the other bit has intermediate entropy.
example (q : ℝ) : entropyBits (xorProb 0 q) - entropyBits q = 0 := by simp [xorProb]

-- A fair second bit is already maximally entropic.
example (p : ℝ) : entropyBits (xorProb p (1 / 2)) - entropyBits (1 / 2) = 0 := by
  rw [show xorProb p (1 / 2) = 1 / 2 by unfold xorProb; ring, sub_self]

-- One constant works on the entire quarter-to-three-quarter-bit band.
example : ∃ θ > 0, ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ Set.Icc (0 : ℝ) 1,
    entropyBits p ∈ Set.Icc (1 / 4) (3 / 4) → entropyBits q ∈ Set.Icc (1 / 4) (3 / 4) →
      θ ≤ entropyBits (xorProb p q) - entropyBits q := by
  convert exists_uniform_entropyBits_gap (τ := 1 / 4) (by constructor <;> norm_num) using 1; norm_num

end MathlibExtTest.InformationTheory.BinaryXorEntropyGap
