/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.AffineHistogramBinSelection
import Mathlib.Tactic

open InformationTheory

-- At b = 1 (slope two), one bin minimizes risk for three observations but not for four.
example (n : ℕ) :
    (∀ j : ℕ, let K : ℝ := j+1
      (-1/3)/(n+1:ℝ)+(1+1/(n+1:ℝ))/3 ≤
        (K-1-1/3)/(n+1:ℝ)+(1+1/(n+1:ℝ))/(3*K^2)) ↔ n≤2 := by
  have h := (affine_histogram_bin_selection n 1).2.2
  have cutoff : (((n:ℝ)+1)+1)*1^2≤4 ↔ n≤2 := by
    constructor
    · intro z; exact_mod_cast (show (n:ℝ)≤2 by linarith only [z])
    · intro z; linarith only [show (n:ℝ)≤2 by exact_mod_cast z]
  convert h.trans cutoff using 1; push_cast; ring_nf
