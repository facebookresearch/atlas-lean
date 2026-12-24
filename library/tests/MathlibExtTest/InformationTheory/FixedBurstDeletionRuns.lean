/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FixedBurstDeletionRuns
import Mathlib.Tactic

/-! # Distinct outputs from a fixed-length deletion burst

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.1, Definition 5.2 and Proposition 5.5, pp. 133–134, for the coding setting (distance by aligned substitutions). The distinct-output count is due to V. Levenshtein, *Asymptotically optimum binary code with correction for losses of one or two adjacent bits*, as stated in C. Schoeny, A. Wachter-Zeh, R. Gabrys and E. Yaakobi, *Codes Correcting a Burst of Deletions or Insertions*, arXiv:1602.06820v2, §IV, equation (2) (not read; unverified). Schoeny et al. state the count for binary words whose length is a multiple of the burst length, in run-count form; the Lean statement covers any alphabet and any word length. -/

open MathlibExt.InformationTheory.FixedBurstDeletionRuns Finset
namespace FixedBurstDeletionRunsTest
-- An alternating binary word is periodic at shift two. Every length-two deletion gives
-- the same observation. At shift one all adjacent symbols disagree instead.
private def x (i : ℕ) := i%2
example : ((range 5).image (readBurst x 2 4)).card=1 ∧
    ((range 5).image (readBurst x 1 4)).card=5 := by decide +kernel
end FixedBurstDeletionRunsTest
