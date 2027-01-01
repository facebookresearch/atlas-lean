/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MixtureProposalScoreProjection
import Mathlib.Tactic

/-! # Optimal label scores under mixture sampling

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §2.3.3, Theorem 2.34, pp. 29–30. Vadhan samples oracle values and uses an enlarged proposal space for DNF counting. Karp, Luby and Madras, "Monte Carlo approximation algorithms for enumeration problems", J. Algorithms 10 (1989), §5, p. 435 (not read; unverified), give the calibration condition, the unbiasedness it gives and the score with conditional mean $1/|\mathrm{cov}(s)|$. The risk identity and its equality case are the squared-error Rao–Blackwell decomposition (not read; unverified), with conditioning on the sampled point. -/

open MathlibExt.Probability.MixtureProposalScoreProjection Finset
namespace MixtureProposalScoreProjectionTest
-- Both labels sample the same single point, with weights 1/4 and 3/4. Returning four on
-- the rare label and zero otherwise has the correct mean but greater risk than returning one.
private noncomputable def q (j : Bool) (_ : Unit) : ℝ := if j then 1/4 else 3/4
private def z (j : Bool) (_ : Unit) : ℝ := if j then 4 else 0
example : balanced q (fun _ ↦ 1) () = 1 ∧ (∑ j, q j ()*(z j ()-1)^2) = 3 := by
  norm_num [balanced,marginal,MathlibExt.Probability.Process.EventJumpHold.totalRate,q,z,
    Fintype.sum_bool]
end MixtureProposalScoreProjectionTest
