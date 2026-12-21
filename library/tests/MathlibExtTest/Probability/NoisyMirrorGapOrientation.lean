/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.NoisyMirrorGapOrientation
import Mathlib.Tactic

/-! # Global orientation from perturbed fold and distance transforms

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
*Foundations and Trends in Theoretical Computer Science* 7(1–3) (2011, © 2012), 1–336,
published December 2012 version, §6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan compares distributions through event probabilities. The noisy finite-probe inversion with one common orientation is local. -/

namespace NoisyMirrorGapOrientationTest
open Polynomial

-- At a symmetric reference, opposite first-order site changes cost second order in gaps.
example (S t : ℝ[X]) : let d := X-X^2
    (S+t*d)*(S-t*d)-S^2 = -(t^2*d^2) := by dsimp only; ring

end NoisyMirrorGapOrientationTest
