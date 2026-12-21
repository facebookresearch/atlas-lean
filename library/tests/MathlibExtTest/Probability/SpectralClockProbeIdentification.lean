/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SpectralClockProbeIdentification
import Mathlib.Tactic

/-! # Identifying a bounded observation clock

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.50 and walk eigenvalues, pp. 37–39. Vadhan describes spectral expansion for regular walk matrices. The identification half is the uniqueness of polynomial interpolation (Vadhan, §2.1, Lemma 2.4 and the remark after it, p. 14); the ambiguity half is proved here. -/

open MathlibExt.Probability.SpectralClockProbeIdentification
namespace SpectralClockProbeIdentificationTest
-- At eigenvalue -1 the deterministic times zero and two give the same response.
example : Polynomial.eval (-1) (1 : Polynomial ℝ) = Polynomial.eval (-1) (Polynomial.X^2) := by
  norm_num
end SpectralClockProbeIdentificationTest
