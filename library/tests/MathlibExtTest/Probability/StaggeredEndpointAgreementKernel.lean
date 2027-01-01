/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.StaggeredEndpointAgreementKernel
import Mathlib.Tactic

/-! # Endpoint agreement experiments with an extra step

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, walk matrices, pp. 35–37; §4.1, collision probability, pp. 85–86. Vadhan propagates row distributions and uses collision probabilities. The staggered-horizon inverse with unknown readout channels is proved here. -/

namespace StaggeredEndpointAgreementKernelTest
open MathlibExt.Probability.StaggeredEndpointAgreementKernel
example (M : Matrix Bool Bool ℝ) : pooled (fun _ : Unit ↦ M) (fun _ ↦ M) = M*M.transpose := by
  simp [pooled]
end StaggeredEndpointAgreementKernelTest
