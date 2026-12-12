/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ConcentratedStratumAuditExtrema
import Mathlib.Tactic

/-! # Extremal allocation of finite-stratum detection probes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, uniform sampling and Algorithm 2.24, p. 24; §3.2, Proposition 3.5, p. 53. Vadhan uses random samples and studies correctness across inputs. The finite-stratum no-replacement audit and its extremal allocations are proved here. -/

open MathlibExt.Probability.ConcentratedStratumAuditExtrema
namespace ConcentratedStratumAuditExtremaTest
-- Two draws in one two-item stratum with one good item cannot both miss; split probes can.
example : miss 2 1 2=0 ∧ miss 2 1 1*miss 2 1 1=1/4 := by norm_num [miss]
end ConcentratedStratumAuditExtremaTest
