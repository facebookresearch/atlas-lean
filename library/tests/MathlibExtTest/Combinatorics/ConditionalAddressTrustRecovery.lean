/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ConditionalAddressTrustRecovery
import Mathlib.Tactic

/-! # Latent bucket recovery from noisy replicas conditionally independent given the hidden bucket

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2–3.5.3, random addresses and collisions, pp. 64–67; §6.1.2, source masses, pp. 171–173. Vadhan studies random address maps and finite sources. The two replicas, label-dependent trust and exact recovery threshold are proved here. -/

open MathlibExt.Combinatorics.ConditionalAddressTrustRecovery
namespace ConditionalAddressTrustRecoveryTest
example : test (fun _ : Unit ↦ (1:ℝ)) (fun _ ↦ 1) (fun _ ↦ 1/3) (fun _ ↦ 2) (fun _ ↦ 3)=6 := by
  norm_num [test]
end ConditionalAddressTrustRecoveryTest
