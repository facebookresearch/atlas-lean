/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SeedReplicationIntegerDesign
import Mathlib.Tactic

/-! # Integer replication with shared pilot variation

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, oracle sampling, p. 24; §3.5.4, second moments of sample averages, pp. 68–69. Vadhan expands the variance of a sample average. Shared-pilot covariance, setup work and the exact replication rule are proved here. -/

open MathlibExt.Probability.SeedReplicationIntegerDesign
namespace SeedReplicationIntegerDesignTest
-- With equal variance components and setup two, one and two repeats are tied.
example : loss 1 1 2 1=loss 1 1 2 2 := by norm_num [loss]
end SeedReplicationIntegerDesignTest
