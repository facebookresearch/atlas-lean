/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.ProductTestingHellingerThreshold

open InformationTheory Filter Real MathlibExt.Probability.MarkovMixing
open scoped Topology

-- In particular the distinguishability criterion applies when the laws on Bool vary with n.
example (p q : ℕ → Bool → ℝ) (hp : ∀ n x, 0 ≤ p n x) (hq : ∀ n x, 0 ≤ q n x)
    (hn : ∀ n, ∑ x, p n x = 1) (hm : ∀ n, ∑ x, q n x = 1) :=
  (product_testing_hellinger_threshold p q hp hq hn hm).2
