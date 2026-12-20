/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GaussianGcdTwoRootsMinusOneModFortyOne

open MetaMathlibExt

example : Associated (EuclideanDomain.gcd ((32 : GaussianInt) + ⟨0, 1⟩) 41) ⟨5, 4⟩ :=
  (gaussian_gcd_two_roots_minus_one_mod_41 32).2.2 (by decide)
