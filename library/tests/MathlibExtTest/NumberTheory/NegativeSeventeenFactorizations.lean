/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NegativeSeventeenFactorizations

open MetaMathlibExt

example : ¬ Prime (2 : Zsqrtd (-17)) := minus_seventeen_two_irreducible_not_prime.2
