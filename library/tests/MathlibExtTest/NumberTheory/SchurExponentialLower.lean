/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SchurExponentialLower

open MathlibExt.NumberTheory MathlibExt.Combinatorics.SchurNumbersWanted

example : 13 ≤ schurNumber 3 := schurNumber_exponential_lower 3 (by decide)

example : 121 ≤ schurNumber 5 := schurNumber_exponential_lower 5 (by decide)

#print axioms schurNumber_exponential_lower
