/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Coding.RandomParityWeightSpectrum

open Cslib.CodingTheory

-- A random check on two bits has one weight-one kernel word on average.
example := random_parity_weight_spectrum 2 1 1 (by decide)
