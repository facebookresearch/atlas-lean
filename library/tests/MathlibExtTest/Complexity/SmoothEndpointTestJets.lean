/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SmoothEndpointTestJets
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example := smooth_endpoint_test_jets.1 5
example := smooth_endpoint_test_jets.2.2 (Polynomial.X^3+1)
