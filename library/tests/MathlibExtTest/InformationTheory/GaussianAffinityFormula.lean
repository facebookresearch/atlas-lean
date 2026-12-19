/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.GaussianAffinityFormula

open InformationTheory Real
open scoped NNReal

-- Two unit-variance Gaussians with different means, not the zero-distance case.
example := (gaussian_affinity_formula 0 2 1 1 (by norm_num) (by norm_num)).2.1
