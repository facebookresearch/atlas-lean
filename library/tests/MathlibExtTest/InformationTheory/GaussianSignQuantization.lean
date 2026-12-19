/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.GaussianSignQuantization

open InformationTheory Real
open scoped NNReal

-- The mean-squared distortion formula specializes to the standard normal.
example := (gaussian_sign_quantization 1 (by norm_num)).2.1 0
