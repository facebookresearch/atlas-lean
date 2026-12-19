/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.TwoVariableEntropyRegion

open InformationTheory Real

-- Entropies strictly between independence and identical copies need no limiting argument.
example := two_variable_entropy_region (3 / 2) 2 (5 / 2) (by norm_num) (by norm_num) (by norm_num)
