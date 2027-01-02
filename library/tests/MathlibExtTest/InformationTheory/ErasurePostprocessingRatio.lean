/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.ErasurePostprocessingRatio

open InformationTheory Real

-- Half the bits can be erased while the supremum of these post-processing ratios stays one.
example := (erasure_postprocessing_ratio (t := 1/2) (by constructor <;> norm_num)).2.2
