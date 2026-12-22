/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.BoundedLocationShrinkage

open InformationTheory Real
open scoped NNReal

-- Three coordinates at variance one half have best scalar multiplier two fifths.
example := (bounded_location_shrinkage 3 (1 / 2) (by norm_num)).2 (2 / 5)
