/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.SharpJensenShannonVariation

open InformationTheory Real

-- Both extremizers in the theorem are available at distance one half.
example := sharp_jensen_shannon_variation.2 (1 / 2) (by norm_num) (by norm_num)
