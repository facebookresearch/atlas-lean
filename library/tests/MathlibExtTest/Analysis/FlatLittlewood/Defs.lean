/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.FlatLittlewood.Defs

open MathlibExt.Analysis.FlatLittlewood

-- The frequency sets for `n = 3`.
example : oddRange 3 = {1, 3, 5} := by decide

example : evenRange 3 = {2, 4, 6} := by decide
