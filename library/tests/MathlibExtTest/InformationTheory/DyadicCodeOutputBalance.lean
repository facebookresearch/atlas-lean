/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.DyadicCodeOutputBalance

-- Codewords 0, 10, 11 have unequal lengths but balanced emitted bits.
example := (InformationTheory.dyadic_code_output_balance
  (.node () .nil (.node () .nil .nil))).2 (by decide)
