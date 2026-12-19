/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BinaryQuarticPrimitivePowerTable

open Polynomial MetaMathlibExt

example : orderOf (AdjoinRoot.root (X ^ 4 + X + 1 : (ZMod 2)[X])) = 15 :=
  binary_quartic_primitive_power_table.2.2.1
