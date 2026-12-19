/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PellSixNormThree

open MetaMathlibExt

-- Both orbit directions are needed: the inverse unit gives (3,−1).
example : pellSixNormThreePoint (false, -1) = (3, -1) := by decide
example : pellSixNormThreePoint (true, 1) = (-27, -11) := by decide
