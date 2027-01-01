/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.AperySumsDefs

namespace MathlibExt.NumberTheory.AperySumsWanted

example : aperyZetaTwo 0 = 1 := by decide

example : aperyZetaTwo 1 = 3 := by decide

example : aperyZetaTwo 2 = 19 := by decide

example : aperyZetaThree 0 = 1 := by decide

example : aperyZetaThree 1 = 5 := by decide
