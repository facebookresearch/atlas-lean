/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Data.Multiset.SymmDiffDistance

/-! Equal supports do not imply distance zero. The surplus can occur on both sides. -/

example : Multiset.symmDiffDistance ({0, 0, 1} : Multiset ℕ) {0, 1, 1, 1} = 3 := by decide

example : Multiset.symmDiffDistance (0 : Multiset ℕ) {2, 2} = 2 := by decide
