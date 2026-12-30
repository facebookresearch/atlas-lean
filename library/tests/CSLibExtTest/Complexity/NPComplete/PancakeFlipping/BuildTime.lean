/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PancakeFlipping.BuildTime

/-!
# The typed compiler runs in polynomial time

Check the map all the way to an encoded pair, including the breakpoint bound.
-/

open MetaMathlibExt.Complexity.NPComplete.PancakeFlipping

example : MetaMathlibExt.ComplexityTheory.IsPolyTime Translate.build :=
  Translate.build_time.isPolyTime
