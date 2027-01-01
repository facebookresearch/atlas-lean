/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SpecialLinearGrowth.TorusMap

/-!
# Additional coordinates for a wall and a fixed extra factor
-/

open MetaMathlibExt.SpecialLinearGrowth

example : reading false true true (.inr false) = (some (some false), true) := rfl

example : reading false true false (.inr false) = (none, false) := rfl
