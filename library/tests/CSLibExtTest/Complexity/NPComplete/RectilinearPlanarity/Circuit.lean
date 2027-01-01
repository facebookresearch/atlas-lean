/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Circuit

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example : wireWH 2 [] 0 3 = 1 := rfl
example : wireWV 2 0 1 4 = 1 := rfl
example : wireWV 2 0 0 4 = 0 := rfl
example : wireH 2 [] (fun _ => true) 0 5 = -1 := by decide
example : wireWV 2 0 0 5 = 1 := rfl

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
