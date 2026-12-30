/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.ClausePairs

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example : pairAt [(3,false),(3,false),(3,false)] 5 =
    gates 5 (3,false) (3,false) (3,false) := rfl

example : compileGates [[(0,true)]] = [] := rfl

example (f : ℕ → Bool) (b : ℕ → Bool × Bool × Bool) : withAux f b 3 = (b 0).2.2 :=
  rfl

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
