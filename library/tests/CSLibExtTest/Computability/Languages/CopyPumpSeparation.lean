/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.CopyPumpSeparation

/-! # Single and paired pumping near the first marker -/

namespace CSLibExtTest.CopyPumpSeparation

open CopyPump

-- On the six-zero, two-marker witness the same letter in the first run alone cannot be doubled.
example : ¬∃ t : List Bool, [false,false,false,false,true,false,false,false,true] = t++t :=
  (early_pump.1 3 [false] [false] [false,true,false,false,false,true] rfl (by decide) (by decide)).2

-- The two pumped zeros straddle a marker; even deletion (exponent zero) keeps a true square.
example : ∃ u v x y z : List Bool, block 3 ++ block 3 = u++v++x++y++z ∧
    (v++x++y).length ≤ 3 ∧ u++x++z = block 2 ++ block 2 := by
  obtain ⟨u,v,x,y,z,hs,_,hspan,hi⟩ := paired_pump 3 (by decide)
  exact ⟨u,v,x,y,z,hs,hspan,by simpa using hi 0⟩

-- No unary symbols before either marker is still a square; asymmetrical blocks are not.
example : (∃ t, block 0 ++ block 0 = t++t) ∧ ¬∃ t, block 0 ++ block 1 = t++t :=
  ⟨(marked_square _ _).mpr rfl,fun h => (by decide : 0 ≠ 1) ((marked_square _ _).mp h)⟩

end CSLibExtTest.CopyPumpSeparation
