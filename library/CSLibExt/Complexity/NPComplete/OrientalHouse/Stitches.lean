/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Stamp

/-!
# Exterior bonds

The main switch is distinguished by its row. A bond on the exterior
belongs to a drawn segment or to a tree of filler blocks.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Tile

/-- Only a main switch in the first tile receives the cut. -/
def Wheel.cut (W : Wheel) (first : Bool) := first && W.origin.2 == 210

/-- An exterior edge belongs to a straight run or to a tree of filler blocks. -/
def OutsideBond (m : Shape) (signal : Bool) (p q : Point) :=
  square.Has p ∧ ¬ Hole m signal p ∧ (Graft m signal p q ∨
    Neighbor p q ∧ ∃ r ∈ drawing m signal, r.box.Has p ∧ r.box.Has q)

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Tile
