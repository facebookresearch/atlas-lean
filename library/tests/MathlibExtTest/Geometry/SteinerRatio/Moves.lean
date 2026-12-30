/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SteinerRatio.Moves

namespace MathlibExt.Geometry.SteinerRatio

private def cherry : Plan := ⟨[.a, .b, .c], [(.A, .B)], [.A, .C], []⟩

example (f : Frame) (x : Arm → ℝ) (outside : Bool → Plane → Prop)
    (ho : Offers f (f.pos x .E) outside) (hx : InCone [arms 2 8 0 0 0 0] x) :
    ∃ p ∈ [cherry], Move false f x (f.pos x .E) outside p :=
  move_of_leaf (w := [(0, 1)]) (by decide +kernel) (fun _ => rfl) ho (by decide +kernel) hx

example : (Plan.mk [.a, .b, .c] [] [.A, .C] []).valid false = false := by decide +kernel

example : (Plan.mk [.a, .b, .c, .d, .e, .t] [(.A, .B), (.A, .G)] []
    [(.B, .C, true), (.H, .C, false)]).valid true = false := by decide +kernel

example : (threePlans[18]).required false [] = [] := by decide +kernel

end MathlibExt.Geometry.SteinerRatio
