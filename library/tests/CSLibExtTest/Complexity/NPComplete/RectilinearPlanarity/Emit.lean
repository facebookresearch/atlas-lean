/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Emit

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example : WellFormed ((Mesh.mk 1 1 (by decide) (by decide)).emit (fun _ => 0)) :=
  Mesh.emit_wellFormed _ _

example (m : Mesh) (k : Link → ℕ) (p : Plot Label) (h : m.Draws k p) :
    RectilinearPlanarityFeasible (m.emit k) :=
  (m.emit_iff k).mpr ⟨p,h⟩

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
