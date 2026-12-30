/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SteinhausLatticeSet

namespace MathlibExt.Geometry.SteinhausLatticeSetErdosProblem215Wanted

example : steinhausLatticeSetExists := steinhausLatticeSetExists_holds

example : ∃ S : Set ℂ, ∀ t : ℂ,
    ∃! z : ℂ, z ∈ (fun w => Complex.I * w + t) '' S ∧ ∃ a b : ℤ, z = a + b * Complex.I := by
  obtain ⟨S, h⟩ := steinhausLatticeSetExists_holds
  exact ⟨S, fun t => h Complex.I t Complex.norm_I⟩

end MathlibExt.Geometry.SteinhausLatticeSetErdosProblem215Wanted
