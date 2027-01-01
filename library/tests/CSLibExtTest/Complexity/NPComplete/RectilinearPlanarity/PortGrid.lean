/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.PortGrid

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example {p : Plot ℕ} (h₁ : p.Line 0 1 3) (h₂ : p.Line 0 3 2)
    (h₃ : p.Edge 1 2) (h₄ : p.Edge 3 2) : p.Line 3 2 3 :=
  (h₁.box h₂ h₃ h₄ (by decide) (by decide)).2.1

example {p : Plot ℕ} (h₁ : p.Line 0 1 0) (h₂ : p.Line 0 3 2)
    (h₃ : p.Edge 1 2) (h₄ : p.Edge 3 2) : False :=
  (h₁.box h₂ h₃ h₄ (by decide) (by decide)).2.2.2 rfl

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
