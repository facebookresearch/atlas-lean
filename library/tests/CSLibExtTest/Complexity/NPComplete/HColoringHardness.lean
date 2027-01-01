/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HColoringHardness

namespace MetaMathlibExt.Complexity.NPComplete.HColoring

open Cslib.Complexity Cslib.CookLevin

/-- A five-cycle with an isolated vertex: the target need not contain a triangle or be a core. -/
example : PolyManyOneRed satDec (hColoringDec 6 [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]) := by
  apply satDec_polyManyOneRed_hColoring
  refine ⟨by decide, ?_⟩
  rintro ⟨c⟩
  have h (a b : Fin 6) (ne : a ≠ b)
      (e : (a.val, b.val) ∈ [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]) : c a ≠ c b :=
    c.valid ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨ne, Or.inl e⟩)
  have h₁ := h 0 1 (by decide) (by decide)
  have h₂ := h 1 2 (by decide) (by decide)
  have h₃ := h 2 3 (by decide) (by decide)
  have h₄ := h 3 4 (by decide) (by decide)
  have h₅ := h 4 0 (by decide) (by decide)
  omega

/-- The target can have chromatic number greater than three, as in the case of K₄. -/
example : PolyManyOneRed satDec
    (hColoringDec 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]) := by
  apply satDec_polyManyOneRed_hColoring
  refine ⟨by decide, ?_⟩
  rintro ⟨c⟩
  have h (a b : Fin 4) (ne : a ≠ b)
      (e : (a.val, b.val) ∈ [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]) : c a ≠ c b :=
    c.valid ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨ne, Or.inl e⟩)
  have h₁ := h 0 1 (by decide) (by decide)
  have h₂ := h 0 2 (by decide) (by decide)
  have h₃ := h 1 2 (by decide) (by decide)
  omega

end MetaMathlibExt.Complexity.NPComplete.HColoring
