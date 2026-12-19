/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.LambdaCalculus.DeBruijn.Stlc.Bidirectional

/-!
# Tests for bidirectional typing for unit and arrows

From the realization's two characterizations alone: an abstraction checks against an arrow, unit
and unannotated abstractions never synthesize, an ascribed abstraction applied to unit synthesizes
the unit type, unit does not check against an arrow, and a variable outside the context
synthesizes nothing. The same facts hold for the inductive judgments, by their rules.
-/

namespace Cslib.Languages.LambdaCalculus.Stlc.Bidirectional.Tests

open Cslib.Languages.LambdaCalculus.Stlc
open Cslib.Languages.LambdaCalculus.Stlc.Bidirectional

-- The realization, written `𝒯`.
local notation "𝒯" => bidirectionalTyping_unitAndArrows

-- The unit type and the identity type on it.
private abbrev U : Ty Unit := .base ()
private abbrev UU : Ty Unit := .arr U U

-- `λ. 0` checks against `unit → unit`.
theorem check_id : (𝒯).check [] (.lam (.var 0)) UU :=
  ((𝒯).check_iff _ _ _).2 (Or.inl (((𝒯).check_iff _ _ _).2
    (Or.inr ⟨U, ((𝒯).synth_iff _ _ _).2 rfl, rfl⟩)))

-- Unit and unannotated abstractions never synthesize.
example (Γ : List (Ty Unit)) (B : Ty Unit) : ¬ (𝒯).synth Γ .unit B := fun h =>
  ((𝒯).synth_iff Γ .unit B).1 h
example (Γ : List (Ty Unit)) (e : Expr) (B : Ty Unit) : ¬ (𝒯).synth Γ (.lam e) B := fun h =>
  ((𝒯).synth_iff Γ (.lam e) B).1 h

-- An ascribed abstraction applied to unit synthesizes the unit type.
example : (𝒯).synth [] (.app (.ascribe (.lam (.var 0)) UU) .unit) U :=
  ((𝒯).synth_iff _ _ _).2 ⟨U, ((𝒯).synth_iff _ _ _).2 ⟨check_id, rfl⟩,
    ((𝒯).check_iff _ _ _).2 (Or.inl trivial)⟩

-- Unit does not check against an arrow type.
example (Γ : List (Ty Unit)) (A C : Ty Unit) : ¬ (𝒯).check Γ .unit (.arr A C) := by
  intro h
  rcases ((𝒯).check_iff Γ .unit (.arr A C)).1 h with h | ⟨A', hs, -⟩
  · exact h
  · exact ((𝒯).synth_iff Γ .unit A').1 hs

-- A variable outside the context synthesizes nothing.
example (B : Ty Unit) : ¬ (𝒯).synth [] (.var 0) B := by
  intro h
  have := ((𝒯).synth_iff [] (.var 0) B).1 h
  simp at this

-- The inductive judgments, by their rules.
example : Check [] (.lam (.var 0)) UU := .lam (.sub (.var rfl))
example : Synth [] (.app (.ascribe (.lam (.var 0)) UU) .unit) U :=
  .app (.ascribe (.lam (.sub (.var rfl)))) .unit

end Cslib.Languages.LambdaCalculus.Stlc.Bidirectional.Tests
