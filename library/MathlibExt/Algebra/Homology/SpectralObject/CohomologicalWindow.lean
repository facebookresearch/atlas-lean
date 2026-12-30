/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import Mathlib.Algebra.Homology.SpectralObject.SpectralSequence
public import Lean.Elab.Tactic.Omega

/-!
# Degreewise endpoint bounds for cohomological windows

For a spectral object over the extended integers, consider the decreasing filtration
whose column p uses the cut −p. The page-r window has outer cuts −p−r and −p+r−1.
A degreewise bound on left-interval homology and a fixed bound on right-interval
homology give an explicit finite page with both omitted endpoint terms zero.
Spectral exactness also kills the middle interval in negative columns and
strictly below the row bound in positive columns.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

namespace CategoryTheory.Abelian.SpectralObject

universe u v

variable {D : Type u} [Category.{v} D] [Abelian D]

/-- The finite page bound for a cohomological position with column p, row q and lower bound a. It
is used for columns p ≥ 0. -/
def cohomologicalEndpointRadius (a p q : ℤ) : ℤ :=
  max 2 (max (p + 1) (q - a + 2))

/-- A page at or beyond the bound is at least page two and exceeds both signed neighbor bounds. -/
theorem cohomologicalEndpointRadius_bounds (a p q r : ℤ)
    (hr : cohomologicalEndpointRadius a p q ≤ r) :
    2 ≤ r ∧ p < r ∧ q + 1 - a < r := by
  change max 2 (max (p + 1) (q - a + 2)) ≤ r at hr
  have hr₂ : (2 : ℤ) ≤ r := (le_max_left _ _).trans hr
  have hmiddle : max (p + 1) (q - a + 2) ≤ r := (le_max_right _ _).trans hr
  have hp : p + 1 ≤ r := (le_max_left _ _).trans hmiddle
  have hq : q - a + 2 ≤ r := (le_max_right _ _).trans hmiddle
  exact ⟨hr₂, by omega, by omega⟩

/-- Left-interval vanishing depends on the degree. Right intervals vanish from cut zero onward. -/
structure HasCohomologicalEndpointBounds (Y : SpectralObject D EInt) (a : ℤ) : Prop where
  /-- The interval from bottom to a negative cut vanishes beyond the degreewise bound. -/
  left (n i : ℤ) (hi : i < 0) (hcut : i ≤ a - n - 1) :
    IsZero ((Y.H n).obj (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ (i : EInt)))))
  /-- The interval from a nonnegative cut to top vanishes in every degree. -/
  right (n i : ℤ) (hi : 0 ≤ i) :
    IsZero ((Y.H n).obj (mk₁ (homOfLE (le_top : (i : EInt) ≤ (⊤ : EInt)))))

variable {Y : SpectralObject D EInt} {a : ℤ}

/-- For columns p ≥ 0, the omitted endpoint terms of the actual page-r window vanish from the
explicit bound. -/
theorem HasCohomologicalEndpointBounds.windowEndpoints
    (h : HasCohomologicalEndpointBounds Y a) {p q r : ℤ} (hp : 0 ≤ p)
    (hr : cohomologicalEndpointRadius a p q ≤ r) :
    IsZero ((Y.H (p + q + 1)).obj
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ((-p - r : ℤ) : EInt))))) ∧
    IsZero ((Y.H (p + q - 1)).obj
      (mk₁ (homOfLE (le_top : ((-p + r - 1 : ℤ) : EInt) ≤ (⊤ : EInt))))) := by
  obtain ⟨hr₂, hpr, hqr⟩ := cohomologicalEndpointRadius_bounds a p q r hr
  exact ⟨h.left (p + q + 1) (-p - r) (by omega) (by omega),
    h.right (p + q - 1) (-p + r - 1) (by omega)⟩

/-- The central index arrow of a decreasing cohomological window in column p. -/
abbrev cohomologicalMiddleArrow (p : ℤ) :
    ((-(p + 1) : ℤ) : EInt) ⟶ ((-p : ℤ) : EInt) :=
  homOfLE (WithBotTop.coe_le_coe.mpr (by omega))

/-- The two right intervals force the middle interval to vanish in a negative column. -/
theorem HasCohomologicalEndpointBounds.isZero_middle_of_neg_column
    (h : HasCohomologicalEndpointBounds Y a) (n p : ℤ) (hp : p < 0) :
    IsZero ((Y.H n).obj (mk₁ (cohomologicalMiddleArrow p))) := by
  let g : ((-p : ℤ) : EInt) ⟶ (⊤ : EInt) := homOfLE le_top
  let fg : ((-(p + 1) : ℤ) : EInt) ⟶ (⊤ : EInt) := homOfLE le_top
  have hcomp : cohomologicalMiddleArrow p ≫ g = fg := Subsingleton.elim _ _
  exact (Y.exact₁ (cohomologicalMiddleArrow p) g fg hcomp
    (n - 1) n (by omega)).isZero_of_both_isZero
      (h.right (n - 1) (-p) (by omega)) (h.right n (-(p + 1)) (by omega))

/-- The degreewise left bounds kill the middle interval below row a in a positive column. -/
theorem HasCohomologicalEndpointBounds.isZero_middle_of_pos_column_of_below
    (h : HasCohomologicalEndpointBounds Y a) (p q : ℤ) (hp : 0 < p) (hq : q < a) :
    IsZero ((Y.H (p + q)).obj (mk₁ (cohomologicalMiddleArrow p))) := by
  let f : (⊥ : EInt) ⟶ ((-(p + 1) : ℤ) : EInt) := homOfLE bot_le
  let fg : (⊥ : EInt) ⟶ ((-p : ℤ) : EInt) := homOfLE bot_le
  have hcomp : f ≫ cohomologicalMiddleArrow p = fg := Subsingleton.elim _ _
  exact (Y.exact₃ f (cohomologicalMiddleArrow p) fg hcomp
    (p + q) (p + q + 1) (by omega)).isZero_of_both_isZero
      (h.left (p + q) (-p) (by omega) (by omega))
      (h.left (p + q + 1) (-(p + 1)) (by omega) (by omega))

/-- A window with either vanishing middle interval has zero native spectral value. -/
theorem HasCohomologicalEndpointBounds.isZero_window
    (h : HasCohomologicalEndpointBounds Y a) (p q : ℤ) {i₀ i₃ : EInt}
    (f : i₀ ⟶ ((-(p + 1) : ℤ) : EInt)) (g : ((-p : ℤ) : EInt) ⟶ i₃)
    (hbelow : p < 0 ∨ 0 < p ∧ q < a) :
    IsZero (Y.E f (cohomologicalMiddleArrow p) g
      (p + q - 1) (p + q) (p + q + 1) (by omega) (by omega)) := by
  have hmid : IsZero ((Y.H (p + q)).obj (mk₁ (cohomologicalMiddleArrow p))) := by
    rcases hbelow with hp | ⟨hp, hq⟩
    · exact h.isZero_middle_of_neg_column (p + q) p hp
    · exact h.isZero_middle_of_pos_column_of_below p q hp hq
  exact Y.isZero_E_of_isZero_H f (cohomologicalMiddleArrow p) g
    (p + q - 1) (p + q) (p + q + 1) hmid (by omega) (by omega)

end CategoryTheory.Abelian.SpectralObject
