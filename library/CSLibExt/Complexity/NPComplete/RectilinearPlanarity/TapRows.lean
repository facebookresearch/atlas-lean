/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.ExactTwo
import Mathlib.Tactic.IntervalCases

/-!
# Reading a variable with two taps

Use three rows per occurrence. At the selected column the unit
flow changes sign twice. The central row carries twice the signed
literal value to the right. The other tap leads to the left,
after the central row for positive literals and before it for
negative literals. Crossings preserve both signals.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open ThreeDimensionalIsingSpinGlass (spin)

/-- Horizontal weight at the left boundary of column `x` in row `r`
of a literal's three rows. -/
def tapWeight (l : Lit) (x r : ℕ) : ℕ :=
  if r = 1 then if l.1 < x then 2 else 0
  else if r = (if l.2 then 2 else 0) ∧ x ≤ l.1 then 2 else 0

/-- The vertical value entering row `r`. Only the selected column
has a sign reversal, at one of the two interior boundaries. -/
def tapV (a : ℕ → Bool) (l : Lit) (x r : ℕ) : ℤ :=
  if x = l.1 ∧ r = (if l.2 then 2 else 1) then -spin (a x) else spin (a x)

/-- Both horizontal paths have the literal sign when oriented right. -/
def tapH (a : ℕ → Bool) (l : Lit) (x r : ℕ) : ℤ := tapWeight l x r * signal a l

/-- The prescribed vertical and horizontal values have the required
magnitudes, respectively one and the horizontal weight. -/
theorem tap_sizes (a : ℕ → Bool) (l : Lit) (x r : ℕ) :
    (tapV a l x r).natAbs = 1 ∧ (tapH a l x r).natAbs = tapWeight l x r := by
  constructor
  · unfold tapV spin
    split_ifs <;> rfl
  · rcases signal_unit a l with h | h <;> simp [tapH,h]

/-- Conservation at any column in any of the three rows. -/
theorem tap_conserve (a : ℕ → Bool) (l : Lit) (x r : ℕ) (hr : r < 3) :
    tapV a l x r + tapH a l x r = tapV a l x (r + 1) + tapH a l (x + 1) r := by
  by_cases hx : x = l.1
  · subst x
    obtain ⟨j,_ | _⟩ := l <;> interval_cases r <;> cases h : a j <;>
      simp [tapV, tapH, tapWeight, signal, spin, h]
  · have h₁ : l.1 < x + 1 ↔ l.1 < x := by omega
    have h₂ : x + 1 ≤ l.1 ↔ x ≤ l.1 := by omega
    simp [tapV, hx, tapH, tapWeight, h₁, h₂]

/-- If flow is conserved in a cell with unit vertical magnitudes and
horizontal magnitudes both zero or both two, neither signal changes. -/
theorem cross_cell {v w h k : ℤ} (hv : v.natAbs = 1) (hw : w.natAbs = 1)
    (hh : h.natAbs = 0 ∨ h.natAbs = 2) (hk : k.natAbs = h.natAbs)
    (e : v + h = w + k) : v = w ∧ h = k := by omega

/-- For a three-row tap selecting a column below `c`, assume unit vertical magnitudes,
the prescribed horizontal weights and conservation on all `c` columns. The incoming
signs are restored at the top and the middle right exit gives the selected incoming
value doubled and signed by the polarity. -/
theorem tap_read {l : Lit} {c : ℕ} (hl : l.1 < c) (v h : ℕ → ℕ → ℤ)
    (hv : ∀ x < c, ∀ r ≤ 3, (v x r).natAbs = 1)
    (hh : ∀ x ≤ c, ∀ r < 3, (h x r).natAbs = tapWeight l x r)
    (hb : ∀ x < c, ∀ r < 3, v x r + h x r = v x (r + 1) + h (x + 1) r) :
    (∀ x < c, v x 3 = v x 0) ∧
      h c 1 = 2 * (if l.2 then v l.1 0 else -v l.1 0) := by
  have pass (x) (hx : x < c) (hne : x ≠ l.1) (r) (hr : r < 3) :
      v x r = v x (r + 1) ∧ h x r = h (x + 1) r := by
    refine cross_cell (hv x hx r (by omega)) (hv x hx (r + 1) (by omega)) ?_ ?_ (hb x hx r hr)
    · rw [hh x hx.le r hr]
      unfold tapWeight
      split_ifs <;> simp
    · rw [hh (x + 1) hx r hr, hh x hx.le r hr]
      simp [tapWeight, show l.1 < x + 1 ↔ l.1 < x by omega,
        show x + 1 ≤ l.1 ↔ x ≤ l.1 by omega]
  have key : v l.1 3 = v l.1 0 ∧
      h (l.1 + 1) 1 = 2 * (if l.2 then v l.1 0 else -v l.1 0) := by
    have hs (r) (hr : r < 3) := And.intro (hb l.1 hl r hr)
      (And.intro (hh l.1 hl.le r hr) (And.intro (hh (l.1 + 1) hl r hr)
        (And.intro (hv l.1 hl r hr.le) (hv l.1 hl (r + 1) hr))))
    have h₀ := hs 0 (by decide)
    have h₁ := hs 1 (by decide)
    have h₂ := hs 2 (by decide)
    cases hpol : l.2 <;> simp [tapWeight, hpol] at h₀ h₁ h₂ ⊢ <;> omega
  refine ⟨?_, ?_⟩
  · intro x hx
    by_cases he : x = l.1
    · exact he.symm ▸ key.1
    exact ((pass x hx he 0 (by decide)).1.trans
      ((pass x hx he 1 (by decide)).1.trans (pass x hx he 2 (by decide)).1)).symm
  · suffices h c 1 = h (l.1 + 1) 1 from this.trans key.2
    have eq (x) (hx : l.1 + 1 ≤ x) (hu : x ≤ c) : h x 1 = h (l.1 + 1) 1 := by
      induction x, hx using Nat.le_induction with
      | base => rfl
      | succ x hx ih => exact (pass x hu (by omega) 1 (by decide)).2.symm.trans (ih (by omega))
    exact eq c hl le_rfl

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
