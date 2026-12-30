/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.GateRows
import Mathlib.Tactic.IntervalCases

/-!
# Conservation through the gate junction

The first three outputs arrive from below, from the left, and
from above. The fourth goes around the third to enter from the
right. At the junction the flow equation is twice the gate equation.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

variable {c x r : ℕ} {g : Gate} {a : ℕ → Bool}

private theorem nextTap (g : Gate) (a : ℕ → Bool) (x r : ℕ) :
    tapV a (activeSlot g (r + 1)) x ((r + 1) % 3) =
    tapV a (activeSlot g r) x (r % 3 + 1) := by
  by_cases h : r % 3 = 2
  · have he : (r + 1) % 3 = 0 := by omega
    unfold tapV
    split_ifs <;> omega
  · have he : activeSlot g (r + 1) = activeSlot g r := by
      unfold activeSlot
      split_ifs <;> first | rfl | omega
    rw [he, show (r + 1) % 3 = r % 3 + 1 by omega]

/-- On the right edge of the variable region of a fitting gate, the horizontal flow in
any row `r` equals twice the active literal sign when `r % 3 = 1` and zero otherwise. -/
theorem FitsGate.exit (hg : FitsGate c g) (a : ℕ → Bool) (r : ℕ) :
    gateH c g a c r =
      if r % 3 = 1 then 2 * signal a (activeSlot g r) else 0 := by
  simp [gateH, tapH, tapWeight, hg.active r, (hg.active r).not_ge]

private theorem junction (hg : FitsGate c g) (ha : Gate.holds g a) (hr : r < 12) :
    gateV c g a c r + gateH c g a c r =
      gateV c g a c (r + 1) + gateH c g a (c + 1) r := by
  rw [hg.exit]
  unfold Gate.holds at ha
  interval_cases r <;> simp [gateV, gateH, activeSlot]
  omega

private theorem returnLeg (c : ℕ) (g : Gate) (a : ℕ → Bool) (hr : r < 12) :
    gateV c g a (c + 1) r + gateH c g a (c + 1) r =
      gateV c g a (c + 1) (r + 1) + gateH c g a (c + 1 + 1) r := by
  interval_cases r <;> simp [gateV, gateH]

/-- Any solution of a fitting gate gives conserved values at every
column and each row from zero through eleven. -/
theorem FitsGate.conserve (hg : FitsGate c g) (ha : Gate.holds g a) (x : ℕ) (hr : r < 12) :
    gateV c g a x r + gateH c g a x r =
      gateV c g a x (r + 1) + gateH c g a (x + 1) r := by
  rcases lt_trichotomy x c with hx | rfl | hx
  · simp only [gateV, gateH, ite_eq_left hx, ite_eq_left hx.le,
      ite_eq_left (show x + 1 ≤ c from hx), nextTap]
    exact tap_conserve a _ _ _ (Nat.mod_lt _ (by decide))
  · exact junction hg ha hr
  rcases eq_or_lt_of_le (show c + 1 ≤ x from hx) with e | he
  · exact e ▸ returnLeg c g a hr
  · unfold gateV gateH
    split_ifs <;> first | rfl | omega

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
