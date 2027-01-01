/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Circuit
public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.GateSolutions

/-!
# Restricting the array to one gate

The shared vertical boundary between successive blocks carries
only variable signs. Thus the gate formulas hold up to and
including the final vertical boundary in each block.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open ThreeDimensionalIsingSpinGlass (spin)

variable {c x i r : ℕ} {gs : List Gate}

/-- At a gate boundary, including the last, the vertical values
are exactly the variable signs for columns below `c`, zero elsewhere. -/
theorem wire_start (c x : ℕ) (a : ℕ → Bool) (hi : i ≤ gs.length) :
    wireV c gs a x (rowBase c i) = if x < c then spin (a x) else 0 := by
  unfold wireV
  rw [ite_eq_right (show ¬ rowBase c i < c + 3 by unfold rowBase; omega)]
  split
  · next h =>
      have he : i = gs.length := by unfold rowBase at h; omega
      simp [he]
  · exact gate_boundary _ _ _ _ (.inl (by unfold rowBase; omega))

private theorem inside (c x : ℕ) (a : ℕ → Bool) (hi : i < gs.length) (hr : r < 12) :
    wireV c gs a x (rowBase c i + r) = gateV c gs[i] a x r ∧
    wireH c gs a x (rowBase c i + r) = gateH c gs[i] a x r := by
  have h₁ : ¬ rowBase c i + r < c + 3 := by unfold rowBase; omega
  have h₂ : ¬ rowBase c gs.length ≤ rowBase c i + r := by unfold rowBase; omega
  have h₃ : (rowBase c i + r - (c + 3)) / 12 = i := by unfold rowBase; omega
  have h₄ : (rowBase c i + r - (c + 3)) % 12 = r := by unfold rowBase; omega
  simp [wireV,wireH,h₁,h₂,h₃,h₄,gateAt,hi]

/-- Restrict the vertical flow to any gate including its top boundary. -/
theorem wire_vertical (c x : ℕ) (a : ℕ → Bool) (hi : i < gs.length) (hr : r ≤ 12) :
    wireV c gs a x (rowBase c i + r) = gateV c gs[i] a x r := by
  rcases hr.eq_or_lt with rfl | h
  · rw [show rowBase c i + 12 = rowBase c (i + 1) by unfold rowBase; omega,
      wire_start c x a hi, gate_boundary _ _ _ _ (.inr rfl)]
  · exact (inside c x a hi h).1

/-- Restrict the horizontal flow to any row within an indexed gate. -/
theorem wire_horizontal (c x : ℕ) (a : ℕ → Bool) (hi : i < gs.length) (hr : r < 12) :
    wireH c gs a x (rowBase c i + r) = gateH c gs[i] a x r :=
  (inside c x a hi hr).2

/-- Restrict both weight formulas to any gate, including the top
boundary for vertical weights. -/
theorem wire_weights (c x : ℕ) (hi : i < gs.length) :
    (∀ r ≤ 12, wireWV c gs.length x (rowBase c i + r) = gateWV c x r) ∧
    (∀ r < 12, wireWH c gs x (rowBase c i + r) = gateWH c gs[i] x r) := by
  let a := fun _ : ℕ => false
  constructor
  · intro r hr
    rw [← (wire_sizes c gs a x _).1, wire_vertical c x a hi hr, (gate_sizes _ _ _ _ _).1]
  · intro r hr
    rw [← (wire_sizes c gs a x _).2, wire_horizontal c x a hi hr, (gate_sizes _ _ _ _ _).2]

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
