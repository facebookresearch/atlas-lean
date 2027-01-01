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
# Reading an arbitrary flow on one gate

For a fitting gate, conservation summed over its two junction columns forces the four
nonzero inputs there to sum to zero. Each group of three rows transmits the original
variable signs to the next group.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open ThreeDimensionalIsingSpinGlass (spin)

/-- Conserved flow with the specified magnitudes on the twelve rows
and the `c + 2` columns, including all boundary ports. -/
structure OnGate (c : ℕ) (g : Gate) (v h : ℕ → ℕ → ℤ) : Prop where
  /-- Vertical magnitudes including the top boundary. -/
  vert : ∀ x < c + 2, ∀ r ≤ 12, (v x r).natAbs = gateWV c x r
  /-- Horizontal magnitudes including the right boundary. -/
  horiz : ∀ x ≤ c + 2, ∀ r < 12, (h x r).natAbs = gateWH c g x r
  /-- Conservation at every cell of the gate. -/
  cell : ∀ x < c + 2, ∀ r < 12, v x r + h x r = v x (r + 1) + h (x + 1) r

variable {c : ℕ} {g : Gate} {v h : ℕ → ℕ → ℤ} {a : ℕ → Bool}

private theorem junction_sum (hg : FitsGate c g) (f : OnGate c g v h) :
    h c 1 + h c 4 + h c 7 + h c 10 = 0 := by
  let w (r) := v c r + v (c + 1) r
  have hw (r) (hr : r = 0 ∨ r = 12) : w r = 0 := by
    have h₁ := f.vert c (by omega) r (by omega)
    have h₂ := f.vert (c + 1) (by omega) r (by omega)
    rcases hr with rfl | rfl <;> simp [gateWV] at h₁ h₂ <;> simp [w,h₁,h₂]
  have step (r) (hr : r < 12) :
      w (r + 1) = w r + (if r % 3 = 1 then h c r else 0) := by
    have h₁ := f.cell c (by omega) r hr
    have h₂ := f.cell (c + 1) (by omega) r hr
    have hz : h (c + 2) r = 0 := by simpa [gateWH] using f.horiz (c + 2) le_rfl r hr
    rw [show c + 1 + 1 = c + 2 by omega, hz] at h₂
    unfold w
    split
    · omega
    · next hn =>
        have he := f.horiz c (by omega) r hr
        simp [gateWH, tapWeight, hn, (hg.active r).not_ge] at he
        omega
  have H (r) (hr : r ≤ 12) :
      w r = (if 1 < r then h c 1 else 0) + (if 4 < r then h c 4 else 0) +
        (if 7 < r then h c 7 else 0) + (if 10 < r then h c 10 else 0) := by
    induction r with
    | zero => simpa using hw 0 (.inl rfl)
    | succ r ih =>
      rw [step r hr, ih (by omega)]
      have hr' : r < 12 := hr
      interval_cases r <;> simp
  simpa [hw 12 (.inr rfl)] using (H 12 le_rfl).symm

private theorem read_three (f : OnGate c g v h) (k : ℕ) (l : Lit)
    (hk : k + 3 ≤ 12) (hm : k % 3 = 0) (hl : l.1 < c)
    (he : ∀ r < 3, activeSlot g (k + r) = l)
    (ha : ∀ x < c, v x k = spin (a x)) :
    (∀ x < c, v x (k + 3) = spin (a x)) ∧ h c (k + 1) = 2 * signal a l := by
  have hv (x) (hx : x < c) (r) (hr : r ≤ 3) : (v x (k + r)).natAbs = 1 := by
    rw [f.vert x (by omega) _ (by omega)]
    simp [gateWV,hx]
  have hh (x) (hx : x ≤ c) (r) (hr : r < 3) :
      (h x (k + r)).natAbs = tapWeight l x r := by
    rw [f.horiz x (by omega) _ (by omega)]
    simp [gateWH, hx, he r hr, Nat.add_mod, hm, Nat.mod_eq_of_lt hr]
  obtain ⟨hp,hq⟩ := tap_read hl (fun x r => v x (k + r)) (fun x r => h x (k + r))
    hv hh (fun x hx r hr => f.cell x (by omega) (k + r) (by omega))
  refine ⟨fun x hx => (hp x hx).trans (ha x hx), ?_⟩
  rw [hq, Nat.add_zero, ha _ hl]
  unfold signal
  cases a l.1 <;> cases l.2 <;> decide

/-- In any conserved flow on a fitting gate, incoming variable signs
matching an assignment reappear at the top and satisfy the gate. -/
theorem OnGate.read (f : OnGate c g v h) (hg : FitsGate c g)
    (ha : ∀ x < c, v x 0 = spin (a x)) :
    (∀ x < c, v x 12 = spin (a x)) ∧ Gate.holds g a := by
  obtain ⟨h₁,e₁⟩ := read_three f 0 g.1 (by decide) rfl (hg _ (by simp [names]))
    (by intro r hr; interval_cases r <;> rfl) ha
  obtain ⟨h₂,e₂⟩ := read_three f 3 g.2.1 (by decide) rfl (hg _ (by simp [names]))
    (by intro r hr; interval_cases r <;> rfl) h₁
  obtain ⟨h₃,e₃⟩ := read_three f 6 g.2.2.1 (by decide) rfl (hg _ (by simp [names]))
    (by intro r hr; interval_cases r <;> rfl) h₂
  obtain ⟨h₄,e₄⟩ := read_three f 9 g.2.2.2 (by decide) rfl (hg _ (by simp [names]))
    (by intro r hr; interval_cases r <;> rfl) h₃
  refine ⟨h₄, ?_⟩
  have ht := junction_sum hg f
  simp only [Nat.reduceAdd] at e₁ e₂ e₃ e₄
  rw [e₁,e₂,e₃,e₄] at ht
  unfold Gate.holds
  omega

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
