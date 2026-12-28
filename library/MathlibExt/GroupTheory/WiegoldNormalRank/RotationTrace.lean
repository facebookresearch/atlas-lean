/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Periodic
public import MathlibExt.GroupTheory.WiegoldNormalRank.Itinerary

/-!
# Rotating a closed orbit of a free-product word

A fixed point of an even alternating word determines a periodic sequence of junctures. A trace
for a rotated word determines one for the original word, swapping the two factor actions when
the shift is odd. No left or right invariance of the group order is used in this transport.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank

open Monoid.Coprod Function

variable {A : Type*} [Group A] {g : ℕ → A} {n : ℕ}

/-- An actual closed orbit of a periodic syllable sequence under an action on the line. -/
public structure CycleTrace (g : ℕ → A) (n : ℕ) where
  /-- The action, with right evaluation by applying the inverse group element. -/
  act : A ∗ A →* ℝ ≃o ℝ
  /-- Positions around the orbit. -/
  pos : ℕ → ℝ
  /-- The orbit closes after a traversal. -/
  periodic : Periodic pos n
  /-- Each syllable advances to the following position. -/
  step (i : ℕ) : act (atSlot i (g i))⁻¹ (pos i) = pos (i + 1)

/-- Following the first `k` syllables gives the `k`-th position of a trace. -/
public theorem CycleTrace.apply_prefix (T : CycleTrace g n) (k : ℕ) :
    T.act (alternatingPrefix g k)⁻¹ (T.pos 0) = T.pos k :=
  trace_prefix _ _ _ _ (fun i _ ↦ T.step i)

/-- Unroll a fixed point into a periodic trace, keeping the location of every prefix image. -/
public theorem trace_of_fixed (hg : Periodic g n) (hn : n % 2 = 0)
    (σ : A ∗ A →* ℝ ≃o ℝ) (x : ℝ) (hf : σ (alternatingPrefix g n)⁻¹ x = x) :
    ∃ T : CycleTrace g n, ∀ j, T.pos j = σ (alternatingPrefix g j)⁻¹ x := by
  let p (j : ℕ) := σ (alternatingPrefix g j)⁻¹ x
  have hs (i : ℕ) : σ (atSlot i (g i))⁻¹ (p i) = p (i + 1) := by
    simp only [p, alternatingPrefix, List.prod_range_succ, mul_inv_rev, map_mul, RelIso.mul_apply]
  have hp : Periodic p n := by
    intro j
    induction j with
    | zero => simpa [p, alternatingPrefix, RelIso.one_apply] using hf
    | succ j ih =>
      rw [Nat.succ_add, ← hs (j + n), ← hs j, ih, hg]
      have e : ((j + n : ℕ) : ℤ) % 2 = (j : ℤ) % 2 := by omega
      simp only [atSlot, e]
  exact ⟨⟨σ, p, hp, hs⟩, fun _ ↦ rfl⟩

private def shiftFactors (s : ℕ) : A ∗ A →* A ∗ A := if s % 2 = 0 then .id _ else swap A A

private theorem shiftFactors_slot (s i : ℕ) (a : A) :
    shiftFactors s (atSlot i a) = atSlot (i + s : ℕ) a := by
  by_cases hs : s % 2 = 0 <;> by_cases hi : (i : ℤ) % 2 = 0 <;>
    simp only [shiftFactors, atSlot, hs, hi, ite_false, ite_true, MonoidHom.id_apply, swap_inl,
      swap_inr] <;> split <;> first | rfl | exfalso; omega

/-- Move the cut of a periodic trace back to the original starting point. -/
public theorem CycleTrace.unshift (hg : Periodic g n) (hn : 0 < n) {s : ℕ}
    (T : CycleTrace (fun j ↦ g (s + j)) n) :
    ∃ W : CycleTrace g n, ∀ j, W.pos (s + j) = T.pos j := by
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_right s hn)
  have hlabel (j : ℕ) : g (s + (j + b)) = g j := by
    rw [show s + (j + b) = j + s * n by omega]
    exact hg.nat_mul s j
  let σ := T.act.comp (shiftFactors b)
  let y (j : ℕ) := T.pos (j + b)
  have hs (j : ℕ) : σ (atSlot j (g j))⁻¹ (y j) = y (j + 1) := by
    change T.act ((shiftFactors b) (atSlot j (g j))⁻¹) (T.pos (j + b)) = T.pos (j + 1 + b)
    rw [map_inv, shiftFactors_slot]
    simpa only [hlabel, add_right_comm j 1 b] using T.step (j + b)
  refine ⟨⟨σ, y, T.periodic.add_const b, hs⟩, fun j ↦ ?_⟩
  change T.pos (s + j + b) = T.pos j
  rw [show s + j + b = j + s * n by omega]
  exact T.periodic.nat_mul s j

end MathlibExt.GroupTheory.WiegoldNormalRank
