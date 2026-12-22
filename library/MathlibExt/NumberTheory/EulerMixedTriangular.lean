/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PolygonalNumber
import MathlibExt.NumberTheory.QuadraticForms.LegendreThreeSquare
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Euler's mixed sum of two squares and one triangular number

## References

* Z.-W. Sun, [*Mixed sums of squares and triangular numbers*](https://arxiv.org/pdf/math/0505128v9#page=2),
  §1, p. 2 of the preprint, after Theorem B.
-/

namespace Nat

private theorem ordered_mixed {n x y z : ℕ} (he : x ^ 2 + y ^ 2 + z ^ 2 = 8 * n + 1)
    (hxy : y ≤ x) (hz : z % 2 = 1) (hx : x % 2 = 0) (hmod : x % 4 = y % 4) :
    ∃ a b c : ℕ, n = a ^ 2 + b ^ 2 + polygonalNumber 3 c := by
  let a := (x + y) / 4
  let b := (x - y) / 4
  let c := z / 2
  have ha : 4 * a = x + y := by dsimp [a]; omega
  have hb : 4 * b + y = x := by dsimp [b]; omega
  have hz' : z = 2 * c + 1 := by dsimp [c]; omega
  have ht : 2 * polygonalNumber 3 c = c * (c + 1) := by
    rw [polygonalNumber_three, Nat.mul_div_cancel' c.two_dvd_mul_add_one]
  refine ⟨a, b, c, ?_⟩
  have h₁ : 2 * a + 2 * b = x := by omega
  have h₂ : y + 2 * b = 2 * a := by omega
  rw [← h₁, hz'] at he
  nlinarith [congrArg (fun v : ℕ ↦ v ^ 2) h₂, congrArg (fun v : ℕ ↦ v * b) h₂]

/-- **Two squares and a triangular number.** Every natural number $n$ is a sum
$x^2+y^2+T_z$ for nonnegative integers $x,y,z$, with $T_0=0$.

Source: Z.-W. Sun, [*Mixed sums of squares and triangular numbers*](https://arxiv.org/pdf/math/0505128v9#page=2),
§1, p. 2 of the preprint, paragraph after Theorem B, where Euler's observation is derived from
the three-square theorem. -/
public theorem exists_two_squares_add_triangular (n : ℕ) :
    ∃ x y z : ℕ, n = x ^ 2 + y ^ 2 + polygonalNumber 3 z := by
  obtain ⟨x, y, z, he⟩ := exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven
    (8 * n + 1) (by
    rintro ⟨a, b, h⟩; cases a with
    | zero => simp at h; omega
    | succ a => rw [pow_succ, mul_comm (_ * 4), ← mul_assoc] at h; omega)
  let P (x y z : ℕ) := z % 2 = 1 ∧ x % 2 = 0 ∧ x % 4 = y % 4
  have hp : P x y z ∨ P y z x ∨ P z x y := by
    have H : ∀ i j k : ZMod 8, i ^ 2 + j ^ 2 + k ^ 2 = 1 →
        P i.val j.val k.val ∨ P j.val k.val i.val ∨ P k.val i.val j.val := by
      dsimp [P]; decide +kernel
    have H' := H x y z (by
      have e := congrArg (Nat.cast : ℕ → ZMod 8) he
      push_cast at e; simpa [show (8 : ZMod 8) = 0 by decide] using e)
    simpa [P, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8),
      Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8)] using H'
  have make {x y z : ℕ} (he : x ^ 2 + y ^ 2 + z ^ 2 = 8 * n + 1) (h : P x y z) :
      ∃ a b c : ℕ, n = a ^ 2 + b ^ 2 + polygonalNumber 3 c := by
    obtain ⟨hz, hx, hh⟩ := h
    rcases le_total y x with hxy | hxy
    · exact ordered_mixed he hxy hz hx hh
    · exact ordered_mixed (x := y) (y := x) (z := z) (by linarith) hxy hz (by omega) hh.symm
  rcases hp with H | H | H
  · exact make he H
  · exact make (by linarith) H
  · exact make (by linarith) H

end Nat
