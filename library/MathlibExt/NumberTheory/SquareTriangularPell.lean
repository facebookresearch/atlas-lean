/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PolygonalNumber
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Square triangular numbers and the Pell equation

## References

* K. Conrad, [*Pell's Equation, I*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/pelleqn1.pdf#page=3),
  §3, Theorem 3.1, pp. 3–4.
-/

namespace Nat

private theorem triangle_double (m : ℕ) : 2 * polygonalNumber 3 m = m * (m + 1) := by
  rw [polygonalNumber_three, Nat.mul_div_cancel' (m.two_dvd_mul_add_one)]

private theorem pell_parities {x y : ℕ} (h : x ^ 2 = 2 * y ^ 2 + 1) :
    x % 2 = 1 ∧ y % 2 = 0 := by
  have H : ∀ a b : ZMod 4, a ^ 2 = 2 * b ^ 2 + 1 → a.val % 2 = 1 ∧ b.val % 2 = 0 := by decide
  have := H x y (by exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 4) h)
  simpa [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)] using this

/-- **Square triangular numbers and positive Pell solutions.** Sending $(m,k)$ to
$(2m+1,2k)$ bijects the positive solutions of $T_m=k^2$ with the positive solutions of
$x^2-2y^2=1$. The inverse sends $(x,y)$ to $((x-1)/2,y/2)$.

Source: K. Conrad, [*Pell's Equation, I*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/pelleqn1.pdf#page=3),
§3, Theorem 3.1, pp. 3–4. -/
@[expose] public def squareTriangularPellEquiv :
    {p : ℕ × ℕ // 0 < p.1 ∧ 0 < p.2 ∧ polygonalNumber 3 p.1 = p.2 ^ 2} ≃
    {p : ℕ × ℕ // 0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 2 = 2 * p.2 ^ 2 + 1} where
  toFun := fun ⟨⟨m, k⟩, hm, hk, he⟩ ↦ ⟨(2 * m + 1, 2 * k), by
    refine ⟨by positivity, by positivity, ?_⟩
    have H := triangle_double m; rw [he] at H; nlinarith⟩
  invFun := fun ⟨⟨x, y⟩, hx, hy, he⟩ ↦ ⟨((x - 1) / 2, y / 2), by
    obtain ⟨hx', hy'⟩ := pell_parities he
    have hx₁ : 1 < x := by by_contra! H; rw [show x = 1 by omega] at he; nlinarith
    refine ⟨by omega, by omega, ?_⟩
    have H := triangle_double ((x - 1) / 2)
    have Hx : x = 2 * ((x - 1) / 2) + 1 := by omega
    have Hy : y = 2 * (y / 2) := by omega
    nth_rw 1 [Hx] at he; nth_rw 1 [Hy] at he; nlinarith⟩
  left_inv := by rintro ⟨⟨m, k⟩, hm, hk, he⟩; apply Subtype.ext; dsimp; congr 1 <;> omega
  right_inv := by
    rintro ⟨⟨x, y⟩, hx, hy, he⟩; obtain ⟨_, _⟩ := pell_parities he
    apply Subtype.ext; dsimp; congr 1 <;> omega

end Nat
