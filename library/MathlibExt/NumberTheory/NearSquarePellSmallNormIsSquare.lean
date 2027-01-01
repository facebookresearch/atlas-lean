/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Davenport's small norm bound for a near-square radicand -/

namespace MetaMathlibExt

/-- **Absolute norms less than $2t$ for the radicand $t^2+1$ are squares.**
Let $t$ and $n$ be natural numbers. If $n=|x^2-(t^2+1)y^2|$ for integers $x,y$ and
$n<2t$, then $n$ is a perfect square. The case $n=0$ is included, and $t>0$ follows from
$n<2t$.

Source: F. Lemmermeyer, [*Algebraic Number Theory*](http://www.fen.bilkent.edu.tr/~franz/ant06/ant.pdf),
§3.4, Proposition 3.13, p. 43 (Davenport). -/
public theorem near_square_pell_small_norm_is_square (t n : ℕ) (h : n < 2 * t)
    (x y : ℤ) (he : (n : ℤ) = |x ^ 2 - ((t : ℤ) ^ 2 + 1) * y ^ 2|) :
    IsSquare n := by
  let D : ℤ := (t : ℤ)^2+1
  have N : (n:ℤ) < 2*t := by exact_mod_cast h
  have T : 1 ≤ (t:ℤ) := by exact_mod_cast (show 0 < t by omega)
  suffices aux : ∀ v : ℕ, ∀ u : ℕ, (n:ℤ) = |(u:ℤ)^2-D*(v:ℤ)^2| → IsSquare n by
    apply aux y.natAbs x.natAbs; simpa [D,Int.natCast_natAbs, sq_abs] using he
  intro v; induction v using Nat.strong_induction_on with
  | ind v ih =>
    intro u eq
    by_cases vz : v = 0
    · subst v; refine ⟨u,?_⟩; exact_mod_cast (by simpa [sq,abs_of_nonneg] using eq : (n:ℤ)=u*u)
    have V : (1:ℤ) ≤ v := by exact_mod_cast Nat.pos_of_ne_zero vz
    have VV : (1:ℤ) ≤ (v:ℤ)^2 := by nlinarith
    have gap := abs_lt.mp (eq ▸ N)
    have reduce : |(u:ℤ)-t*v| < v := by
      apply abs_lt.mpr; constructor
      · by_contra! bad
        have lo : (0:ℤ) ≤ (t-1 : ℤ)*v := mul_nonneg (by omega) (by positivity)
        have sqle := mul_self_le_mul_self (by positivity : 0≤(u:ℤ))
          (show (u:ℤ) ≤ (t-1 : ℤ)*v by nlinarith)
        dsimp [D] at gap; nlinarith [mul_nonneg (show 0≤(t:ℤ) by omega) (sub_nonneg.mpr VV)]
      · by_contra! bad
        have sqle := mul_self_le_mul_self (by positivity : 0≤(t+1 : ℤ)*v)
          (show (t+1 : ℤ)*v ≤ u by nlinarith)
        dsimp [D] at gap; nlinarith [mul_nonneg (show 0≤(t:ℤ) by omega) (sub_nonneg.mpr VV)]
    let X : ℤ := D*v-t*u
    let Y : ℤ := (u:ℤ)-t*v
    apply ih Y.natAbs (by exact_mod_cast (show (Y.natAbs:ℤ)<v by simpa [Y] using reduce)) X.natAbs
    rw [eq]; push_cast; simp only [sq_abs]; apply abs_eq_abs.mpr; right; dsimp [X,Y,D]; ring

end MetaMathlibExt
