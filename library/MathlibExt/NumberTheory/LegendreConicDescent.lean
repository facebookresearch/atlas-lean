/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Tactic

/-!
# One integral descent step for a rational conic

## References

* A. Sutherland, *18.782 Introduction to Arithmetic Geometry*, Fall 2013, Lecture 2, §2.3.
-/

namespace Int

/-- **Strict descent and reconstruction for a diagonal conic.**
Consider the recursive step for $x^2-dy^2=nz^2$, with integers $d \ne 0$ and $n$ satisfying
$|d|<|n|$. Let $u$ be a centered residue representative, $2|u|\le |n|$, and write
$u^2-d=nt_1t_2^2\ne0$. Then $|t_1|<|n|$. A nonzero integer solution
$(x,y,z)$ to $x^2-dy^2=t_1z^2$ lifts to the nonzero solution
$(ux+dy,uy+x,t_1t_2z)$ for the original parameter $n$.

Source: A. Sutherland, [*18.782 Introduction to Arithmetic Geometry*, Lecture 2](https://math.mit.edu/classes/18.782/2013fa/LectureNotes2.pdf), Fall 2013, §2.3, pp. 3–4, `Solve` steps 6–7 and their correctness argument.
Sutherland assumes $d, n, t_1$ are square-free; the general case without square-freeness and
preservation of a nonzero solution under the lift are derived here. -/
public theorem legendre_conic_descent_lift {d n u t₁ t₂ : ℤ}
    (hd₀ : d ≠ 0)
    (hdn : |d| < |n|) (hu : 2 * |u| ≤ |n|) (he : u ^ 2 - d = n * t₁ * t₂ ^ 2)
    (hne : u ^ 2 - d ≠ 0) : |t₁| < |n| ∧
      ∀ x y z : ℤ, x ^ 2 - d * y ^ 2 = t₁ * z ^ 2 → (x,y,z) ≠ (0,0,0) →
        let X := u*x+d*y
        let Y := u*y+x
        let Z := t₁*t₂*z
        X ^ 2 - d * Y ^ 2 = n * Z ^ 2 ∧ (X,Y,Z) ≠ (0,0,0) := by
  have hprod : n*t₁*t₂^2 ≠ 0 := he ▸ hne
  have ht' : t₁ ≠ 0 := by rintro rfl; simp at hprod
  have ht₂ : t₂ ≠ 0 := by rintro rfl; simp at hprod
  constructor
  · have pos : 0 < |n| := lt_of_le_of_lt (abs_nonneg _) hdn
    have hsmall : |u^2-d| < |n|^2 := by
      have h := abs_sub_le (u^2) 0 d
      have hbound : |u^2-d| ≤ |u|^2+|d| := by simpa [abs_pow] using h
      nlinarith [mul_nonneg (show 0≤|n|-2*|u| by omega) (show 0≤|n|+2*|u| by positivity),
        mul_nonneg (show 0≤|n|-2 by have := abs_pos.mpr hd₀; omega)
          (show 0≤|n| by positivity)]
    have H := congrArg abs he; rw [abs_mul,abs_mul,abs_pow] at H
    have htwo : 1 ≤ |t₂|^2 := by have := abs_pos.mpr ht₂; nlinarith [sq_abs t₂]
    by_contra! bad
    nlinarith [mul_nonneg (show 0≤|t₁|-|n| by omega) pos.le,
      mul_nonneg (show 0 ≤ |n| * |t₁| by positivity) (show 0≤|t₂|^2-1 by omega)]
  · intro x y z hxy hxyz X Y Z
    constructor
    · dsimp [X,Y,Z]; linear_combination (norm := ring1) (u^2-d)*hxy + t₁*z^2*he
    · intro h
      have hX : X=0 := congrArg Prod.fst h
      have hY : Y=0 := congrArg (fun q : ℤ × ℤ × ℤ => q.2.1) h
      have hZ : Z=0 := congrArg (fun q : ℤ × ℤ × ℤ => q.2.2) h
      have hz : z=0 := (mul_eq_zero.mp hZ).resolve_left (mul_ne_zero ht' ht₂)
      have hmul : (u^2-d)*y=0 := by dsimp [X,Y] at hX hY; linear_combination u*hY-hX
      have hy := (mul_eq_zero.mp hmul).resolve_left hne
      have hx : x=0 := by simpa [Y,hy] using hY
      exact hxyz (by simp [hx,hy,hz])

end Int
