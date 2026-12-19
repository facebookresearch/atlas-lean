/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.HasseBound
import MathlibExt.AlgebraicGeometry.EllipticCurve.PointCount
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# An elliptic primality certificate from local points

## References

* A. Sutherland, *18.783 Elliptic Curves*, Fall 2025, Lecture 11, Theorem 11.13.
-/

namespace Nat

/-- **A primality certificate from elliptic curves at prime divisors.**
Let $N>1$ and $M$ be natural numbers with $M>(\sqrt[4]{N}+1)^2$. Suppose that for each prime
$p$ dividing $N$ there is a nonsingular elliptic curve over $\mathbb F_p$ and a rational point
$P$ such that $MP=0$ but $(M/\ell)P\ne0$ for every prime $\ell$ dividing $M$. Here $0$ is the
point at infinity and integer multiples use the elliptic group law. Then $N$ is prime.

Source: A. Sutherland, [*18.783 Elliptic Curves*, Lecture 11](https://math.mit.edu/classes/18.783/2025/LectureNotes11.pdf), Fall 2025, Theorem 11.13 and its proof, pp. 5–6. This local form is derived here; it assumes the tests over the prime fields directly rather than constructing reductions of a rational point. -/
public theorem prime_of_local_elliptic_points {N M : ℕ} (hN : 1 < N)
    (hM : (Real.sqrt (Real.sqrt N) + 1) ^ 2 < M)
    (hlocal : ∀ (p : ℕ) (hp : p.Prime), p ∣ N →
      letI : Fact p.Prime := ⟨hp⟩
      ∃ W : WeierstrassCurve (ZMod p), W.IsElliptic ∧ ∃ P : W.toAffine.Point,
        M • P = 0 ∧ ∀ l : ℕ, l.Prime → l ∣ M → (M / l) • P ≠ 0) : N.Prime := by
  by_contra hcom
  let p := N.minFac
  have hp : p.Prime := minFac_prime (by omega)
  let := (⟨hp⟩ : Fact p.Prime)
  obtain ⟨W,hW,P,h0,hdiv⟩ := hlocal p hp (minFac_dvd N)
  have horder := addOrderOf_eq_of_nsmul_and_div_prime_nsmul h0 hdiv
  have hcard : M ≤ Nat.card W.toAffine.Point := horder ▸
    Nat.le_of_dvd Nat.card_pos (addOrderOf_dvd_natCard P)
  have hb := MathlibExt.AlgebraicGeometry.EllipticCurve.HasseBoundWanted.hasse_bound W
  rw [Nat.card_zmod] at hb
  let C := Nat.card W.toAffine.Point
  have hbr : ((p : ℝ) + 1 - C)^2 ≤ 4*p := by exact_mod_cast hb
  have hpr : (p : ℝ)^2 ≤ N := by exact_mod_cast minFac_sq_le_self (by omega : 0 < N) hcom
  have hpr' := Real.le_sqrt_of_sq_le hpr
  have hcs : (C : ℝ) ≤ p+1+2*Real.sqrt p := by
    have hs := Real.sq_sqrt (by positivity : 0 ≤ (p : ℝ))
    have hh := Real.sqrt_nonneg (p : ℝ)
    nlinarith only [hbr,hs,hh, sq_nonneg ((C : ℝ) - p - 1 - 2*Real.sqrt p)]
  have hs := Real.sqrt_le_sqrt hpr'
  have ht := Real.sq_sqrt (Real.sqrt_nonneg (N : ℝ))
  have hc : (M : ℝ) ≤ C := by exact_mod_cast hcard
  nlinarith

end Nat
