/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointCount
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-!
# A cyclic elliptic curve of order nine over the field of five elements

## References

* W. Stein, [*Elementary Number Theory: Primes, Congruences, and Secrets*](https://wstein.org/ent/ent.pdf#page=153),
  January 23, 2017, Exercise 6.3, p. 146 and answer p. 153.
-/

namespace SteinCurveFive

public section

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- **Stein's curve over the field of five elements.** This is the short Weierstrass equation
$y^2=x^3+x+1$ over $\mathbb F_5$.

Source: W. Stein, [*Elementary Number Theory*](https://wstein.org/ent/ent.pdf#page=153),
January 23, 2017, Exercise 6.3, p. 146. -/
@[expose] public def curve : WeierstrassCurve.Affine (ZMod 5) := ⟨0, 0, 0, 1, 1⟩

private theorem equation (x y : ZMod 5) : curve.Equation x y ↔ y ^ 2 = x ^ 3 + x + 1 := by
  rw [WeierstrassCurve.Affine.equation_iff]; simp [curve]

private instance : curve.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (by decide +kernel : curve.Δ ≠ 0)⟩

/-- **A generator of Stein's curve over $\mathbb F_5$.** This is the affine point $(4,2)$.

Source: W. Stein, [*Elementary Number Theory*](https://wstein.org/ent/ent.pdf#page=160),
January 23, 2017, answer to Exercise 6.3, p. 153. -/
@[expose] public def generator : curve.Point := .some 4 2
  (by rw [← curve.equation_iff_nonsingular, equation]; decide +kernel)

/-- **Points of $y^2=x^3+x+1$ modulo five.** The equation has precisely the following eight
affine solutions; the ninth point is the point at infinity.

Source: W. Stein, [*Elementary Number Theory*](https://wstein.org/ent/ent.pdf#page=160),
January 23, 2017, Exercise 6.3(a), pp. 146 and 153. -/
public theorem affine_points (x y : ZMod 5) : curve.Equation x y ↔
    (x, y) ∈ ({(4, 2), (3, 4), (2, 4), (0, 4), (0, 1), (2, 1), (3, 1), (4, 3)} : Finset _) := by
  rw [equation]; revert x y; decide +kernel

/-- **Cyclic group of order nine.** The curve $y^2=x^3+x+1$ over $\mathbb F_5$ has nine
points, and the affine point $(4,2)$ has additive order nine, hence generates the point group.

Source: W. Stein, [*Elementary Number Theory*](https://wstein.org/ent/ent.pdf#page=160),
January 23, 2017, Exercise 6.3(b), p. 146; answer p. 153. -/
public theorem card_and_generator_order : Nat.card curve.Point = 9 ∧
    addOrderOf generator = 9 ∧ IsAddCyclic curve.Point := by
  have hc : Nat.card curve.Point = 9 := by
    rw [curve.natCard_point_eq_natCard_affineSolutions_add_one]
    have E := Equiv.subtypeEquivRight (fun xy : ZMod 5 × ZMod 5 ↦ equation xy.1 xy.2)
    rw [Nat.card_congr E, Nat.card_eq_fintype_card]; decide +kernel
  have hdiv := addOrderOf_dvd_natCard generator
  rw [hc] at hdiv
  have hne : (3 : ℕ) • generator ≠ 0 := by decide +kernel
  have ho : addOrderOf generator = 9 := by
    obtain ⟨d, hd, he⟩ := (Nat.dvd_prime_pow Nat.prime_three (m := 2)).mp hdiv
    interval_cases d <;> norm_num at he
    · simp [he] at hne
    · exact (hne (he ▸ addOrderOf_nsmul_eq_zero generator)).elim
    · exact he
  exact ⟨hc, ho, isAddCyclic_of_addOrderOf_eq_card generator (ho.trans hc.symm)⟩

end

end SteinCurveFive
