/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import MathlibExt.NumberTheory.GeneralizedFruitDiophantine
public import MathlibExt.NumberTheory.ShortWeierstrassTorsionIntegral
public import MathlibExt.NumberTheory.SquarefreeArithmeticProgression
public import MathlibExt.NumberTheory.SquarefreeOneModEight
public import MathlibExt.NumberTheory.GeneralizedFruitDiophantineTwoUnramifiedDegreeOnePrimesNonemptyIffQuadratic

import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! # Prime-power order for torsion points with even integral coordinates

This module proves
`MetaMathlibExt.fruitWeierstrassCurve_not_isOfFinOrder_of_two_dvd`.
-/

namespace MetaMathlibExt

@[expose] public section

open NumberField Filter Topology

section Helpers

private theorem fruit_y_integral (K : Type*) [Field K] [NumberField K]
    (α x : 𝓞 K) (y : K)
    (h : (fruitWeierstrassCurve (algebraMap (𝓞 K) K α)).toAffine.Equation
      (algebraMap (𝓞 K) K x) y) : ∃ z : 𝓞 K, algebraMap (𝓞 K) K z = y := by
  let p : Polynomial (𝓞 K) := Polynomial.X ^ 2 -
    Polynomial.C (α * x) * Polynomial.X - Polynomial.C (x ^ 3 - (α ^ 2 + 5))
  have hp : p.Monic := by
    dsimp [p]
    monicity!
  have he : y ^ 2 - algebraMap (𝓞 K) K α * algebraMap (𝓞 K) K x * y =
      algebraMap (𝓞 K) K x ^ 3 - (algebraMap (𝓞 K) K α ^ 2 + 5) := by
    simpa [fruitWeierstrassCurve, WeierstrassCurve.toAffine, sub_eq_add_neg] using
      (WeierstrassCurve.Affine.equation_iff _ _).mp h
  have hy : IsIntegral (𝓞 K) y := by
    refine ⟨p, hp, ?_⟩
    simp only [p, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_add, Polynomial.eval₂_ofNat,
      map_sub, map_mul, map_pow, map_add, map_ofNat]
    rw [he, sub_self]
  exact IsIntegrallyClosed.isIntegral_iff.mp hy

end Helpers

/-- **Torsion points of $E_\alpha$ with even integral $x$-coordinate have prime-power order.** Let
$K$ be a number field with ring of integers $\mathcal{O}_K$ such that some prime ideal of
$\mathcal{O}_K$ lying over $2$ has ramification index $1$ and inertia degree $1$ over $\mathbb{Z}$.
Let $\alpha \in \mathcal{O}_K$ satisfy
$\alpha^8 + 5\alpha^6 - 432\alpha^4 - 4320\alpha^2 - 10800 \neq 0$, and let $E_\alpha$ be the curve
$y^2 - \alpha x y = x^3 - (\alpha^2 + 5)$ over $K$. If $P = (x_0, y_0) \in E_\alpha(K)$ is a point
of finite order with $x_0 \in \mathcal{O}_K$ and $2 \mid x_0$ in $\mathcal{O}_K$, then the order of
$P$ is a prime power.

Source: Satyabrat Sahoo and Shanta Laishram, *Generalized Fruit Diophantine Equation over
Number Fields*, INTEGERS 26 (2026), Article A21, Corollary 2 (`integers-2026-A21-cor-2`). -/
public theorem fruitWeierstrassCurve_not_isOfFinOrder_of_two_dvd (K : Type*) [Field K]
    [NumberField K] [DecidableEq K] (hT : (twoUnramifiedDegreeOnePrimes K).Nonempty) (α : 𝓞 K)
    (hα : α ^ 8 + 5 * α ^ 6 - 432 * α ^ 4 - 4320 * α ^ 2 - 10800 ≠ 0) (x : 𝓞 K) (y : K)
    (h : (fruitWeierstrassCurve (algebraMap (𝓞 K) K α)).toAffine.Nonsingular
      (algebraMap (𝓞 K) K x) y)
    (hx : 2 ∣ x) (hfin : IsOfFinAddOrder (WeierstrassCurve.Affine.Point.some _ _ h)) :
    IsPrimePow (addOrderOf (WeierstrassCurve.Affine.Point.some _ _ h))
    := by
  have _ := hα
  have _ := hfin
  obtain ⟨z, hz⟩ := fruit_y_integral K α x y h.1
  have he : x ^ 3 - z ^ 2 - α ^ 2 + x * z * α - (2 ^ 3 * 4 - 3 ^ 3) = 0 := by
    apply IsFractionRing.injective (𝓞 K) K
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_zero, hz]
    have he := (WeierstrassCurve.Affine.equation_iff _ _).mp h.1
    simp only [fruitWeierstrassCurve, WeierstrassCurve.toAffine] at he
    linear_combination -he
  exact False.elim (generalizedFruit_no_solution_two_dvd K hT 1 4 (by norm_num)
    (by norm_num) 3 3 (by decide) (by decide) (by decide) (by decide) x z α hx
    (by simpa only [one_mul] using he))

end

end MetaMathlibExt
