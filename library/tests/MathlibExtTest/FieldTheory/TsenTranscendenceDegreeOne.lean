/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.FieldTheory.TsenTranscendenceDegreeOne
import Mathlib.FieldTheory.RatFunc.Degree
import MathlibExt.AlgebraicGeometry.Curve.IsCurveOver

/-!
# Tests for Tsen's theorem in transcendence degree one
-/

open MvPolynomial

section Curve

open AlgebraicCurve

variable (k : Type*) {K : Type*} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
  [Algebra.EssFiniteType k K] [IsCurveOver k K]

include k

-- Over the function field of a curve over an algebraically closed field, every conic has a point.
example {p : MvPolynomial (Fin 3) K} (hp : p.IsHomogeneous 2) :
    ∃ x : Fin 3 → K, (∃ i, x i ≠ 0) ∧ eval x p = 0 :=
  hp.exists_ne_zero_eval_eq_zero_of_trdeg_eq_one
    (IsCurveOver.trdeg_eq_one_of_perfectField (K := k)) two_pos (by simp)

-- Every element of the function field is a norm from every finite extension of the function field.
example (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L] (f : K) :
    ∃ u : L, Algebra.norm K u = f :=
  Algebra.norm_surjective_of_trdeg_eq_one (IsCurveOver.trdeg_eq_one_of_perfectField (K := k)) L f

end Curve

section RatFunc

variable (k : Type*) [Field k]

-- The field `K` need not be finitely generated: it can be any algebraic extension of `k(t)`.
example [IsAlgClosed k] {K : Type*} [Field K] [Algebra k K] [Algebra (RatFunc k) K]
    [IsScalarTower k (RatFunc k) K] [Algebra.IsAlgebraic (RatFunc k) K] {σ : Type*} [Fintype σ]
    {d : ℕ} {p : MvPolynomial σ K} (hp : p.IsHomogeneous d) (hd : 0 < d)
    (hdσ : d < Fintype.card σ) : ∃ x : σ → K, (∃ i, x i ≠ 0) ∧ eval x p = 0 := by
  have : Algebra.IsAlgebraic (Polynomial k) (RatFunc k) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors (Polynomial k))
  have h : Algebra.trdeg k (RatFunc k) = 1 := by
    rw [← trdeg_add_eq k (Polynomial k), Polynomial.trdeg_of_isDomain, trdeg_eq_zero, add_zero]
  have hK := lift_trdeg_add_eq k (RatFunc k) K
  rw [h, trdeg_eq_zero] at hK
  exact hp.exists_ne_zero_eval_eq_zero_of_trdeg_eq_one (k := k) (by simpa using hK.symm) hd hdσ

-- The number of variables cannot be equal to the degree: `x ^ 2 - t * y ^ 2` has no zero in `k(t)`
-- other than the origin, because squares have even degree in `t`.
example : ¬ ∃ x : Fin 2 → RatFunc k, (∃ i, x i ≠ 0) ∧
    eval x (X 0 ^ 2 - C RatFunc.X * X 1 ^ 2) = 0 := by
  rintro ⟨x, hx, h⟩
  simp only [map_sub, map_mul, map_pow, eval_X, eval_C, sub_eq_zero] at h
  have h1 : x 1 ≠ 0 := fun h1 => by
    rw [h1, zero_pow two_ne_zero, mul_zero] at h
    simp_all [Fin.exists_fin_two]
  have h0 : x 0 ≠ 0 := fun h0 => by
    simp_all [RatFunc.X_ne_zero]
  have hdeg := congrArg RatFunc.intDegree h
  rw [pow_two, pow_two, RatFunc.intDegree_mul h0 h0, RatFunc.intDegree_mul RatFunc.X_ne_zero
    (mul_ne_zero h1 h1), RatFunc.intDegree_mul h1 h1, RatFunc.intDegree_X] at hdeg
  omega

end RatFunc
