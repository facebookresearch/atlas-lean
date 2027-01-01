/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Analysis.Calculus.DifferentialForm.PoincareLemma

/-!
# The radial homotopy on a star-shaped open subset of `ℝ^m`

For an open set `U ⊆ ℝ^m` (`EuclideanSpace ℝ (Fin m)`) that is star-shaped about `a`, and a smooth
form on `U` in the identity chart, this collects in one statement the integral formula for its
radial homotopy `DifferentialForm.radialHomotopyOn a`, the smoothness of that homotopy, the
homotopy formula `d K + K d = id`, its consequence for closed forms, and the degree-zero formula.
Each clause specializes a result of `MathlibExt.Analysis.Calculus.DifferentialForm.PoincareLemma`,
which holds on every real normed space.

## References

* R. Sjamaar, *Manifolds and Differential Forms*, revised edition (2017), Theorem 10.17 and
  Exercise 10.7.
-/

public section

open TopologicalSpace Set DifferentialForm MathlibExt.AlgebraicGeometry.ManifoldDifferentialForms

namespace StarConvex

/-- **The radial homotopy on a star-shaped open subset of $\mathbb{R}^m$.** Let
$U \subseteq \mathbb{R}^m$ be open and star-shaped about $a$ (for every $x \in U$ and
$0 \le t \le 1$, $a + t(x - a) \in U$), let $k \in \mathbb{N}$, and let $\omega$ be a smooth real
$(k + 1)$-form on $U$, in the identity chart. Write $\bar\omega$ for its extension by zero to
$\mathbb{R}^m$ and $K\omega$ = `radialHomotopyOn a ω` for its radial homotopy, a $k$-form on $U$.

* For $x \in U$ and $v_1, \dots, v_k \in \mathbb{R}^m$, $(K\omega)_x(v_1, \dots, v_k)$ is
  $\int_0^1 t^k\, \bar\omega_{a + t(x - a)}(x - a, v_1, \dots, v_k)\,dt$;
  the points $a + t(x - a)$ lie in $U$, where $\bar\omega = \omega$.
* $K\omega$ is smooth on $U$.
* $d(K\omega) + K(d\omega) = \omega$ on $U$, with no closedness assumption.
* If $d\omega = 0$, then $d(K\omega) = \omega$.
* For every smooth real function ($0$-form) $f$ on $U$ and $x \in U$,
  $K(df)(x) = \bar f(x) - \bar f(a)$; here $\bar f(x) = f(x)$, and $\bar f(a) = f(a)$ whenever $U$
  is nonempty, since then $a \in U$.

Source: R. Sjamaar, *Manifolds and Differential Forms*, revised edition (2017), Theorem 10.17 (the
Poincaré lemma, proved with the homotopy formula, Theorem 10.8) and Exercise 10.7 (the radial
formula on coordinate monomials of $\mathbb{R}^n$ about the origin). The star-shaped domain and
its centre $a$, the identity chart and the degree-zero clause are derived here. -/
theorem radialHomotopyOn_euclideanSpace {m k : ℕ} {U : Opens (EuclideanSpace ℝ (Fin m))}
    {a : EuclideanSpace ℝ (Fin m)} (hs : StarConvex ℝ a U)
    {ω : RoughForm ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) U (k + 1)}
    (hω : IsSmooth ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) ω) :
    (∀ (x : U) (v : Fin k → EuclideanSpace ℝ (Fin m)),
      radialHomotopyOn a ω x v = ∫ t in (0 : ℝ)..1,
        t ^ k • extendByZero ω (a + t • (x.val - a)) (Matrix.vecCons (x.val - a) v)) ∧
    IsSmooth ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) (radialHomotopyOn a ω) ∧
    exteriorDerivative ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))
        (radialHomotopyOn a ω) +
      radialHomotopyOn a
        (exteriorDerivative ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) ω) = ω ∧
    (exteriorDerivative ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) ω = 0 →
      exteriorDerivative ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))
        (radialHomotopyOn a ω) = ω) ∧
    ∀ f : RoughForm ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) U 0,
      IsSmooth ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) f → ∀ x : U,
        radialHomotopyOn a
          (exteriorDerivative ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) f) x =
          extendByZero f x.val - extendByZero f a := by
  have hω1 : ContDiffOn ℝ 1 (extendByZero ω) U :=
    ((isSmooth_iff_contDiffOn_extendByZero ω).mp hω).of_le (by exact_mod_cast le_top)
  refine ⟨fun x v => ?_, hs.isSmooth_radialHomotopyOn hω,
    hs.exteriorDerivative_radialHomotopyOn_add hω1,
    hs.exteriorDerivative_radialHomotopyOn_of_exteriorDerivative_eq_zero hω1,
    fun f hf x => hs.radialHomotopyOn_exteriorDerivative_eq_sub
      (((isSmooth_iff_contDiffOn_extendByZero f).mp hf).of_le (by exact_mod_cast le_top)) x⟩
  have hc := ((isSmooth_iff_contDiffOn_extendByZero ω).mp hω).continuousOn
  exact hs.radialHomotopy_apply hc x.2 v

end StarConvex
