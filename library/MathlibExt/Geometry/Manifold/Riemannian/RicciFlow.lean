/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import MathlibExt.Geometry.Manifold.Riemannian.Curvature
public import MathlibExt.Geometry.Manifold.Riemannian.Volume

/-!
# Hamilton's Ricci flow

A family of `C^∞` Riemannian metrics `g t` on a manifold `M`, for `t` in an interval `J`, is a
solution of Hamilton's Ricci flow when it is smooth in `(t, x)` and `∂g/∂t = -2 Ric(g t)` on `J`.
On a closed manifold of dimension `n ≥ 2` it is a solution of the normalized Ricci flow when
`∂g/∂t = -2 Ric(g t) + (2 / n) R̄(g t) g t`, where `R̄(g)` is the average of the scalar curvature
of `g` for the Riemannian volume of `g`.

## Main definitions

* `Manifold.IsRicciFlow I g J`: the family `g` solves the Ricci flow on the interval `J`.
* `Manifold.IsNormalizedRicciFlow I hn g J`: on a closed manifold of dimension at least `2`, the
  family `g` solves the normalized Ricci flow on the interval `J`.

## Implementation notes

The family is a map `g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)`, of
which only the values on `J` matter. Smoothness in `(t, x)` is `ContMDiffOn` on `J ×ˢ univ` of the
map sending `(t, x)` to the bilinear form `(g t).inner x` in the bundle of bilinear forms on the
tangent spaces; the `contMDiff` field of each `g t` is the smoothness of this map in `x` alone. The
time derivative is a derivative within `J`, of `s ↦ (g s).inner x v w` for every point `x` and
tangent vectors `v` and `w` at `x`.

The curvatures of `g t` are `Manifold.ricci` and `Manifold.scalarCurvature`, computed with `g t`
installed as the `RiemannianBundle` structure of the tangent bundle, as in
`Manifold.AdmitsPositiveScalarCurvatureMetric`, so they do not depend on any metric instance
already present on `M`. The volume of `g t` is `Manifold.riemannianVolume` for the distance of
`g t`, built by Mathlib's `EMetricSpace.ofRiemannianMetric` with the topology of `M`, and the
Borel σ-algebra.

## References

* [J. W. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*
  (Chapter 3, §1, Definition 3.1, p. 63)][morgan2007ricci]
* [H.-D. Cao and X.-P. Zhu, *Hamilton-Perelman's Proof of the Poincaré Conjecture and the
  Geometrization Conjecture* (Chapter 5, p. 156)][cao2006hamilton]
-/

@[expose] public section

open Bundle MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Hamilton's Ricci flow.** Let $M$ be a smooth manifold without boundary modeled on a
finite-dimensional real vector space, and let $J \subseteq \mathbb{R}$. A family
$(g(t))_{t \in J}$ of $C^\infty$ Riemannian metrics on $M$ is a solution of the Ricci flow on $J$
when $J$ is an interval, the family is smooth as a function of $(t, x) \in J \times M$ and, for
every $t \in J$,
$$\frac{\partial g}{\partial t}(t) = -2 \operatorname{Ric}(g(t)),$$
where $\operatorname{Ric}(g(t))$ is the Ricci curvature of $g(t)$. The equation means that for
every $x \in M$ and all $v, w \in T_xM$, the function $s \mapsto g(s)_x(v, w)$ has derivative
$-2 \operatorname{Ric}(g(t))_x(v, w)$ at $t$ within $J$, a one-sided derivative when $t$ is an
endpoint of $J$.

The family is given for every $t \in \mathbb{R}$, and only its values on $J$ matter. When $J$ has
at most one point, the derivative condition holds for every family. No Hausdorff, completeness
or compactness assumption on $M$ is part of the definition.

Source: [J. W. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*
(Chapter 3, §1, Definition 3.1, p. 63)][morgan2007ricci] for the equation
$\partial g / \partial t = -2 \operatorname{Ric}(g)$, whose solutions are one-parameter families
of metrics $g(t)$ on a smooth manifold, with $t$ in a non-degenerate interval. Introduced here: the
absence of boundary, the intervals with at most one point, the smoothness in $(t, x)$ and the
derivatives within $J$. -/
@[nolint unusedArguments]
def IsRicciFlow [BoundarylessManifold I M]
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (J : Set ℝ) :
    Prop :=
  J.OrdConnected ∧
    ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.2
        ((g p.1).inner p.2))
      (J ×ˢ Set.univ) ∧
    ∀ t ∈ J,
      letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨(g t).toRiemannianMetric⟩
      ∀ (x : M) (v w : TangentSpace I x),
        HasDerivWithinAt (fun s ↦ (g s).inner x v w) (-2 * ricci I x v w) J t

/-- **Hamilton's normalized Ricci flow.** Let $M$ be a closed manifold (compact, Hausdorff, smooth
and without boundary) modeled on a real vector space of dimension $n \ge 2$, and let
$J \subseteq \mathbb{R}$. A family $(g(t))_{t \in J}$ of $C^\infty$ Riemannian metrics on $M$ is a
solution of the normalized Ricci flow on $J$ when $J$ is an interval, the family is smooth as a
function of $(t, x) \in J \times M$ and, for every $t \in J$,
$$\frac{\partial g}{\partial t}(t) = -2 \operatorname{Ric}(g(t))
  + \frac{2}{n} \bar R(g(t))\, g(t), \qquad
  \bar R(g) = \frac{\int_M R(g)\, dV_g}{\operatorname{Vol}(M, g)},$$
where $\operatorname{Ric}(g)$ and $R(g)$ are the Ricci and scalar curvatures of $g$, $V_g$ is the
Riemannian volume measure of $g$ and $\operatorname{Vol}(M, g) = V_g(M)$. The equation is read as
in the Ricci flow: for every $x \in M$ and all $v, w \in T_xM$, the function
$s \mapsto g(s)_x(v, w)$ has derivative
$-2 \operatorname{Ric}(g(t))_x(v, w) + \frac{2}{n} \bar R(g(t))\, g(t)_x(v, w)$ at $t$ within $J$.

The measure $V_g$ is the normalized $n$-dimensional Hausdorff measure of the Riemannian distance
of $g$, which is classically the Riemannian volume measure. The integral is a Bochner integral,
which is $0$ for a function that is not integrable, and $\operatorname{Vol}(M, g)$ enters as a
real number, which is $0$ when the volume is infinite, with division by $0$ giving $0$. The family
is given for every $t \in \mathbb{R}$, and only its values on $J$ matter. The hypothesis $n \ge 2$
is part of the setting and is not used in the formula.

Source: [H.-D. Cao and X.-P. Zhu, *Hamilton-Perelman's Proof of the Poincaré Conjecture and the
Geometrization Conjecture* (Chapter 5, p. 156)][cao2006hamilton] for the equation
$\partial g_{ij} / \partial t = \frac{2}{n} r g_{ij} - 2 R_{ij}$ on a compact manifold of dimension
$n$, where $r = \int_M R \, dV \big/ \int_M dV$ is the average scalar curvature. Introduced here:
the absence of boundary, the Hausdorff property, $n \ge 2$, the interval $J$, the smoothness in
$(t, x)$ and the derivatives within $J$. -/
@[nolint unusedArguments]
def IsNormalizedRicciFlow [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
    (_hn : 2 ≤ Module.finrank ℝ E)
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (J : Set ℝ) :
    Prop :=
  J.OrdConnected ∧
    ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.2
        ((g p.1).inner p.2))
      (J ×ˢ Set.univ) ∧
    ∀ t ∈ J,
      letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨(g t).toRiemannianMetric⟩
      haveI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
        ⟨⟨(g t).inner, (g t).contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
      letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
      letI : MeasurableSpace M := borel M
      haveI : BorelSpace M := ⟨rfl⟩
      ∀ (x : M) (v w : TangentSpace I x),
        HasDerivWithinAt (fun s ↦ (g s).inner x v w)
          (-2 * ricci I x v w + 2 / (Module.finrank ℝ E : ℝ) *
            ((∫ y, scalarCurvature I y ∂riemannianVolume I M) /
              (riemannianVolume I M Set.univ).toReal) * (g t).inner x v w) J t

end Manifold
