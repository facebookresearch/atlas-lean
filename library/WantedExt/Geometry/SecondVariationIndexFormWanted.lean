/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.Geometry.Manifold.Riemannian.JacobiField

/-!
# Second variation of energy and the index form

The second variation formula for the energy of a proper variation of a geodesic segment in a
Riemannian manifold, and its arc-length form for a unit-speed geodesic and a normal variation,
stated with the covariant derivative along a curve `Manifold.HasCovariantDerivAlong` and the
Riemann curvature endomorphism `Manifold.riemannCurvature`.

* `Manifold.secondVariation_eq_indexForm`: the energy of a proper variation of a geodesic has
  vanishing first variation and second variation equal to the index form of its variation field;
  for a unit-speed geodesic and a normal variation the second variation of length is the same.
-/

@[expose] public section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- **Second variation of energy and the index form.** Let $(M, g)$ be a smooth Riemannian
manifold without boundary, modeled on a finite-dimensional real normed space, with Levi-Civita
connection $\nabla$ and Riemann curvature endomorphism
$R(X, Y)Z = \nabla_X \nabla_Y Z - \nabla_Y \nabla_X Z - \nabla_{[X, Y]} Z$
(`Manifold.riemannCurvature`). Let $a < b$ and $\varepsilon > 0$ be real numbers, and let
$\Gamma : \mathbb{R} \times \mathbb{R} \to M$ be smooth on an open set containing
$(-\varepsilon, \varepsilon) \times [a, b]$, with $\Gamma(s, a) = \Gamma(0, a)$ and
$\Gamma(s, b) = \Gamma(0, b)$ for every $s \in (-\varepsilon, \varepsilon)$: a proper variation of
the curve $\gamma(t) = \Gamma(0, t)$. Velocities are manifold derivatives applied to $1$: write
$\dot\gamma(t)$ for the velocity of $\gamma$ at $t$, $V(t) = \partial_s \Gamma(0, t) \in
T_{\gamma(t)} M$ for the variation field, and, for the curves $\Gamma_s = \Gamma(s, \cdot)$,
$$E(s) = \frac{1}{2} \int_a^b \lVert \dot\Gamma_s(t) \rVert^2 \, dt, \qquad
L(s) = \int_a^b \lVert \dot\Gamma_s(t) \rVert \, dt$$
for their energy and length on $[a, b]$. Suppose that $\gamma$ is a geodesic on $[a, b]$:
$D_t \dot\gamma(t) = 0$ for every $t \in [a, b]$, where $D_t$ is the covariant derivative along
$\gamma$ (`Manifold.HasCovariantDerivAlong`, characterized by metric compatibility against test
vector fields). Then the covariant derivative $D_t V(t)$ of the variation field along $\gamma$
exists at every $t \in [a, b]$ (it is unique there by `Manifold.HasCovariantDerivAlong.unique`),
and,
with the index form of $V$,
$$I(V, V) = \int_a^b \left( \langle D_t V, D_t V \rangle
  - \langle R(V, \dot\gamma) \dot\gamma, V \rangle \right) dt,$$
the following hold:
1. $E$ is differentiable on a neighbourhood of $0$, its derivative vanishes at $0$ (the first
   variation vanishes), and its derivative is differentiable at $0$ with second derivative
   $E''(0) = I(V, V)$;
2. if moreover $\lVert \dot\gamma(t) \rVert = 1$ and $\langle V(t), \dot\gamma(t) \rangle = 0$ for
   every $t \in [a, b]$ (a unit-speed geodesic and a normal variation), then $L$ is
   differentiable on a neighbourhood of $0$ and its derivative is differentiable at $0$ with
   second derivative $L''(0) = I(V, V)$.

The caveat of `Manifold.riemannCurvature` about the regularity of Mathlib's Levi-Civita
connection applies.

Sources:
- W. Ballmann, *Basic Differential Geometry: Variational Theory of Geodesics*, lecture notes,
  Universität Bonn (PDF of 15 January 2011),
  <https://people.mpim-bonn.mpg.de/hwbllmnn/archiv/dg4var02.pdf>, First Variation of Energy 3.1
  (p. 9) and Second Variation of Energy 3.3 (p. 10). The source does not prove clause 1: it
  states 3.1 and 3.3, for general and two-parameter variations of a geodesic, and leaves their
  proofs as an exercise (p. 9).
- U. Lang, *Riemannian and Metric Geometry*, lecture notes, ETH Zürich (preliminary version of
  January 5, 2026), <https://people.math.ethz.ch/~lang/RG.pdf>, Theorem 3.1 (p. 35) and the proper
  and normal cases after it (clause 2). -/
theorem_wanted secondVariation_eq_indexForm (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [FiniteDimensional ℝ E] {a b ε : ℝ} (hab : a < b) (hε : 0 < ε) (Γ : ℝ → ℝ → M)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hsub : Ioo (-ε) ε ×ˢ Icc a b ⊆ U)
    (hΓ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (Function.uncurry Γ) U)
    (hproper : ∀ s ∈ Ioo (-ε) ε, Γ s a = Γ 0 a ∧ Γ s b = Γ 0 b) :
    let u : ℝ → TangentBundle I M := fun t ↦ ⟨Γ 0 t, mfderiv 𝓘(ℝ) I (Γ 0) t (1 : ℝ)⟩
    let V : (t : ℝ) → TangentSpace I (u t).proj :=
      fun t ↦ mfderiv 𝓘(ℝ) I (fun s ↦ Γ s t) 0 (1 : ℝ)
    let energy : ℝ → ℝ :=
      fun s ↦ (1 / 2 : ℝ) * ∫ t in a..b, ‖mfderiv 𝓘(ℝ) I (Γ s) t (1 : ℝ)‖ ^ 2
    let length : ℝ → ℝ := fun s ↦ ∫ t in a..b, ‖mfderiv 𝓘(ℝ) I (Γ s) t (1 : ℝ)‖
    (∀ t ∈ Icc a b, HasCovariantDerivAlong I u (fun r ↦ (u r).snd) (fun _ ↦ 0) t) →
      ∃ V' : (t : ℝ) → TangentSpace I (u t).proj,
        (∀ t ∈ Icc a b, HasCovariantDerivAlong I u V V' t) ∧
        let index : ℝ := ∫ t in a..b, (inner ℝ (V' t) (V' t) -
          inner ℝ (riemannCurvature I (u t).proj (V t) (u t).snd (u t).snd) (V t))
        (∃ E' : ℝ → ℝ, (∀ᶠ s in 𝓝 0, HasDerivAt energy (E' s) s) ∧ E' 0 = 0 ∧
          HasDerivAt E' index 0) ∧
        ((∀ t ∈ Icc a b, ‖(u t).snd‖ = 1) → (∀ t ∈ Icc a b, inner ℝ (V t) (u t).snd = 0) →
          ∃ L' : ℝ → ℝ, (∀ᶠ s in 𝓝 0, HasDerivAt length (L' s) s) ∧ HasDerivAt L' index 0)

end Manifold
