/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.Instances.Real
public import MathlibExt.Geometry.Manifold.Riemannian.GeodesicFlow
public import MathlibExt.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature
public import MathlibExt.Geometry.Manifold.Riemannian.Curvature
public import MathlibExt.Geometry.Manifold.Riemannian.JacobiField

/-!
# Simple Riemannian manifolds

A compact Riemannian manifold with boundary is simple when its boundary is strictly convex, it
has no conjugate points, and it is non-trapping. `IsSimpleRiemannianManifold m M` states these
three conditions for a smooth Riemannian manifold `M` of dimension `m + 1` modelled on the closed
half-space, with no further hypothesis. `SimpleRiemannianManifold m _hm M` is the simplicity
proposition in the setting of the definition, a compact, connected, Hausdorff, second-countable
manifold of dimension at least `2` with nonempty boundary, given together with its defining
equivalence; its proposition is `IsSimpleRiemannianManifold m M`.
-/

@[expose] public section

open Bundle
open scoped Manifold ContDiff

namespace Manifold

/-- **Simplicity conditions for a Riemannian manifold with boundary.** Let $M$ be a smooth
manifold of dimension $m + 1$ modelled on the closed half-space
$\{y \in \mathbb{R}^{m+1} : y_0 \ge 0\}$, with a smooth Riemannian metric $g$, its Levi-Civita
connection $\nabla$ and its Riemann curvature
$R(X, Y)W = \nabla_X \nabla_Y W - \nabla_Y \nabla_X W - \nabla_{[X, Y]} W$; $M$ need not be
compact, connected, Hausdorff or second-countable, and its boundary may be empty. For $x \in M$
and $v \in T_xM$, let $\delta_x(v)$ be the coordinate $y_0$ of the image of $v$ under the
derivative at $x$ of the extended chart at $x$. The proposition holds exactly when the following
three conditions hold.

- **Strictly convex boundary.** Some vector field $\nu$ on $M$ satisfies, at every boundary
  point $x$: $\nu$ is smooth at $x$, $|\nu_x| = 1$, $\delta_x(\nu_x) > 0$, and
  $g_x(\nu_x, v) = 0$ whenever $\delta_x(v) = 0$; $-g_x(\nabla_v \nu, w) = g_x(\nabla_v(-\nu), w)$
  whenever $\delta_x(v) = \delta_x(w) = 0$; and $-g_x(\nabla_v \nu, v) > 0$ whenever
  $\delta_x(v) = 0$ and $v \ne 0$.
- **No conjugate points.** No geodesic velocity curve defined on all of $\mathbb{R}$ carries a
  Jacobi field that vanishes at two distinct times without vanishing at every time; and for all
  real $a < b$, every Jacobi field on $[a, b]$ along a geodesic velocity curve on $[a, b]$ that
  vanishes at $a$ and at $b$ vanishes on $[a, b]$.
- **Non-trapping.** For every unit tangent vector $p$ there are real numbers $a \le 0 \le b$ and
  a unit-speed geodesic velocity curve $u$ on $[a, b]$ with $u(0) = p$, whose base points at $a$
  and at $b$ are boundary points and whose base points at times in $(a, b)$ are interior points,
  such that every unit-speed geodesic velocity curve on an interval $[c, d]$ with $c \le a$ and
  $b \le d$ that agrees with $u$ on $[a, b]$ has $c = a$ and $d = b$.

Here, for a curve $u : \mathbb{R} \to TM$ with base curve $\gamma$, fields $V$ and $V'$ along
$\gamma$ and a set $S \subseteq \mathbb{R}$, $D_tV = V'$ on $S$ means that at every $t \in S$ the
curve $\gamma$ has derivative $u(t)$ within $S$, and for every vector field $W$ on $M$
differentiable at $\gamma(t)$ the function $s \mapsto g(V(s), W(\gamma(s)))$ has derivative
$g(V'(t), W(\gamma(t))) + g(V(t), \nabla_{u(t)} W)$ within $S$ at $t$. A geodesic velocity curve on
$S$ is a curve $u$ continuous on $S$ with $D_tu = 0$ on $S$, reading $u$ as a field along $\gamma$;
it has unit speed on $[a, b]$ when $|u(t)| = 1$ for every $t \in [a, b]$. A Jacobi field on $S$
along $u$ is a field $J$ along $\gamma$ with a field $J'$ along $\gamma$ such that $J$ and $J'$ are
continuous on $S$ as maps into $TM$, $D_tJ = J'$ on $S$ and $D_tJ' = -R(J, u)u$ on $S$. On all of
$\mathbb{R}$, geodesic velocity curves and Jacobi fields are meant in the same sense with
$S = \mathbb{R}$, without the continuity requirements.

Source: Paternain–Salo–Uhlmann, *Geometric Inverse Problems*, Definitions 3.1.3, 3.1.7, 3.7.4
and 3.8.1 (not read; unverified), https://doi.org/10.1017/9781009039901; the source states these
conditions for compact connected manifolds with boundary, and here they are stated without those
hypotheses (not read; unverified). -/
def IsSimpleRiemannianManifold (m : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (Nat.succ m)) M]
    [hM : IsManifold (𝓡∂ (Nat.succ m)) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (Nat.succ m)) x)]
    [hg : IsContMDiffRiemannianBundle (𝓡∂ (Nat.succ m)) ∞
      (EuclideanSpace ℝ (Fin (Nat.succ m)))
      (fun x : M ↦ TangentSpace (𝓡∂ (Nat.succ m)) x)] : Prop :=
  let I := 𝓡∂ (Nat.succ m)
  letI : IsManifold I ∞ M := hM
  letI : IsContMDiffRiemannianBundle I ∞
    (EuclideanSpace ℝ (Fin (Nat.succ m))) (fun x : M ↦ TangentSpace I x) := hg
  letI : IsContMDiffRiemannianBundle I 1
    (EuclideanSpace ℝ (Fin (Nat.succ m))) (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let connection := CovariantDerivative.leviCivitaConnection I M
  let δ := fun (x : M) (v : TangentSpace I x) ↦
    (mvfderiv I (extChartAt I x) x v) 0
  let covariantOn := fun (u : ℝ → TangentBundle I M)
    (V V' : (t : ℝ) → TangentSpace I (u t).proj) (S : Set ℝ) ↦
    ∀ t ∈ S,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun s ↦ (u s).proj) S t
        (ContinuousLinearMap.toSpanSingleton ℝ (u t).snd) ∧
      ∀ W : (x : M) → TangentSpace I x, MDiffAt (T% W) (u t).proj →
        HasDerivWithinAt (fun s ↦ inner ℝ (V s) (W (u s).proj))
          (inner ℝ (V' t) (W (u t).proj) +
            inner ℝ (V t) (connection W (u t).proj (u t).snd)) S t
  let geodesicOn := fun (u : ℝ → TangentBundle I M) (S : Set ℝ) ↦
    ContinuousOn u S ∧ covariantOn u (fun t ↦ (u t).snd) (fun _ ↦ 0) S
  let jacobiOn := fun (u : ℝ → TangentBundle I M)
    (J : (t : ℝ) → TangentSpace I (u t).proj) (S : Set ℝ) ↦
    ∃ J' : (t : ℝ) → TangentSpace I (u t).proj,
      ContinuousOn (fun t ↦ (⟨(u t).proj, J t⟩ : TangentBundle I M)) S ∧
      ContinuousOn (fun t ↦ (⟨(u t).proj, J' t⟩ : TangentBundle I M)) S ∧
      covariantOn u J J' S ∧
      covariantOn u J'
        (fun t ↦ -riemannCurvature I (u t).proj (J t) (u t).snd (u t).snd) S
  let unitGeodesicOn := fun (u : ℝ → TangentBundle I M) (a b : ℝ) ↦
    geodesicOn u (Set.Icc a b) ∧ ∀ t ∈ Set.Icc a b, u t ∈ unitTangentBundle I M
  (∃ ν : (x : M) → TangentSpace I x,
    (∀ x : M, I.IsBoundaryPoint x →
      ContMDiffAt I I.tangent ∞ (T% ν) x ∧ ‖ν x‖ = 1 ∧ 0 < δ x (ν x) ∧
        ∀ v : TangentSpace I x, δ x v = 0 → inner ℝ (ν x) v = 0) ∧
    (∀ x : M, I.IsBoundaryPoint x →
      ∀ v w : TangentSpace I x, δ x v = 0 → δ x w = 0 →
        -inner ℝ (connection ν x v) w = inner ℝ (connection (fun y ↦ -ν y) x v) w) ∧
    (∀ x : M, I.IsBoundaryPoint x →
      ∀ v : TangentSpace I x, δ x v = 0 → v ≠ 0 →
        0 < -inner ℝ (connection ν x v) v)) ∧
  HasNoConjugatePoints I M ∧
  (∀ (a b : ℝ) (u : ℝ → TangentBundle I M)
    (J : (t : ℝ) → TangentSpace I (u t).proj),
    a < b → geodesicOn u (Set.Icc a b) → jacobiOn u J (Set.Icc a b) →
      J a = 0 → J b = 0 → ∀ t ∈ Set.Icc a b, J t = 0) ∧
  (∀ p : unitTangentBundle I M,
    ∃ (a b : ℝ) (u : ℝ → TangentBundle I M),
      a ≤ 0 ∧ 0 ≤ b ∧ u 0 = (p : TangentBundle I M) ∧ unitGeodesicOn u a b ∧
      I.IsBoundaryPoint (u a).proj ∧ I.IsBoundaryPoint (u b).proj ∧
      (∀ t ∈ Set.Ioo a b, I.IsInteriorPoint (u t).proj) ∧
      (∀ (c d : ℝ) (w : ℝ → TangentBundle I M),
        c ≤ a → b ≤ d → unitGeodesicOn w c d →
          (∀ t ∈ Set.Icc a b, w t = u t) → c = a ∧ d = b))

-- `IsSimpleRiemannianManifold m M` states the defining conditions without `_hm` and the
-- `T2Space`, `SecondCountableTopology`, `CompactSpace`, `ConnectedSpace` and nonempty-boundary
-- instances, which the conditions do not use.
/-- **Simple Riemannian manifold.** Let `M` be a compact, connected, Hausdorff,
second-countable smooth Riemannian manifold of dimension `m + 1 ≥ 2`, modelled on
the closed half-space, with nonempty boundary. Simplicity is the proposition
specified by the following three defining conditions.

* The boundary is strictly convex: for a smooth extension `ν` of its inward unit
  normal, `IIₓ(v,w) = -⟪∇ᵥν,w⟫ = ⟪∇ᵥ(-ν),w⟫`, and `IIₓ(v,v) > 0` for every
  nonzero boundary tangent vector. The boundary tangent space is the kernel of
  the differential of the first coordinate of a boundary chart; inward means
  that this differential is positive on `ν`.
* No geodesic segment contains conjugate points: every Jacobi field on a closed
  geodesic interval that vanishes at its two distinct endpoints is identically
  zero on that interval. The existing `HasNoConjugatePoints` condition for
  geodesics defined on all of `ℝ` is included as well.
* Every unit initial tangent vector has a maximal unit-speed geodesic on
  `[a,b]`, with `a ≤ 0 ≤ b`, boundary endpoints and interior base points on
  `(a,b)`. Thus the exit times `τ₋ = -a` and `τ₊ = b` are finite. Maximality means
  that no larger closed interval in `M` carries a unit-speed geodesic extending
  this velocity curve. Zero exit times are allowed at boundary initial points.

On a closed interval derivatives are taken within that interval, including
one-sided derivatives at its endpoints. The covariant derivative is specified
by metric compatibility against differentiable vector fields; the Jacobi
equation is `Dₜ²J + R(J,γ')γ' = 0`, with the existing `riemannCurvature`.
Velocity curves and the tangent-bundle lifts of Jacobi fields and their first
covariant derivatives are continuous on their intervals.

Sources: Paternain–Salo–Uhlmann, *Geometric Inverse Problems*, Definition 3.8.1
and Proposition 3.8.2, https://doi.org/10.1017/9781009039901;
Sharafutdinov, *Integral Geometry of Tensor Fields*, Chapter 1,
https://doi.org/10.1515/9783110900095. -/
@[nolint unusedArguments]
public def SimpleRiemannianManifold (m : ℕ) (_hm : 2 ≤ Nat.succ m)
    (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace (Nat.succ m)) M]
    [hM : IsManifold (𝓡∂ (Nat.succ m)) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (Nat.succ m)) x)]
    [hg : IsContMDiffRiemannianBundle (𝓡∂ (Nat.succ m)) ∞
      (EuclideanSpace ℝ (Fin (Nat.succ m)))
      (fun x : M ↦ TangentSpace (𝓡∂ (Nat.succ m)) x)]
    [Nonempty ((𝓡∂ (Nat.succ m)).boundary M)] :
    let I := 𝓡∂ (Nat.succ m)
    letI : IsManifold I ∞ M := hM
    letI : IsContMDiffRiemannianBundle I ∞
      (EuclideanSpace ℝ (Fin (Nat.succ m))) (fun x : M ↦ TangentSpace I x) := hg
    letI : IsContMDiffRiemannianBundle I 1
      (EuclideanSpace ℝ (Fin (Nat.succ m))) (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    let connection := CovariantDerivative.leviCivitaConnection I M
    let δ := fun (x : M) (v : TangentSpace I x) ↦
      (mvfderiv I (extChartAt I x) x v) 0
    let covariantOn := fun (u : ℝ → TangentBundle I M)
      (V V' : (t : ℝ) → TangentSpace I (u t).proj) (S : Set ℝ) ↦
      ∀ t ∈ S,
        HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun s ↦ (u s).proj) S t
          (ContinuousLinearMap.toSpanSingleton ℝ (u t).snd) ∧
        ∀ W : (x : M) → TangentSpace I x, MDiffAt (T% W) (u t).proj →
          HasDerivWithinAt (fun s ↦ inner ℝ (V s) (W (u s).proj))
            (inner ℝ (V' t) (W (u t).proj) +
              inner ℝ (V t) (connection W (u t).proj (u t).snd)) S t
    let geodesicOn := fun (u : ℝ → TangentBundle I M) (S : Set ℝ) ↦
      ContinuousOn u S ∧ covariantOn u (fun t ↦ (u t).snd) (fun _ ↦ 0) S
    let jacobiOn := fun (u : ℝ → TangentBundle I M)
      (J : (t : ℝ) → TangentSpace I (u t).proj) (S : Set ℝ) ↦
      ∃ J' : (t : ℝ) → TangentSpace I (u t).proj,
        ContinuousOn (fun t ↦ (⟨(u t).proj, J t⟩ : TangentBundle I M)) S ∧
        ContinuousOn (fun t ↦ (⟨(u t).proj, J' t⟩ : TangentBundle I M)) S ∧
        covariantOn u J J' S ∧
        covariantOn u J'
          (fun t ↦ -riemannCurvature I (u t).proj (J t) (u t).snd (u t).snd) S
    let unitGeodesicOn := fun (u : ℝ → TangentBundle I M) (a b : ℝ) ↦
      geodesicOn u (Set.Icc a b) ∧ ∀ t ∈ Set.Icc a b, u t ∈ unitTangentBundle I M
    {simple : Prop // simple ↔
      (∃ ν : (x : M) → TangentSpace I x,
        (∀ x : M, I.IsBoundaryPoint x →
          ContMDiffAt I I.tangent ∞ (T% ν) x ∧ ‖ν x‖ = 1 ∧ 0 < δ x (ν x) ∧
            ∀ v : TangentSpace I x, δ x v = 0 → inner ℝ (ν x) v = 0) ∧
        (∀ x : M, I.IsBoundaryPoint x →
          ∀ v w : TangentSpace I x, δ x v = 0 → δ x w = 0 →
            -inner ℝ (connection ν x v) w = inner ℝ (connection (fun y ↦ -ν y) x v) w) ∧
        (∀ x : M, I.IsBoundaryPoint x →
          ∀ v : TangentSpace I x, δ x v = 0 → v ≠ 0 →
            0 < -inner ℝ (connection ν x v) v)) ∧
      HasNoConjugatePoints I M ∧
      (∀ (a b : ℝ) (u : ℝ → TangentBundle I M)
        (J : (t : ℝ) → TangentSpace I (u t).proj),
        a < b → geodesicOn u (Set.Icc a b) → jacobiOn u J (Set.Icc a b) →
          J a = 0 → J b = 0 → ∀ t ∈ Set.Icc a b, J t = 0) ∧
      (∀ p : unitTangentBundle I M,
        ∃ (a b : ℝ) (u : ℝ → TangentBundle I M),
          a ≤ 0 ∧ 0 ≤ b ∧ u 0 = (p : TangentBundle I M) ∧ unitGeodesicOn u a b ∧
          I.IsBoundaryPoint (u a).proj ∧ I.IsBoundaryPoint (u b).proj ∧
          (∀ t ∈ Set.Ioo a b, I.IsInteriorPoint (u t).proj) ∧
          (∀ (c d : ℝ) (w : ℝ → TangentBundle I M),
            c ≤ a → b ≤ d → unitGeodesicOn w c d →
              (∀ t ∈ Set.Icc a b, w t = u t) → c = a ∧ d = b))} :=
  ⟨IsSimpleRiemannianManifold m M, Iff.rfl⟩

end Manifold
