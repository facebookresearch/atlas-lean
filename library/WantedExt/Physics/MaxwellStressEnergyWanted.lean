/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.CrossProduct
public import MathlibExt.Geometry.Manifold.Lorentzian.Basic

/-!
# Maxwell stress–energy and the dominant energy condition

We contract in arbitrary pointwise Lorentz-orthonormal bases, not necessarily smooth.
Only the contracted tensor is differentiated. To evaluate its covariant derivative on
vectors at a point, extend them in a local trivialization and subtract the two connection terms.
-/

open Bundle Lorentzian
open scoped Manifold ContDiff

namespace WantedExt.Physics

/-- The claim attributed to Hawking and Ellis and to Wald (not read; unverified) is as follows.
Let $F$ be a smooth real two-form on a smooth time-oriented four-dimensional spacetime
of signature $(-,+,+,+)$. In Heaviside–Lorentz units with $c=\varepsilon_0=\mu_0=1$, set
$T_{ab}=F_{ac}F_b{}^c-g_{ab}F_{cd}F^{cd}/4$. Indices are moved with the metric.
Then $T$ is symmetric and has zero metric trace. For each future unit timelike $u$,
$T(u,u)=(g(E,E)+g(B,B))/2\ge 0$, vanishing exactly where $F=0$, with
$E^a=F^a{}_b u^b$ and $B^a=\epsilon^{abcd}u_b F_{cd}/2$ for either orientation.
For future causal $u,v$, $T(u,v)\ge 0$ and $-T^a{}_b u^b$ is future causal or zero.
In an orthonormal frame (in particular an inertial frame in Minkowski space), setting
$E_i=F_{i0}$ and $(B_1,B_2,B_3)=(F_{23},F_{31},F_{12})$ gives
$T^{00}=(|E|^2+|B|^2)/2$ and $T^{0i}=(E\times B)^i$.

If the cyclic sum of $\nabla_a F_{bc}$ vanishes ($dF=0$) and $\nabla^a F_{ab}=-J_b$
for a smooth current $J$, then $\nabla^a T_{ab}=-F_{bc}J^c$, hence zero wherever $J=0$.
Here $\nabla$ is the Levi-Civita connection.

Source: [S. W. Hawking and G. F. R. Ellis, *The Large Scale Structure of Space-Time*
(Chapter 3 and §4.3) (not read; unverified)][hawkingEllis1973largeScale];
[R. M. Wald, *General Relativity* (Chapters 4 and 9) (not read; unverified)][wald1984relativity];
[R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*
(§19.5 and §19.8) (not read; unverified)][penrose2004road]. -/
public theorem_wanted maxwell_stressEnergy
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (S : Spacetime I M) (e : (x : M) → Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (he : ∀ x i j, S.g x (e x i) (e x j) = if i = j then (if i = 0 then -1 else 1) else 0)
    (F : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hF : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (F x)))
    (halt : ∀ x u v, F x u v = -F x v u) :
    let s : Fin 4 → ℝ := fun i ↦ if i = 0 then -1 else 1
    let T := fun (x : M) (u v : TangentSpace I x) ↦
      (∑ i, s i * F x u (e x i) * F x v (e x i)) - S.g x u v / 4 *
        ∑ i, ∑ j, s i * s j * F x (e x i) (e x j) ^ 2
    let D := fun (A : (y : M) → TangentSpace I y → TangentSpace I y → ℝ)
        (x : M) (w u v : TangentSpace I x) ↦
      let U := FiberBundle.extend E u
      let V := FiberBundle.extend E v
      let dA : ℝ := mfderiv I 𝓘(ℝ, ℝ) (fun y ↦ A y (U y) (V y)) x w
      dA - A x (S.connection U x w) v - A x u (S.connection V x w)
    let div := fun (A : (y : M) → TangentSpace I y → TangentSpace I y → ℝ)
        (x : M) (v : TangentSpace I x) ↦ ∑ i, s i * D A x (e x i) (e x i) v
    let f := fun x u v ↦ F x u v
    (∀ x u v, T x u v = T x v u) ∧
    (∀ x, (∑ i, s i * T x (e x i) (e x i)) = 0) ∧
    (∀ x u, S.IsFutureTimelike x u → S.g x u u = -1 →
      ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      let electric := ∑ i, (s i * F x (e x i) u) • e x i
      let ε := fun i j k l ↦ σ * (e x).det ![e x i, e x j, e x k, e x l]
      let magnetic := ∑ i, ((∑ j, ∑ k, ∑ l,
        ε i j k l * S.g x u (e x j) * F x (e x k) (e x l)) / 2) • e x i
      T x u u = (S.g x electric electric + S.g x magnetic magnetic) / 2 ∧
      0 ≤ T x u u ∧ (T x u u = 0 ↔ F x = 0)) ∧
    (∀ x u, S.IsFutureCausal x u →
      let flux := ∑ i, (-s i * T x (e x i) u) • e x i
      (∀ v, S.IsFutureCausal x v → 0 ≤ T x u v) ∧ (S.IsFutureCausal x flux ∨ flux = 0)) ∧
    (∀ x,
      let electric := fun i : Fin 3 ↦ F x (e x i.succ) (e x 0)
      let magnetic := ![F x (e x 2) (e x 3), F x (e x 3) (e x 1), F x (e x 1) (e x 2)]
      T x (e x 0) (e x 0) = (∑ i, (electric i ^ 2 + magnetic i ^ 2)) / 2 ∧
      ∀ i : Fin 3, -T x (e x 0) (e x i.succ) = crossProduct electric magnetic i) ∧
    ∀ J : (x : M) → TangentSpace I x, CMDiff ∞ (T% J) →
      (∀ x u v w, D f x u v w + D f x v w u + D f x w u v = 0) →
      (∀ x v, div f x v = -S.g x (J x) v) →
      ∀ x v, div T x v = -F x v (J x) ∧ (J x = 0 → div T x v = 0)

end WantedExt.Physics
