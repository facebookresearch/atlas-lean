/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.Manifold.Lorentzian.Curvature
public import MathlibExt.Geometry.Manifold.Lorentzian.Geodesic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

open Bundle Set
open scoped Manifold ContDiff

noncomputable section

namespace WantedExt.Physics

def timelikeJacobiFieldOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (S : Lorentzian.Spacetime I M) (c : ℝ → TangentBundle I M)
    (J J' : (t : ℝ) → TangentSpace I (c t).proj) (s : Set ℝ) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E)) ∞
    (fun t ↦ TotalSpace.mk' E (c t).proj (J t)) s ∧
  ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E)) ∞
    (fun t ↦ TotalSpace.mk' E (c t).proj (J' t)) s ∧
  ∀ t ∈ s, ∀ W : (x : M) → TangentSpace I x, MDiffAt (T% W) (c t).proj →
    HasDerivWithinAt (fun r ↦ S.g (c r).proj (J r) (W (c r).proj))
      (S.g (c t).proj (J' t) (W (c t).proj) +
        S.g (c t).proj (J t) (S.connection W (c t).proj (c t).snd)) s t ∧
    HasDerivWithinAt (fun r ↦ S.g (c r).proj (J' r) (W (c r).proj))
      (-S.g (c t).proj
          (S.connection.extendCurvature (c t).proj (J t) (c t).snd (c t).snd)
          (W (c t).proj) +
        S.g (c t).proj (J' t) (S.connection W (c t).proj (c t).snd)) s t

/-- **Timelike Raychaudhuri equation and focal-point bound.** In a smooth four-dimensional
spacetime without boundary, of signature `(-,+,+,+)`, let `u` be a smooth unit future timelike
geodesic field on an open region `U`. Hypersurface orthogonality is expressed by the symmetry of
`g(∇_v u,w)`; for a unit geodesic field this is equivalent to vanishing projected vorticity.
Choose any pointwise orthonormal frame `e₁,e₂,e₃` of `uᗮ`. Define
`P v = v + g(u,v)u`, `h(v,w) = g(v,w) + g(u,v)g(u,w)`, `θ = tr(v ↦ ∇_v u)`,
`σ(v,w) = g(∇_(P v) u,P w) - (θ/3)h(v,w)`, and
`σ² = ∑ i,j σ(eᵢ,eⱼ)²`. The shear is symmetric and spatially trace-free, `h` is positive
definite on `uᗮ`, and `σ² ≥ 0`.

Along each proper-time integral curve, `θ' = -θ²/3 - σ² - Ric(u,u)`. Timelike convergence
`Ric(v,v) ≥ 0` for every timelike `v`, or just `Ric(u,u) ≥ 0` along the curve,
implies `θ' ≤ -θ²/3`. Under either condition, a closed interval `[a,b]` on which the congruence
remains regular and `θ(a) < 0` satisfies `b-a < 3/|θ(a)|`, so no finite regular expansion can
persist through the indicated time.

If `θ(a) < 0` at its initial point and the unit future timelike normal geodesic extends smoothly
through `a + 3/|θ(a)|` and has `Ric(c',c') ≥ 0` up to that time (in particular under timelike
convergence), it has a focal point to the local orthogonal spacelike leaf through its initial point
in `(a,a + 3/|θ(a)|]`. Focality is stated by a smooth nonzero normal Jacobi field with `J(a) ∈ uᗮ`,
`D J(a) = ∇_(J(a)) u`, and `J(t) = 0`. The helper expresses `D J = J'`, `D J' = -R(J,c')c'` by
metric pairings with every vector field differentiable at the tested point; derivatives on the
closed interval are one-sided at its endpoints.

For the stress endomorphism `A` defined by `T(v,w) = g(A v,w)`, with `T = tr A`, the
trace-reversed Einstein equation without cosmological constant,
`Ric(v,w) = 8π(T(v,w) - (T/2)g(v,w))`, identifies timelike convergence with the strong
energy condition.

Sources: Hawking and Ellis, *The Large Scale Structure of Space-Time* (1973), Chapter 4,
§4.1, eq. (4.26) and Proposition 4.4.3, https://doi.org/10.1017/CBO9780511524646;
Wald, *General Relativity* (1984), Chapter 9, §9.2, eq. (9.2.11) and Lemma 9.2.1,
https://doi.org/10.7208/chicago/9780226870373.001.0001; O'Neill, *Semi-Riemannian Geometry
With Applications to Relativity* (1983), Chapter 10, Proposition 10.37,
ISBN 978-0-12-526740-3. -/
public theorem_wanted timelike_raychaudhuri_and_focusing
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (S : Lorentzian.Spacetime I M) (hdim : Module.finrank ℝ E = 4)
    (U : Set M) (hU : IsOpen U) (u : (x : M) → TangentSpace I x)
    (hu : CMDiff[U] ∞ (T% u))
    (hunit : ∀ x ∈ U, S.g x (u x) (u x) = -1)
    (hfuture : ∀ x ∈ U, S.IsFutureTimelike x (u x))
    (hgeodesic : ∀ x ∈ U, S.connection u x (u x) = 0)
    (horthogonal : ∀ x ∈ U, ∀ v w : TangentSpace I x,
      S.g x (S.connection u x v) w = S.g x (S.connection u x w) v)
    (e : (x : M) → Fin 3 → TangentSpace I x)
    (he : ∀ x ∈ U, (∀ i, S.g x (u x) (e x i) = 0) ∧
      ∀ i j, S.g x (e x i) (e x j) = if i = j then 1 else 0) :
    let P := fun (x : M) (v : TangentSpace I x) ↦ v + S.g x (u x) v • u x
    let h := fun (x : M) (v w : TangentSpace I x) ↦
      S.g x v w + S.g x (u x) v * S.g x (u x) w
    let θ := fun x : M ↦ LinearMap.trace ℝ (TangentSpace I x) (S.connection u x).toLinearMap
    let σ := fun (x : M) (v w : TangentSpace I x) ↦
      S.g x (S.connection u x (P x v)) (P x w) - θ x / 3 * h x v w
    let σSq := fun x : M ↦ ∑ i : Fin 3, ∑ j : Fin 3, σ x (e x i) (e x j) ^ 2
    let convergence := ∀ (x : M) (v : TangentSpace I x),
      S.IsTimelike x v → 0 ≤ S.ricci x v v
    (∀ x ∈ U,
      (∀ v w : TangentSpace I x, σ x v w = σ x w v) ∧
      (∑ i : Fin 3, σ x (e x i) (e x i)) = 0 ∧
      (∀ v : TangentSpace I x, S.g x (u x) v = 0 → v ≠ 0 → 0 < h x v v) ∧
      0 ≤ σSq x) ∧
    (∀ (γ : ℝ → M) (s : Set ℝ), IsOpen s → ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s →
      (∀ t ∈ s, γ t ∈ U) →
      (∀ t ∈ s, HasMFDerivAt 𝓘(ℝ, ℝ) I γ t
        (ContinuousLinearMap.toSpanSingleton ℝ (u (γ t)))) →
      (∀ t ∈ s, HasDerivAt (fun r ↦ θ (γ r))
        (-(θ (γ t) ^ 2) / 3 - σSq (γ t) - S.ricci (γ t) (u (γ t)) (u (γ t))) t) ∧
      (convergence ∨ (∀ t ∈ s, 0 ≤ S.ricci (γ t) (u (γ t)) (u (γ t))) →
        (∀ t ∈ s, deriv (fun r ↦ θ (γ r)) t ≤ -(θ (γ t) ^ 2) / 3) ∧
        ∀ a b : ℝ, Icc a b ⊆ s → θ (γ a) < 0 → b - a < 3 / |θ (γ a)|)) ∧
    (∀ x ∈ U, θ x < 0 → ∀ (a : ℝ) (c : ℝ → TangentBundle I M),
      c a = ⟨x, u x⟩ →
      ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E)) ∞ c (Icc a (a + 3 / |θ x|)) →
      S.IsGeodesicVelocityCurveOn c (Icc a (a + 3 / |θ x|)) →
      (∀ t ∈ Icc a (a + 3 / |θ x|),
        S.g (c t).proj (c t).snd (c t).snd = -1 ∧
        S.IsFutureTimelike (c t).proj (c t).snd) →
      (convergence ∨ (∀ t ∈ Icc a (a + 3 / |θ x|),
        0 ≤ S.ricci (c t).proj (c t).snd (c t).snd)) →
      ∃ t ∈ Ioc a (a + 3 / |θ x|),
        ∃ J J' : (r : ℝ) → TangentSpace I (c r).proj,
          timelikeJacobiFieldOn S c J J' (Icc a (a + 3 / |θ x|)) ∧
          J a ≠ 0 ∧ S.g (c a).proj (c a).snd (J a) = 0 ∧
          J' a = S.connection u (c a).proj (J a) ∧ J t = 0) ∧
    (∀ A : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x,
      (∀ (x : M) (v w : TangentSpace I x),
        S.ricci x v w = 8 * Real.pi *
          (S.g x (A x v) w - LinearMap.trace ℝ (TangentSpace I x) (A x).toLinearMap / 2 *
            S.g x v w)) →
      (convergence ↔ ∀ (x : M) (v : TangentSpace I x), S.IsTimelike x v →
        0 ≤ S.g x (A x v) v -
          LinearMap.trace ℝ (TangentSpace I x) (A x).toLinearMap / 2 * S.g x v v))

end WantedExt.Physics
