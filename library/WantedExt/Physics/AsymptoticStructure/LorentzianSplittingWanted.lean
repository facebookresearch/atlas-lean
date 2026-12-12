/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.Geometry.Manifold.Lorentzian.Causal
public import MathlibExt.Geometry.Manifold.Lorentzian.Curvature
public import MathlibExt.Geometry.Manifold.Lorentzian.Geodesic

/-! # The Lorentzian splitting theorem -/

open Set Filter Topology Bundle
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace WantedExt.Physics.AsymptoticStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

@[expose] public section

/-- The Lorentzian length of a causal curve `γ` on `[a, b]`:
`L(γ|[a,b]) = ∫_a^b √(-g(γ'(t), γ'(t))) dt`, with `γ'(t) = dγ_t(1)`; break points of a
piecewise smooth curve form a null set. -/
def asLorentzLength (S : Lorentzian.Spacetime I M) (γ : ℝ → M) (a b : ℝ) : ℝ :=
  ∫ t in a..b,
    √(-(S.g (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))))

/-- The Lorentzian distance (time separation)
`d(p, q) = sup {L(γ|[a,b]) | γ future-directed piecewise smooth timelike, γ a = p, γ b = q}`,
with value `0` when no such curve exists and possibly `∞`. -/
def asTimeSeparation (S : Lorentzian.Spacetime I M) (p q : M) : ℝ≥0∞ :=
  ⨆ (γ : ℝ → M) (a : ℝ) (b : ℝ)
    (_ : a < b ∧ γ a = p ∧ γ b = q ∧ S.IsFutureTimelikeCurve γ),
    ENNReal.ofReal (asLorentzLength S γ a b)

/-- The velocity curve `t ↦ (γ t, γ'(t))` of a curve `γ : ℝ → M` in the tangent bundle. -/
def asVelocityCurve (γ : ℝ → M) : ℝ → TangentBundle I M :=
  fun t => ⟨γ t, mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)⟩

end

/-- **Lorentzian splitting theorem.** Let `S` be a connected Hausdorff time-oriented spacetime
without boundary, of dimension `n ≥ 2`, satisfying the timelike convergence condition
`Ric(v, v) ≥ 0` for every timelike `v`.
Suppose `S` contains a complete timelike line: an inextendible future-directed timelike geodesic
`γ : ℝ → M` (affinely parametrized on all of `ℝ`) with `d(γ s, γ t) = L(γ|[s,t])` for all
`s < t` (`asTimeSeparation`, `asLorentzLength`); and suppose `S` is globally hyperbolic (it has a
Cauchy hypersurface) or timelike geodesically complete. Then `(M, g)` is isometric to a product
`(ℝ × Σ, -dt² + h)` with `(Σ, h)` a complete Riemannian manifold, `γ` reparametrized by a constant
factor corresponding to `t ↦ (t, x₀)`. The isometric splitting is stated intrinsically, in the
equivalent form: there are a smooth future unit timelike vector field `X = ∂_t` that is parallel
(`∇X = 0`) and a smooth time function `τ = t` with `dτ = -g(X, ·)`, such that every integral curve
of `X` is defined on all of `ℝ` (so the flow of `X` maps `ℝ × τ⁻¹(0)` bijectively and isometrically
onto `M`), `γ` reparametrized by a constant factor is an integral curve of `X`, and the slices are
complete: every vector `v` orthogonal to `X` is the initial velocity of a geodesic defined on all of
`ℝ` (the slices `τ⁻¹(c)` are totally geodesic, so by Hopf–Rinow this is completeness of `(Σ, h)`).

Sources: J.-H. Eschenburg, "The splitting theorem for space-times with strong energy condition",
J. Differential Geom. 27 (1988), 477–491; G. J. Galloway, "The Lorentzian splitting theorem
without the completeness assumption", J. Differential Geom. 29 (1989), 373–387;
R. P. A. C. Newman, "A proof of the splitting conjecture of S.-T. Yau", J. Differential Geom.
31 (1990), 163–184; J. K. Beem, P. E. Ehrlich, K. L. Easley, *Global Lorentzian Geometry*,
2nd ed. (1996), Chapter 14, §14.4. -/
public theorem_wanted lorentzian_splitting [I.Boundaryless] [T2Space M] [ConnectedSpace M]
    (S : Lorentzian.Spacetime I M) (hdim : 2 ≤ Module.finrank ℝ E)
    (hconv : ∀ (x : M) (v : TangentSpace I x), S.IsTimelike x v → 0 ≤ S.ricci x v v)
    (γ : ℝ → M) (hγgeod : S.IsGeodesicVelocityCurveOn (asVelocityCurve γ) univ)
    (hγtime : ∀ t : ℝ, S.IsFutureTimelike (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)))
    (hγinext : Lorentzian.IsInextendibleCurve γ)
    (hγline : ∀ s t : ℝ, s < t →
      asTimeSeparation S (γ s) (γ t) = ENNReal.ofReal (asLorentzLength S γ s t))
    (hglobal : (∃ C : Set M, S.IsCauchyHypersurface C) ∨
      ∀ (p : M) (v : TangentSpace I p), S.IsFutureTimelike p v →
        ∃ u : ℝ → TangentBundle I M, u 0 = ⟨p, v⟩ ∧ S.IsGeodesicVelocityCurveOn u univ) :
    ∃ (X : (x : M) → TangentSpace I x) (τ : M → ℝ),
      CMDiff ∞ (T% X) ∧ ContMDiff I 𝓘(ℝ, ℝ) ∞ τ ∧
      (∀ x : M, S.g x (X x) (X x) = -1 ∧ S.IsFutureTimelike x (X x)) ∧
      (∀ (x : M) (v : TangentSpace I x), S.connection X x v = 0) ∧
      (∀ (x : M) (v : TangentSpace I x), mfderiv I 𝓘(ℝ, ℝ) τ x v = -S.g x (X x) v) ∧
      (∀ x : M, ∃ c : ℝ → M, c 0 = x ∧ IsMIntegralCurve c X) ∧
      (∃ c : ℝ, 0 < c ∧ IsMIntegralCurve (fun t => γ (c * t)) X) ∧
      ∀ (x : M) (v : TangentSpace I x), S.g x (X x) v = 0 →
        ∃ u : ℝ → TangentBundle I M, u 0 = ⟨x, v⟩ ∧ S.IsGeodesicVelocityCurveOn u univ

end WantedExt.Physics.AsymptoticStructure
