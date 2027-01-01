/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Topology.Defs.Induced
public import MathlibExt.Geometry.Manifold.Lorentzian.Geodesic

/-! # The Kovner–Perlick relativistic Fermat principle -/

open Set Filter Topology Bundle
open scoped Manifold ContDiff

noncomputable section

namespace WantedExt.Physics.GravitationalLensing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

@[expose] public section

/-- A smooth past-directed lightlike curve `λ : [0, 1] → M`: `λ` is `C^∞` on `[0, 1]` and at
every `t ∈ [0, 1]` its velocity `v = λ'(t)` (one-sided at the endpoints) satisfies `v ≠ 0`,
`g(v, v) = 0` and `g(v, T) > 0` for the time orientation `T`. -/
def glIsPastLightlikeCurve (S : Lorentzian.Spacetime I M) (c : ℝ → M) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℝ) I ∞ c (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
    mfderivWithin 𝓘(ℝ, ℝ) I c (Icc 0 1) t (1 : ℝ) ≠ 0 ∧
    S.g (c t) (mfderivWithin 𝓘(ℝ, ℝ) I c (Icc 0 1) t (1 : ℝ))
      (mfderivWithin 𝓘(ℝ, ℝ) I c (Icc 0 1) t (1 : ℝ)) = 0 ∧
    0 < S.g (c t) (mfderivWithin 𝓘(ℝ, ℝ) I c (Icc 0 1) t (1 : ℝ)) (S.timeOrientation (c t))

/-- The space `𝓛_{p,γ}`: past-directed lightlike curves `λ : [0, 1] → M` from the observation
event `λ(0) = p` to the source worldline, `λ(1) ∈ γ(ℝ)`. -/
def glIsObserverSourceCurve (S : Lorentzian.Spacetime I M) (p : M) (γ : ℝ → M) (c : ℝ → M) :
    Prop :=
  glIsPastLightlikeCurve S c ∧ c 0 = p ∧ c 1 ∈ range γ

/-- The source-time functional `T(λ)`, defined by `λ(1) = γ(T(λ))`: the parameter of the
worldline `γ` at the endpoint (for injective `γ`, `Function.invFun γ` inverts `γ` on its
range). -/
def glSourceTime (γ : ℝ → M) (c : ℝ → M) : ℝ :=
  Function.invFun γ (c 1)

end

/-- **Kovner–Perlick relativistic Fermat principle.** Let `S` be a time-oriented spacetime of
dimension `n ≥ 3` without boundary, `p ∈ M` an observation event and `γ : ℝ → M` a smooth
embedded future-directed timelike curve (the source worldline, parametrized by `τ`) not passing
through `p`. Let `𝓛_{p,γ}` be the set of smooth past-directed lightlike curves `λ : [0, 1] → M` with
`λ(0) = p` and `λ(1) ∈ γ(ℝ)` (`glIsObserverSourceCurve`), and `T(λ)` the source time,
`λ(1) = γ(T(λ))` (`glSourceTime`). A curve `λ ∈ 𝓛_{p,γ}` is a critical point of `T` when
`d/ds|_{s=0} T(λ_s) = 0` for every smooth one-parameter family `(λ_s)_{|s| < ε}` in `𝓛_{p,γ}`
(smooth in `(s, t)` on `(-ε, ε) × [0, 1]`) with `λ₀ = λ`. Then `λ` is a critical point of `T` if
and only if `λ` is, up to reparametrization, a lightlike geodesic: for some `b > 0` and some
smooth increasing diffeomorphism `h : [0, b] → [0, 1]`, `λ ∘ h` is an affinely parametrized
geodesic on `[0, b]` (`Lorentzian.Spacetime.IsGeodesicVelocityCurveOn`).

Sources: I. Kovner, "Fermat principle in arbitrary gravitational fields", Astrophys. J. 351
(1990), 114–120, doi:10.1086/168450; V. Perlick, "On Fermat's principle in general relativity.
I. The general case", Class. Quantum Grav. 7 (1990), 1319–1331; V. Perlick, "Gravitational
lensing from a spacetime perspective", Living Rev. Relativ. 7 (2004), 9,
doi:10.12942/lrr-2004-9, §2.9. -/
public theorem_wanted kovnerPerlick_fermatPrinciple [I.Boundaryless]
    (S : Lorentzian.Spacetime I M)
    (hdim : 3 ≤ Module.finrank ℝ E) (p : M) (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hγemb : Topology.IsEmbedding γ)
    (hγtime : ∀ τ : ℝ, S.IsFutureTimelike (γ τ) (mfderiv 𝓘(ℝ, ℝ) I γ τ (1 : ℝ)))
    (hp : p ∉ range γ) (c : ℝ → M) (hc : glIsObserverSourceCurve S p γ c) :
    (∀ (Λ : ℝ → ℝ → M) (ε : ℝ), 0 < ε →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (fun st : ℝ × ℝ => Λ st.1 st.2) (Ioo (-ε) ε ×ˢ Icc 0 1) →
      (∀ s ∈ Ioo (-ε) ε, glIsObserverSourceCurve S p γ (Λ s)) → EqOn (Λ 0) c (Icc 0 1) →
      HasDerivAt (fun s => glSourceTime γ (Λ s)) 0 0) ↔
    ∃ (b : ℝ) (h : ℝ → ℝ), 0 < b ∧ ContDiffOn ℝ ∞ h (Icc 0 b) ∧ h 0 = 0 ∧ h b = 1 ∧
      (∀ s ∈ Icc 0 b, 0 < derivWithin h (Icc 0 b) s) ∧
      S.IsGeodesicVelocityCurveOn
        (fun s => (⟨c (h s),
          mfderivWithin 𝓘(ℝ, ℝ) I (c ∘ h) (Icc 0 b) s (1 : ℝ)⟩ : TangentBundle I M))
        (Icc 0 b)

end WantedExt.Physics.GravitationalLensing
