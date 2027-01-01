/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.AwarenessSISThreshold
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.LinearAlgebra.Matrix.Notation
public import MathlibExt.Analysis.ODE.LaSalle

/-!
# Viral load-dependent transmission in a two-phase SIR model

The closed moment equations use coordinates `(S, I₁, I₂, n₁, n₂)`. The second infected
population `I₂` does not feed back into the other four equations, but its momentum `n₂` does.
-/

namespace WantedExt.Biology.Epidemiology.ViralLoadSIR

open Filter Set Topology
open MathlibExt.Analysis.ODE (IsForwardInvariant)
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix (R0)
open WantedExt.Biology.Epidemiology.AwarenessSISThresholdWanted
  (LocallyAsymptoticallyStable LyapunovStable Unstable)

private abbrev State := Fin 5 → ℝ

private noncomputable def field (b μ a ν₁ ν₂ v₀ β : ℝ) (x : State) : State :=
  let incidence := β * x 0 * (x 3 + x 4)
  ![b - incidence - μ * x 0,
    incidence - (a * ν₁ + μ) * x 1,
    a * ν₁ * x 1 - (a * ν₂ + μ) * x 2,
    v₀ * incidence + a * ν₁ * (1 - ν₁) * x 1 - (a * ν₁ * (2 - ν₁) + μ) * x 3,
    a * ν₁ ^ 2 * x 1 + a * ν₁ * (1 - ν₁) * x 3 - (a * ν₂ * (2 - ν₂) + μ) * x 4]

/-- **Reproduction number and forward bifurcation of the viral load-dependent SIR model.**
In model (11), Della Marca, Loy and Tosin use positive birth, death, load update and
transmission rates `b, μ, a, β`, update fractions `ν₁, ν₂` in `(0,1)` and an entry load
`v₀` in `[0,1]`. In the increasing and decreasing phases, `nⱼ` is the density `Iⱼ` times
the mean load. Write `p = aν₁`, `q = p(1 - ν₁)`, `u = p + μ`, `c = p(2 - ν₁) + μ` and
`d = aν₂(2 - ν₂) + μ`. With incidence `L = β S (n₁ + n₂)`, their equations give the
derivatives of `S, I₁, I₂, n₁, n₂` as `b - L - μS`, `L - u I₁`, `p I₁ - (aν₂ + μ) I₂`,
`v₀ L + q I₁ - c n₁` and `p ν₁ I₁ + q n₁ - d n₂`, respectively.

Della Marca, Loy and Tosin state that the nonnegative region `0 < S + I₁ + I₂ ≤ b/μ`,
`nⱼ ≤ Iⱼ` is forward invariant, with forward solutions from each point. They give the
unique disease-free equilibrium `e = (b/μ, 0, 0, 0, 0)` and the reproduction number
`R = (β b/μ) (p (p (1 - ν₂)² + d) + v₀ u (q + d)) / (u c d)`.

In Theorem 1 the authors state that `e` is locally asymptotically stable for `R < 1`
and unstable for `R > 1`. Stability here is relative to the invariant region. In Theorem 2
they state that no endemic equilibrium (`I₁ + I₂ > 0`) exists for `R < 1`, whereas for
`R > 1` there is exactly one, with `S = b/(μ R)` and `I₁ = (b/u)(1 - 1/R)`.

The authors report a forward bifurcation at `R = 1` as `β` varies, with a locally stable
endemic branch just above threshold and centre-manifold coefficients `A < 0 < B`
(Theorem 3, (17)–(20)). Here the branch crosses `e` with tangent `w` pointing towards
positive `I₁`, and stability means Lyapunov stability. For the field `f` at the crossing,
`w` spans the Jacobian kernel. With a left null vector `v` normalised by `v · w = 1`,
the sign conditions read `A = v · D²ₓf[w,w] < 0` and `B = v · ∂β(Dₓf[w]) > 0`.

The source does not state the identity `R0 F V = R`; derived here, it identifies `R` with
the spectral radius of the next-generation matrix `F V⁻¹` on `(I₁, n₁, n₂)`, where `F` and
`V` are the new-infection and transition matrices at `e`.

Source: [R. Della Marca, N. Loy and A. Tosin, *An SIR model with viral load-dependent
transmission* (model (11), equations (13)–(20),
Theorems 1–3) (not read; unverified)][dellaMarcaLoyTosin2023]. -/
theorem_wanted reproductionNumber_threshold (b μ a ν₁ ν₂ v₀ β : ℝ)
    (hb : 0 < b) (hμ : 0 < μ) (ha : 0 < a) (hν₁ : ν₁ ∈ Ioo 0 1) (hν₂ : ν₂ ∈ Ioo 0 1)
    (hv₀ : v₀ ∈ Icc 0 1) (hβ : 0 < β) :
    let f := field b μ a ν₁ ν₂ v₀
    let D : Set State := {x | 0 ≤ x ∧ x 0 + x 1 + x 2 ∈ Ioc 0 (b / μ) ∧
      x 3 ≤ x 1 ∧ x 4 ≤ x 2}
    let e : State := ![b / μ, 0, 0, 0, 0]
    let endemic := fun (t : ℝ) (x : State) => x ∈ D ∧ f t x = 0 ∧ 0 < x 1 + x 2
    let p := a * ν₁
    let q := p * (1 - ν₁)
    let u := p + μ
    let c := p * (2 - ν₁) + μ
    let d := a * ν₂ * (2 - ν₂) + μ
    let h := β * b / μ
    let F := !![0, h, h; 0, v₀ * h, v₀ * h; 0, 0, 0]
    let V := !![u, 0, 0; -q, c, 0; -(p * ν₁), -q, d]
    let R := h * (p * (p * (1 - ν₂) ^ 2 + d) + v₀ * u * (q + d)) / (u * c * d)
    IsForwardInvariant (f β) D ∧
    (∀ x : State, (x ∈ D ∧ f β x = 0 ∧ x 1 + x 2 = 0) ↔ x = e) ∧
    R0 F V = R ∧
    (R < 1 → LocallyAsymptoticallyStable (f β) D e ∧ ¬∃ x, endemic β x) ∧
    (1 < R → Unstable (f β) D e ∧ ∃ x, endemic β x ∧ (∀ y, endemic β y → y = x) ∧
      x 0 = b / μ / R ∧ x 1 = b / u * (1 - 1 / R)) ∧
    (R = 1 →
      let J := fderiv ℝ (f β) e
      ∃ (E : ℝ → State) (w v : State), E β = e ∧ HasDerivAt E w β ∧ 0 < w 1 ∧
        (∀ᶠ t in 𝓝 β, f t (E t) = 0) ∧
        (∀ᶠ t in 𝓝[>] β, endemic t (E t) ∧ LyapunovStable (f t) D (E t)) ∧
        (∀ z, J z = 0 ↔ ∃ r : ℝ, z = r • w) ∧ (∀ z, v ⬝ᵥ J z = 0) ∧ v ⬝ᵥ w = 1 ∧
        v ⬝ᵥ fderiv ℝ (fun x => fderiv ℝ (f β) x w) e w < 0 ∧
        0 < v ⬝ᵥ deriv (fun t => fderiv ℝ (f t) e w) β)

end WantedExt.Biology.Epidemiology.ViralLoadSIR
