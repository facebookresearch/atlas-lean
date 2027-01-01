/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.BlackHoles.Common
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # Dafermos–Luk C⁰-stability of the Kerr Cauchy horizon

Coordinates `x = (u, ỹ)` with `ỹ ∈ ℝ³` and advanced time `v = |ỹ|`: the spheres of the double
null foliation are `{u} × {|ỹ| = v}`, the event horizon is `𝓗⁺ = {u = u₀, v ≥ v₀}` and the
ingoing hypersurface is `𝓗̲_in = {v = v₀, u₀ ≤ u ≤ u₁}`. The reference Kerr metric `gK` in this
chart is required to be, on an open dense subset of `{u > u₀}`, a pullback of `kerrMetric M a`
(Boyer–Lindquist, interior `r₋ < r < r₊`) with `r → r₊` at `u = u₀`, and `u` and `v` are optical
functions for it.
-/

@[expose] public section

open Set Filter Topology Matrix Real
open scoped ContDiff

noncomputable section

namespace WantedExt.Physics.BlackHoles

/-- A metric `G` with continuous components on an open set `W ⊆ ℝ⁴` into which `g` on `D`
embeds isometrically as a proper subset: `Ψ : D → W` is a `C¹` injective map with `Ψ(D) ⊊ W` that
maps the interior of `D` onto an open set, `G` is continuous and Lorentzian on `W`, `W` is
connected, and `(DΨ)ᵀ G(Ψ) DΨ = g` on `D`. Its existence is `C⁰`-extendibility of `(D, g)`. -/
def bhIsContinuousExtension (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (D : Set (Fin 4 → ℝ))
    (W : Set (Fin 4 → ℝ)) (G : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (Ψ : (Fin 4 → ℝ) → Fin 4 → ℝ) : Prop :=
  IsOpen W ∧ IsConnected W ∧ (∀ i j, ContinuousOn (fun x => G x i j) W) ∧
    (∀ x ∈ W, bhIsLorentzianMatrix (G x)) ∧ (∀ i, ContDiffOn ℝ 1 (fun x => Ψ x i) D) ∧
    InjOn Ψ D ∧ IsOpen (Ψ '' interior D) ∧ Ψ '' D ⊆ W ∧ Ψ '' D ≠ W ∧
    ∀ x ∈ D, (bhJacobian Ψ x)ᵀ * G (Ψ x) * bhJacobian Ψ x = g x

/-- **Dafermos–Luk theorem (2025).** Fix subextremal rotating Kerr parameters `0 < |a| < M`, a
smooth Lorentzian reference Kerr metric `gK` in the double null chart and an integrable rate
`q > 1`. There are a derivative order `N`, a constant `C₁` and `ε₀ > 0` such that the following
holds for every `ε ∈ (0, ε₀)`: if `g₀` is a smooth vacuum metric on a neighbourhood `N₀` of
`𝓗⁺ ∪ 𝓗̲_in` for which `u` and `v` are optical, whose derivatives up to order `N` satisfy
`|∂^k (g₀ - gK)| ≤ ε v^{-q}` along `𝓗⁺` (convergence to the Kerr event horizon at the rate expected
from exterior stability) and `≤ ε` along `𝓗̲_in`, then the vacuum development of the characteristic
data exists on the whole region `D = {u₀ ≤ u ≤ u₁, v ≥ v₀}`, which is bounded in the future by the
Cauchy horizon `𝓒𝓗⁺ = {v = ∞}`: there is a smooth Ricci-flat `g` on `D`, agreeing with `g₀` near
`𝓗⁺ ∪ 𝓗̲_in` and `C⁰`-close to Kerr, `|g - gK| ≤ C₁ ε`, and `(D, g)` is `C⁰`-extendible across
`𝓒𝓗⁺`: it embeds isometrically as a proper subset of a Lorentzian manifold with continuous metric,
its interior as an open subset, and there are points of `D` with `v → ∞` whose images converge to a
point `p` of the extension outside the image (on the Cauchy horizon). Hence the `C⁰` formulation of
strong cosmic censorship fails for such perturbations.

Source: M. Dafermos and J. Luk, The interior of dynamical vacuum black holes I: The
`C⁰`-stability of the Kerr Cauchy horizon, Ann. of Math. 202 (2025), 309–630. -/
public theorem_wanted dafermos_luk_kerr_cauchy_horizon_c0_stability (M a : ℝ)
    (ha : 0 < |a|) (haM : |a| < M) (u₀ u₁ v₀ : ℝ) (hu : u₀ < u₁) (hv₀ : 1 ≤ v₀)
    (gK : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (hgK : ∃ Θ : (Fin 4 → ℝ) → Fin 4 → ℝ, ∃ E : Set (Fin 4 → ℝ), IsOpen E ∧
      E ⊆ {x | u₀ < x 0 ∧ v₀ / 2 < bhEuclidRadius ![x 1, x 2, x 3]} ∧
      {x | u₀ < x 0 ∧ v₀ / 2 < bhEuclidRadius ![x 1, x 2, x 3]} ⊆ closure E ∧
      (∀ i, ContDiffOn ℝ ∞ (fun x => Θ x i) E) ∧
      (∀ x ∈ E, M - √(M ^ 2 - a ^ 2) < Θ x 1 ∧ Θ x 1 < M + √(M ^ 2 - a ^ 2) ∧
        (bhJacobian Θ x)ᵀ * kerrMetric M a (Θ x) * bhJacobian Θ x = gK x) ∧
      ∀ x : Fin 4 → ℝ, x 0 = u₀ → v₀ / 2 < bhEuclidRadius ![x 1, x 2, x 3] →
        Tendsto (fun z => Θ z 1) (𝓝[E] x) (𝓝 (M + √(M ^ 2 - a ^ 2))))
    (hgKs : bhIsSmoothLorentzianOn gK {x | v₀ / 2 < bhEuclidRadius ![x 1, x 2, x 3]})
    (hgKopt : ∀ x : Fin 4 → ℝ, v₀ / 2 < bhEuclidRadius ![x 1, x 2, x 3] →
      Matrix.toBilin' (gK x)⁻¹ (Pi.single 0 1) (Pi.single 0 1) = 0 ∧
      Matrix.toBilin' (gK x)⁻¹ (bhGrad (fun z => bhEuclidRadius ![z 1, z 2, z 3]) x)
        (bhGrad (fun z => bhEuclidRadius ![z 1, z 2, z 3]) x) = 0)
    (q : ℝ) (hq : 1 < q) :
    let u : (Fin 4 → ℝ) → ℝ := fun x => x 0
    let v : (Fin 4 → ℝ) → ℝ := fun x => bhEuclidRadius ![x 1, x 2, x 3]
    let D : Set (Fin 4 → ℝ) := {x | u₀ ≤ u x ∧ u x ≤ u₁ ∧ v₀ ≤ v x}
    let Hp : Set (Fin 4 → ℝ) := {x | u x = u₀ ∧ v₀ ≤ v x}
    let Hin : Set (Fin 4 → ℝ) := {x | v x = v₀ ∧ u₀ ≤ u x ∧ u x ≤ u₁}
    ∃ (N : ℕ) (C₁ ε₀ : ℝ), 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀,
      ∀ (g₀ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (N₀ : Set (Fin 4 → ℝ)), IsOpen N₀ →
      Hp ∪ Hin ⊆ N₀ → bhIsSmoothLorentzianOn g₀ N₀ →
      (∀ x ∈ N₀, ∀ i j, KaluzaKlein.ricci g₀ x i j = 0) →
      (∀ x ∈ N₀, Matrix.toBilin' (g₀ x)⁻¹ (bhGrad u x) (bhGrad u x) = 0 ∧
        Matrix.toBilin' (g₀ x)⁻¹ (bhGrad v x) (bhGrad v x) = 0) →
      (∀ k ≤ N, ∀ i j, ∀ x ∈ Hp,
        ‖iteratedFDeriv ℝ k (fun z => g₀ z i j - gK z i j) x‖ ≤ ε * v x ^ (-q)) →
      (∀ k ≤ N, ∀ i j, ∀ x ∈ Hin,
        ‖iteratedFDeriv ℝ k (fun z => g₀ z i j - gK z i j) x‖ ≤ ε) →
      ∃ g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ,
        (∃ O, D ⊆ O ∧ bhIsSmoothLorentzianOn g O) ∧
        (∀ x ∈ D, ∀ i j, KaluzaKlein.ricci g x i j = 0) ∧
        (∃ O', IsOpen O' ∧ Hp ∪ Hin ⊆ O' ∧ ∀ x ∈ O' ∩ D, g x = g₀ x) ∧
        (∀ x ∈ D, ∀ i j, |g x i j - gK x i j| ≤ C₁ * ε) ∧
        ∃ (W : Set (Fin 4 → ℝ)) (G : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
          (Ψ : (Fin 4 → ℝ) → Fin 4 → ℝ), bhIsContinuousExtension g D W G Ψ ∧
          ∃ p ∈ W, p ∉ Ψ '' D ∧ ∃ z : ℕ → Fin 4 → ℝ, (∀ n, z n ∈ D) ∧
            Tendsto (fun n => v (z n)) atTop atTop ∧ Tendsto (fun n => Ψ (z n)) atTop (𝓝 p)

end WantedExt.Physics.BlackHoles
