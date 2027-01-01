/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.BlackHoles.Common
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! # Aretakis instability of the extremal Reissner–Nordström horizon

Coordinates `x = (v, r, θ, φ)` are ingoing Eddington–Finkelstein coordinates, regular across the
event horizon `r = M`.
-/

@[expose] public section

open Set Filter Topology Matrix Real
open scoped ContDiff
open KaluzaKlein (pd)

noncomputable section

namespace WantedExt.Physics.BlackHoles

/-- The extreme Reissner–Nordström metric of mass `M` (charge `|Q| = M`) in ingoing
Eddington–Finkelstein coordinates `x = (v, r, θ, φ)`:
`g = -D dv² + 2 dv dr + r² (dθ² + sin²θ dφ²)` with `D = (1 - M/r)²`. -/
def bhExtremeRNMetric (M : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-(1 - M / x 1) ^ 2, 1, 0, 0;
     1, 0, 0, 0;
     0, 0, x 1 ^ 2, 0;
     0, 0, 0, x 1 ^ 2 * sin (x 2) ^ 2]

/-- The round Laplacian on the sphere in the angular coordinates of `x = (v, r, θ, φ)`:
`Δ_{S²} f = (sin θ)⁻¹ ∂_θ (sin θ ∂_θ f) + (sin θ)⁻² ∂²_φ f`. -/
def bhSphereLaplacian (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  (sin (x 2))⁻¹ * pd 2 (fun y => sin (y 2) * pd 2 f y) x +
    (sin (x 2) ^ 2)⁻¹ * pd 3 (fun y => pd 3 f y) x

/-- A degree-`ℓ` spherical harmonic in the angular chart: a bounded `C^∞` function `Y(θ, φ)` on
`(0, π) × ℝ`, `2π`-periodic in `φ`, with
`(sin θ)⁻¹ ∂_θ(sin θ ∂_θ Y) + (sin θ)⁻² ∂²_φ Y = -ℓ(ℓ+1) Y`. -/
def bhIsSphericalHarmonic (ℓ : ℕ) (Y : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Y p.1 p.2) (Ioo 0 π ×ˢ univ) ∧
    (∃ C, ∀ θ ∈ Ioo 0 π, ∀ φ, |Y θ φ| ≤ C) ∧ (∀ θ φ, Y θ (φ + 2 * π) = Y θ φ) ∧
    ∀ θ ∈ Ioo 0 π, ∀ φ, (sin θ)⁻¹ * deriv (fun s => sin s * deriv (fun s' => Y s' φ) s) θ +
      (sin θ ^ 2)⁻¹ * deriv (fun t => deriv (fun t' => Y θ t') t) φ =
        -((ℓ : ℝ) * (ℓ + 1)) * Y θ φ

/-- `ψℓ` is the projection of `ψ` onto spherical harmonics of degree `ℓ`: on each sphere
`(v, r)` it is a degree-`ℓ` harmonic and `ψ - ψℓ` is `L²(S²)`-orthogonal to every degree-`ℓ`
harmonic. -/
def bhIsHarmonicProjection (ℓ : ℕ) (ψ ψℓ : (Fin 4 → ℝ) → ℝ) : Prop :=
  ∀ v r : ℝ, bhIsSphericalHarmonic ℓ (fun θ φ => ψℓ ![v, r, θ, φ]) ∧
    ∀ Y, bhIsSphericalHarmonic ℓ Y →
      ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
        (ψ ![v, r, θ, φ] - ψℓ ![v, r, θ, φ]) * Y θ φ * sin θ = 0

/-- The Aretakis setting: `ψ` is a `C^∞` solution of `□_g ψ = 0` for the extreme
Reissner–Nordström metric `g` (`bhExtremeRNMetric M`), `2π`-periodic in `φ`, on an open set
containing the future region `{v ≥ f(r), r ≥ r₁}` of the hypersurface `Σ₀ = {v = f(r)}`, with data
vanishing on `Σ₀` for large `r`, and `ψp ℓ` is its smooth projection onto degree-`ℓ` spherical
harmonics (`bhIsHarmonicProjection`). -/
def bhIsAretakisSolution (M : ℝ) (f : ℝ → ℝ) (r₁ : ℝ) (ψ : (Fin 4 → ℝ) → ℝ)
    (ψp : ℕ → (Fin 4 → ℝ) → ℝ) : Prop :=
  ∃ O : Set (Fin 4 → ℝ), IsOpen O ∧ {x | f (x 1) ≤ x 0 ∧ r₁ ≤ x 1} ⊆ O ∧
    ContDiffOn ℝ ∞ ψ O ∧ (∀ x : Fin 4 → ℝ, ψ (x + (2 * π) • Pi.single 3 1) = ψ x) ∧
    (∀ x ∈ O, x 2 ∈ Ioo 0 π → bhWaveOp (bhExtremeRNMetric M) ψ x = 0) ∧
    (∃ R, ∀ x : Fin 4 → ℝ, x 0 = f (x 1) → R ≤ x 1 → ψ x = 0 ∧ bhGrad ψ x = 0) ∧
    (∀ ℓ, bhIsHarmonicProjection ℓ ψ (ψp ℓ)) ∧ ∀ ℓ, ContDiffOn ℝ ∞ (ψp ℓ) O

/-- `Σ₀ = {v = f(r)}`, `r > r₁`, is an admissible initial hypersurface: `f` is smooth, `f(r) → ∞` as
`r → ∞`, it crosses the horizon (`0 < r₁ < M`), and it is spacelike, `g⁻¹(dv - df, dv - df) < 0`. -/
def bhIsAretakisSlice (M : ℝ) (f : ℝ → ℝ) (r₁ : ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ Tendsto f atTop atTop ∧ 0 < r₁ ∧ r₁ < M ∧
    ∀ x : Fin 4 → ℝ, x 0 = f (x 1) → r₁ < x 1 → x 2 ∈ Ioo 0 π →
      Matrix.toBilin' (bhExtremeRNMetric M x)⁻¹ (bhGrad (fun y => y 0 - f (y 1)) x)
        (bhGrad (fun y => y 0 - f (y 1)) x) < 0

/-- **Aretakis instability (Aretakis 2011).** Let `M > 0`, `g` the extreme Reissner–Nordström
metric in ingoing Eddington–Finkelstein coordinates (event horizon `𝓗⁺ = {r = M}`), and
`Σ₀ = {v = f(r)}` a spacelike hypersurface crossing `𝓗⁺` (`r₁ < M`) with `f(r) → ∞` as `r → ∞`, so
that no radiation enters its future from past null infinity and the data on `Σ₀` determine the
solution in the part `{r ≥ M}` of the future. Let `ψ` be a smooth solution of `□_g ψ = 0` on the
future region `{v ≥ f(r), r ≥ r₁}` of `Σ₀` with compactly supported data on `Σ₀`, and `ψℓ` its
projection onto degree-`ℓ` spherical harmonics. Then:
(i) `ψ` and its derivatives tangential to `𝓗⁺` (`∂_v`, `∂_θ`, `∂_φ`) tend to `0` along `𝓗⁺` as
`v → ∞`;
(ii) for each `ℓ` there are constants `β_{ℓ,i}`, depending only on `M` and `ℓ`, such that
`H_ℓ[ψ] = ∂_r^{ℓ+1} ψℓ + ∑_{i ≤ ℓ} β_{ℓ,i} ∂_r^i ψℓ` at `r = M` is independent of `v`; for `ℓ = 0`,
`H₀[ψ] = ∂_r ψ₀ + ψ₀ / M` at `r = M`;
(iii) if `H_ℓ[ψ] ≠ 0` (generic data), `∂_r^{ℓ+1} ψℓ` does not tend to `0` along `𝓗⁺` and
`|∂_r^k ψℓ| → ∞` along `𝓗⁺` for every `k ≥ ℓ + 2`.

Sources: S. Aretakis, Stability and instability of extreme Reissner–Nordström black hole
spacetimes for linear scalar perturbations I, Comm. Math. Phys. 307 (2011), 17–63; II, Ann.
Henri Poincaré 12 (2011), 1491–1538; S. Aretakis, Horizon instability of extremal black holes,
Adv. Theor. Math. Phys. 19 (2015), 507–530. -/
public theorem_wanted aretakis_extremal_horizon_instability (M : ℝ) (hM : 0 < M) :
    let hor : ℝ → ℝ → ℝ → Fin 4 → ℝ := fun v θ φ => ![v, M, θ, φ]
    let dr : (ℕ → (Fin 4 → ℝ) → ℝ) → ℕ → ℕ → ℝ → ℝ → ℝ → ℝ := fun ψp ℓ k v θ φ =>
      iteratedDeriv k (fun s => ψp ℓ ![v, s, θ, φ]) M
    (∀ f r₁ ψ ψp, bhIsAretakisSlice M f r₁ → bhIsAretakisSolution M f r₁ ψ ψp →
      ∀ θ ∈ Ioo 0 π, ∀ φ : ℝ,
      Tendsto (fun v => ψ (hor v θ φ)) atTop (𝓝 0) ∧
      (∀ k ∈ ({0, 2, 3} : Set (Fin 4)),
        Tendsto (fun v => pd k ψ (hor v θ φ)) atTop (𝓝 0)) ∧
      ∀ v ∈ Ici (f M), ∀ w ∈ Ici (f M),
        dr ψp 0 1 v θ φ + dr ψp 0 0 v θ φ / M = dr ψp 0 1 w θ φ + dr ψp 0 0 w θ φ / M) ∧
    ∀ ℓ : ℕ, ∃ β : ℕ → ℝ, ∀ f r₁ ψ ψp, bhIsAretakisSlice M f r₁ →
      bhIsAretakisSolution M f r₁ ψ ψp →
      ∀ θ ∈ Ioo 0 π, ∀ φ : ℝ,
      let Hℓ : ℝ → ℝ := fun v => dr ψp ℓ (ℓ + 1) v θ φ +
        ∑ i ∈ Finset.range (ℓ + 1), β i * dr ψp ℓ i v θ φ
      (∀ v ∈ Ici (f M), ∀ w ∈ Ici (f M), Hℓ v = Hℓ w) ∧
      (Hℓ (f M) ≠ 0 → ¬ Tendsto (fun v => dr ψp ℓ (ℓ + 1) v θ φ) atTop (𝓝 0) ∧
        ∀ k ≥ ℓ + 2, Tendsto (fun v => |dr ψp ℓ k v θ φ|) atTop atTop)

end WantedExt.Physics.BlackHoles
