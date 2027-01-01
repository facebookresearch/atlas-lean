/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.BlackHoles.Common

/-! # Christodoulou's weak cosmic censorship theorem in spherical symmetry

Spherically symmetric solutions of the Einstein–massless scalar field system are written in
double null coordinates `(u, v)` on a domain `Q ⊆ ℝ²` of the orbit space, with metric
`g = -Ω² du dv + r² dΩ²` (`bhSphericalMetric` with `h = -(Ω²/2)(du dv + dv du)`) and scalar
field `ϕ(u, v)`. The gauge is fixed by placing the initial future light cone `C₀` at `u = 0`
with vertex at the centre point `(0, 0)` and `r = v/2` along `C₀`, and by `u = v` along the
centre `Γ = {r = 0}`. Initial data are `α₀(s) = ∂_s (s ϕ)` along `C₀` as a function of the area
radius `s`.
-/

@[expose] public section

open Set Filter Topology Matrix Real
open scoped ContDiff
open KaluzaKlein (pd)

noncomputable section

namespace WantedExt.Physics.BlackHoles

/-- The orbit metric `h = -(Ω²/2)(du dv + dv du)` of the double null form `-Ω² du dv`. -/
def bhDoubleNullOrbitMetric (Ω : (Fin 2 → ℝ) → ℝ) (y : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -(Ω y ^ 2 / 2); -(Ω y ^ 2 / 2), 0]

/-- The lift `x ↦ f(x₀, x₁)` of a function on the orbit space to spacetime. -/
def bhOrbitLift (f : (Fin 2 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  f ![x 0, x 1]

/-- `(Q, Ω, r, ϕ)` is a smooth future development of the data `α₀`: `Q ⊆ {0 ≤ u ≤ v}` is
relatively open, contains the data cone `C₀ = {u = 0, v ≥ 0}` and the vertex, and contains with each
point `(u, v)` its causal past `{0 ≤ u' ≤ u, u' ≤ v' ≤ v}` down to the cone, so that no part of `Q`
is cut off from the data. `Ω > 0` and `r` are smooth with `r > 0` off the centre `{u = v}`, `r = 0`
on the centre, the Einstein–scalar equations `G = 8π (dϕ ⊗ dϕ - ½ g |dϕ|²_g)` and `□_g ϕ = 0` hold
for `g = bhSphericalMetric (bhDoubleNullOrbitMetric Ω) r` on the interior (`θ ∈ (0, π)`), the gauge
is `r(0, v) = v/2`, and the data are `∂_s(s ϕ)|_{C₀} = α₀(s)` at `s = r(0, v)`. -/
def bhIsScalarDevelopment (α₀ : ℝ → ℝ) (Q : Set (Fin 2 → ℝ)) (Ω r ϕ : (Fin 2 → ℝ) → ℝ) :
    Prop :=
  let g := bhSphericalMetric (bhDoubleNullOrbitMetric Ω) r
  Q ⊆ {y | 0 ≤ y 0 ∧ y 0 ≤ y 1} ∧ (∃ O, IsOpen O ∧ Q = O ∩ {y | 0 ≤ y 0 ∧ y 0 ≤ y 1}) ∧
  {y | y 0 = 0 ∧ 0 ≤ y 1} ⊆ Q ∧
  (∀ y ∈ Q, ∀ z : Fin 2 → ℝ, 0 ≤ z 0 → z 0 ≤ y 0 → z 0 ≤ z 1 → z 1 ≤ y 1 → z ∈ Q) ∧
  (∃ O, IsOpen O ∧ Q ⊆ O ∧ ContDiffOn ℝ ∞ Ω O ∧ ContDiffOn ℝ ∞ r O ∧ ContDiffOn ℝ ∞ ϕ O) ∧
  (∀ y ∈ Q, 0 < Ω y) ∧ (∀ y ∈ Q, y 0 < y 1 → 0 < r y) ∧ (∀ y ∈ Q, y 0 = y 1 → r y = 0) ∧
  (∀ v, 0 ≤ v → r ![0, v] = v / 2) ∧
  (∀ v, 0 < v → deriv (fun w => r ![0, w] * ϕ ![0, w]) v / deriv (fun w => r ![0, w]) v =
    α₀ (r ![0, v])) ∧
  ∀ x : Fin 4 → ℝ, ![x 0, x 1] ∈ Q → x 0 < x 1 → x 2 ∈ Ioo 0 π →
    (∀ i j, bhCoordEinstein g x i j = 8 * π * (pd i (bhOrbitLift ϕ) x *
      pd j (bhOrbitLift ϕ) x - (1 / 2) * g x i j *
        Matrix.toBilin' (g x)⁻¹ (bhGrad (bhOrbitLift ϕ) x) (bhGrad (bhOrbitLift ϕ) x))) ∧
    bhWaveOp g (bhOrbitLift ϕ) x = 0

/-- `(Q, Ω, r, ϕ)` is the maximal future development of `α₀`: a development containing every
other development `(Q', Ω', r', ϕ')` of `α₀` in this gauge, which agrees with it on `Q'`. -/
def bhIsMaximalScalarDevelopment (α₀ : ℝ → ℝ) (Q : Set (Fin 2 → ℝ))
    (Ω r ϕ : (Fin 2 → ℝ) → ℝ) : Prop :=
  bhIsScalarDevelopment α₀ Q Ω r ϕ ∧ ∀ Q' Ω' r' ϕ', bhIsScalarDevelopment α₀ Q' Ω' r' ϕ' →
    Q' ⊆ Q ∧ ∀ y ∈ Q', Ω' y = Ω y ∧ r' y = r y ∧ ϕ' y = ϕ y

/-- The maximal development of `α₀` is globally complete in Christodoulou's sense: its orbit-space
domain `Q` is the entire wedge `{0 ≤ u ≤ v}` (no singularity cuts off the centre `u = v` or future
null infinity; the data disperse). -/
def bhScalarDevelopmentComplete (α₀ : ℝ → ℝ) : Prop :=
  ∃ Q Ω r ϕ, bhIsMaximalScalarDevelopment α₀ Q Ω r ϕ ∧ Q = {y | 0 ≤ y 0 ∧ y 0 ≤ y 1}

/-- The maximal development of `α₀` contains a closed trapped surface: a sphere `(u, v)` with
`∂_u r < 0` and `∂_v r < 0`. -/
def bhScalarDevelopmentTrapped (α₀ : ℝ → ℝ) : Prop :=
  ∃ Q Ω r ϕ, bhIsMaximalScalarDevelopment α₀ Q Ω r ϕ ∧
    ∃ y ∈ Q, pd 0 r y < 0 ∧ pd 1 r y < 0

/-- **Christodoulou's instability of naked singularities (Christodoulou 1999).** Let `𝒜` be the
space of smooth data `α₀` on `[0, ∞)` with finite total variation (here: `C^∞` functions with
`∫_0^∞ |α₀'| < ∞` and `α₀` bounded), let `𝒮 ⊆ 𝒜` be the data whose maximal future development
is not complete, and `𝓔 ⊆ 𝒮` the exceptional data whose development contains no closed trapped
surface; every datum whose development has a naked singularity lies in `𝓔`, and data with a
trapped surface have complete future null infinity and terminate at a spacelike singular
boundary. Then for every `α₀ ∈ 𝓔` there is `f ∈ 𝒜` such that `α₀ + c f ∈ 𝒮 \ 𝓔` for every
real `c ≠ 0`, and two such lines meet only if they coincide: `α₁ + c₁ f₁ = α₂ + c₂ f₂` with
`α₁, α₂ ∈ 𝓔` forces `α₁ = α₂`, `f₁ = f₂` and `c₁ = c₂`. Hence `𝓔` has positive codimension
and weak cosmic censorship holds for generic data in this model. Christodoulou proves this in the
larger class of data of bounded variation, where `f` need not be smooth. The statement here, with
smooth `f` for smooth `α₀`, is a variant of his theorem and not a special case of it. A statement of
the theorem itself needs a definition of the maximal development for data of bounded variation,
which this module leaves open.

Sources: D. Christodoulou, The instability of naked singularities in the gravitational collapse
of a scalar field, Ann. of Math. (2) 149 (1999), 183–217; D. Christodoulou, Examples of naked
singularity formation in the gravitational collapse of a scalar field, Ann. of Math. (2) 140
(1994), 607–653. -/
public theorem_wanted christodoulou_weak_cosmic_censorship_spherical :
    let 𝒜 : Set (ℝ → ℝ) := {α | ContDiffOn ℝ ∞ α (Ici 0) ∧ (∃ C, ∀ s ≥ 0, |α s| ≤ C) ∧
      MeasureTheory.IntegrableOn (fun s => |deriv α s|) (Ici 0)}
    let 𝒮 : Set (ℝ → ℝ) := {α ∈ 𝒜 | ¬ bhScalarDevelopmentComplete α}
    let 𝓔 : Set (ℝ → ℝ) := {α ∈ 𝒮 | ¬ bhScalarDevelopmentTrapped α}
    ∃ F : (ℝ → ℝ) → (ℝ → ℝ), (∀ α ∈ 𝓔, F α ∈ 𝒜 ∧ ∀ c : ℝ, c ≠ 0 → α + c • F α ∈ 𝒮 \ 𝓔) ∧
      ∀ α₁ ∈ 𝓔, ∀ α₂ ∈ 𝓔, ∀ c₁ c₂ : ℝ, α₁ + c₁ • F α₁ = α₂ + c₂ • F α₂ →
        α₁ = α₂ ∧ F α₁ = F α₂ ∧ c₁ = c₂

end WantedExt.Physics.BlackHoles
