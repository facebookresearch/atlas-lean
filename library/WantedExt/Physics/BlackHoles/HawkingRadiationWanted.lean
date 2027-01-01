/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.BlackHoles.Common
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Hawking radiation from gravitational collapse

The collapse spacetime is spherically symmetric, `g = h_{ab} dyᵃ dyᵇ + r² dΩ²` on an orbit space
`V ⊆ ℝ²`, and the region outside the star is identified with the Schwarzschild region
`{(t, r) : r > R_s(t)}` by a chart `ι`. A field mode `Φ = ϕ(y) Y_{ℓm}(θ, φ)` solves `□_g Φ = 0`
iff `□_h ϕ + (2/r) h^{ab} ∂ₐr ∂ᵦϕ - ℓ(ℓ+1) ϕ / r² = 0`. Radiation fields are
`ψ₊(u) = lim r ϕ` along `t - r_* = u` and `ψ₋(v) = lim r ϕ` along `t + r_* = v` as `r → ∞`,
with the Schwarzschild tortoise coordinate `r_* = r + 2M log(r/(2M) - 1)`. The quantum state is
the static (in-)vacuum, whose one-particle structure is positive frequency in `v` at `𝓘⁻`; the
expected number of quanta in an outgoing mode is the Klein–Gordon norm of the negative-frequency
part at `𝓘⁻` of that mode propagated backwards.
-/

@[expose] public section

open Set Filter Topology Matrix Real MeasureTheory
open scoped ContDiff

noncomputable section

namespace WantedExt.Physics.BlackHoles

/-- The Schwarzschild tortoise coordinate `r_* = r + 2M log(r/(2M) - 1)` for `r > 2M`. -/
def bhSchwarzschildTortoise (M r : ℝ) : ℝ :=
  r + 2 * M * Real.log (r / (2 * M) - 1)

/-- The Regge–Wheeler potential of a massless scalar mode,
`V_ℓ(r) = (1 - 2M/r)(ℓ(ℓ+1)/r² + 2M/r³)`. -/
def bhReggeWheelerPotential (M : ℝ) (ℓ : ℕ) (r : ℝ) : ℝ :=
  (1 - 2 * M / r) * ((ℓ : ℝ) * (ℓ + 1) / r ^ 2 + 2 * M / r ^ 3)

/-- `Γ` is the greybody factor (transmission probability) at frequency `ω > 0`: there is a
solution `ψ(r_*)` of `-ψ'' + V_ℓ ψ = ω² ψ` on `ℝ` (with `V_ℓ` evaluated at the `r > 2M` with
tortoise coordinate `r_*`) and `R, T ∈ ℂ` with `ψ - (e^{-iωr_*} + R e^{iωr_*}) → 0` as
`r_* → ∞`, `ψ - T e^{-iωr_*} → 0` as `r_* → -∞`, and `Γ = |T|²`. -/
def bhIsGreybodyFactor (M : ℝ) (ℓ : ℕ) (freq Γ : ℝ) : Prop :=
  ∃ (ψ : ℝ → ℂ) (Rc T : ℂ) (rr : ℝ → ℝ),
    (∀ s, 2 * M < rr s ∧ bhSchwarzschildTortoise M (rr s) = s) ∧
    (∀ s, HasDerivAt (deriv ψ)
      (((bhReggeWheelerPotential M ℓ (rr s) - freq ^ 2 : ℝ) : ℂ) * ψ s) s) ∧
    ContDiff ℝ 2 ψ ∧
    Tendsto (fun s => ψ s - (Complex.exp (-Complex.I * freq * s) +
      Rc * Complex.exp (Complex.I * freq * s))) atTop (𝓝 0) ∧
    Tendsto (fun s => ψ s - T * Complex.exp (-Complex.I * freq * s)) atBot (𝓝 0) ∧
    Γ = Complex.normSq T

/-- The reduced wave operator of a mode `Φ = ϕ Y_{ℓm}` on the warped metric with orbit metric
`h` and area radius `r`: `□_h ϕ + (2/r) h^{ab} ∂ₐr ∂ᵦϕ - ℓ(ℓ+1) ϕ / r²`, applied to the real
and imaginary parts of a complex `ϕ`. -/
def bhReducedWaveOp (h : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (r : (Fin 2 → ℝ) → ℝ)
    (ℓ : ℕ) (ϕ : (Fin 2 → ℝ) → ℂ) (y : Fin 2 → ℝ) : ℂ :=
  let op : ((Fin 2 → ℝ) → ℝ) → ℝ := fun f => bhWaveOp h f y +
    2 / r y * Matrix.toBilin' (h y)⁻¹ (bhGrad r y) (bhGrad f y) - (ℓ : ℝ) * (ℓ + 1) * f y / r y ^ 2
  ⟨op (fun z => (ϕ z).re), op (fun z => (ϕ z).im)⟩

/-- `ϕ` is a weak solution of the reduced wave equation on `V`: `∫_V ϕ (L f) r² √(-det h) dy = 0`
for every smooth `f` with compact support in `V`, where `L` is `bhReducedWaveOp h r ℓ`, which is
symmetric for the measure `r² √(-det h) dy`. -/
def bhIsWeakMode (V : Set (Fin 2 → ℝ)) (h : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (r : (Fin 2 → ℝ) → ℝ) (ℓ : ℕ) (ϕ : (Fin 2 → ℝ) → ℂ) : Prop :=
  ∀ f : (Fin 2 → ℝ) → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ V →
    ∫ y in V, ϕ y * bhReducedWaveOp h r ℓ f y * ((r y ^ 2 * √(-(h y).det) : ℝ) : ℂ) = 0

/-- The polar map `(y, θ, φ) ↦ (χ₀(y), χ₁(y) ω(θ, φ))` of a chart `χ = (χ₀, χ₁)` of the orbit space,
with `ω(θ, φ)` the unit vector of the angles. -/
def bhPolarMap (χ : (Fin 2 → ℝ) → Fin 2 → ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![χ ![x 0, x 1] 0, χ ![x 0, x 1] 1 * (sin (x 2) * cos (x 3)),
    χ ![x 0, x 1] 1 * (sin (x 2) * sin (x 3)), χ ![x 0, x 1] 1 * cos (x 2)]

/-- `(𝓤, G)` is the spherically symmetric spacetime with orbit metric `h` and area radius `r` on
`V`, completed at the poles and at the centre by the chart `χ = (χ₀, χ₁)` of `V`: `G` is a smooth
Lorentzian metric on the connected open set `𝓤 ⊆ ℝ⁴`, which contains points of the centre
`{ρ = 0}`; `χ` is smooth and injective with `χ₁ > 0`, and its polar map covers `𝓤` off the centre
and pulls `G` back to `h + r² (dθ² + sin²θ dφ²)`. -/
def bhIsSphericalCompletion (V : Set (Fin 2 → ℝ)) (h : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (r : (Fin 2 → ℝ) → ℝ) (χ : (Fin 2 → ℝ) → Fin 2 → ℝ) (𝓤 : Set (Fin 4 → ℝ))
    (G : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  bhIsSmoothLorentzianOn G 𝓤 ∧ IsConnected 𝓤 ∧ (∃ z ∈ 𝓤, bhSpatialRadius z = 0) ∧
    (∀ a, ContDiffOn ℝ ∞ (fun y => χ y a) V) ∧ InjOn χ V ∧ (∀ y ∈ V, 0 < χ y 1) ∧
    bhPolarMap χ '' {x | ![x 0, x 1] ∈ V} = {z ∈ 𝓤 | bhSpatialRadius z ≠ 0} ∧
      ∀ x : Fin 4 → ℝ, ![x 0, x 1] ∈ V → (bhJacobian (bhPolarMap χ) x)ᵀ * G (bhPolarMap χ x) *
        bhJacobian (bhPolarMap χ) x = bhSphericalMetric h r x

/-- The spacetime `(𝓤, G)` is static to the past of `S`, and this past contains the exterior before
the time `t₀`: `G` has a smooth timelike Killing field `K` on `I⁻(S; 𝓤)`, and for `t < t₀` and
`s > R_s(t)` the point `Q(t, s, θ, φ)` of the exterior lies in `I⁻(S; 𝓤)` with `K = ∂_t Q` there. -/
def bhIsStaticBefore (G : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (τ : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (𝓤 S : Set (Fin 4 → ℝ)) (Q : (Fin 4 → ℝ) → Fin 4 → ℝ) (Rs : ℝ → ℝ) (t₀ : ℝ) : Prop :=
  ∃ K : (Fin 4 → ℝ) → Fin 4 → ℝ, (∀ i, ContDiffOn ℝ ∞ (fun x => K x i) (bhChronoPast G τ 𝓤 S)) ∧
    bhIsKillingFieldOn G K (bhChronoPast G τ 𝓤 S) ∧
    (∀ x ∈ bhChronoPast G τ 𝓤 S, Matrix.toBilin' (G x) (K x) (K x) < 0) ∧
    ∀ x : Fin 4 → ℝ, x 0 < t₀ → Rs (x 0) < x 1 → Q x ∈ bhChronoPast G τ 𝓤 S ∧
      K (Q x) = bhJacobian Q x *ᵥ Pi.single 0 1

/-- The Fourier coefficient `F̃(ω) = (2π)⁻¹ ∫ F(v) e^{iωv} dv` of an integrable radiation field. -/
def bhRadiationFourier (F : ℝ → ℂ) (freq : ℝ) : ℂ :=
  (2 * π)⁻¹ * ∫ v, F v * Complex.exp (Complex.I * freq * v)

/-- The black hole region of an orbit space `V` with orbit metric `h`, time orientation `τ` and
exterior `E ⊆ V`: the points of `V` from which no future directed causal curve in `V` reaches `E`.
From the exterior `{r > R_s(t)}` of a star that does not expand every outgoing light ray reaches
`𝓘⁺`, so there these are the points that send no signal to `𝓘⁺`. -/
def bhOrbitBlackHole (h : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (τ : (Fin 2 → ℝ) → Fin 2 → ℝ) (V E : Set (Fin 2 → ℝ)) : Set (Fin 2 → ℝ) :=
  V \ bhCausalPast h τ V E

/-- **Hawking radiation (Hawking 1975; Fredenhagen–Haag 1990).** Let `M > 0` and let the
spherically symmetric collapse spacetime have symmetric orbit metric `h`, area radius `r` on `V`,
and a globally hyperbolic completion at the poles and at the centre (`bhIsSphericalCompletion`),
which is connected and contains the centre, so that the star has no second far end. The exterior of
the star is identified by `ι` with the Schwarzschild region `{r > R_s(t)}`, where the stellar radius
`R_s` is constant for `t ≤ t₀`, decreases to `2M`, and the star crosses `r = 2M` at advanced time
`v_H`. The inside of the star is static before `t₀` too: the completed spacetime has a Cauchy
surface whose past contains the exterior before `t₀`, and a timelike Killing field on this past that
is `∂_t` outside the star (`bhIsStaticBefore`). The time orientation is such that `t` increases to
the future, and the spacetime contains its horizon: for `v > v_H` the points of the exterior with
advanced time `v` converge to a point of `V` as `r → 2M`. The horizon surface gravity is
`κ = 1/(4M)`. The black hole region `𝓑 ⊆ V` consists of the points from which no future directed
causal curve reaches the exterior (`bhOrbitBlackHole`). Fix `ℓ`, a smooth profile `ŵ` supported in a
compact subset of `(0, ∞)` normalized by `4π ∫ ω |ŵ(ω)|² dω = 1`, and the outgoing
positive-frequency packet `P_{u₀}(u) = ∫ ŵ(ω) e^{-iω(u - u₀)} dω` at `𝓘⁺`. For each `u₀` let
`ϕ_{u₀}` be a continuous weak solution of the mode equation on `V` (`bhIsWeakMode`) that vanishes on
`𝓑`, with `r ϕ_{u₀} → 0` at the centre of the completed spacetime, so that there is no source at the
centre, and with radiation field `P_{u₀}` at `𝓘⁺` and `F_{u₀}` at `𝓘⁻`; let
`F̃(ω) = (2π)⁻¹ ∫ F(v) e^{iωv} dv`. The fields `F_{u₀}` are integrable, and the expected number of
quanta of the static in-vacuum in the packet is `N(u₀) = 4π ∫_0^∞ ω |F̃_{u₀}(-ω)|² dω`, assumed
finite. Then `N(u₀) → 4π ∫ ω |ŵ(ω)|² Γ_ℓ(ω) / (e^{2πω/κ} - 1) dω` as `u₀ → ∞`, with `Γ_ℓ` the
greybody factor of the Regge–Wheeler barrier: in the narrow-band limit a thermal flux at
`T_H = κ/(2π) = 1/(8πM)` filtered by `Γ_ℓ`, independent of the details of the collapse. The
state-independence for general Hadamard states (Fredenhagen–Haag) is not part of this module.

Because the field vanishes on all of `𝓑`, nothing crosses the part of the horizon inside the star
either; otherwise a solution that leaves through that part could be added to `ϕ_{u₀}` and would
change `N(u₀)`. The solution is weak because the field is not differentiable at the horizon or along
the light ray that the horizon continues backwards through the centre: near the horizon `r ϕ_{u₀}`
behaves like a function of `u` with frequencies in the support of `ŵ`, and such a function does not
decay like `e^{-κu}`, as a smooth field that vanishes at the horizon would.

Sources: S. W. Hawking, Particle creation by black holes, Comm. Math. Phys. 43 (1975),
199–220; K. Fredenhagen and R. Haag, On the derivation of Hawking radiation associated with the
formation of a black hole, Comm. Math. Phys. 127 (1990), 273–284. -/
public theorem_wanted hawking_radiation_collapse (M : ℝ) (hM : 0 < M)
    (V : Set (Fin 2 → ℝ)) (hV : IsOpen V) (h : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (r : (Fin 2 → ℝ) → ℝ) (hh : ∀ a b, ContDiffOn ℝ ∞ (fun y => h y a b) V)
    (hsymm : ∀ y ∈ V, (h y)ᵀ = h y)
    (hdet : ∀ y ∈ V, (h y).det < 0) (hr : ContDiffOn ℝ ∞ r V) (hrpos : ∀ y ∈ V, 0 < r y)
    (Rs : ℝ → ℝ) (t₀ vH : ℝ) (hRs : ContDiff ℝ ∞ Rs) (hRs2 : ∀ t, 2 * M < Rs t)
    (hstatic : ∀ t ≤ t₀, Rs t = Rs t₀) (hRsmono : Antitone Rs)
    (hRslim : Tendsto Rs atTop (𝓝 (2 * M)))
    (hvH : Tendsto (fun t => t + bhSchwarzschildTortoise M (Rs t)) atTop (𝓝 vH))
    (ι : (Fin 2 → ℝ) → Fin 2 → ℝ) (hιs : ∀ i, ContDiffOn ℝ ∞ (fun z => ι z i) {z | Rs (z 0) < z 1})
    (hιinj : InjOn ι {z | Rs (z 0) < z 1}) (hιV : ∀ z, Rs (z 0) < z 1 → ι z ∈ V)
    (hιr : ∀ z, Rs (z 0) < z 1 → r (ι z) = z 1)
    (hιh : ∀ z, Rs (z 0) < z 1 → (bhJacobian ι z)ᵀ * h (ι z) * bhJacobian ι z =
      !![-(1 - 2 * M / z 1), 0; 0, (1 - 2 * M / z 1)⁻¹])
    (τ : (Fin 2 → ℝ) → Fin 2 → ℝ) (hτs : ∀ i, ContDiffOn ℝ ∞ (fun y => τ y i) V)
    (hτ : ∀ y ∈ V, Matrix.toBilin' (h y) (τ y) (τ y) < 0)
    (hιτ : ∀ z, Rs (z 0) < z 1 →
      Matrix.toBilin' (h (ι z)) (bhJacobian ι z *ᵥ Pi.single 0 1) (τ (ι z)) < 0)
    (hhorV : ∀ v > vH, ∃ p ∈ V, Tendsto
      (fun s : ℝ => ι ![v - bhSchwarzschildTortoise M s, s]) (𝓝[>] (2 * M)) (𝓝 p))
    (ℓ : ℕ) (w : ℝ → ℂ) (hw : ContDiff ℝ ∞ w)
    (hwsupp : ∃ a b, 0 < a ∧ a < b ∧ ∀ freq ∉ Icc a b, w freq = 0)
    (hwnorm : 4 * π * ∫ freq in Ioi (0 : ℝ), freq * Complex.normSq (w freq) = 1)
    (ϕ : ℝ → (Fin 2 → ℝ) → ℂ) (F : ℝ → ℝ → ℂ)
    (hϕ : ∀ u₀, ContinuousOn (ϕ u₀) V ∧ bhIsWeakMode V h r ℓ (ϕ u₀) ∧
      ∀ y ∈ bhOrbitBlackHole h τ V (ι '' {z | Rs (z 0) < z 1}), ϕ u₀ y = 0)
    (χ : (Fin 2 → ℝ) → Fin 2 → ℝ) (𝓤 : Set (Fin 4 → ℝ))
    (G : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (hcompl : bhIsSphericalCompletion V h r χ 𝓤 G)
    (hcentre : ∀ u₀, ∀ z ∈ 𝓤, bhSpatialRadius z = 0 →
      Tendsto (fun y => (r y : ℂ) * ϕ u₀ y) (comap χ (𝓝 ![z 0, 0]) ⊓ 𝓟 V) (𝓝 0))
    (hGH : ∃ (τ : (Fin 4 → ℝ) → Fin 4 → ℝ) (S : Set (Fin 4 → ℝ)),
      (∀ i, ContDiffOn ℝ ∞ (fun x => τ x i) 𝓤) ∧
      (∀ x ∈ 𝓤, Matrix.toBilin' (G x) (τ x) (τ x) < 0) ∧ bhIsCauchySurfaceIn G τ 𝓤 S ∧
      bhIsStaticBefore G τ 𝓤 S
        (fun x => bhPolarMap χ ![ι ![x 0, x 1] 0, ι ![x 0, x 1] 1, x 2, x 3]) Rs t₀)
    (hscri : ∀ u₀ u, Tendsto
      (fun s : ℝ => (s : ℂ) * ϕ u₀ (ι ![u + bhSchwarzschildTortoise M s, s]))
      atTop (𝓝 (∫ freq, w freq * Complex.exp (-Complex.I * freq * (u - u₀)))))
    (hscriminus : ∀ u₀ v, Tendsto
      (fun s : ℝ => (s : ℂ) * ϕ u₀ (ι ![v - bhSchwarzschildTortoise M s, s]))
      atTop (𝓝 (F u₀ v)))
    (hFint : ∀ u₀, Integrable (F u₀))
    (hNint : ∀ u₀, IntegrableOn
      (fun freq => freq * Complex.normSq (bhRadiationFourier (F u₀) (-freq))) (Ioi 0))
    (Γ : ℝ → ℝ) (hΓ : ∀ freq > 0, bhIsGreybodyFactor M ℓ freq (Γ freq)) :
    let κ : ℝ := 1 / (4 * M)
    Tendsto (fun u₀ => 4 * π * ∫ freq in Ioi (0 : ℝ),
        freq * Complex.normSq (bhRadiationFourier (F u₀) (-freq))) atTop
      (𝓝 (4 * π * ∫ freq in Ioi (0 : ℝ),
        freq * Complex.normSq (w freq) * Γ freq / (Real.exp (2 * π * freq / κ) - 1)))

end WantedExt.Physics.BlackHoles
