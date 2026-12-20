/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import MathlibExt.Analysis.ODE.ContinuumBalances
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Kinetic crowd model with disease-state transitions

Pedestrians in a walking domain `Ω` of the plane `ℝ² = Fin 2 → ℝ` carry a position `x`, one of
`Nθ` walking directions `θᵢ = 2π i / Nθ` (`i : Fin Nθ`) and a disease state `j` in a finite
type `Λ`, for instance `{S, E, I, R}`. The distribution `f i j t x` counts pedestrians at `x`
with direction `θᵢ` and state `j` at time `t`. With the local density `ρ = ∑_j ∑_i fᵢⱼ` and
the velocities `vᵢ[ρ] = v[ρ] (cos θᵢ, sin θᵢ)`, the balance equation is

  `∂ₜ fᵢⱼ + div_x (vᵢ[ρ] fᵢⱼ) = μ[ρ] (∑_h A_h(i) f_{hj} - fᵢⱼ)`
  `  + η[ρ] (∑_{s, r} ∑_{h, k} 𝓑^{sr}_{hk}(i, j)[ρ] f_{hs} f_{kr} - fᵢⱼ ρ)`,

where `A_h(i)` is the probability of turning from `θ_h` to `θᵢ` because of the geometry and
`𝓑^{sr}_{hk}(i, j)` the probability that a walker in state `(θ_h, λ_s)` meeting one in state
`(θ_k, λ_r)` moves to `(θᵢ, λ_j)`. Solutions are classical (`IsSolution`); the specific forms
of `v`, `μ`, `η`, `A` and `𝓑` chosen in the source's Sections 2.3–2.5 are parameters here.

## Main results

* `sum_envTerm_eq_zero`, `sum_encounterTerm_eq_zero`, `sum_interaction_eq_zero`: under the
  normalization (2) of the transition probabilities (`Model.IsNormalized`), the interaction
  terms sum to zero over directions and states; turning alone keeps each disease class.
* `sum_productKernel_eq_one`, `Model.isNormalized_of_kernel_eq_productKernel`: condition (2)
  for the product of a direction kernel and a contagion kernel.
* `IsSolution.continuity_equation`: `∂ₜ ρ + div_x ∑_{i, j} vᵢ[ρ] fᵢⱼ = 0`.
* `IsSolution.hasDerivAt_population`: `N'(t)` is minus the outward flux through `∂Ω`, with the
  divergence theorem for `Ω` as a hypothesis, via
  `MathlibExt.Analysis.ODE.ContinuumBalances.hasDerivAt_setIntegral_of_divergence`.
* `divergence_flux`, `population_eq_sum_compartmentTotal`: the transport term as a directional
  derivative, and `N = ∑_j` (compartment totals).

The divergence is `MathlibExt.Probability.FokkerPlanck.divergence`. Not covered: boundary
conditions at walls and exits, existence of solutions, and the numerical case studies.

## References

* J. P. Agnelli, B. Buffa, D. Knopoff and G. Torres, *A spatial kinetic model of crowd
  evacuation dynamics with infectious disease contagion*, Bull. Math. Biol. 85 (2023),
  article 23, doi:10.1007/s11538-023-01127-6: Section 2.1 and Section 2.2, Eqs. (1)–(3) and
  Remarks 4 and 5.
-/

@[expose] public section

open MeasureTheory Set Real
open MathlibExt.Probability.FokkerPlanck (divergence)

namespace Domains.Biology.Epidemiology.KineticCrowdContagion

variable {Nθ : ℕ} {Λ : Type*}

/-- **Walking directions.** The `Nθ` walking directions of the kinetic crowd model are equally
spaced: index `i : Fin Nθ` has the angle `θᵢ = 2π i / Nθ`, the source's `θ_{i+1} = 2π i / Nθ` for
its indices `1, …, Nθ`.

Source: J. P. Agnelli, B. Buffa, D. Knopoff and G. Torres, *A spatial kinetic model of crowd
evacuation dynamics with infectious disease contagion*, Bull. Math. Biol. 85 (2023), article 23,
doi:10.1007/s11538-023-01127-6, Section 2.1 (the set `I_θ`). -/
noncomputable def direction (Nθ : ℕ) (i : Fin Nθ) : ℝ := 2 * π * (i : ℕ) / Nθ

/-- **Unit vector of a walking direction.** The vector `(cos θᵢ, sin θᵢ)` in the plane
`ℝ² = Fin 2 → ℝ`.

Source: J. P. Agnelli, B. Buffa, D. Knopoff and G. Torres, *A spatial kinetic model of crowd
evacuation dynamics with infectious disease contagion*, Bull. Math. Biol. 85 (2023), article 23,
doi:10.1007/s11538-023-01127-6, Section 2.1. -/
noncomputable def unitVector (Nθ : ℕ) (i : Fin Nθ) : Fin 2 → ℝ :=
  ![cos (direction Nθ i), sin (direction Nθ i)]

/-- **Distribution of pedestrians.** A distribution `f i j t x` gives the number of pedestrians at
position `x ∈ ℝ²` with walking direction `θᵢ` (`i : Fin Nθ`) and disease state `j ∈ Λ` at time `t`.

Source: J. P. Agnelli, B. Buffa, D. Knopoff and G. Torres, *A spatial kinetic model of crowd
evacuation dynamics with infectious disease contagion*, Bull. Math. Biol. 85 (2023), article 23,
doi:10.1007/s11538-023-01127-6, Section 2.1. -/
abbrev Distribution (Nθ : ℕ) (Λ : Type*) : Type _ :=
  Fin Nθ → Λ → ℝ → (Fin 2 → ℝ) → ℝ

/-- **Local density of pedestrians.** For a distribution `f i j t x` of pedestrians at position `x`
with walking direction `θᵢ` and disease state `j` at time `t`, the local density is
`ρ(t, x) = ∑_{j ∈ Λ} ∑_{i} f i j t x`.

Source: J. P. Agnelli, B. Buffa, D. Knopoff and G. Torres, *A spatial kinetic model of crowd
evacuation dynamics with infectious disease contagion*, Bull. Math. Biol. 85 (2023), article 23,
doi:10.1007/s11538-023-01127-6, Section 2.1. -/
def density [Fintype Λ] (f : Distribution Nθ Λ) (t : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  ∑ j, ∑ i, f i j t x

/-- **Local density of a disease class.** The local density of pedestrians in disease state `j` is
`ρ_j(t, x) = ∑_{i} f i j t x`.

Source: J. P. Agnelli, B. Buffa, D. Knopoff and G. Torres, *A spatial kinetic model of crowd
evacuation dynamics with infectious disease contagion*, Bull. Math. Biol. 85 (2023), article 23,
doi:10.1007/s11538-023-01127-6, Section 2.1. -/
def classDensity (f : Distribution Nθ Λ) (j : Λ) (t : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  ∑ i, f i j t x

/-- **Population in the walking domain.** The number of pedestrians in the domain `Ω` at time `t` is
`N(t) = ∫_Ω ρ(t, x) dx`, with Lebesgue measure on `ℝ²`.

Source: J. P. Agnelli, B. Buffa, D. Knopoff and G. Torres, *A spatial kinetic model of crowd
evacuation dynamics with infectious disease contagion*, Bull. Math. Biol. 85 (2023), article 23,
doi:10.1007/s11538-023-01127-6, Section 2.1. -/
noncomputable def population [Fintype Λ] (Ω : Set (Fin 2 → ℝ)) (f : Distribution Nθ Λ) (t : ℝ) :
    ℝ :=
  ∫ x in Ω, density f t x

/-- **Compartment total.** The number of pedestrians in disease state `j` in the domain `Ω` at time
`t` is `∫_Ω ρ_j(t, x) dx`; for `Λ = {S, E, I, R}` these are `S(t)`, `E(t)`, `I(t)` and `R(t)`.

Source: J. P. Agnelli, B. Buffa, D. Knopoff and G. Torres, *A spatial kinetic model of crowd
evacuation dynamics with infectious disease contagion*, Bull. Math. Biol. 85 (2023), article 23,
doi:10.1007/s11538-023-01127-6, Section 2.1. -/
noncomputable def compartmentTotal (Ω : Set (Fin 2 → ℝ)) (f : Distribution Nθ Λ) (j : Λ)
    (t : ℝ) : ℝ :=
  ∫ x in Ω, classDensity f j t x

/-- **Kinetic crowd model with disease states.** The data of the balance equation for `Nθ` walking
directions and the disease states `Λ`. A density field `ρ : ℝ → (Fin 2 → ℝ) → ℝ` is an argument of
the speed `v[ρ]` and of the interaction kernel `𝓑[ρ]`, so both may depend on the whole field, for
instance on the density derivatives that steer walkers towards less congested areas. The rates `μ`
and `η` are evaluated at the local density `ρ(t, x)`. The turning probabilities `A_h(i)` depend on
the position only, through the geometry of the domain.

Source: J. P. Agnelli, B. Buffa, D. Knopoff and G. Torres, *A spatial kinetic model of crowd
evacuation dynamics with infectious disease contagion*, Bull. Math. Biol. 85 (2023), article 23,
doi:10.1007/s11538-023-01127-6, Section 2.2, Eqs. (1) and (3). -/
structure Model (Nθ : ℕ) (Λ : Type*) where
  /-- The speed `v[ρ](t, x)` for the density field `ρ`. -/
  speed : (ℝ → (Fin 2 → ℝ) → ℝ) → ℝ → (Fin 2 → ℝ) → ℝ
  /-- The rate `μ` of interactions with the environment, a function of the local density. -/
  envRate : ℝ → ℝ
  /-- The rate `η` of encounters with other walkers, a function of the local density. -/
  encounterRate : ℝ → ℝ
  /-- `turn x h i` is the turning probability `A_h(i)` at the position `x`. -/
  turn : (Fin 2 → ℝ) → Fin Nθ → Fin Nθ → ℝ
  /-- `kernel ρ t x h k s r i j` is `𝓑^{sr}_{hk}(i, j)[ρ]` at the time `t` and position `x`. -/
  kernel : (ℝ → (Fin 2 → ℝ) → ℝ) → ℝ → (Fin 2 → ℝ) → Fin Nθ → Fin Nθ → Λ → Λ → Fin Nθ → Λ → ℝ

namespace Model

/-- **Walking velocity.** A walker with direction `θᵢ` moves with velocity
`vᵢ[ρ](t, x) = v[ρ](t, x) (cos θᵢ, sin θᵢ)`.

Source: J. P. Agnelli, B. Buffa, D. Knopoff and G. Torres, *A spatial kinetic model of crowd
evacuation dynamics with infectious disease contagion*, Bull. Math. Biol. 85 (2023), article 23,
doi:10.1007/s11538-023-01127-6, Section 2.2, after Eq. (1). -/
noncomputable def velocity (M : Model Nθ Λ) (ρ : ℝ → (Fin 2 → ℝ) → ℝ) (i : Fin Nθ) (t : ℝ)
    (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  M.speed ρ t x • unitVector Nθ i

/-- **Normalization of the transition probabilities.** Condition (2): for every position and
incoming direction `h` the turning probabilities `A_h(i)` sum to `1` over `i`, and for every density
field, time, position and incoming pair `(θ_h, λ_s)`, `(θ_k, λ_r)` the kernel `𝓑^{sr}_{hk}(i, j)`
sums to `1` over the outgoing pairs `(i, j)`.

Source: J. P. Agnelli, B. Buffa, D. Knopoff and G. Torres, *A spatial kinetic model of crowd
evacuation dynamics with infectious disease contagion*, Bull. Math. Biol. 85 (2023), article 23,
doi:10.1007/s11538-023-01127-6, Section 2.2, Remark 5, Eq. (2). -/
structure IsNormalized [Fintype Λ] (M : Model Nθ Λ) : Prop where
  /-- The turning probabilities sum to `1`. -/
  turn_sum : ∀ x h, ∑ i, M.turn x h i = 1
  /-- The interaction kernel sums to `1` over the outgoing pairs. -/
  kernel_sum : ∀ ρ t x h k s r, ∑ j, ∑ i, M.kernel ρ t x h k s r i j = 1

end Model

/-- **Kernel of independent direction and disease transitions.**
`𝓑^{sr}_{hk}(i, j)[ρ] = 𝓑¹_{hk}(i)[ρ] 𝓑²_{sr}(j)`: the direction changes from `θ_h` to `θᵢ` after
meeting a walker with direction `θ_k` with probability `𝓑¹_{hk}(i)[ρ]`, and the disease state
changes from `λ_s` to `λ_j` after meeting a walker in state `λ_r` with probability `𝓑²_{sr}(j)`,
which encodes contagion.

Source: J. P. Agnelli, B. Buffa, D. Knopoff and G. Torres, *A spatial kinetic model of crowd
evacuation dynamics with infectious disease contagion*, Bull. Math. Biol. 85 (2023), article 23,
doi:10.1007/s11538-023-01127-6, Section 2.2, Remark 4. -/
def productKernel
    (B₁ : (ℝ → (Fin 2 → ℝ) → ℝ) → ℝ → (Fin 2 → ℝ) → Fin Nθ → Fin Nθ → Fin Nθ → ℝ)
    (B₂ : Λ → Λ → Λ → ℝ) :
    (ℝ → (Fin 2 → ℝ) → ℝ) → ℝ → (Fin 2 → ℝ) → Fin Nθ → Fin Nθ → Λ → Λ → Fin Nθ → Λ → ℝ :=
  fun ρ t x h k s r i j => B₁ ρ t x h k i * B₂ s r j

/-- **Transport flux.** The flux `vᵢ[ρ] fᵢⱼ` of pedestrians with direction `θᵢ` and state `j`, with
`ρ` the density of `f`.

Source: J. P. Agnelli, B. Buffa, D. Knopoff and G. Torres, *A spatial kinetic model of crowd
evacuation dynamics with infectious disease contagion*, Bull. Math. Biol. 85 (2023), article 23,
doi:10.1007/s11538-023-01127-6, Section 2.2, Eq. (3). -/
noncomputable def flux [Fintype Λ] (M : Model Nθ Λ) (f : Distribution Nθ Λ) (i : Fin Nθ) (j : Λ)
    (t : ℝ) (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  f i j t y • M.velocity (density f) i t y

/-- **Total transport flux.** The sum `∑_{i, j} vᵢ[ρ] fᵢⱼ` of the transport fluxes over directions
and states, with `ρ` the density of `f`.

Source: J. P. Agnelli, B. Buffa, D. Knopoff and G. Torres, *A spatial kinetic model of crowd
evacuation dynamics with infectious disease contagion*, Bull. Math. Biol. 85 (2023), article 23,
doi:10.1007/s11538-023-01127-6, Section 2.2, Eq. (3). -/
noncomputable def totalFlux [Fintype Λ] (M : Model Nθ Λ) (f : Distribution Nθ Λ) (t : ℝ)
    (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ∑ j, ∑ i, flux M f i j t y

/-- **Interactions with the environment.** The gain-minus-loss term `μ[ρ] (∑_h A_h(i) f_{hj} - fᵢⱼ)`
of Eq. (3), with `ρ` the density of `f`: walkers turn because of walls and exits, and keep their
disease state.

Source: J. P. Agnelli, B. Buffa, D. Knopoff and G. Torres, *A spatial kinetic model of crowd
evacuation dynamics with infectious disease contagion*, Bull. Math. Biol. 85 (2023), article 23,
doi:10.1007/s11538-023-01127-6, Section 2.2, Eq. (3). -/
def envTerm [Fintype Λ] (M : Model Nθ Λ) (f : Distribution Nθ Λ) (i : Fin Nθ) (j : Λ) (t : ℝ)
    (x : Fin 2 → ℝ) : ℝ :=
  M.envRate (density f t x) * (∑ h, M.turn x h i * f h j t x - f i j t x)

/-- **Interactions between walkers.** The gain-minus-loss term
`η[ρ] (∑_{s, r} ∑_{h, k} 𝓑^{sr}_{hk}(i, j)[ρ] f_{hs} f_{kr} - fᵢⱼ ρ)` of Eq. (3), with `ρ` the
density of `f`: a walker in state `(θ_h, λ_s)` meeting one in state `(θ_k, λ_r)` moves to
`(θᵢ, λ_j)`.

Source: J. P. Agnelli, B. Buffa, D. Knopoff and G. Torres, *A spatial kinetic model of crowd
evacuation dynamics with infectious disease contagion*, Bull. Math. Biol. 85 (2023), article 23,
doi:10.1007/s11538-023-01127-6, Section 2.2, Eq. (3). -/
def encounterTerm [Fintype Λ] (M : Model Nθ Λ) (f : Distribution Nθ Λ) (i : Fin Nθ) (j : Λ) (t : ℝ)
    (x : Fin 2 → ℝ) : ℝ :=
  M.encounterRate (density f t x) *
    (∑ s, ∑ r, ∑ h, ∑ k, M.kernel (density f) t x h k s r i j * f h s t x * f k r t x -
      f i j t x * density f t x)

/-- **Interaction term of the balance equation.** The right-hand side `J_{ij}[f]` of Eq. (3): the
sum of the interactions with the environment and between walkers.

Source: J. P. Agnelli, B. Buffa, D. Knopoff and G. Torres, *A spatial kinetic model of crowd
evacuation dynamics with infectious disease contagion*, Bull. Math. Biol. 85 (2023), article 23,
doi:10.1007/s11538-023-01127-6, Section 2.2, Eqs. (1) and (3). -/
def interaction [Fintype Λ] (M : Model Nθ Λ) (f : Distribution Nθ Λ) (i : Fin Nθ) (j : Λ) (t : ℝ)
    (x : Fin 2 → ℝ) : ℝ :=
  envTerm M f i j t x + encounterTerm M f i j t x

/-- **Classical solution of the kinetic crowd model.** `f` solves the balance equation
`∂ₜ fᵢⱼ + div_x (vᵢ[ρ] fᵢⱼ) = J_{ij}[f]` of Eq. (3), with `ρ` the density of `f`, at every time
`t ∈ (0, T)` and position `x ∈ Ω`, for every direction and disease state. The time slices and the
transport fluxes are differentiable there, so the derivatives in the equation are the classical
ones. Boundary conditions at walls and exits are not part of this predicate.

Source: J. P. Agnelli, B. Buffa, D. Knopoff and G. Torres, *A spatial kinetic model of crowd
evacuation dynamics with infectious disease contagion*, Bull. Math. Biol. 85 (2023), article 23,
doi:10.1007/s11538-023-01127-6, Section 2.2, Eq. (3). -/
structure IsSolution [Fintype Λ] (M : Model Nθ Λ) (Ω : Set (Fin 2 → ℝ)) (T : ℝ)
    (f : Distribution Nθ Λ) : Prop where
  /-- Each time slice `s ↦ fᵢⱼ(s, x)` is differentiable at `t`. -/
  differentiableAt_time : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, ∀ i j, DifferentiableAt ℝ (fun s => f i j s x) t
  /-- Each transport flux is differentiable at `x`. -/
  differentiableAt_flux : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, ∀ i j, DifferentiableAt ℝ (flux M f i j t) x
  /-- The balance equation (3). -/
  balance : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, ∀ i j,
    deriv (fun s => f i j s x) t + divergence (flux M f i j t) x = interaction M f i j t x

/-! ### Moments -/

/-- **Density as a sum of class densities.** `ρ(t, x) = ∑_{j ∈ Λ} ρ_j(t, x)`.

Source: J. P. Agnelli, B. Buffa, D. Knopoff and G. Torres, *A spatial kinetic model of crowd
evacuation dynamics with infectious disease contagion*, Bull. Math. Biol. 85 (2023), article 23,
doi:10.1007/s11538-023-01127-6, Section 2.1. -/
theorem density_eq_sum_classDensity [Fintype Λ] (f : Distribution Nθ Λ) (t : ℝ) (x : Fin 2 → ℝ) :
    density f t x = ∑ j, classDensity f j t x :=
  rfl

/-- **Population as a sum of compartment totals.** If every class density is integrable on `Ω` at
time `t`, then `N(t)` is the sum of the compartment totals, for instance `N = S + E + I + R`.

Source: J. P. Agnelli, B. Buffa, D. Knopoff and G. Torres, *A spatial kinetic model of crowd
evacuation dynamics with infectious disease contagion*, Bull. Math. Biol. 85 (2023), article 23,
doi:10.1007/s11538-023-01127-6, Section 2.1. -/
theorem population_eq_sum_compartmentTotal [Fintype Λ] {Ω : Set (Fin 2 → ℝ)} {f : Distribution Nθ Λ}
    {t : ℝ} (hf : ∀ j, IntegrableOn (classDensity f j t) Ω) :
    population Ω f t = ∑ j, compartmentTotal Ω f j t :=
  integral_finsetSum _ fun j _ => hf j

/-! ### Transport -/

private theorem divergence_smul_const {n : ℕ} {φ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hφ : DifferentiableAt ℝ φ x) (w : Fin n → ℝ) :
    divergence (fun y => φ y • w) x = fderiv ℝ φ x w := by
  simp only [MathlibExt.Probability.FokkerPlanck.divergence,
    MathlibExt.Probability.FokkerPlanck.pderiv, Pi.smul_apply, smul_eq_mul]
  have h (c : Fin n) : fderiv ℝ (fun y => φ y * w c) x = w c • fderiv ℝ φ x :=
    fderiv_mul_const hφ (w c)
  simp only [h, smul_apply, smul_eq_mul]
  conv_rhs => rw [← Finset.univ_sum_single w]
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have e : Pi.single c (w c) = w c • Pi.single c (1 : ℝ) := by
    ext d
    by_cases hd : d = c <;> simp [hd]
  rw [e, map_smul, smul_eq_mul]

private theorem divergence_sum {ι : Type*} (s : Finset ι) {n : ℕ}
    {F : ι → (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ}
    (hF : ∀ k ∈ s, DifferentiableAt ℝ (F k) x) :
    divergence (fun y => ∑ k ∈ s, F k y) x = ∑ k ∈ s, divergence (F k) x := by
  simp only [MathlibExt.Probability.FokkerPlanck.divergence,
    MathlibExt.Probability.FokkerPlanck.pderiv]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  have e : (fun y => (∑ k ∈ s, F k y) c) = fun y => ∑ k ∈ s, F k y c := by
    funext y
    simp only [Finset.sum_apply]
  rw [e, fderiv_fun_sum fun k hk => differentiableAt_pi.1 (hF k hk) c,
    sum_apply]

/-- **Flux along the walking direction.** `vᵢ[ρ] fᵢⱼ = (fᵢⱼ v[ρ]) (cos θᵢ, sin θᵢ)`.

Source: J. P. Agnelli, B. Buffa, D. Knopoff and G. Torres, *A spatial kinetic model of crowd
evacuation dynamics with infectious disease contagion*, Bull. Math. Biol. 85 (2023), article 23,
doi:10.1007/s11538-023-01127-6, Section 2.2, after Eq. (1). -/
theorem flux_eq [Fintype Λ] (M : Model Nθ Λ) (f : Distribution Nθ Λ) (i : Fin Nθ) (j : Λ) (t : ℝ) :
    flux M f i j t = fun y => (f i j t y * M.speed (density f) t y) • unitVector Nθ i := by
  funext y
  simp only [flux, Model.velocity, smul_smul]

/-- **Divergence of the transport flux.** If the scalar `fᵢⱼ v[ρ]` is differentiable at `x`, then
`div_x (vᵢ[ρ] fᵢⱼ)` at `x` is its derivative at `x` in the direction `(cos θᵢ, sin θᵢ)`.

Source: J. P. Agnelli, B. Buffa, D. Knopoff and G. Torres, *A spatial kinetic model of crowd
evacuation dynamics with infectious disease contagion*, Bull. Math. Biol. 85 (2023), article 23,
doi:10.1007/s11538-023-01127-6, Section 2.2, Eq. (3). -/
theorem divergence_flux [Fintype Λ] (M : Model Nθ Λ) (f : Distribution Nθ Λ) (i : Fin Nθ) (j : Λ)
    (t : ℝ) {x : Fin 2 → ℝ}
    (h : DifferentiableAt ℝ (fun y => f i j t y * M.speed (density f) t y) x) :
    divergence (flux M f i j t) x =
      fderiv ℝ (fun y => f i j t y * M.speed (density f) t y) x (unitVector Nθ i) := by
  rw [flux_eq, divergence_smul_const h]

/-! ### Conservation -/

/-- **Turning keeps each disease class.** If at `x` the turning probabilities `A_h(i)` sum to `1`
over `i` for every `h`, then for each disease state `j` the interactions with the environment at `x`
sum to zero over the directions: `∑_i μ[ρ] (∑_h A_h(i) f_{hj} - fᵢⱼ) = 0`.

Source: J. P. Agnelli, B. Buffa, D. Knopoff and G. Torres, *A spatial kinetic model of crowd
evacuation dynamics with infectious disease contagion*, Bull. Math. Biol. 85 (2023), article 23,
doi:10.1007/s11538-023-01127-6, Section 2.2, Remark 5. -/
theorem sum_envTerm_eq_zero [Fintype Λ] (M : Model Nθ Λ) (f : Distribution Nθ Λ) {x : Fin 2 → ℝ}
    (hA : ∀ h, ∑ i, M.turn x h i = 1) (j : Λ) (t : ℝ) :
    ∑ i, envTerm M f i j t x = 0 := by
  simp only [envTerm, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hA, one_mul, sub_self, mul_zero]

/-- **Sum over encounter pairs.** `∑_{s, r} ∑_{h, k} f_{hs} f_{kr} = ρ²`.

Source: J. P. Agnelli, B. Buffa, D. Knopoff and G. Torres, *A spatial kinetic model of crowd
evacuation dynamics with infectious disease contagion*, Bull. Math. Biol. 85 (2023), article 23,
doi:10.1007/s11538-023-01127-6, Section 2.2, Eq. (3). -/
theorem sum_mul_eq_density_sq [Fintype Λ] (f : Distribution Nθ Λ) (t : ℝ) (x : Fin 2 → ℝ) :
    ∑ s, ∑ r, ∑ h, ∑ k, f h s t x * f k r t x = density f t x ^ 2 := by
  rw [density, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

private theorem sum_sum_comm {κ : Type*} [Fintype κ] [Fintype Λ] (g : Λ → Fin Nθ → κ → ℝ) :
    ∑ j, ∑ i, ∑ m, g j i m = ∑ m, ∑ j, ∑ i, g j i m :=
  calc ∑ j, ∑ i, ∑ m, g j i m = ∑ j, ∑ m, ∑ i, g j i m :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ m, ∑ j, ∑ i, g j i m := Finset.sum_comm

/-- **Encounters conserve walkers.** If at `(t, x)` the kernel `𝓑[ρ]`, with `ρ` the density of `f`,
sums to `1` over the outgoing pairs `(i, j)` for all incoming pairs, then the interactions between
walkers at `(t, x)` sum to zero over directions and states.

Source: J. P. Agnelli, B. Buffa, D. Knopoff and G. Torres, *A spatial kinetic model of crowd
evacuation dynamics with infectious disease contagion*, Bull. Math. Biol. 85 (2023), article 23,
doi:10.1007/s11538-023-01127-6, Section 2.2, Remark 5. -/
theorem sum_encounterTerm_eq_zero [Fintype Λ] (M : Model Nθ Λ) (f : Distribution Nθ Λ) {t : ℝ}
    {x : Fin 2 → ℝ} (hB : ∀ h k s r, ∑ j, ∑ i, M.kernel (density f) t x h k s r i j = 1) :
    ∑ j, ∑ i, encounterTerm M f i j t x = 0 := by
  have hG : ∑ j, ∑ i, ∑ s, ∑ r, ∑ h, ∑ k,
      M.kernel (density f) t x h k s r i j * f h s t x * f k r t x = density f t x ^ 2 := by
    rw [← sum_mul_eq_density_sq f t x, sum_sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [sum_sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [sum_sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [sum_sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [← Finset.sum_mul, hB, one_mul]
  have hL : ∑ j, ∑ i, f i j t x * density f t x = density f t x ^ 2 := by
    simp only [← Finset.sum_mul, sq]
    rfl
  simp only [encounterTerm, ← Finset.mul_sum, Finset.sum_sub_distrib, hG, hL, sub_self,
    mul_zero]

/-- **Interactions conserve pedestrians.** Under condition (2), the interaction terms
`J_{ij}[f](t, x)` sum to zero over all directions `i` and disease states `j`.

Source: J. P. Agnelli, B. Buffa, D. Knopoff and G. Torres, *A spatial kinetic model of crowd
evacuation dynamics with infectious disease contagion*, Bull. Math. Biol. 85 (2023), article 23,
doi:10.1007/s11538-023-01127-6, Section 2.2, Remark 5. -/
theorem sum_interaction_eq_zero [Fintype Λ] {M : Model Nθ Λ} (hM : M.IsNormalized)
    (f : Distribution Nθ Λ) (t : ℝ) (x : Fin 2 → ℝ) :
    ∑ j, ∑ i, interaction M f i j t x = 0 := by
  simp only [interaction, Finset.sum_add_distrib,
    sum_encounterTerm_eq_zero M f fun h k s r => hM.kernel_sum _ t x h k s r,
    sum_envTerm_eq_zero M f (hM.turn_sum x), Finset.sum_const_zero, add_zero]

/-- **Normalization of the product kernel.** If `𝓑¹_{hk}(i)[ρ]` sums to `1` over `i` and
`𝓑²_{sr}(j)` sums to `1` over `j`, then their product kernel sums to `1` over the pairs `(i, j)`.

Source: J. P. Agnelli, B. Buffa, D. Knopoff and G. Torres, *A spatial kinetic model of crowd
evacuation dynamics with infectious disease contagion*, Bull. Math. Biol. 85 (2023), article 23,
doi:10.1007/s11538-023-01127-6, Section 2.2, Remark 4 and Eq. (2). -/
theorem sum_productKernel_eq_one [Fintype Λ]
    {B₁ : (ℝ → (Fin 2 → ℝ) → ℝ) → ℝ → (Fin 2 → ℝ) → Fin Nθ → Fin Nθ → Fin Nθ → ℝ}
    {B₂ : Λ → Λ → Λ → ℝ} {ρ : ℝ → (Fin 2 → ℝ) → ℝ} {t : ℝ} {x : Fin 2 → ℝ} {h k : Fin Nθ}
    {s r : Λ} (h₁ : ∑ i, B₁ ρ t x h k i = 1) (h₂ : ∑ j, B₂ s r j = 1) :
    ∑ j, ∑ i, productKernel B₁ B₂ ρ t x h k s r i j = 1 := by
  simp only [productKernel, ← Finset.sum_mul, h₁, one_mul, h₂]

/-- **Condition (2) for independent transitions.** A model whose kernel is the product of a
direction kernel `𝓑¹` and a disease kernel `𝓑²` satisfies condition (2) when the turning
probabilities, `𝓑¹` and `𝓑²` each sum to `1` over their outgoing index.

Source: J. P. Agnelli, B. Buffa, D. Knopoff and G. Torres, *A spatial kinetic model of crowd
evacuation dynamics with infectious disease contagion*, Bull. Math. Biol. 85 (2023), article 23,
doi:10.1007/s11538-023-01127-6, Section 2.2, Remarks 4 and 5. -/
theorem Model.isNormalized_of_kernel_eq_productKernel [Fintype Λ] {M : Model Nθ Λ}
    {B₁ : (ℝ → (Fin 2 → ℝ) → ℝ) → ℝ → (Fin 2 → ℝ) → Fin Nθ → Fin Nθ → Fin Nθ → ℝ}
    {B₂ : Λ → Λ → Λ → ℝ} (hK : M.kernel = productKernel B₁ B₂)
    (hA : ∀ x h, ∑ i, M.turn x h i = 1) (h₁ : ∀ ρ t x h k, ∑ i, B₁ ρ t x h k i = 1)
    (h₂ : ∀ s r, ∑ j, B₂ s r j = 1) : M.IsNormalized := by
  refine ⟨hA, fun ρ t x h k s r => ?_⟩
  rw [hK]
  exact sum_productKernel_eq_one (h₁ ρ t x h k) (h₂ s r)

/-! ### The continuity equation -/

/-- **Continuity equation for the crowd density.** Under condition (2), a classical solution
satisfies `∂ₜ ρ + div_x ∑_{i, j} vᵢ[ρ] fᵢⱼ = 0` at every time `t ∈ (0, T)` and position `x ∈ Ω`.

Source: J. P. Agnelli, B. Buffa, D. Knopoff and G. Torres, *A spatial kinetic model of crowd
evacuation dynamics with infectious disease contagion*, Bull. Math. Biol. 85 (2023), article 23,
doi:10.1007/s11538-023-01127-6, Section 2.2, Remark 5. -/
theorem IsSolution.continuity_equation [Fintype Λ] {M : Model Nθ Λ} {Ω : Set (Fin 2 → ℝ)}
    {T : ℝ} {f : Distribution Nθ Λ} (hf : IsSolution M Ω T f) (hM : M.IsNormalized) {t : ℝ}
    (ht : t ∈ Ioo 0 T) {x : Fin 2 → ℝ} (hx : x ∈ Ω) :
    deriv (fun s => density f s x) t + divergence (totalFlux M f t) x = 0 := by
  have hdt : deriv (fun s => density f s x) t = ∑ j, ∑ i, deriv (fun s => f i j s x) t := by
    simp only [density]
    rw [deriv_fun_sum fun j _ => DifferentiableAt.fun_sum fun i _ =>
      hf.differentiableAt_time t ht x hx i j]
    exact Finset.sum_congr rfl fun j _ =>
      deriv_fun_sum fun i _ => hf.differentiableAt_time t ht x hx i j
  have hdx : divergence (totalFlux M f t) x = ∑ j, ∑ i, divergence (flux M f i j t) x := by
    have e : totalFlux M f t = fun y => ∑ j, ∑ i, flux M f i j t y := rfl
    rw [e, divergence_sum _ fun j _ => DifferentiableAt.fun_sum fun i _ =>
      hf.differentiableAt_flux t ht x hx i j]
    exact Finset.sum_congr rfl fun j _ =>
      divergence_sum _ fun i _ => hf.differentiableAt_flux t ht x hx i j
  rw [hdt, hdx, ← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib, hf.balance t ht x hx]
  exact sum_interaction_eq_zero hM f t x

/-- **Pedestrians enter and leave only through the boundary.** Let `f` be a classical solution under
condition (2) on a compact domain `Ω`, with jointly `C¹` density `ρ`. If at time `t ∈ (0, T)` the
divergence theorem for `Ω` gives `∫_Ω div_x ∑_{i, j} vᵢ[ρ] fᵢⱼ = Φ`, the outward flux of pedestrians
through `∂Ω`, then `N'(t) = -Φ`. The divergence theorem is a hypothesis, not a result.

Source: J. P. Agnelli, B. Buffa, D. Knopoff and G. Torres, *A spatial kinetic model of crowd
evacuation dynamics with infectious disease contagion*, Bull. Math. Biol. 85 (2023), article 23,
doi:10.1007/s11538-023-01127-6, Section 2.1 (after the totals `S(t)`, …, `R(t)`) and Section 2.2,
Remark 5. -/
theorem IsSolution.hasDerivAt_population [Fintype Λ] {M : Model Nθ Λ} {Ω : Set (Fin 2 → ℝ)}
    {T : ℝ} {f : Distribution Nθ Λ} (hf : IsSolution M Ω T f) (hM : M.IsNormalized)
    (hΩ : IsCompact Ω) (hρ : ContDiff ℝ 1 (Function.uncurry (density f))) {t : ℝ}
    (ht : t ∈ Ioo 0 T) {Φ : ℝ}
    (hdiv : ∫ x in Ω, divergence (totalFlux M f t) x = Φ) :
    HasDerivAt (population Ω f) (-Φ) t := by
  have h := MathlibExt.Analysis.ODE.ContinuumBalances.hasDerivAt_setIntegral_of_divergence
    (u := density f) (s := fun _ _ => (0 : ℝ)) (q := totalFlux M f) (Φ := fun _ => Φ) hΩ hρ
    integrableOn_zero (fun x hx => hf.continuity_equation hM ht hx) hdiv
  change HasDerivAt (fun τ => ∫ x in Ω, density f τ x) (-Φ) t
  simpa using h

end Domains.Biology.Epidemiology.KineticCrowdContagion
