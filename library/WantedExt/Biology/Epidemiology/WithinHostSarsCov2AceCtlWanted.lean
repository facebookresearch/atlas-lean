/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
public import Domains.Biology.Epidemiology.NextGenerationMatrix

/-!
# Wanted: reproduction number and immune-delay Hopf bifurcation in a within-host SARS-CoV-2 model

Chatterjee, Abraha, Al Basir and Torres model SARS-CoV-2 infection inside a host by uninfected
epithelial cells, infected cells, free virus, the ACE2 receptor level and cytotoxic T lymphocytes,
with a latent delay in the infection term, an immune delay in the CTL term, two drug efficacies
and a nonlytic inhibition factor. This file states the results the page records: the basic
reproduction number of the delay-free system and the stability of its three equilibria, and, for
a positive immune delay with no latent delay, the stability window and the Hopf bifurcation at the
critical delay.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.WithinHostSarsCov2AceCtlWanted

open Filter Matrix Polynomial
open MathlibExt.Biology.Epidemiology
open scoped Topology

/-- Parameters of the within-host SARS-CoV-2 model with ACE2 and a CTL response: the production
rates `λ₁` of uninfected cells and `λ₂` of ACE2, the transmission rate `β`, the ACE2 bonding rate
`θ`, the removal rates `d_T, d_I, d_V, d_E, d_C`, the killing rate `p` of infected cells by CTL,
the nonlytic inhibition coefficient `q`, the burst size `m` per infected-cell lifetime, the CTL
proliferation rate `α`, the maximal CTL level `C_max` and the drug efficacies `ε₁, ε₂`. -/
structure Params where
  /-- Production rate `λ₁` of uninfected epithelial cells. -/
  lam1 : ℝ
  /-- Production rate `λ₂` of ACE2. -/
  lam2 : ℝ
  /-- Disease transmission rate `β`. -/
  beta : ℝ
  /-- Bonding rate `θ` of ACE2. -/
  theta : ℝ
  /-- Death rate `d_T` of uninfected cells. -/
  dT : ℝ
  /-- Death rate `d_I` of infected cells. -/
  dI : ℝ
  /-- Removal rate `d_V` of virus. -/
  dV : ℝ
  /-- Hydrolyzing rate `d_E` of ACE2. -/
  dE : ℝ
  /-- Decay rate `d_C` of CTL. -/
  dC : ℝ
  /-- Killing rate `p` of infected cells by CTL. -/
  p : ℝ
  /-- Nonlytic inhibition coefficient `q`. -/
  q : ℝ
  /-- Burst size `m`, the number of virions per infected-cell lifetime. -/
  m : ℝ
  /-- Proliferation rate `α` of CTL. -/
  alpha : ℝ
  /-- Maximal CTL concentration `C_max`. -/
  Cmax : ℝ
  /-- Efficacy `ε₁` of the drug blocking infection. -/
  eps1 : ℝ
  /-- Efficacy `ε₂` of the drug blocking virus production. -/
  eps2 : ℝ

/-- All parameters other than the two efficacies are positive and both drug efficacies lie in
`[0, 1)`, as the model's derivation asks. -/
def Params.Admissible (P : Params) : Prop :=
  0 < P.lam1 ∧ 0 < P.lam2 ∧ 0 < P.beta ∧ 0 < P.theta ∧ 0 < P.dT ∧ 0 < P.dI ∧ 0 < P.dV ∧
    0 < P.dE ∧ 0 < P.dC ∧ 0 < P.p ∧ 0 < P.q ∧ 0 < P.m ∧ 0 < P.alpha ∧ 0 < P.Cmax ∧
    0 ≤ P.eps1 ∧ P.eps1 < 1 ∧ 0 ≤ P.eps2 ∧ P.eps2 < 1

/-- The right-hand side of the delayed model, in the state order `(T, I, V, E, C)`: `x` is the
state at time `t`, `y` the state at `t - τ₁` and `z` the state at `t - τ₂`. The infection term
carries the drug factor `1 - ε₁` and the nonlytic inhibition `1 + qC`, infected cells appear with
the survival probability `e^{-d_I τ₁}` of the latent period, virus is produced at rate
`(1 - ε₂) m d_I I`, ACE2 is consumed at rate `θβEVT`, and CTL proliferate logistically from the
infected cells and the CTL level at `t - τ₂`. -/
noncomputable def delayedField (P : Params) (τ₁ : ℝ) (x y z : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![P.lam1 - (1 - P.eps1) * P.beta * x 3 * x 2 * x 0 / (1 + P.q * x 4) - P.dT * x 0,
    (1 - P.eps1) * Real.exp (-(P.dI * τ₁)) * P.beta * y 3 * y 2 * y 0 / (1 + P.q * y 4)
      - P.dI * x 1 - P.p * x 1 * x 4,
    (1 - P.eps2) * P.m * P.dI * x 1 - P.dV * x 2,
    P.lam2 - P.theta * P.beta * x 3 * x 2 * x 0 - P.dE * x 3,
    P.alpha * z 1 * z 4 * (1 - z 4 / P.Cmax) - P.dC * x 4]

/-- The right-hand side of the model without delays, the delayed field at `τ₁ = τ₂ = 0`. -/
noncomputable def field (P : Params) (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  delayedField P 0 x x x

/-- A forward solution of the model with delays `τ₁, τ₂`: a continuous state history on the whole
line whose derivative within `[0, ∞)` (from the right at `0` and two-sided at `t > 0`) is the
delayed field at the states at `t`, `t - τ₁` and `t - τ₂`. -/
def IsForwardSolution (P : Params) (τ₁ τ₂ : ℝ) (x : ℝ → Fin 5 → ℝ) : Prop :=
  Continuous x ∧ ∀ t : ℝ, 0 ≤ t →
    HasDerivWithinAt x (delayedField P τ₁ (x t) (x (t - τ₁)) (x (t - τ₂))) (Set.Ici 0) t

/-- An equilibrium `e` is **stable** for the delays `τ₁, τ₂`: forward solutions whose history on
`[-max τ₁ τ₂, 0]` stays close enough to `e` stay close to it for all later times. -/
def IsStable (P : Params) (τ₁ τ₂ : ℝ) (e : Fin 5 → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin 5 → ℝ, IsForwardSolution P τ₁ τ₂ x →
    (∀ s ∈ Set.Icc (-max τ₁ τ₂) (0 : ℝ), ‖x s - e‖ < δ) → ∀ t : ℝ, 0 ≤ t → ‖x t - e‖ < ε

/-- An equilibrium `e` is **locally asymptotically stable**: it is stable, and forward solutions
whose history on `[-max τ₁ τ₂, 0]` starts close enough to `e` converge to it. -/
def IsLocallyAsymptoticallyStable (P : Params) (τ₁ τ₂ : ℝ) (e : Fin 5 → ℝ) : Prop :=
  IsStable P τ₁ τ₂ e ∧ ∃ δ > 0, ∀ x : ℝ → Fin 5 → ℝ, IsForwardSolution P τ₁ τ₂ x →
    (∀ s ∈ Set.Icc (-max τ₁ τ₂) (0 : ℝ), ‖x s - e‖ < δ) → Tendsto x atTop (𝓝 e)

/-- The basic reproduction number of the delay-free system,
`R₀ = (1 - ε₁)(1 - ε₂) m β λ₁ λ₂ / (d_V d_E d_T)`. -/
noncomputable def reproductionNumber (P : Params) : ℝ :=
  (1 - P.eps1) * (1 - P.eps2) * P.m * P.beta * P.lam1 * P.lam2 / (P.dV * P.dE * P.dT)

/-- The infection-free equilibrium `E₀ = (λ₁/d_T, 0, 0, λ₂/d_E, 0)`. -/
noncomputable def infectionFree (P : Params) : Fin 5 → ℝ :=
  ![P.lam1 / P.dT, 0, 0, P.lam2 / P.dE, 0]

/-- The new-infection matrix of the next-generation method at the infection-free state, on the
infected compartments `(I, V)`: infections appear only through the virus, at the rate
`(1 - ε₁)βλ₁λ₂/(d_T d_E)` of the disease-free target-cell and ACE2 levels. -/
noncomputable def newInfection (P : Params) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, (1 - P.eps1) * P.beta * P.lam1 * P.lam2 / (P.dT * P.dE); 0, 0]

/-- The transition matrix of the next-generation method at the infection-free state, on the
infected compartments `(I, V)`: infected cells are removed at rate `d_I`, virus is produced at
rate `(1 - ε₂)m d_I` and removed at rate `d_V`. -/
noncomputable def transitions (P : Params) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![P.dI, 0; -((1 - P.eps2) * P.m * P.dI), P.dV]

/-- The Jacobian of the delay-free field at a state, as a `5 × 5` matrix. -/
noncomputable def jacobian (P : Params) (x : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ (field P) x).toLinearMap

/-- The `(T, I, V, E)` block of the Jacobian, the principal submatrix on the first four
coordinates. -/
noncomputable def jacobianBlock (P : Params) (x : Fin 5 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (jacobian P x).submatrix (Fin.castLE (by norm_num)) (Fin.castLE (by norm_num))

/-- The Routh–Hurwitz conditions for the quartic `λ⁴ + α₁λ³ + α₂λ² + α₃λ + α₄`: every `αᵢ` is
positive, `α₁α₂ - α₃ > 0` and `(α₁α₂ - α₃)α₃ - α₁²α₄ > 0`. -/
def RouthHurwitz4 (α₁ α₂ α₃ α₄ : ℝ) : Prop :=
  0 < α₁ ∧ 0 < α₂ ∧ 0 < α₃ ∧ 0 < α₄ ∧ 0 < α₁ * α₂ - α₃ ∧
    0 < (α₁ * α₂ - α₃) * α₃ - α₁ ^ 2 * α₄

/-- The Routh–Hurwitz conditions for the quintic `λ⁵ + B₁λ⁴ + B₂λ³ + B₃λ² + B₄λ + B₅`:
`B₁ > 0`, `B₅ > 0`, `B₁B₂ - B₃ > 0`, `B₃(B₁B₂ - B₃) - B₁(B₁B₄ - B₅) > 0` and
`(B₁B₂ - B₃)(B₃B₄ - B₂B₅) - (B₁B₄ - B₅)² > 0`. -/
def RouthHurwitz5 (B₁ B₂ B₃ B₄ B₅ : ℝ) : Prop :=
  0 < B₁ ∧ 0 < B₅ ∧ 0 < B₁ * B₂ - B₃ ∧
    0 < B₃ * (B₁ * B₂ - B₃) - B₁ * (B₁ * B₄ - B₅) ∧
    0 < (B₁ * B₂ - B₃) * (B₃ * B₄ - B₂ * B₅) - (B₁ * B₄ - B₅) ^ 2

/-- The coefficient `cᵢ` of a monic characteristic polynomial of degree `n`, read as
`λⁿ + c₁λⁿ⁻¹ + ⋯ + cₙ`: the coefficient of `λ^{n-i}`. -/
noncomputable def charCoeff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) : ℝ :=
  M.charpoly.coeff (n - i)

/-- The part of the linearization at `e` that acts on the present state, for `τ₁ = 0`: the
derivative of `x ↦ delayedField P 0 x x e` at `e`. With no latent delay the latent argument is
the present state, so the infection term's derivative belongs here; only the immune-delay
argument is held at `e`. -/
noncomputable def linPresent (P : Params) (e : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ (fun x => delayedField P 0 x x e) e).toLinearMap

/-- The part of the linearization at `e` that acts on the state delayed by `τ₂`, for `τ₁ = 0`:
the derivative of `z ↦ delayedField P 0 e e z` at `e`. Only the CTL row can be nonzero. -/
noncomputable def linDelayed (P : Params) (e : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ (fun z => delayedField P 0 e e z) e).toLinearMap

/-- The characteristic function of the linearization at `e` with latent delay `0` and immune
delay `τ₂`: `det(λI - A - e^{-λτ₂}B)`, whose zeros are the characteristic roots. -/
noncomputable def charFun (P : Params) (e : Fin 5 → ℝ) (τ₂ : ℝ) (lam : ℂ) : ℂ :=
  (lam • (1 : Matrix (Fin 5) (Fin 5) ℂ) - (linPresent P e).map ((↑) : ℝ → ℂ) -
    Complex.exp (-(lam * τ₂)) • (linDelayed P e).map ((↑) : ℝ → ℂ)).det

/-- The delay-free factor `P(λ) = det(λI - A)` of the characteristic function, its value at
`e^{-λτ₂} = 0`. -/
noncomputable def charNow (P : Params) (e : Fin 5 → ℝ) (lam : ℂ) : ℂ :=
  (lam • (1 : Matrix (Fin 5) (Fin 5) ℂ) - (linPresent P e).map ((↑) : ℝ → ℂ)).det

/-- The factor `Q(λ)` multiplying `e^{-λτ₂}` in the characteristic function: the value at
`e^{-λτ₂} = 1` minus `P(λ)`. The characteristic function is affine in `e^{-λτ₂}`, since the
delayed part of the linearization has at most one nonzero row, so it equals
`P(λ) + Q(λ)e^{-λτ₂}`. -/
noncomputable def charDelayed (P : Params) (e : Fin 5 → ℝ) (lam : ℂ) : ℂ :=
  (lam • (1 : Matrix (Fin 5) (Fin 5) ℂ) - (linPresent P e).map ((↑) : ℝ → ℂ) -
    (linDelayed P e).map ((↑) : ℝ → ℂ)).det - charNow P e lam

/-- The function `H(l) = |P(i√l)|² - |Q(i√l)|²`, for `l ≥ 0` the quintic in `l = ω²` associated with
the characteristic equation (for `l < 0`, `Real.sqrt l` is `0`): its positive roots are exactly the
squares of the frequencies `ω > 0` at which the characteristic function has a purely imaginary root
for some immune delay. -/
noncomputable def freqPoly (P : Params) (e : Fin 5 → ℝ) (l : ℝ) : ℝ :=
  ‖charNow P e (Real.sqrt l * Complex.I)‖ ^ 2 - ‖charDelayed P e (Real.sqrt l * Complex.I)‖ ^ 2

/-- **Reproduction number and immune-delay Hopf bifurcation in the within-host SARS-CoV-2 model
with ACE2 and a CTL response.** For admissible parameters, with the model's state order
`(T, I, V, E, C)` and `R₀ = (1 - ε₁)(1 - ε₂)mβλ₁λ₂/(d_V d_E d_T)`:

* The infection-free state `E₀ = (λ₁/d_T, 0, 0, λ₂/d_E, 0)` is an equilibrium of the delay-free
  field, and `R₀` is the next-generation number of the infected compartments `(I, V)` there, the
  spectral radius of `F𝒱⁻¹` for the new-infection matrix `F` and the transition matrix `𝒱`. For
  `R₀ < 1` its Jacobian is Hurwitz and `E₀` is locally asymptotically stable; for
  `R₀ > 1` the Jacobian has an eigenvalue of positive real part and `E₀` is not stable.
* At a CTL-free equilibrium `E₁`, a nonnegative one with `C = 0`, the Jacobian's `C`-row is
  `(0, 0, 0, 0, α\tilde I - d_C)`, so its characteristic polynomial is
  `(λ - (α\tilde I - d_C))` times the quartic of the `(T, I, V, E)` block. The Jacobian is Hurwitz
  exactly when `α\tilde I < d_C` and the quartic's coefficients `α₁, …, α₄` satisfy the
  Routh–Hurwitz conditions `αᵢ > 0`, `α₁α₂ - α₃ > 0` and `(α₁α₂ - α₃)α₃ - α₁²α₄ > 0`; it is then
  locally asymptotically stable, while an eigenvalue of positive real part makes it unstable.
* At a coexistence equilibrium `E*`, one with every coordinate positive, the Jacobian is Hurwitz
  exactly when the coefficients `B₁, …, B₅` of its quintic characteristic polynomial satisfy the
  five-dimensional Routh–Hurwitz conditions `B₁ > 0`, `B₅ > 0`, `B₁B₂ - B₃ > 0`,
  `B₃(B₁B₂ - B₃) - B₁(B₁B₄ - B₅) > 0` and `(B₁B₂ - B₃)(B₃B₄ - B₂B₅) - (B₁B₄ - B₅)² > 0`; it is
  then locally asymptotically stable.
* Immune delay, with no latent delay. Let `E*` be a coexistence equilibrium whose Jacobian is
  Hurwitz, so that it is stable at `τ₂ = 0`, write the characteristic function of its
  linearization as `P(λ) + Q(λ)e^{-λτ₂}` and let `H(l) = |P(i\sqrt l)|² - |Q(i\sqrt l)|²`. If `H`
  has no positive root, `E*` is locally asymptotically stable for every `τ₂ ≥ 0`. If `H` has a
  positive root, there is a critical delay `τ₂^* > 0` such that `E*` is locally asymptotically
  stable for `τ₂ ∈ [0, τ₂^*)`, the characteristic function at `τ₂^*` has a purely imaginary root
  `iω₀` with `ω₀ > 0` and `H(ω₀²) = 0`. For a selection of characteristic roots continuous at
  `τ₂^*`, given at all real delays and equal to `iω₀` at `τ₂^*`, the derivative of its real part
  there has the sign of `H'(ω₀²)` when it is defined; a nonzero derivative gives crossing. When the
  only imaginary-axis roots at `τ₂^*` are `±iω₀` and `H'(ω₀²)` is nonzero, nonconstant periodic
  solutions appear arbitrarily close to `E*` at delays arbitrarily close to `τ₂^*`.

Stability is read for the model's forward solutions, whose history on `[-max τ₁ τ₂, 0]` is the
initial datum. The source states the stability of `E₁` and of `E*` as equivalences with the
Routh–Hurwitz conditions and derives them from the characteristic polynomial, so the equivalences
are stated here for the Jacobian being Hurwitz, with the implications to the equilibrium's own
stability and instability beside them.

Source: A. N. Chatterjee, T. Abraha, F. Al Basir and D. F. M. Torres, "A model for the dynamics of
COVID-19 infection transmission in human with latent delay", *Afrika Matematika* 36 (2025), 15,
[doi:10.1007/s13370-024-01226-0](https://doi.org/10.1007/s13370-024-01226-0); read in the preprint
[arXiv:2412.12315](https://doi.org/10.48550/arXiv.2412.12315), model (2) of Section 2, the
reproduction number (4) and Theorems 2, 3 and 4 of Section 3, and Lemma 5 and Theorem 6 of
Section 4. The source states `R₀` for `ε₁ = ε₂ = 0`; the drug factors are included here, as the
page records, because the model carries them. The source writes the `C`-row entry of the
Jacobian at `E₁` as `-d_C`, dropping `α\tilde I`; the condition `α\tilde I < d_C` is stated here
instead, as the page records. The source does not prove the equivalences' converse directions
beyond the Routh–Hurwitz criterion for the characteristic polynomial. The source's Theorem 6 does
not ask that `±iω₀` be the only imaginary-axis roots at `τ₂^*`. This restriction is added here:
`H'(ω₀²) ≠ 0` concerns one frequency and does not exclude a second harmonic at the same delay. -/
public theorem_wanted withinHost_reproductionNumber_and_immuneDelay_hopf
    (P : Params) (hP : P.Admissible) :
    (field P (infectionFree P) = 0 ∧
      NextGenerationMatrix.R0 (newInfection P) (transitions P) = reproductionNumber P ∧
      (reproductionNumber P < 1 →
        (jacobian P (infectionFree P)).IsHurwitz ∧
          IsLocallyAsymptoticallyStable P 0 0 (infectionFree P)) ∧
      (1 < reproductionNumber P →
        (∃ μ ∈ spectrum ℂ ((jacobian P (infectionFree P)).map (algebraMap ℝ ℂ)), 0 < μ.re) ∧
          ¬ IsStable P 0 0 (infectionFree P))) ∧
    (∀ e : Fin 5 → ℝ, field P e = 0 → e 4 = 0 → (∀ i, 0 ≤ e i) →
      (∀ j : Fin 5, jacobian P e 4 j = if j = 4 then P.alpha * e 1 - P.dC else 0) ∧
      (jacobian P e).charpoly =
        (X - C (P.alpha * e 1 - P.dC)) * (jacobianBlock P e).charpoly ∧
      ((jacobian P e).IsHurwitz ↔ P.alpha * e 1 < P.dC ∧
        RouthHurwitz4 (charCoeff (jacobianBlock P e) 1) (charCoeff (jacobianBlock P e) 2)
          (charCoeff (jacobianBlock P e) 3) (charCoeff (jacobianBlock P e) 4)) ∧
      ((jacobian P e).IsHurwitz → IsLocallyAsymptoticallyStable P 0 0 e) ∧
      ((∃ μ ∈ spectrum ℂ ((jacobian P e).map (algebraMap ℝ ℂ)), 0 < μ.re) →
        ¬ IsStable P 0 0 e)) ∧
    (∀ e : Fin 5 → ℝ, field P e = 0 → (∀ i, 0 < e i) →
      ((jacobian P e).IsHurwitz ↔
        RouthHurwitz5 (charCoeff (jacobian P e) 1) (charCoeff (jacobian P e) 2)
          (charCoeff (jacobian P e) 3) (charCoeff (jacobian P e) 4)
          (charCoeff (jacobian P e) 5)) ∧
      ((jacobian P e).IsHurwitz → IsLocallyAsymptoticallyStable P 0 0 e) ∧
      ((∃ μ ∈ spectrum ℂ ((jacobian P e).map (algebraMap ℝ ℂ)), 0 < μ.re) →
        ¬ IsStable P 0 0 e)) ∧
    (∀ e : Fin 5 → ℝ, field P e = 0 → (∀ i, 0 < e i) → (jacobian P e).IsHurwitz →
      ((∀ l : ℝ, 0 < l → freqPoly P e l ≠ 0) →
        ∀ τ₂ : ℝ, 0 ≤ τ₂ → IsLocallyAsymptoticallyStable P 0 τ₂ e) ∧
      ((∃ l : ℝ, 0 < l ∧ freqPoly P e l = 0) →
        ∃ τ₂s : ℝ, 0 < τ₂s ∧
          (∀ τ₂ : ℝ, 0 ≤ τ₂ → τ₂ < τ₂s → IsLocallyAsymptoticallyStable P 0 τ₂ e) ∧
          ∃ ω₀ : ℝ, 0 < ω₀ ∧ freqPoly P e (ω₀ ^ 2) = 0 ∧
            charFun P e τ₂s (ω₀ * Complex.I) = 0 ∧
            (∀ ξ : ℝ → ℂ, (∀ τ : ℝ, charFun P e τ (ξ τ) = 0) → ξ τ₂s = ω₀ * Complex.I →
              ContinuousAt ξ τ₂s → ∀ r : ℝ, HasDerivAt (fun τ => (ξ τ).re) r τ₂s →
                (0 < r ↔ 0 < deriv (freqPoly P e) (ω₀ ^ 2)) ∧
                (r < 0 ↔ deriv (freqPoly P e) (ω₀ ^ 2) < 0)) ∧
            ((∀ z : ℂ, z.re = 0 → charFun P e τ₂s z = 0 →
                z = ω₀ * Complex.I ∨ z = -(ω₀ * Complex.I)) →
              deriv (freqPoly P e) (ω₀ ^ 2) ≠ 0 →
              ∀ ε : ℝ, 0 < ε → ∃ τ₂ : ℝ, |τ₂ - τ₂s| < ε ∧ ∃ x : ℝ → Fin 5 → ℝ,
                IsForwardSolution P 0 τ₂ x ∧ (∃ p : ℝ, 0 < p ∧ Function.Periodic x p) ∧
                (¬ ∃ c : Fin 5 → ℝ, ∀ t : ℝ, x t = c) ∧ ∀ t : ℝ, ‖x t - e‖ < ε)))

end WantedExt.Biology.Epidemiology.WithinHostSarsCov2AceCtlWanted
