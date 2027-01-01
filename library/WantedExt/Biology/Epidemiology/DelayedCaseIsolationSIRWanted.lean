/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.MendelianRandomization
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Stability boundary for delayed case isolation in heterogeneous SIR models

Hansson, Govaert, Pates, Tegling and Soltesz study case isolation that removes from transmission,
after a delay `T`, a fraction `α` of the infectious individuals that are still infectious.

* **Homogeneous model** (their (1)–(2)). With proportions `S, I, R`, mixing parameter `β` and
  removal rate `γ`,
  `S' = -β S (I - Q)`, `I' = β S (I - Q) - γ I`, `R' = γ I`, with
  `Q(t) = α e^{-γ T} I(t - T)` the infectious and isolated proportion.
  Linearized about `(S, I, R, Q) = (1, 0, 0, 0)`, the infective equation is the closed scalar
  equation `I'(t) = (β - γ) I(t) - β α e^{-γ T} I(t - T)`; the linearized `S` and `R` equations
  only integrate `I`.
* **Heterogeneous model** (their (3), (4) and (6)–(8)). Class `i` has `N i` individuals, each
  making `k i` contacts per unit time; susceptibles `X i` and infectives `Y i` satisfy
  `X i' = -k i ξ X i` and `Y i' = k i ξ X i - γ Y i`, with force of infection per contact
  `ξ = ρ ∑ j, k j (Y j - Q j) / ∑ j, k j N j`, transmission probability per contact `ρ` and
  `Q j(t) = α e^{-γ T} Y j(t - T)`. Linearized about the all-susceptible state `X = N`, the
  infective equations are the closed system
  `Y'(t) = (M - γ I) Y(t) - α e^{-γ T} M Y(t - T)` with `M i j = ρ k i N i k j / ∑ l, k l N l`
  (`heterogeneousA₀`, `heterogeneousA₁`).

Following the source, a linear system `x'(t) = A₀ x(t) + A₁ x(t - T)` is called stable when every
root of its characteristic equation `det (s I - A₀ - A₁ e^{-s T}) = 0` has negative real part
(`CharRootsInOpenLeftHalfPlane`); the source equates this with asymptotic stability, citing
Sipahi et al. (2011), and calls a case isolation scheme stabilizing when it empties the infectious
sub-population. With mean contact rate `μ`, standard deviation `σ` and coefficient of variation
`c_v = σ / μ` of the contact rates, weighted by the class sizes, let the removal rate be `γ > 0` and
the class sizes `N i ≥ 0`. Then:

* `charRootsInOpenLeftHalfPlane_heterogeneous_iff_homogeneous` (Lemma 1): the linearized
  heterogeneous model is stable if and only if the linearized homogeneous model with mixing
  parameter `β = ρ μ (c_v² + 1)` is stable.
* `charRootsInOpenLeftHalfPlane_heterogeneous_iff_lt` (Proposition 2): let `0 ≤ α ≤ 1`, `T ≥ 0`,
  `β = ρ μ` and `h = c_v² + 1`, and suppose `β h > γ`. If `α > 0`, the linearized heterogeneous
  model is stable if and only if `T < (1 / γ) ln (α β h / (β h - γ))`; if `α = 0`, it is not
  stable.
* `exists_pos_charRootsInOpenLeftHalfPlane_heterogeneous_iff` (Corollary 3): if
  `R₀ = β / γ > 1` and `0 ≤ α < 1`, some delay `T > 0` keeps the linearized heterogeneous model
  stable if and only if `c_v² < 1 / (R₀ (1 - α)) - 1`.

The class contact rates `k i` are any real numbers here, the source's classes `k = 0, 1, …, n`
being the case of the contact rates `0, 1, …, n`. A quotient by zero is given the value zero: this
applies to `μ`, `σ` and `c_v` when all class sizes are zero, to `c_v` when `μ = 0`, and to the
entries of `M` when `∑ l, k l N l = 0`.

## References

* J. Hansson, A. Govaert, R. Pates, E. Tegling and K. Soltesz, *Limitations of time-delayed case
  isolation in heterogeneous SIR models*, arXiv:2209.09186v1 (2022), Section II, (1)–(4),
  Remark 1, (6)–(13), Lemma 1, Proposition 2 and Corollary 3; published in 2022 American Control
  Conference (ACC) (2022), 2994–2999.
* R. Sipahi, S.-I. Niculescu, C. T. Abdallah, W. Michiels and K. Gu, *Stability and
  stabilization of systems with time delay*, IEEE Control Systems Magazine 31 (2011), 38–65.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.DelayedCaseIsolationSIRWanted

open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization (weightedMean)

variable {ι : Type*} [Fintype ι]

/-! ### Linear systems with one discrete delay -/

/-- **Characteristic matrix of a linear system with one discrete delay.** For real square
matrices `A₀`, `A₁` and a delay `T`, the characteristic matrix of the system
`x'(t) = A₀ x(t) + A₁ x(t - T)` at `s ∈ ℂ` is `s I - A₀ - A₁ e^{-s T}`.

Source: J. Hansson, A. Govaert, R. Pates, E. Tegling and K. Soltesz, arXiv:2209.09186v1 (2022),
Section II.B, (12). -/
noncomputable def charMatrix [DecidableEq ι] (A₀ A₁ : Matrix ι ι ℝ) (T : ℝ) (s : ℂ) :
    Matrix ι ι ℂ :=
  s • (1 : Matrix ι ι ℂ) - A₀.map Complex.ofReal -
    Complex.exp (-(s * T)) • A₁.map Complex.ofReal

/-- **Characteristic roots in the open left half-plane.** Every root `s ∈ ℂ` of the
characteristic equation `det (s I - A₀ - A₁ e^{-s T}) = 0` of the linear system
`x'(t) = A₀ x(t) + A₁ x(t - T)` has `Re s < 0`. Hansson et al. call the system asymptotically
stable exactly when this holds, citing Sipahi et al. (2011).

Source: J. Hansson, A. Govaert, R. Pates, E. Tegling and K. Soltesz, arXiv:2209.09186v1 (2022),
Section II.B, the stability criterion stated with (12); R. Sipahi, S.-I. Niculescu,
C. T. Abdallah, W. Michiels and K. Gu, IEEE Control Systems Magazine 31 (2011), 38–65. -/
def CharRootsInOpenLeftHalfPlane [DecidableEq ι] (A₀ A₁ : Matrix ι ι ℝ) (T : ℝ) : Prop :=
  ∀ s : ℂ, (charMatrix A₀ A₁ T s).det = 0 → s.re < 0

/-! ### The contact-rate distribution -/

-- For classes `i` of `N i` individuals, each making `k i` contacts per unit time, the mean contact
-- rate `μ = (∑ i, k i N i) / ∑ i, N i` of Hansson et al., (11), is the weighted mean
-- `MathlibExt.Biology.StatisticalGenetics.MendelianRandomization.weightedMean N k`.

/-- **Standard deviation of the contact rate.** For classes `i` of `N i` individuals, each
making `k i` contacts per unit time, the standard deviation of the contact rate is
`σ = √((∑ i, (k i - μ)² N i) / ∑ i, N i)`, where `μ = (∑ i, k i N i) / ∑ i, N i` is the mean contact
rate, `weightedMean N k`.

Source: J. Hansson, A. Govaert, R. Pates, E. Tegling and K. Soltesz, arXiv:2209.09186v1 (2022),
Section II.B, the standard deviation `σ` of the number of contacts per time unit in (11). -/
noncomputable def stdContactRate (k N : ι → ℝ) : ℝ :=
  √((∑ i, (k i - weightedMean N k) ^ 2 * N i) / ∑ i, N i)

/-- **Coefficient of variation of the contact rate.** For classes `i` of `N i` individuals, each
making `k i` contacts per unit time, the coefficient of variation of the contact rate is
`c_v = σ / μ`, the standard deviation `stdContactRate k N` divided by the mean contact rate
`μ = (∑ i, k i N i) / ∑ i, N i`, that is `weightedMean N k`.

Source: J. Hansson, A. Govaert, R. Pates, E. Tegling and K. Soltesz, arXiv:2209.09186v1 (2022),
Proposition 2, `c_v = σ / μ`. -/
noncomputable def cvContactRate (k N : ι → ℝ) : ℝ :=
  stdContactRate k N / weightedMean N k

/-! ### The linearized models -/

/-- **New-infection matrix of the heterogeneous model at the all-susceptible state.** For classes
`i` of `N i` individuals, each making `k i` contacts per unit time, and transmission probability
per contact `ρ`, the matrix `M` with entries `M i j = ρ k i N i k j / ∑ l, k l N l`. About
`X = N`, new infections in class `i` arrive at rate `k i ξ N i`, with force of infection per
contact `ξ = ρ ∑ j, k j (Y j - Q j) / ∑ l, k l N l`, that is `∑ j, M i j (Y j - Q j)`.

Source: J. Hansson, A. Govaert, R. Pates, E. Tegling and K. Soltesz, arXiv:2209.09186v1 (2022),
Section II.B, (7) and (8) at `X k = N k`. -/
noncomputable def infectionMatrix (ρ : ℝ) (k N : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => ρ * k i * N i * k j / ∑ l, k l * N l

/-- **Undelayed part of the linearized heterogeneous model with delayed case isolation.** The
matrix `A₀ = M - γ I`, where `M` is the new-infection matrix `infectionMatrix ρ k N` and `γ` the
removal rate: about the all-susceptible state `X = N`, the infectives of the heterogeneous model
with delayed case isolation satisfy `Y'(t) = A₀ Y(t) + A₁ Y(t - T)`, where `A₁` is
`heterogeneousA₁ ρ γ α T k N`.

Source: J. Hansson, A. Govaert, R. Pates, E. Tegling and K. Soltesz, arXiv:2209.09186v1 (2022),
Section II.B, (6)–(8) at `X k = N k`. -/
noncomputable def heterogeneousA₀ [DecidableEq ι] (ρ γ : ℝ) (k N : ι → ℝ) : Matrix ι ι ℝ :=
  infectionMatrix ρ k N - γ • (1 : Matrix ι ι ℝ)

/-- **Delayed part of the linearized heterogeneous model with delayed case isolation.** The
matrix `A₁ = -α e^{-γ T} M`, where `M` is the new-infection matrix `infectionMatrix ρ k N`, `γ`
the removal rate, `α` the isolated fraction and `T` the isolation delay: the isolated infectives
`Q i(t) = α e^{-γ T} Y i(t - T)` of each class are removed from transmission, so about `X = N`
the infectives satisfy `Y'(t) = A₀ Y(t) + A₁ Y(t - T)`, where `A₀` is `heterogeneousA₀ ρ γ k N`.

Source: J. Hansson, A. Govaert, R. Pates, E. Tegling and K. Soltesz, arXiv:2209.09186v1 (2022),
Section II.B, (6)–(8) at `X k = N k`. -/
noncomputable def heterogeneousA₁ (ρ γ α T : ℝ) (k N : ι → ℝ) : Matrix ι ι ℝ :=
  (-(α * Real.exp (-(γ * T)))) • infectionMatrix ρ k N

/-- **Undelayed part of the linearized homogeneous model with delayed case isolation.** The
`1 × 1` matrix `β - γ`, for mixing parameter `β` and removal rate `γ`: linearized about
`(S, I, R, Q) = (1, 0, 0, 0)`, the infective equation `I' = β S (I - Q) - γ I` with
`Q(t) = α e^{-γ T} I(t - T)` becomes `I'(t) = (β - γ) I(t) - β α e^{-γ T} I(t - T)`, whose
delayed part is `homogeneousA₁ β γ α T`.

Source: J. Hansson, A. Govaert, R. Pates, E. Tegling and K. Soltesz, arXiv:2209.09186v1 (2022),
Section II, (1) and (2), and Section II.B, (13). -/
def homogeneousA₀ (β γ : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ => β - γ

/-- **Delayed part of the linearized homogeneous model with delayed case isolation.** The
`1 × 1` matrix `-β α e^{-γ T}`, for mixing parameter `β`, removal rate `γ`, isolated fraction `α`
and isolation delay `T`: linearized about `(S, I, R, Q) = (1, 0, 0, 0)`, the infective equation
of the homogeneous model is `I'(t) = (β - γ) I(t) - β α e^{-γ T} I(t - T)`, whose undelayed
part is `homogeneousA₀ β γ`.

Source: J. Hansson, A. Govaert, R. Pates, E. Tegling and K. Soltesz, arXiv:2209.09186v1 (2022),
Section II, (1) and (2), and Section II.B, (13). -/
noncomputable def homogeneousA₁ (β γ α T : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ => -(β * α * Real.exp (-(γ * T)))

/-! ### Statements -/

/-- **Equivalence of the heterogeneous and homogeneous stability conditions.** Let `γ > 0` and
let the class sizes `N i` be nonnegative. For every transmission probability per contact `ρ`,
contact rates `k i`, isolated fraction `α` and delay `T`, every root of the characteristic
equation of the linearized heterogeneous model with delayed case isolation
(`heterogeneousA₀ ρ γ k N`, `heterogeneousA₁ ρ γ α T k N`) has negative real part if and only if
every root of the characteristic equation of the linearized homogeneous model
(`homogeneousA₀ β γ`, `homogeneousA₁ β γ α T`) with mixing parameter `β = ρ μ (c_v² + 1)` has
negative real part, where `μ = (∑ i, k i N i) / ∑ i, N i` (`weightedMean N k`) and `c_v`
(`cvContactRate k N`) are the mean and the coefficient of variation of the contact rates, with
quotients by zero given the value zero. The source takes `0 ≤ α ≤ 1` and `T ≥ 0`; the equivalence
needs neither.

Source: J. Hansson, A. Govaert, R. Pates, E. Tegling and K. Soltesz, arXiv:2209.09186v1 (2022),
Section II.B, Lemma 1, with the derivation (9)–(13) before it. -/
theorem_wanted charRootsInOpenLeftHalfPlane_heterogeneous_iff_homogeneous [DecidableEq ι]
    {ρ γ α T : ℝ} {k N : ι → ℝ} (hγ : 0 < γ) (hN : ∀ i, 0 ≤ N i) :
    CharRootsInOpenLeftHalfPlane (heterogeneousA₀ ρ γ k N) (heterogeneousA₁ ρ γ α T k N) T ↔
      CharRootsInOpenLeftHalfPlane
        (homogeneousA₀ (ρ * weightedMean N k * (cvContactRate k N ^ 2 + 1)) γ)
        (homogeneousA₁ (ρ * weightedMean N k * (cvContactRate k N ^ 2 + 1)) γ α T) T

/-- **Stability boundary for delayed case isolation under contact heterogeneity.** Let `γ > 0`,
`0 ≤ α ≤ 1`, `T ≥ 0` and let the class sizes `N i` be nonnegative. Write `β = ρ μ` and
`h = c_v² + 1`, where `μ = (∑ i, k i N i) / ∑ i, N i` (`weightedMean N k`) and `c_v`
(`cvContactRate k N`) are the mean and the coefficient of variation of the contact rates, and
suppose `β h > γ`. For `α > 0`, every root of the characteristic equation of the linearized
heterogeneous model with delayed case isolation (`heterogeneousA₀ ρ γ k N`,
`heterogeneousA₁ ρ γ α T k N`) has negative real part if and only if
`T < (1 / γ) ln (α β h / (β h - γ))`. For `α = 0` the logarithm is undefined and some root has
nonnegative real part for every `T ≥ 0`; the Lean statement covers this case because
`Real.log 0 = 0` makes its inequality `T < 0`.

Source: J. Hansson, A. Govaert, R. Pates, E. Tegling and K. Soltesz, arXiv:2209.09186v1 (2022),
Section II.C, Proposition 2. -/
theorem_wanted charRootsInOpenLeftHalfPlane_heterogeneous_iff_lt [DecidableEq ι]
    {ρ γ α T β h : ℝ} {k N : ι → ℝ} (hγ : 0 < γ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hT : 0 ≤ T)
    (hN : ∀ i, 0 ≤ N i) (hβ : β = ρ * weightedMean N k) (hh : h = cvContactRate k N ^ 2 + 1)
    (hβh : γ < β * h) :
    CharRootsInOpenLeftHalfPlane (heterogeneousA₀ ρ γ k N) (heterogeneousA₁ ρ γ α T k N) T ↔
      T < 1 / γ * Real.log (α * β * h / (β * h - γ))

/-- **Largest contact heterogeneity compatible with a positive isolation delay.** Let `γ > 0`,
`0 ≤ α < 1` and let the class sizes `N i` be nonnegative, and let `R₀ = ρ μ / γ`, where
`μ = (∑ i, k i N i) / ∑ i, N i` is the mean contact rate `weightedMean N k`, satisfy `R₀ > 1`. Then
some delay `T > 0` makes every root of the characteristic equation of the linearized heterogeneous
model with delayed case isolation (`heterogeneousA₀ ρ γ k N`, `heterogeneousA₁ ρ γ α T k N`) have
negative real part if and only if `c_v² < 1 / (R₀ (1 - α)) - 1`, where `c_v` is the coefficient of
variation `cvContactRate k N` of the contact rates.

Source: J. Hansson, A. Govaert, R. Pates, E. Tegling and K. Soltesz, arXiv:2209.09186v1 (2022),
Section II.C, Corollary 3. -/
theorem_wanted exists_pos_charRootsInOpenLeftHalfPlane_heterogeneous_iff [DecidableEq ι]
    {ρ γ α R₀ : ℝ} {k N : ι → ℝ} (hγ : 0 < γ) (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hN : ∀ i, 0 ≤ N i) (hR₀ : R₀ = ρ * weightedMean N k / γ) (hR₀1 : 1 < R₀) :
    (∃ T > 0, CharRootsInOpenLeftHalfPlane (heterogeneousA₀ ρ γ k N)
        (heterogeneousA₁ ρ γ α T k N) T) ↔
      cvContactRate k N ^ 2 < 1 / (R₀ * (1 - α)) - 1

end WantedExt.Biology.Epidemiology.DelayedCaseIsolationSIRWanted
