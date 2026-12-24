/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Set.Card
public import MathlibExt.Analysis.ODE.LocalExponentialStability
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sterile insect releases with re-mating and residual fertility

A pest population has immature stages `A` (larvae and pupae), wild males `M` and females that
are once mated with a fertile male (`F_W`) or with a sterile male (`F_S`) and twice mated
(`F_WW`, `F_WS`, `F_SW`; `F_SS` and the sterile males `M_S` are not needed below). Re-mating
occurs at the rates `δ` (for `F_W`) and `δ_S ≥ δ` (for `F_S`). Without sterile males the
four-state system `(A, M, F_W, F_WW)` is the *wild model* (`Params.wildField`); with sterile males
released at the rate `Λ` (so that their number is `M_S* = Λ / μ_S`), a fraction `ε` of whom are
fertile (the residual fertility), the seven-state system `(A, M, F_W, F_S, F_WW, F_WS, F_SW)` is
the *release model* (`Params.releaseField`).

## Main definitions

* `Params`: the positive parameters, with `0 ≤ δ ≤ δ_S` and `0 < r < 1`.
* `Params.basicOffspring`, `Params.singleMatedOffspring`: `ℛ(δ)` and `𝒩(δ)`.
* `Params.wildField`, `Params.wildEquilibrium`, `Params.releaseField`, `Params.IsWildSolution`,
  `Params.IsReleaseSolution`, `Params.IsPositiveEquilibrium`: the two systems, their solutions and
  the positive equilibria of the release model.
* `Params.rematingTerm`, `Params.epsMax`: the term `F(δ, δ_S)` and the residual fertility ceiling
  `ε_max`.
* `IsLocallyAsymptoticallyStableOn`, `IsGloballyAsymptoticallyStableOn`: stability of an
  equilibrium relative to a set of states.

## Main results

* `Params.basicOffspring_eq`: `ℛ(δ) = 𝒩(δ) (1 + b_WW δ / (b_W μ_{F,WW}))`.
* `Params.singleMatedOffspring_le`: `𝒩(δ) ≤ ℛ(δ)`.
* `Params.wildField_wildEquilibrium`: the vector field of the wild model vanishes at the positive
  equilibrium of the source.
* `Params.epsMax_of_no_remating`: without re-mating `ε_max = 1 / ℛ(0)`.

## References

* Y. Dumont and C. F. Oliva, *On the impact of re-mating and residual fertility on the Sterile
  Insect Technique efficacy: case study with the medfly, Ceratitis capitata*, PLoS Computational
  Biology (2024), <https://doi.org/10.1371/journal.pcbi.1012052> (PMC11098522): systems (1)–(3),
  the numbers `ℛ` and `𝒩` (4)–(5), Remark 1, Lemma 1 and the set `E₇` after it, Theorem 1 with
  its equilibrium (6)–(9), Eqs. (10)–(11), Lemma 2, Remark 2, Proposition 1 and Theorem 2.
-/

@[expose] public section

open Filter Topology Set
open MathlibExt.Analysis.ODE (IsForwardSolution)

namespace Domains.Biology.Ecology.SterileInsectRemating

/-- The **parameters** of the model: the carrying capacity `K` of the immature stages, their
maturation rate `νA` and death rate `μA`, the female sex ratio `r ∈ (0, 1)`, the death rates `μM`
of wild males, `μF` of once-mated females (and of females mated twice with sterile males),
`μFWW`, `μFWS`, `μFSW` of the twice-mated fertile classes, the egg-laying rates `bW`, `bWW`,
`bWS`, `bSW` of the fertile female classes, the death rate `μS` of sterile males and their
competitiveness `γ`, and the re-mating rates `δ` of the once-mated fertile females and `δS ≥ δ` of
the sterile-mated females; all positive except `δ`.

Source: Dumont–Oliva (2024), Table 1. -/
structure Params where
  /-- Carrying capacity of the immature stages. -/
  K : ℝ
  /-- Maturation rate of the immature stages. -/
  νA : ℝ
  /-- Death rate of the immature stages. -/
  μA : ℝ
  /-- Female sex ratio. -/
  r : ℝ
  /-- Death rate of wild males. -/
  μM : ℝ
  /-- Death rate of once-mated females. -/
  μF : ℝ
  /-- Death rate of females mated twice with fertile males. -/
  μFWW : ℝ
  /-- Death rate of females mated with a fertile and then a sterile male. -/
  μFWS : ℝ
  /-- Death rate of females mated with a sterile and then a fertile male. -/
  μFSW : ℝ
  /-- Egg-laying rate of the once-mated fertile females. -/
  bW : ℝ
  /-- Egg-laying rate of the females mated twice with fertile males. -/
  bWW : ℝ
  /-- Egg-laying rate of the females mated with a fertile and then a sterile male. -/
  bWS : ℝ
  /-- Egg-laying rate of the females mated with a sterile and then a fertile male. -/
  bSW : ℝ
  /-- Death rate of sterile males. -/
  μS : ℝ
  /-- Competitiveness of sterile males. -/
  γ : ℝ
  /-- Re-mating rate of the once-mated fertile females. -/
  δ : ℝ
  /-- Re-mating rate of the sterile-mated females. -/
  δS : ℝ
  /-- The carrying capacity is positive. -/
  K_pos : 0 < K
  /-- The maturation rate is positive. -/
  νA_pos : 0 < νA
  /-- The death rate of the immature stages is positive. -/
  μA_pos : 0 < μA
  /-- The sex ratio is positive. -/
  r_pos : 0 < r
  /-- The sex ratio is less than one. -/
  r_lt_one : r < 1
  /-- The death rate of wild males is positive. -/
  μM_pos : 0 < μM
  /-- The death rate of once-mated females is positive. -/
  μF_pos : 0 < μF
  /-- The death rate of the `F_WW` females is positive. -/
  μFWW_pos : 0 < μFWW
  /-- The death rate of the `F_WS` females is positive. -/
  μFWS_pos : 0 < μFWS
  /-- The death rate of the `F_SW` females is positive. -/
  μFSW_pos : 0 < μFSW
  /-- The egg-laying rate of the `F_W` females is positive. -/
  bW_pos : 0 < bW
  /-- The egg-laying rate of the `F_WW` females is positive. -/
  bWW_pos : 0 < bWW
  /-- The egg-laying rate of the `F_WS` females is positive. -/
  bWS_pos : 0 < bWS
  /-- The egg-laying rate of the `F_SW` females is positive. -/
  bSW_pos : 0 < bSW
  /-- The death rate of sterile males is positive. -/
  μS_pos : 0 < μS
  /-- The competitiveness is positive. -/
  γ_pos : 0 < γ
  /-- The re-mating rate is nonnegative. -/
  δ_nonneg : 0 ≤ δ
  /-- Sterile-mated females re-mate at least as fast. -/
  δ_le_δS : δ ≤ δS

/-- The equilibrium `x₀` of `x' = f x` is **Lyapunov stable relative to the set of states `S`**:
for every `η > 0` there is `δ > 0` such that every forward solution that starts in `S` within `δ`
of `x₀` stays within `η` of `x₀` for all `t ≥ 0`. This is `MathlibExt.Analysis.ODE.IsLyapunovStable`
with the initial states restricted to `S`. -/
def IsLyapunovStableOn {k : ℕ} (f : (Fin k → ℝ) → Fin k → ℝ) (S : Set (Fin k → ℝ))
    (x₀ : Fin k → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℝ → Fin k → ℝ, IsForwardSolution f z → z 0 ∈ S →
    ‖z 0 - x₀‖ < δ → ∀ t : ℝ, 0 ≤ t → ‖z t - x₀‖ < η

/-- The equilibrium `x₀` of `x' = f x` is **locally asymptotically stable relative to the set of
states `S`**: `x₀ ∈ S`, `f x₀ = 0`, it is Lyapunov stable relative to `S`, and every solution that
starts in `S` close enough to `x₀` converges to `x₀`. -/
def IsLocallyAsymptoticallyStableOn {k : ℕ} (f : (Fin k → ℝ) → Fin k → ℝ)
    (S : Set (Fin k → ℝ)) (x₀ : Fin k → ℝ) : Prop :=
  x₀ ∈ S ∧ f x₀ = 0 ∧ IsLyapunovStableOn f S x₀ ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ z : ℝ → Fin k → ℝ, IsForwardSolution f z → z 0 ∈ S → ‖z 0 - x₀‖ < δ →
      Tendsto z atTop (𝓝 x₀)

/-- The equilibrium `x₀` of `x' = f x` is **globally asymptotically stable relative to the set of
states `S`**: it is locally asymptotically stable relative to `S` and every solution that starts
in `S` converges to `x₀`. -/
def IsGloballyAsymptoticallyStableOn {k : ℕ} (f : (Fin k → ℝ) → Fin k → ℝ)
    (S : Set (Fin k → ℝ)) (x₀ : Fin k → ℝ) : Prop :=
  IsLocallyAsymptoticallyStableOn f S x₀ ∧
    ∀ z : ℝ → Fin k → ℝ, IsForwardSolution f z → z 0 ∈ S → Tendsto z atTop (𝓝 x₀)

namespace Params

variable (p : Params)

/-- The **basic offspring number**
`ℛ(δ) = b_W r νA / ((νA + μA)(μF + δ)) + δ / (μF + δ) · b_WW r νA / (μ_{F,WW} (νA + μA))`.

Source: Dumont–Oliva (2024), the number `ℛ(δ)`, Eq. (4). -/
noncomputable def basicOffspring : ℝ :=
  p.bW * p.r * p.νA / ((p.νA + p.μA) * (p.μF + p.δ)) +
    p.δ / (p.μF + p.δ) * (p.bWW * p.r * p.νA / (p.μFWW * (p.νA + p.μA)))

/-- The **offspring number of single-mated females** `𝒩(δ) = b_W r νA / ((νA + μA)(μF + δ))`.

Source: Dumont–Oliva (2024), the number `𝒩(δ)`, Eq. (5). -/
noncomputable def singleMatedOffspring : ℝ :=
  p.bW * p.r * p.νA / ((p.νA + p.μA) * (p.μF + p.δ))

/-- **`ℛ(δ) = 𝒩(δ) (1 + b_WW δ / (b_W μ_{F,WW}))`.**

Source: Dumont–Oliva (2024), equation (4). -/
theorem basicOffspring_eq :
    p.basicOffspring = p.singleMatedOffspring * (1 + p.bWW / p.bW * (p.δ / p.μFWW)) := by
  have h1 := p.μF_pos
  have h2 := p.δ_nonneg
  have h3 := p.νA_pos
  have h4 := p.μA_pos
  have h5 := p.bW_pos
  have h6 := p.μFWW_pos
  unfold basicOffspring singleMatedOffspring
  field_simp

/-- **`𝒩(δ) ≤ ℛ(δ)`.**

Source: Dumont–Oliva (2024), Remark 1. -/
theorem singleMatedOffspring_le : p.singleMatedOffspring ≤ p.basicOffspring := by
  rw [p.basicOffspring_eq]
  have hN : 0 ≤ p.singleMatedOffspring := by
    have := p.μF_pos
    have := p.δ_nonneg
    have := p.νA_pos
    have := p.μA_pos
    have := p.bW_pos
    have := p.r_pos
    unfold singleMatedOffspring
    positivity
  have : 0 ≤ p.bWW / p.bW * (p.δ / p.μFWW) := by
    have := p.bWW_pos
    have := p.bW_pos
    have := p.μFWW_pos
    have := p.δ_nonneg
    positivity
  nlinarith

/-- **Vector field of the wild model** at the state `x = (A, M, F_W, F_WW)`:
`(b_W F_W + b_WW F_WW)(1 - A / K) - (νA + μA) A`, `(1 - r) νA A - μM M`,
`r νA A - (δ + μF) F_W` and `δ F_W - μ_{F,WW} F_WW`.

Source: Dumont–Oliva (2024), system (3). -/
noncomputable def wildField (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![(p.bW * x 2 + p.bWW * x 3) * (1 - x 0 / p.K) - (p.νA + p.μA) * x 0,
    (1 - p.r) * p.νA * x 0 - p.μM * x 1,
    p.r * p.νA * x 0 - (p.δ + p.μF) * x 2,
    p.δ * x 2 - p.μFWW * x 3]

/-- The immature density `A* = (1 - 1 / ℛ) K` of the positive equilibrium of the wild model.

Source: Dumont–Oliva (2024), Theorem 1. -/
noncomputable def wildA : ℝ :=
  (1 - 1 / p.basicOffspring) * p.K

/-- The density `F_W* = r νA / (δ + μF) · A*` of the positive equilibrium of the wild model.

Source: Dumont–Oliva (2024), Theorem 1. -/
noncomputable def wildFW : ℝ :=
  p.r * p.νA / (p.δ + p.μF) * p.wildA

/-- **The positive equilibrium of the wild model** when `ℛ > 1`:
`A* = (1 - 1 / ℛ) K`, `M* = (1 - r) νA / μM · A*`, `F_W* = r νA / (δ + μF) · A*` and
`F_WW* = δ / μ_{F,WW} · F_W*`.

Source: Dumont–Oliva (2024), Theorem 1, equations (6)–(9). -/
noncomputable def wildEquilibrium : Fin 4 → ℝ :=
  ![p.wildA, (1 - p.r) * p.νA / p.μM * p.wildA, p.wildFW, p.δ / p.μFWW * p.wildFW]

theorem basicOffspring_pos : 0 < p.basicOffspring := by
  have := p.singleMatedOffspring_le
  have hN : 0 < p.singleMatedOffspring := by
    have := p.μF_pos
    have := p.δ_nonneg
    have := p.νA_pos
    have := p.μA_pos
    have := p.bW_pos
    have := p.r_pos
    unfold singleMatedOffspring
    positivity
  linarith

/-- The wild model has the equilibrium of `wildEquilibrium`: the vector field vanishes there.

Source: Dumont–Oliva (2024), Theorem 1 (derived here). -/
theorem wildField_wildEquilibrium : p.wildField p.wildEquilibrium = 0 := by
  have hR := p.basicOffspring_pos
  have h1 := p.μF_pos
  have h2 := p.δ_nonneg
  have h3 := p.νA_pos
  have h4 := p.μA_pos
  have h5 := p.μM_pos
  have h6 := p.μFWW_pos
  have h7 := p.K_pos
  have key : (p.bW + p.bWW * (p.δ / p.μFWW)) * (p.r * p.νA / (p.δ + p.μF)) =
      p.basicOffspring * (p.νA + p.μA) := by
    unfold basicOffspring
    field_simp
    ring
  have hA : 1 - p.wildA / p.K = 1 / p.basicOffspring := by
    unfold wildA
    field_simp
    ring
  have e0 : p.wildEquilibrium 0 = p.wildA := rfl
  have e1 : p.wildEquilibrium 1 = (1 - p.r) * p.νA / p.μM * p.wildA := rfl
  have e2 : p.wildEquilibrium 2 = p.wildFW := rfl
  have e3 : p.wildEquilibrium 3 = p.δ / p.μFWW * p.wildFW := rfl
  have hFW : p.wildFW = p.r * p.νA / (p.δ + p.μF) * p.wildA := rfl
  have f0 : ∀ x, p.wildField x 0 =
      (p.bW * x 2 + p.bWW * x 3) * (1 - x 0 / p.K) - (p.νA + p.μA) * x 0 := fun x => rfl
  have f1 : ∀ x, p.wildField x 1 = (1 - p.r) * p.νA * x 0 - p.μM * x 1 := fun x => rfl
  have f2 : ∀ x, p.wildField x 2 = p.r * p.νA * x 0 - (p.δ + p.μF) * x 2 := fun x => rfl
  have f3 : ∀ x, p.wildField x 3 = p.δ * x 2 - p.μFWW * x 3 := fun x => rfl
  ext i
  fin_cases i
  · change p.wildField p.wildEquilibrium 0 = 0
    rw [f0, e0, e2, e3, hA, hFW]
    have : (p.bW * (p.r * p.νA / (p.δ + p.μF) * p.wildA) +
        p.bWW * (p.δ / p.μFWW * (p.r * p.νA / (p.δ + p.μF) * p.wildA))) =
        p.wildA * ((p.bW + p.bWW * (p.δ / p.μFWW)) * (p.r * p.νA / (p.δ + p.μF))) := by
      ring
    rw [this, key]
    field_simp
    ring
  · change p.wildField p.wildEquilibrium 1 = 0
    rw [f1, e0, e1]
    field_simp
    ring
  · change p.wildField p.wildEquilibrium 2 = 0
    rw [f2, e0, e2, hFW]
    field_simp
    ring
  · change p.wildField p.wildEquilibrium 3 = 0
    rw [f3, e2, e3]
    field_simp
    ring

/-- The strength `γ M_S* = γ Λ / μS` of the sterile males at their equilibrium number
`M_S* = Λ / μS` for the release rate `Λ`.

Source: Dumont–Oliva (2024), system (2). -/
noncomputable def sterileStrength (Λ : ℝ) : ℝ :=
  p.γ * (Λ / p.μS)

/-- **Vector field of the release model** (system (2)) with the residual fertility `ε` and the
release rate `Λ`, at the state `x = (A, M, F_W, F_S, F_WW, F_WS, F_SW)`, with the sterile males at
their equilibrium number `M_S* = Λ / μS` and `S = γ M_S*`:
`(b_W F_W + b_WW F_WW + b_SW F_SW + b_WS F_WS)(1 - A / K) - (νA + μA) A`,
`(1 - r) νA A - μM M`,
`r νA (M + ε S) / (M + S) A - (δ + μF) F_W`,
`r νA (1 - ε) S / (M + S) A - (δS + μF) F_S`,
`δ (M + ε S) / (M + S) F_W - μ_{F,WW} F_WW`,
`δ (1 - ε) S / (M + S) F_W - μ_{F,WS} F_WS` and
`δS (M + ε S) / (M + S) F_S - μ_{F,SW} F_SW`, with a quotient by `0` read as `0`.

Source: Dumont–Oliva (2024), system (2). -/
noncomputable def releaseField (ε Λ : ℝ) (x : Fin 7 → ℝ) : Fin 7 → ℝ :=
  ![(p.bW * x 2 + p.bWW * x 4 + p.bSW * x 6 + p.bWS * x 5) * (1 - x 0 / p.K) -
      (p.νA + p.μA) * x 0,
    (1 - p.r) * p.νA * x 0 - p.μM * x 1,
    p.r * p.νA * ((x 1 + ε * p.sterileStrength Λ) / (x 1 + p.sterileStrength Λ)) * x 0 -
      (p.δ + p.μF) * x 2,
    p.r * p.νA * (((1 - ε) * p.sterileStrength Λ) / (x 1 + p.sterileStrength Λ)) * x 0 -
      (p.δS + p.μF) * x 3,
    p.δ * ((x 1 + ε * p.sterileStrength Λ) / (x 1 + p.sterileStrength Λ)) * x 2 -
      p.μFWW * x 4,
    p.δ * (((1 - ε) * p.sterileStrength Λ) / (x 1 + p.sterileStrength Λ)) * x 2 -
      p.μFWS * x 5,
    p.δS * ((x 1 + ε * p.sterileStrength Λ) / (x 1 + p.sterileStrength Λ)) * x 3 -
      p.μFSW * x 6]

/-- The **state space of the wild model**: `{A ≤ K} ⊂ ℝ₊⁴`.

Source: Dumont–Oliva (2024), Theorem 1. -/
def wildStates : Set (Fin 4 → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ x 0 ≤ p.K}

/-- The **state space of the release model**: `{A ≤ K} ⊂ ℝ₊⁷`.

Source: Dumont–Oliva (2024), Lemma 1 and the set `E₇` defined after it. -/
def releaseStates : Set (Fin 7 → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ x 0 ≤ p.K}

/-- The **positive equilibria** of the release model with the residual fertility `ε` and the
release rate `Λ`: the states of `{A ≤ K} ⊂ ℝ₊⁷` with `A > 0` (then also `M > 0`) at which the vector
field vanishes. The classes of twice-mated females vanish at such an equilibrium when `δ = 0` or
`δS = 0`.

Source: Dumont–Oliva (2024), Proposition 1. -/
def positiveEquilibria (ε Λ : ℝ) : Set (Fin 7 → ℝ) :=
  {x | x ∈ p.releaseStates ∧ 0 < x 0 ∧ p.releaseField ε Λ x = 0}

/-- The term `F(δ, δS) = δ (b_WW / μ_{F,WW} - b_WS / μ_{F,WS}) -
δS (b_SW / μ_{F,SW}) (δ + μF) / (δS + μF)`; re-mating is neutral or beneficial for the release if
`F ≥ 0` and harmful if `F < 0`.

Source: Dumont–Oliva (2024), equation (11). -/
noncomputable def rematingTerm : ℝ :=
  p.δ * (p.bWW / p.μFWW - p.bWS / p.μFWS) -
    p.δS * (p.bSW / p.μFSW) * ((p.δ + p.μF) / (p.δS + p.μF))

/-- The denominator term
`G = 1 + (δS / μ_{F,SW}) (b_SW / b_W) (δ + μF) / (δS + μF) + (δ / μ_{F,WS}) (b_WS / b_W)` of
`ε_max`.

Source: Dumont–Oliva (2024), equation (10). -/
noncomputable def epsDenominator : ℝ :=
  1 + p.δS / p.μFSW * (p.bSW / p.bW) * ((p.δ + p.μF) / (p.δS + p.μF)) +
    p.δ / p.μFWS * (p.bWS / p.bW)

/-- The **residual fertility ceiling**
`ε_max = 2 / (𝒩(δ) G (1 + √(1 + 4 F(δ, δS) / (𝒩(δ) b_W G²))))`, with `G = epsDenominator` and
`F = rematingTerm`: the closed form (10) of the source.

Source: Dumont–Oliva (2024), equation (10). -/
-- For `ℛ(δ) > 1` this is the unique root in `(0, 1)` of `𝒩(δ) (G ε + F ε² / b_W) = 1`.
noncomputable def epsMax : ℝ :=
  2 / p.singleMatedOffspring *
    (1 / (p.epsDenominator *
      (Real.sqrt (1 + 4 / p.singleMatedOffspring * (1 / p.bW) * p.rematingTerm /
        p.epsDenominator ^ 2) + 1)))

/-- **Without re-mating `ε_max = 1 / ℛ(0)`**, so that `ε ℛ(0) < 1` is the condition `ε < ε_max`.

Source: Dumont–Oliva (2024), Remark 2 (derived here). -/
theorem epsMax_of_no_remating (h0 : p.δ = 0) (h1 : p.δS = 0) :
    p.epsMax = 1 / p.basicOffspring := by
  have hN : p.basicOffspring = p.singleMatedOffspring := by
    rw [p.basicOffspring_eq, h0]
    simp
  have hNpos : 0 < p.singleMatedOffspring := by
    have := p.μF_pos
    have := p.νA_pos
    have := p.μA_pos
    have := p.bW_pos
    have := p.r_pos
    unfold singleMatedOffspring
    rw [h0]
    positivity
  have hG : p.epsDenominator = 1 := by
    unfold epsDenominator
    rw [h0, h1]
    simp
  have hF : p.rematingTerm = 0 := by
    unfold rematingTerm
    rw [h0, h1]
    simp
  unfold epsMax
  rw [hN, hG, hF]
  simp only [mul_zero, add_zero, Real.sqrt_one, one_mul, one_pow, div_one]
  have := hNpos.ne'
  field_simp
  norm_num

end Params

end Domains.Biology.Ecology.SterileInsectRemating
