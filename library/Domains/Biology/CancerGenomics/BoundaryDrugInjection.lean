/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl
public import MathlibExt.Analysis.PDE.NeumannCylinder
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tumour elimination and optimal boundary drug injection in a reaction–diffusion model

The chemotherapy model of Morgan, Tang and Yin. On a bounded domain `Ω ⊆ ℝⁿ` with boundary `S`,
the densities `N`, `T`, `I` of normal, tumour and immune cells and the drug concentration `U`
solve the quasilinear system (3),
`∂ₜZ = ∇ · (dᵢ(x, t, Z) ∇Z) + Fᵢ(N, T, I, U)` for `Z ∈ {N, T, I, U}`,
with the reaction terms (4)

* `F₁ = r₁ N (1 - b₁ N) - c₄ T N - a₃ (1 - e^{-U}) N`,
* `F₂ = r₂ T (1 - b₂ T) - c₂ I T - c₃ T N - a₂ (1 - e^{-U}) T`,
* `F₃ = r₃ I (1 - b₃ I) + s + ρ I T / (α + T) - c₁ I T - k₁ I - a₁ (1 - e^{-U}) I`,
* `F₄ = -k₂ U`,

no-flux conditions for the three cell densities, and the drug injected through the boundary at
the rate `v`, switched off by a `C¹` Heaviside-type function `H` when normal cells fall below
the level `a₀`: `d₄ ∂_ν U = v H(N - a₀)` on `S × (0, ∞)` (5).

Contents: the reaction terms and the pointwise inequalities on them that the source's comparison
arguments use, each under the sign conditions its statement lists; the Heaviside-type switch and
its range; the comparison function of the immune lower bound; the weak formulation
(Definition 2.1); the hypotheses (H1)–(H4); the bound on the inputs of (H2) and the input decay
of (H5); the admissible injection rates, the cost functional and the mass constraints of the
optimal control problem (P); and the linearized system (16)–(17) as the source prints it, which has
no term for the change of the diffusivities with the density.

## Conventions

* Space-time functions are curried, `ℝ → ℝⁿ → ℝ` (time first), as in
  `Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl`, whose measures `cylMeasure`
  and `lateralMeasure` (on `Q = (0, τ) × Ω` and on `Σ = (0, τ) × S`, the latter built from the
  normalized surface measure `surfaceMeasure`) and whose function classes `IsH1`, `IsTrace`,
  `IsTimeTest`, `IsL2H1`, `IsL2H1Trace` and `IsContL2` are used here.
* The densities are indexed `0, 1, 2, 3` for `N, T, I, U`: `d i` is the diffusivity of the `i`-th
  density, `r i` (`i = 0, 1, 2`) the growth coefficient of the `i`-th cell type, and a state point
  `w : Fin 4 → ℝ` lists `(N, T, I, U)`.
* Weak equations are tested against products `θ(t) ζ(x)` with `θ ∈ C_c^∞((0, τ))` and
  `ζ ∈ H¹(Ω)` with boundary trace `ζΓ`, the time derivative moved onto `θ`. Initial values are
  values of the `L²(Ω)`-continuous representative, which also fixes `Z(t)` for every time `t`.
* The recruitment term `ρ I T / (α + T)` uses Lean's division, so it is `0` when `α + T = 0`.
* Integrals are Lebesgue integrals, `0` for a non-integrable integrand.

## References

* J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
  Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024): the system
  (3)–(5) and the hypotheses (H1)–(H4) of Section 2, Definition 2.1, Theorem 2.3 with its proof,
  Proposition 2.4, (H5) and the proof of Theorem 2.7 with the immune lower bound (12), the
  admissible set, cost and constraint (15) of Section 3, the problem (P), and the linearized
  system (16)–(17) of Theorem 3.3.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder (IsSmoothBoundedDomain)
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl
  (cylMeasure lateralMeasure IsH1 IsTrace IsTimeTest IsL2H1 IsL2H1Trace IsContL2)

@[expose] public section

namespace Domains.Biology.CancerGenomics.BoundaryDrugInjection

/-! ### Reaction terms -/

/-- **Rate constants of the cell–drug interaction.** The constants of the reaction terms (4): the
drug kill rates `a₁`, `a₂`, `a₃` of immune, tumour and normal cells; the reciprocal carrying
capacities `b₁`, `b₂`, `b₃` of normal, tumour and immune cells; the interaction rates `c₁`
(immune cells lost to tumour cells), `c₂` (tumour cells killed by immune cells), `c₃` (tumour
cells lost to normal cells) and `c₄` (normal cells lost to tumour cells); the immune death rate
`k₁`; and the constants `α`, `ρ` of the immune recruitment term `ρ I T / (α + T)`.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), Section 2,
(4). -/
structure Rates where
  /-- The drug kill rate `a₁` of immune cells. -/
  a₁ : ℝ
  /-- The drug kill rate `a₂` of tumour cells. -/
  a₂ : ℝ
  /-- The drug kill rate `a₃` of normal cells. -/
  a₃ : ℝ
  /-- The reciprocal carrying capacity `b₁` of normal cells. -/
  b₁ : ℝ
  /-- The reciprocal carrying capacity `b₂` of tumour cells. -/
  b₂ : ℝ
  /-- The reciprocal carrying capacity `b₃` of immune cells. -/
  b₃ : ℝ
  /-- The rate `c₁` at which immune cells are lost to tumour cells. -/
  c₁ : ℝ
  /-- The rate `c₂` at which immune cells kill tumour cells. -/
  c₂ : ℝ
  /-- The rate `c₃` at which tumour cells are lost to normal cells. -/
  c₃ : ℝ
  /-- The rate `c₄` at which normal cells are lost to tumour cells. -/
  c₄ : ℝ
  /-- The death rate `k₁` of immune cells. -/
  k₁ : ℝ
  /-- The half-saturation constant `α` of immune recruitment. -/
  α : ℝ
  /-- The maximal immune recruitment rate `ρ`. -/
  ρ : ℝ

/-- **Positive rate constants.** Every constant of `Rates` is positive: the constants
`a₁, a₂, a₃, c₁, c₂, c₃, c₄, k₁, α, ρ` as in (H4), and `b₁, b₂, b₃`, so that the carrying
capacities `1 / bᵢ` of (4) are positive.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), Section 2,
(4) and (H4). -/
structure Rates.IsPositive (P : Rates) : Prop where
  /-- `a₁ > 0`. -/
  a₁_pos : 0 < P.a₁
  /-- `a₂ > 0`. -/
  a₂_pos : 0 < P.a₂
  /-- `a₃ > 0`. -/
  a₃_pos : 0 < P.a₃
  /-- `b₁ > 0`. -/
  b₁_pos : 0 < P.b₁
  /-- `b₂ > 0`. -/
  b₂_pos : 0 < P.b₂
  /-- `b₃ > 0`. -/
  b₃_pos : 0 < P.b₃
  /-- `c₁ > 0`. -/
  c₁_pos : 0 < P.c₁
  /-- `c₂ > 0`. -/
  c₂_pos : 0 < P.c₂
  /-- `c₃ > 0`. -/
  c₃_pos : 0 < P.c₃
  /-- `c₄ > 0`. -/
  c₄_pos : 0 < P.c₄
  /-- `k₁ > 0`. -/
  k₁_pos : 0 < P.k₁
  /-- `α > 0`. -/
  α_pos : 0 < P.α
  /-- `ρ > 0`. -/
  ρ_pos : 0 < P.ρ

/-- **Normal-cell reaction term.** At the growth coefficient `r₁` and the densities `N`, `T`, `U`,
`F₁ = r₁ N (1 - b₁ N) - c₄ T N - a₃ (1 - e^{-U}) N`.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), (4). -/
noncomputable def normalRate (P : Rates) (r₁ N T U : ℝ) : ℝ :=
  r₁ * N * (1 - P.b₁ * N) - P.c₄ * T * N - P.a₃ * (1 - Real.exp (-U)) * N

/-- **Tumour-cell reaction term.** At the growth coefficient `r₂` and the densities `N`, `T`, `I`,
`U`, `F₂ = r₂ T (1 - b₂ T) - c₂ I T - c₃ T N - a₂ (1 - e^{-U}) T`.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), (4). -/
noncomputable def tumourRate (P : Rates) (r₂ N T I U : ℝ) : ℝ :=
  r₂ * T * (1 - P.b₂ * T) - P.c₂ * I * T - P.c₃ * T * N - P.a₂ * (1 - Real.exp (-U)) * T

/-- **Immune-cell reaction term.** At the growth coefficient `r₃`, the immune source value `s`
and the densities `T`, `I`, `U`,
`F₃ = r₃ I (1 - b₃ I) + s + ρ I T / (α + T) - c₁ I T - k₁ I - a₁ (1 - e^{-U}) I`, with Lean's
division (the recruitment term is `0` when `α + T = 0`).

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), (4). -/
noncomputable def immuneRate (P : Rates) (r₃ s T I U : ℝ) : ℝ :=
  r₃ * I * (1 - P.b₃ * I) + s + P.ρ * I * T / (P.α + T) - P.c₁ * I * T - P.k₁ * I -
    P.a₁ * (1 - Real.exp (-U)) * I

/-- **Drug reaction term.** At the consumption rate `k₂` and the drug concentration `U`,
`F₄ = -k₂ U`.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), (4). -/
def drugRate (k₂ U : ℝ) : ℝ := -(k₂ * U)

/-- **The normal-cell reaction vanishes at zero normal density.** For all values of the other
arguments, `F₁ = 0` when `N = 0`; the source's nonnegativity argument uses this sign structure.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), (4) and
the proof of Theorem 2.3. -/
theorem normalRate_zero (P : Rates) (r₁ T U : ℝ) : normalRate P r₁ 0 T U = 0 := by
  simp [normalRate]

/-- **The tumour reaction vanishes at zero tumour density.** For all values of the other
arguments, `F₂ = 0` when `T = 0`.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), (4) and
the proof of Theorem 2.3. -/
theorem tumourRate_zero (P : Rates) (r₂ N I U : ℝ) : tumourRate P r₂ N 0 I U = 0 := by
  simp [tumourRate]

/-- **The immune reaction at zero immune density is the source term.** For all values of the
other arguments, `F₃ = s` when `I = 0`.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), (4) and
the proof of Theorem 2.3. -/
theorem immuneRate_zero (P : Rates) (r₃ s T U : ℝ) : immuneRate P r₃ s T 0 U = s := by
  simp [immuneRate]

/-- **The drug reaction vanishes at zero concentration.** For every consumption rate `k₂`,
`F₄ = 0` when `U = 0`.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), (4) and
the proof of Theorem 2.3. -/
theorem drugRate_zero (k₂ : ℝ) : drugRate k₂ 0 = 0 := by
  simp [drugRate]

/-- **The normal-cell reaction is negative above the carrying capacity.** If `r₁ > 0`, `b₁ > 0`,
`c₄ ≥ 0`, `a₃ ≥ 0`, `T ≥ 0`, `U ≥ 0` and `N > 1 / b₁`, then `F₁ < 0`.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), (4) and
the proof of Proposition 2.4. -/
theorem normalRate_neg (P : Rates) {r₁ N T U : ℝ} (hr : 0 < r₁) (hb : 0 < P.b₁) (hc : 0 ≤ P.c₄)
    (ha : 0 ≤ P.a₃) (hT : 0 ≤ T) (hU : 0 ≤ U) (hN : 1 / P.b₁ < N) : normalRate P r₁ N T U < 0 := by
  have hN0 : 0 < N := lt_trans (by positivity) hN
  have hbN : 1 < P.b₁ * N := by rwa [div_lt_iff₀ hb, mul_comm] at hN
  have he : Real.exp (-U) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h1 : r₁ * N * (1 - P.b₁ * N) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hr hN0) (by linarith)
  have h2 : 0 ≤ P.c₄ * T * N := by positivity
  have h3 : 0 ≤ P.a₃ * (1 - Real.exp (-U)) * N :=
    mul_nonneg (mul_nonneg ha (by linarith)) hN0.le
  unfold normalRate
  linarith

/-- **The tumour reaction is negative above the carrying capacity.** If `r₂ > 0`, `b₂ > 0`,
`c₂, c₃, a₂ ≥ 0`, `N, I, U ≥ 0` and `T > 1 / b₂`, then `F₂ < 0`.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), (4) and
the proof of Proposition 2.4. -/
theorem tumourRate_neg (P : Rates) {r₂ N T I U : ℝ} (hr : 0 < r₂) (hb : 0 < P.b₂)
    (hc₂ : 0 ≤ P.c₂) (hc₃ : 0 ≤ P.c₃) (ha : 0 ≤ P.a₂) (hN : 0 ≤ N) (hI : 0 ≤ I) (hU : 0 ≤ U)
    (hT : 1 / P.b₂ < T) : tumourRate P r₂ N T I U < 0 := by
  have hT0 : 0 < T := lt_trans (by positivity) hT
  have hbT : 1 < P.b₂ * T := by rwa [div_lt_iff₀ hb, mul_comm] at hT
  have he : Real.exp (-U) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h1 : r₂ * T * (1 - P.b₂ * T) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hr hT0) (by linarith)
  have h2 : 0 ≤ P.c₂ * I * T := by positivity
  have h3 : 0 ≤ P.c₃ * T * N := by positivity
  have h4 : 0 ≤ P.a₂ * (1 - Real.exp (-U)) * T :=
    mul_nonneg (mul_nonneg ha (by linarith)) hT0.le
  unfold tumourRate
  linarith

/-- **Tumour reaction bounded by growth minus immune kill.** If `b₂, c₃, a₂ ≥ 0`, `r₂ ≥ 0` and
`N, T, U ≥ 0`, then `F₂ ≤ (r₂ - c₂ I) T`.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), (4) and
the proof of Theorem 2.7. -/
theorem tumourRate_le (P : Rates) {r₂ N T I U : ℝ} (hb : 0 ≤ P.b₂) (hc₃ : 0 ≤ P.c₃)
    (ha : 0 ≤ P.a₂) (hr : 0 ≤ r₂) (hN : 0 ≤ N) (hT : 0 ≤ T) (hU : 0 ≤ U) :
    tumourRate P r₂ N T I U ≤ (r₂ - P.c₂ * I) * T := by
  have he : Real.exp (-U) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h1 : 0 ≤ r₂ * P.b₂ * (T * T) := by positivity
  have h2 : 0 ≤ P.c₃ * T * N := by positivity
  have h3 : 0 ≤ P.a₂ * (1 - Real.exp (-U)) * T := mul_nonneg (mul_nonneg ha (by linarith)) hT
  unfold tumourRate
  nlinarith

/-- **Tumour growth bounded by the growth coefficient.** If `b₂, c₂, c₃, a₂ ≥ 0`, `r₂ ≥ 0` and
`N, T, I, U ≥ 0`, then `F₂ ≤ r₂ T`.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), (4) and
the proof of Theorem 2.7. -/
theorem tumourRate_le_mul (P : Rates) {r₂ N T I U : ℝ} (hb : 0 ≤ P.b₂) (hc₂ : 0 ≤ P.c₂)
    (hc₃ : 0 ≤ P.c₃) (ha : 0 ≤ P.a₂) (hr : 0 ≤ r₂) (hN : 0 ≤ N) (hT : 0 ≤ T) (hI : 0 ≤ I)
    (hU : 0 ≤ U) : tumourRate P r₂ N T I U ≤ r₂ * T := by
  have h := tumourRate_le P hb hc₃ ha hr hN hT hU (I := I)
  have h' : 0 ≤ P.c₂ * I * T := by positivity
  nlinarith

/-- **Exponential kill rate of tumour cells above an immune threshold.** If `b₂, c₂, c₃, a₂ ≥ 0`,
`0 ≤ r₂ ≤ R`, `γ ≤ I` and `N, T, U ≥ 0`, then `F₂ ≤ -(c₂ γ - R) T`.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), (4) and
the proof of Theorem 2.7. -/
theorem tumourRate_le_neg_mul (P : Rates) {r₂ R γ N T I U : ℝ} (hb : 0 ≤ P.b₂)
    (hc₂ : 0 ≤ P.c₂) (hc₃ : 0 ≤ P.c₃) (ha : 0 ≤ P.a₂) (hr : 0 ≤ r₂) (hrR : r₂ ≤ R) (hγ : γ ≤ I)
    (hN : 0 ≤ N) (hT : 0 ≤ T) (hU : 0 ≤ U) :
    tumourRate P r₂ N T I U ≤ -(P.c₂ * γ - R) * T := by
  have h := tumourRate_le P hb hc₃ ha hr hN hT hU (I := I)
  have h' : (r₂ - P.c₂ * I) * T ≤ -(P.c₂ * γ - R) * T := by
    apply mul_le_mul_of_nonneg_right _ hT
    nlinarith
  linarith

/-- **Upper bound of the immune reaction.** If `r₀ ≤ r₃ ≤ R₀`, `b₃, c₁, k₁, a₁ ≥ 0`, `ρ ≥ 0`,
`α > 0`, `s ≤ A` and `T, I, U ≥ 0`, then `F₃ ≤ R₀ I - r₀ b₃ I² + A + ρ I`.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), (4) and
the proof of Proposition 2.4. -/
theorem immuneRate_le (P : Rates) {r₀ R₀ A r₃ s T I U : ℝ} (hr₀ : r₀ ≤ r₃) (hR₀ : r₃ ≤ R₀)
    (hb : 0 ≤ P.b₃) (hc : 0 ≤ P.c₁) (hk : 0 ≤ P.k₁) (ha : 0 ≤ P.a₁) (hρ : 0 ≤ P.ρ)
    (hα : 0 < P.α) (hs : s ≤ A) (hT : 0 ≤ T) (hI : 0 ≤ I) (hU : 0 ≤ U) :
    immuneRate P r₃ s T I U ≤ R₀ * I - r₀ * P.b₃ * I ^ 2 + A + P.ρ * I := by
  have he : Real.exp (-U) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hrec : P.ρ * I * T / (P.α + T) ≤ P.ρ * I := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hρ hI]
  have h1 : r₃ * I ≤ R₀ * I := mul_le_mul_of_nonneg_right hR₀ hI
  have h2 : r₀ * P.b₃ * I ^ 2 ≤ r₃ * P.b₃ * I ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr₀ hb) (by positivity)
  have h3 : 0 ≤ P.c₁ * I * T := by positivity
  have h4 : 0 ≤ P.k₁ * I := by positivity
  have h5 : 0 ≤ P.a₁ * (1 - Real.exp (-U)) * I := mul_nonneg (mul_nonneg ha (by linarith)) hI
  unfold immuneRate
  nlinarith

/-- **Lower bound of the immune reaction.** If `r₃ ≥ 0`, `ρ ≥ 0`, `a₁ ≥ 0`, `α > 0` and
`T, I ≥ 0`, then `F₃ ≥ s - (r₃ b₃ I + c₁ T + k₁ + a₁) I`.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), (4) and
the proof of Theorem 2.7. -/
theorem le_immuneRate (P : Rates) {r₃ s T I U : ℝ} (hr : 0 ≤ r₃) (hρ : 0 ≤ P.ρ) (ha : 0 ≤ P.a₁)
    (hα : 0 < P.α) (hT : 0 ≤ T) (hI : 0 ≤ I) :
    s - (r₃ * P.b₃ * I + P.c₁ * T + P.k₁ + P.a₁) * I ≤ immuneRate P r₃ s T I U := by
  have hrec : 0 ≤ P.ρ * I * T / (P.α + T) := div_nonneg (by positivity) (by linarith)
  have h1 : 0 ≤ r₃ * I := mul_nonneg hr hI
  have h2 : 0 ≤ P.a₁ * Real.exp (-U) * I := by positivity
  unfold immuneRate
  nlinarith

/-- **Decay bound of the drug reaction.** If `k₀ ≤ k₂` and `U ≥ 0`, then `F₄ ≤ -k₀ U`.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), (4), (H4)
and the proof of Theorem 2.3. -/
theorem drugRate_le {k₀ k₂ U : ℝ} (hk : k₀ ≤ k₂) (hU : 0 ≤ U) : drugRate k₂ U ≤ -(k₀ * U) := by
  unfold drugRate
  nlinarith

/-! ### The switch and the immune comparison function -/

/-- **Heaviside-type switch.** `H : ℝ → ℝ` is a Heaviside-type switch of width `δ` if `δ > 0`,
`H` is `C¹` and monotone (`Monotone H`), `H s = 0` for `s ≤ 0`, and `H s = 1` for `s ≥ δ`.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), (H2). -/
structure IsHeavisideLike (δ : ℝ) (H : ℝ → ℝ) : Prop where
  /-- The width `δ` is positive. -/
  pos : 0 < δ
  /-- `H` is continuously differentiable. -/
  contDiff : ContDiff ℝ 1 H
  /-- `H` is monotone. -/
  monotone : Monotone H
  /-- `H` vanishes on `(-∞, 0]`. -/
  eq_zero : ∀ s ≤ 0, H s = 0
  /-- `H` equals `1` on `[δ, ∞)`. -/
  eq_one : ∀ s, δ ≤ s → H s = 1

/-- **A Heaviside-type switch takes values in `[0, 1]`.** If `H` is a Heaviside-type switch of
width `δ` (`IsHeavisideLike δ H`), then `0 ≤ H s ≤ 1` for every `s`.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), (H2). -/
theorem IsHeavisideLike.mem_Icc {δ : ℝ} {H : ℝ → ℝ} (h : IsHeavisideLike δ H) (s : ℝ) :
    H s ∈ Icc 0 1 := by
  constructor
  · rcases le_total s 0 with hs | hs
    · rw [h.eq_zero s hs]
    · calc (0 : ℝ) = H 0 := (h.eq_zero 0 le_rfl).symm
        _ ≤ H s := h.monotone hs
  · calc H s ≤ H (max s δ) := h.monotone (le_max_left _ _)
      _ = 1 := h.eq_one _ (le_max_right _ _)

/-- **Comparison function of the immune lower bound.** `y(t) = (β / K) (1 - e^{-K t})`, the
comparison function in the proof of Theorem 2.7, which the source specifies by `y' = β - K y`
and `y(0) = 0`; Lean's division gives `y = 0` when `K = 0`.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), proof of
Theorem 2.7. -/
noncomputable def immuneFloor (β K t : ℝ) : ℝ := β / K * (1 - Real.exp (-(K * t)))

/-- **The immune comparison function starts at zero.** `immuneFloor β K 0 = 0` for all `β`, `K`.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), proof of
Theorem 2.7. -/
theorem immuneFloor_zero (β K : ℝ) : immuneFloor β K 0 = 0 := by
  simp [immuneFloor]

/-- **The immune comparison function solves its linear equation.** If `K ≠ 0`, then
`immuneFloor β K` has derivative `β - K · immuneFloor β K t` at every time `t`.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), proof of
Theorem 2.7. -/
theorem hasDerivAt_immuneFloor {β K : ℝ} (hK : K ≠ 0) (t : ℝ) :
    HasDerivAt (immuneFloor β K) (β - K * immuneFloor β K t) t := by
  have h1 : HasDerivAt (fun t : ℝ => -(K * t)) (-K) t := by
    simpa using ((hasDerivAt_id t).const_mul K).fun_neg
  have h2 := ((h1.exp).const_sub 1).const_mul (β / K)
  unfold immuneFloor
  convert h2 using 1
  field_simp
  ring

/-- **The immune comparison function tends to `β / K`.** If `K > 0`, then
`immuneFloor β K t → β / K` as `t → ∞`.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), proof of
Theorem 2.7. -/
theorem tendsto_immuneFloor {β K : ℝ} (hK : 0 < K) :
    Tendsto (immuneFloor β K) atTop (𝓝 (β / K)) := by
  have h : Tendsto (fun t : ℝ => Real.exp (-(K * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hK)
  have h' := (tendsto_const_nhds (x := (1 : ℝ))).sub h |>.const_mul (β / K)
  have hf : immuneFloor β K = fun t => β / K * (1 - Real.exp (-(K * t))) := rfl
  rw [hf]
  simpa using h'

/-! ### The model and its weak formulation -/

/-- **Data of the chemotherapy model.** The domain `Ω ⊆ ℝⁿ`; the rate constants; the
diffusivities `d i t x z` (`i = 0, 1, 2, 3` for `N, T, I, U`); the growth coefficients
`r i t x w` (`i = 0, 1, 2` for `N, T, I`) and the drug consumption rate `k₂ t x w`, as functions
of time, position and the state point `w = (N, T, I, U)`; the immune source `s t x`; the switch
`H` with its width `δ` and the level `a₀`; and the initial data `init j` (`j = 0, 1, 2, 3` for
`N₀, T₀, I₀, U₀`).

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), (3)–(5)
and (H1)–(H4). -/
structure Model (n : ℕ) where
  /-- The domain `Ω`. -/
  Ω : Set (E n)
  /-- The rate constants of (4). -/
  rates : Rates
  /-- The diffusivities `d i t x z`. -/
  d : Fin 4 → ℝ → E n → ℝ → ℝ
  /-- The growth coefficients `r i t x w`. -/
  r : Fin 3 → ℝ → E n → (Fin 4 → ℝ) → ℝ
  /-- The drug consumption rate `k₂ t x w`. -/
  k₂ : ℝ → E n → (Fin 4 → ℝ) → ℝ
  /-- The immune source `s t x`. -/
  s : ℝ → E n → ℝ
  /-- The switch `H` of the injection. -/
  H : ℝ → ℝ
  /-- The width `δ` of the switch. -/
  δ : ℝ
  /-- The normal-cell level `a₀` of the switch. -/
  a₀ : ℝ
  /-- The initial data `init j`, `j = 0, 1, 2, 3` for `N₀, T₀, I₀, U₀`. -/
  init : Fin 4 → E n → ℝ

/-- **State with derivative witnesses.** The densities `N`, `T`, `I`, `U`, their spatial weak
gradients `DN`, `DT`, `DI`, `DU` (`DZ i t x = ∂ᵢZ(t, x)`), and the lateral trace `NΓ` of `N`.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024),
Definition 2.1. -/
structure State (n : ℕ) where
  /-- The normal-cell density `N`. -/
  N : ℝ → E n → ℝ
  /-- The tumour-cell density `T`. -/
  T : ℝ → E n → ℝ
  /-- The immune-cell density `I`. -/
  I : ℝ → E n → ℝ
  /-- The drug concentration `U`. -/
  U : ℝ → E n → ℝ
  /-- The weak gradient of `N`. -/
  DN : Fin n → ℝ → E n → ℝ
  /-- The weak gradient of `T`. -/
  DT : Fin n → ℝ → E n → ℝ
  /-- The weak gradient of `I`. -/
  DI : Fin n → ℝ → E n → ℝ
  /-- The weak gradient of `U`. -/
  DU : Fin n → ℝ → E n → ℝ
  /-- The lateral trace of `N`. -/
  NΓ : ℝ → E n → ℝ

variable {n : ℕ}

/-- **State point of a state.** The vector `(N, T, I, U)(t, x) : Fin 4 → ℝ` of the four
densities of `X` at time `t` and position `x`.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), (3). -/
def State.densities (X : State n) (t : ℝ) (x : E n) : Fin 4 → ℝ :=
  ![X.N t x, X.T t x, X.I t x, X.U t x]

/-- **Uniform bound of a state in time.** For every `t ≥ 0`, each density of `X` is at most `C`
almost everywhere in `Ω`.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024),
Proposition 2.4. -/
def State.BoundedBy (X : State n) (Ω : Set (E n)) (C : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ᵐ x ∂volume.restrict Ω, ∀ j, X.densities t x j ≤ C

/-- **Weak scalar equation with flux boundary data** on `Q = (0, τ) × Ω`, for the density `Z`
with weak gradient `DZ`, diffusivity values `a`, reaction values `F`, initial value `Z₀` and
boundary flux `g`: the weak form, with the time derivative on `θ`, of `∂ₜZ = ∇ · (a ∇Z) + F` in
`Q` with `a ∂_ν Z = g` on `S` and `Z(0) = Z₀`. Explicitly, `Z ∈ L²(0, τ; H¹(Ω))` (`IsL2H1`), `Z`
is continuous into `L²(Ω)` on `[0, τ]` (`IsContL2`) with `Z(0) = Z₀` almost everywhere in `Ω`,
and for every `θ ∈ C_c^∞((0, τ))` and every `ζ ∈ H¹(Ω)` with weak gradient `Dζ` and trace `ζΓ`,
`∫_Q (-θ' Z ζ + θ (a ∇Z · ∇ζ - F ζ)) = ∫_Σ θ g ζΓ`,
with `Q` carrying `cylMeasure τ Ω` and `Σ = (0, τ) × S` carrying `lateralMeasure τ Ω`.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024),
Definition 2.1. -/
def IsWeakEquation (τ : ℝ) (Ω : Set (E n)) (a Z : ℝ → E n → ℝ) (DZ : Fin n → ℝ → E n → ℝ)
    (Z₀ : E n → ℝ) (F g : ℝ → E n → ℝ) : Prop :=
  IsL2H1 τ Ω Z DZ ∧ IsContL2 τ Ω Z ∧ Z 0 =ᵐ[volume.restrict Ω] Z₀ ∧
    ∀ θ, IsTimeTest τ θ → ∀ ζ Dζ ζΓ, IsH1 Ω ζ Dζ → IsTrace Ω ζ Dζ ζΓ →
      ∫ z, (-(deriv θ z.1 * Z z.1 z.2 * ζ z.2) +
          θ z.1 * (a z.1 z.2 * ∑ i, DZ i z.1 z.2 * Dζ i z.2 - F z.1 z.2 * ζ z.2))
          ∂cylMeasure τ Ω =
        ∫ z, θ z.1 * g z.1 z.2 * ζΓ z.2 ∂lateralMeasure τ Ω

namespace Model

variable (M : Model n)

/-- **Reaction vector.** At time `t`, position `x` and state point `w = (N, T, I, U)`, the vector
`(F₁, F₂, F₃, F₄)` of (4) with `r₁ = r 0 t x w`, `r₂ = r 1 t x w`, `r₃ = r 2 t x w`, the source
value `s t x` and the consumption rate `k₂ t x w`.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), (4). -/
noncomputable def reaction (t : ℝ) (x : E n) (w : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![normalRate M.rates (M.r 0 t x w) (w 0) (w 1) (w 3),
    tumourRate M.rates (M.r 1 t x w) (w 0) (w 1) (w 2) (w 3),
    immuneRate M.rates (M.r 2 t x w) (M.s t x) (w 1) (w 2) (w 3),
    drugRate (M.k₂ t x w) (w 3)]

/-- **Nonnegative bounded weak solution on `(0, τ)`** of the system (3)–(5) for the injection
rate `v` (Definition 2.1). For every `t ∈ [0, τ]` each density is nonnegative and at most a
constant `C` (the same for all times) almost everywhere in `Ω`; `N` has the lateral trace `NΓ`
(`IsL2H1Trace`); and the four equations hold in the sense of `IsWeakEquation`, with
diffusivities `dᵢ(t, x, Z(t, x))`, reactions `reaction t x (N, T, I, U)(t, x)`, initial data
`init`, zero flux for `N`, `T`, `I`, and the flux `v H(NΓ - a₀)` for `U`.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), (3)–(5)
and Definition 2.1. -/
def IsWeakSolution (v : ℝ → E n → ℝ) (τ : ℝ) (X : State n) : Prop :=
  (∀ t ∈ Icc 0 τ, ∀ᵐ x ∂volume.restrict M.Ω, ∀ j, 0 ≤ X.densities t x j) ∧
  (∃ C : ℝ, ∀ t ∈ Icc 0 τ, ∀ᵐ x ∂volume.restrict M.Ω, ∀ j, X.densities t x j ≤ C) ∧
  IsL2H1Trace τ M.Ω X.N X.DN X.NΓ ∧
  IsWeakEquation τ M.Ω (fun t x => M.d 0 t x (X.N t x)) X.N X.DN (M.init 0)
    (fun t x => M.reaction t x (X.densities t x) 0) (fun _ _ => 0) ∧
  IsWeakEquation τ M.Ω (fun t x => M.d 1 t x (X.T t x)) X.T X.DT (M.init 1)
    (fun t x => M.reaction t x (X.densities t x) 1) (fun _ _ => 0) ∧
  IsWeakEquation τ M.Ω (fun t x => M.d 2 t x (X.I t x)) X.I X.DI (M.init 2)
    (fun t x => M.reaction t x (X.densities t x) 2) (fun _ _ => 0) ∧
  IsWeakEquation τ M.Ω (fun t x => M.d 3 t x (X.U t x)) X.U X.DU (M.init 3)
    (fun t x => M.reaction t x (X.densities t x) 3)
    (fun t x => v t x * M.H (X.NΓ t x - M.a₀))

/-- **Global weak solution.** `X` is a weak solution on `(0, τ)` (`IsWeakSolution`) for every
`τ > 0`.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024),
Definition 2.1. -/
def IsGlobalWeakSolution (v : ℝ → E n → ℝ) (X : State n) : Prop :=
  ∀ τ : ℝ, 0 < τ → M.IsWeakSolution v τ X

/-- **Hypotheses (H1), (H3) and (H4) with the setting of (5)**, with the constants `δ₀` (lower
bound of the diffusivities), `r₀`, `R₀` (bounds of the growth coefficients) and `k₀` (lower bound
of the consumption rate).

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), Section 2
(the domain, the switch and `0 < a₀ < 1 / b₁`) and (H1)–(H4). -/
structure Hypotheses (δ₀ r₀ R₀ k₀ : ℝ) : Prop where
  /-- `Ω` is a smooth bounded domain. -/
  domain : IsSmoothBoundedDomain M.Ω
  /-- The rate constants are positive. -/
  rates_pos : M.rates.IsPositive
  /-- `H` is a Heaviside-type switch of width `δ`. -/
  heaviside : IsHeavisideLike M.δ M.H
  /-- `0 < a₀ < 1 / b₁`. -/
  a₀_mem : 0 < M.a₀ ∧ M.a₀ < 1 / M.rates.b₁
  /-- Each diffusivity is jointly measurable. -/
  d_measurable : ∀ i, Measurable fun p : ℝ × E n × ℝ => M.d i p.1 p.2.1 p.2.2
  /-- Each diffusivity is `C¹` in `z ∈ [0, ∞)`. -/
  d_contDiffOn : ∀ i t x, ContDiffOn ℝ 1 (M.d i t x) (Ici 0)
  /-- On `[0, τ] × Ω × [0, K]` the diffusivities and their `z`-derivatives are bounded. -/
  d_bounded : ∀ i (τ K : ℝ), ∃ C : ℝ, ∀ t ∈ Icc 0 τ, ∀ x ∈ M.Ω, ∀ z ∈ Icc 0 K,
    |M.d i t x z| ≤ C ∧ |derivWithin (M.d i t x) (Ici 0) z| ≤ C
  /-- `0 < δ₀ ≤ dᵢ(t, x, z)` for `t ≥ 0`, `x ∈ Ω`, `z ≥ 0`. -/
  d_ge : 0 < δ₀ ∧ ∀ i t, 0 ≤ t → ∀ x ∈ M.Ω, ∀ z, 0 ≤ z → δ₀ ≤ M.d i t x z
  /-- Each growth coefficient is jointly measurable. -/
  r_measurable : ∀ i, Measurable fun p : ℝ × E n × (Fin 4 → ℝ) => M.r i p.1 p.2.1 p.2.2
  /-- The growth coefficients are locally Lipschitz in `w ∈ [0, K]⁴`, uniformly in `(t, x)`. -/
  r_lipschitz : ∀ i (τ K : ℝ), ∃ L : ℝ≥0, ∀ t ∈ Icc 0 τ, ∀ x ∈ M.Ω,
    LipschitzOnWith L (M.r i t x) (univ.pi fun _ => Icc 0 K)
  /-- `0 < r₀ ≤ rᵢ(t, x, w) ≤ R₀` for `t ≥ 0`, `x ∈ Ω`, `w ≥ 0`. -/
  r_bounds : 0 < r₀ ∧ ∀ i t, 0 ≤ t → ∀ x ∈ M.Ω, ∀ w : Fin 4 → ℝ, 0 ≤ w →
    r₀ ≤ M.r i t x w ∧ M.r i t x w ≤ R₀
  /-- The initial data are essentially bounded on `Ω`. -/
  init_memLp : ∀ j, MemLp (M.init j) ⊤ (volume.restrict M.Ω)
  /-- The initial data are nonnegative almost everywhere in `Ω`. -/
  init_nonneg : ∀ j, 0 ≤ᵐ[volume.restrict M.Ω] M.init j
  /-- The consumption rate is jointly measurable. -/
  k₂_measurable : Measurable fun p : ℝ × E n × (Fin 4 → ℝ) => M.k₂ p.1 p.2.1 p.2.2
  /-- `0 < k₀ ≤ k₂(t, x, w)`, with an upper bound on each `[0, τ] × Ω × [0, ∞)⁴`. -/
  k₂_bounds : 0 < k₀ ∧ ∀ τ : ℝ, ∃ C : ℝ, ∀ t ∈ Icc 0 τ, ∀ x ∈ M.Ω, ∀ w : Fin 4 → ℝ, 0 ≤ w →
    k₀ ≤ M.k₂ t x w ∧ M.k₂ t x w ≤ C

/-- **Bound on the inputs on `(0, τ)`** ((H2) with the constant `A`). The injection rate `v` and
the immune source `s` are almost everywhere strongly measurable and nonnegative on
`Σ = (0, τ) × S` and on `Q = (0, τ) × Ω` respectively, and
`‖v‖_{L^∞(Σ)} + ‖s‖_{L^∞(Q)} ≤ A`.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), (H2). -/
def InputBound (v : ℝ → E n → ℝ) (τ A : ℝ) : Prop :=
  AEStronglyMeasurable (Function.uncurry v) (lateralMeasure τ M.Ω) ∧
  AEStronglyMeasurable (Function.uncurry M.s) (cylMeasure τ M.Ω) ∧
  (∀ᵐ z ∂lateralMeasure τ M.Ω, 0 ≤ v z.1 z.2) ∧ (∀ᵐ z ∂cylMeasure τ M.Ω, 0 ≤ M.s z.1 z.2) ∧
  eLpNorm (Function.uncurry v) ⊤ (lateralMeasure τ M.Ω) +
    eLpNorm (Function.uncurry M.s) ⊤ (cylMeasure τ M.Ω) ≤ ENNReal.ofReal A

/-- **Vanishing injection rate** (the first condition of (H5), `‖v(t)‖_{L^∞(S)} → 0`): for every
`ε > 0` there is a time `t₁` such that, for every `τ`, `|v| ≤ ε` almost everywhere on the part
of `Σ = (0, τ) × S` with `t ≥ t₁`.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), (H5). -/
def InputVanishes (v : ℝ → E n → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t₁ : ℝ, ∀ τ : ℝ, ∀ᵐ z ∂lateralMeasure τ M.Ω, t₁ ≤ z.1 → |v z.1 z.2| ≤ ε

/-- **Hölder continuous diffusivities.** For every `i`, every `z` and every `τ`, the map
`(t, x) ↦ dᵢ(t, x, z)` is Hölder continuous on `[0, τ] × Ω` with some positive exponent.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024),
Theorems 2.3 and 3.1. -/
def DiffusivityHolder : Prop :=
  ∀ i (z τ : ℝ), ∃ C r : ℝ≥0, 0 < r ∧
    HolderOnWith C r (fun p : ℝ × E n => M.d i p.1 p.2 z) (Icc 0 τ ×ˢ M.Ω)

/-- **Locally Lipschitz consumption rate.** For every `τ` and `K` there is `L` such that
`w ↦ k₂(t, x, w)` is `L`-Lipschitz on `[0, K]⁴` for all `t ∈ [0, τ]` and `x ∈ Ω`.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), (H1) (the
corresponding condition on the growth coefficients) and (H4). -/
def ConsumptionLipschitz : Prop :=
  ∀ τ K : ℝ, ∃ L : ℝ≥0, ∀ t ∈ Icc 0 τ, ∀ x ∈ M.Ω,
    LipschitzOnWith L (M.k₂ t x) (univ.pi fun _ => Icc 0 K)

end Model

/-! ### The optimal control problem -/

/-- **Admissible injection rates.** `U_ad`: the rates `v` that are almost everywhere strongly
measurable on `Σ = (0, t₀) × S` (`lateralMeasure t₀ Ω`) with `0 ≤ v ≤ A₀` almost everywhere
there.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), Section 3
(the set `U_ad`). -/
def admissibleRates (Ω : Set (E n)) (A₀ t₀ : ℝ) : Set (ℝ → E n → ℝ) :=
  {v | AEStronglyMeasurable (Function.uncurry v) (lateralMeasure t₀ Ω) ∧
    ∀ᵐ z ∂lateralMeasure t₀ Ω, 0 ≤ v z.1 z.2 ∧ v z.1 z.2 ≤ A₀}

/-- **Cost functional.** `J = ∫_Ω T(t₀) + η ‖v‖_{L^∞(Σ)}` with `Σ = (0, t₀) × S`, where `T(t₀)`
is `X.T t₀` and the regularization weight `η` is the source's `λ`.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), Section 3
(the cost `J`). -/
noncomputable def cost (Ω : Set (E n)) (η t₀ : ℝ) (X : State n) (v : ℝ → E n → ℝ) : ℝ :=
  (∫ x in Ω, X.T t₀ x) + η * (eLpNorm (Function.uncurry v) ⊤ (lateralMeasure t₀ Ω)).toReal

/-- **Mass constraints.** For every `t ∈ [0, t₀]`, `∫_Ω N(t) ≥ a` and `∫_Ω I(t) ≥ b`.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), (15). -/
def MassConstraint (Ω : Set (E n)) (a b t₀ : ℝ) (X : State n) : Prop :=
  ∀ t ∈ Icc 0 t₀, a ≤ ∫ x in Ω, X.N t x ∧ b ≤ ∫ x in Ω, X.I t x

namespace Model

variable (M : Model n)

/-- **Optimal injection rate** for the problem (P) with bound `A₀`, horizon `t₀`, weight `η` and
immune level `b₀`, the normal-cell level being the model's `a₀`. The rate `u` is admissible
(`admissibleRates`), `X` is a weak solution on `(0, t₀)` for `u` that satisfies the mass
constraints (`MassConstraint`), and `cost X u ≤ cost Y v` for every admissible `v` and every weak
solution `Y` for `v` that satisfies the mass constraints.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), Section 3,
(15) and (P). -/
def IsOptimalRate (A₀ t₀ η b₀ : ℝ) (u : ℝ → E n → ℝ) (X : State n) : Prop :=
  u ∈ admissibleRates M.Ω A₀ t₀ ∧ M.IsWeakSolution u t₀ X ∧ MassConstraint M.Ω M.a₀ b₀ t₀ X ∧
    ∀ (v : ℝ → E n → ℝ) (Y : State n), v ∈ admissibleRates M.Ω A₀ t₀ →
      M.IsWeakSolution v t₀ Y → MassConstraint M.Ω M.a₀ b₀ t₀ Y →
        cost M.Ω η t₀ X u ≤ cost M.Ω η t₀ Y v

/-- **Weak solution of the linearized system** (16)–(17) at the rate `u` with state `X`, in the
direction `v`, on `(0, t₀)`. `Y.N` has the lateral trace `Y.NΓ` (`IsL2H1Trace`), and the four
equations hold in the sense of `IsWeakEquation` with the diffusivities `dᵢ(t, x, Z(t, x))` of
`X`, zero initial data, the reactions
`fderiv ℝ (reaction t x) (X.densities t x) (Y.densities t x)` (the derivative of the reaction
vector at the state point of `X`, applied to the state point of `Y`), zero flux for the first
three components, and the flux `v H(NΓ - a₀) + u H'(NΓ - a₀) Y.NΓ` for the fourth, with
`H' = deriv H` and `NΓ` the trace of `X.N`.

This is the system that the source prints, taken at the state for `u`. (In (16) the diffusivities
stand without arguments, the derivatives of the reactions are taken at points between the states
for `u` and for `u + ε v`, and the drug term of the second equation is printed with `∂F₁/∂U`, a
misprint for `∂F₂/∂U`.) Like (16), it has no flux `∂_z dᵢ(t, x, Z) Ẑ ∇Z`, with `Z` a density of
`X` and `Ẑ` the same component of `Y`, for the change of the diffusivities with the density. So it
is the linearization of the state system (3)–(5) when the diffusivities do not depend on the
density.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), (16), (17)
and Theorem 3.3. -/
def IsLinearizedSolution (u v : ℝ → E n → ℝ) (t₀ : ℝ) (X Y : State n) : Prop :=
  IsL2H1Trace t₀ M.Ω Y.N Y.DN Y.NΓ ∧
  IsWeakEquation t₀ M.Ω (fun t x => M.d 0 t x (X.N t x)) Y.N Y.DN (fun _ => 0)
    (fun t x => fderiv ℝ (M.reaction t x) (X.densities t x) (Y.densities t x) 0)
    (fun _ _ => 0) ∧
  IsWeakEquation t₀ M.Ω (fun t x => M.d 1 t x (X.T t x)) Y.T Y.DT (fun _ => 0)
    (fun t x => fderiv ℝ (M.reaction t x) (X.densities t x) (Y.densities t x) 1)
    (fun _ _ => 0) ∧
  IsWeakEquation t₀ M.Ω (fun t x => M.d 2 t x (X.I t x)) Y.I Y.DI (fun _ => 0)
    (fun t x => fderiv ℝ (M.reaction t x) (X.densities t x) (Y.densities t x) 2)
    (fun _ _ => 0) ∧
  IsWeakEquation t₀ M.Ω (fun t x => M.d 3 t x (X.U t x)) Y.U Y.DU (fun _ => 0)
    (fun t x => fderiv ℝ (M.reaction t x) (X.densities t x) (Y.densities t x) 3)
    (fun t x => v t x * M.H (X.NΓ t x - M.a₀) +
      u t x * deriv M.H (X.NΓ t x - M.a₀) * Y.NΓ t x)

end Model

/-- **Admissible injection rates form a convex set.** For every `Ω`, `A₀` and `t₀`, the set
`admissibleRates Ω A₀ t₀` is convex.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), Section 3
(the set `U_ad`). -/
theorem convex_admissibleRates (Ω : Set (E n)) (A₀ t₀ : ℝ) :
    Convex ℝ (admissibleRates Ω A₀ t₀) := by
  intro v hv w hw a b ha hb hab
  refine ⟨?_, ?_⟩
  · have h : Function.uncurry (a • v + b • w) =
        a • Function.uncurry v + b • Function.uncurry w := by
      funext z
      simp [Function.uncurry]
    rw [h]
    exact (hv.1.const_smul a).add (hw.1.const_smul b)
  · filter_upwards [hv.2, hw.2] with z hvz hwz
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor
    · nlinarith [hvz.1, hwz.1]
    · nlinarith [hvz.2, hwz.2]

/-- **The zero rate is admissible.** If `A₀ ≥ 0`, then `0 ∈ admissibleRates Ω A₀ t₀`.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), Section 3
(the set `U_ad`). -/
theorem zero_mem_admissibleRates (Ω : Set (E n)) {A₀ : ℝ} (hA₀ : 0 ≤ A₀) (t₀ : ℝ) :
    (fun _ _ => 0 : ℝ → E n → ℝ) ∈ admissibleRates Ω A₀ t₀ :=
  ⟨aestronglyMeasurable_const, ae_of_all _ fun _ => ⟨le_rfl, hA₀⟩⟩

/-- **Admissible rates are bounded by `A₀` in `L^∞(Σ)`.** If `v ∈ admissibleRates Ω A₀ t₀`, then
`‖v‖_{L^∞(Σ)} ≤ A₀` for `Σ = (0, t₀) × S` with `lateralMeasure t₀ Ω`.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), Section 3
(the set `U_ad`). -/
theorem eLpNorm_le_of_mem_admissibleRates {Ω : Set (E n)} {A₀ t₀ : ℝ} {v : ℝ → E n → ℝ}
    (hv : v ∈ admissibleRates Ω A₀ t₀) :
    eLpNorm (Function.uncurry v) ⊤ (lateralMeasure t₀ Ω) ≤ ENNReal.ofReal A₀ := by
  rw [eLpNorm_exponent_top]
  · refine eLpNormEssSup_le_of_ae_bound ?_
    filter_upwards [hv.2] with z hz
    change ‖v z.1 z.2‖ ≤ A₀
    rw [Real.norm_eq_abs, abs_of_nonneg hz.1]
    exact hz.2
  · exact hv.1

/-- **The cost is nonnegative for a nonnegative final tumour density.** If `η ≥ 0` and
`X.T t₀ ≥ 0` almost everywhere in `Ω`, then `cost Ω η t₀ X v ≥ 0` for every rate `v`.

Source: J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a
Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), Section 3
(the cost `J`). -/
theorem cost_nonneg {Ω : Set (E n)} {η t₀ : ℝ} {X : State n} (v : ℝ → E n → ℝ) (hη : 0 ≤ η)
    (hT : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ X.T t₀ x) : 0 ≤ cost Ω η t₀ X v :=
  add_nonneg (integral_nonneg_of_ae hT) (mul_nonneg hη ENNReal.toReal_nonneg)

end Domains.Biology.CancerGenomics.BoundaryDrugInjection
