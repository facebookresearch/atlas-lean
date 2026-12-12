/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The hyperbola separating antibody-only and CTL coexistence regimes

Hull-Nye, Meadows, Smith and Schwartz model an equine infectious anemia virus infection by healthy
macrophages `M`, infected macrophages `I`, virus `V`, CTLs `C` and antibodies `A`:

`M' = λ - ρ M - β M V`, `I' = β M V - δ I - k I C`, `V' = b I - γ V - f V A`,
`C' = ψ I C - ω C`, `A' = α V - μ A`,

with positive parameters. Its basic reproductive number is `R₀ = β λ b / (δ γ ρ)` and the threshold
between the antibody-only (boundary) equilibrium and the coexistence equilibrium is
`R₁ = V̂ β λ ψ / (δ ω (ρ + β V̂))`, where
`V̂ = (-γ μ ψ + √((γ μ ψ)² + 4 ψ f α b ω μ)) / (2 ψ f α)` (`R0`, `R1`, `vHat`). In the plane of the
antibody and CTL proliferation rates `(α, ψ)`, the curve `R₁ = 1` is, where `λ ψ > δ ω`, the
hyperbola `A ψ² + B ψ + C - D α ψ = 0` (`hyperbola`, with the coefficients `coeffA`, `coeffB`,
`coeffC`, `coeffD`), which the source calls degenerate; since `C, D > 0`, it is a
non-degenerate conic of hyperbolic type.

## Main result

* `antibody_ctl_hyperbola`: the factorizations `A = β λ μ ω δ γ ρ (R₀ - 1)` and
  `B = β μ ω² δ · δ γ ρ (1 - 2 R₀)`, with `C, D > 0`, and `A > 0 > B` when `R₀ > 1`;
  `R₁ < R₀`; `R₁ < 1` where `λ ψ ≤ δ ω`; where `λ ψ > δ ω`, `R₁ - 1` has the sign of
  `A ψ² + B ψ + C - D α ψ`, so that `R₁ = 1` is the hyperbola and `R₁ > 1` and `R₁ < 1` lie on
  its two sides; for `R₀ > 1`, the curve meets the `ψ`-axis at `ψ₁ = δ ω / λ` and
  `ψ₂ = R₀ / (R₀ - 1) ψ₁ > ψ₁`, and its slant asymptote `ψ = (D / A) α - B / A` has positive
  slope and positive intercept.

## References

* D. Hull-Nye, T. Meadows, S. R. Smith and E. J. Schwartz, *Key factors and parameter ranges for
  immune control of equine infectious anemia virus infection*, Viruses 15(3) (2023), 691,
  system (1), Equations (2)–(12), Lemma 1 and Proposition 1, https://doi.org/10.3390/v15030691.
  The inequality `R₁ < R₀`, the sign statements, the product form of `B`, and the form
  `α = (A ψ + B) / D + C / (D ψ)` of the curve are derived here.
-/

@[expose] public section

open Filter Topology

namespace Domains.Biology.Epidemiology.AntibodyCTLHyperbola

/-- **Parameters of the macrophage–virus–CTL–antibody model.** The model of Hull-Nye, Meadows,
Smith and Schwartz is `M' = λ - ρ M - β M V`, `I' = β M V - δ I - k I C`,
`V' = b I - γ V - f V A`, `C' = ψ I C - ω C`, `A' = α V - μ A`. These are its positive
parameters other than the CTL killing rate `k`, which enters neither threshold, and the
antibody and CTL proliferation rates `α` and `ψ`, which are the coordinates of the plane:
the macrophage supply rate `λ` (`lam`), the death rates `ρ` of healthy macrophages, `δ` of
infected macrophages, `γ` of virus, `ω` of CTLs and `μ` of antibodies, the infection rate `β`,
the virus production rate `b` and the antibody neutralization rate `f`.

Source: D. Hull-Nye, T. Meadows, S. R. Smith and E. J. Schwartz, Viruses 15(3) (2023), 691,
system (1). -/
structure Params where
  /-- The macrophage supply rate `λ`. -/
  lam : ℝ
  /-- The death rate `ρ` of healthy macrophages. -/
  ρ : ℝ
  /-- The infection rate `β`. -/
  β : ℝ
  /-- The death rate `δ` of infected macrophages. -/
  δ : ℝ
  /-- The virus production rate `b`. -/
  b : ℝ
  /-- The virus clearance rate `γ`. -/
  γ : ℝ
  /-- The antibody neutralization rate `f`. -/
  f : ℝ
  /-- The death rate `ω` of CTLs. -/
  ω : ℝ
  /-- The decay rate `μ` of antibodies. -/
  μ : ℝ
  lam_pos : 0 < lam
  ρ_pos : 0 < ρ
  β_pos : 0 < β
  δ_pos : 0 < δ
  b_pos : 0 < b
  γ_pos : 0 < γ
  f_pos : 0 < f
  ω_pos : 0 < ω
  μ_pos : 0 < μ

namespace Params

variable (P : Params)

/-- **Basic reproductive number.** `R₀ = β λ b / (δ γ ρ)`.

Source: D. Hull-Nye, T. Meadows, S. R. Smith and E. J. Schwartz, Viruses 15(3) (2023), 691,
Equation (2). -/
noncomputable def R0 : ℝ := P.β * P.lam * P.b / (P.δ * P.γ * P.ρ)

/-- **Virus level at coexistence.** For antibody and CTL proliferation rates `α` and `ψ`,
`V̂ = (-γ μ ψ + √((γ μ ψ)² + 4 ψ f α b ω μ)) / (2 ψ f α)`. The formula is meant for `α, ψ > 0`;
elsewhere it takes Lean's values, with `x / 0 = 0` (so `0` at `α = 0`, where for `ψ > 0` the model's
level is `b ω / (γ ψ)`) and the square root of a negative number equal to `0`.

Source: D. Hull-Nye, T. Meadows, S. R. Smith and E. J. Schwartz, Viruses 15(3) (2023), 691,
Equation (4). -/
noncomputable def vHat (α ψ : ℝ) : ℝ :=
  (-(P.γ * P.μ * ψ) + √((P.γ * P.μ * ψ) ^ 2 + 4 * ψ * P.f * α * P.b * P.ω * P.μ)) /
    (2 * ψ * P.f * α)

/-- **Threshold between the antibody-only and coexistence regimes.** For antibody and CTL
proliferation rates `α` and `ψ`, `R₁ = V̂ β λ ψ / (δ ω (ρ + β V̂))` with `V̂ = vHat α ψ`. The
formula is meant for `α, ψ > 0`; elsewhere the same displayed expression is evaluated using Lean's
totalised operations.

Source: D. Hull-Nye, T. Meadows, S. R. Smith and E. J. Schwartz, Viruses 15(3) (2023), 691,
Equation (3). -/
noncomputable def R1 (α ψ : ℝ) : ℝ :=
  P.vHat α ψ * P.β * P.lam * ψ / (P.δ * P.ω * (P.ρ + P.β * P.vHat α ψ))

/-- **Coefficient `A` of the hyperbola.** `A = b β² λ² μ ω - β δ γ λ μ ω ρ`.

Source: D. Hull-Nye, T. Meadows, S. R. Smith and E. J. Schwartz, Viruses 15(3) (2023), 691,
Equation (7a). -/
def coeffA : ℝ := P.b * P.β ^ 2 * P.lam ^ 2 * P.μ * P.ω - P.β * P.δ * P.γ * P.lam * P.μ * P.ω * P.ρ

/-- **Coefficient `B` of the hyperbola.** `B = β δ² γ μ ω² ρ - 2 b β² δ λ μ ω²`.

Source: D. Hull-Nye, T. Meadows, S. R. Smith and E. J. Schwartz, Viruses 15(3) (2023), 691,
Equation (7b). -/
def coeffB : ℝ :=
  P.β * P.δ ^ 2 * P.γ * P.μ * P.ω ^ 2 * P.ρ - 2 * P.b * P.β ^ 2 * P.δ * P.lam * P.μ * P.ω ^ 2

/-- **Coefficient `C` of the hyperbola.** `C = b β² δ² μ ω³`.

Source: D. Hull-Nye, T. Meadows, S. R. Smith and E. J. Schwartz, Viruses 15(3) (2023), 691,
Equation (7c). -/
def coeffC : ℝ := P.b * P.β ^ 2 * P.δ ^ 2 * P.μ * P.ω ^ 3

/-- **Coefficient `D` of the hyperbola.** `D = δ² f ω² ρ²`.

Source: D. Hull-Nye, T. Meadows, S. R. Smith and E. J. Schwartz, Viruses 15(3) (2023), 691,
Equation (7d). -/
def coeffD : ℝ := P.δ ^ 2 * P.f * P.ω ^ 2 * P.ρ ^ 2

/-- **Left-hand side of the threshold hyperbola.** `H(α, ψ) = A ψ² + B ψ + C - D α ψ` at the
antibody and CTL proliferation rates `α` and `ψ`, with the coefficients `coeffA`, `coeffB`,
`coeffC` and `coeffD`. Its zero set is the hyperbola of Equation (6), which the source calls
degenerate.

Source: D. Hull-Nye, T. Meadows, S. R. Smith and E. J. Schwartz, Viruses 15(3) (2023), 691,
Equation (6). -/
def hyperbola (α ψ : ℝ) : ℝ :=
  P.coeffA * ψ ^ 2 + P.coeffB * ψ + P.coeffC - P.coeffD * α * ψ

lemma vHat_pos {α ψ : ℝ} (hα : 0 < α) (hψ : 0 < ψ) : 0 < P.vHat α ψ := by
  have hρ := P.ρ_pos; have hb := P.b_pos; have hγ := P.γ_pos; have hf := P.f_pos
  have hω := P.ω_pos; have hμ := P.μ_pos
  unfold vHat
  refine div_pos ?_ (by positivity)
  have hlt : P.γ * P.μ * ψ < √((P.γ * P.μ * ψ) ^ 2 + 4 * ψ * P.f * α * P.b * P.ω * P.μ) := by
    rw [Real.lt_sqrt (by positivity)]
    have : 0 < 4 * ψ * P.f * α * P.b * P.ω * P.μ := by positivity
    linarith
  linarith

lemma vHat_root {α ψ : ℝ} (hα : 0 < α) (hψ : 0 < ψ) :
    ψ * (P.f * α * P.vHat α ψ ^ 2 + P.γ * P.μ * P.vHat α ψ) = P.b * P.ω * P.μ := by
  have hb := P.b_pos; have hγ := P.γ_pos; have hf := P.f_pos
  have hω := P.ω_pos; have hμ := P.μ_pos
  set r := √((P.γ * P.μ * ψ) ^ 2 + 4 * ψ * P.f * α * P.b * P.ω * P.μ) with hr
  have hr2 : r ^ 2 = (P.γ * P.μ * ψ) ^ 2 + 4 * ψ * P.f * α * P.b * P.ω * P.μ :=
    Real.sq_sqrt (by positivity)
  have hV : 2 * ψ * P.f * α * P.vHat α ψ = r - P.γ * P.μ * ψ := by
    unfold vHat
    rw [← hr]
    field_simp
    ring
  have h4 : (4 * ψ * P.f * α) * (ψ * (P.f * α * P.vHat α ψ ^ 2 + P.γ * P.μ * P.vHat α ψ)) =
      (4 * ψ * P.f * α) * (P.b * P.ω * P.μ) := by
    linear_combination (2 * ψ * P.f * α * P.vHat α ψ + P.γ * P.μ * ψ + r) * hV + hr2
  exact mul_left_cancel₀ (by positivity) h4

/-- **The hyperbola of the antibody–CTL threshold.** For the positive parameters
`λ` (`lam`), `ρ`, `β`, `δ`, `b`, `γ`, `f`, `ω` and `μ` of the model
`M' = λ - ρ M - β M V`, `I' = β M V - δ I - k I C`, `V' = b I - γ V - f V A`,
`C' = ψ I C - ω C`, `A' = α V - μ A`, let `R₀ = β λ b / (δ γ ρ)`,
`V̂ = (-γ μ ψ + √((γ μ ψ)² + 4 ψ f α b ω μ)) / (2 ψ f α)`, `R₁ = V̂ β λ ψ / (δ ω (ρ + β V̂))`,
`A = b β² λ² μ ω - β δ γ λ μ ω ρ`, `B = β δ² γ μ ω² ρ - 2 b β² δ λ μ ω²`, `C = b β² δ² μ ω³`,
`D = δ² f ω² ρ²` and `H(α, ψ) = A ψ² + B ψ + C - D α ψ`. Then:

* `A = β λ μ ω · δ γ ρ · (R₀ - 1)`, `B = β μ ω² δ · δ γ ρ · (1 - 2 R₀)` (the source prints
  `δ γ ρ` as a divisor of `B`; the product form is derived here), `C > 0` and `D > 0`; if
  `R₀ > 1`, then `A > 0` and `B < 0`;
* for all `α, ψ > 0`: `R₁ < R₀` (derived here); if `λ ψ ≤ δ ω` then `R₁ < 1`; and if
  `λ ψ > δ ω`, then `R₁ = 1` if and only if `H(α, ψ) = 0`, `R₁ > 1` if and only if
  `H(α, ψ) > 0`, and `R₁ < 1` if and only if `H(α, ψ) < 0` (derived here; the source squares
  `R₁ = 1` into `H = 0`);
* if `R₀ > 1`, then on the `ψ`-axis `A ψ² + B ψ + C = A (ψ - ψ₁) (ψ - ψ₂)` for every real `ψ`,
  with `ψ₁ = δ ω / λ` and `ψ₂ = R₀ / (R₀ - 1) ψ₁ = b β δ ω / (b β λ - δ γ ρ)`, and `ψ₁ < ψ₂`;
* if `R₀ > 1`, then `D / A > 0` and `-B / A > 0`; for every `α` and every `ψ > 0`,
  `H(α, ψ) = 0` if and only if `α = (A ψ + B) / D + C / (D ψ)`; and `C / (D ψ) → 0` as
  `ψ → ∞`: the curve has the slant asymptote `α = (A ψ + B) / D`, that is,
  `ψ = (D / A) α - B / A`, of positive slope `D / A` and positive intercept `-B / A` (this form
  of the curve is derived here; the source finds the asymptotes by setting `C = 0`).

By the source's stability results, the coexistence equilibrium is locally asymptotically stable
for `1 < R₁ < R₀` and the antibody-only equilibrium for `R₁ < 1 < R₀`; those results are not
stated here.

Source: D. Hull-Nye, T. Meadows, S. R. Smith and E. J. Schwartz, *Key factors and parameter
ranges for immune control of equine infectious anemia virus infection*, Viruses 15(3) (2023),
691, Equations (2)–(12), Lemma 1 and Proposition 1. -/
theorem antibody_ctl_hyperbola :
    P.coeffA = P.β * P.lam * P.μ * P.ω * (P.δ * P.γ * P.ρ) * (P.R0 - 1) ∧
    P.coeffB = P.β * P.μ * P.ω ^ 2 * P.δ * (P.δ * P.γ * P.ρ) * (1 - 2 * P.R0) ∧
    0 < P.coeffC ∧ 0 < P.coeffD ∧
    (1 < P.R0 → 0 < P.coeffA ∧ P.coeffB < 0) ∧
    (∀ α ψ : ℝ, 0 < α → 0 < ψ →
      P.R1 α ψ < P.R0 ∧
      (P.lam * ψ ≤ P.δ * P.ω → P.R1 α ψ < 1) ∧
      (P.δ * P.ω < P.lam * ψ →
        (P.R1 α ψ = 1 ↔ P.hyperbola α ψ = 0) ∧ (1 < P.R1 α ψ ↔ 0 < P.hyperbola α ψ) ∧
          (P.R1 α ψ < 1 ↔ P.hyperbola α ψ < 0))) ∧
    (1 < P.R0 →
      P.δ * P.ω / P.lam < P.R0 / (P.R0 - 1) * (P.δ * P.ω / P.lam) ∧
      P.R0 / (P.R0 - 1) * (P.δ * P.ω / P.lam) =
        P.b * P.β * P.δ * P.ω / (P.b * P.β * P.lam - P.δ * P.γ * P.ρ) ∧
      ∀ ψ : ℝ, P.coeffA * ψ ^ 2 + P.coeffB * ψ + P.coeffC =
        P.coeffA * (ψ - P.δ * P.ω / P.lam) * (ψ - P.R0 / (P.R0 - 1) * (P.δ * P.ω / P.lam))) ∧
    (1 < P.R0 →
      0 < P.coeffD / P.coeffA ∧ 0 < -P.coeffB / P.coeffA ∧
      (∀ α ψ : ℝ, 0 < ψ → (P.hyperbola α ψ = 0 ↔
        α = (P.coeffA * ψ + P.coeffB) / P.coeffD + P.coeffC / (P.coeffD * ψ))) ∧
      Tendsto (fun ψ : ℝ => P.coeffC / (P.coeffD * ψ)) atTop (𝓝 0)) := by
  have hlam := P.lam_pos; have hρ := P.ρ_pos; have hβ := P.β_pos; have hδ := P.δ_pos
  have hb := P.b_pos; have hγ := P.γ_pos; have hf := P.f_pos; have hω := P.ω_pos
  have hμ := P.μ_pos
  have hA : P.coeffA = P.β * P.lam * P.μ * P.ω * (P.δ * P.γ * P.ρ) * (P.R0 - 1) := by
    unfold coeffA R0
    field_simp
  have hB : P.coeffB = P.β * P.μ * P.ω ^ 2 * P.δ * (P.δ * P.γ * P.ρ) * (1 - 2 * P.R0) := by
    unfold coeffB R0
    field_simp
  have hC : 0 < P.coeffC := by unfold coeffC; positivity
  have hD : 0 < P.coeffD := by unfold coeffD; positivity
  have hAB : 1 < P.R0 → 0 < P.coeffA ∧ P.coeffB < 0 := by
    intro h
    refine ⟨?_, ?_⟩
    · rw [hA]
      have : 0 < P.R0 - 1 := by linarith
      positivity
    · rw [hB]
      have : 1 - 2 * P.R0 < 0 := by linarith
      exact mul_neg_of_pos_of_neg (by positivity) this
  refine ⟨hA, hB, hC, hD, hAB, ?_, ?_, ?_⟩
  · intro α ψ hα hψ
    have hV := P.vHat_pos hα hψ
    have hroot := P.vHat_root hα hψ
    set V := P.vHat α ψ with hVdef
    have hden : 0 < P.δ * P.ω * (P.ρ + P.β * V) := by positivity
    have hR1 : P.R1 α ψ = V * P.β * P.lam * ψ / (P.δ * P.ω * (P.ρ + P.β * V)) := rfl
    -- `R₁ - 1` has the sign of `E`
    have hE : V * P.β * P.lam * ψ - P.δ * P.ω * (P.ρ + P.β * V) =
        V * P.β * (P.lam * ψ - P.δ * P.ω) - P.δ * P.ω * P.ρ := by ring
    refine ⟨?_, ?_, ?_⟩
    · -- `R₁ < R₀`
      have hdiff : 0 < P.b * P.ω - ψ * P.γ * V := by
        have h1 : P.μ * (P.b * P.ω - ψ * P.γ * V) = ψ * P.f * α * V ^ 2 := by
          linear_combination -hroot
        have h2 : 0 < P.μ * (P.b * P.ω - ψ * P.γ * V) := by rw [h1]; positivity
        exact (pos_iff_pos_of_mul_pos h2).1 hμ
      rw [hR1, R0, div_lt_div_iff₀ hden (by positivity)]
      have key : P.β * P.lam * P.b * (P.δ * P.ω * (P.ρ + P.β * V)) -
          V * P.β * P.lam * ψ * (P.δ * P.γ * P.ρ) =
          P.β * P.lam * P.δ * (P.ρ * (P.b * P.ω - ψ * P.γ * V) + P.b * P.ω * P.β * V) := by ring
      have : 0 < P.β * P.lam * P.δ * (P.ρ * (P.b * P.ω - ψ * P.γ * V) + P.b * P.ω * P.β * V) :=
        mul_pos (by positivity) (add_pos (mul_pos hρ hdiff) (by positivity))
      linarith
    · intro hle
      rw [hR1, div_lt_one hden]
      have : V * P.β * (P.lam * ψ - P.δ * P.ω) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      have : 0 < P.δ * P.ω * P.ρ := by positivity
      linarith
    · intro hlt
      have hs : 0 < P.lam * ψ - P.δ * P.ω := by linarith
      have hK : 0 < P.f * α * P.δ * P.ω * P.ρ +
          P.β * (P.lam * ψ - P.δ * P.ω) * (P.f * α * V + P.γ * P.μ) := by positivity
      have hH : P.hyperbola α ψ = ψ * (P.f * α * P.δ * P.ω * P.ρ +
          P.β * (P.lam * ψ - P.δ * P.ω) * (P.f * α * V + P.γ * P.μ)) *
          (V * P.β * (P.lam * ψ - P.δ * P.ω) - P.δ * P.ω * P.ρ) := by
        unfold hyperbola coeffA coeffB coeffC coeffD
        linear_combination (-(P.β * (P.lam * ψ - P.δ * P.ω)) ^ 2) * hroot
      have hc : 0 < ψ * (P.f * α * P.δ * P.ω * P.ρ +
          P.β * (P.lam * ψ - P.δ * P.ω) * (P.f * α * V + P.γ * P.μ)) := mul_pos hψ hK
      rw [hH]
      set c := ψ * (P.f * α * P.δ * P.ω * P.ρ +
          P.β * (P.lam * ψ - P.δ * P.ω) * (P.f * α * V + P.γ * P.μ))
      set E := V * P.β * (P.lam * ψ - P.δ * P.ω) - P.δ * P.ω * P.ρ with hEdef
      refine ⟨?_, ?_, ?_⟩
      · rw [hR1, div_eq_one_iff_eq hden.ne']
        constructor
        · intro h
          have : E = 0 := by linarith [hE, hEdef]
          rw [this, mul_zero]
        · intro h
          have hE0 : E = 0 := (mul_eq_zero.1 h).resolve_left hc.ne'
          linarith
      · rw [hR1, one_lt_div hden]
        constructor
        · intro h
          have : 0 < E := by linarith [hE, hEdef]
          exact mul_pos hc this
        · intro h
          have : 0 < E := (pos_iff_pos_of_mul_pos h).1 hc
          linarith
      · rw [hR1, div_lt_one hden]
        constructor
        · intro h
          have : E < 0 := by linarith [hE, hEdef]
          exact mul_neg_of_pos_of_neg hc this
        · intro h
          have : E < 0 := by
            by_contra hcon
            push Not at hcon
            have := mul_nonneg hc.le hcon
            linarith
          linarith
  · intro h
    have hR0 : P.R0 - 1 ≠ 0 := by linarith
    have hgt : P.δ * P.γ * P.ρ < P.b * P.β * P.lam := by
      have : 1 < P.β * P.lam * P.b / (P.δ * P.γ * P.ρ) := h
      rw [one_lt_div (by positivity)] at this
      linarith
    refine ⟨?_, ?_, fun ψ => ?_⟩
    · have hψ1 : 0 < P.δ * P.ω / P.lam := by positivity
      have : 1 < P.R0 / (P.R0 - 1) := by
        rw [one_lt_div (by linarith)]
        linarith
      nlinarith
    · unfold R0
      have : P.b * P.β * P.lam - P.δ * P.γ * P.ρ ≠ 0 := by linarith
      field_simp
    · have hC' : P.coeffC = P.β * P.μ * P.ω ^ 3 * P.δ ^ 3 * P.γ * P.ρ * P.R0 / P.lam := by
        unfold coeffC R0
        field_simp
      rw [hA, hB, hC']
      field_simp
      ring
  · intro h
    obtain ⟨hA0, hB0⟩ := hAB h
    refine ⟨div_pos hD hA0, div_pos (by linarith) hA0, fun α ψ hψ => ?_, ?_⟩
    · have hsplit : (P.coeffA * ψ + P.coeffB) / P.coeffD + P.coeffC / (P.coeffD * ψ) =
          (P.coeffA * ψ ^ 2 + P.coeffB * ψ + P.coeffC) / (P.coeffD * ψ) := by
        field_simp
      rw [hsplit, eq_div_iff (by positivity), hyperbola]
      constructor <;> intro h' <;> linarith
    · exact tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop hD tendsto_id)

end Params

end Domains.Biology.Epidemiology.AntibodyCTLHyperbola
