/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Optimal allocation of a leaky vaccine between two groups
-/

@[expose] public section

namespace WantedExt.Biology.TwoGroupVaccineAllocationWanted

open Real

/-- Parameters of the homogeneously mixing two-group SIR model with a leaky vaccine: the group
sizes `N₁`, `N₂` as fractions of the population, the factor `σ` by which group 2 is more
susceptible than group 1, the factor `ε` by which vaccination multiplies susceptibility (vaccine
efficacy `1 - ε`), the transmission rate `β` and the recovery rate `γ`.

Source: N. Gavish and G. Katriel, Proc. R. Soc. B 289 (2022), 20221525; arXiv:2202.03909,
Section 3 and Appendix B.1. -/
structure Params where
  /-- Fraction of the population in the less susceptible group 1. -/
  N₁ : ℝ
  /-- Fraction of the population in the more susceptible group 2. -/
  N₂ : ℝ
  /-- Susceptibility of group 2 relative to group 1. -/
  σ : ℝ
  /-- Susceptibility of a vaccinated individual relative to an unvaccinated one of its group. -/
  ε : ℝ
  /-- Transmission rate. -/
  β : ℝ
  /-- Recovery rate. -/
  γ : ℝ

/-- The model's assumptions: positive group sizes with `N₁ + N₂ = 1`, `σ > 1`, `0 < ε < 1`, and
positive transmission and recovery rates.

Source: N. Gavish and G. Katriel, Proc. R. Soc. B 289 (2022), 20221525; arXiv:2202.03909,
Section 3 and Appendix B.1; `ε ∈ (0, 1)` as assumed in the proof of Lemma 4 (Appendix B.2). -/
structure Params.Valid (P : Params) : Prop where
  N₁_pos : 0 < P.N₁
  N₂_pos : 0 < P.N₂
  N₁_add_N₂ : P.N₁ + P.N₂ = 1
  one_lt_σ : 1 < P.σ
  ε_pos : 0 < P.ε
  ε_lt_one : P.ε < 1
  β_pos : 0 < P.β
  γ_pos : 0 < P.γ

/-- The basic reproduction number `R₀ = (β / γ) (N₁ + σ N₂)` of the unvaccinated population.

Source: N. Gavish and G. Katriel, Proc. R. Soc. B 289 (2022), 20221525; arXiv:2202.03909,
Section 3 and Appendix B.1. -/
noncomputable def Params.reproductionNumber (P : Params) : ℝ :=
  P.β / P.γ * (P.N₁ + P.σ * P.N₂)

/-- An allocation of total coverage `v`: fractions `v₁, v₂ ≥ 0` of the population, vaccinated in
groups 1 and 2 before the outbreak, with `v₁ + v₂ = v`.

Source: N. Gavish and G. Katriel, Proc. R. Soc. B 289 (2022), 20221525; arXiv:2202.03909,
Section 3, problem (6). -/
def IsAllocation (v v₁ v₂ : ℝ) : Prop :=
  0 ≤ v₁ ∧ 0 ≤ v₂ ∧ v₁ + v₂ = v

/-- The final size `Z(v₁, v₂)` for vanishing initial infection after vaccinating fractions `v₁`
and `v₂` of the population in groups 1 and 2: the supremum of the solutions `Z ∈ [0, 1]` (when
`N₁ + N₂ = 1`, among them `Z = 0`) of the final-size equation
`1 - (N₁ - v₁) e^{-βZ/γ} - (N₂ - v₂) e^{-σβZ/γ} - v₁ e^{-εβZ/γ} - v₂ e^{-σεβZ/γ} = Z`.

Source: N. Gavish and G. Katriel, Proc. R. Soc. B 289 (2022), 20221525; arXiv:2202.03909,
Section 3, equation (5); the value `0` when (5) has no positive root follows the remark after
Lemma 3 (Appendix B.2). -/
noncomputable def Params.finalSize (P : Params) (v₁ v₂ : ℝ) : ℝ :=
  sSup {Z : ℝ | Z ∈ Set.Icc 0 1 ∧
    1 - (P.N₁ - v₁) * exp (-(P.β / P.γ * Z)) - (P.N₂ - v₂) * exp (-(P.σ * (P.β / P.γ) * Z)) -
        v₁ * exp (-(P.ε * (P.β / P.γ) * Z)) - v₂ * exp (-(P.σ * P.ε * (P.β / P.γ) * Z)) = Z}

/-- `(v₁, v₂)` is an optimal allocation of coverage `v`: an allocation whose final size is at most
that of every allocation of coverage `v`.

Source: N. Gavish and G. Katriel, Proc. R. Soc. B 289 (2022), 20221525; arXiv:2202.03909,
Section 3, problem (6). -/
def Params.IsOptimal (P : Params) (v v₁ v₂ : ℝ) : Prop :=
  IsAllocation v v₁ v₂ ∧ ∀ w₁ w₂, IsAllocation v w₁ w₂ → P.finalSize v₁ v₂ ≤ P.finalSize w₁ w₂

/-- The function `x - x^σ - x^ε + x^{σε}` (real powers) whose unique root in `(0, 1)`, when
`σ > 1` and `0 < ε < 1`, enters the switching threshold.

Source: N. Gavish and G. Katriel, Proc. R. Soc. B 289 (2022), 20221525; arXiv:2202.03909,
Section 3, Theorem 2, and Appendix B.2, equation (45). -/
noncomputable def Params.switchFunction (P : Params) (x : ℝ) : ℝ :=
  x - x ^ P.σ - x ^ P.ε + x ^ (P.σ * P.ε)

/-- The switching threshold `R₀* = (N₁ + σ N₂) ln(1/α) / (1 - N₁ α - N₂ α^σ - v (α^ε - α))` at
coverage `v` and `α`.

Source: N. Gavish and G. Katriel, Proc. R. Soc. B 289 (2022), 20221525; arXiv:2202.03909,
Section 3, Theorem 2, and Appendix B.1, equation (39). -/
noncomputable def Params.switchThreshold (P : Params) (v α : ℝ) : ℝ :=
  (P.N₁ + P.σ * P.N₂) * log (1 / α) / (1 - P.N₁ * α - P.N₂ * α ^ P.σ - v * (α ^ P.ε - α))

/-- The herd-immunity threshold `R_h = (N₁ + σ N₂) / (N₁ + σ N₂ - σ (1 - ε) v)` at coverage
`v`.

Source: N. Gavish and G. Katriel, Proc. R. Soc. B 289 (2022), 20221525; arXiv:2202.03909,
Appendix B.1, equation (36), the source's `R₀^crit`. -/
noncomputable def Params.herdImmunityThreshold (P : Params) (v : ℝ) : ℝ :=
  (P.N₁ + P.σ * P.N₂) / (P.N₁ + P.σ * P.N₂ - P.σ * (1 - P.ε) * v)

/-- Sharp switch of the optimal two-group vaccine allocation. Let `0 ≤ v < min N₁ N₂`. The switch
function has exactly one root `α ∈ (0, 1)`. With `R₀*` the switching threshold at `v` and that
`α`, and `R_h` the herd-immunity threshold at `v`:

1. if `R₀ < R₀*`, the allocation `(v₁, v₂) = (0, v)`, every dose to the more susceptible group,
   is optimal, and it is the only optimal allocation when `R_h ≤ R₀`; when `R₀ < R_h`, the
   effective reproduction number `R₀ (N₁ + σ N₂ - σ (1 - ε) v) / (N₁ + σ N₂)` of `(0, v)` is below
   `1`, `Z(0, v) = 0`, and for some `δ > 0` every allocation with `v₁ < δ` has final size `0`;
2. if `R₀ > R₀*`, the allocation `(v, 0)`, every dose to the less susceptible group, is the only
   optimal allocation;
3. if `R₀ = R₀*`, every allocation of coverage `v` has the final size of `(v, 0)`.

Source: N. Gavish and G. Katriel, "Optimal vaccination at high reproductive numbers: sharp
transitions and counterintuitive allocations", Proc. R. Soc. B 289 (2022), 20221525,
https://doi.org/10.1098/rspb.2022.1525; arXiv:2202.03909,
https://doi.org/10.48550/arXiv.2202.03909, Section 3, Theorem 2, proved in Appendix B as
Theorem 3 (the root of the switch function in Lemma 4, clause 3 in Lemma 6(ii)). `R_h` is the
source's `R₀^crit` of equation (36). The source does not prove the uniqueness at `R₀ = R_h` or
the clause on allocations with small `v₁`. -/
theorem_wanted optimal_allocation_sharp_switch (P : Params) (hP : P.Valid) (v : ℝ)
    (hv₀ : 0 ≤ v) (hv : v < min P.N₁ P.N₂) :
    (∃! α : ℝ, α ∈ Set.Ioo (0 : ℝ) 1 ∧ P.switchFunction α = 0) ∧
      ∀ α ∈ Set.Ioo (0 : ℝ) 1, P.switchFunction α = 0 →
        (P.reproductionNumber < P.switchThreshold v α →
          P.IsOptimal v 0 v ∧
            (P.herdImmunityThreshold v ≤ P.reproductionNumber →
              ∀ v₁ v₂, P.IsOptimal v v₁ v₂ → v₁ = 0 ∧ v₂ = v) ∧
            (P.reproductionNumber < P.herdImmunityThreshold v →
              P.reproductionNumber * (P.N₁ + P.σ * P.N₂ - P.σ * (1 - P.ε) * v) /
                  (P.N₁ + P.σ * P.N₂) < 1 ∧
                P.finalSize 0 v = 0 ∧
                ∃ δ > 0, ∀ v₁ v₂, IsAllocation v v₁ v₂ → v₁ < δ → P.finalSize v₁ v₂ = 0)) ∧
        (P.switchThreshold v α < P.reproductionNumber →
          P.IsOptimal v v 0 ∧ ∀ v₁ v₂, P.IsOptimal v v₁ v₂ → v₁ = v ∧ v₂ = 0) ∧
        (P.reproductionNumber = P.switchThreshold v α →
          ∀ v₁ v₂, IsAllocation v v₁ v₂ → P.finalSize v₁ v₂ = P.finalSize v 0)

end WantedExt.Biology.TwoGroupVaccineAllocationWanted
