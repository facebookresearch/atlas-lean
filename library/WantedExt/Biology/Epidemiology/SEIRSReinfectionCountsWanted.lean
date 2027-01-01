/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Data.Fin.VecNotation

/-! # Infection ranks in the SEIRS model with waning immunity -/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.SEIRSReinfectionCounts

open Filter Topology

local notation "Profile" => lp (fun _ : ℕ => Fin 4 → ℝ) 1

/-- **Geometric law of reinfection counts at the SEIRS endemic equilibrium.**
The ATLAS page attributes the following result to Fang and Bliman. Take positive birth,
contact, latency exit, recovery and waning rates `b, β, σ, γ, ω` and nonnegative natural
and disease mortality rates `μ, ν`. In each row `n ≥ 0` the coordinates are susceptibles
with `n` past infections, then exposed, infectious and recovered people of rank `n + 1`.
For total infectious count `I` and population `N > 0`, each row follows the transitions
`S → E → I → R` at rates `β I / N`, `σ` and `γ`. Births `b N` enter row zero, and loss of
immunity moves recovered people to the next susceptible row at rate `ω`. All compartments
have mortality rate `μ`, with additional mortality `ν` in the infectious compartment.

For nonnegative summable initial counts with positive total exposed plus infectious count,
the claim is that there is a solution unique on every `[0,T)` for `T > 0`, strictly positive
at positive times, whose totals solve the aggregate SEIRS equations. Derivatives are taken
in the space of absolutely summable rows, from the right at zero.

Write `R₀ = σ/(σ+b) · β/(γ+ν+b)`. Below one, only the first susceptible fraction has a
nonzero limit, namely one. Above one, the claim gives a unique positive normalized equilibrium
`z = (s,e,i,r)`. For `φ = ω/((β-ν)i+b) · γ/(ω+b-νi) · i/s` in `(0,1)`, the fractions in
row `n` tend to `φⁿ (1-φ) z`, with first susceptible and infectious fractions `a = b/((β-ν)i+b)`
and `a i/s`. The conditional means are `φ/(1-φ)` past infections for susceptibles and
`1/(1-φ)` for the rank in each other compartment. When `R₀ > 1` and `ν = 0`, the claimed
formulas are `φ = γω(R₀-1)/(β(ω+b)-γω)`,
`i = ((R₀-1)/R₀) · σb(ω+b)/((γ+b)(σ+b)(ω+b)-ωγσ)` and
`1/(1-φ) = (β(ω+b)-γω)/(β(ω+b)-γωR₀)`.

Source: [M. Fang and P.-A. Bliman, *Modelling, Analysis, Observability and Identifiability of
Epidemic Dynamics with Reinfections* (Theorems 1–4, Corollaries 1–2)
(not read; unverified)][fang2022reinfections]. -/
theorem_wanted geometric_law_of_reinfection_counts (b μ β σ γ ω ν : ℝ)
    (hb : 0 < b) (hμ : 0 ≤ μ) (hβ : 0 < β) (hσ : 0 < σ) (hγ : 0 < γ) (hω : 0 < ω)
    (hν : 0 ≤ ν) (x₀ : Profile) (hnonneg : ∀ n k, 0 ≤ x₀ n k)
    (hseed : 0 < ∑' n, (x₀ n 1 + x₀ n 2)) :
    let totals := fun x : Profile => ∑' n, x n
    let population := fun z : Fin 4 → ℝ => z 0 + z 1 + z 2 + z 3
    let field := fun (inflow force : ℝ) (z : Fin 4 → ℝ) =>
      ![inflow - force * z 0 - μ * z 0, force * z 0 - (σ + μ) * z 1,
        σ * z 1 - (γ + μ + ν) * z 2, γ * z 2 - (ω + μ) * z 3]
    let solves := fun (D : Set ℝ) (x : ℝ → Profile) =>
      x 0 = x₀ ∧ ∀ t ∈ D,
        let z := totals (x t)
        let N := population z
        0 < N ∧ ∃ v : Profile, HasDerivWithinAt x v D t ∧ ∀ n : ℕ,
          let inflow := if n = 0 then b * N else ω * x t (n - 1) 3
          v n = field inflow (β * z 2 / N) (x t n)
    let R₀ := σ / (σ + b) * (β / (γ + ν + b))
    ∃ x : ℝ → Profile,
      solves (Set.Ici 0) x ∧
      (∀ T : ℝ, 0 < T → ∀ y, solves (Set.Ico 0 T) y → Set.EqOn y x (Set.Ico 0 T)) ∧
      (∀ t : ℝ, 0 < t → ∀ n k, 0 < x t n k) ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        let z := totals (x t)
        let N := population z
        HasDerivWithinAt (fun u => totals (x u))
          (field (b * N + ω * z 3) (β * z 2 / N) z) (Set.Ici 0) t) ∧
      let fractions := fun n t => (population (totals (x t)))⁻¹ • x t n
      (R₀ < 1 → ∀ n : ℕ, Tendsto (fractions n) atTop
        (𝓝 (if n = 0 then ![1, 0, 0, 0] else 0))) ∧
      (1 < R₀ →
        let endemic := fun z : Fin 4 → ℝ =>
          (∀ k, 0 < z k) ∧ population z = 1 ∧
          field (b + ω * z 3) (β * z 2) z = (b - μ - ν * z 2) • z
        ∃ z, endemic z ∧ (∀ y, endemic y → y = z) ∧
          let s := z 0
          let i := z 2
          let φ := ω / ((β - ν) * i + b) * (γ / (ω + b - ν * i)) * (i / s)
          let row := fun n : ℕ => (φ ^ n * (1 - φ)) • z
          0 < φ ∧ φ < 1 ∧
          row 0 0 = b / ((β - ν) * i + b) ∧ row 0 2 = row 0 0 * i / s ∧
          (∀ n, Tendsto (fractions n) atTop (𝓝 (row n))) ∧
          (∀ k : Fin 4, HasSum (fun n : ℕ =>
            (if k = 0 then (n : ℝ) else n + 1) * (row n k / z k))
            (if k = 0 then φ / (1 - φ) else 1 / (1 - φ))) ∧
          (ν = 0 →
            φ = γ * ω * (R₀ - 1) / (β * (ω + b) - γ * ω) ∧
            i = (R₀ - 1) / R₀ * (σ * b * (ω + b) /
              ((γ + b) * (σ + b) * (ω + b) - ω * γ * σ)) ∧
            1 / (1 - φ) = (β * (ω + b) - γ * ω) / (β * (ω + b) - γ * ω * R₀)))

end WantedExt.Biology.Epidemiology.SEIRSReinfectionCounts
