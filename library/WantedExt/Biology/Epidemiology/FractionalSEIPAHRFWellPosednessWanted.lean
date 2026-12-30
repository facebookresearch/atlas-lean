/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SuperSpreaderReproductionNumber
public import MathlibExt.Analysis.Calculus.CaputoDeriv

/-!
# Well-posedness of the Caputo fractional SEIPAHRF model

In the Caputo fractional COVID-19 model of Ndaïrou and Torres, a population of size `N` is split
into eight classes: susceptible `S`, exposed `E`, symptomatic infectious `I`, super-spreaders `P`,
asymptomatic `A`, hospitalized `H`, recovered `R` and dead `F`. Each class has a Caputo
derivative of order `α` with lower terminal `0`, given by the same right sides as the
integer-order model of `Domains.Biology.Epidemiology.SuperSpreaderR0`. The well-posedness
statement says that nonnegative initial data give a unique solution on `[0, ∞)`, and that it
stays in the region where every class is nonnegative and the total is at most `N`.

The classes are the constructors of `Domains.Biology.Epidemiology.SuperSpreaderR0.Compartment`.
The right sides are written out here rather than through
`Domains.Biology.Epidemiology.SuperSpreaderR0.field`, because that definition takes the bundled
parameters `Params`, whose transmission, latency, hospitalization, recovery and death rates are all
strictly positive; the statement here needs only nonnegative rates.

## Reference

* F. Ndaïrou and D. F. M. Torres, "Mathematical analysis of a fractional COVID-19 model applied to
  Wuhan, Spain and Portugal", arXiv:2106.15407 (2021), Section 3 (model) and Section 4,
  Theorem 1, https://doi.org/10.48550/arXiv.2106.15407; published in Axioms 10 (2021), 135,
  https://doi.org/10.3390/axioms10030135.
-/

@[expose] public section

open MetaMathlibExt Domains.Biology.Epidemiology.SuperSpreaderR0

namespace WantedExt.Biology.Epidemiology.FractionalSEIPAHRFWellPosednessWanted

/-- **Well-posedness of the Caputo fractional SEIPAHRF model.** Let `α`, the rates `β`, `β'`,
`l`, `κ`, `ρ₁`, `ρ₂`, `γa`, `γi`, `γr`, `δi`, `δp`, `δh`, the population size `N` and the initial
state `x₀` be given, and write `ϖi = γa + γi + δi`, `ϖp = γa + γi + δp`, `ϖh = γr + δh` and
`λ(y) = (y_S / N) (β y_I + l β y_H + β' y_P)` for the force of infection at a state `y`.
A solution is a function `x` of time with values in the eight classes such that `x 0 = x₀`, each
class is continuous on `[0, ∞)`, and for every `t > 0` the classes have Caputo derivatives of
order `α`

`D^α S = -λ(x)`, `D^α E = λ(x) - κ E`,
`D^α I = κ ρ₁ E - ϖi I`, `D^α P = κ ρ₂ E - ϖp P`,
`D^α A = κ (1 - ρ₁ - ρ₂) E`, `D^α H = γa (I + P) - ϖh H`,
`D^α R = γi (I + P) + γr H`, `D^α F = δi I + δp P + δh H`.

Here `D^α` is the Caputo derivative with lower terminal `0` in the sense of `HasCaputoDerivAt`:
for `0 < α < 1`, `f` is differentiable on `(0, t)`, `ξ ↦ (t - ξ) ^ (-α) * f'(ξ)` is integrable
on `[0, t]` and `D^α f(t) = Γ(1 - α)⁻¹ ∫₀ᵗ (t - ξ) ^ (-α) f'(ξ) dξ`; for `α = 1` it is the
ordinary derivative; for any other `α` no function has one. Let `Ω` be the set of states whose
eight entries are nonnegative and add up to at most `N`.

The statement has two parts.

* **Uniqueness:** two solutions agree at every time `t ≥ 0`. This part assumes nothing about the
  order, the rates, `N` or `x₀`.
* **Existence and invariance:** if `0 < α ≤ 1`, the rates `β`, `β'`, `l`, `κ`, `γa`, `γi`, `γr`,
  `δi`, `δp`, `δh` are nonnegative, `ρ₁, ρ₂ ≥ 0` with `ρ₁ + ρ₂ ≤ 1`, and `x₀ ∈ Ω`, then a
  solution exists and `x t ∈ Ω` for every `t ≥ 0`.

The page states the result for `0 < α < 1`, with `N` the constant total population and
nonnegative initial data; the statement here also covers the ordinary case `α = 1`, and it asks
of the initial data only that they lie in `Ω`, which includes the page's case where the eight
classes add up to `N`. It does not assume `N > 0`: `x₀ ∈ Ω` forces `N ≥ 0`, and when `N = 0` the
data are zero (with the convention `y / 0 = 0` the force of infection then vanishes).

Source: F. Ndaïrou and D. F. M. Torres, arXiv:2106.15407 (2021), Section 3 and Section 4,
Theorem 1, https://doi.org/10.48550/arXiv.2106.15407. -/
theorem_wanted fractionalSEIPAHRF_wellPosed (α β β' l κ ρ₁ ρ₂ γa γi γr δi δp δh N : ℝ)
    (x₀ : Compartment → ℝ) :
    let ϖi := γa + γi + δi
    let ϖp := γa + γi + δp
    let ϖh := γr + δh
    let force : (Compartment → ℝ) → ℝ := fun y =>
      y .S / N * (β * y .I + l * β * y .H + β' * y .P)
    let IsSolution : (ℝ → Compartment → ℝ) → Prop := fun x =>
      x 0 = x₀ ∧ (∀ c, ContinuousOn (fun t => x t c) (Set.Ici 0)) ∧
        ∀ t, 0 < t →
          HasCaputoDerivAt α (fun s => x s .S) (-force (x t)) t ∧
          HasCaputoDerivAt α (fun s => x s .E) (force (x t) - κ * x t .E) t ∧
          HasCaputoDerivAt α (fun s => x s .I) (κ * ρ₁ * x t .E - ϖi * x t .I) t ∧
          HasCaputoDerivAt α (fun s => x s .P) (κ * ρ₂ * x t .E - ϖp * x t .P) t ∧
          HasCaputoDerivAt α (fun s => x s .A) (κ * (1 - ρ₁ - ρ₂) * x t .E) t ∧
          HasCaputoDerivAt α (fun s => x s .H) (γa * (x t .I + x t .P) - ϖh * x t .H) t ∧
          HasCaputoDerivAt α (fun s => x s .R) (γi * (x t .I + x t .P) + γr * x t .H) t ∧
          HasCaputoDerivAt α (fun s => x s .F) (δi * x t .I + δp * x t .P + δh * x t .H) t
    let Ω : Set (Compartment → ℝ) := {y | (∀ c, 0 ≤ y c) ∧
      y .S + y .E + y .I + y .P + y .A + y .H + y .R + y .F ≤ N}
    (∀ x y, IsSolution x → IsSolution y → ∀ t, 0 ≤ t → x t = y t) ∧
      (0 < α → α ≤ 1 → 0 ≤ β → 0 ≤ β' → 0 ≤ l → 0 ≤ κ → 0 ≤ ρ₁ → 0 ≤ ρ₂ →
        ρ₁ + ρ₂ ≤ 1 → 0 ≤ γa → 0 ≤ γi → 0 ≤ γr → 0 ≤ δi → 0 ≤ δp → 0 ≤ δh → x₀ ∈ Ω →
        ∃ x, IsSolution x ∧ ∀ t, 0 ≤ t → x t ∈ Ω)

end WantedExt.Biology.Epidemiology.FractionalSEIPAHRFWellPosednessWanted
