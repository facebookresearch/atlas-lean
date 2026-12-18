/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic

@[expose] public section

open scoped BigOperators

namespace WantedExt.Biology.Biochemistry.AdairBindingPolynomialWanted

/-- **Adair binding polynomial and fractional saturation.** In the ideal mass-action model,
a macromolecule with `N ≥ 1` ligand sites has fixed cumulative association constants `βᵢ ≥ 0`
for `i = 0, …, N`, with `β₀ = 1` and `β_N > 0`. Concentrations are real numerical values in molar
units and `βᵢ` is in inverse molar units to power `i`; units are not part of the types.
For free ligand concentration `x > 0` and unliganded concentration `u = [PX₀] > 0`, the
aggregate concentration of species with exactly `i` ligands is `[PXᵢ] = βᵢ u x^i`.

The binding polynomial `P` has monomials `βᵢ X^i` summed over `i = 0, …, N`. For `x ≥ 0`,
the species fractions are `pᵢ(x) = βᵢ x^i / P(x)`. Natural powers give `0^0 = 1`, so
`P(0) = 1`, `p₀(0) = 1`, and `pᵢ(0) = 0` for `1 ≤ i ≤ N`. On the entire nonnegative
concentration domain, `P(x) ≥ 1`, each `pᵢ(x) ≥ 0`, and the fractions sum to one.

The mean occupancy is `∑ᵢ i pᵢ(x)` over `i = 0, …, N`. The fractional saturation `Y(x)`
is the mean occupancy divided by `N`, equivalently `(1/N) (∑ᵢ i βᵢ x^i) / (1 + ∑ᵢ βᵢ x^i)`
with both sums over `i = 1, …, N`. For `1 ≤ i ≤ N` with `βᵢ₋₁ > 0`, the stepwise (Klotz)
association constant is `Kᵢ = βᵢ / βᵢ₋₁`; no value is specified at a zero preceding coefficient.
The six components are the aggregate concentrations, polynomial, species fractions, mean
occupancy, fractional saturation, and stepwise constants, in that order.

The source hypotheses `N ≥ 1` and `β_N > 0` are retained as `_hN` and `_hβ_last`, although
no component requires them. If `N = 0`, Lean's convention `x / 0 = 0` makes both saturation
formulas zero. If `β_N = 0` and the other hypotheses hold, all clauses remain valid.

Sources: M. I. Stefan and N. Le Novère, “Cooperative binding”, *PLoS Computational Biology*
9(6) (2013), e1003106, https://doi.org/10.1371/journal.pcbi.1003106, “The Adair Equation”
and “The Klotz Equation”; H. Abeliovich, “An empirical extremum principle for the Hill
coefficient in ligand-protein interactions showing negative cooperativity”, *Biophysical Journal*
89(1) (2005), 76–79, https://doi.org/10.1529/biophysj.105.060194, “Theory”, equations (1)–(2);
N. Kaihnsa, Y. Ren, M. Safey El Din and J. W. R. Martini, “Cooperativity, absolute interaction,
and algebraic optimization”, *Journal of Mathematical Biology* 81(4–5) (2020), 1169–1191,
https://doi.org/10.1007/s00285-020-01540-8, §2, Definitions 2.1–2.2. -/
public def_wanted adairBindingPolynomial (N : ℕ) (_hN : 1 ≤ N) (β : Fin (N + 1) → ℝ)
    (hβ_nonneg : ∀ i, 0 ≤ β i) (hβ_zero : β 0 = 1) (_hβ_last : 0 < β (Fin.last N)) :
    let Positive := {x : ℝ // 0 < x}
    let Nonnegative := {x : ℝ // 0 ≤ x}
    { model : (Positive → Positive → Fin (N + 1) → ℝ) × Polynomial ℝ ×
        (Nonnegative → Fin (N + 1) → ℝ) × (Nonnegative → ℝ) × (Nonnegative → ℝ) ×
        ((j : Fin N) → 0 < β j.castSucc → ℝ) //
      let (species, P, p, occupancy, Y, K) := model
      let x₀ : Nonnegative := ⟨0, le_rfl⟩
      (∀ x u i, species x u i = β i * (u : ℝ) * (x : ℝ) ^ i.val) ∧
      (P = ∑ i : Fin (N + 1), Polynomial.monomial i.val (β i)) ∧
      (∀ (x : Nonnegative) i, p x i = β i * (x : ℝ) ^ i.val / P.eval (x : ℝ)) ∧
      (P.eval 0 = 1 ∧ p x₀ 0 = 1 ∧ ∀ j : Fin N, p x₀ j.succ = 0) ∧
      (∀ x : Nonnegative, 1 ≤ P.eval (x : ℝ) ∧ (∀ i, 0 ≤ p x i) ∧ (∑ i, p x i) = 1) ∧
      (∀ x, occupancy x = ∑ i : Fin (N + 1), (i.val : ℝ) * p x i) ∧
      (∀ x, Y x = occupancy x / (N : ℝ) ∧
        Y x = (1 / (N : ℝ)) *
          ((∑ j : Fin N, (j.succ.val : ℝ) * β j.succ * (x : ℝ) ^ j.succ.val) /
            (1 + ∑ j : Fin N, β j.succ * (x : ℝ) ^ j.succ.val))) ∧
      (∀ (j : Fin N) (h : 0 < β j.castSucc), K j h = β j.succ / β j.castSucc) }

end WantedExt.Biology.Biochemistry.AdairBindingPolynomialWanted
