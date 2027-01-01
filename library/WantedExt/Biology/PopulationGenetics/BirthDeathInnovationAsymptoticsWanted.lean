/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.BirthDeathInnovation
public import MathlibExt.Probability.Distributions.NegativeBinomialSplitting
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Order of balance determines the family-size asymptotics of the BDIM

The equilibrium `f_eq = bdimEquilibrium lam del ν` of the master birth, death and innovation
model (BDIM), `f_eq i = (ν / del i) ∏_{j=1}^{i-1} lam j / del j`, is that of
`Domains.Biology.PopulationGenetics.BirthDeathInnovation`, which proves it is the unique
equilibrium for every number `N ≥ 2` of classes (`bdim_equilibrium_spec`). It does not depend on
`N`, and the equilibrium frequencies `p i = f_eq i / F_eq` divide it by a total `F_eq` that does
not depend on `i`. This file states how the ratio `χ(i) = lam (i - 1) / del i` of consecutive
rates fixes the behaviour of `f_eq i` as `i → ∞`: hyper-exponential, exponential times a power,
a power, or a constant, according to the order at which birth and death are balanced
(Karev et al. 2002, Theorem 1 and Corollaries 1–3), and the linear BDIM's equilibrium as a ratio
of Gamma functions.

## Main results

* `order_of_balance_family_size_asymptotics` (wanted): the four asymptotic classes, the
  power-law criterion, the negative binomial and logarithmic tails, and the linear BDIM.

## References

* G. P. Karev, Y. I. Wolf, A. Y. Rzhetsky, F. S. Berezovskaya and E. V. Koonin, "Birth and death
  of protein domains: a simple model of evolution explains power law behavior", BMC Evol. Biol. 2
  (2002) 18, Eqs. (3.9)–(3.12), Theorem 1, Corollaries 1–3 and Eqs. (5.7)–(5.10),
  https://doi.org/10.1186/1471-2148-2-18.
-/

@[expose] public section

namespace WantedExt.Biology.PopulationGenetics.BirthDeathInnovationAsymptoticsWanted

open Filter Real Asymptotics ProbabilityTheory
open scoped Topology
open Domains.Biology.PopulationGenetics.BirthDeathInnovation (bdimEquilibrium)

/-- **Order of balance determines family-size asymptotics** (Karev et al., Theorem 1 and
Corollaries 1–3). Let `ν > 0`. Write `q ∼ r` for sequences `q r : ℕ → ℝ` when `q i / r i` tends
to a constant `C` with `0 < C < ∞` as `i → ∞`.

Master BDIM: let the birth rates `lam i` and death rates `del i` be positive for `i ≥ 1`, let
`f_eq = bdimEquilibrium lam del ν` and `χ(i) = lam (i - 1) / del i`, and let `s a θ : ℝ` with
`θ > 0` be such that `χ(i) = i ^ s θ (1 + a / i + O(1 / i²))` as `i → ∞`, that is,
`χ(i) / (i ^ s θ) - 1 - a / i = O(1 / i²)`. Then:
* `f_eq i ∼ Γ(i + 1) ^ s θ ^ i i ^ a` (the non-balanced case `s ≠ 0`; the other cases are its
  readings);
* if `s = 0`, then `f_eq i ∼ θ ^ i i ^ a` (the first-order balanced case `θ ≠ 1`);
* if `s = 0` and `θ = 1`, then `f_eq i ∼ i ^ a` (the second-order balanced case `a ≠ 0`);
* if `s = 0`, `θ = 1` and `a = 0` (high-order balanced), then `f_eq i ∼ 1`;
* `f_eq` has power-law asymptotics, `f_eq i ∼ i ^ γ` for some real `γ ≠ 0`, if and only if
  `s = 0`, `θ = 1` and `a ≠ 0` (second-order balanced);
* if `s = 0`, `θ < 1` and `a > -1`, then `f_eq i` is `∼` the negative binomial (Pascal) mass
  `negBinomialPMF (a + 1) (1 - θ) i = (a + 1)^{(i)} / i! · (1 - θ) ^ (a + 1) θ ^ i`;
* if `s = 0`, `θ < 1` and `a = -1`, then `f_eq i` is `∼` the logarithmic mass
  `θ ^ i / (i (-log (1 - θ)))`.

Dividing `f_eq` by the total `F_eq` of any number of classes multiplies it by a positive
constant, so the frequencies `p i = f_eq i / F_eq` have the same `∼` classes. The factor in the
first clause is `Γ(i + 1) ^ s`: Karev et al.'s Theorem 1(i) writes `Γ(i) ^ s`, an off-by-one
misprint (for `χ(i) = i`, `f_eq i = f_eq 1 · i!`, whose ratio to `Γ(i)` is `i`). A constant
(`γ = 0`, the high-order balanced case) is not counted as a power law, as the criterion's "only
if" requires.

Linear BDIM: let `λ = lamc > 0`, `δ = delc > 0` and `a, b > -1`, so that the rates
`lam i = λ (i + a)` and `del i = δ (i + b)` are positive for `i ≥ 1`, let `θ = λ / δ` and
`f_eq = bdimEquilibrium lam del ν`. Then:
* `f_eq i = (Γ(1 + b) / Γ(1 + a)) (ν / δ) θ ^ (i - 1) Γ(i + a) / Γ(i + 1 + b)` for `i ≥ 1`;
* `f_eq i ∼ θ ^ i i ^ (a - b - 1)`;
* if `λ = δ`, then `f_eq i ∼ i ^ (a - b - 1)`, a generalized Pareto tail with exponent
  `a - b - 1`, and that exponent is below `-1` exactly when `a < b`.

Source: G. P. Karev, Y. I. Wolf, A. Y. Rzhetsky, F. S. Berezovskaya and E. V. Koonin, "Birth and
death of protein domains: a simple model of evolution explains power law behavior", BMC Evol.
Biol. 2 (2002) 18, https://doi.org/10.1186/1471-2148-2-18 (Eqs. (3.9)–(3.12), Theorem 1,
Corollaries 1–3 and Eqs. (5.7)–(5.10)). -/
theorem_wanted order_of_balance_family_size_asymptotics {ν : ℝ} (hν : 0 < ν) :
    let Sim : (ℕ → ℝ) → (ℕ → ℝ) → Prop := fun q r =>
      ∃ C : ℝ, 0 < C ∧ Tendsto (fun i : ℕ => q i / r i) atTop (𝓝 C)
    (∀ lam del : ℕ → ℝ, (∀ i : ℕ, 1 ≤ i → 0 < lam i) → (∀ i : ℕ, 1 ≤ i → 0 < del i) →
      ∀ s a θ : ℝ, 0 < θ →
      (fun i : ℕ => lam (i - 1) / del i / ((i : ℝ) ^ s * θ) - 1 - a / (i : ℝ)) =O[atTop]
        (fun i : ℕ => 1 / (i : ℝ) ^ 2) →
      let fEq := bdimEquilibrium lam del ν
      Sim fEq (fun i => Gamma ((i : ℝ) + 1) ^ s * θ ^ i * (i : ℝ) ^ a) ∧
      (s = 0 → Sim fEq (fun i => θ ^ i * (i : ℝ) ^ a)) ∧
      (s = 0 → θ = 1 → Sim fEq (fun i => (i : ℝ) ^ a)) ∧
      (s = 0 → θ = 1 → a = 0 → Sim fEq (fun _ => 1)) ∧
      ((∃ γ : ℝ, γ ≠ 0 ∧ Sim fEq (fun i => (i : ℝ) ^ γ)) ↔ s = 0 ∧ θ = 1 ∧ a ≠ 0) ∧
      (s = 0 → θ < 1 → -1 < a → Sim fEq (fun i => negBinomialPMF (a + 1) (1 - θ) i)) ∧
      (s = 0 → θ < 1 → a = -1 → Sim fEq (fun i => θ ^ i / ((i : ℝ) * -log (1 - θ))))) ∧
    (∀ lamc delc a b : ℝ, 0 < lamc → 0 < delc → -1 < a → -1 < b →
      let fEq := bdimEquilibrium (fun i : ℕ => lamc * ((i : ℝ) + a))
        (fun i : ℕ => delc * ((i : ℝ) + b)) ν
      let θ := lamc / delc
      (∀ i : ℕ, 1 ≤ i → fEq i = Gamma (1 + b) / Gamma (1 + a) * (ν / delc) * θ ^ (i - 1) *
        (Gamma ((i : ℝ) + a) / Gamma ((i : ℝ) + 1 + b))) ∧
      Sim fEq (fun i => θ ^ i * (i : ℝ) ^ (a - b - 1)) ∧
      (lamc = delc → Sim fEq (fun i => (i : ℝ) ^ (a - b - 1))) ∧
      (a - b - 1 < -1 ↔ a < b))

end WantedExt.Biology.PopulationGenetics.BirthDeathInnovationAsymptoticsWanted
