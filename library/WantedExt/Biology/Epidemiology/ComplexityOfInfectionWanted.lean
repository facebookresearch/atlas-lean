/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.ComplexityOfInfection
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-!
# Target: the COIL posterior for complexity of infection

The target states COIL's model of a SNP barcode from one blood sample and its consequences: given
the complexity of infection `C = c`, the number of lineages carrying the alternate allele at an
assay is binomial, the three true outcomes have probabilities `(1 - p) ^ c`, `p ^ c` and
`1 - (1 - p) ^ c - p ^ c`, an observed outcome has probability `∑ g, P(true g) * E g h`, and the
posterior of `C` given the observed outcomes of the assays that did not fail is Bayes' formula
with the product of these probabilities.

The default uniform prior up to the barcode's detection limit, the maximum a posteriori value and
credible sets are not part of the target: the formula holds for every prior on `{1, …, Cmax}`,
and the summaries are read off the posterior.
-/

namespace Domains.Biology.Epidemiology.ComplexityOfInfection

open MeasureTheory ProbabilityTheory
open scoped unitInterval ProbabilityTheory

/-- **COIL posterior for complexity of infection.** Let `P` be a probability law. The complexity
of infection is a measurable `C : Ω → ℕ` with `P(C = c) = π c`. Lineage `j` of the sample carries
the alternate allele at assay `i` when `L i j = true`; only the lineages `j < C` are in the
sample. The `L i j` are measurable and mutually independent, `P(L i j = true) = p i` with
`p i ∈ [0, 1]`, and the whole family `L` is independent of `C`: the lineages are independent draws
from the population, in linkage equilibrium. Let `X i` be the number of lineages `j < C` with
`L i j = true`, `G i = trueOutcome C (X i)` the true outcome of assay `i`, and
`Gobs i = N i (G i)` its observed outcome, where `N i g` is a random outcome. Then:

1. for every `c` with `π c ≠ 0`, under `P` conditioned on `C = c`, `X i` has the binomial law
   `Bin(c, p i)`;
2. for every `c` with `π c ≠ 0`, the conditional probability of `ref` given `C = c` is
   `(1 - p i) ^ c`, and for `c ≥ 1` those of `alt` and `poly` are `p i ^ c` and
   `1 - (1 - p i) ^ c - p i ^ c`;
3. suppose moreover that the `N i g` are measurable, that `P(N i g = h) = E g h` for all `i`,
   `g`, `h`, that the families `(N i g)_g` are independent over the assays `i`, and that the
   family `N` is independent of `(C, L)`; that is, given the true outcomes, assay errors are
   independent with `E g h = P(observed h | true g)`. Then for `c ≥ 1` with `π c ≠ 0`, the
   conditional probability of observing `h` at assay `i` given `C = c` is
   `observedOutcomeProb E (p i) c h = ∑ g, outcomeProb (p i) c g * E g h`; and if `π` vanishes
   outside `{1, …, Cmax}`, then for every set `S` of assays (those that did not fail), observed
   outcomes `h` and `c`, the conditional probability of `C = c` given `Gobs i = h i` for all
   `i ∈ S` is `coilPosterior π Cmax E p S h c`, that is `π c * ∏ i ∈ S, P(h i | c)` over the sum
   of the same expression over `c' ∈ {1, …, Cmax}`.

The page assumes `p i ∈ (0, 1)`; the statement allows the endpoints. The conditions `π c ≠ 0`
and `c ≥ 1` exclude conditioning on a null event and the empty sample. For `A ≥ 1`, the matrix
`E` is row-stochastic because each `E g ·` is then a law. When the conditioning event of item 3
is null, both sides of the posterior formula are `0` by Lean's conventions.

Source: K. Galinsky, C. Valim, A. Salmier, B. de Thoisy, L. Musset, E. Legrand, A. Faust,
M. L. Baniecki, D. Ndiaye, R. F. Daniels, D. L. Hartl et al., *COIL: a methodology for evaluating
malarial complexity of infection using likelihood from single nucleotide polymorphism data*,
Malaria Journal 14 (2015), 4 (Methods). -/
public theorem_wanted complexityOfInfection_coilPosterior
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {A : ℕ}
    (C : Ω → ℕ) (hC : Measurable C) (π : ℕ → ℝ) (hπ : ∀ c, P.real (C ⁻¹' {c}) = π c)
    (p : Fin A → I) (L : Fin A → ℕ → Ω → Bool) (hLm : ∀ i j, Measurable (L i j))
    (hL : ∀ i j, P.real (L i j ⁻¹' {true}) = (p i : ℝ))
    (hLind : iIndepFun (fun k : Fin A × ℕ => L k.1 k.2) P)
    (hCL : IndepFun C (fun ω (k : Fin A × ℕ) => L k.1 k.2 ω) P)
    (N : Fin A → Outcome → Ω → Outcome)
    (E : Outcome → Outcome → ℝ) :
    let X : Fin A → Ω → ℕ := fun i ω =>
      ((Finset.range (C ω)).filter fun j => L i j ω = true).card
    let G : Fin A → Ω → Outcome := fun i ω => trueOutcome (C ω) (X i ω)
    let Gobs : Fin A → Ω → Outcome := fun i ω => N i (G i ω) ω
    (∀ i c, π c ≠ 0 → HasLaw (X i) (Bin(c, p i)) (P[|C ⁻¹' {c}])) ∧
    (∀ i c, π c ≠ 0 → (P[|C ⁻¹' {c}]).real (G i ⁻¹' {.ref}) = (1 - (p i : ℝ)) ^ c) ∧
    (∀ i c, 1 ≤ c → π c ≠ 0 →
      (P[|C ⁻¹' {c}]).real (G i ⁻¹' {.alt}) = (p i : ℝ) ^ c ∧
      (P[|C ⁻¹' {c}]).real (G i ⁻¹' {.poly}) = 1 - (1 - (p i : ℝ)) ^ c - (p i : ℝ) ^ c) ∧
    ((∀ i g, Measurable (N i g)) → (∀ i g h, P.real (N i g ⁻¹' {h}) = E g h) →
      iIndepFun (fun i ω g => N i g ω) P →
      IndepFun (fun ω => (C ω, fun k : Fin A × ℕ => L k.1 k.2 ω)) (fun ω i g => N i g ω) P →
      (∀ i c h, 1 ≤ c → π c ≠ 0 →
        (P[|C ⁻¹' {c}]).real (Gobs i ⁻¹' {h}) = observedOutcomeProb E (p i) c h) ∧
      ∀ Cmax : ℕ, (∀ c ∉ Finset.Icc 1 Cmax, π c = 0) →
        ∀ (S : Finset (Fin A)) (h : Fin A → Outcome) (c : ℕ),
          (P[|{ω | ∀ i ∈ S, Gobs i ω = h i}]).real (C ⁻¹' {c}) =
            coilPosterior π Cmax E (fun i => (p i : ℝ)) S h c)

end Domains.Biology.Epidemiology.ComplexityOfInfection
