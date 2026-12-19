/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MetzlerWeakPerron
public import MathlibExt.Analysis.ODE.ScalarLinearVariationOfConstants
public import Mathlib.LinearAlgebra.Matrix.Block
import MathlibExt.Analysis.ODE.IntegralEquationComparison
import MathlibExt.Analysis.ODE.ConstantInputRelaxation
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Plasmid loss threshold and evolutionarily stable segregation

A population of cells carrying `z ∈ {0, …, ẑ}` copies of a plasmid. Plasmids replicate
logistically, at rate `b z (1 - z/ẑ)` in a cell with `z` plasmids. A cell with `z₀` plasmids
divides at rate `β(z₀)`, and each of its plasmids goes to the first daughter with probability
`p_{z₀}`, which gives the segregation kernel `k(z; z₀)` of the daughters' plasmid numbers. The
antibiotic, present at the times `t` with `α(t) = true`, affects only plasmid-free cells, through
their division rate `β(0, α)` and death rate `μ(0, α)`. The densities `u_z` follow a linear system
that splits into the plasmid-free class `x₀ = u_0`, with `x₀' = (β(0, α) - μ(0, α)) x₀ + B ⬝ y`,
and the plasmid-bearing classes `y = (u_1, …, u_ẑ)`, with `y' = A y`, where `A` does not depend on
the environment. This file studies the long-run share of plasmid-bearing cells and the
segregation strategies `p` that maximize the growth rate `λ₁(p)` of the plasmid-bearing cells.

## Main definitions

* `PlasmidLoadParams`: the parameters `ẑ`, `b`, `β(z)`, `β(0, α)` and `μ(0, α)`.
* `segregationProb`, `segregationKernel`: the binomial weights `C(z₀, z) q^z (1 - q)^(z₀ - z)` and
  the kernel `k(z; z₀)`.
* `PlasmidLoadParams.plasmidLoadField`: the vector field of the model;
  `PlasmidLoadParams.plasmidBlock` is the matrix `A` and `PlasmidLoadParams.plasmidFreeInflow`
  the vector `B`.
* `PlasmidLoadParams.plasmidGrowthBound`: the spectral bound `λ₁(p)` of `A`, the largest real part
  of a complex eigenvalue.
* `PlasmidLoadParams.IsPlasmidLoadSolution`: solutions of the model in integral form.
* `PlasmidLoadParams.IsSegregationESS`: Definition 2, a strategy maximizing `λ₁` over
  `[0, 1/2]^ẑ`.

## Main results

Except where stated, the results assume `ẑ ≥ 1`, `b ≥ 0`, `β(z) ≥ 0` for `1 ≤ z ≤ ẑ` and a strategy
with values in `[0, 1]`, in `[0, 1/2]` for Theorem 1 and Definition 2; solutions start from
`u(0) ≥ 0` with `y(0) ≠ 0` in a measurable environment.

* `plasmidLoadField_split`: the split into `x₀` and `y`, for any parameters.
* `plasmidBlock_offDiag_nonneg`, `isSupportIrreducible_plasmidBlock`: `A` is Metzler, and it is
  irreducible when `b > 0`, `β(z) > 0` and `p_z ∈ (0, 1/2]` for `2 ≤ z ≤ ẑ`.
* `plasmidBlock_zero_reducible`, `plasmidBlock_reducible_of_divisionRate_eq_zero`: for `ẑ ≥ 2`,
  `A` is reducible when `b > 0` and `p ≡ 0`, and for every `p` when `β(ẑ) = 0`.
* `plasmidGrowthBound_spec`, `plasmidGrowthBound_perron`: `λ₁` is the largest real part of an
  eigenvalue of `A` and an eigenvalue with an eigenvector `ŷ ≥ 0`; for irreducible `A` it is a
  simple root, with an eigenvector `ŷ > 0` unique up to scaling.
* `tendsto_plasmidShare_zero`: Theorem 1, plasmid loss: for irreducible `A`, `λ̂₀ > λ₁`, and
  `u_0(0) > 0` or `β(ẑ) > 0`, the plasmid share `∑_{z ≥ 1} u_z / N` tends to `0`.
* `exists_frequently_le_plasmidShare`: Theorem 1, the plasmid is not lost: for irreducible `A` and
  `λ̂₀ < λ₁`, the plasmid share is at least some `ε > 0` at arbitrarily late times.
* `tendsto_plasmidProfile`: for irreducible `A`, `y / ∑ y → ŷ / ∑ ŷ` in every environment.
* `tendsto_plasmidProfile_of_eventually_const`: Theorem 1, a stable plasmid-bearing subpopulation:
  for irreducible `A` and an environment that is constant after some time, with
  `λ̂₀ < λ₁`, `y / N → c ŷ` with `c > 0`.
* `exists_plasmidShare_not_tendsto_zero`, `exists_plasmidProfile_not_tendsto`: both parts of
  Theorem 1 fail as the source states them, the first without `u_0(0) > 0` or `β(ẑ) > 0`, the
  second in a periodically switching environment.
* `tendsto_plasmidTotal_ratio_zero`: for irreducible blocks, the strategy with the larger `λ₁`
  outgrows the other.
* `IsSegregationESS.plasmidTotal_ratio_bounded`: for irreducible blocks, a population with an
  evolutionarily stable segregation strategy is not outgrown by another strategy in
  `[0, 1/2]^ẑ`.

## Implementation notes

* **Probabilities.** For `q ∈ [0, 1]`, `segregationProb q z z₀` is the probability that a chosen
  daughter of a mother cell with `z₀` plasmids receives `z` of them when each plasmid goes to it
  independently with probability `q`, and for `z ≤ z₀` the kernel `segregationKernel q z z₀` is the
  expected number of daughters with `z` plasmids, so that `plasmidFreeInflow p` collects the rates
  at which the classes produce plasmid-free daughters. The definitions accept any real `q`.
* **Indexing.** Plasmid-bearing classes and strategies are indexed by `Fin ẑ`, class `i`
  carrying `i + 1` plasmids, so `p i` is the source's `p_{i+1}`; densities of all classes are
  indexed by `Fin (ẑ + 1)`. The value `p_1` does not affect the model, as `k(0; 1) = k(1; 1) = 1`.
* **The environment.** An environment is a measurable `α : ℝ → Bool`, and
  `β(0, α(t)) - μ(0, α(t))` is then a bounded measurable coefficient. Solutions are continuous
  and satisfy `u(t) = u(0) + ∫₀ᵗ F(α(s), u(s)) ds` for every real `t`, so that environments
  switching at given times are covered. The plasmid-free class is given by the
  variation-of-constants formula (`MathlibExt.Analysis.ODE.scalarVariationOfConstants`).
* **The spectral bound.** `plasmidGrowthBound` is the supremum of the real parts of the complex
  eigenvalues of `A`. By `MetaMathlibExt.Matrix.isGreatest_re_spectrum_of_metzler` it is attained
  by a real eigenvalue with a nonnegative eigenvector even when `A` is reducible; when `A` is
  irreducible it is the Perron root of `MetaMathlibExt.Matrix.IsSupportIrreducible.exists_perron`.
* **Irreducibility.** The source states that `A` is irreducible. For `p ≡ 0` all plasmids go to
  one daughter, so no plasmid-bearing class is reached from a class above it, and for
  `β(ẑ) = 0` the class `ẑ` reaches no other class. The results on Theorem 1 and on evolutionary
  stability assume `A` irreducible, as the source's argument does.
* **Theorem 1.** The long-run growth rate `λ̂₀ = lim_{t → ∞} (1/t) ∫₀ᵗ (β(0, α) - μ(0, α))` is
  assumed to exist. Plasmid loss needs plasmid-free cells at time `0` or divisions of cells
  with `ẑ` plasmids: with `ẑ = 1`, `β(1) = 0` and `u_0(0) = 0` the population stays
  plasmid-bearing although `λ̂₀ > λ₁` (`exists_plasmidShare_not_tendsto_zero`). When `λ̂₀ < λ₁`,
  the plasmid is not lost in any environment: the plasmid share is at least some `ε > 0` at
  arbitrarily late times (`exists_frequently_le_plasmidShare`). But `y / N` need not converge to
  a multiple of `ŷ`: in an environment switching between `1` and `-3` for the net growth rate of
  plasmid-free cells, their density relative to `e^{λ₁ t}` oscillates
  (`exists_plasmidProfile_not_tendsto`). The convergence holds for an environment that is
  constant after some time, and the shape `y / ∑ y → ŷ / ∑ ŷ` holds in every environment. The
  share may also come arbitrarily close to `0`: in the same model, with stretches of length
  `n = 1, 2, …` without the antibiotic alternating with stretches of length `n + 1` with it,
  `λ̂₀ = -1 < 0 = λ₁`, while at the end of the `n`-th stretch without the antibiotic
  `x₀ ≥ e^n - 1` for `y ≡ 1`, so the share is at most `e^{-n}` there; this example is not proved
  here. Eventual constancy is a sufficient condition
  for the convergence, not a necessary one.
* **Evolutionary stability.** The source states, after Definition 2, that a population with an
  evolutionarily stable segregation strategy `p⋆` cannot be invaded.
  `IsSegregationESS.plasmidTotal_ratio_bounded` makes this precise for strategies with irreducible
  blocks, in one environment: the ratio of an invader's plasmid-bearing total to the resident's
  stays bounded, and it tends to `0` when the invader's `λ₁` is smaller
  (`tendsto_plasmidTotal_ratio_zero`).

## References

* K. Münch, R. Münch, R. Biedendieck, D. Jahn and J. Müller, "Evolutionary model for the unequal
  segregation of high copy plasmids", PLoS Computational Biology 15 (2019), e1006724.
-/

@[expose] public section

open Filter Topology MeasureTheory
open scoped Matrix

namespace Domains.Biology.Ecology.PlasmidSegregation

open MetaMathlibExt.Matrix

/-! ### The model -/

/-- **Parameters of the plasmid-load model.** The maximal plasmid copy number `ẑ`, the plasmid
replication constant `b`, the division rate `β(z)` of a cell carrying `z ≥ 1` plasmids, and the
division rate `β(0, α)` and death rate `μ(0, α)` of a plasmid-free cell in the environment `α`,
which is `true` when the antibiotic is present. Any values are allowed.

Source: introduced here, for the parameters of the model (4) of K. Münch, R. Münch,
R. Biedendieck, D. Jahn and J. Müller, "Evolutionary model for the unequal segregation of high copy
plasmids", PLoS Computational Biology 15 (2019), e1006724, which are stated there for plasmid
copy numbers `z ∈ {0, …, ẑ}`, logistic plasmid replication at rate `b z (1 - z/ẑ)`, division rates
`β(z, α)` with `β(z, α) = β(z)` for `z ≥ 1`, and death rates `μ(z, α)` vanishing for `z ≥ 1`
(sections "Dynamical process I–III"). -/
structure PlasmidLoadParams where
  /-- The maximal plasmid copy number `ẑ`. -/
  maxCopies : ℕ
  /-- The plasmid replication constant `b`. -/
  replicationRate : ℝ
  /-- The division rate `β(z)` of a cell carrying `z ≥ 1` plasmids. -/
  divisionRate : ℕ → ℝ
  /-- The division rate `β(0, α)` of a plasmid-free cell in the environment `α`. -/
  freeDivisionRate : Bool → ℝ
  /-- The death rate `μ(0, α)` of a plasmid-free cell in the environment `α`. -/
  freeDeathRate : Bool → ℝ

/-- **Binomial segregation weight.** For a real `q` and plasmid numbers `z` and `z₀`, the weight
`g(z; z₀) = C(z₀, z) q^z (1 - q)^(z₀ - z)`, which is `0` when `z > z₀`.

Source: introduced here, for the probability `g(z; z₀)` of K. Münch, R. Münch, R. Biedendieck,
D. Jahn and J. Müller, "Evolutionary model for the unequal segregation of high copy plasmids",
PLoS Computational Biology 15 (2019), e1006724, Eq. (2), which is stated there for the
segregation probability `q = p_{z₀}` of a mother cell with `z₀` plasmids. -/
noncomputable def segregationProb (q : ℝ) (z z₀ : ℕ) : ℝ :=
  (z₀.choose z : ℝ) * q ^ z * (1 - q) ^ (z₀ - z)

/-- **Segregation kernel.** For a real `q` and plasmid numbers `z` and `z₀`, the kernel
`k(z; z₀) = g(z; z₀) + g(z₀ - z; z₀)`, with `g` the binomial segregation weight (`segregationProb`)
and `z₀ - z` truncated at `0`.

Source: introduced here, for the segregation kernel of K. Münch, R. Münch, R. Biedendieck,
D. Jahn and J. Müller, "Evolutionary model for the unequal segregation of high copy plasmids",
PLoS Computational Biology 15 (2019), e1006724, Definition 1, which is stated there for
`0 ≤ z ≤ z₀` and the segregation probability `q = p_{z₀}`. -/
noncomputable def segregationKernel (q : ℝ) (z z₀ : ℕ) : ℝ :=
  segregationProb q z z₀ + segregationProb q (z₀ - z) z₀

namespace PlasmidLoadParams

variable (P : PlasmidLoadParams)

/-- **Plasmid replication rate.** For parameters `P`, the logistic rate `b z (1 - z/ẑ)` at which a
cell carrying `z` plasmids gains one, with `x / 0` read as `0`.

Source: introduced here, for the replication rate of K. Münch, R. Münch, R. Biedendieck, D. Jahn and
J. Müller, "Evolutionary model for the unequal segregation of high copy plasmids", PLoS
Computational Biology 15 (2019), e1006724, section "Dynamical process I", which is stated there for
`z ∈ {0, …, ẑ}` and the maximal plasmid number `ẑ ∈ ℕ`. -/
noncomputable def copyRate (z : ℕ) : ℝ :=
  P.replicationRate * z * (1 - z / P.maxCopies)

/-- **Net growth rate of plasmid-free cells.** For parameters `P` and an environment `α`, the rate
`β(0, α) - μ(0, α)`.

Source: introduced here, for the integrand of the average growth rate `λ₀(t)` of K. Münch,
R. Münch, R. Biedendieck, D. Jahn and J. Müller, "Evolutionary model for the unequal segregation of
high copy plasmids", PLoS Computational Biology 15 (2019), e1006724, section "Long-term behavior
and ESSS", which is stated there for the switching environment `α(τ)`. -/
def freeNetRate (a : Bool) : ℝ :=
  P.freeDivisionRate a - P.freeDeathRate a

/-- **Division rate in an environment.** For parameters `P`, an environment `α` and a plasmid
number `z`, the division rate `β(z, α)`: `β(0, α)` for `z = 0` and `β(z)` for `z ≥ 1`.

Source: introduced here, for the division rate `β(z, α)` of K. Münch, R. Münch, R. Biedendieck, D.
Jahn and J. Müller, "Evolutionary model for the unequal segregation of high copy plasmids", PLoS
Computational Biology 15 (2019), e1006724, section "Dynamical process II", which is stated there
with `β(z, α) = β(z)` for plasmid-bearing cells, which are resistant to the antibiotic. -/
def envDivisionRate (a : Bool) (z : ℕ) : ℝ :=
  if z = 0 then P.freeDivisionRate a else P.divisionRate z

/-- **Death rate in an environment.** For parameters `P`, an environment `α` and a plasmid number
`z`, the death rate `μ(z, α)`: `μ(0, α)` for `z = 0` and `0` for `z ≥ 1`.

Source: introduced here, for the mortality `μ(z, α)` of K. Münch, R. Münch, R. Biedendieck,
D. Jahn and J. Müller, "Evolutionary model for the unequal segregation of high copy plasmids",
PLoS Computational Biology 15 (2019), e1006724, section "Dynamical process III", which is stated
there with only plasmid-free cells dying, at rate `μ₀ > 0` in the presence of the antibiotic. -/
def envDeathRate (a : Bool) (z : ℕ) : ℝ :=
  if z = 0 then P.freeDeathRate a else 0

/-- **Segregation parameter of a copy number.** For parameters `P`, a segregation strategy `p`,
whose entry `p i` is the value `p_{i+1}` for mother cells with `i + 1` plasmids, and a plasmid
number `z₀`, the value `p_{z₀}` for `1 ≤ z₀ ≤ ẑ`, and `0` otherwise.

Source: introduced here, for the segregation probabilities `p_z` of K. Münch, R. Münch,
R. Biedendieck, D. Jahn and J. Müller, "Evolutionary model for the unequal segregation of high copy
plasmids", PLoS Computational Biology 15 (2019), e1006724, section "Dynamical process II", which
are stated there for mother cells with `z₀ ∈ {1, …, ẑ}` plasmids. -/
def segregationAt (p : Fin P.maxCopies → ℝ) (z₀ : ℕ) : ℝ :=
  if h : 0 < z₀ ∧ z₀ ≤ P.maxCopies then p ⟨z₀ - 1, by omega⟩ else 0

/-- **Vector field of the plasmid-load model.** For parameters `P`, a segregation strategy `p`,
an environment `α` and densities `u_z` of cells carrying `z ∈ {0, …, ẑ}` plasmids, the vector
with entries
`-r(z) u_z + r(z-1) u_{z-1} - (β(z, α) + μ(z, α)) u_z + ∑_{z₀ ≥ z} k(z; z₀) β(z₀, α) u_{z₀}`,
where `r(z) = b z (1 - z/ẑ)` is the replication rate (`copyRate`), the second term is absent for
`z = 0`, `k` is the segregation kernel (`segregationKernel`) for `p_{z₀}` (`segregationAt`), and
`β`, `μ` are the division and death rates in the environment
(`envDivisionRate`, `envDeathRate`).

Source: introduced here, for the model (4) of K. Münch, R. Münch, R. Biedendieck, D. Jahn and
J. Müller, "Evolutionary model for the unequal segregation of high copy plasmids", PLoS
Computational Biology 15 (2019), e1006724, which is stated there with `u_{-1} = 0`. -/
noncomputable def plasmidLoadField (p : Fin P.maxCopies → ℝ) (a : Bool)
    (u : Fin (P.maxCopies + 1) → ℝ) : Fin (P.maxCopies + 1) → ℝ :=
  fun z => -(P.copyRate z * u z) +
    (∑ z' : Fin (P.maxCopies + 1), if (z' : ℕ) + 1 = z then P.copyRate z' * u z' else 0) -
    P.envDivisionRate a z * u z +
    (∑ z₀ : Fin (P.maxCopies + 1), if (z : ℕ) ≤ z₀ then
      segregationKernel (P.segregationAt p z₀) z z₀ * P.envDivisionRate a z₀ * u z₀ else 0) -
    P.envDeathRate a z * u z

/-- **The plasmid-bearing block of the plasmid-load model.** For parameters `P` and a segregation
strategy `p`, the matrix `A` indexed by the classes `i` of cells carrying `i + 1` plasmids, with
entries `A_ii = -b z (1 - z/ẑ) - β(z) + k(z; z) β(z)` for `z = i + 1`,
`A_ij = b (j + 1) (1 - (j + 1)/ẑ)` for `j + 1 = i`, `A_ij = k(i + 1; j + 1) β(j + 1)` for `i < j`,
and `0` otherwise, where `k` is the segregation kernel (`segregationKernel`) for `p_{j+1}`.

Source: introduced here, for the matrix `A` of K. Münch, R. Münch, R. Biedendieck, D. Jahn and
J. Müller, "Evolutionary model for the unequal segregation of high copy plasmids", PLoS
Computational Biology 15 (2019), e1006724, Eqs. (5)–(6), which is stated there as the matrix of the
plasmid-bearing subpopulation `y = (u_1, …, u_ẑ)` defined by Eq. (3). -/
noncomputable def plasmidBlock (p : Fin P.maxCopies → ℝ) :
    Matrix (Fin P.maxCopies) (Fin P.maxCopies) ℝ :=
  Matrix.of fun i j =>
    (if i = j then -P.copyRate (i + 1) - P.divisionRate (i + 1) else 0) +
    (if (j : ℕ) + 1 = i then P.copyRate (j + 1) else 0) +
    (if (i : ℕ) ≤ j then segregationKernel (p j) (i + 1) (j + 1) * P.divisionRate (j + 1)
      else 0)

/-- **Inflow vector of the plasmid-free class.** For parameters `P` and a segregation strategy
`p`, the vector `B` with entries `B_j = k(0; j + 1) β(j + 1)`, where `k` is the segregation kernel
(`segregationKernel`) for `p_{j+1}`.

Source: introduced here, for the vector `B` of K. Münch, R. Münch, R. Biedendieck, D. Jahn and
J. Müller, "Evolutionary model for the unequal segregation of high copy plasmids", PLoS
Computational Biology 15 (2019), e1006724, Eq. (5), which is stated there as defined by Eq. (3). -/
noncomputable def plasmidFreeInflow (p : Fin P.maxCopies → ℝ) : Fin P.maxCopies → ℝ :=
  fun j => segregationKernel (p j) 0 (j + 1) * P.divisionRate (j + 1)


/-! ### Basic properties -/

@[simp] private theorem copyRate_zero : P.copyRate 0 = 0 := by simp [copyRate]

private theorem segregationAt_succ (p : Fin P.maxCopies → ℝ) (j : Fin P.maxCopies) :
    P.segregationAt p ((j : ℕ) + 1) = p j := by
  have h : 0 < (j : ℕ) + 1 ∧ (j : ℕ) + 1 ≤ P.maxCopies := ⟨Nat.succ_pos _, j.isLt⟩
  simp only [segregationAt, h]
  congr 1

private theorem segregationKernel_zero_zero (q : ℝ) : segregationKernel q 0 0 = 2 := by
  simp [segregationKernel, segregationProb]
  norm_num

private theorem segregationProb_nonneg {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (z z₀ : ℕ) :
    0 ≤ segregationProb q z z₀ := by
  have h1 : 0 ≤ 1 - q := by linarith [hq.2]
  unfold segregationProb
  have := hq.1
  positivity

private theorem segregationKernel_nonneg {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (z z₀ : ℕ) :
    0 ≤ segregationKernel q z z₀ :=
  add_nonneg (segregationProb_nonneg hq _ _) (segregationProb_nonneg hq _ _)

private theorem copyRate_maxCopies : P.copyRate P.maxCopies = 0 := by
  by_cases h : (P.maxCopies : ℝ) = 0
  · simp [copyRate, h]
  · simp [copyRate, div_self h]

private theorem copyRate_nonneg (hb : 0 ≤ P.replicationRate) {z : ℕ} (hz : z ≤ P.maxCopies) :
    0 ≤ P.copyRate z := by
  unfold copyRate
  have h : (z : ℝ) / P.maxCopies ≤ 1 := by
    rcases Nat.eq_zero_or_pos P.maxCopies with h0 | hpos
    · simp [h0]
    · rw [div_le_one (by exact_mod_cast hpos)]
      exact_mod_cast hz
  have := (Nat.cast_nonneg z : (0 : ℝ) ≤ z)
  have h' : 0 ≤ 1 - (z : ℝ) / P.maxCopies := by linarith
  positivity

private theorem copyRate_pos (hb : 0 < P.replicationRate) {z : ℕ} (hz0 : 1 ≤ z)
    (hz : z < P.maxCopies) : 0 < P.copyRate z := by
  unfold copyRate
  have hpos : (0 : ℝ) < P.maxCopies := by exact_mod_cast (show 0 < P.maxCopies by omega)
  have h : (z : ℝ) / P.maxCopies < 1 := by
    rw [div_lt_one hpos]
    exact_mod_cast hz
  have hz' : (0 : ℝ) < z := by exact_mod_cast hz0
  have h' : 0 < 1 - (z : ℝ) / P.maxCopies := by linarith
  positivity

/-- **The plasmid-load model splits into a plasmid-free and a plasmid-bearing part.** Let `P` be
parameters, `p` a segregation strategy, `α` an environment and `u` densities of cells carrying
`z ∈ {0, …, ẑ}` plasmids, with `y = (u_1, …, u_ẑ)`. Then the entries of the vector field of the
plasmid-load model (`plasmidLoadField`) are `(β(0, α) - μ(0, α)) u_0 + B ⬝ y` for `z = 0`, and
`(A y)_i` for `z = i + 1`, where `A` is the plasmid-bearing block (`plasmidBlock`) and `B` the
vector of segregation losses (`plasmidFreeInflow`).

Source: K. Münch, R. Münch, R. Biedendieck, D. Jahn and J. Müller, "Evolutionary model for the
unequal segregation of high copy plasmids", PLoS Computational Biology 15 (2019), e1006724, Eqs.
(5)–(6). -/
theorem plasmidLoadField_split (p : Fin P.maxCopies → ℝ) (a : Bool)
    (u : Fin (P.maxCopies + 1) → ℝ) :
    P.plasmidLoadField p a u 0 =
      P.freeNetRate a * u 0 + P.plasmidFreeInflow p ⬝ᵥ (fun i => u i.succ) ∧
    ∀ i : Fin P.maxCopies,
      P.plasmidLoadField p a u i.succ = (P.plasmidBlock p *ᵥ fun i => u i.succ) i := by
  constructor
  · simp only [plasmidLoadField, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, copyRate_zero,
      zero_mul, neg_zero, ↓reduceIte,
      Finset.sum_const_zero, add_zero, zero_le, envDivisionRate, envDeathRate,
      segregationKernel_zero_zero, Nat.add_one_ne_zero, segregationAt_succ, freeNetRate,
      plasmidFreeInflow, dotProduct]
    ring
  · intro i
    simp only [plasmidLoadField, plasmidBlock, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, copyRate_zero, zero_mul, envDivisionRate,
      envDeathRate, Nat.add_one_ne_zero, ↓reduceIte, segregationAt_succ, add_mul, ite_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, Nat.add_right_cancel_iff,
      Nat.add_le_add_iff_right, Nat.le_zero, Nat.add_one_ne_zero, ite_self, sub_zero]
    have h0 : ¬ ((i : ℕ) + 1 ≤ 0) := by omega
    simp only [zero_add]
    ring_nf

/-- **The plasmid-bearing block is Metzler.** Let `P` have `b ≥ 0` and `β(z) ≥ 0` for
`1 ≤ z ≤ ẑ`, and let the segregation strategy `p` take values in `[0, 1]`. Then every off-diagonal
entry of the plasmid-bearing block `A` (`plasmidBlock`) is nonnegative.

Source: derived here, for the matrix `A` of K. Münch, R. Münch, R. Biedendieck, D. Jahn and J.
Müller, "Evolutionary model for the unequal segregation of high copy plasmids", PLoS Computational
Biology 15 (2019), e1006724, Eqs. (3) and (6), which is stated there for segregation probabilities
in `[0, 1/2]`. -/
theorem plasmidBlock_offDiag_nonneg {p : Fin P.maxCopies → ℝ} (hb : 0 ≤ P.replicationRate)
    (hβ : ∀ z, 1 ≤ z → z ≤ P.maxCopies → 0 ≤ P.divisionRate z)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (i j : Fin P.maxCopies) (hij : i ≠ j) :
    0 ≤ P.plasmidBlock p i j := by
  simp only [plasmidBlock, Matrix.of_apply, hij, ↓reduceIte, zero_add]
  refine add_nonneg ?_ ?_
  · split_ifs
    · exact P.copyRate_nonneg hb (by omega)
    · exact le_rfl
  · split_ifs
    · exact mul_nonneg (segregationKernel_nonneg (hp j) _ _) (hβ _ (by omega) (by omega))
    · exact le_rfl


-- The entry of the plasmid-bearing block below the diagonal.
private theorem plasmidBlock_sub_diag (p : Fin P.maxCopies → ℝ) {i j : Fin P.maxCopies}
    (h : (j : ℕ) + 1 = i) : P.plasmidBlock p i j = P.copyRate (j + 1) := by
  have hij : i ≠ j := fun h' => by subst h'; omega
  have hle : ¬ ((i : ℕ) ≤ j) := by omega
  simp only [plasmidBlock, Matrix.of_apply, hij, h, hle, ↓reduceIte, zero_add, add_zero]

-- The entries of the plasmid-bearing block above the diagonal.
private theorem plasmidBlock_above_diag (p : Fin P.maxCopies → ℝ) {i j : Fin P.maxCopies}
    (h : (i : ℕ) < j) :
    P.plasmidBlock p i j = segregationKernel (p j) (i + 1) (j + 1) * P.divisionRate (j + 1) := by
  have hij : i ≠ j := fun h' => by subst h'; omega
  have hne : (j : ℕ) + 1 ≠ i := by omega
  simp only [plasmidBlock, Matrix.of_apply, hij, hne, h.le, ↓reduceIte, zero_add]

-- The entries of the plasmid-bearing block that are neither on, just below nor above the
-- diagonal vanish.
private theorem plasmidBlock_far_below (p : Fin P.maxCopies → ℝ) {i j : Fin P.maxCopies}
    (h : (j : ℕ) + 1 < i) : P.plasmidBlock p i j = 0 := by
  have hij : i ≠ j := fun h' => by subst h'; omega
  have hne : (j : ℕ) + 1 ≠ i := by omega
  have hle : ¬ ((i : ℕ) ≤ j) := by omega
  simp only [plasmidBlock, Matrix.of_apply, hij, hne, hle, ↓reduceIte, add_zero]

-- The kernel sends a mother cell with `z₀ ≥ 2` plasmids into class `1` when `0 < q < 1`.
private theorem segregationKernel_one_pos {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {z₀ : ℕ}
    (hz₀ : 1 ≤ z₀) : 0 < segregationKernel q 1 z₀ := by
  have h1 : 0 < 1 - q := by linarith [hq.2]
  have hp : 0 < segregationProb q 1 z₀ := by
    unfold segregationProb
    have hc : (0 : ℝ) < z₀.choose 1 := by
      rw [Nat.choose_one_right]
      exact_mod_cast hz₀
    have := hq.1
    positivity
  exact add_pos_of_pos_of_nonneg hp
    (segregationProb_nonneg ⟨hq.1.le, hq.2.le⟩ _ _)

/-- **A sufficient condition for irreducibility of the plasmid-bearing block.** Let `P` have
`b > 0` and `β(z) > 0` for `2 ≤ z ≤ ẑ`, and let the segregation strategy `p` have
`p_z ∈ (0, 1/2]` for `2 ≤ z ≤ ẑ`. Then the plasmid-bearing block `A` (`plasmidBlock`) is
irreducible: its off-diagonal support (`IsSupportIrreducible`) is strongly connected.

Source: derived here, for the matrix `A` of K. Münch, R. Münch, R. Biedendieck, D. Jahn and J.
Müller, "Evolutionary model for the unequal segregation of high copy plasmids", PLoS Computational
Biology 15 (2019), e1006724, section "Long-term behavior and ESSS", before Eq. (8), which is stated
there to be irreducible. -/
theorem isSupportIrreducible_plasmidBlock {p : Fin P.maxCopies → ℝ}
    (hb : 0 < P.replicationRate) (hβ : ∀ z, 2 ≤ z → z ≤ P.maxCopies → 0 < P.divisionRate z)
    (hp : ∀ i : Fin P.maxCopies, 1 ≤ (i : ℕ) → p i ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    IsSupportIrreducible (P.plasmidBlock p) := by
  -- the steps: down one class by replication, and up from class `1` by segregation
  set R : Fin P.maxCopies → Fin P.maxCopies → Prop :=
    fun k l => (k : ℕ) = l + 1 ∨ ((k : ℕ) = 0 ∧ (l : ℕ) ≠ 0) with hR
  refine IsSupportIrreducible.of_reachable (r := R) (fun i j => ?_) fun k l hkl => ?_
  · -- every class reaches class `1` going down, and class `1` reaches every class
    have hdown : ∀ n (k : Fin P.maxCopies), (k : ℕ) = n →
        Relation.ReflTransGen R k ⟨0, by have := k.isLt; omega⟩ := by
      intro n
      induction n with
      | zero => intro k hk; exact (show k = ⟨0, _⟩ from Fin.ext hk) ▸ .refl
      | succ n ih =>
        intro k hk
        have hlt : n < P.maxCopies := by have := k.isLt; omega
        exact Relation.ReflTransGen.head (b := ⟨n, hlt⟩) (Or.inl (by simp [hk]))
          (ih ⟨n, hlt⟩ rfl)
    have h0 := hdown i i rfl
    by_cases hj : (j : ℕ) = 0
    · exact (show j = ⟨0, _⟩ from Fin.ext hj) ▸ h0
    · exact h0.tail (Or.inr ⟨rfl, hj⟩)
  · rcases hkl with h | ⟨hk, hl⟩
    · refine ⟨fun h' => by subst h'; omega, ?_⟩
      rw [P.plasmidBlock_sub_diag p h.symm]
      exact (P.copyRate_pos hb (by omega) (by have := k.isLt; omega)).ne'
    · refine ⟨fun h' => by subst h'; exact hl hk, ?_⟩
      have hlt : (k : ℕ) < l := by omega
      rw [P.plasmidBlock_above_diag p hlt, hk]
      have hpl := hp l (by omega)
      refine (mul_pos (segregationKernel_one_pos ⟨hpl.1, by linarith [hpl.2]⟩ (by omega))
        (hβ _ (by omega) (by have := l.isLt; omega))).ne'

/-- **Without segregation into both daughters the plasmid-bearing block is reducible.** Let `P`
have `b > 0` and `ẑ ≥ 2`, and let the segregation strategy be `p ≡ 0`, so that every plasmid goes
to one daughter. Then the plasmid-bearing block `A` (`plasmidBlock`) is not irreducible
(`IsSupportIrreducible`); its spectral bound, the greatest real part of a complex eigenvalue, is
`0`; and every eigenvector of `A` for `0` vanishes on the classes of cells with fewer than `ẑ`
plasmids.

Source: derived here, for the matrix `A` of K. Münch, R. Münch, R. Biedendieck, D. Jahn and J.
Müller, "Evolutionary model for the unequal segregation of high copy plasmids", PLoS Computational
Biology 15 (2019), e1006724, section "Long-term behavior and ESSS", before Eq. (8), which is stated
there to be irreducible. -/
theorem plasmidBlock_zero_reducible (hb : 0 < P.replicationRate) (hzmax : 2 ≤ P.maxCopies) :
    ¬ IsSupportIrreducible (P.plasmidBlock 0) ∧
    IsGreatest (Complex.re '' spectrum ℂ ((P.plasmidBlock 0).map (algebraMap ℝ ℂ))) 0 ∧
    ∀ v : Fin P.maxCopies → ℝ, P.plasmidBlock 0 *ᵥ v = 0 →
      ∀ i : Fin P.maxCopies, (i : ℕ) + 1 < P.maxCopies → v i = 0 := by
  classical
  -- above the diagonal the kernel vanishes
  have habove : ∀ i j : Fin P.maxCopies, (i : ℕ) < j → P.plasmidBlock 0 i j = 0 := by
    intro i j h
    rw [P.plasmidBlock_above_diag 0 h]
    have hz1 : (0 : ℝ) ^ ((i : ℕ) + 1) = 0 := zero_pow (by omega)
    have hz2 : (0 : ℝ) ^ ((j : ℕ) + 1 - ((i : ℕ) + 1)) = 0 := zero_pow (by omega)
    simp only [Pi.zero_apply, segregationKernel, segregationProb, hz1, hz2, mul_zero, zero_mul,
      add_zero]
  -- the diagonal entries are `-b z (1 - z/ẑ)`
  have hdiag : ∀ i : Fin P.maxCopies, P.plasmidBlock 0 i i = -P.copyRate (i + 1) := by
    intro i
    simp [plasmidBlock, segregationKernel, segregationProb]
  refine ⟨fun hirr => ?_, ⟨⟨0, ?_, by simp⟩, ?_⟩, ?_⟩
  · -- class `1` reaches only itself
    have hreach : ∀ l, Relation.ReflTransGen (fun k l => k ≠ l ∧ P.plasmidBlock 0 k l ≠ 0)
        (⟨0, by omega⟩ : Fin P.maxCopies) l → (l : ℕ) = 0 := by
      intro l hl
      induction hl with
      | refl => rfl
      | @tail b c _ hstep ih =>
        by_contra hc
        have hlt : (b : ℕ) < c := by omega
        exact hstep.2 (habove b c hlt)
    exact absurd (hreach ⟨1, by omega⟩ (hirr _ _)) (by simp)
  · -- `0` is an eigenvalue, with eigenvector `e_ẑ`
    set top : Fin P.maxCopies := ⟨P.maxCopies - 1, by omega⟩
    refine mem_spectrum_of_mulVec_eq_smul (v := Pi.single top 1) (by simp) ?_
    funext i
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, zero_smul, Pi.zero_apply]
    by_cases hi : i = top
    · have htop : ((top : Fin P.maxCopies) : ℕ) + 1 = P.maxCopies := by simp only [top]; omega
      rw [hi, hdiag, htop, P.copyRate_maxCopies, neg_zero]
    · have hlt : (i : ℕ) < top := by
        have := i.isLt
        have : (i : ℕ) ≠ top := fun h => hi (Fin.ext h)
        simp only [top] at this ⊢
        omega
      exact habove i top hlt
  · -- every eigenvalue is a diagonal entry
    rintro _ ⟨μ, hμ, rfl⟩
    have hdet : (μ • (1 : Matrix (Fin P.maxCopies) (Fin P.maxCopies) ℂ) -
        (P.plasmidBlock 0).map Complex.ofReal).det = 0 := by
      have h := hμ
      rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
        Algebra.algebraMap_eq_smul_one] at h
      exact h
    have htri : (μ • (1 : Matrix (Fin P.maxCopies) (Fin P.maxCopies) ℂ) -
        (P.plasmidBlock 0).map Complex.ofReal).BlockTriangular OrderDual.toDual := by
      intro i j hij
      have hij' : (i : ℕ) < j := hij
      have hne : i ≠ j := fun h => by subst h; omega
      simp [Matrix.one_apply_ne hne, habove i j hij']
    rw [Matrix.det_of_isLowerTriangular _ htri, Finset.prod_eq_zero_iff] at hdet
    obtain ⟨i, -, hi⟩ := hdet
    have hμi : μ = ((P.plasmidBlock 0 i i : ℝ) : ℂ) := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        Matrix.map_apply] at hi
      exact sub_eq_zero.1 hi
    rw [hμi, Complex.ofReal_re, hdiag]
    exact neg_nonpos.2 (P.copyRate_nonneg hb.le (by omega))
  · intro v hv
    have key : ∀ n, ∀ i : Fin P.maxCopies, (i : ℕ) = n → (i : ℕ) + 1 < P.maxCopies →
        v i = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro i hi hlt
        have hrow := congrFun hv i
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
        rw [Finset.sum_eq_single i (fun j _ hji => ?_) (by simp)] at hrow
        · rw [hdiag] at hrow
          have hc := P.copyRate_pos hb (by omega) hlt
          have h : P.copyRate ((i : ℕ) + 1) * v i = 0 := by linarith
          exact (mul_eq_zero.1 h).resolve_left hc.ne'
        · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji) with h | h
          · rw [ih j (by omega) j rfl (by omega), mul_zero]
          · rw [habove i j h, zero_mul]
    exact fun i hi => key i i rfl hi


/-- **A top class that does not divide makes the plasmid-bearing block reducible.** Let `P` have
`ẑ ≥ 2` and `β(ẑ) = 0`. Then for every segregation strategy `p`, the plasmid-bearing block `A`
(`plasmidBlock`) is not irreducible (`IsSupportIrreducible`).

Source: derived here, for the matrix `A` of K. Münch, R. Münch, R. Biedendieck, D. Jahn and J.
Müller, "Evolutionary model for the unequal segregation of high copy plasmids", PLoS Computational
Biology 15 (2019), e1006724, section "Long-term behavior and ESSS", before Eq. (8), which is stated
there to be irreducible. -/
theorem plasmidBlock_reducible_of_divisionRate_eq_zero (hzmax : 2 ≤ P.maxCopies)
    (hβ : P.divisionRate P.maxCopies = 0) (p : Fin P.maxCopies → ℝ) :
    ¬ IsSupportIrreducible (P.plasmidBlock p) := by
  set top : Fin P.maxCopies := ⟨P.maxCopies - 1, by omega⟩ with htopdef
  have htop : (top : ℕ) + 1 = P.maxCopies := by simp only [htopdef]; omega
  have hcol : ∀ k, k ≠ top → P.plasmidBlock p k top = 0 := by
    intro k hk
    have hk' : (k : ℕ) < top := by
      have h1 := k.isLt
      have h2 : (k : ℕ) ≠ top := fun h => hk (Fin.ext h)
      simp only [htopdef] at h2 ⊢
      omega
    rw [P.plasmidBlock_above_diag p hk', htop, hβ, mul_zero]
  intro hirr
  rcases Relation.ReflTransGen.cases_tail (hirr ⟨0, by omega⟩ top) with h0 | ⟨k, -, hk⟩
  · have h := congrArg Fin.val h0
    simp only [htopdef] at h
    omega
  · exact hk.2 (hcol k hk.1)

/-! ### The spectral bound -/

/-- **Spectral bound of the plasmid-bearing block.** For parameters `P` and a segregation strategy
`p`, the greatest real part `λ₁(p)` of a complex eigenvalue of the plasmid-bearing block `A`
(`plasmidBlock`), as a supremum, which is `0` when `ẑ = 0`.

Source: introduced here, for the spectral bound `λ₁` of K. Münch, R. Münch, R. Biedendieck, D. Jahn
and J. Müller, "Evolutionary model for the unequal segregation of high copy plasmids", PLoS
Computational Biology 15 (2019), e1006724, section "Long-term behavior and ESSS", which is stated
there as the eigenvalue of `A` with the largest real part, a function `λ₁(p_z)` of the segregation
strategy. -/
noncomputable def plasmidGrowthBound (p : Fin P.maxCopies → ℝ) : ℝ :=
  sSup (Complex.re '' spectrum ℂ ((P.plasmidBlock p).map (algebraMap ℝ ℂ)))

/-- **The spectral bound is an eigenvalue with a nonnegative eigenvector.** Let `P` have `ẑ ≥ 1`,
`b ≥ 0` and `β(z) ≥ 0` for `1 ≤ z ≤ ẑ`, and let the segregation strategy `p` take values in
`[0, 1]`. Then the spectral bound `λ₁(p)` (`plasmidGrowthBound`) is the greatest real part of a
complex eigenvalue of the plasmid-bearing block `A` (`plasmidBlock`), and there is a vector `v`
with nonnegative entries summing to `1` such that `A v = λ₁(p) v`.

Source: derived here, for the spectral bound `λ₁` of K. Münch, R. Münch, R. Biedendieck, D. Jahn and
J. Müller, "Evolutionary model for the unequal segregation of high copy plasmids", PLoS
Computational Biology 15 (2019), e1006724, section "Long-term behavior and ESSS", before Eq. (8),
which states that `λ₁` is real and has a positive eigenvector. -/
theorem plasmidGrowthBound_spec [NeZero P.maxCopies] {p : Fin P.maxCopies → ℝ}
    (hb : 0 ≤ P.replicationRate) (hβ : ∀ z, 1 ≤ z → z ≤ P.maxCopies → 0 ≤ P.divisionRate z)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    IsGreatest (Complex.re '' spectrum ℂ ((P.plasmidBlock p).map (algebraMap ℝ ℂ)))
      (P.plasmidGrowthBound p) ∧
    ∃ v : Fin P.maxCopies → ℝ, (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1 ∧
      P.plasmidBlock p *ᵥ v = P.plasmidGrowthBound p • v := by
  obtain ⟨r, v, hr, hv, hsum, hAv⟩ :=
    isGreatest_re_spectrum_of_metzler (P.plasmidBlock_offDiag_nonneg hb hβ hp)
  have heq : P.plasmidGrowthBound p = r := hr.csSup_eq
  rw [heq]
  exact ⟨hr, v, hv, hsum, hAv⟩

/-- **A positive eigenvector pins the spectral bound.** Let `P` have `ẑ ≥ 1`, `b ≥ 0` and
`β(z) ≥ 0` for `1 ≤ z ≤ ẑ`, let the segregation strategy `p` take values in `[0, 1]`, and let the
plasmid-bearing block `A` (`plasmidBlock`) be irreducible (`IsSupportIrreducible`). If `A v = r v`
for a vector `v` with positive entries, then `r` is the spectral bound `λ₁(p)`
(`plasmidGrowthBound`).

Source: derived here. -/
theorem plasmidGrowthBound_eq_of_mulVec_eq_smul [NeZero P.maxCopies] {p : Fin P.maxCopies → ℝ}
    (hb : 0 ≤ P.replicationRate) (hβ : ∀ z, 1 ≤ z → z ≤ P.maxCopies → 0 ≤ P.divisionRate z)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (hirr : IsSupportIrreducible (P.plasmidBlock p))
    {r : ℝ} {v : Fin P.maxCopies → ℝ} (hv : ∀ i, 0 < v i) (hAv : P.plasmidBlock p *ᵥ v = r • v) :
    P.plasmidGrowthBound p = r := by
  classical
  have hW := P.plasmidBlock_offDiag_nonneg hb hβ hp
  obtain ⟨r', u, v', hu, -, -, huA⟩ := hirr.exists_perron hW
  have hrr : r = r' := eigenvalue_eq_of_dotProduct_ne_zero
    (Finset.sum_pos (fun i _ => mul_pos (hu i) (hv i)) Finset.univ_nonempty).ne' hAv huA
  have hv0 : v ≠ 0 := fun h => by
    have := hv 0
    rw [h] at this
    exact lt_irrefl _ this
  refine IsGreatest.csSup_eq ⟨⟨(r : ℂ), mem_spectrum_of_mulVec_eq_smul hv0 hAv, by simp⟩, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  rw [hrr]
  exact re_le_of_mem_spectrum_of_le hW (fun i j => le_rfl) hu huA hμ

/-- **The spectral bound of an irreducible block is a simple Perron root.** Let `P` have `ẑ ≥ 1`,
`b ≥ 0` and `β(z) ≥ 0` for `1 ≤ z ≤ ẑ`, let the segregation strategy `p` take values in `[0, 1]`,
and let the plasmid-bearing block `A` (`plasmidBlock`) be irreducible (`IsSupportIrreducible`). Then
there is a vector `ŷ` with positive entries such that `A ŷ = λ₁(p) ŷ` for the spectral bound `λ₁(p)`
(`plasmidGrowthBound`); `λ₁(p)` is a simple root of the characteristic polynomial of `A`; and every
real eigenvector of `A` for `λ₁(p)` is a multiple of `ŷ`.

Source: derived here, for the spectral bound `λ₁` of K. Münch, R. Münch, R. Biedendieck, D. Jahn and
J. Müller, "Evolutionary model for the unequal segregation of high copy plasmids", PLoS
Computational Biology 15 (2019), e1006724, section "Long-term behavior and ESSS", before Eq. (8),
which states that `λ₁` is real and has a positive eigenvector `ŷ`. -/
theorem plasmidGrowthBound_perron [NeZero P.maxCopies] {p : Fin P.maxCopies → ℝ}
    (hb : 0 ≤ P.replicationRate) (hβ : ∀ z, 1 ≤ z → z ≤ P.maxCopies → 0 ≤ P.divisionRate z)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (hirr : IsSupportIrreducible (P.plasmidBlock p)) :
    ∃ ŷ : Fin P.maxCopies → ℝ, (∀ i, 0 < ŷ i) ∧
      P.plasmidBlock p *ᵥ ŷ = P.plasmidGrowthBound p • ŷ ∧
      (P.plasmidBlock p).charpoly.rootMultiplicity (P.plasmidGrowthBound p) = 1 ∧
      ∀ x, P.plasmidBlock p *ᵥ x = P.plasmidGrowthBound p • x → ∃ a : ℝ, x = a • ŷ := by
  classical
  have hW := P.plasmidBlock_offDiag_nonneg hb hβ hp
  obtain ⟨r, u, v, hu, hv, hAv, huA⟩ := hirr.exists_perron hW
  rw [P.plasmidGrowthBound_eq_of_mulVec_eq_smul hb hβ hp hirr hv hAv]
  exact ⟨v, hv, hAv, hirr.rootMultiplicity_charpoly_eq_one hW hu hv hAv huA,
    fun x hx => hirr.eq_smul_of_mulVec_eq_smul hW hv hAv hx⟩


/-! ### Solutions -/

/-- **Solutions of the plasmid-load model.** For parameters `P`, a segregation strategy `p` and
an environment `α : ℝ → Bool`, which is `true` at the times the antibiotic is present, a
continuous `u : ℝ → (Fin (ẑ + 1) → ℝ)` with `u_z(t) = u_z(0) + ∫₀ᵗ F(α(s), u(s))_z ds` for every
plasmid number `z` and real `t`, where `F` is the vector field of the plasmid-load model
(`plasmidLoadField`): a solution of the model in integral form.

Source: introduced here, for the solutions of the model (4) of K. Münch, R. Münch, R. Biedendieck,
D. Jahn and J. Müller, "Evolutionary model for the unequal segregation of high copy plasmids", PLoS
Computational Biology 15 (2019), e1006724, which is stated there for a given time course `α(t)` of
the antibiotic. -/
def IsPlasmidLoadSolution (p : Fin P.maxCopies → ℝ) (α : ℝ → Bool)
    (u : ℝ → Fin (P.maxCopies + 1) → ℝ) : Prop :=
  Continuous u ∧
    ∀ z t, u t z = u 0 z + ∫ s in (0 : ℝ)..t, P.plasmidLoadField p (α s) (u s) z

variable {P}

-- The plasmid-bearing part of a solution is continuously differentiable.
private theorem IsPlasmidLoadSolution.hasDerivAt_plasmid {p : Fin P.maxCopies → ℝ}
    {α : ℝ → Bool} {u : ℝ → Fin (P.maxCopies + 1) → ℝ} (hu : P.IsPlasmidLoadSolution p α u)
    (t : ℝ) : HasDerivAt (fun t i => u t i.succ) (P.plasmidBlock p *ᵥ fun i => u t i.succ) t := by
  refine hasDerivAt_pi.2 fun i => ?_
  have hy : Continuous fun s => (fun i : Fin P.maxCopies => u s i.succ) :=
    continuous_pi fun i => (continuous_apply i.succ).comp hu.1
  have hc : Continuous fun s => (P.plasmidBlock p *ᵥ fun i => u s i.succ) i :=
    (continuous_apply i).comp
      ((Matrix.mulVecLin (P.plasmidBlock p)).continuous_of_finiteDimensional.comp hy)
  have heq : (fun t => u t i.succ) =
      fun t => u 0 i.succ + ∫ s in (0 : ℝ)..t, (P.plasmidBlock p *ᵥ fun i => u s i.succ) i := by
    funext t
    rw [hu.2 i.succ t]
    congr 1
    exact intervalIntegral.integral_congr fun s _ => (P.plasmidLoadField_split p (α s) (u s)).2 i
  rw [heq]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add _

-- The net growth rate of plasmid-free cells along a measurable environment is locally integrable.
private theorem freeNetRate_locallyIntegrable {α : ℝ → Bool} (hα : Measurable α) :
    LocallyIntegrable (fun s => P.freeNetRate (α s)) volume := by
  have hmeas : Measurable fun s => P.freeNetRate (α s) :=
    (measurable_from_top (f := P.freeNetRate)).comp hα
  refine locallyIntegrable_iff.2 fun K hK => Measure.integrableOn_of_bounded
    hK.measure_lt_top.ne hmeas.aestronglyMeasurable
    (M := |P.freeNetRate true| + |P.freeNetRate false|) (ae_of_all _ fun s => ?_)
  rw [Real.norm_eq_abs]
  cases α s
  · exact le_add_of_nonneg_left (abs_nonneg _)
  · exact le_add_of_nonneg_right (abs_nonneg _)

-- Its primitive is continuous.
private theorem continuous_freeNetRate_primitive {α : ℝ → Bool} (hα : Measurable α) :
    Continuous fun t => ∫ s in (0 : ℝ)..t, P.freeNetRate (α s) :=
  intervalIntegral.continuous_primitive (fun _ _ =>
    ((freeNetRate_locallyIntegrable hα).integrableOn_isCompact isCompact_uIcc).intervalIntegrable) 0

-- The plasmid-free class of a solution follows the variation-of-constants formula.
private theorem IsPlasmidLoadSolution.free_eq {p : Fin P.maxCopies → ℝ} {α : ℝ → Bool}
    (hα : Measurable α) {u : ℝ → Fin (P.maxCopies + 1) → ℝ} (hu : P.IsPlasmidLoadSolution p α u)
    (t : ℝ) :
    u t 0 = MathlibExt.Analysis.ODE.scalarVariationOfConstants (fun s => P.freeNetRate (α s))
      (fun s => P.plasmidFreeInflow p ⬝ᵥ fun i => u s i.succ) (u 0 0) t := by
  have hr := freeNetRate_locallyIntegrable (P := P) hα
  have hy : Continuous fun s => (fun i : Fin P.maxCopies => u s i.succ) :=
    continuous_pi fun i => (continuous_apply i.succ).comp hu.1
  have hg : Continuous fun s => P.plasmidFreeInflow p ⬝ᵥ fun i => u s i.succ :=
    continuous_const.dotProduct hy
  refine MathlibExt.Analysis.ODE.eq_scalarVariationOfConstants hr hg
    (show Continuous fun s => u s 0 from (continuous_apply 0).comp hu.1) (fun t => ?_) t
  rw [hu.2 0 t]
  congr 1
  exact intervalIntegral.integral_congr fun s _ => (P.plasmidLoadField_split p (α s) (u s)).1


-- The plasmid-bearing part of a solution with nonnegative initial data stays nonnegative.
private theorem IsPlasmidLoadSolution.plasmid_nonneg {p : Fin P.maxCopies → ℝ} {α : ℝ → Bool}
    {u : ℝ → Fin (P.maxCopies + 1) → ℝ} (hu : P.IsPlasmidLoadSolution p α u)
    (hW : ∀ i j, i ≠ j → 0 ≤ P.plasmidBlock p i j) (hy0 : ∀ i : Fin P.maxCopies, 0 ≤ u 0 i.succ)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin P.maxCopies) : 0 ≤ u t i.succ := by
  set A := P.plasmidBlock p with hA
  set K : ℝ := ∑ k, ∑ l, |A k l| with hKdef
  have hK : 0 ≤ K := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => abs_nonneg _
  have hy : Continuous fun s => (fun j : Fin P.maxCopies => u s j.succ) :=
    continuous_pi fun j => (continuous_apply j.succ).comp hu.1
  have hcont : ∀ i, Continuous fun s => (A *ᵥ fun j => u s j.succ) i := fun i =>
    (continuous_apply i).comp ((Matrix.mulVecLin A).continuous_of_finiteDimensional.comp hy)
  refine MathlibExt.Analysis.ODE.nonneg_of_integral_eq (y := fun i s => u s i.succ)
    (f := fun i s => (A *ᵥ fun j => u s j.succ) i) (T := t) (K := K) hK
    (fun i => (show Continuous fun s => u s i.succ from
      (continuous_apply i.succ).comp hu.1).continuousOn) hy0
    (fun i => (hcont i).integrableOn_Icc) (fun i s _ => ?_) (fun i s _ hneg => ?_) i ⟨ht, le_rfl⟩
  · rw [hu.2 i.succ s]
    congr 1
    exact intervalIntegral.integral_congr fun τ _ => (P.plasmidLoadField_split p (α τ) (u τ)).2 i
  · simp only [Matrix.mulVec, dotProduct]
    have h1 : ∀ j : Fin P.maxCopies,
        -(|A i j| * max (-(u s j.succ)) 0) ≤ A i j * u s j.succ := by
      intro j
      by_cases hij : i = j
      · subst hij
        have hneg' : u s i.succ < 0 := hneg
        rw [max_eq_left (by linarith)]
        have := mul_le_mul_of_nonneg_right (le_abs_self (A i i))
          (show 0 ≤ -(u s i.succ) by linarith)
        linarith
      · have hAij := hW i j hij
        rw [abs_of_nonneg hAij]
        have := mul_le_mul_of_nonneg_left
          (show -(max (-(u s j.succ)) 0) ≤ u s j.succ by linarith [le_max_left (-(u s j.succ)) 0])
          hAij
        linarith
    have h2 : ∑ j : Fin P.maxCopies, |A i j| * max (-(u s j.succ)) 0 ≤
        K * ∑ j : Fin P.maxCopies, max (-(u s j.succ)) 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (le_max_right _ _)
      exact le_trans (Finset.single_le_sum (f := fun l => |A i l|) (fun l _ => abs_nonneg _)
        (Finset.mem_univ j)) (Finset.single_le_sum (f := fun k => ∑ l, |A k l|)
          (fun k _ => Finset.sum_nonneg fun l _ => abs_nonneg _) (Finset.mem_univ i))
    have h3 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h1 j
    rw [Finset.sum_neg_distrib] at h3
    linarith

-- In an environment that is constant after `T`, the primitive of the net rate is affine after `T`.
private theorem integral_freeNetRate_of_eventually_const {α : ℝ → Bool} (hα : Measurable α)
    {T : ℝ} {a : Bool} (hTa : ∀ t, T ≤ t → α t = a) {t : ℝ} (ht : T ≤ t) :
    ∫ s in (0 : ℝ)..t, P.freeNetRate (α s) =
      (∫ s in (0 : ℝ)..T, P.freeNetRate (α s)) + P.freeNetRate a * (t - T) := by
  have hi : ∀ c d, IntervalIntegrable (fun s => P.freeNetRate (α s)) volume c d := fun c d =>
    ((freeNetRate_locallyIntegrable hα).integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hconst : ∫ s in T..t, P.freeNetRate (α s) = P.freeNetRate a * (t - T) := by
    rw [intervalIntegral.integral_congr (g := fun _ => P.freeNetRate a) fun s hs => by
      rw [hTa s (by rw [Set.uIcc_of_le ht] at hs; exact hs.1)]]
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 T) (hi T t), hconst]

/-- **The long-run growth rate in an eventually constant environment.** For parameters `P` and a
measurable environment `α` with `α(t) = a` for every `t ≥ T`, the average
`(1/t) ∫₀ᵗ (β(0, α(s)) - μ(0, α(s))) ds` tends to `β(0, a) - μ(0, a)` (`freeNetRate`) as
`t → ∞`.

Source: derived here, for the average growth rate `λ̂₀` of K. Münch, R. Münch, R. Biedendieck, D.
Jahn and J. Müller, "Evolutionary model for the unequal segregation of high copy plasmids", PLoS
Computational Biology 15 (2019), e1006724, section "Long-term behavior and ESSS", which is stated
there for the switching environment `α(τ)`. -/
theorem tendsto_freeNetRate_average_of_eventually_const {α : ℝ → Bool} (hα : Measurable α)
    {T : ℝ} {a : Bool} (hTa : ∀ t, T ≤ t → α t = a) :
    Tendsto (fun t => (∫ s in (0 : ℝ)..t, P.freeNetRate (α s)) / t) atTop
      (𝓝 (P.freeNetRate a)) := by
  set R₀ := ∫ s in (0 : ℝ)..T, P.freeNetRate (α s)
  have h1 : Tendsto (fun t : ℝ => (R₀ - P.freeNetRate a * T) / t + P.freeNetRate a) atTop
      (𝓝 (0 + P.freeNetRate a)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop T, eventually_gt_atTop 0] with t ht htpos
  rw [integral_freeNetRate_of_eventually_const hα hTa ht]
  field_simp
  ring

/-! ### Plasmid loss and persistence -/

/-- **Theorem 1, plasmid loss.** Let `P` have `ẑ ≥ 1`, `b ≥ 0` and `β(z) ≥ 0` for `1 ≤ z ≤ ẑ`, let
the segregation strategy `p` take values in `[0, 1/2]` and the plasmid-bearing block `A`
(`plasmidBlock`) be irreducible (`IsSupportIrreducible`), with spectral bound `λ₁`
(`plasmidGrowthBound`), and let `α` be a measurable environment. Let `u` be a solution of the
plasmid-load model (`IsPlasmidLoadSolution`) with `u(0) ≥ 0` and `y(0) = (u_1(0), …, u_ẑ(0)) ≠ 0`,
let `N(t) = ∑_z u_z(t)`, and suppose that the long-run growth rate of plasmid-free cells
`λ̂₀ = lim_{t → ∞} (1/t) ∫₀ᵗ (β(0, α(s)) - μ(0, α(s))) ds` exists. If `λ̂₀ > λ₁`, and the
plasmid-free class is present at time `0` (`u_0(0) > 0`) or cells with `ẑ` plasmids divide
(`β(ẑ) > 0`), then `∑_{z ≥ 1} u_z(t) / N(t) → 0`: the plasmid is lost.

Source: K. Münch, R. Münch, R. Biedendieck, D. Jahn and J. Müller, "Evolutionary model for the
unequal segregation of high copy plasmids", PLoS Computational Biology 15 (2019), e1006724, Theorem
1, for `y(0) = ŷ`, a vector with positive entries and `A ŷ = λ₁ ŷ`, and the spectral bound `λ₁`
of an irreducible `A`, without the condition on `u_0(0)` and `β(ẑ)`. -/
theorem tendsto_plasmidShare_zero [NeZero P.maxCopies] {p : Fin P.maxCopies → ℝ}
    (hb : 0 ≤ P.replicationRate) (hβ : ∀ z, 1 ≤ z → z ≤ P.maxCopies → 0 ≤ P.divisionRate z)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) (1 / 2)) (hirr : IsSupportIrreducible (P.plasmidBlock p))
    {α : ℝ → Bool} (hα : Measurable α) {u : ℝ → Fin (P.maxCopies + 1) → ℝ}
    (hu : P.IsPlasmidLoadSolution p α u) (hu0 : ∀ z, 0 ≤ u 0 z)
    (hy0 : ∃ i : Fin P.maxCopies, u 0 i.succ ≠ 0) {ρ₀ : ℝ}
    (hρ₀ : Tendsto (fun t => (∫ s in (0 : ℝ)..t, P.freeNetRate (α s)) / t) atTop (𝓝 ρ₀))
    (hlt : P.plasmidGrowthBound p < ρ₀) (hfeed : 0 < u 0 0 ∨ 0 < P.divisionRate P.maxCopies) :
    Tendsto (fun t => (∑ i : Fin P.maxCopies, u t i.succ) / ∑ z, u t z) atTop (𝓝 0) := by
  classical
  have hp1 : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1 := fun i => ⟨(hp i).1, by linarith [(hp i).2]⟩
  have hW := P.plasmidBlock_offDiag_nonneg hb hβ hp1
  obtain ⟨r, w, v, hw, hv, hAv, hwA⟩ := hirr.exists_perron hW
  rw [P.plasmidGrowthBound_eq_of_mulVec_eq_smul hb hβ hp1 hirr hv hAv] at hlt
  set y : ℝ → Fin P.maxCopies → ℝ := fun t i => u t i.succ with hydef
  have hyd : ∀ t, HasDerivAt y (P.plasmidBlock p *ᵥ y t) t := hu.hasDerivAt_plasmid
  have hylim := hirr.tendsto_exp_neg_mul_smul hW hw hv hAv hwA (x := y) (fun t _ => hyd t)
  set κ := (w ⬝ᵥ y 0) / (w ⬝ᵥ v) with hκdef
  have hwv : 0 < w ⬝ᵥ v :=
    Finset.sum_pos (fun i _ => mul_pos (hw i) (hv i)) Finset.univ_nonempty
  have hwy : 0 < w ⬝ᵥ y 0 := by
    obtain ⟨i, hi⟩ := hy0
    have hyi : 0 < y 0 i := lt_of_le_of_ne (hu0 _) (Ne.symm hi)
    exact lt_of_lt_of_le (mul_pos (hw i) hyi) (Finset.single_le_sum
      (f := fun j => w j * y 0 j) (fun j _ => mul_nonneg (hw j).le (hu0 _)) (Finset.mem_univ i))
  have hκ : 0 < κ := div_pos hwy hwv
  have hynn : ∀ t, 0 ≤ t → ∀ i, 0 ≤ y t i := fun t ht i =>
    hu.plasmid_nonneg hW (fun i => hu0 _) ht i
  have hBnn : ∀ j, 0 ≤ P.plasmidFreeInflow p j := fun j =>
    mul_nonneg (segregationKernel_nonneg (hp1 j) _ _) (hβ _ (by omega) (by omega))
  set g : ℝ → ℝ := fun s => P.plasmidFreeInflow p ⬝ᵥ y s with hgdef
  have hgnn : ∀ s, 0 ≤ s → 0 ≤ g s := fun s hs =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hBnn j) (hynn s hs j)
  set R : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, P.freeNetRate (α s) with hRdef
  have hRc : Continuous R := continuous_freeNetRate_primitive hα
  have hyc : Continuous y := continuous_pi fun j => (continuous_apply j.succ).comp hu.1
  have hgc : Continuous g := continuous_const.dotProduct hyc
  have hEgc : Continuous fun s => Real.exp (-R s) * g s := (hRc.neg.rexp).mul hgc
  have hxeq : ∀ t, u t 0 = Real.exp (R t) * (u 0 0 + ∫ s in (0 : ℝ)..t, Real.exp (-R s) * g s) :=
    fun t => hu.free_eq hα t
  -- the rescaled plasmid-bearing total converges
  have hS : Tendsto (fun t => Real.exp (-(r * t)) * ∑ i, y t i) atTop
      (𝓝 (κ * ∑ i, v i)) := by
    have hsum : Continuous fun z : Fin P.maxCopies → ℝ => ∑ i, z i :=
      continuous_finsetSum _ fun i _ => continuous_apply i
    have := (hsum.tendsto _).comp hylim
    simpa [Function.comp_def, Finset.mul_sum] using this
  -- `R(t) - r t → ∞`
  have hφ : Tendsto (fun t => R t - r * t) atTop atTop := by
    set δ := (ρ₀ - r) / 2 with hδ
    have hδpos : 0 < δ := by linarith
    have hev : ∀ᶠ t in atTop, ρ₀ - δ < R t / t := hρ₀.eventually (lt_mem_nhds (by linarith))
    refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop hδpos)
    filter_upwards [hev, eventually_gt_atTop 0] with t ht htpos
    rw [lt_div_iff₀ htpos] at ht
    simp only [id]
    nlinarith
  -- the rescaled plasmid-free class tends to infinity
  have hX : Tendsto (fun t => Real.exp (-(r * t)) * u t 0) atTop atTop := by
    have hexp : ∀ t, Real.exp (-(r * t)) * u t 0 =
        Real.exp (R t - r * t) * (u 0 0 + ∫ s in (0 : ℝ)..t, Real.exp (-R s) * g s) := by
      intro t
      rw [hxeq t, ← mul_assoc, ← Real.exp_add]
      ring_nf
    obtain ⟨c, hc, T₀, hT₀⟩ : ∃ c > 0, ∃ T₀, ∀ t ≥ T₀,
        c ≤ u 0 0 + ∫ s in (0 : ℝ)..t, Real.exp (-R s) * g s := by
      rcases hfeed with hx0 | hβtop
      · exact ⟨u 0 0, hx0, 0, fun t ht => le_add_of_nonneg_right
          (intervalIntegral.integral_nonneg ht fun s hs =>
            mul_nonneg (Real.exp_pos _).le (hgnn s hs.1))⟩
      · have hpos : 0 < P.maxCopies := NeZero.pos _
        set top : Fin P.maxCopies := ⟨P.maxCopies - 1, by omega⟩ with htopdef
        have htop : (top : ℕ) + 1 = P.maxCopies := by simp only [htopdef]; omega
        have hBtop : 0 < P.plasmidFreeInflow p top := by
          simp only [plasmidFreeInflow, htop]
          refine mul_pos ?_ hβtop
          have h1 : 0 < 1 - p top := by linarith [(hp top).2]
          have h0 : 0 < segregationProb (p top) 0 P.maxCopies := by
            simp only [segregationProb, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul,
              Nat.sub_zero]
            positivity
          exact add_pos_of_pos_of_nonneg h0 (segregationProb_nonneg (hp1 top) _ _)
        have hBv : 0 < P.plasmidFreeInflow p ⬝ᵥ v := lt_of_lt_of_le (mul_pos hBtop (hv top))
          (Finset.single_le_sum (f := fun j => P.plasmidFreeInflow p j * v j)
            (fun j _ => mul_nonneg (hBnn j) (hv j).le) (Finset.mem_univ top))
        have hglim : Tendsto (fun s => Real.exp (-(r * s)) * g s) atTop
            (𝓝 (κ * (P.plasmidFreeInflow p ⬝ᵥ v))) := by
          have hdot : Continuous fun z : Fin P.maxCopies → ℝ => P.plasmidFreeInflow p ⬝ᵥ z :=
            continuous_const.dotProduct continuous_id
          have := (hdot.tendsto _).comp hylim
          simpa [Function.comp_def, dotProduct_smul, smul_eq_mul, hgdef] using this
        set m := κ * (P.plasmidFreeInflow p ⬝ᵥ v) / 2 with hmdef
        have hm : 0 < m := by positivity
        obtain ⟨s₁, hs₁⟩ := eventually_atTop.1
          (hglim.eventually (lt_mem_nhds (show m < κ * (P.plasmidFreeInflow p ⬝ᵥ v) by
            linarith)))
        set s₀ := max s₁ 0 with hs₀def
        have hs₀0 : 0 ≤ s₀ := le_max_right _ _
        have hs₀ : ∀ s ≥ s₀, m * Real.exp (r * s) ≤ g s := by
          intro s hs
          have h := (hs₁ s (le_trans (le_max_left _ _) hs)).le
          calc m * Real.exp (r * s) ≤ (Real.exp (-(r * s)) * g s) * Real.exp (r * s) :=
                mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
            _ = g s := by
                rw [mul_comm (Real.exp _) (g s), mul_assoc, ← Real.exp_add, neg_add_cancel,
                  Real.exp_zero, mul_one]
        set I := ∫ s in s₀..(s₀ + 1), Real.exp (-R s) * g s with hIdef
        have hI : 0 < I := intervalIntegral.intervalIntegral_pos_of_pos_on
          (hEgc.intervalIntegrable _ _) (fun s hs => mul_pos (Real.exp_pos _)
            (lt_of_lt_of_le (mul_pos hm (Real.exp_pos _)) (hs₀ s hs.1.le))) (by linarith)
        refine ⟨I, hI, s₀ + 1, fun t ht => ?_⟩
        have hmono : I ≤ ∫ s in (0 : ℝ)..t, Real.exp (-R s) * g s :=
          intervalIntegral.integral_mono_interval hs₀0 (by linarith) ht
            ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs =>
              mul_nonneg (Real.exp_pos _).le (hgnn s hs.1.le)))
            (hEgc.intervalIntegrable _ _)
        linarith [hu0 0]
    refine tendsto_atTop_mono' atTop ?_ ((Real.tendsto_exp_atTop.comp hφ).atTop_mul_const hc)
    filter_upwards [eventually_ge_atTop T₀] with t ht
    rw [hexp t]
    exact mul_le_mul_of_nonneg_left (hT₀ t ht) (Real.exp_pos _).le
  -- conclusion
  have hden : Tendsto (fun t => Real.exp (-(r * t)) * u t 0 +
      Real.exp (-(r * t)) * ∑ i, y t i) atTop atTop := hX.atTop_add hS
  refine (hS.div_atTop hden).congr fun t => ?_
  rw [Fin.sum_univ_succ, ← mul_add, mul_div_mul_left _ _ (Real.exp_pos _).ne']


/-- **Theorem 1, the plasmid is not lost when `λ̂₀ < λ₁`.** Let `P` have `ẑ ≥ 1`, `b ≥ 0` and
`β(z) ≥ 0` for `1 ≤ z ≤ ẑ`, let the segregation strategy `p` take values in `[0, 1/2]` and the
plasmid-bearing block `A` (`plasmidBlock`) be irreducible (`IsSupportIrreducible`), with spectral
bound `λ₁` (`plasmidGrowthBound`), and let `α` be a measurable environment. Let `u` be a solution
of the plasmid-load model (`IsPlasmidLoadSolution`) with `u(0) ≥ 0` and
`y(0) = (u_1(0), …, u_ẑ(0)) ≠ 0`, let `N(t) = ∑_z u_z(t)`, and suppose that the long-run growth
rate of plasmid-free cells `λ̂₀ = lim_{t → ∞} (1/t) ∫₀ᵗ (β(0, α(s)) - μ(0, α(s))) ds` exists. If
`λ̂₀ < λ₁`, there is an `ε > 0` with `∑_{z ≥ 1} u_z(t) / N(t) ≥ ε` at arbitrarily late times `t`.

Source's version: if the limit `λ̂₀` exists and `λ̂₀ < λ₁`, then `y(t) / N(t) → c ŷ` for some
`c > 0`, where `y(t) = (u_1(t), …, u_ẑ(t))` and `ŷ` is a vector with positive entries and
`A ŷ = λ₁ ŷ`, and the population has a stable plasmid-bearing subpopulation.

Source: K. Münch, R. Münch, R. Biedendieck, D. Jahn and J. Müller, "Evolutionary model for the
unequal segregation of high copy plasmids", PLoS Computational Biology 15 (2019), e1006724, Theorem
1. -/
theorem exists_frequently_le_plasmidShare [NeZero P.maxCopies] {p : Fin P.maxCopies → ℝ}
    (hb : 0 ≤ P.replicationRate) (hβ : ∀ z, 1 ≤ z → z ≤ P.maxCopies → 0 ≤ P.divisionRate z)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) (1 / 2)) (hirr : IsSupportIrreducible (P.plasmidBlock p))
    {α : ℝ → Bool} (hα : Measurable α) {u : ℝ → Fin (P.maxCopies + 1) → ℝ}
    (hu : P.IsPlasmidLoadSolution p α u) (hu0 : ∀ z, 0 ≤ u 0 z)
    (hy0 : ∃ i : Fin P.maxCopies, u 0 i.succ ≠ 0) {ρ₀ : ℝ}
    (hρ₀ : Tendsto (fun t => (∫ s in (0 : ℝ)..t, P.freeNetRate (α s)) / t) atTop (𝓝 ρ₀))
    (hlt : ρ₀ < P.plasmidGrowthBound p) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ t in atTop, ε ≤ (∑ i : Fin P.maxCopies, u t i.succ) / ∑ z, u t z := by
  classical
  have hp1 : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1 := fun i => ⟨(hp i).1, by linarith [(hp i).2]⟩
  have hW := P.plasmidBlock_offDiag_nonneg hb hβ hp1
  obtain ⟨r, w, v, hw, hv, hAv, hwA⟩ := hirr.exists_perron hW
  rw [P.plasmidGrowthBound_eq_of_mulVec_eq_smul hb hβ hp1 hirr hv hAv] at hlt
  set y : ℝ → Fin P.maxCopies → ℝ := fun t i => u t i.succ with hydef
  have hylim := hirr.tendsto_exp_neg_mul_smul hW hw hv hAv hwA (x := y)
    (fun t _ => hu.hasDerivAt_plasmid t)
  set κ := (w ⬝ᵥ y 0) / (w ⬝ᵥ v) with hκdef
  have hwv : 0 < w ⬝ᵥ v :=
    Finset.sum_pos (fun i _ => mul_pos (hw i) (hv i)) Finset.univ_nonempty
  have hwy : 0 < w ⬝ᵥ y 0 := by
    obtain ⟨i, hi⟩ := hy0
    have hyi : 0 < y 0 i := lt_of_le_of_ne (hu0 _) (Ne.symm hi)
    exact lt_of_lt_of_le (mul_pos (hw i) hyi) (Finset.single_le_sum
      (f := fun j => w j * y 0 j) (fun j _ => mul_nonneg (hw j).le (hu0 _)) (Finset.mem_univ i))
  have hκ : 0 < κ := div_pos hwy hwv
  have hynn : ∀ t, 0 ≤ t → ∀ i, 0 ≤ y t i := fun t ht i =>
    hu.plasmid_nonneg hW (fun i => hu0 _) ht i
  have hBnn : ∀ j, 0 ≤ P.plasmidFreeInflow p j := fun j =>
    mul_nonneg (segregationKernel_nonneg (hp1 j) _ _) (hβ _ (by omega) (by omega))
  set g : ℝ → ℝ := fun s => P.plasmidFreeInflow p ⬝ᵥ y s with hgdef
  have hgnn : ∀ s, 0 ≤ s → 0 ≤ g s := fun s hs =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hBnn j) (hynn s hs j)
  set R : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, P.freeNetRate (α s) with hRdef
  have hRc : Continuous R := continuous_freeNetRate_primitive hα
  have hR0 : R 0 = 0 := by simp [hRdef]
  have hyc : Continuous y := continuous_pi fun j => (continuous_apply j.succ).comp hu.1
  have hgc : Continuous g := continuous_const.dotProduct hyc
  have hEgc : Continuous fun s => Real.exp (-R s) * g s := (hRc.neg.rexp).mul hgc
  have hxeq : ∀ t, u t 0 = Real.exp (R t) * (u 0 0 + ∫ s in (0 : ℝ)..t, Real.exp (-R s) * g s) :=
    fun t => hu.free_eq hα t
  have hxnn : ∀ t, 0 ≤ t → 0 ≤ u t 0 := fun t ht => by
    rw [hxeq t]
    exact mul_nonneg (Real.exp_pos _).le (add_nonneg (hu0 0) (intervalIntegral.integral_nonneg ht
      fun s hs => mul_nonneg (Real.exp_pos _).le (hgnn s hs.1)))
  -- the rescaled plasmid-bearing part and inflow converge
  set Sinf := κ * ∑ i, v i with hSinf
  have hSinfpos : 0 < Sinf := mul_pos hκ (Finset.sum_pos (fun i _ => hv i) Finset.univ_nonempty)
  have hS : Tendsto (fun t => Real.exp (-(r * t)) * ∑ i, y t i) atTop (𝓝 Sinf) := by
    have hsum : Continuous fun z : Fin P.maxCopies → ℝ => ∑ i, z i :=
      continuous_finsetSum _ fun i _ => continuous_apply i
    have := (hsum.tendsto _).comp hylim
    simpa [Function.comp_def, Finset.mul_sum, hSinf] using this
  set H := κ * (P.plasmidFreeInflow p ⬝ᵥ v) with hHdef
  have hG : Tendsto (fun s => Real.exp (-(r * s)) * g s) atTop (𝓝 H) := by
    have hdot : Continuous fun z : Fin P.maxCopies → ℝ => P.plasmidFreeInflow p ⬝ᵥ z :=
      continuous_const.dotProduct continuous_id
    have := (hdot.tendsto _).comp hylim
    simpa [Function.comp_def, dotProduct_smul, smul_eq_mul, hgdef, hHdef] using this
  -- a bound `M` for the rescaled inflow on `[0, ∞)`
  have hGc : Continuous fun s => Real.exp (-(r * s)) * g s :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul hgc
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ s, 0 ≤ s → Real.exp (-(r * s)) * g s ≤ M := by
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (hG.eventually (gt_mem_nhds (lt_add_one H)))
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := max T₁ 0)).exists_bound_of_continuousOn
      hGc.continuousOn
    refine ⟨max (max C (H + 1)) 0, le_max_right _ _, fun s hs => ?_⟩
    by_cases hsT : s ≤ max T₁ 0
    · have h := hC s ⟨hs, hsT⟩
      rw [Real.norm_eq_abs] at h
      exact le_trans (le_abs_self _) (le_trans h (le_trans (le_max_left _ _) (le_max_left _ _)))
    · push Not at hsT
      exact le_trans (hT₁ s (le_trans (le_max_left _ _) hsT.le)).le
        (le_trans (le_max_right _ _) (le_max_left _ _))
  -- the exponent of the plasmid-free class relative to `e^{λ₁ t}`
  set c := r - ρ₀ with hcdef
  have hc : 0 < c := by linarith
  set χ : ℝ → ℝ := fun t => R t - r * t + c / 2 * t with hχdef
  have hχc : Continuous χ :=
    (hRc.sub (continuous_const.mul continuous_id)).add (continuous_const.mul continuous_id)
  have hχlim : Tendsto χ atTop atBot := by
    have hev : ∀ᶠ t in atTop, R t / t < ρ₀ + c / 4 := hρ₀.eventually (gt_mem_nhds (by linarith))
    refine tendsto_atBot_mono' atTop ?_
      ((tendsto_id (α := ℝ)).const_mul_atTop_of_neg (show -(c / 4) < 0 by linarith))
    filter_upwards [hev, eventually_gt_atTop 0] with t ht htpos
    rw [div_lt_iff₀ htpos] at ht
    simp only [hχdef, id]
    nlinarith
  -- at a record low of `χ`, the rescaled plasmid-free class is at most `u_0(0) + M / (c/2)`
  have hbound : ∀ t, 0 ≤ t → (∀ s ∈ Set.Icc 0 t, χ t ≤ χ s) →
      Real.exp (-(r * t)) * u t 0 ≤ u 0 0 + M / (c / 2) := by
    intro t ht hrec
    have hc2 : 0 < c / 2 := by linarith
    have hform : Real.exp (-(r * t)) * u t 0 = Real.exp (R t - r * t) * u 0 0 +
        ∫ s in (0 : ℝ)..t,
          Real.exp (R t - r * t - (R s - r * s)) * (Real.exp (-(r * s)) * g s) := by
      have hpt : ∀ s, Real.exp (R t - r * t) * (Real.exp (-R s) * g s) =
          Real.exp (R t - r * t - (R s - r * s)) * (Real.exp (-(r * s)) * g s) := fun s => by
        rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
        congr 2
        ring
      have hexp : Real.exp (-(r * t)) * Real.exp (R t) = Real.exp (R t - r * t) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hxeq t, ← mul_assoc, hexp, mul_add, ← intervalIntegral.integral_const_mul]
      congr 1
      exact intervalIntegral.integral_congr fun s _ => hpt s
    have h1 : Real.exp (R t - r * t) * u 0 0 ≤ u 0 0 := by
      have hχt : χ t ≤ χ 0 := hrec 0 ⟨le_rfl, ht⟩
      have hle : R t - r * t ≤ 0 := by
        simp only [hχdef, hR0, mul_zero, sub_zero, add_zero] at hχt
        nlinarith
      calc Real.exp (R t - r * t) * u 0 0 ≤ 1 * u 0 0 :=
            mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.2 hle) (hu0 0)
        _ = u 0 0 := one_mul _
    have hi1 : IntervalIntegrable (fun s => Real.exp (R t - r * t - (R s - r * s)) *
        (Real.exp (-(r * s)) * g s)) volume 0 t :=
      ((Real.continuous_exp.comp (continuous_const.sub
        (hRc.sub (continuous_const.mul continuous_id)))).mul hGc).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun s => M * Real.exp (-(c / 2) * (t - s))) volume 0 t :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id)))).intervalIntegrable _ _
    have h2 : ∫ s in (0 : ℝ)..t, Real.exp (R t - r * t - (R s - r * s)) *
        (Real.exp (-(r * s)) * g s) ≤ M / (c / 2) := by
      calc ∫ s in (0 : ℝ)..t, Real.exp (R t - r * t - (R s - r * s)) * (Real.exp (-(r * s)) * g s)
          ≤ ∫ s in (0 : ℝ)..t, M * Real.exp (-(c / 2) * (t - s)) := by
            refine intervalIntegral.integral_mono_on ht hi1 hi2 fun s hs => ?_
            have hχs := hrec s hs
            have hexple : Real.exp (R t - r * t - (R s - r * s)) ≤
                Real.exp (-(c / 2) * (t - s)) := by
              rw [Real.exp_le_exp]
              simp only [hχdef] at hχs
              nlinarith
            have hG0 : 0 ≤ Real.exp (-(r * s)) * g s :=
              mul_nonneg (Real.exp_pos _).le (hgnn s hs.1)
            calc Real.exp (R t - r * t - (R s - r * s)) * (Real.exp (-(r * s)) * g s)
                ≤ Real.exp (-(c / 2) * (t - s)) * M :=
                  mul_le_mul hexple (hM s hs.1) hG0 (Real.exp_pos _).le
              _ = M * Real.exp (-(c / 2) * (t - s)) := mul_comm _ _
        _ = M * ((1 - Real.exp (-(c / 2) * t)) / (c / 2)) := by
            rw [intervalIntegral.integral_const_mul,
              MathlibExt.Biology.Biophysics.CompartmentKinetics.integral_exp_neg_mul_sub hc2.ne']
        _ ≤ M / (c / 2) := by
            rw [mul_div_assoc']
            refine div_le_div_of_nonneg_right ?_ hc2.le
            have := Real.exp_pos (-(c / 2) * t)
            nlinarith
    linarith
  -- the plasmid share at late record lows
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 (hS.eventually (Ioo_mem_nhds
    (show Sinf / 2 < Sinf by linarith) (show Sinf < 2 * Sinf by linarith)))
  set C := u 0 0 + M / (c / 2) with hCdef
  have hC0 : 0 ≤ C := add_nonneg (hu0 0) (div_nonneg hM0 (by linarith))
  refine ⟨(Sinf / 2) / (C + 2 * Sinf), div_pos (by linarith) (by linarith), ?_⟩
  refine Filter.frequently_atTop.2 fun K => ?_
  obtain ⟨t, htK, ht0, hrec⟩ :=
    MathlibExt.Analysis.ODE.exists_ge_forall_le_of_tendsto_atBot hχc hχlim (max K K₀)
  refine ⟨t, le_trans (le_max_left _ _) htK, ?_⟩
  have hSt := hK₀ t (le_trans (le_max_right _ _) htK)
  have hφ := hbound t ht0 hrec
  have hφ0 : 0 ≤ Real.exp (-(r * t)) * u t 0 := mul_nonneg (Real.exp_pos _).le (hxnn t ht0)
  have he : 0 < Real.exp (-(r * t)) := Real.exp_pos _
  have hshare : (∑ i : Fin P.maxCopies, u t i.succ) / ∑ z, u t z =
      (Real.exp (-(r * t)) * ∑ i, y t i) /
        (Real.exp (-(r * t)) * u t 0 + Real.exp (-(r * t)) * ∑ i, y t i) := by
    rw [Fin.sum_univ_succ, ← mul_add, mul_div_mul_left _ _ he.ne']
  rw [hshare, le_div_iff₀ (by linarith [hSt.1])]
  have hden : Real.exp (-(r * t)) * u t 0 + Real.exp (-(r * t)) * ∑ i, y t i ≤ C + 2 * Sinf := by
    linarith [hSt.2]
  calc Sinf / 2 / (C + 2 * Sinf) *
        (Real.exp (-(r * t)) * u t 0 + Real.exp (-(r * t)) * ∑ i, y t i)
      ≤ Sinf / 2 / (C + 2 * Sinf) * (C + 2 * Sinf) :=
        mul_le_mul_of_nonneg_left hden (div_nonneg (by linarith) (by linarith))
    _ = Sinf / 2 := div_mul_cancel₀ _ (by linarith)
    _ ≤ Real.exp (-(r * t)) * ∑ i, y t i := hSt.1.le

/-- **The plasmid-bearing profile settles on the Perron vector.** Let `P` have `ẑ ≥ 1`, `b ≥ 0`
and `β(z) ≥ 0` for `1 ≤ z ≤ ẑ`, let the segregation strategy `p` take values in `[0, 1]` and the
plasmid-bearing block `A` (`plasmidBlock`) be irreducible (`IsSupportIrreducible`), and let `ŷ` be
a vector with positive entries and `A ŷ = λ₁ ŷ` for the spectral bound `λ₁`
(`plasmidGrowthBound`). Then for every environment `α` and every solution `u` of the plasmid-load
model (`IsPlasmidLoadSolution`) whose plasmid-bearing part `y = (u_1, …, u_ẑ)` has `y(0) ≥ 0` and
`y(0) ≠ 0`, `y(t) / ∑_i y_i(t) → ŷ / ∑_i ŷ_i` as `t → ∞`.

Source: K. Münch, R. Münch, R. Biedendieck, D. Jahn and J. Müller, "Evolutionary model for the
unequal segregation of high copy plasmids", PLoS Computational Biology 15 (2019), e1006724, section
"Long-term behavior and ESSS", Eq. (8), which states `y(t) ≈ c e^{λ₁ t} ŷ` for some `c > 0`. -/
theorem tendsto_plasmidProfile {p : Fin P.maxCopies → ℝ} [NeZero P.maxCopies]
    (hb : 0 ≤ P.replicationRate) (hβ : ∀ z, 1 ≤ z → z ≤ P.maxCopies → 0 ≤ P.divisionRate z)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (hirr : IsSupportIrreducible (P.plasmidBlock p))
    {ŷ : Fin P.maxCopies → ℝ} (hŷ : ∀ i, 0 < ŷ i)
    (hAŷ : P.plasmidBlock p *ᵥ ŷ = P.plasmidGrowthBound p • ŷ) {α : ℝ → Bool}
    {u : ℝ → Fin (P.maxCopies + 1) → ℝ} (hu : P.IsPlasmidLoadSolution p α u)
    (hy0 : ∀ i : Fin P.maxCopies, 0 ≤ u 0 i.succ) (hy0' : ∃ i : Fin P.maxCopies, u 0 i.succ ≠ 0) :
    Tendsto (fun t => (∑ i : Fin P.maxCopies, u t i.succ)⁻¹ • fun i => u t i.succ) atTop
      (𝓝 ((∑ i, ŷ i)⁻¹ • ŷ)) := by
  have hW := P.plasmidBlock_offDiag_nonneg hb hβ hp
  refine hirr.tendsto_normalize hW hŷ hAŷ (x := fun t i => u t i.succ)
    (fun t _ => hu.hasDerivAt_plasmid t) hy0 ?_
  obtain ⟨i, hi⟩ := hy0'
  exact fun h => hi (congrFun h i)

/-- **Theorem 1, persistence of the plasmid in an eventually constant environment.** Let `P` have
`ẑ ≥ 1`, `b ≥ 0` and `β(z) ≥ 0` for `1 ≤ z ≤ ẑ`, let the segregation strategy `p` take values in
`[0, 1/2]` and the plasmid-bearing block `A` (`plasmidBlock`) be irreducible
(`IsSupportIrreducible`), with spectral bound `λ₁` (`plasmidGrowthBound`) and a vector `ŷ` with
positive entries and `A ŷ = λ₁ ŷ`, and let `α` be a measurable environment with `α(t) = a` for
every `t ≥ T`. Let `u` be a solution of
the plasmid-load model (`IsPlasmidLoadSolution`) with `u(0) ≥ 0` and
`y(0) = (u_1(0), …, u_ẑ(0)) ≠ 0`, and let `N(t) = ∑_z u_z(t)`. If `β(0, a) - μ(0, a) < λ₁`, then
`y(t) / N(t) → c ŷ` for some `c > 0`, where `y(t) = (u_1(t), …, u_ẑ(t))`: a stable
plasmid-bearing subpopulation.

Source's version: if the limit `λ̂₀ = lim_{t → ∞} (1/t) ∫₀ᵗ (β(0, α(s)) - μ(0, α(s))) ds` exists
and `λ̂₀ < λ₁`, then `y(t) / N(t) → c ŷ` for some `c > 0`.

Source: K. Münch, R. Münch, R. Biedendieck, D. Jahn and J. Müller, "Evolutionary model for the
unequal segregation of high copy plasmids", PLoS Computational Biology 15 (2019), e1006724, Theorem
1. -/
theorem tendsto_plasmidProfile_of_eventually_const [NeZero P.maxCopies]
    {p : Fin P.maxCopies → ℝ} (hb : 0 ≤ P.replicationRate)
    (hβ : ∀ z, 1 ≤ z → z ≤ P.maxCopies → 0 ≤ P.divisionRate z)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) (1 / 2)) (hirr : IsSupportIrreducible (P.plasmidBlock p))
    {ŷ : Fin P.maxCopies → ℝ} (hŷ : ∀ i, 0 < ŷ i)
    (hAŷ : P.plasmidBlock p *ᵥ ŷ = P.plasmidGrowthBound p • ŷ)
    {α : ℝ → Bool} (hα : Measurable α) {T : ℝ} {a : Bool} (hTa : ∀ t, T ≤ t → α t = a)
    {u : ℝ → Fin (P.maxCopies + 1) → ℝ} (hu : P.IsPlasmidLoadSolution p α u)
    (hu0 : ∀ z, 0 ≤ u 0 z) (hy0 : ∃ i : Fin P.maxCopies, u 0 i.succ ≠ 0)
    (hlt : P.freeNetRate a < P.plasmidGrowthBound p) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun t => (∑ z, u t z)⁻¹ • fun i => u t i.succ) atTop (𝓝 (c • ŷ)) := by
  classical
  have hp1 : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1 := fun i => ⟨(hp i).1, by linarith [(hp i).2]⟩
  have hW := P.plasmidBlock_offDiag_nonneg hb hβ hp1
  obtain ⟨r, w, v, hw, hv, hAv, hwA⟩ := hirr.exists_perron hW
  have hlam := P.plasmidGrowthBound_eq_of_mulVec_eq_smul hb hβ hp1 hirr hv hAv
  rw [hlam] at hlt hAŷ
  -- `ŷ` is a positive multiple of `v`
  obtain ⟨a₀, ha₀⟩ := hirr.eq_smul_of_mulVec_eq_smul hW hv hAv hAŷ
  have ha₀pos : 0 < a₀ := by
    have h := hŷ 0
    rw [ha₀, Pi.smul_apply, smul_eq_mul] at h
    exact pos_of_mul_pos_left h (hv 0).le
  set y : ℝ → Fin P.maxCopies → ℝ := fun t i => u t i.succ with hydef
  have hyd : ∀ t, HasDerivAt y (P.plasmidBlock p *ᵥ y t) t := hu.hasDerivAt_plasmid
  have hylim := hirr.tendsto_exp_neg_mul_smul hW hw hv hAv hwA (x := y) (fun t _ => hyd t)
  set κ := (w ⬝ᵥ y 0) / (w ⬝ᵥ v) with hκdef
  have hwv : 0 < w ⬝ᵥ v :=
    Finset.sum_pos (fun i _ => mul_pos (hw i) (hv i)) Finset.univ_nonempty
  have hwy : 0 < w ⬝ᵥ y 0 := by
    obtain ⟨i, hi⟩ := hy0
    have hyi : 0 < y 0 i := lt_of_le_of_ne (hu0 _) (Ne.symm hi)
    exact lt_of_lt_of_le (mul_pos (hw i) hyi) (Finset.single_le_sum
      (f := fun j => w j * y 0 j) (fun j _ => mul_nonneg (hw j).le (hu0 _)) (Finset.mem_univ i))
  have hκ : 0 < κ := div_pos hwy hwv
  have hBnn : ∀ j, 0 ≤ P.plasmidFreeInflow p j := fun j =>
    mul_nonneg (segregationKernel_nonneg (hp1 j) _ _) (hβ _ (by omega) (by omega))
  set g : ℝ → ℝ := fun s => P.plasmidFreeInflow p ⬝ᵥ y s with hgdef
  set R : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, P.freeNetRate (α s) with hRdef
  have hRc : Continuous R := continuous_freeNetRate_primitive hα
  have hyc : Continuous y := continuous_pi fun j => (continuous_apply j.succ).comp hu.1
  have hgc : Continuous g := continuous_const.dotProduct hyc
  have hxeq : ∀ t, u t 0 = Real.exp (R t) * (u 0 0 + ∫ s in (0 : ℝ)..t, Real.exp (-R s) * g s) :=
    fun t => hu.free_eq hα t
  -- the environment after `T`
  set ρ := P.freeNetRate a with hρdef
  have hRT : ∀ t, T ≤ t → R t = R T + ρ * (t - T) := fun t ht =>
    integral_freeNetRate_of_eventually_const hα hTa ht
  set δ := r - ρ with hδdef
  have hδ : 0 < δ := by linarith
  -- the rescaled plasmid-free class converges
  set H := κ * (P.plasmidFreeInflow p ⬝ᵥ v) with hHdef
  have hH : 0 ≤ H := mul_nonneg hκ.le (Finset.sum_nonneg fun j _ => mul_nonneg (hBnn j) (hv j).le)
  have hglim : Tendsto (fun s => Real.exp (-(r * s)) * g s) atTop (𝓝 H) := by
    have hdot : Continuous fun z : Fin P.maxCopies → ℝ => P.plasmidFreeInflow p ⬝ᵥ z :=
      continuous_const.dotProduct continuous_id
    have := (hdot.tendsto _).comp hylim
    simpa [Function.comp_def, dotProduct_smul, smul_eq_mul, hgdef, hHdef] using this
  have hX : Tendsto (fun t => Real.exp (-(r * t)) * u t 0) atTop (𝓝 (H / δ)) := by
    set C₀ := u 0 0 + ∫ s in (0 : ℝ)..T, Real.exp (-R s) * g s with hC₀
    have hEgi : ∀ c d, IntervalIntegrable (fun s => Real.exp (-R s) * g s) volume c d :=
      fun c d => ((hRc.neg.rexp).mul hgc).intervalIntegrable _ _
    have hform : ∀ t, T ≤ t → Real.exp (-(r * t)) * u t 0 =
        Real.exp (R T - ρ * T) * C₀ * Real.exp (-(δ * t)) +
        ∫ s in T..t, Real.exp (-(δ * (t - s))) * (Real.exp (-(r * s)) * g s) := by
      intro t ht
      have hsplit : u 0 0 + ∫ s in (0 : ℝ)..t, Real.exp (-R s) * g s =
          C₀ + ∫ s in T..t, Real.exp (-R s) * g s := by
        rw [hC₀, ← intervalIntegral.integral_add_adjacent_intervals (hEgi 0 T) (hEgi T t)]
        ring
      have hfirst : Real.exp (-(r * t)) * Real.exp (R t) =
          Real.exp (R T - ρ * T) * Real.exp (-(δ * t)) := by
        rw [← Real.exp_add, ← Real.exp_add, hRT t ht]
        congr 1
        simp only [hδdef]
        ring
      have hsecond : Real.exp (-(r * t)) * Real.exp (R t) *
          ∫ s in T..t, Real.exp (-R s) * g s =
          ∫ s in T..t, Real.exp (-(δ * (t - s))) * (Real.exp (-(r * s)) * g s) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s hs => ?_
        have hs' : T ≤ s := by rw [Set.uIcc_of_le ht] at hs; exact hs.1
        have e1 : Real.exp (-(r * t)) * Real.exp (R t) * (Real.exp (-R s) * g s) =
            Real.exp (-(r * t) + R t + -R s) * g s := by
          rw [Real.exp_add, Real.exp_add]
          ring
        have e2 : Real.exp (-(δ * (t - s))) * (Real.exp (-(r * s)) * g s) =
            Real.exp (-(δ * (t - s)) + -(r * s)) * g s := by
          rw [Real.exp_add]
          ring
        rw [e1, e2, hRT t ht, hRT s hs']
        congr 2
        simp only [hδdef]
        ring
      calc Real.exp (-(r * t)) * u t 0 =
            Real.exp (-(r * t)) * Real.exp (R t) * C₀ +
            Real.exp (-(r * t)) * Real.exp (R t) * ∫ s in T..t, Real.exp (-R s) * g s := by
            rw [hxeq t, hsplit]
            ring
        _ = _ := by
            rw [hsecond, hfirst]
            ring
    have h1 : Tendsto (fun t => Real.exp (R T - ρ * T) * C₀ * Real.exp (-(δ * t))) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop hδ))).const_mul (Real.exp (R T - ρ * T) * C₀)
      simpa [Function.comp_def] using this
    have h2 := MathlibExt.Analysis.ODE.tendsto_integral_exp_neg_mul_sub_mul hδ
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul hgc) hglim T
    have := h1.add h2
    rw [zero_add] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop T] with t ht
    exact (hform t ht).symm
  -- the rescaled plasmid-bearing part converges
  have hS : Tendsto (fun t => Real.exp (-(r * t)) * ∑ i, y t i) atTop (𝓝 (κ * ∑ i, v i)) := by
    have hsum : Continuous fun z : Fin P.maxCopies → ℝ => ∑ i, z i :=
      continuous_finsetSum _ fun i _ => continuous_apply i
    have := (hsum.tendsto _).comp hylim
    simpa [Function.comp_def, Finset.mul_sum] using this
  set Sv : ℝ := ∑ i, v i with hSv
  have hvsum : 0 < Sv := Finset.sum_pos (fun i _ => hv i) Finset.univ_nonempty
  have hden : 0 < H / δ + κ * Sv := by
    have := div_nonneg hH hδ.le
    have := mul_pos hκ hvsum
    linarith
  refine ⟨(H / δ + κ * Sv)⁻¹ * κ / a₀, div_pos (mul_pos (inv_pos.2 hden) hκ) ha₀pos, ?_⟩
  have hlim := ((hX.add hS).inv₀ hden.ne').smul hylim
  have htarget : (H / δ + κ * Sv)⁻¹ • κ • v = ((H / δ + κ * Sv)⁻¹ * κ / a₀) • ŷ := by
    rw [ha₀, smul_smul, smul_smul]
    congr 1
    field_simp
  rw [← htarget]
  refine hlim.congr fun t => ?_
  have he : Real.exp (-(r * t)) ≠ 0 := (Real.exp_pos _).ne'
  have hs : (Real.exp (-(r * t)) * (u t 0 + ∑ i, y t i))⁻¹ * Real.exp (-(r * t)) =
      (u t 0 + ∑ i, y t i)⁻¹ := by
    rw [mul_inv, mul_comm (Real.exp _)⁻¹, mul_assoc, inv_mul_cancel₀ he, mul_one]
  rw [Fin.sum_univ_succ, ← mul_add, smul_smul, hs]


/-! ### Evolutionarily stable segregation -/

-- A ratio after rescaling numerator and denominator by exponentials.
private theorem ratio_eq_exp_mul (a b x y t : ℝ) :
    y / x = Real.exp ((b - a) * t) * ((Real.exp (-(b * t)) * y) / (Real.exp (-(a * t)) * x)) := by
  have h : Real.exp ((b - a) * t) * Real.exp (-(b * t)) = Real.exp (-(a * t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [mul_div_assoc', ← mul_assoc, h, mul_div_mul_left _ _ (Real.exp_pos _).ne']

-- The rescaled plasmid-bearing total of a solution converges, to a positive limit when the
-- plasmid-bearing initial data are nonzero.
private theorem tendsto_rescaled_plasmidTotal [NeZero P.maxCopies] {p : Fin P.maxCopies → ℝ}
    (hb : 0 ≤ P.replicationRate) (hβ : ∀ z, 1 ≤ z → z ≤ P.maxCopies → 0 ≤ P.divisionRate z)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (hirr : IsSupportIrreducible (P.plasmidBlock p))
    {α : ℝ → Bool} {u : ℝ → Fin (P.maxCopies + 1) → ℝ} (hu : P.IsPlasmidLoadSolution p α u)
    (hy0 : ∀ i : Fin P.maxCopies, 0 ≤ u 0 i.succ) :
    ∃ L : ℝ, 0 ≤ L ∧ ((∃ i : Fin P.maxCopies, u 0 i.succ ≠ 0) → 0 < L) ∧
      Tendsto (fun t => Real.exp (-(P.plasmidGrowthBound p * t)) *
        ∑ i : Fin P.maxCopies, u t i.succ) atTop (𝓝 L) := by
  classical
  have hW := P.plasmidBlock_offDiag_nonneg hb hβ hp
  obtain ⟨r, w, v, hw, hv, hAv, hwA⟩ := hirr.exists_perron hW
  rw [P.plasmidGrowthBound_eq_of_mulVec_eq_smul hb hβ hp hirr hv hAv]
  set y : ℝ → Fin P.maxCopies → ℝ := fun t i => u t i.succ with hydef
  have hylim := hirr.tendsto_exp_neg_mul_smul hW hw hv hAv hwA (x := y)
    (fun t _ => hu.hasDerivAt_plasmid t)
  have hwv : 0 < w ⬝ᵥ v :=
    Finset.sum_pos (fun i _ => mul_pos (hw i) (hv i)) Finset.univ_nonempty
  have hvsum : 0 < ∑ i, v i := Finset.sum_pos (fun i _ => hv i) Finset.univ_nonempty
  have hwy : 0 ≤ w ⬝ᵥ y 0 := Finset.sum_nonneg fun j _ => mul_nonneg (hw j).le (hy0 j)
  refine ⟨(w ⬝ᵥ y 0) / (w ⬝ᵥ v) * ∑ i, v i, mul_nonneg (div_nonneg hwy hwv.le) hvsum.le,
    fun ⟨i, hi⟩ => ?_, ?_⟩
  · have hyi : 0 < y 0 i := lt_of_le_of_ne (hy0 _) (Ne.symm hi)
    have : 0 < w ⬝ᵥ y 0 := lt_of_lt_of_le (mul_pos (hw i) hyi) (Finset.single_le_sum
      (f := fun j => w j * y 0 j) (fun j _ => mul_nonneg (hw j).le (hy0 _)) (Finset.mem_univ i))
    exact mul_pos (div_pos this hwv) hvsum
  · have hsum : Continuous fun z : Fin P.maxCopies → ℝ => ∑ i, z i :=
      continuous_finsetSum _ fun i _ => continuous_apply i
    have := (hsum.tendsto _).comp hylim
    simpa [Function.comp_def, Finset.mul_sum] using this

/-- **The larger spectral bound outgrows the smaller one.** Let `P` have `ẑ ≥ 1`, `b ≥ 0` and
`β(z) ≥ 0` for `1 ≤ z ≤ ẑ`, and let `p` and `q` be segregation strategies with values in `[0, 1]`
whose plasmid-bearing blocks (`plasmidBlock`) are irreducible (`IsSupportIrreducible`) and whose
spectral bounds (`plasmidGrowthBound`) satisfy `λ₁(q) < λ₁(p)`. Let `u` and `v` be solutions of
the plasmid-load model (`IsPlasmidLoadSolution`) for `p` and `q` in the same environment `α`,
with nonnegative plasmid-bearing initial data, nonzero for `u`. Then the ratio of their
plasmid-bearing totals `∑_{z ≥ 1} v_z(t) / ∑_{z ≥ 1} u_z(t)` tends to `0`.

Source: K. Münch, R. Münch, R. Biedendieck, D. Jahn and J. Müller, "Evolutionary model for the
unequal segregation of high copy plasmids", PLoS Computational Biology 15 (2019), e1006724, section
"Long-term behavior and ESSS", before Definition 2, which states that the subpopulation with the
larger `λ₁` grows faster and out-competes the other. -/
theorem tendsto_plasmidTotal_ratio_zero [NeZero P.maxCopies] {p q : Fin P.maxCopies → ℝ}
    (hb : 0 ≤ P.replicationRate) (hβ : ∀ z, 1 ≤ z → z ≤ P.maxCopies → 0 ≤ P.divisionRate z)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1)
    (hirrp : IsSupportIrreducible (P.plasmidBlock p))
    (hirrq : IsSupportIrreducible (P.plasmidBlock q)) {α : ℝ → Bool}
    {u v : ℝ → Fin (P.maxCopies + 1) → ℝ} (hu : P.IsPlasmidLoadSolution p α u)
    (hv : P.IsPlasmidLoadSolution q α v) (hu0 : ∀ i : Fin P.maxCopies, 0 ≤ u 0 i.succ)
    (hu0' : ∃ i : Fin P.maxCopies, u 0 i.succ ≠ 0) (hv0 : ∀ i : Fin P.maxCopies, 0 ≤ v 0 i.succ)
    (hlt : P.plasmidGrowthBound q < P.plasmidGrowthBound p) :
    Tendsto (fun t => (∑ i : Fin P.maxCopies, v t i.succ) / ∑ i : Fin P.maxCopies, u t i.succ)
      atTop (𝓝 0) := by
  obtain ⟨Lp, -, hLp, hlimp⟩ := tendsto_rescaled_plasmidTotal hb hβ hp hirrp hu hu0
  obtain ⟨Lq, -, -, hlimq⟩ := tendsto_rescaled_plasmidTotal hb hβ hq hirrq hv hv0
  have hLp' := hLp hu0'
  set d := P.plasmidGrowthBound q - P.plasmidGrowthBound p with hd
  have hdneg : d < 0 := by linarith
  have hexp : Tendsto (fun t => Real.exp (d * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hdneg)
  have := hexp.mul (hlimq.div hlimp hLp'.ne')
  rw [zero_mul] at this
  refine this.congr fun t => ?_
  simp only [Pi.div_apply]
  exact (ratio_eq_exp_mul _ _ _ _ t).symm

variable (P) in
/-- **Definition 2, evolutionarily stable segregation strategy.** For parameters `P`, a segregation
strategy `p⋆ ∈ [0, 1/2]^ẑ` that maximizes the spectral bound `λ₁(p)` (`plasmidGrowthBound`) over
the strategies `p ∈ [0, 1/2]^ẑ`.

Source: introduced here, for the ESSS of K. Münch, R. Münch, R. Biedendieck, D. Jahn and J. Müller,
"Evolutionary model for the unequal segregation of high copy plasmids", PLoS Computational Biology
15 (2019), e1006724, Definition 2, which is stated there as the strategy in `[0, 0.5]^ẑ` maximizing
`λ₁(p_z)`. -/
def IsSegregationESS (pstar : Fin P.maxCopies → ℝ) : Prop :=
  pstar ∈ Set.univ.pi (fun _ => Set.Icc (0 : ℝ) (1 / 2)) ∧
    ∀ p ∈ Set.univ.pi (fun _ => Set.Icc (0 : ℝ) (1 / 2)),
      P.plasmidGrowthBound p ≤ P.plasmidGrowthBound pstar

/-- **A population with the evolutionarily stable segregation strategy is not outgrown.** Let
`P` have `ẑ ≥ 1`, `b ≥ 0` and `β(z) ≥ 0` for `1 ≤ z ≤ ẑ`, let `p⋆` be an evolutionarily stable
segregation strategy (`IsSegregationESS`) and `q ∈ [0, 1/2]^ẑ` another strategy, both with
irreducible plasmid-bearing blocks (`plasmidBlock`, `IsSupportIrreducible`). Let `u` and `v` be
solutions of the plasmid-load model (`IsPlasmidLoadSolution`) for `p⋆` and `q` in the same
environment `α`, with nonnegative plasmid-bearing initial data, nonzero for `u`. Then the ratio of
the invader's plasmid-bearing total to the resident's, `∑_{z ≥ 1} v_z(t) / ∑_{z ≥ 1} u_z(t)`, is
bounded for all large `t`.

Source: K. Münch, R. Münch, R. Biedendieck, D. Jahn and J. Müller, "Evolutionary model for the
unequal segregation of high copy plasmids", PLoS Computational Biology 15 (2019), e1006724, after
Definition 2, which states that under `λ̂₀ < λ₁(p⋆)`, for the long-run growth rate
`λ̂₀ = lim_{t → ∞} (1/t) ∫₀ᵗ (β(0, α(s)) - μ(0, α(s))) ds` of plasmid-free cells and the spectral
bound `λ₁(p⋆)` (`plasmidGrowthBound`) of the plasmid-bearing block of `p⋆`, the population with
segregation strategy `p⋆` cannot be invaded by another segregation strategy. -/
theorem IsSegregationESS.plasmidTotal_ratio_bounded [NeZero P.maxCopies]
    {pstar q : Fin P.maxCopies → ℝ} (hess : P.IsSegregationESS pstar)
    (hb : 0 ≤ P.replicationRate) (hβ : ∀ z, 1 ≤ z → z ≤ P.maxCopies → 0 ≤ P.divisionRate z)
    (hq : q ∈ Set.univ.pi (fun _ => Set.Icc (0 : ℝ) (1 / 2)))
    (hirrp : IsSupportIrreducible (P.plasmidBlock pstar))
    (hirrq : IsSupportIrreducible (P.plasmidBlock q)) {α : ℝ → Bool}
    {u v : ℝ → Fin (P.maxCopies + 1) → ℝ} (hu : P.IsPlasmidLoadSolution pstar α u)
    (hv : P.IsPlasmidLoadSolution q α v) (hu0 : ∀ i : Fin P.maxCopies, 0 ≤ u 0 i.succ)
    (hu0' : ∃ i : Fin P.maxCopies, u 0 i.succ ≠ 0)
    (hv0 : ∀ i : Fin P.maxCopies, 0 ≤ v 0 i.succ) :
    ∃ C : ℝ, ∀ᶠ t in atTop,
      (∑ i : Fin P.maxCopies, v t i.succ) / ∑ i : Fin P.maxCopies, u t i.succ ≤ C := by
  have hp1 : ∀ i, pstar i ∈ Set.Icc (0 : ℝ) 1 := fun i =>
    ⟨(hess.1 i (Set.mem_univ _)).1, by linarith [(hess.1 i (Set.mem_univ _)).2]⟩
  have hq1 : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1 := fun i =>
    ⟨(hq i (Set.mem_univ _)).1, by linarith [(hq i (Set.mem_univ _)).2]⟩
  have hle := hess.2 q hq
  obtain ⟨Lp, -, hLp, hlimp⟩ := tendsto_rescaled_plasmidTotal hb hβ hp1 hirrp hu hu0
  obtain ⟨Lq, hLq, -, hlimq⟩ := tendsto_rescaled_plasmidTotal hb hβ hq1 hirrq hv hv0
  have hLp' := hLp hu0'
  set d := P.plasmidGrowthBound q - P.plasmidGrowthBound pstar with hd
  have hd0 : d ≤ 0 := by linarith
  have hQ := hlimq.div hlimp hLp'.ne'
  refine ⟨Lq / Lp + 1, ?_⟩
  have hvnn : ∀ t, 0 ≤ t → 0 ≤ ∑ i : Fin P.maxCopies, v t i.succ := fun t ht =>
    Finset.sum_nonneg fun i _ =>
      hv.plasmid_nonneg (P.plasmidBlock_offDiag_nonneg hb hβ hq1) hv0 ht i
  filter_upwards [hQ.eventually (gt_mem_nhds (show Lq / Lp < Lq / Lp + 1 by linarith)),
    hlimp.eventually (lt_mem_nhds hLp'), eventually_ge_atTop 0] with t hQt hpos ht
  rw [ratio_eq_exp_mul (P.plasmidGrowthBound pstar) (P.plasmidGrowthBound q) _ _ t]
  have hQnn : 0 ≤ (Real.exp (-(P.plasmidGrowthBound q * t)) * ∑ i : Fin P.maxCopies, v t i.succ) /
      (Real.exp (-(P.plasmidGrowthBound pstar * t)) * ∑ i : Fin P.maxCopies, u t i.succ) :=
    div_nonneg (mul_nonneg (Real.exp_pos _).le (hvnn t ht)) hpos.le
  have hexp1 : Real.exp (d * t) ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hd0 ht)
  calc Real.exp (d * t) * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hexp1 hQnn
    _ ≤ Lq / Lp + 1 := by rw [one_mul]; exact hQt.le


/-! ### Two counterexamples to Theorem 1 as stated in the source -/

-- One plasmid class whose cells never divide.
private def nonDividingParams : PlasmidLoadParams := ⟨1, 0, fun _ => 0, fun _ => 1, fun _ => 0⟩

-- One plasmid class, and an antibiotic that stops division of plasmid-free cells and kills them.
private def switchingParams : PlasmidLoadParams :=
  ⟨1, 0, fun _ => 1, fun a => if a then 0 else 1, fun a => if a then 3 else 0⟩

private instance : NeZero nonDividingParams.maxCopies := ⟨one_ne_zero⟩
private instance : NeZero switchingParams.maxCopies := ⟨one_ne_zero⟩
private instance : Subsingleton (Fin nonDividingParams.maxCopies) :=
  inferInstanceAs (Subsingleton (Fin 1))
private instance : Subsingleton (Fin switchingParams.maxCopies) :=
  inferInstanceAs (Subsingleton (Fin 1))

-- With one plasmid class and no replication, the plasmid-bearing block vanishes.
private theorem plasmidBlock_eq_zero_of_maxCopies_eq_one {P : PlasmidLoadParams}
    (h1 : P.maxCopies = 1) (h0 : P.replicationRate = 0) (q : Fin P.maxCopies → ℝ) :
    P.plasmidBlock q = 0 := by
  ext i j
  have hi : (i : ℕ) = 0 := by have := i.isLt; omega
  have hj : (j : ℕ) = 0 := by have := j.isLt; omega
  have hij : i = j := Fin.ext (by omega)
  subst hij
  simp only [plasmidBlock, Matrix.of_apply, ↓reduceIte, hi, zero_add,
    one_ne_zero, le_refl, Matrix.zero_apply, copyRate, h0, zero_mul, neg_zero,
    zero_sub, segregationKernel, segregationProb, Nat.choose_self, Nat.cast_one, pow_one,
    one_mul, Nat.sub_self, pow_zero, mul_one, Nat.choose_zero_right, Nat.sub_zero]
  ring

/-- **Without a source of plasmid-free cells the plasmid need not be lost.** There are
parameters `P` with `ẑ = 1`, `b = 0` and `β(1) = 0`, a segregation strategy with values in
`[0, 1/2]`, a constant environment `α` without the antibiotic and a solution `u` of the
plasmid-load model (`IsPlasmidLoadSolution`) with `u(0) ≥ 0`, `u_0(0) = 0` and
`y(0) = (u_1(0), …, u_ẑ(0)) ≠ 0`, such that the plasmid-bearing block (`plasmidBlock`) is
irreducible (`IsSupportIrreducible`) and
`λ̂₀ = lim_{t → ∞} (1/t) ∫₀ᵗ (β(0, α(s)) - μ(0, α(s))) ds = 1 > λ₁` for the spectral bound `λ₁`
(`plasmidGrowthBound`), but `∑_{z ≥ 1} u_z(t) / N(t)`, with `N(t) = ∑_z u_z(t)`, does not tend
to `0`.

Source: derived here, for Theorem 1 of K. Münch, R. Münch, R. Biedendieck, D. Jahn and J. Müller,
"Evolutionary model for the unequal segregation of high copy plasmids", PLoS Computational Biology
15 (2019), e1006724, which states that `∑_{z ≥ 1} u_z(t) / N(t) → 0` whenever `λ̂₀ > λ₁`. -/
theorem exists_plasmidShare_not_tendsto_zero :
    ∃ (P : PlasmidLoadParams) (p : Fin P.maxCopies → ℝ) (α : ℝ → Bool)
      (u : ℝ → Fin (P.maxCopies + 1) → ℝ),
      P.maxCopies = 1 ∧ P.replicationRate = 0 ∧ P.divisionRate 1 = 0 ∧
      (∀ z, 1 ≤ z → z ≤ P.maxCopies → 0 ≤ P.divisionRate z) ∧
      (∀ i, p i ∈ Set.Icc (0 : ℝ) (1 / 2)) ∧ IsSupportIrreducible (P.plasmidBlock p) ∧
      (∀ t, α t = false) ∧ Measurable α ∧ P.IsPlasmidLoadSolution p α u ∧ (∀ z, 0 ≤ u 0 z) ∧
      u 0 0 = 0 ∧
      (∃ i : Fin P.maxCopies, u 0 i.succ ≠ 0) ∧
      Tendsto (fun t => (∫ s in (0 : ℝ)..t, P.freeNetRate (α s)) / t) atTop (𝓝 1) ∧
      P.plasmidGrowthBound p < 1 ∧
      ¬ Tendsto (fun t => (∑ i : Fin P.maxCopies, u t i.succ) / ∑ z, u t z) atTop (𝓝 0) := by
  set P := nonDividingParams with hPdef
  have h1 : P.maxCopies = 1 := rfl
  have hA := plasmidBlock_eq_zero_of_maxCopies_eq_one h1 rfl (fun _ => 1 / 2)
  have hB : P.plasmidFreeInflow (fun _ => 1 / 2) = 0 := by
    funext j
    simp [plasmidFreeInflow, hPdef, nonDividingParams]
  set u : ℝ → Fin (P.maxCopies + 1) → ℝ := fun _ z => if z = 0 then 0 else 1 with hudef
  have hF : ∀ a, P.plasmidLoadField (fun _ => 1 / 2) a (u 0) = 0 := by
    intro a
    funext z
    refine Fin.cases ?_ (fun i => ?_) z
    · rw [(P.plasmidLoadField_split _ a _).1, hB]
      simp [hudef]
    · rw [(P.plasmidLoadField_split _ a _).2 i, hA]
      simp
  refine ⟨P, fun _ => 1 / 2, fun _ => false, u, h1, rfl, rfl, fun z _ _ => le_rfl,
    fun i => ⟨by norm_num, le_rfl⟩, IsSupportIrreducible.of_subsingleton _, fun _ => rfl,
    measurable_const,
    ⟨continuous_const, fun z t => ?_⟩, fun z => ?_, by simp [hudef], ⟨0, by simp [hudef]⟩, ?_,
    ?_, ?_⟩
  · have h0 : ∀ s, P.plasmidLoadField (fun _ => 1 / 2) false (u s) z = 0 := fun s =>
      congrFun (hF false) z
    simp only [h0, intervalIntegral.integral_zero, add_zero]
    rfl
  · simp only [hudef]
    split_ifs <;> norm_num
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp [freeNetRate, hPdef, nonDividingParams, ht.ne']
  · rw [P.plasmidGrowthBound_eq_of_mulVec_eq_smul (v := fun _ => 1) (r := 0) le_rfl
      (fun z _ _ => le_rfl) (fun i => ⟨by norm_num, by norm_num⟩)
      (IsSupportIrreducible.of_subsingleton _) (fun _ => one_pos) (by rw [hA]; simp)]
    norm_num
  · intro h
    have h1' : Tendsto (fun t => (∑ i : Fin P.maxCopies, u t i.succ) / ∑ z, u t z) atTop
        (𝓝 1) := tendsto_const_nhds.congr fun t => by
          simp [hudef, Fin.sum_univ_succ, hPdef, nonDividingParams]
    exact one_ne_zero (tendsto_nhds_unique h1' h)


/-- **Persistence can fail in a periodically switching environment.** There are parameters `P`
with `ẑ = 1`, `b = 0`, `β(1) = 1`, `β(0, α) = 1` and `μ(0, α) = 0` without the antibiotic, and
`β(0, α) = 0` and `μ(0, α) = 3` with it, a segregation strategy with values in `[0, 1/2]`, an
environment `α` of period `2` that has no antibiotic on `[2k, 2k + 1)` and the antibiotic on
`[2k + 1, 2k + 2)`, and a solution `u` of the plasmid-load model (`IsPlasmidLoadSolution`) with
`u(0) ≥ 0` and `y(0) ≠ 0`, where `y(t) = (u_1(t), …, u_ẑ(t))`, such that the plasmid-bearing block
(`plasmidBlock`) is irreducible (`IsSupportIrreducible`) and
`λ̂₀ = lim_{t → ∞} (1/t) ∫₀ᵗ (β(0, α(s)) - μ(0, α(s))) ds = -1 < λ₁` for the spectral bound `λ₁`
(`plasmidGrowthBound`), but `y(t) / N(t)`, with `N(t) = ∑_z u_z(t)`, converges to `c ŷ` for no
`c > 0` and no vector `ŷ` with positive entries.

Source: derived here, for Theorem 1 of K. Münch, R. Münch, R. Biedendieck, D. Jahn and J. Müller,
"Evolutionary model for the unequal segregation of high copy plasmids", PLoS Computational Biology
15 (2019), e1006724, which states that `y(t) / N(t) → c ŷ` for some `c > 0`, with `ŷ` a vector
with positive entries and `A ŷ = λ₁ ŷ` for the plasmid-bearing block `A`, whenever `λ̂₀ < λ₁`, for
the switching environment of its section "Long-term behavior and ESSS". -/
theorem exists_plasmidProfile_not_tendsto :
    ∃ (P : PlasmidLoadParams) (p : Fin P.maxCopies → ℝ) (α : ℝ → Bool)
      (u : ℝ → Fin (P.maxCopies + 1) → ℝ),
      P.maxCopies = 1 ∧ P.replicationRate = 0 ∧ P.divisionRate 1 = 1 ∧
      P.freeDivisionRate false = 1 ∧ P.freeDeathRate false = 0 ∧
      P.freeDivisionRate true = 0 ∧ P.freeDeathRate true = 3 ∧
      (∀ z, 1 ≤ z → z ≤ P.maxCopies → 0 ≤ P.divisionRate z) ∧
      (∀ i, p i ∈ Set.Icc (0 : ℝ) (1 / 2)) ∧ IsSupportIrreducible (P.plasmidBlock p) ∧
      Measurable α ∧ (∀ t, α (t + 2) = α t) ∧ (∀ t, (α t = true ↔ Odd ⌊t⌋)) ∧
      P.IsPlasmidLoadSolution p α u ∧ (∀ z, 0 ≤ u 0 z) ∧
      (∃ i : Fin P.maxCopies, u 0 i.succ ≠ 0) ∧
      Tendsto (fun t => (∫ s in (0 : ℝ)..t, P.freeNetRate (α s)) / t) atTop (𝓝 (-1)) ∧
      -1 < P.plasmidGrowthBound p ∧
      ∀ c : ℝ, 0 < c → ∀ ŷ : Fin P.maxCopies → ℝ, (∀ i, 0 < ŷ i) →
        ¬ Tendsto (fun t => (∑ z, u t z)⁻¹ • fun i => u t i.succ) atTop (𝓝 (c • ŷ)) := by
  classical
  set P := switchingParams with hPdef
  have h1 : P.maxCopies = 1 := rfl
  set q : Fin P.maxCopies → ℝ := fun _ => 1 / 2 with hqdef
  have hA := plasmidBlock_eq_zero_of_maxCopies_eq_one h1 rfl q
  have hB : P.plasmidFreeInflow q = fun _ => 1 := by
    funext j
    have hj : (j : ℕ) = 0 := by have := j.isLt; omega
    simp [plasmidFreeInflow, hPdef, switchingParams, hj, segregationKernel, segregationProb, hqdef]
  set α : ℝ → Bool := fun t => decide (Odd ⌊t⌋) with hαdef
  have hα : Measurable α :=
    (measurable_from_top (f := fun n : ℤ => decide (Odd n))).comp Int.measurable_floor
  set rf : ℝ → ℝ := fun s => P.freeNetRate (α s) with hrfdef
  have hr : LocallyIntegrable rf volume := freeNetRate_locallyIntegrable hα
  set X := MathlibExt.Analysis.ODE.scalarVariationOfConstants rf (fun _ => 1) 0 with hXdef
  have hXc : Continuous X :=
    MathlibExt.Analysis.ODE.continuous_scalarVariationOfConstants hr continuous_const 0
  have hXeq : ∀ t, X t = 0 + ∫ s in (0 : ℝ)..t, (rf s * X s + 1) := fun t =>
    MathlibExt.Analysis.ODE.scalarVariationOfConstants_integral_eq hr continuous_const 0 t
  have hX0 : X 0 = 0 := by simp [hXdef, MathlibExt.Analysis.ODE.scalarVariationOfConstants]
  set u : ℝ → Fin (P.maxCopies + 1) → ℝ := fun t z => if z = 0 then X t else 1 with hudef
  -- the rate on the unit intervals
  set ρ : ℕ → ℝ := fun n => P.freeNetRate (decide (Odd (n : ℤ))) with hρdef
  have hρeven : ∀ k : ℕ, ρ (2 * k) = 1 := fun k => by
    have : ¬ Odd ((2 * k : ℕ) : ℤ) := by
      rw [Int.not_odd_iff_even]
      exact ⟨k, by push_cast; ring⟩
    simp only [hρdef, this, decide_false]
    norm_num [freeNetRate, hPdef, switchingParams]
  have hρodd : ∀ k : ℕ, ρ (2 * k + 1) = -3 := fun k => by
    have : Odd ((2 * k + 1 : ℕ) : ℤ) := ⟨k, by push_cast; ring⟩
    simp only [hρdef, this, decide_true]
    norm_num [freeNetRate, hPdef, switchingParams]
  have hunit : ∀ (n : ℕ) {f : ℝ → ℝ}, ∫ s in (n : ℝ)..(n + 1), rf s * f s =
      ρ n * ∫ s in (n : ℝ)..(n + 1), f s := by
    intro n f
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (Real.volume_singleton (a := (n : ℝ) + 1))]
      with s hs hsI
    rw [Set.uIoc_of_le (by linarith)] at hsI
    have hlt : s < n + 1 := lt_of_le_of_ne hsI.2 (by simpa using hs)
    have hfl : ⌊s⌋ = (n : ℤ) := Int.floor_eq_iff.2 ⟨by exact_mod_cast hsI.1.le, by
      exact_mod_cast hlt⟩
    simp only [hrfdef, hαdef, hfl, hρdef]
  have hrfb : ∀ s, |rf s| ≤ 3 := fun s => by
    simp only [hrfdef, freeNetRate, hPdef, switchingParams]
    cases α s <;> norm_num
  -- the averages of the rate tend to `-1`
  set R : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, rf s with hRdef
  have hii : ∀ a b, IntervalIntegrable rf volume a b := fun a b =>
    (hr.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hRstep : ∀ n : ℕ, R (n + 1) = R n + ρ n := by
    intro n
    have h := hunit n (f := fun _ => 1)
    simp only [mul_one, intervalIntegral.integral_const, smul_eq_mul] at h
    simp only [hRdef]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hii 0 n) (hii n (n + 1)), h]
    ring
  have hReven : ∀ k : ℕ, R (2 * k) = -(2 * k) := by
    intro k
    induction k with
    | zero => simp [hRdef]
    | succ k ih =>
      have e1 := hRstep (2 * k)
      have e2 := hRstep (2 * k + 1)
      push_cast at e1 e2 ⊢
      rw [show (2 : ℝ) * (k + 1) = 2 * k + 1 + 1 by ring, e2, e1, hρeven, hρodd, ih]
      ring
  have hRbound : ∀ t, 0 ≤ t → |R t + t| ≤ 8 := by
    intro t ht
    set k := ⌊t / 2⌋₊ with hk
    have hk1 : (2 * k : ℝ) ≤ t := by
      have := Nat.floor_le (show 0 ≤ t / 2 by linarith)
      rw [← hk] at this
      linarith
    have hk2 : t < 2 * k + 2 := by
      have := Nat.lt_floor_add_one (t / 2)
      rw [← hk] at this
      linarith
    have hdiff : |R t - R (2 * k)| ≤ 6 := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (2 * k : ℝ)) (b := t)
        (C := 3) (f := rf) fun s _ => by rw [Real.norm_eq_abs]; exact hrfb s
      have hsplit : R t - R (2 * k) = ∫ s in (2 * k : ℝ)..t, rf s := by
        simp only [hRdef]
        rw [intervalIntegral.integral_interval_sub_left (hii 0 t) (hii 0 (2 * k))]
      rw [hsplit, ← Real.norm_eq_abs]
      calc ‖∫ s in (2 * k : ℝ)..t, rf s‖ ≤ 3 * |t - 2 * k| := h
        _ ≤ 3 * 2 := by
            rw [abs_of_nonneg (by linarith)]
            linarith
        _ = 6 := by norm_num
    have hRk := hReven k
    calc |R t + t| = |(R t - R (2 * k)) + (t - 2 * k)| := by rw [hRk]; ring_nf
      _ ≤ |R t - R (2 * k)| + |t - 2 * k| := abs_add_le _ _
      _ ≤ 6 + 2 := by
          rw [abs_of_nonneg (show 0 ≤ t - 2 * k by linarith)]
          linarith
      _ = 8 := by norm_num
  have havg : Tendsto (fun t => R t / t) atTop (𝓝 (-1)) := by
    have h0 : Tendsto (fun t => (R t + t) / t) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := (8 : ℝ))).div_atTop tendsto_id)
      filter_upwards [eventually_gt_atTop 0] with t ht
      rw [Real.norm_eq_abs, abs_div, abs_of_pos ht]
      exact div_le_div_of_nonneg_right (hRbound t ht.le) ht.le
    have := h0.sub (tendsto_const_nhds (x := (1 : ℝ)))
    rw [zero_sub] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    field_simp
    ring
  -- the field along the solution
  have hF0 : ∀ a t, P.plasmidLoadField q a (u t) 0 = P.freeNetRate a * X t + 1 := by
    intro a t
    rw [(P.plasmidLoadField_split q a (u t)).1, hB]
    simp [hudef, dotProduct, h1]
  have hFs : ∀ a t (i : Fin P.maxCopies), P.plasmidLoadField q a (u t) i.succ = 0 := by
    intro a t i
    rw [(P.plasmidLoadField_split q a (u t)).2 i, hA]
    simp
  have hsol : P.IsPlasmidLoadSolution q α u := by
    refine ⟨continuous_pi fun z => ?_, fun z t => ?_⟩
    · by_cases hz : z = 0
      · simpa [hudef, hz] using hXc
      · simpa [hudef, hz] using continuous_const
    · refine Fin.cases ?_ (fun i => ?_) z
      · simp only [hF0]
        simp only [hudef, ↓reduceIte, hX0]
        exact hXeq t
      · simp only [hFs, intervalIntegral.integral_zero, add_zero]
        simp [hudef]
  refine ⟨P, q, α, u, h1, rfl, rfl, rfl, rfl, rfl, rfl, fun z _ _ => zero_le_one,
    fun i => ⟨by norm_num, le_rfl⟩,
    IsSupportIrreducible.of_subsingleton _, hα, fun t => ?_, fun t => ?_, hsol, fun z => ?_,
    ⟨0, by simp [hudef]⟩, havg, ?_, ?_⟩
  · -- the period
    have hpar : Odd (⌊t⌋ + 2) ↔ Odd ⌊t⌋ := by
      rw [Int.odd_add]
      simp [even_two]
    simp only [hαdef]
    rw [show t + 2 = t + ((2 : ℤ) : ℝ) by norm_num, Int.floor_add_intCast]
    simp only [hpar]
  · simp [hαdef]
  · by_cases hz : z = 0 <;> simp [hudef, hz, hX0]
  · rw [P.plasmidGrowthBound_eq_of_mulVec_eq_smul (v := fun _ => 1) (r := 0) le_rfl
      (fun z _ _ => zero_le_one) (fun i => ⟨by norm_num, by norm_num⟩)
      (IsSupportIrreducible.of_subsingleton _) (fun _ => one_pos) (by rw [hA]; simp)]
    norm_num
  · -- no convergence
    intro c hc ŷ hŷ hlim
    have hN : ∀ t, ∑ z, u t z = X t + 1 := fun t => by
      rw [Fin.sum_univ_succ]
      simp only [hudef, ↓reduceIte, Fin.succ_ne_zero, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, h1, one_smul]
    have hcomp := ((continuous_apply (0 : Fin P.maxCopies)).tendsto _).comp hlim
    have hL₀ : 0 < c * ŷ 0 := mul_pos hc (hŷ 0)
    have hinv : Tendsto (fun t => (X t + 1)⁻¹) atTop (𝓝 (c * ŷ 0)) := by
      refine hcomp.congr fun t => ?_
      simp only [Function.comp_def, Pi.smul_apply, smul_eq_mul]
      rw [hN t]
      simp [hudef]
    have hXlim : Tendsto X atTop (𝓝 ((c * ŷ 0)⁻¹ - 1)) := by
      have := (hinv.inv₀ hL₀.ne').sub_const 1
      refine this.congr fun t => ?_
      simp
    set L := (c * ŷ 0)⁻¹ - 1 with hLdef
    have hXn : Tendsto (fun n : ℕ => X n) atTop (𝓝 L) := hXlim.comp tendsto_natCast_atTop_atTop
    have hXn1 : Tendsto (fun n : ℕ => X (n + 1)) atTop (𝓝 L) :=
      hXlim.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hD : Tendsto (fun n : ℕ => X (n + 1) - X n) atTop (𝓝 0) := by
      have := hXn1.sub hXn
      rwa [sub_self] at this
    have hI := MathlibExt.Analysis.ODE.tendsto_intervalIntegral_nat_add_one_of_tendsto hXc hXlim
    have hrel : ∀ n : ℕ, X (n + 1) - X n = (ρ n * ∫ s in (n : ℝ)..(n + 1), X s) + 1 := by
      intro n
      have hiA : ∀ a b : ℝ, IntervalIntegrable (fun s => rf s * X s) volume a b := fun a b =>
        ((hr.integrableOn_isCompact isCompact_uIcc).mul_continuousOn hXc.continuousOn
          isCompact_uIcc).intervalIntegrable
      have hi : ∀ a b : ℝ, IntervalIntegrable (fun s => rf s * X s + 1) volume a b := fun a b =>
        (hiA a b).add intervalIntegrable_const
      rw [hXeq (n + 1), hXeq n, zero_add, zero_add,
        intervalIntegral.integral_interval_sub_left (hi 0 _) (hi 0 _),
        intervalIntegral.integral_add (hiA _ _) intervalIntegrable_const, hunit n,
        intervalIntegral.integral_const]
      simp
    have h2k : StrictMono fun k : ℕ => 2 * k := fun a b h => by dsimp only; omega
    have h2k1 : StrictMono fun k : ℕ => 2 * k + 1 := fun a b h => by dsimp only; omega
    have heven : L + 1 = 0 := by
      have hlim1 := (hD.comp h2k.tendsto_atTop)
      have hlim2 : Tendsto (fun k : ℕ => X ((2 * k : ℕ) + 1) - X (2 * k : ℕ)) atTop
          (𝓝 (1 * L + 1)) := by
        refine ((hI.comp h2k.tendsto_atTop).const_mul 1 |>.add_const 1).congr fun k => ?_
        simp only [Function.comp_def]
        rw [hrel, hρeven]
      exact (tendsto_nhds_unique hlim2 hlim1).symm ▸ (by ring)
    have hodd : -3 * L + 1 = 0 := by
      have hlim1 := (hD.comp h2k1.tendsto_atTop)
      have hlim2 : Tendsto (fun k : ℕ => X ((2 * k + 1 : ℕ) + 1) - X (2 * k + 1 : ℕ)) atTop
          (𝓝 (-3 * L + 1)) := by
        refine ((hI.comp h2k1.tendsto_atTop).const_mul (-3) |>.add_const 1).congr fun k => ?_
        simp only [Function.comp_def]
        rw [hrel, hρodd]
      exact tendsto_nhds_unique hlim2 hlim1
    linarith

end PlasmidLoadParams

end Domains.Biology.Ecology.PlasmidSegregation
