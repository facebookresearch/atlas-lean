/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.GoldbeterKoshland
public import MathlibExt.Probability.BranchingProcess.LinearBirthDeath
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.EventJumpHold
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Probability.Distributions.Exponential
import MathlibExt.Analysis.ODE.RectangularInvariant

/-!
# Two-compartment branching-process model of a drug sanctuary

Fu, Nowak and Bonhoeffer's model of a tumour in two compartments with different drug
concentrations. A cell has a genotype `i ∈ {0, 1}` (sensitive, resistant) and a location
`j ∈ {0, 1}` (the sanctuary compartment `0` and the drug-exposed compartment `1`, with drug
concentrations `0 ≤ D_0 < D_1`). A cell of type `(i, j)` divides at rate

`b_{ij} = β_j (1 - i s) / (1 + (D_j / (ρ^i IC₅₀))^m)`,

dies at rate `d_{ij} = α_j` and migrates to the other compartment at rate `v`, where `β_j, α_j ≥ 0`
are drug-free division and death rates, `s ∈ [0, 1)` is the cost of resistance, `ρ > 1` the fold
increase of `IC₅₀ > 0` conferred by the resistance mutation and `m > 0` the Hill coefficient. At
each division of a sensitive cell one daughter is resistant with probability `u ∈ [0, 1]`. With
`F_k(X; t)` the generating function at time `t` of the population descended from one type-`k`
cell, the backward equations are

`∂ₜF₀ⱼ = d + b (1 - u) F₀ⱼ² + b u F₀ⱼ F₁ⱼ + v F₀,₁₋ⱼ - (d + b + v) F₀ⱼ`

for `b = b_{0j}`, `d = d_{0j}`, and

`∂ₜF₁ⱼ = d + b F₁ⱼ² + v F₁,₁₋ⱼ - (d + b + v) F₁ⱼ`

for `b = b_{1j}`, `d = d_{1j}` (writing `Fᵢⱼ` for `F_{ij}`), with `F_k(X; 0) = x_k`. Starting
from one sensitive cell in compartment `j`, the conditional probability of no resistance is
`p_s(t) = (G(t) - G(∞)) / (1 - G(∞))` for `G(t) = F_{0j}(1, 1, 0, 0; t)`, and the mean time to
resistance is `T̄_r = ∫_0^∞ p_s(τ) dτ`.

The population process is the continuous-time Markov chain on cell counts built by
`EventJumpHold` from per-type events (death, division into two cells of the same type, division
with a resistant daughter, migration) with rates proportional to the counts.

## Main definitions

* `CellType`, `Params`, `Params.IsValid`: cell types, parameters and their ranges.
* `birthRate`, `deathRate`, `mutationProb`, `mutantType`, `migrantType`: the rates of the model.
* `backwardField`, `IsBackwardSolution`: the backward equations and their solutions on `[0, ∞)`.
* `eventRate`, `successor`, `stepLaw`, `population`: the population process.
* `populationGF`, `generatingFunction`: the generating functions of the population.
* `noResistanceInput`, `conditionalNoResistance`, `meanTimeToResistance`: `X = (1, 1, 0, 0)`,
  `p_s` and `T̄_r`.

## Main results

* `birthRate_nonneg`, `birthRate_of_drug_eq_zero`, `birthRate_sensitive_of_drug_eq_ic50`,
  `birthRate_eq_hill`: for parameters in the ranges of `Params.IsValid`, the division rates are
  nonnegative and equal `β_j (1 - i s) (1 - h)` with `h` the Hill fraction
  `D_j^m / ((ρ^i IC₅₀)^m + D_j^m)`; for `m ≠ 0` and no drug they equal `β_j (1 - i s)`, and for
  `IC₅₀ ≠ 0` a sensitive cell at the concentration `IC₅₀` divides at rate `β_j / 2`.
* `birthRate_div_lt`, `one_sub_mul_birthRate_lt`: for parameters in the ranges of
  `Params.IsValid` with `β_0, β_1 > 0`, the ratio `b_{ij} / β_j` is smaller in the drug-exposed
  compartment; with `β_j > 0` and `D_j > 0`, `(1 - s) b_{0j} < b_{1j}`.
* `backwardField_apply`: the backward equations at the types `(0, 0)`, `(0, 1)`, `(1, 0)` and
  `(1, 1)`.
* `isBackwardSolution_one`: `F ≡ 1` solves the backward equations from `X = 1`.
* `exists_isBackwardSolution`, `IsBackwardSolution.eqOn`, `IsBackwardSolution.mem_Icc`: for
  parameters in the ranges of `Params.IsValid` and `x ∈ [0, 1]⁴` the backward equations have a
  solution from `x`, and every solution from `x` has values in `[0, 1]⁴`; for any parameters, two
  solutions from the same `x` agree on `[0, ∞)`.
* `IsBackwardSolution.sensitive_eq_one`: for `u = 0` and `x_{00} = x_{01} = 1`, every solution
  has `F_{0j} ≡ 1` on `[0, ∞)`.
* `IsBackwardSolution.resistant_eq_extinctionProb`: for parameters in the ranges of
  `Params.IsValid` with `v = 0`, `x ∈ [0, 1]⁴` and `x_{1j} = 0`, every solution has
  `F_{1j}(t)` equal to the extinction probability by time `t` of the linear birth–death process
  with rates `b_{1j}` and `α_j`.
* `populationGF_zero`, `generatingFunction_zero`, `populationGF_one`: for parameters in the
  ranges of `Params.IsValid`, the generating functions satisfy the initial condition and equal `1`
  at `X = 1`.
* `tendsto_conditionalNoResistance`, `conditionalNoResistance_eq_one`: `p_s(t) → 0` when `G`
  has a limit at `∞`, and `p_s(t) = 1` when `G(t) = 1` and `G(∞) ≠ 1`.

`Domains.Biology.CancerGenomics.DrugSanctuaryBackwardEquations` proves that the generating
functions solve the backward equations. The branching property is proved in
`Domains.Biology.CancerGenomics.DrugSanctuaryBranchingPopulationGFEqProd`.

## References

* F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can facilitate
  the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015), e1004142,
  <https://doi.org/10.1371/journal.pcbi.1004142>: Materials and Methods, Eqs. (3), (4), (6) and
  (7), and S1 Text, section "Analysis", Eqs. (2)-(6).
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.DrugSanctuaryBranching

open MeasureTheory Filter Topology Set
open MathlibExt.Probability.Process
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion

/-! ### Cell types, parameters and rates -/

/-- **Cell types of the drug-sanctuary model.** A cell type is a pair `(i, j)` of a genotype
`i ∈ {0, 1}` (`0` sensitive, `1` resistant) and a location `j ∈ {0, 1}` (`0` the sanctuary
compartment, `1` the drug-exposed compartment).

Source: F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
e1004142, Materials and Methods, "Minimal model". -/
abbrev CellType := Fin 2 × Fin 2

/-- **Parameters of the drug-sanctuary model.** Drug-free division rates `β_j` and death rates
`α_j` in compartment `j`, drug concentrations `D_j`, the concentration `IC₅₀`, the fold increase
`ρ` of `IC₅₀` conferred by the resistance mutation, the Hill coefficient `m`, the cost of
resistance `s`, the migration rate `v` and the probability `u` that a division of a sensitive
cell gives a resistant daughter. Their ranges are `Params.IsValid`.

Source: F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
e1004142, Materials and Methods, "Minimal model", Eq. (3) and the text after it. -/
structure Params where
  /-- Drug-free division rate `β_j` of a sensitive cell in compartment `j`. -/
  β : Fin 2 → ℝ
  /-- Death rate `α_j` of a cell in compartment `j`. -/
  α : Fin 2 → ℝ
  /-- Drug concentration `D_j` in compartment `j`. -/
  D : Fin 2 → ℝ
  /-- Drug concentration `IC₅₀` in the Hill factor of a sensitive cell. -/
  ic50 : ℝ
  /-- Fold increase `ρ` of `IC₅₀` conferred by the resistance mutation. -/
  ρ : ℝ
  /-- Hill coefficient `m`. -/
  m : ℝ
  /-- Cost of resistance `s`. -/
  s : ℝ
  /-- Migration rate `v`. -/
  v : ℝ
  /-- Probability `u` that a division of a sensitive cell gives a resistant daughter. -/
  u : ℝ

/-- **Parameter ranges of the drug-sanctuary model.** Nonnegative drug-free division and death
rates `β_j, α_j ≥ 0`, drug concentrations `D_j ≥ 0` with `D_0 < D_1` (compartment `0` is the
sanctuary), `IC₅₀ > 0`, `ρ > 1`, `m > 0`, cost of resistance `0 ≤ s < 1`, migration rate `v ≥ 0`
and mutation probability `0 ≤ u ≤ 1`.

Source: F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
e1004142, Materials and Methods, "Minimal model" (the parameters of Eq. (3) and the text after
it; drugs have better access to compartment `1` than to compartment `0`). -/
structure Params.IsValid (P : Params) : Prop where
  /-- `β_j ≥ 0`. -/
  β_nonneg : ∀ j, 0 ≤ P.β j
  /-- `α_j ≥ 0`. -/
  α_nonneg : ∀ j, 0 ≤ P.α j
  /-- `D_j ≥ 0`. -/
  D_nonneg : ∀ j, 0 ≤ P.D j
  /-- `D_0 < D_1`. -/
  D_lt : P.D 0 < P.D 1
  /-- `IC₅₀ > 0`. -/
  ic50_pos : 0 < P.ic50
  /-- `ρ > 1`. -/
  one_lt_ρ : 1 < P.ρ
  /-- `m > 0`. -/
  m_pos : 0 < P.m
  /-- `s ≥ 0`. -/
  s_nonneg : 0 ≤ P.s
  /-- `s < 1`. -/
  s_lt_one : P.s < 1
  /-- `v ≥ 0`. -/
  v_nonneg : 0 ≤ P.v
  /-- `u ≥ 0`. -/
  u_nonneg : 0 ≤ P.u
  /-- `u ≤ 1`. -/
  u_le_one : P.u ≤ 1

/-- **Division rate of a cell type.** `b_{ij} = β_j (1 - i s) / (1 + (D_j / (ρ^i IC₅₀))^m)`,
with the genotype `i` read as the natural number `0` or `1` and the real power `x ^ m`
(`Real.rpow`).

Source: F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
e1004142, Materials and Methods, "Minimal model", Eq. (3). -/
noncomputable def birthRate (P : Params) (k : CellType) : ℝ :=
  P.β k.2 * (1 - (k.1.val : ℝ) * P.s) / (1 + (P.D k.2 / (P.ρ ^ k.1.val * P.ic50)) ^ P.m)

/-- **Death rate of a cell type.** `d_{ij} = α_j`, the drug-free death rate of compartment `j`,
for both genotypes and independently of the drug concentration.

Source: F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
e1004142, Materials and Methods, "Minimal model" (text after Eq. (3)). -/
def deathRate (P : Params) (k : CellType) : ℝ := P.α k.2

/-- **Mutation probability at a division.** `u` for a sensitive cell (genotype `0`) and `0` for
a resistant cell (genotype `1`).

Source: F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
e1004142, Materials and Methods, "Minimal model" (one daughter mutates with probability `u`)
and Eq. (4). -/
def mutationProb (P : Params) (k : CellType) : ℝ := if k.1 = 0 then P.u else 0

/-- **Type of the resistant daughter.** `(1, j)` for a mother cell in compartment `j`.

Source: F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
e1004142, Materials and Methods, Eq. (4) (the term `b_{0j} u F_{0j} F_{1j}`). -/
def mutantType (k : CellType) : CellType := (1, k.2)

/-- **Type after a migration.** `(i, 1 - j)` for a cell of type `(i, j)` (`Fin.rev` on the
location).

Source: F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
e1004142, Materials and Methods, "Minimal model" (migration between the two compartments at
rate `v`) and Eq. (4). -/
def migrantType (k : CellType) : CellType := (k.1, k.2.rev)

/-! ### The backward equations -/

/-- **Right-hand side of the backward equations.** For a vector
`F = (F_{00}, F_{01}, F_{10}, F_{11})` and a type `k = (i, j)` with division rate `b = b_{ij}`,
death rate `d = d_{ij}` and mutation probability `μ = mutationProb P k`, the value

`d + b (1 - μ) F_k² + b μ F_k F_{(1, j)} + v F_{(i, 1 - j)} - (d + b + v) F_k`.

Source: F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
e1004142, Materials and Methods, "Generating function approach", Eq. (4). -/
noncomputable def backwardField (P : Params) (F : CellType → ℝ) (k : CellType) : ℝ :=
  deathRate P k + birthRate P k * (1 - mutationProb P k) * F k ^ 2
    + birthRate P k * mutationProb P k * F k * F (mutantType k) + P.v * F (migrantType k)
    - (deathRate P k + birthRate P k + P.v) * F k

/-- **Solution of the backward equations.** A curve `F`, with `F t k` standing for `F_k(X; t)`,
solves the backward equations from `x = (x_{00}, x_{01}, x_{10}, x_{11})` on `[0, ∞)` if
`F 0 = x`, `F` is continuous on `[0, ∞)` and at every `t ≥ 0` it has right derivative
`backwardField P (F t)` (`HasDerivWithinAt` on `[t, ∞)`).

Source: F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
e1004142, Materials and Methods, Eq. (4) and the initial condition `F_{ij}(X; 0) = x_{ij}`. -/
def IsBackwardSolution (P : Params) (x : CellType → ℝ) (F : ℝ → CellType → ℝ) : Prop :=
  F 0 = x ∧ ContinuousOn F (Ici 0) ∧
    ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt F (backwardField P (F t)) (Ici t) t

/-! ### The population process -/

/-- **Event rates of the population process.** With `n k` cells of each type `k`, the event
`(k, e)` has rate `n k` times a per-cell rate: `d_k` for `e = 0` (death of a type-`k` cell),
`b_k (1 - μ_k)` for `e = 1` (division into two type-`k` cells), `b_k μ_k` for `e = 2` (division
into a type-`k` cell and a resistant cell of the same compartment) and `v` for `e = 3`
(migration of a type-`k` cell), where `μ_k = mutationProb P k`.

Source: F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
e1004142, Materials and Methods, "Minimal model", and S1 Text, section "Analysis", the events
before Eq. (2). -/
noncomputable def eventRate (P : Params) (e : CellType × Fin 4) (n : CellType → ℕ) : ℝ :=
  (n e.1 : ℝ) *
    (if e.2 = 0 then deathRate P e.1
    else if e.2 = 1 then birthRate P e.1 * (1 - mutationProb P e.1)
    else if e.2 = 2 then birthRate P e.1 * mutationProb P e.1
    else P.v)

/-- **Event successors of the population process.** The cell counts after the event `(k, e)`
from `n`, with `δ_k = Pi.single k 1`: `n - δ_k` for a death (`e = 0`), `n + δ_k` for a division
into two type-`k` cells (`e = 1`), `n + δ_{(1, j)}` for a division with a resistant daughter
(`e = 2`, `k = (i, j)`) and `n - δ_k + δ_{(i, 1 - j)}` for a migration (`e = 3`); the
subtraction on `ℕ` is truncated at `0`.

Source: F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
e1004142, S1 Text, section "Analysis", the events before Eq. (2). -/
def successor (e : CellType × Fin 4) (n : CellType → ℕ) : CellType → ℕ :=
  if e.2 = 0 then n - Pi.single e.1 1
  else if e.2 = 1 then n + Pi.single e.1 1
  else if e.2 = 2 then n + Pi.single (mutantType e.1) 1
  else n - Pi.single e.1 1 + Pi.single (migrantType e.1) 1

/-- **Nonnegative division rates.** For parameters in the ranges of `Params.IsValid`, every
division rate `b_{ij}` is nonnegative.

Source: F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
e1004142, Materials and Methods, "Minimal model", Eq. (3). -/
theorem birthRate_nonneg {P : Params} (hP : P.IsValid) (k : CellType) : 0 ≤ birthRate P k := by
  have hi : (k.1.val : ℝ) ≤ 1 := by
    have := k.1.isLt
    exact_mod_cast (by omega : k.1.val ≤ 1)
  have h1 : 0 ≤ 1 - (k.1.val : ℝ) * P.s := by nlinarith [hP.s_nonneg, hP.s_lt_one]
  have hK : 0 < P.ρ ^ k.1.val * P.ic50 :=
    mul_pos (pow_pos (by linarith [hP.one_lt_ρ]) _) hP.ic50_pos
  have h2 : 0 ≤ (P.D k.2 / (P.ρ ^ k.1.val * P.ic50)) ^ P.m :=
    Real.rpow_nonneg (div_nonneg (hP.D_nonneg _) hK.le) _
  exact div_nonneg (mul_nonneg (hP.β_nonneg _) h1) (by linarith)

private lemma mutationProb_nonneg {P : Params} (hP : P.IsValid) (k : CellType) :
    0 ≤ mutationProb P k := by
  unfold mutationProb
  split_ifs
  · exact hP.u_nonneg
  · exact le_rfl

private lemma mutationProb_le_one {P : Params} (hP : P.IsValid) (k : CellType) :
    mutationProb P k ≤ 1 := by
  unfold mutationProb
  split_ifs
  · exact hP.u_le_one
  · exact zero_le_one

/-- **Nonnegative event rates.** For parameters in the ranges of `Params.IsValid`, every event
rate `eventRate P e n` is nonnegative.

Source: F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
e1004142, Materials and Methods, "Minimal model", and S1 Text, section "Analysis". -/
theorem eventRate_nonneg {P : Params} (hP : P.IsValid) (e : CellType × Fin 4)
    (n : CellType → ℕ) : 0 ≤ eventRate P e n := by
  have hb := birthRate_nonneg hP e.1
  have hμ0 := mutationProb_nonneg hP e.1
  have hμ1 := mutationProb_le_one hP e.1
  unfold eventRate
  refine mul_nonneg (Nat.cast_nonneg _) ?_
  split_ifs
  · exact hP.α_nonneg _
  · exact mul_nonneg hb (by linarith)
  · exact mul_nonneg hb hμ0
  · exact hP.v_nonneg

/-- **Law of the randomness driving the population process.** `JumpHold.inputMeasure` of the
jump distributions `EventJumpHold.jumpPMF` for the event rates `eventRate P` and successors
`successor`: the steps are independent, each a random jump map whose coordinates are
independent with these jump distributions together with an independent exponential clock of
rate `1`.

Source: F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
e1004142, Materials and Methods ("Generating function approach": the branching process) and S1
Text, section "Analysis" (the continuous-time multi-type branching process). -/
noncomputable def stepLaw (P : Params) (hP : P.IsValid) :
    Measure (ℕ → ((CellType → ℕ) → CellType → ℕ) × ℝ) :=
  JumpHold.inputMeasure (EventJumpHold.jumpPMF (eventRate P) successor (eventRate_nonneg hP))

/-- **Population process of the drug-sanctuary model.** `population P n₀ ω t` is the vector of
cell counts of the four types at time `t`, started from `n₀` and built from the steps `ω` by
`JumpHold.path` with the holding rate `λ = EventJumpHold.holdRate (eventRate P)` (the total
event rate `∑_e eventRate P e n` when it is nonzero, `1` otherwise): the jump chain starts at
`n₀` and applies the jump map of each step in turn, its `k`-th holding time is the clock of step
`k` divided by `λ` at its `k`-th state, the jump times are the partial sums of the holding times,
and the value at time `t` is `JumpHold.stateAt` after the least number `n` of jumps whose jump
time exceeds `t`, or `n₀` when no jump time exceeds `t` (from the explosion time of the steps
on). At times `t < 0` the value is `n₀`.

Source: F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
e1004142, Materials and Methods ("Generating function approach") and S1 Text, section
"Analysis". -/
noncomputable def population (P : Params) (n₀ : CellType → ℕ)
    (ω : ℕ → ((CellType → ℕ) → CellType → ℕ) × ℝ) (t : ℝ) : CellType → ℕ :=
  JumpHold.path (EventJumpHold.holdRate (eventRate P)) n₀ ω t

/-- **Generating function of the population.** For initial counts `n₀` and dummy variables
`x = (x_{00}, x_{01}, x_{10}, x_{11})`, the expectation `E[∏_k x_k ^ Z_k(t)]` of the counts
`Z(t) = population P n₀ ω t` under `stepLaw P hP`, as a Bochner integral (`0` when the integrand
is not integrable), with `x_k ^ 0 = 1`.

Source: F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
e1004142, S1 Text, section "Analysis", the generating function `F_N` of Eq. (6). -/
noncomputable def populationGF (P : Params) (hP : P.IsValid) (x : CellType → ℝ)
    (n₀ : CellType → ℕ) (t : ℝ) : ℝ :=
  ∫ ω, ∏ k, x k ^ population P n₀ ω t k ∂stepLaw P hP

/-- **Generating function of a lineage.** `F_k(X; t)`: `populationGF P hP x δ_k t` for the
initial counts `δ_k = Pi.single k 1` of one type-`k` cell.

Source: F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
e1004142, Materials and Methods, "Generating function approach" (`F_{ij}(X; t)`). -/
noncomputable def generatingFunction (P : Params) (hP : P.IsValid) (x : CellType → ℝ)
    (k : CellType) (t : ℝ) : ℝ :=
  populationGF P hP x (Pi.single k 1) t

/-! ### Time to resistance -/

/-- **Dummy variables counting resistant cells.** `X = (1, 1, 0, 0)`: `x_{0j} = 1` for the
sensitive and `x_{1j} = 0` for the resistant types.

Source: F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
e1004142, Materials and Methods, "Conditional time to resistance", Eq. (6). -/
def noResistanceInput : CellType → ℝ := fun k => if k.1 = 0 then 1 else 0

/-- **Conditional probability of no resistance.** For a function `G` (the source's
`G(t) = F_{0j}(1, 1, 0, 0; t)`) and `G(∞) = limUnder atTop G`, the value
`p_s(t) = (G(t) - G(∞)) / (1 - G(∞))`. In Lean `limUnder atTop G` is an unspecified value when `G`
has no limit at `∞`, and `p_s(t) = 0` when `G(∞) = 1` (division by zero).

Source: F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
e1004142, Materials and Methods, "Conditional time to resistance", Eq. (6). -/
noncomputable def conditionalNoResistance (G : ℝ → ℝ) (t : ℝ) : ℝ :=
  (G t - limUnder atTop G) / (1 - limUnder atTop G)

/-- **Mean time to resistance.** `T̄_r = ∫_0^∞ p_s(τ) dτ` for `p_s = conditionalNoResistance G`,
the Bochner integral over `(0, ∞)` (`0` when `p_s` is not integrable there).

Source: F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
e1004142, Materials and Methods, "Conditional time to resistance", Eq. (7). -/
noncomputable def meanTimeToResistance (G : ℝ → ℝ) : ℝ :=
  ∫ τ in Ioi 0, conditionalNoResistance G τ

/-! ### Division rates -/

/-- **Division rates without drug.** If `m ≠ 0` and the drug concentration `D_j` of compartment
`j` is `0`, the division rate of a type-`(i, j)` cell is the drug-free rate `β_j (1 - i s)`.

Source: F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
e1004142, Materials and Methods, "Minimal model", Eq. (3). -/
theorem birthRate_of_drug_eq_zero {P : Params} (hm : P.m ≠ 0) {k : CellType}
    (hD : P.D k.2 = 0) : birthRate P k = P.β k.2 * (1 - (k.1.val : ℝ) * P.s) := by
  simp [birthRate, hD, Real.zero_rpow hm]

/-- **Half-maximal inhibition at `IC₅₀`.** If `IC₅₀ ≠ 0` and the drug concentration `D_j` of
compartment `j` equals `IC₅₀`, a sensitive cell in compartment `j` divides at rate `β_j / 2`.

Source: F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
e1004142, Materials and Methods, "Minimal model", Eq. (3) and the text after it. -/
theorem birthRate_sensitive_of_drug_eq_ic50 {P : Params} (hic : P.ic50 ≠ 0) {j : Fin 2}
    (hD : P.D j = P.ic50) : birthRate P (0, j) = P.β j / 2 := by
  simp only [birthRate, hD, Fin.val_zero, Nat.cast_zero, zero_mul, sub_zero, mul_one, pow_zero,
    one_mul, div_self hic, Real.one_rpow]
  norm_num

/-- **Division rates through the Hill fraction.** For parameters in the ranges of
`Params.IsValid`, the division rate of a type-`(i, j)` cell is `β_j (1 - i s) (1 - h)` for the
Hill fraction `h = D_j^m / ((ρ^i IC₅₀)^m + D_j^m)` (`GoldbeterKoshland.hill`).

Source: F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
e1004142, Materials and Methods, "Minimal model", Eq. (3) (a Hill function for the drug
response). -/
theorem birthRate_eq_hill {P : Params} (hP : P.IsValid) (k : CellType) :
    birthRate P k = P.β k.2 * (1 - (k.1.val : ℝ) * P.s) *
      (1 - MathlibExt.Biology.Dynamics.GoldbeterKoshland.hill P.m (P.ρ ^ k.1.val * P.ic50)
        (P.D k.2)) := by
  have hK : 0 < P.ρ ^ k.1.val * P.ic50 :=
    mul_pos (pow_pos (by linarith [hP.one_lt_ρ]) _) hP.ic50_pos
  have hD := hP.D_nonneg k.2
  have hKm : 0 < (P.ρ ^ k.1.val * P.ic50) ^ P.m := Real.rpow_pos_of_pos hK _
  have hDm : 0 ≤ P.D k.2 ^ P.m := Real.rpow_nonneg hD _
  unfold birthRate MathlibExt.Biology.Dynamics.GoldbeterKoshland.hill
  rw [Real.div_rpow hD hK.le]
  have h1 : (P.ρ ^ k.1.val * P.ic50) ^ P.m + P.D k.2 ^ P.m ≠ 0 := by linarith
  field_simp
  ring

/-- **Lower relative division rate under more drug.** For parameters in the ranges of
`Params.IsValid` with `β_0 > 0` and `β_1 > 0`, the ratio `b_{ij} / β_j` of a genotype `i` is
smaller in the drug-exposed compartment `1` than in the sanctuary `0`.

Source: F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
e1004142, Materials and Methods, "Minimal model", Eq. (3). -/
theorem birthRate_div_lt {P : Params} (hP : P.IsValid) (hβ : ∀ j, 0 < P.β j) (i : Fin 2) :
    birthRate P (i, 1) / P.β 1 < birthRate P (i, 0) / P.β 0 := by
  have hi : (i.val : ℝ) ≤ 1 := by
    have := i.isLt
    exact_mod_cast (by omega : i.val ≤ 1)
  have hc : 0 < 1 - (i.val : ℝ) * P.s := by nlinarith [hP.s_nonneg, hP.s_lt_one]
  have hK : 0 < P.ρ ^ i.val * P.ic50 :=
    mul_pos (pow_pos (by linarith [hP.one_lt_ρ]) _) hP.ic50_pos
  have h0 : 0 ≤ (P.D 0 / (P.ρ ^ i.val * P.ic50)) ^ P.m :=
    Real.rpow_nonneg (div_nonneg (hP.D_nonneg 0) hK.le) _
  have hlt : (P.D 0 / (P.ρ ^ i.val * P.ic50)) ^ P.m < (P.D 1 / (P.ρ ^ i.val * P.ic50)) ^ P.m :=
    Real.rpow_lt_rpow (div_nonneg (hP.D_nonneg 0) hK.le) (div_lt_div_of_pos_right hP.D_lt hK)
      hP.m_pos
  have e : ∀ j, birthRate P (i, j) / P.β j =
      (1 - (i.val : ℝ) * P.s) / (1 + (P.D j / (P.ρ ^ i.val * P.ic50)) ^ P.m) := by
    intro j
    simp only [birthRate]
    rw [mul_div_assoc, mul_div_cancel_left₀ _ (hβ j).ne']
  rw [e 1, e 0]
  exact div_lt_div_of_pos_left hc (by linarith) (by linarith)

/-- **Resistance raises the division rate under drug.** For parameters in the ranges of
`Params.IsValid`, a compartment `j` with `β_j > 0` and drug concentration `D_j > 0` has
`(1 - s) b_{0j} < b_{1j}`: the division rate of a resistant cell exceeds `1 - s` times that of a
sensitive cell in the same compartment.

Source: F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
e1004142, Materials and Methods, "Minimal model", Eq. (3). -/
theorem one_sub_mul_birthRate_lt {P : Params} (hP : P.IsValid) {j : Fin 2} (hβ : 0 < P.β j)
    (hD : 0 < P.D j) : (1 - P.s) * birthRate P (0, j) < birthRate P (1, j) := by
  have hs : 0 < 1 - P.s := by linarith [hP.s_lt_one]
  have hic := hP.ic50_pos
  have hρ := hP.one_lt_ρ
  have hρic : P.ic50 < P.ρ * P.ic50 := by nlinarith
  have hlt : (P.D j / (P.ρ * P.ic50)) ^ P.m < (P.D j / P.ic50) ^ P.m :=
    Real.rpow_lt_rpow (div_nonneg hD.le (by positivity)) (div_lt_div_of_pos_left hD hic hρic)
      hP.m_pos
  have h0 : 0 ≤ (P.D j / (P.ρ * P.ic50)) ^ P.m :=
    Real.rpow_nonneg (div_nonneg hD.le (by positivity)) _
  simp only [birthRate, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_mul,
    sub_zero, mul_one, one_mul, pow_zero, pow_one]
  rw [mul_div_assoc', div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_pos hβ hs]

/-! ### Solutions of the backward equations -/

private lemma migrantType_zero_zero : migrantType (0, 0) = (0, 1) := rfl
private lemma migrantType_zero_one : migrantType (0, 1) = (0, 0) := rfl
private lemma migrantType_one_zero : migrantType (1, 0) = (1, 1) := rfl
private lemma migrantType_one_one : migrantType (1, 1) = (1, 0) := rfl

/-- **The four backward equations.** For any parameters and any vector `F`, the right-hand side
of the backward equations at the four types is

* `d₀₀ + b₀₀ (1 - u) F₀₀² + b₀₀ u F₀₀ F₁₀ + v F₀₁ - (d₀₀ + b₀₀ + v) F₀₀` at `(0, 0)`,
* `d₀₁ + b₀₁ (1 - u) F₀₁² + b₀₁ u F₀₁ F₁₁ + v F₀₀ - (d₀₁ + b₀₁ + v) F₀₁` at `(0, 1)`,
* `d₁₀ + b₁₀ F₁₀² + v F₁₁ - (d₁₀ + b₁₀ + v) F₁₀` at `(1, 0)`,
* `d₁₁ + b₁₁ F₁₁² + v F₁₀ - (d₁₁ + b₁₁ + v) F₁₁` at `(1, 1)`,

where `F_{ij}` is written `Fᵢⱼ`, `b_{ij}` is `bᵢⱼ` and `d_{ij}` is `dᵢⱼ`.

Source: F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
e1004142, Materials and Methods, "Generating function approach", Eq. (4). -/
theorem backwardField_apply (P : Params) (F : CellType → ℝ) :
    backwardField P F (0, 0) = deathRate P (0, 0) + birthRate P (0, 0) * (1 - P.u) * F (0, 0) ^ 2
        + birthRate P (0, 0) * P.u * F (0, 0) * F (1, 0) + P.v * F (0, 1)
        - (deathRate P (0, 0) + birthRate P (0, 0) + P.v) * F (0, 0) ∧
      backwardField P F (0, 1) = deathRate P (0, 1)
        + birthRate P (0, 1) * (1 - P.u) * F (0, 1) ^ 2
        + birthRate P (0, 1) * P.u * F (0, 1) * F (1, 1) + P.v * F (0, 0)
        - (deathRate P (0, 1) + birthRate P (0, 1) + P.v) * F (0, 1) ∧
      backwardField P F (1, 0) = deathRate P (1, 0) + birthRate P (1, 0) * F (1, 0) ^ 2
        + P.v * F (1, 1) - (deathRate P (1, 0) + birthRate P (1, 0) + P.v) * F (1, 0) ∧
      backwardField P F (1, 1) = deathRate P (1, 1) + birthRate P (1, 1) * F (1, 1) ^ 2
        + P.v * F (1, 0) - (deathRate P (1, 1) + birthRate P (1, 1) + P.v) * F (1, 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [backwardField, mutationProb, mutantType, migrantType_zero_zero,
      migrantType_zero_one, migrantType_one_zero, migrantType_one_one] <;>
    norm_num

/-- **Backward field vanishes at `X = 1`.** For any parameters, the right-hand side of the
backward equations vanishes at `F = (1, 1, 1, 1)`.

Source: F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
e1004142, Materials and Methods, Eq. (4). -/
theorem backwardField_one (P : Params) : backwardField P 1 = 0 := by
  funext k
  simp only [backwardField, Pi.one_apply, Pi.zero_apply]
  ring

/-- **Constant solution at `X = 1`.** For any parameters, the constant curve `F ≡ (1, 1, 1, 1)`
solves the backward equations from `x = (1, 1, 1, 1)`.

Source: F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
e1004142, Materials and Methods, Eq. (4) with `F_{ij}(X; 0) = x_{ij}`. -/
theorem isBackwardSolution_one (P : Params) : IsBackwardSolution P 1 (fun _ => 1) := by
  refine ⟨rfl, continuousOn_const, fun t _ => ?_⟩
  rw [backwardField_one]
  exact hasDerivWithinAt_const _ _ _

private lemma contDiff_backwardField (P : Params) : ContDiff ℝ 1 (backwardField P) := by
  rw [contDiff_pi]
  intro k
  have h : ∀ k' : CellType, ContDiff ℝ 1 (fun F : CellType → ℝ => F k') :=
    fun k' => contDiff_apply ℝ (fun _ : CellType => ℝ) k'
  unfold backwardField
  fun_prop

private lemma exists_lipschitzOnWith (P : Params) {s : Set (CellType → ℝ)}
    (hs : Convex ℝ s) (hs' : IsCompact s) : ∃ K, LipschitzOnWith K (backwardField P) s :=
  (contDiff_backwardField P).contDiffOn.exists_lipschitzOnWith one_ne_zero hs hs'

private lemma backwardField_inward {P : Params} (hP : P.IsValid) :
    ∀ y ∈ Icc (0 : CellType → ℝ) 1, ∀ k,
      (y k = (0 : CellType → ℝ) k → 0 ≤ backwardField P y k) ∧
      (y k = (1 : CellType → ℝ) k → backwardField P y k ≤ 0) := by
  intro y hy k
  have h0 : ∀ k', 0 ≤ y k' := fun k' => hy.1 k'
  have h1 : ∀ k', y k' ≤ 1 := fun k' => hy.2 k'
  have hb := birthRate_nonneg hP k
  have hd : 0 ≤ deathRate P k := hP.α_nonneg k.2
  have hμ0 := mutationProb_nonneg hP k
  have hv := hP.v_nonneg
  constructor
  · intro hk
    simp only [Pi.zero_apply] at hk
    unfold backwardField
    rw [hk]
    nlinarith [mul_nonneg hv (h0 (migrantType k))]
  · intro hk
    simp only [Pi.one_apply] at hk
    unfold backwardField
    rw [hk]
    nlinarith [mul_nonneg (mul_nonneg hb hμ0) (sub_nonneg.2 (h1 (mutantType k))),
      mul_nonneg hv (sub_nonneg.2 (h1 (migrantType k)))]

/-- **Existence of solutions of the backward equations.** For parameters in the ranges of
`Params.IsValid` and `x ∈ [0, 1]⁴`, the backward equations have a solution from `x` on `[0, ∞)`
with values in `[0, 1]⁴`.

Source: F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
e1004142, Materials and Methods, Eq. (4) with `F_{ij}(X; 0) = x_{ij}`. -/
theorem exists_isBackwardSolution {P : Params} (hP : P.IsValid) {x : CellType → ℝ}
    (hx : x ∈ Icc 0 1) :
    ∃ F : ℝ → CellType → ℝ, IsBackwardSolution P x F ∧ ∀ t ∈ Ici (0 : ℝ), F t ∈ Icc 0 1 := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith P (convex_Icc (0 : CellType → ℝ) 1) isCompact_Icc
  obtain ⟨F, hF0, hFI, hFd⟩ := MathlibExt.Analysis.ODE.exists_forward_solution_in_Icc
    zero_le_one hK (backwardField_inward hP) 0 hx
  exact ⟨F, ⟨hF0, fun t ht => (hFd t ht).continuousAt.continuousWithinAt,
    fun t ht => (hFd t ht).hasDerivWithinAt⟩, hFI⟩

/-- **Uniqueness of solutions of the backward equations.** For any parameters, two solutions
of the backward equations from the same `x` agree at every `t ≥ 0`.

Source: F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
e1004142, Materials and Methods, Eq. (4) with `F_{ij}(X; 0) = x_{ij}`. -/
theorem IsBackwardSolution.eqOn {P : Params} {x : CellType → ℝ} {F G : ℝ → CellType → ℝ}
    (hF : IsBackwardSolution P x F) (hG : IsBackwardSolution P x G) : EqOn F G (Ici 0) := by
  intro T hT
  have hsub : Icc 0 T ⊆ Ici (0 : ℝ) := Icc_subset_Ici_self
  obtain ⟨CF, hCF⟩ := isCompact_Icc.exists_bound_of_continuousOn (hF.2.1.mono hsub)
  obtain ⟨CG, hCG⟩ := isCompact_Icc.exists_bound_of_continuousOn (hG.2.1.mono hsub)
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith P (convex_closedBall (0 : CellType → ℝ) (max CF CG))
    (isCompact_closedBall 0 (max CF CG))
  have key := ODE_solution_unique_of_mem_Icc_right (v := fun _ => backwardField P)
    (s := fun _ => Metric.closedBall 0 (max CF CG)) (fun _ _ => hK) (hF.2.1.mono hsub)
    (fun t ht => hF.2.2 t ht.1)
    (fun t ht => mem_closedBall_zero_iff.2 ((hCF t (Ico_subset_Icc_self ht)).trans
      (le_max_left _ _)))
    (hG.2.1.mono hsub) (fun t ht => hG.2.2 t ht.1)
    (fun t ht => mem_closedBall_zero_iff.2 ((hCG t (Ico_subset_Icc_self ht)).trans
      (le_max_right _ _)))
    (hF.1.trans hG.1.symm)
  exact key ⟨hT, le_rfl⟩

/-- **Solutions of the backward equations stay in `[0, 1]⁴`.** For parameters in the ranges of
`Params.IsValid` and `x ∈ [0, 1]⁴`, every solution of the backward equations from `x` has values
in `[0, 1]⁴` at every `t ≥ 0`.

Source: F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
e1004142, Materials and Methods, Eq. (4) with `F_{ij}(X; 0) = x_{ij}`. -/
theorem IsBackwardSolution.mem_Icc {P : Params} (hP : P.IsValid) {x : CellType → ℝ}
    (hx : x ∈ Icc 0 1) {F : ℝ → CellType → ℝ} (hF : IsBackwardSolution P x F) {t : ℝ}
    (ht : 0 ≤ t) : F t ∈ Icc 0 1 := by
  obtain ⟨G, hG, hGI⟩ := exists_isBackwardSolution hP hx
  rw [hF.eqOn hG ht]
  exact hGI t ht

/-- **No resistance without mutation.** For parameters with mutation probability `u = 0` and
dummy variables with `x_{00} = x_{01} = 1`, every solution `F` of the backward equations from
`x` has `F_{0j}(t) = 1` for both compartments `j` and every `t ≥ 0`.

Source: F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
e1004142, Materials and Methods, Eq. (4) with `F_{ij}(X; 0) = x_{ij}`. -/
theorem IsBackwardSolution.sensitive_eq_one {P : Params} (hu : P.u = 0) {x : CellType → ℝ}
    {F : ℝ → CellType → ℝ} (hF : IsBackwardSolution P x F) (hx : ∀ j, x (0, j) = 1) {t : ℝ}
    (ht : 0 ≤ t) (j : Fin 2) : F t (0, j) = 1 := by
  set H : ℝ → CellType → ℝ := fun s k => if k.1 = 0 then 1 else F s k with hH
  have hHsol : IsBackwardSolution P x H := by
    refine ⟨?_, ?_, ?_⟩
    · funext k
      obtain ⟨i, j'⟩ := k
      fin_cases i
      · simp [hH, hx j']
      · simp [hH, hF.1]
    · refine continuousOn_pi.2 fun k => ?_
      obtain ⟨i, j'⟩ := k
      fin_cases i
      · simpa [hH] using continuousOn_const
      · simpa [hH] using (continuousOn_pi.1 hF.2.1) (1, j')
    · intro s hs
      refine hasDerivWithinAt_pi.2 fun k => ?_
      obtain ⟨i, j'⟩ := k
      fin_cases i
      · have h0 : backwardField P (H s) (0, j') = 0 := by
          simp only [backwardField, mutationProb, mutantType, migrantType, hH, hu]
          simp
        simp only [hH] at h0 ⊢
        simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, h0]
        exact hasDerivWithinAt_const _ _ _
      · have hk := (hasDerivWithinAt_pi.1 (hF.2.2 s hs)) (1, j')
        have h1 : backwardField P (H s) (1, j') = backwardField P (F s) (1, j') := by
          simp [backwardField, mutationProb, mutantType, migrantType, hH]
        simp only [hH] at h1 ⊢
        simpa [h1] using hk
  have := congrFun (hF.eqOn hHsol ht) (0, j)
  simpa [hH] using this

/-- **Resistant lineages without migration.** For parameters in the ranges of `Params.IsValid`
with migration rate `v = 0`, dummy variables `x ∈ [0, 1]⁴` with `x_{1j} = 0`, and a solution
`F` of the backward equations from `x`, `F_{1j}(t)` is the extinction probability by time
`t ≥ 0` of the linear birth–death process with birth rate `b_{1j}` and death rate `α_j`
(`LinearBirthDeath.extinctionProb`).

Source: F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
e1004142, Materials and Methods, "Generating function approach", Eq. (4) (the equations of
`F_{10}` and `F_{11}` at `v = 0`). -/
theorem IsBackwardSolution.resistant_eq_extinctionProb {P : Params} (hP : P.IsValid)
    (hv : P.v = 0) {x : CellType → ℝ} (hx : x ∈ Icc 0 1) {F : ℝ → CellType → ℝ}
    (hF : IsBackwardSolution P x F) {j : Fin 2} (hxj : x (1, j) = 0) {t : ℝ} (ht : 0 ≤ t) :
    F t (1, j) =
      MathlibExt.Probability.LinearBirthDeath.extinctionProb (birthRate P (1, j)) (P.α j) t := by
  refine MathlibExt.Probability.LinearBirthDeath.eq_extinctionProb_of_hasDerivWithinAt
    (birthRate_nonneg hP _) (hP.α_nonneg j) ((continuousOn_pi.1 hF.2.1) (1, j)) ?_ ?_ ?_ ht
  · intro s hs
    have hk := (hasDerivWithinAt_pi.1 (hF.2.2 s hs)) (1, j)
    convert hk using 1
    simp [backwardField, mutationProb, deathRate, hv]
    ring
  · intro s hs
    exact ⟨(hF.mem_Icc hP hx hs).1 (1, j), (hF.mem_Icc hP hx hs).2 (1, j)⟩
  · rw [hF.1]
    exact hxj

/-! ### Generating functions of the population process -/

private lemma stateAt_zero_time {S : Type*} {q : S → ℝ} (hq : ∀ y, 0 < q y) (x : S)
    {ω : ℕ → (S → S) × ℝ} (hω : 0 < (ω 0).2) (n : ℕ) : JumpHold.stateAt q n x 0 ω = x := by
  cases n with
  | zero => rfl
  | succ n => simp only [JumpHold.stateAt, div_pos hω (hq x), ↓reduceIte]

private lemma path_zero_time {S : Type*} {q : S → ℝ} (hq : ∀ y, 0 < q y) (x : S)
    {ω : ℕ → (S → S) × ℝ} (hω : 0 < (ω 0).2) : JumpHold.path q x ω 0 = x := by
  unfold JumpHold.path
  split_ifs
  · exact stateAt_zero_time hq x hω _
  · rfl

private lemma ae_expMeasure_pos : ∀ᵐ y ∂ProbabilityTheory.expMeasure 1, 0 < y := by
  have hm : Measurable (ProbabilityTheory.gammaPDF 1 1) :=
    (ProbabilityTheory.measurable_gammaPDFReal 1 1).ennreal_ofReal
  unfold ProbabilityTheory.expMeasure ProbabilityTheory.gammaMeasure
  rw [ae_withDensity_iff hm]
  filter_upwards [Measure.ae_ne volume 0] with y hy hpdf
  rcases lt_or_gt_of_ne hy with h | h
  · exact absurd (ProbabilityTheory.gammaPDF_of_neg h) hpdf
  · exact h

private lemma ae_clock_pos (P : Params) (hP : P.IsValid) :
    ∀ᵐ ω ∂stepLaw P hP, 0 < (ω 0).2 := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  have hstep : ∀ᵐ z ∂JumpHold.stepMeasure
      (EventJumpHold.jumpPMF (eventRate P) successor (eventRate_nonneg hP)), 0 < z.2 := by
    unfold JumpHold.stepMeasure
    exact QuasiMeasurePreserving.ae measurePreserving_snd.quasiMeasurePreserving
      ae_expMeasure_pos
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ => JumpHold.stepMeasure
    (EventJumpHold.jumpPMF (eventRate P) successor (eventRate_nonneg hP))) 0
  unfold stepLaw JumpHold.inputMeasure
  exact QuasiMeasurePreserving.ae hmp.quasiMeasurePreserving hstep

/-- Almost surely the initial population equals the prescribed count vector. -/
theorem population_zero_ae {P : Params} (hP : P.IsValid) (n₀ : CellType → ℕ) :
    (fun ω ↦ population P n₀ ω 0) =ᵐ[stepLaw P hP] fun _ ↦ n₀ := by
  filter_upwards [ae_clock_pos P hP] with ω hω
  exact path_zero_time (EventJumpHold.holdRate_pos _ (eventRate_nonneg hP)) n₀ hω

/-- **Initial value of the generating function.** For parameters in the ranges of
`Params.IsValid`, initial counts `n₀` and dummy variables `x`, the generating function of the
population at time `0` is `∏_k x_k ^ n₀_k`.

Source: F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
e1004142, S1 Text, section "Analysis", Eq. (6) and the initial condition `F_{ij}(X; 0) = x_{ij}`.
-/
theorem populationGF_zero {P : Params} (hP : P.IsValid) (x : CellType → ℝ)
    (n₀ : CellType → ℕ) : populationGF P hP x n₀ 0 = ∏ k, x k ^ n₀ k := by
  have : IsProbabilityMeasure (stepLaw P hP) := by
    unfold stepLaw
    infer_instance
  have hq : ∀ n, 0 < EventJumpHold.holdRate (eventRate P) n :=
    EventJumpHold.holdRate_pos _ (eventRate_nonneg hP)
  have hae : (fun ω => ∏ k, x k ^ population P n₀ ω 0 k) =ᵐ[stepLaw P hP]
      fun _ => ∏ k, x k ^ n₀ k := by
    filter_upwards [ae_clock_pos P hP] with ω hω
    simp only [population, path_zero_time hq n₀ hω]
  rw [populationGF, integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- **Generating functions of lineages at time `0`.** For parameters in the ranges of
`Params.IsValid`, dummy variables `x` and a type `k`, `F_k(X; 0) = x_k`.

Source: F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
e1004142, Materials and Methods, "Generating function approach" (the initial condition
`F_{ij}(X; 0) = x_{ij}`). -/
theorem generatingFunction_zero {P : Params} (hP : P.IsValid) (x : CellType → ℝ)
    (k : CellType) : generatingFunction P hP x k 0 = x k := by
  rw [generatingFunction, populationGF_zero]
  simp [Pi.single_apply, pow_ite]

/-- **Generating function at `X = 1`.** For parameters in the ranges of `Params.IsValid`,
initial counts `n₀` and a time `t`, the generating function of the population at
`X = (1, 1, 1, 1)` is `1`.

Source: F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
e1004142, S1 Text, section "Analysis", Eq. (6). -/
theorem populationGF_one {P : Params} (hP : P.IsValid) (n₀ : CellType → ℕ) (t : ℝ) :
    populationGF P hP 1 n₀ t = 1 := by
  have : IsProbabilityMeasure (stepLaw P hP) := by
    unfold stepLaw
    infer_instance
  simp [populationGF]

/-! ### Conditional probability of no resistance -/

/-- **Conditional probability of no resistance at a time without resistance.** If a function
`G` has `G(t) = 1` and its limit value `G(∞) = limUnder atTop G` is not `1`, then `p_s(t) = 1`.

Source: F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
e1004142, Materials and Methods, "Conditional time to resistance", Eq. (6). -/
theorem conditionalNoResistance_eq_one {G : ℝ → ℝ} {t : ℝ} (hG : G t = 1)
    (hL : limUnder atTop G ≠ 1) : conditionalNoResistance G t = 1 := by
  rw [conditionalNoResistance, hG]
  exact div_self (sub_ne_zero.2 (Ne.symm hL))

/-- **Conditional probability of no resistance tends to `0`.** If a function `G` tends to a
limit `L` at `∞`, then `p_s(t) → 0` as `t → ∞` (for `L = 1` every `p_s(t)` is `0`).

Source: F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can
facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015),
e1004142, Materials and Methods, "Conditional time to resistance", Eq. (6). -/
theorem tendsto_conditionalNoResistance {G : ℝ → ℝ} {L : ℝ} (hG : Tendsto G atTop (𝓝 L)) :
    Tendsto (conditionalNoResistance G) atTop (𝓝 0) := by
  have hlim : limUnder atTop G = L := hG.limUnder_eq
  unfold conditionalNoResistance
  rw [hlim]
  simpa using (hG.sub_const L).div_const (1 - L)

end Domains.Biology.CancerGenomics.DrugSanctuaryBranching
