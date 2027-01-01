/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Beta
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Thompson sampling for metapopulation vaccine allocation

The metapopulation model, allocation problem and history-conditioned laws are defined by:

* `WantedExt.Biology.ThompsonSamplingVaccineAllocationWanted.Parameters`.
* `WantedExt.Biology.ThompsonSamplingVaccineAllocationWanted.flowRate`.
* `WantedExt.Biology.ThompsonSamplingVaccineAllocationWanted.mobilityRatio`.
* `WantedExt.Biology.ThompsonSamplingVaccineAllocationWanted.Admissible`.
* `WantedExt.Biology.ThompsonSamplingVaccineAllocationWanted.State`.
* `WantedExt.Biology.ThompsonSamplingVaccineAllocationWanted.deaths`.
* `WantedExt.Biology.ThompsonSamplingVaccineAllocationWanted.ValidState`.
* `WantedExt.Biology.ThompsonSamplingVaccineAllocationWanted.exchange`.
* `WantedExt.Biology.ThompsonSamplingVaccineAllocationWanted.sirdStep`.
* `WantedExt.Biology.ThompsonSamplingVaccineAllocationWanted.vaccinated`.
* `WantedExt.Biology.ThompsonSamplingVaccineAllocationWanted.susceptibleCount`.
* `WantedExt.Biology.ThompsonSamplingVaccineAllocationWanted.loss`.
* `WantedExt.Biology.ThompsonSamplingVaccineAllocationWanted.Feasible`.
* `WantedExt.Biology.ThompsonSamplingVaccineAllocationWanted.objective`.
* `WantedExt.Biology.ThompsonSamplingVaccineAllocationWanted.ratioOrder`.
* `WantedExt.Biology.ThompsonSamplingVaccineAllocationWanted.fill`.
* `WantedExt.Biology.ThompsonSamplingVaccineAllocationWanted.allocation`.
* `WantedExt.Biology.ThompsonSamplingVaccineAllocationWanted.Round`.
* `WantedExt.Biology.ThompsonSamplingVaccineAllocationWanted.History`.
* `WantedExt.Biology.ThompsonSamplingVaccineAllocationWanted.turnover`.
* `WantedExt.Biology.ThompsonSamplingVaccineAllocationWanted.rollingCap`.
* `WantedExt.Biology.ThompsonSamplingVaccineAllocationWanted.ValidHistory`.
* `WantedExt.Biology.ThompsonSamplingVaccineAllocationWanted.successes`.
* `WantedExt.Biology.ThompsonSamplingVaccineAllocationWanted.failures`.
* `WantedExt.Biology.ThompsonSamplingVaccineAllocationWanted.beliefLaw`.
* `WantedExt.Biology.ThompsonSamplingVaccineAllocationWanted.observationLaw`.
* `WantedExt.Biology.ThompsonSamplingVaccineAllocationWanted.roundLaw`.

## Main results

* `WantedExt.Biology.ThompsonSamplingVaccineAllocationWanted.exists_thompsonSampling_allocation`:
  affine expectation, optimal greedy allocation and a history-conditioned Markov policy.

## References

D. Rey, A. W. Hammad and M. Saberi, "Vaccine allocation policy optimization and budget
sharing mechanism using Thompson sampling", arXiv:2109.10004 (2021), §§3.2 and 4,
https://doi.org/10.48550/arXiv.2109.10004; published as "Vaccine allocation policy optimization
and budget sharing mechanism using reinforcement learning", Omega 115 (2023), 102783,
https://doi.org/10.1016/j.omega.2022.102783.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace WantedExt.Biology.ThompsonSamplingVaccineAllocationWanted

/-- The model's parameters for `n` regions: populations `P_i`, mobility neighbors `N_i`, flows
`f_ij`, transmission rates `β_i`, removal rates `γ_i`, mortality fractions `λ_i` and vaccination
costs `C_i`. -/
structure Parameters (n : ℕ) where
  /-- Population, measured in people. -/
  population : Fin n → ℝ
  /-- Mobility neighbors. -/
  neighbors : Fin n → Finset (Fin n)
  /-- People moving from the first region to the second per period. -/
  flow : Fin n → Fin n → ℝ
  /-- Transmission rate per period. -/
  beta : Fin n → ℝ
  /-- Removal rate per period. -/
  gamma : Fin n → ℝ
  /-- Fraction of removals that die. -/
  mortality : Fin n → ℝ
  /-- Cost of allocating vaccination fraction one. -/
  cost : Fin n → ℝ

/-- The outflow-normalized mobility rate `p_ij = f_ij / ∑_r f_ir` from region `i` to region `j`,
with `x / 0 = 0` when region `i` has no outflow. -/
noncomputable def flowRate {n : ℕ} (q : Parameters n) (i j : Fin n) : ℝ :=
  q.flow i j / ∑ r, q.flow i r

/-- Total mobility divided by total population. -/
noncomputable def mobilityRatio {n : ℕ} (q : Parameters n) : ℝ :=
  (∑ i, ∑ j, q.flow i j) / ∑ i, q.population i

/-- Admissible parameters, with population `P_i`, cost `C_i`, flows `f_ij`, neighbours `N_i`, rates
`β_i`, `γ_i` and mortality `λ_i`: `0 < n`; for every region `i`, `0 < P_i`, `0 < C_i`, positive
outflow `0 < ∑_j f_ij` and inflow `0 < ∑_j f_ji` (the inflow makes the turnover time finite),
`0 ≤ β_i`, `0 ≤ γ_i` and `λ_i ∈ [0, 1]`; every flow `f_ij ≥ 0`, with `f_ij = 0` for `j ∉ N_i`;
balanced flows `p_ij P_i = p_ji P_j`, where `p` is `flowRate`; and proportional outflow
`∑_j f_ij = ρ P_i`, where `ρ` is `mobilityRatio`. -/
def Admissible {n : ℕ} (q : Parameters n) : Prop :=
  0 < n ∧
  (∀ i, 0 < q.population i ∧ 0 < q.cost i ∧ 0 < ∑ j, q.flow i j ∧
    0 < ∑ j, q.flow j i ∧ 0 ≤ q.beta i ∧ 0 ≤ q.gamma i ∧
    q.mortality i ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ i j, 0 ≤ q.flow i j ∧ (j ∉ q.neighbors i → q.flow i j = 0)) ∧
  (∀ i j, flowRate q i j * q.population i = flowRate q j i * q.population j) ∧
  (∀ i, ∑ j, q.flow i j = mobilityRatio q * q.population i)

/-- Susceptible, infected, and recovered fractions; deaths are the residual fraction. -/
abbrev State (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)

/-- The residual death fraction `D_i = 1 - S_i - I_i - R_i`. -/
def deaths {n : ℕ} (z : State n) (i : Fin n) : ℝ :=
  1 - z.1 i - z.2.1 i - z.2.2 i

/-- A physical compartment state: in every region, `S_i ≥ 0`, `I_i ≥ 0`, `R_i ≥ 0` and the residual
death fraction `1 - S_i - I_i - R_i ≥ 0`. -/
def ValidState {n : ℕ} (z : State n) : Prop :=
  ∀ i, 0 ≤ z.1 i ∧ 0 ≤ z.2.1 i ∧ 0 ≤ z.2.2 i ∧ 0 ≤ deaths z i

/-- Mobility exchange of a compartment fraction `u` at region `i`: `ρ ∑_{j ∈ N_i} p_ij (u_j - u_i)`,
where `ρ` is `mobilityRatio`, `p` is `flowRate` and `N_i` the neighbours of `i`. -/
noncomputable def exchange {n : ℕ} (q : Parameters n) (u : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  mobilityRatio q * ∑ j ∈ q.neighbors i, flowRate q i j * (u j - u i)

/-- One discrete-time SIRD step with mobility exchange `E` (`exchange`):
`S_i' = S_i - β_i S_i I_i + E_i(S)`, `I_i' = I_i + β_i S_i I_i - γ_i I_i + E_i(I)` and
`R_i' = R_i + (1 - λ_i) γ_i I_i + E_i(R)`, where `λ_i` is the mortality of region `i`. -/
noncomputable def sirdStep {n : ℕ} (q : Parameters n) (z : State n) : State n :=
  (fun i => z.1 i - q.beta i * z.1 i * z.2.1 i + exchange q z.1 i,
   fun i => z.2.1 i + q.beta i * z.1 i * z.2.1 i - q.gamma i * z.2.1 i +
     exchange q z.2.1 i,
   fun i => z.2.2 i + (1 - q.mortality i) * q.gamma i * z.2.1 i +
     exchange q z.2.2 i)

/-- Susceptible fractions after vaccination with efficiencies `η` and allocation `x`:
`S_i (1 - η_i x_i)` for `i ∈ V` and `S_i` otherwise. -/
noncomputable def vaccinated {n : ℕ} (V : Finset (Fin n)) (S η x : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  if i ∈ V then S i * (1 - η i * x i) else S i

/-- The sum over controlled regions of the susceptible fraction after vaccination and one SIRD step:
`∑_{i ∈ V} S_i'`, where `S'` is the susceptible part of `sirdStep` applied to
`(vaccinated V S η x, I, R)`. It is the integrand of the allocation objective of Rey, Hammad and
Saberi (arXiv:2109.10004, Eq. (7)), with the random efficiencies replaced by `η`. -/
noncomputable def susceptibleCount {n : ℕ} (q : Parameters n) (V : Finset (Fin n))
    (z : State n) (η x : Fin n → ℝ) : ℝ :=
  ∑ i ∈ V, (sirdStep q (vaccinated V z.1 η x, z.2.1, z.2.2)).1 i

/-- The coefficient of a controlled region `j`'s allocation `x_j` in `susceptibleCount`:
`l_j = -η_j S_j (1 - β_j I_j - ρ ∑_{r ∈ N_j} p_jr + ρ ∑_{i ∈ V, j ∈ N_i} p_ij)`, where `ρ` is
`mobilityRatio` and `p` is `flowRate`. The last sum collects region `j`'s exchange contributions
to every controlled region. -/
noncomputable def loss {n : ℕ} (q : Parameters n) (V : Finset (Fin n))
    (z : State n) (η : Fin n → ℝ) (j : Fin n) : ℝ :=
  -(η j * z.1 j) *
    (1 - q.beta j * z.2.1 j -
      mobilityRatio q * (∑ r ∈ q.neighbors j, flowRate q j r) +
     mobilityRatio q * ∑ i ∈ V,
       if j ∈ q.neighbors i then flowRate q i j else 0)

/-- Feasible allocations: `0 ≤ x_i ≤ cap_i` for `i ∈ V`, `x_i = 0` for `i ∉ V`, and
`∑_{i ∈ V} C_i x_i ≤ budget`, where `C_i` is the cost of region `i`. -/
def Feasible {n : ℕ} (q : Parameters n) (V : Finset (Fin n))
    (cap : Fin n → ℝ) (budget : ℝ) (x : Fin n → ℝ) : Prop :=
  (∀ i, i ∈ V → x i ∈ Set.Icc 0 (cap i)) ∧
  (∀ i, i ∉ V → x i = 0) ∧ (∑ i ∈ V, q.cost i * x i) ≤ budget

/-- The linear objective `∑_{i ∈ V} l_i x_i`. -/
noncomputable def objective {n : ℕ} (V : Finset (Fin n)) (l x : Fin n → ℝ) : ℝ :=
  ∑ i ∈ V, l i * x i

/-- Controlled nodes in increasing loss-to-cost order. -/
noncomputable def ratioOrder {n : ℕ} (q : Parameters n) (V : Finset (Fin n))
    (l : Fin n → ℝ) : List (Fin n) :=
  V.toList.mergeSort (fun i j => decide (l i / q.cost i ≤ l j / q.cost j))

/-- Greedy filling of a list of regions with budget `B`, losses `l`, caps `cap` and costs `C_i` (the
cost of region `i`): the empty list allocates zero everywhere; for a list `i :: rest`, region `i`
gets `a = min(max(0, cap_i), max(0, B) / C_i)` if `l_i < 0` and `a = 0` otherwise, and the other
values are those of filling `rest` with the remaining budget `B - C_i a`. For positive costs `C_i`,
the clamps keep `a` nonnegative when a cap or the budget is negative; division uses `x / 0 = 0`. -/
noncomputable def fill {n : ℕ} (q : Parameters n) (l cap : Fin n → ℝ) :
    List (Fin n) → ℝ → (Fin n → ℝ)
  | [], _ => fun _ => 0
  | i :: rest, budget =>
    let amount := if l i < 0 then min (max 0 (cap i)) (max 0 budget / q.cost i) else 0
    Function.update (fill q l cap rest (budget - q.cost i * amount)) i amount

/-- The greedy fractional-knapsack allocation for sampled efficiencies `η`: with losses
`l = loss q V z η` and `C_i` the cost of region `i`, `fill` goes through the controlled regions in
increasing order of `l_i / C_i` (`ratioOrder`) with the caps `cap` and the budget, so a region with
`l_i < 0` gets `min(max(0, cap_i), max(0, B) / C_i)` of the remaining budget `B`, every other region
gets zero, and regions outside `V` get zero. -/
noncomputable def allocation {n : ℕ} (q : Parameters n) (V : Finset (Fin n))
    (z : State n) (η cap : Fin n → ℝ) (budget : ℝ) : Fin n → ℝ :=
  fill q (loss q V z η) cap (ratioOrder q V (loss q V z η)) budget

/-- A round records sampled efficiencies, allocations, and observations:
zero means absent, one success, and two failure. -/
abbrev Round (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → Fin 3)

/-- The complete history before decision period `t + 1`: its entries are the rounds `(η, x, y)` of
periods `1` to `t`, coordinate `j` being period `j + 1`. -/
abbrev History (n t : ℕ) := Fin t → Round n

/-- The turnover time of region `i`: `m_i = ⌈P_i / ∑_j f_ji⌉`, its population over its total inflow
rounded up to whole periods (with `x / 0 = 0`, and `⌈x⌉ = 0` for `x ≤ 0`). -/
noncomputable def turnover {n : ℕ} (q : Parameters n) (i : Fin n) : ℕ :=
  Nat.ceil (q.population i / ∑ j, q.flow j i)

/-- The vaccination cap of region `i` after `t` completed periods, used at decision `t + 1`:
one minus the region's allocations over periods `max(t - m_i + 1, 1)` through `t`, where `m_i` is
`turnover q i` and coordinate `j` of the history is period `j + 1`. At the empty history the cap
is one. -/
noncomputable def rollingCap {n t : ℕ} (q : Parameters n) (h : History n t)
    (i : Fin n) : ℝ :=
  1 - ∑ j ∈ Finset.univ.filter (fun j : Fin t => t ≤ j.val + turnover q i), (h j).2.1 i

/-- Valid histories: every recorded allocation is nonnegative and zero outside `V`, and the rolling
cap of every region at this history is nonnegative. -/
def ValidHistory {n t : ℕ} (q : Parameters n) (V : Finset (Fin n))
    (h : History n t) : Prop :=
  (∀ j i, 0 ≤ (h j).2.1 i ∧ (i ∉ V → (h j).2.1 i = 0)) ∧
  (∀ i, 0 ≤ rollingCap q h i)

/-- The Beta success parameter of region `i`: one plus the number of recorded successes (observation
`1`) at `i` in the history. -/
noncomputable def successes {n t : ℕ} (h : History n t) (i : Fin n) : ℕ :=
  1 + ∑ j, if (h j).2.2 i = 1 then 1 else 0

/-- The Beta failure parameter of region `i`: one plus the number of recorded failures (observation
`2`) at `i` in the history. -/
noncomputable def failures {n t : ℕ} (h : History n t) (i : Fin n) : ℕ :=
  1 + ∑ j, if (h j).2.2 i = 2 then 1 else 0

/-- Independent Beta draws conditional on this complete history: at region `i`,
Beta(`successes h i`, `failures h i`). -/
noncomputable def beliefLaw {n t : ℕ} (h : History n t) : Measure (Fin n → ℝ) :=
  Measure.pi (fun i => betaMeasure (successes h i) (failures h i))

/-- The law of the observations given efficiencies `θ` and allocation `x`, independent across
regions: a vaccinated region (`x_i > 0`) is observed as a success `1` with probability `θ_i` and
as a failure `2` otherwise; any other region has the value `0`, meaning no observation. -/
noncomputable def observationLaw {n : ℕ} (θ : Fin n → unitInterval)
    (x : Fin n → ℝ) : Measure (Fin n → Fin 3) :=
  Measure.pi (fun i => if 0 < x i then bernoulliMeasure (1) (2) (θ i)
    else Measure.dirac 0)

/-- The conditional law of the next round given the history `h`: draw efficiencies `η` from
`beliefLaw h`, allocate `x = allocation q V z η (rollingCap q h) budget`, the greedy allocation
with the rolling caps and the budget, then draw observations `y` from `observationLaw θ x`; the
round is `(η, x, y)`. -/
noncomputable def roundLaw {n t : ℕ} (q : Parameters n) (V : Finset (Fin n))
    (θ : Fin n → unitInterval) (z : State n) (budget : ℝ)
    (h : History n t) : Measure (Round n) :=
  (beliefLaw h).bind (fun η =>
    let x := allocation q V z η (rollingCap q h) budget
    (observationLaw θ x).map (fun y => (η, x, y)))

private theorem susceptible_affine {n : ℕ} (q : Parameters n) (V : Finset (Fin n))
    (z : State n) (η x : Fin n → ℝ) :
    susceptibleCount q V z η x = susceptibleCount q V z η (fun _ => 0) +
      objective V (loss q V z η) x := by
  classical
  let d : Fin n → ℝ := fun j => if j ∈ V then z.1 j * η j * x j else 0
  have hv (j : Fin n) : vaccinated V z.1 η x j = z.1 j - d j := by
    simp only [vaccinated, d]
    split_ifs <;> ring
  have hzero (j : Fin n) : vaccinated V z.1 η (fun _ => 0) j = z.1 j := by
    simp [vaccinated]
  have hstep (i : Fin n) :
      (sirdStep q (vaccinated V z.1 η x, z.2.1, z.2.2)).1 i =
      (sirdStep q (vaccinated V z.1 η (fun _ => 0), z.2.1, z.2.2)).1 i -
      d i * (1 - q.beta i * z.2.1 i -
        mobilityRatio q * ∑ j ∈ q.neighbors i, flowRate q i j) -
      mobilityRatio q * ∑ j ∈ q.neighbors i, flowRate q i j * d j := by
    simp only [sirdStep, exchange, hv, hzero]
    have ht (j : Fin n) : flowRate q i j * (z.1 j - d j - (z.1 i - d i)) =
        flowRate q i j * (z.1 j - z.1 i) - flowRate q i j * d j +
          flowRate q i j * d i := by ring
    simp_rw [ht]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  have hswap : (∑ i ∈ V, ∑ j ∈ q.neighbors i, flowRate q i j * d j) =
      ∑ j ∈ V, d j * ∑ i ∈ V, if j ∈ q.neighbors i then flowRate q i j else 0 := by
    calc
      _ = ∑ i ∈ V, ∑ j, if j ∈ q.neighbors i then flowRate q i j * d j else 0 := by
        simp
      _ = ∑ j, ∑ i ∈ V, if j ∈ q.neighbors i then flowRate q i j * d j else 0 :=
        Finset.sum_comm
      _ = ∑ j, d j * ∑ i ∈ V, if j ∈ q.neighbors i then flowRate q i j else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        split_ifs <;> ring
      _ = ∑ j ∈ V, d j * ∑ i ∈ V, if j ∈ q.neighbors i then flowRate q i j else 0 := by
        symm
        apply Finset.sum_subset (Finset.subset_univ V)
        intro j _ hj
        simp [d, hj]
  unfold susceptibleCount objective
  simp_rw [hstep, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, hswap]
  have heq : ∀ i ∈ V, -(d i * (1 - q.beta i * z.2.1 i -
      mobilityRatio q * ∑ j ∈ q.neighbors i, flowRate q i j)) -
      mobilityRatio q * (d i * ∑ j ∈ V,
        if i ∈ q.neighbors j then flowRate q j i else 0) = loss q V z η i * x i := by
    intro i hi
    simp only [d, ite_eq_left hi, loss]
    ring
  have hsum := Finset.sum_congr rfl heq
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum] at hsum
  linarith

private theorem ratioOrder_pairwise {n : ℕ} (q : Parameters n) (V : Finset (Fin n))
    (l : Fin n → ℝ) :
    (ratioOrder q V l).Pairwise (fun i j => l i / q.cost i ≤ l j / q.cost j) := by
  classical
  simpa only [ratioOrder, decide_eq_true_eq] using
    List.pairwise_mergeSort (le := fun (i j : Fin n) =>
      decide (l i / q.cost i ≤ l j / q.cost j))
      (by
        intro a b c hab hbc
        exact decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (by
        intro i j
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact le_total _ _) V.toList

private theorem successes_snoc {n t : ℕ} (h : History n t) (r : Round n) (i : Fin n) :
    successes (Fin.snoc h r) i = successes h i + (if r.2.2 i = 1 then 1 else 0) := by
  unfold successes
  have heq : (fun j : Fin (t + 1) =>
        if ((Fin.snoc (α := fun _ => Round n) h r) j).2.2 i = 1 then 1 else 0) =
      Fin.snoc (fun j => if (h j).2.2 i = 1 then 1 else 0) (if r.2.2 i = 1 then 1 else 0) := by
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
  rw [heq, Fin.sum_snoc]
  omega

private theorem failures_snoc {n t : ℕ} (h : History n t) (r : Round n) (i : Fin n) :
    failures (Fin.snoc h r) i = failures h i + (if r.2.2 i = 2 then 1 else 0) := by
  unfold failures
  have heq : (fun j : Fin (t + 1) =>
        if ((Fin.snoc (α := fun _ => Round n) h r) j).2.2 i = 2 then 1 else 0) =
      Fin.snoc (fun j => if (h j).2.2 i = 2 then 1 else 0) (if r.2.2 i = 2 then 1 else 0) := by
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
  rw [heq, Fin.sum_snoc]
  omega

private theorem expected_susceptible {n : ℕ} (q : Parameters n) (V : Finset (Fin n))
    (θ : Fin n → unitInterval) (z : State n) (μ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] (hη : ∀ i, Integrable (fun η => η i) μ)
    (hmean : ∀ i, ∫ η, η i ∂μ = (θ i : ℝ)) (x : Fin n → ℝ) :
    (∫ η, susceptibleCount q V z η x ∂μ) =
      susceptibleCount q V z (fun i => (θ i : ℝ)) (fun _ => 0) +
        objective V (loss q V z (fun i => (θ i : ℝ))) x := by
  classical
  let c := fun i => loss q V z (fun _ => 1) i * x i
  have hc (η : Fin n → ℝ) (i : Fin n) : loss q V z η i * x i = η i * c i := by
    dsimp [c, loss]
    ring
  have hpoint (η : Fin n → ℝ) : susceptibleCount q V z η x =
      susceptibleCount q V z (fun i => (θ i : ℝ)) (fun _ => 0) +
        ∑ i ∈ V, η i * c i := by
    rw [susceptible_affine]
    congr 1
    · have hz (η : Fin n → ℝ) : vaccinated V z.1 η (fun _ => 0) = z.1 := by
        funext i
        simp [vaccinated]
      simp only [susceptibleCount, hz]
    · unfold objective
      exact Finset.sum_congr rfl (fun i _ => hc η i)
  have hint (i : Fin n) : Integrable (fun η : Fin n → ℝ => η i * c i) μ :=
    (hη i).mul_const (c i)
  simp_rw [hpoint]
  rw [integral_add (integrable_const _) (integrable_finsetSum V (fun i _ => hint i)),
    integral_finsetSum V (fun i _ => hint i)]
  simp only [integral_mul_const, hmean]
  simp only [integral_const, probReal_univ, one_smul]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => (hc (fun i => (θ i : ℝ)) i).symm)

private theorem fill_feasible {n : ℕ} (q : Parameters n) (l cap : Fin n → ℝ)
    (s : List (Fin n)) (hs : s.Nodup) (hcost : ∀ i ∈ s, 0 < q.cost i)
    (hcap : ∀ i ∈ s, 0 ≤ cap i) (B : ℝ) (hB : 0 ≤ B) :
    Feasible q s.toFinset cap B (fill q l cap s B) := by
  classical
  induction s generalizing B with
  | nil => simp [fill, Feasible, hB]
  | cons i s ih =>
    have hnot : i ∉ s := (List.nodup_cons.mp hs).1
    have hci := hcost i (by simp)
    have hcapi := hcap i (by simp)
    let a := if l i < 0 then min (max 0 (cap i)) (max 0 B / q.cost i) else 0
    have ha : 0 ≤ a ∧ a ≤ cap i ∧ q.cost i * a ≤ B := by
      dsimp [a]
      rw [max_eq_right hcapi, max_eq_right hB]
      split_ifs
      · refine ⟨le_min hcapi (div_nonneg hB hci.le), min_le_left _ _, ?_⟩
        simpa only [mul_comm] using (le_div_iff₀ hci).mp (min_le_right (cap i) (B / q.cost i))
      · simp [hcapi, hB]
    have hrest := ih (List.nodup_cons.mp hs).2
      (fun j hj => hcost j (by simp [hj])) (fun j hj => hcap j (by simp [hj]))
      (B - q.cost i * a) (sub_nonneg.mpr ha.2.2)
    simp only [List.toFinset_cons, fill]
    change Feasible q (insert i s.toFinset) cap B
      (Function.update (fill q l cap s (B - q.cost i * a)) i a)
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      by_cases hji : j = i
      · subst j
        simpa using (And.intro ha.1 ha.2.1)
      · have hj' : j ∈ s.toFinset := (Finset.mem_insert.mp hj).resolve_left hji
        simpa [Function.update_of_ne hji] using hrest.1 j hj'
    · intro j hj
      have hji : j ≠ i := by intro heq; subst j; simp at hj
      have hj' : j ∉ s.toFinset := fun h => hj (Finset.mem_insert_of_mem h)
      simpa [Function.update_of_ne hji] using hrest.2.1 j hj'
    · rw [Finset.sum_insert (by simpa using hnot)]
      simp only [Function.update_self]
      have heq : (∑ j ∈ s.toFinset, q.cost j *
          Function.update (fill q l cap s (B - q.cost i * a)) i a j) =
          ∑ j ∈ s.toFinset, q.cost j * fill q l cap s (B - q.cost i * a) j := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Function.update_of_ne (by intro h; subst j; exact hnot (List.mem_toFinset.mp hj))]
      rw [heq]
      linarith [hrest.2.2]

private theorem allocation_feasible {n : ℕ} (q : Parameters n) (hq : Admissible q)
    (V : Finset (Fin n)) (z : State n) (η cap : Fin n → ℝ)
    (hcap : ∀ i, 0 ≤ cap i) (B : ℝ) (hB : 0 ≤ B) :
    Feasible q V cap B (allocation q V z η cap B) := by
  classical
  have hmem (i : Fin n) : i ∈ ratioOrder q V (loss q V z η) ↔ i ∈ V := by
    simp [ratioOrder]
  have hset : (ratioOrder q V (loss q V z η)).toFinset = V := by
    ext i
    simpa using hmem i
  have hnodup : (ratioOrder q V (loss q V z η)).Nodup := by
    simpa [ratioOrder] using V.nodup_toList
  simpa only [allocation, hset] using fill_feasible q (loss q V z η) cap
    (ratioOrder q V (loss q V z η)) hnodup
    (fun i _ => (hq.2.1 i).2.1) (fun i _ => hcap i) B hB

private theorem validHistory_snoc {n t : ℕ} (q : Parameters n) (V : Finset (Fin n))
    (h : History n t) (hh : ValidHistory q V h) (η x : Fin n → ℝ) (y : Fin n → Fin 3)
    (B : ℝ) (hx : Feasible q V (rollingCap q h) B x) :
    ValidHistory q V (Fin.snoc h (η, x, y)) := by
  classical
  have hxnonneg (i : Fin n) : 0 ≤ x i := by
    by_cases hi : i ∈ V
    · exact (hx.1 i hi).1
    · simp [hx.2.1 i hi]
  have hxcap (i : Fin n) : x i ≤ rollingCap q h i := by
    by_cases hi : i ∈ V
    · exact (hx.1 i hi).2
    · simpa [hx.2.1 i hi] using hh.2 i
  refine ⟨?_, ?_⟩
  · intro j i
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa using (And.intro (hxnonneg i) (hx.2.1 i))
    · simpa using hh.1 j i
  · intro i
    unfold rollingCap
    rw [Finset.sum_filter, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last, Fin.val_last]
    have hsum : (∑ j : Fin t, if t + 1 ≤ j.val + turnover q i then (h j).2.1 i else 0) ≤
        ∑ j : Fin t, if t ≤ j.val + turnover q i then (h j).2.1 i else 0 := by
      apply Finset.sum_le_sum
      intro j _
      split_ifs with hnew hold hold
      · exact le_rfl
      · omega
      · exact (hh.1 j i).1
      · exact le_rfl
    have hx' := hxcap i
    unfold rollingCap at hx'
    rw [Finset.sum_filter] at hx'
    split_ifs
    · linarith
    · have hx'' := hxnonneg i
      linarith

private theorem measurable_fill {α : Type*} [MeasurableSpace α] {n : ℕ}
    (q : Parameters n) (l cap : α → Fin n → ℝ) (hl : Measurable l)
    (hcap : Measurable cap) (s : List (Fin n)) (B : α → ℝ) (hB : Measurable B) :
    Measurable (fun a => fill q (l a) (cap a) s (B a)) := by
  classical
  induction s generalizing B with
  | nil => exact measurable_const
  | cons i s ih =>
    have hli := (measurable_pi_apply i).comp hl
    have hcapi := (measurable_pi_apply i).comp hcap
    let amount := fun a => if l a i < 0 then min (max 0 (cap a i))
      (max 0 (B a) / q.cost i) else 0
    have ha : Measurable amount :=
      Measurable.ite (measurableSet_lt hli measurable_const)
        ((measurable_const.max hcapi).min ((measurable_const.max hB).div_const _))
        measurable_const
    have hrest := ih (fun a => B a - q.cost i * amount a)
      (hB.sub (measurable_const.mul ha))
    apply Measurable.of_eval
    intro j
    by_cases hji : j = i
    · subst j
      simpa only [fill, Function.update_self] using ha
    · simpa only [fill, Function.update_of_ne hji, Function.comp_def, amount] using
        (measurable_pi_apply j).comp hrest

private theorem measurable_allocation {α : Type*} [MeasurableSpace α] {n : ℕ}
    (q : Parameters n) (V : Finset (Fin n)) (z : α → State n) (hz : Measurable z)
    (η cap : α → Fin n → ℝ) (hη : Measurable η) (hcap : Measurable cap)
    (B : α → ℝ) (hB : Measurable B) :
    Measurable (fun a => allocation q V (z a) (η a) (cap a) (B a)) := by
  classical
  let l := fun a => loss q V (z a) (η a)
  have hl : Measurable l := by
    apply Measurable.of_eval
    intro i
    have hS := (measurable_pi_apply i).comp hz.fst
    have hI := (measurable_pi_apply i).comp hz.snd.fst
    have he := (measurable_pi_apply i).comp hη
    exact (he.mul hS).neg.mul
      (((measurable_const.sub (measurable_const.mul hI)).sub measurable_const).add
        measurable_const)
  let cmp := fun a (p : Fin n × Fin n) => decide (l a p.1 / q.cost p.1 ≤ l a p.2 / q.cost p.2)
  have hcmp : Measurable cmp := by
    apply Measurable.of_eval
    intro p
    apply measurable_to_bool
    change MeasurableSet {a | decide (l a p.1 / q.cost p.1 ≤ l a p.2 / q.cost p.2) = true}
    simp only [decide_eq_true_eq]
    exact measurableSet_le (((measurable_pi_apply p.1).comp hl).div_const (q.cost p.1))
      (((measurable_pi_apply p.2).comp hl).div_const (q.cost p.2))
  let f := fun (p : α × (Fin n × Fin n → Bool)) =>
    fill q (l p.1) (cap p.1) (V.toList.mergeSort (fun i j => p.2 (i, j))) (B p.1)
  have hf : Measurable f := by
    apply measurable_from_prod_countable_left
    intro R
    exact measurable_fill q l cap hl hcap (V.toList.mergeSort (fun i j => R (i, j))) B hB
  exact hf.comp (measurable_id.prodMk hcmp)

private theorem measurable_rollingCap {n t : ℕ} (q : Parameters n) :
    Measurable (rollingCap (t := t) q) := by
  classical
  apply Measurable.of_eval
  intro i
  exact measurable_const.sub (Finset.measurable_sum _ (fun j _ =>
    (measurable_pi_apply i).comp ((measurable_pi_apply j).snd.fst)))

private theorem beliefLaw_probability {n t : ℕ} (h : History n t) :
    IsProbabilityMeasure (beliefLaw h) := by
  have hpos (i : Fin n) : 0 < (successes h i : ℝ) ∧ 0 < (failures h i : ℝ) := by
    constructor <;> apply Nat.cast_pos.mpr <;> simp only [successes, failures] <;> omega
  let _ (i : Fin n) : IsProbabilityMeasure (betaMeasure (successes h i) (failures h i)) :=
    isProbabilityMeasureBeta (hpos i).1 (hpos i).2
  unfold beliefLaw
  infer_instance

private theorem observationLaw_probability {n : ℕ} (θ : Fin n → unitInterval)
    (x : Fin n → ℝ) : IsProbabilityMeasure (observationLaw θ x) := by
  classical
  let _ (i : Fin n) : IsProbabilityMeasure
      (if 0 < x i then bernoulliMeasure (1 : Fin 3) 2 (θ i) else Measure.dirac 0) := by
    split_ifs <;> infer_instance
  unfold observationLaw
  infer_instance

private theorem measurable_observation_round {α : Type*} [MeasurableSpace α] {n : ℕ}
    (θ : Fin n → unitInterval) (η x : α → Fin n → ℝ) (hη : Measurable η)
    (hx : Measurable x) : Measurable (fun a =>
      (observationLaw θ (x a)).map (fun y => (η a, x a, y))) := by
  classical
  let mask := fun a (i : Fin n) => decide (0 < x a i)
  have hmask : Measurable mask := by
    apply Measurable.of_eval
    intro i
    apply measurable_to_bool
    change MeasurableSet {a | decide (0 < x a i) = true}
    simp only [decide_eq_true_eq]
    exact measurableSet_lt measurable_const ((measurable_pi_apply i).comp hx)
  let law := fun (m : Fin n → Bool) => observationLaw θ (fun i => if m i then 1 else 0)
  let f := fun (p : α × (Fin n → Bool)) =>
    (law p.2).map (fun y => (η p.1, x p.1, y))
  have hf : Measurable f := by
    apply measurable_from_prod_countable_left
    intro m
    let _ := observationLaw_probability θ (fun i => if m i then 1 else 0)
    let g := fun p : α × (Fin n → Fin 3) => (η p.1, x p.1, p.2)
    have hg : Measurable g := (hη.comp measurable_fst).prodMk
      ((hx.comp measurable_fst).prodMk measurable_snd)
    have hmap := (Measure.measurable_map g hg).comp
      (Measurable.map_prodMk_left (ν := law m))
    change Measurable (fun a => (law m).map (fun y => (η a, x a, y)))
    convert hmap using 1
    funext a
    exact (Measure.map_map hg (measurable_const.prodMk measurable_id)).symm
  have heq (a : α) : law (mask a) = observationLaw θ (x a) := by
    unfold law observationLaw
    congr 1
    funext i
    have hi : (0 < (if decide (0 < x a i) then (1 : ℝ) else 0)) ↔ 0 < x a i := by
      by_cases hi : 0 < x a i <;> simp [hi]
    change (if 0 < (if decide (0 < x a i) then (1 : ℝ) else 0) then
      bernoulliMeasure (1 : Fin 3) 2 (θ i) else Measure.dirac 0) =
      (if 0 < x a i then bernoulliMeasure (1 : Fin 3) 2 (θ i) else Measure.dirac 0)
    simp only [hi]
  simpa only [f, Function.comp_def, id_eq, heq] using hf.comp (measurable_id.prodMk hmask)

private theorem measurable_roundLaw {n t : ℕ} (q : Parameters n) (V : Finset (Fin n))
    (θ : Fin n → unitInterval) (z : History n t → State n) (hz : Measurable z)
    (B : History n t → ℝ) (hB : Measurable B) :
    Measurable (fun h => roundLaw q V θ (z h) (B h) h) := by
  classical
  let obs := fun h : History n t => fun j => (h j).2.2
  have hobs : Measurable obs := Measurable.of_eval (fun j => (measurable_pi_apply j).snd.snd)
  let fake := fun o : Fin t → Fin n → Fin 3 => fun j =>
    ((fun _ : Fin n => (0 : ℝ)), (fun _ : Fin n => (0 : ℝ)), o j)
  let law := fun o => beliefLaw (fake o)
  let x := fun p : History n t × (Fin n → ℝ) =>
    allocation q V (z p.1) p.2 (rollingCap q p.1) (B p.1)
  have hx : Measurable x := measurable_allocation (α := History n t × (Fin n → ℝ))
    q V (fun p => z p.1)
    (hz.comp (measurable_fst : Measurable (Prod.fst : History n t × (Fin n → ℝ) → _)))
    Prod.snd (fun p => rollingCap q p.1) measurable_snd
    ((measurable_rollingCap q).comp measurable_fst) (fun p => B p.1)
    (hB.comp measurable_fst)
  let g := fun (h : History n t) (η : Fin n → ℝ) =>
    (observationLaw θ (x (h, η))).map (fun y => (η, x (h, η), y))
  have hg : Measurable (Function.uncurry g) :=
    measurable_observation_round θ Prod.snd x measurable_snd hx
  let f := fun p : History n t × (Fin t → Fin n → Fin 3) => (law p.2).bind (g p.1)
  have hf : Measurable f := by
    apply measurable_from_prod_countable_left
    intro o
    let _ := beliefLaw_probability (fake o)
    change Measurable (fun h => (beliefLaw (fake o)).bind (g h))
    exact Measurable.measurable_bind_left (ν := beliefLaw (fake o)) hg
  have heq (h : History n t) : law (obs h) = beliefLaw h := by
    have hs (i : Fin n) : successes (fake (obs h)) i = successes h i := rfl
    have hf (i : Fin n) : failures (fake (obs h)) i = failures h i := rfl
    simp only [law, beliefLaw, hs, hf]
  simpa only [f, Function.comp_def, id_eq, heq, g, x, roundLaw] using
    hf.comp (measurable_id.prodMk hobs)

private theorem roundLaw_probability {n t : ℕ} (q : Parameters n) (V : Finset (Fin n))
    (θ : Fin n → unitInterval) (z : State n) (B : ℝ) (h : History n t) :
    IsProbabilityMeasure (roundLaw q V θ z B h) := by
  classical
  let _ := beliefLaw_probability h
  let x := fun η => allocation q V z η (rollingCap q h) B
  have hx : Measurable x := measurable_allocation q V (fun _ => z) measurable_const
    id (fun _ => rollingCap q h) measurable_id measurable_const (fun _ => B) measurable_const
  have hg := measurable_observation_round θ id x measurable_id hx
  apply isProbabilityMeasure_bind hg.aemeasurable
  apply Filter.Eventually.of_forall
  intro η
  let _ := observationLaw_probability θ (x η)
  exact Measure.isProbabilityMeasure_map_iff
    (measurable_const.prodMk (measurable_const.prodMk measurable_id)).aemeasurable |>.mpr
      (observationLaw_probability θ (x η))

private theorem fill_zero_budget {n : ℕ} (q : Parameters n) (l cap : Fin n → ℝ)
    (s : List (Fin n)) : fill q l cap s 0 = fun _ => 0 := by
  classical
  induction s with
  | nil => rfl
  | cons i s ih =>
    simp only [fill, max_self, zero_div, min_eq_right (le_max_left 0 (cap i)), ite_self,
      mul_zero, sub_zero, ih, Function.update_eq_self]

private theorem fill_nonnegative {n : ℕ} (q : Parameters n) (l cap : Fin n → ℝ)
    (s : List (Fin n)) (hl : ∀ i ∈ s, 0 ≤ l i) (B : ℝ) :
    fill q l cap s B = fun _ => 0 := by
  classical
  induction s with
  | nil => rfl
  | cons i s ih =>
    have hi : ¬l i < 0 := not_lt.mpr (hl i (by simp))
    simp only [fill, ite_eq_right hi, mul_zero, sub_zero,
      ih (fun j hj => hl j (by simp [hj])), Function.update_eq_self]

private theorem fill_certificate {n : ℕ} (q : Parameters n) (l cap : Fin n → ℝ)
    (s : List (Fin n)) (hs : s.Nodup)
    (horder : s.Pairwise (fun i j => l i / q.cost i ≤ l j / q.cost j))
    (hcost : ∀ i ∈ s, 0 < q.cost i) (hcap : ∀ i ∈ s, 0 ≤ cap i)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ r : ℝ, r ≤ 0 ∧
      (∀ d : ℝ, d ≤ 0 → (∀ i ∈ s, d ≤ l i / q.cost i) → d ≤ r) ∧
      r * (B - ∑ i ∈ s.toFinset, q.cost i * fill q l cap s B i) = 0 ∧
      (∀ i ∈ s, ∀ y ∈ Set.Icc (0 : ℝ) (cap i),
        (l i - r * q.cost i) * fill q l cap s B i ≤ (l i - r * q.cost i) * y) := by
  classical
  induction s generalizing B with
  | nil => exact ⟨0, le_rfl, fun _ hd _ => hd, by simp, by simp⟩
  | cons i s ih =>
    have hnot := (List.nodup_cons.mp hs).1
    have hci := hcost i (by simp)
    have hcapi := hcap i (by simp)
    have htail := (List.pairwise_cons.mp horder).2
    have hhead := (List.pairwise_cons.mp horder).1
    have hcosts : ∀ j ∈ s, 0 < q.cost j := fun j hj => hcost j (by simp [hj])
    have hcaps : ∀ j ∈ s, 0 ≤ cap j := fun j hj => hcap j (by simp [hj])
    by_cases hli : l i < 0
    · have hrineg : l i / q.cost i < 0 := div_neg_of_neg_of_pos hli hci
      by_cases hfull : cap i ≤ B / q.cost i
      · have ha : (if l i < 0 then min (max 0 (cap i)) (max 0 B / q.cost i) else 0) =
            cap i := by simp only [ite_eq_left hli, max_eq_right hcapi, max_eq_right hB,
              min_eq_left hfull]
        have hremain : 0 ≤ B - q.cost i * cap i := by
          have hc := (le_div_iff₀ hci).mp hfull
          nlinarith
        obtain ⟨r, hr, hlower, hcomp, hpoint⟩ := ih (List.nodup_cons.mp hs).2 htail
          hcosts hcaps (B - q.cost i * cap i) hremain
        have hri : l i / q.cost i ≤ r := hlower _ hrineg.le hhead
        have hcoeff : l i - r * q.cost i ≤ 0 := by
          have hc := (div_le_iff₀ hci).mp hri
          linarith
        have hfill : fill q l cap (i :: s) B =
            Function.update (fill q l cap s (B - q.cost i * cap i)) i (cap i) := by
          simp only [fill, ha]
        have hsum : (∑ j ∈ (i :: s).toFinset, q.cost j * fill q l cap (i :: s) B j) =
            q.cost i * cap i + ∑ j ∈ s.toFinset,
              q.cost j * fill q l cap s (B - q.cost i * cap i) j := by
          rw [List.toFinset_cons, Finset.sum_insert (by simpa using hnot), hfill]
          simp only [Function.update_self]
          congr 1
          apply Finset.sum_congr rfl
          intro j hj
          rw [Function.update_of_ne (by intro heq; subst j; exact hnot (List.mem_toFinset.mp hj))]
        refine ⟨r, hr, ?_, ?_, ?_⟩
        · intro d hd hbound
          exact le_trans (hbound i (by simp)) hri
        · rw [hsum]
          nlinarith [hcomp]
        · intro j hj y hy
          rw [hfill]
          by_cases hji : j = i
          · subst j
            simp only [Function.update_self]
            exact mul_le_mul_of_nonpos_left hy.2 hcoeff
          · rw [Function.update_of_ne hji]
            exact hpoint j ((List.mem_cons.mp hj).resolve_left hji) y hy
      · have ha : (if l i < 0 then min (max 0 (cap i)) (max 0 B / q.cost i) else 0) =
            B / q.cost i := by simp only [ite_eq_left hli, max_eq_right hcapi,
              max_eq_right hB, min_eq_right (le_of_not_ge hfull)]
        have hremain : B - q.cost i * (B / q.cost i) = 0 := by
          rw [mul_div_cancel₀ B hci.ne', sub_self]
        have hfill : fill q l cap (i :: s) B =
            Function.update (fun _ : Fin n => (0 : ℝ)) i (B / q.cost i) := by
          simp only [fill, ha, hremain, fill_zero_budget]
        have hsum : (∑ j ∈ (i :: s).toFinset, q.cost j * fill q l cap (i :: s) B j) = B := by
          rw [List.toFinset_cons, Finset.sum_insert (by simpa using hnot), hfill]
          simp only [Function.update_self]
          have hz : (∑ j ∈ s.toFinset, q.cost j * Function.update (fun _ : Fin n => (0 : ℝ)) i
              (B / q.cost i) j) = 0 := by
            apply Finset.sum_eq_zero
            intro j hj
            rw [Function.update_of_ne (by intro heq; subst j; exact hnot (List.mem_toFinset.mp hj))]
            exact mul_zero _
          rw [hz, add_zero, mul_div_cancel₀ B hci.ne']
        refine ⟨l i / q.cost i, hrineg.le, ?_, by rw [hsum, sub_self, mul_zero], ?_⟩
        · intro d _ hbound
          exact hbound i (by simp)
        · intro j hj y hy
          rw [hfill]
          by_cases hji : j = i
          · subst j
            simp [div_mul_cancel₀ _ hci.ne']
          · rw [Function.update_of_ne hji]
            have hratio := hhead j ((List.mem_cons.mp hj).resolve_left hji)
            have hc := (le_div_iff₀ (hcost j hj)).mp hratio
            simpa only [mul_zero] using mul_nonneg (sub_nonneg.mpr hc) hy.1
    · have hall : ∀ j ∈ i :: s, 0 ≤ l j := by
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact le_of_not_gt hli
        · have hratio := hhead j hj
          have hr := div_nonneg (le_of_not_gt hli) hci.le
          have hc := (le_div_iff₀ (hcosts j hj)).mp (le_trans hr hratio)
          simpa only [zero_mul] using hc
      refine ⟨0, le_rfl, fun _ hd _ => hd, by simp, ?_⟩
      intro j hj y hy
      rw [fill_nonnegative q l cap (i :: s) hall B]
      simpa using mul_nonneg (hall j hj) hy.1

private theorem allocation_optimal {n : ℕ} (q : Parameters n) (hq : Admissible q)
    (V : Finset (Fin n)) (z : State n) (η cap : Fin n → ℝ) (hcap : ∀ i, 0 ≤ cap i)
    (B : ℝ) (hB : 0 ≤ B) (y : Fin n → ℝ) (hy : Feasible q V cap B y) :
    objective V (loss q V z η) (allocation q V z η cap B) ≤
      objective V (loss q V z η) y := by
  classical
  let l := loss q V z η
  let s := ratioOrder q V l
  have hset : s.toFinset = V := by
    ext i
    simp [s, ratioOrder]
  have hnodup : s.Nodup := by simpa [s, ratioOrder] using V.nodup_toList
  obtain ⟨r, hr, _, hcomp, hpoint⟩ := fill_certificate q l cap s hnodup
    (ratioOrder_pairwise q V l) (fun i _ => (hq.2.1 i).2.1)
    (fun i _ => hcap i) B hB
  rw [hset] at hcomp
  have hsum := Finset.sum_le_sum (s := V) (fun i hi =>
    hpoint i (List.mem_toFinset.mp (hset ▸ hi)) (y i) (hy.1 i hi))
  simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have hbudget := mul_le_mul_of_nonpos_left hy.2.2 hr
  change (∑ i ∈ V, l i * fill q l cap s B i) ≤ ∑ i ∈ V, l i * y i
  nlinarith [hcomp]

/-- **Metapopulation SIRD Thompson-sampling allocation.** The expected unweighted sum of controlled
susceptible fractions is affine with coefficients `loss`, as in the source's displayed objective.
Its minimization is equivalent to fractional knapsack. At every period, the history-conditioned
policy is a Markov kernel with independent Beta draws, greedy sampled allocation, and
Bernoulli feedback. Greedy allocation minimizes the sampled objective and preserves the rolling
caps; success and failure parameters increase only for the corresponding observed outcomes.

The parameters are admissible: at least one region, positive populations and costs, positive total
outflow and inflow in every region, nonnegative transmission and removal rates, mortality fractions
in [0, 1], nonnegative flows vanishing outside each region's neighbours, balanced flows p_ij P_i =
p_ji P_j and proportional outflow ∑_j f_ij = ρ P_i. The efficiency law has values in [0, 1] almost
surely. The affine-objective and minimization clauses assume a valid compartment state, a
probability law of the efficiencies with integrable coordinates of means `θ`, and allocations `x`
and `y` feasible for the given caps and budget. The greedy-allocation, rolling-cap and
parameter-update clauses assume a valid history (nonnegative allocations, zero outside the
controlled regions, nonnegative rolling caps), a valid compartment state and a nonnegative budget.
The source's numerical study takes `q.cost = q.population`.
The zero-flow case needs a separate turnover convention. Compartment admissibility is an
explicit input condition, not a claim that arbitrary discrete rates preserve fractions.
Periods start at one. The displayed cap is interpreted after the period's action and used
for the next decision. Nonnegative loss items need not consume a budget constrained by `≤`.
For an efficiency law, coordinate integrability and means specify the expectation; independence
is needed only for the policy's conditional draws. State and budget dependence on history is
measurable. `sirdStep_eq_sirEuler` relates the step to the SIR system.

Sources: D. Rey, A. W. Hammad and M. Saberi, "Vaccine allocation policy optimization and budget
sharing mechanism using Thompson sampling", arXiv:2109.10004 (2021), §§3.2 and 4,
https://doi.org/10.48550/arXiv.2109.10004; published as "Vaccine allocation policy optimization
and budget sharing mechanism using reinforcement learning", Omega 115 (2023), 102783,
https://doi.org/10.1016/j.omega.2022.102783. -/
public theorem exists_thompsonSampling_allocation {n : ℕ} (q : Parameters n)
    (hq : Admissible q) (V : Finset (Fin n)) (θ : Fin n → unitInterval) :
    (∀ (z : State n), ValidState z →
      ∀ (μ : Measure (Fin n → ℝ)), IsProbabilityMeasure μ →
      (∀ i, Integrable (fun η => η i) μ) →
      (∀ i, ∫ η, η i ∂μ = (θ i : ℝ)) →
      (∀ᵐ η ∂μ, ∀ i, η i ∈ Set.Icc (0 : ℝ) 1) →
      ∀ (cap : Fin n → ℝ) (budget : ℝ) (x : Fin n → ℝ), Feasible q V cap budget x →
        (∫ η, susceptibleCount q V z η x ∂μ) =
          susceptibleCount q V z (fun i => (θ i : ℝ)) (fun _ => 0) +
            objective V (loss q V z (fun i => (θ i : ℝ))) x ∧
        ((∀ y, Feasible q V cap budget y →
            (∫ η, susceptibleCount q V z η x ∂μ) ≤
              ∫ η, susceptibleCount q V z η y ∂μ) ↔
          ∀ y, Feasible q V cap budget y →
            objective V (loss q V z (fun i => (θ i : ℝ))) x ≤
              objective V (loss q V z (fun i => (θ i : ℝ))) y)) ∧
    (∀ (t : ℕ) (z : History n t → State n) (budget : History n t → ℝ),
      Measurable z → Measurable budget →
      ∃ κ : Kernel (History n t) (Round n), IsMarkovKernel κ ∧
        (∀ h, κ h = roundLaw q V θ (z h) (budget h) h) ∧
        ∀ h, ValidHistory q V h → ValidState (z h) → 0 ≤ budget h →
          ∀ η : Fin n → ℝ,
            let l := loss q V (z h) η
            let x := allocation q V (z h) η (rollingCap q h) (budget h)
            (ratioOrder q V l).Pairwise (fun i j => l i / q.cost i ≤ l j / q.cost j) ∧
            Feasible q V (rollingCap q h) (budget h) x ∧
            (∀ y, Feasible q V (rollingCap q h) (budget h) y →
              objective V l x ≤ objective V l y) ∧
            ∀ y : Fin n → Fin 3,
              ValidHistory q V (Fin.snoc h (η, x, y)) ∧
              (∀ i, successes (Fin.snoc h (η, x, y)) i = successes h i +
                (if y i = 1 then 1 else 0)) ∧
              (∀ i, failures (Fin.snoc h (η, x, y)) i = failures h i +
                (if y i = 2 then 1 else 0)))
    := by
  constructor
  · intro z _ μ hμ hη hmean _ cap B x _
    let _ := hμ
    refine ⟨expected_susceptible q V θ z μ hη hmean x, ?_⟩
    constructor
    · intro h y hy
      have hxy := h y hy
      rw [expected_susceptible q V θ z μ hη hmean x,
        expected_susceptible q V θ z μ hη hmean y] at hxy
      exact (add_le_add_iff_left _).mp hxy
    · intro h y hy
      rw [expected_susceptible q V θ z μ hη hmean x,
        expected_susceptible q V θ z μ hη hmean y]
      exact add_le_add_right (h y hy) _
  · intro t z B hz hB
    let κ : Kernel (History n t) (Round n) :=
      ⟨fun h => roundLaw q V θ (z h) (B h) h, measurable_roundLaw q V θ z hz B hB⟩
    refine ⟨κ, ⟨fun h => roundLaw_probability q V θ (z h) (B h) h⟩, fun _ => rfl, ?_⟩
    intro h hh _ hb η
    have hx := allocation_feasible q hq V (z h) η (rollingCap q h) hh.2 (B h) hb
    refine ⟨ratioOrder_pairwise q V _, hx, ?_, ?_⟩
    · exact fun y hy => allocation_optimal q hq V (z h) η (rollingCap q h)
        hh.2 (B h) hb y hy
    · intro y
      exact ⟨validHistory_snoc q V h hh η _ y (B h) hx,
        successes_snoc h _ , failures_snoc h _⟩

end WantedExt.Biology.ThompsonSamplingVaccineAllocationWanted
