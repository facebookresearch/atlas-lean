/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.Quasispecies
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Operations
import Domains.Biology.Dynamics.QuasispeciesLongGenome
import MathlibExt.InformationTheory.MethodOfTypes
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Critical curve for the Wright–Fisher quasispecies on class-dependent landscapes

Genotypes are words of length `ℓ` over an alphabet of size `κ ≥ 2`; each offspring mutates
independently at every site with probability `q`, the new letter being uniform among the
`κ - 1` others. The fitness `A k > 0` depends only on the Hamming class `k` (distance to a master
sequence), `A 0 > A k` for `k ≥ 1`, `A K ≠ 1` and `A k = 1` for `k > K`. A population of `m`
individuals evolves by the Wright–Fisher process, and the numbers of individuals per class form
the occupancy Markov chain
(`WantedExt.Biology.WrightFisherClassDependent.occupancyTransition`).

In the regime `ℓ → ∞`, `m → ∞`, `q → 0`, `ℓ q → a`, `m / ℓ → α`, the first class proportions
follow the map `WantedExt.Biology.WrightFisherClassDependent.limitMap` (Poisson forward mutations
of mean `a`, no back mutations); `WantedExt.Biology.WrightFisherClassDependent.mainFixedPoint`
selects a fixed point with positive master coordinate (or `0` when none exists). Above the error
threshold, the large-deviation cost of leaving it for the state with no individual in classes
`0, …, K` gives `WantedExt.Biology.WrightFisherClassDependent.criticalExponent` (`ψ(a)`), which
is `0` off the error threshold.

## Main results

* `WantedExt.Biology.WrightFisherClassDependent.tendsto_classProportionLaw_critical_curve`: the
  stationary class proportions concentrate at `0` when `α ψ(a) < log κ` and at the fixed point when
  `α ψ(a) > log κ`: their laws converge weakly to a Dirac mass, their stationary means converge to
  the corresponding coordinate, and their stationary variances vanish.

## Proof

The classes beyond a level `K' ≥ K` are lumped into one, so that the frequencies live in a fixed
simplex, where one step of the chain has probability `∏ i, (p i / t i) ^ t i` to the power `m`, up
to a polynomial factor in `m`. The limiting map is triangular in projective coordinates, so its
orbits have finitely many limits.

* Below the curve, a population reaches the master-free states with a probability larger than
  `κ ^ (-ℓ)` by an exponential factor: up to the error threshold the limiting map drives it there,
  and beyond `A 0 * exp (-a) = 1` it grows a master class, flows to the fixed point and follows a
  nearly optimal path. For `0 < z ≤ 1`, `vis` is a class-weighted generating-function upper bound
  on one neutral lineage's expected visits to classes `0, …, K'` over a finite window; choosing `z`
  sufficiently small and a window proportional to `ℓ`, the truncated population sum
  `fz = min 1 (∑ k, o_k * vis_k)` increases on average by at most about `κ ^ (-ℓ)` per step, so
  the invariant mass of the other states vanishes.
* Above the curve, a potential close to the quasipotential, whose positive increase along a step
  is less than the cost of the step, bounds the invariant mass of states empty in classes
  `0, …, K` by `exp (-m v)` over a lower bound with exponential rate arbitrarily close to
  `-log κ` (namely `κ ^ (-ℓ) * exp (-D * m - γ * ℓ / 4)`) on the probability of leaving those
  states and reaching a neighbourhood of the fixed point; here `log κ < α v` and `v < ψ(a)`.
  A trapping neighbourhood of the fixed point then carries almost all
  of the remaining mass.

Source: proof derived here for the critical-curve theorem stated in
`WantedExt.Biology.WrightFisherCriticalCurveWanted` (J. Dalmau, "The Wright–Fisher model for
class-dependent fitness landscapes", Electron. J. Probab. 26 (2021), 1–44 (not read; unverified);
preprint arXiv:1712.00279, Theorem 3.1 and Corollary 3.2 (not read; unverified)).
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace WantedExt.Biology.WrightFisherClassDependent

/-- Occupancy distributions of `m` individuals among the Hamming classes `0, …, ℓ`: the ordered
partitions `(o 0, …, o ℓ)` of `m` into at most `ℓ + 1` parts. -/
abbrev Occupancy (ℓ m : ℕ) : Type := {o : Fin (ℓ + 1) → ℕ // ∑ i, o i = m}

/-- The lumped mutation matrix: the probability that the offspring of an individual in Hamming
class `b` lies in class `c`, namely `P(b - X + Y = c)` for independent `X ~ Bin(b, q/(κ-1))`
(sites reverting to the master letter) and `Y ~ Bin(ℓ - b, q)` (newly mutated sites). -/
noncomputable def lumpedMutation (κ ℓ : ℕ) (q : ℝ) (b c : ℕ) : ℝ :=
  ∑ x ∈ Finset.range (b + 1), ∑ y ∈ Finset.range (ℓ - b + 1),
    if b - x + y = c then
      (b.choose x : ℝ) * (q / ((κ : ℝ) - 1)) ^ x * (1 - q / ((κ : ℝ) - 1)) ^ (b - x) *
        ((ℓ - b).choose y : ℝ) * q ^ y * (1 - q) ^ (ℓ - b - y)
    else 0

/-- The probability that one offspring of the population with occupancy `o` lies in class `h`:
a parent is drawn with probability proportional to fitness, and its offspring mutates. -/
noncomputable def offspringClassProb (A : ℕ → ℝ) (κ ℓ : ℕ) (q : ℝ) (o : Fin (ℓ + 1) → ℕ)
    (h : Fin (ℓ + 1)) : ℝ :=
  (∑ k, (o k : ℝ) * A k * lumpedMutation κ ℓ q k h) / ∑ k, (o k : ℝ) * A k

/-- The transition matrix of the Wright–Fisher occupancy process: given `O_n = o`, the next
occupancy `O_{n+1}` is multinomial with `m` trials and class probabilities
`offspringClassProb A κ ℓ q o`. -/
noncomputable def occupancyTransition (A : ℕ → ℝ) (κ ℓ m : ℕ) (q : ℝ)
    (o o' : Occupancy ℓ m) : ℝ :=
  (Nat.multinomial Finset.univ o'.1 : ℝ) * ∏ h, offspringClassProb A κ ℓ q o.1 h ^ o'.1 h

/-- `μ` is an invariant probability measure of the occupancy process. -/
def IsInvariantOccupancyLaw (A : ℕ → ℝ) (κ ℓ m : ℕ) (q : ℝ)
    (μ : ProbabilityMeasure (Occupancy ℓ m)) : Prop :=
  ∀ o' : Occupancy ℓ m, (μ : Measure (Occupancy ℓ m)) {o'} =
    ∑' o : Occupancy ℓ m,
      (μ : Measure (Occupancy ℓ m)) {o} * ENNReal.ofReal (occupancyTransition A κ ℓ m q o o')

/-- The first `k + 1` class proportions `(o 0, …, o k) / m` (classes beyond `ℓ` are empty). -/
noncomputable def classProportions {ℓ m : ℕ} (k : ℕ) (o : Occupancy ℓ m) : Fin (k + 1) → ℝ :=
  fun i ↦ if hi : (i : ℕ) < ℓ + 1 then (o.1 ⟨i, hi⟩ : ℝ) / m else 0

/-- The proportion `o k / m` of individuals in the Hamming class `k` (`0` for `k > ℓ`). -/
noncomputable def classProportion {ℓ m : ℕ} (k : ℕ) (o : Occupancy ℓ m) : ℝ :=
  classProportions k o (Fin.last k)

/-- `ν_k`: the image of `μ` under `o ↦ (o 0, …, o k) / m`. -/
noncomputable def classProportionLaw {ℓ m : ℕ} (μ : ProbabilityMeasure (Occupancy ℓ m))
    (k : ℕ) : ProbabilityMeasure (Fin (k + 1) → ℝ) :=
  μ.map (classProportions k)

/-- The stationary mean `E_μ[O(k) / m]` of the proportion of class `k` under the law `μ`. -/
noncomputable def stationaryMeanProportion {ℓ m : ℕ} (μ : ProbabilityMeasure (Occupancy ℓ m))
    (k : ℕ) : ℝ :=
  ∫ o, classProportion k o ∂(μ : Measure (Occupancy ℓ m))

/-- The stationary variance `Var_μ(O(k) / m)` of the proportion of class `k` under the law `μ`. -/
noncomputable def stationaryVarianceProportion {ℓ m : ℕ}
    (μ : ProbabilityMeasure (Occupancy ℓ m)) (k : ℕ) : ℝ :=
  ProbabilityTheory.variance (classProportion k) (μ : Measure (Occupancy ℓ m))

/-- The mean fitness `φ(r) = 1 + ∑_{h ≤ K} r_h (A h - 1)` of the class proportions `r`. -/
noncomputable def meanFitness (A : ℕ → ℝ) (K : ℕ) (r : ℕ → ℝ) : ℝ :=
  1 + ∑ h ∈ Finset.range (K + 1), r h * (A h - 1)

/-- The limiting mean dynamics of the class proportions,
`G_i(r) = φ(r)⁻¹ ∑_{h ≤ i} r_h A(h) e^{-a} a^{i-h} / (i-h)!`. -/
noncomputable def limitMap (A : ℕ → ℝ) (K : ℕ) (a : ℝ) (r : ℕ → ℝ) (i : ℕ) : ℝ :=
  (meanFitness A K r)⁻¹ *
    ∑ h ∈ Finset.range (i + 1), r h * A h * (Real.exp (-a) * a ^ (i - h) / (i - h).factorial)

open scoped Classical in
/-- `ρ⁰`: a fixed point of `limitMap` with positive master proportion, chosen when one exists, and
`0` otherwise. -/
noncomputable def mainFixedPoint (A : ℕ → ℝ) (K : ℕ) (a : ℝ) : ℕ → ℝ :=
  if h : ∃ ρ : ℕ → ℝ, (∀ i, limitMap A K a ρ i = ρ i) ∧ 0 < ρ 0 then h.choose else 0

/-- The set `D^K = {r ∈ ℝ^{K+1} : r ≥ 0, r_0 + ⋯ + r_K ≤ 1}`. -/
def truncatedSimplex (K : ℕ) : Set (Fin (K + 1) → ℝ) :=
  {r | (∀ i, 0 ≤ r i) ∧ ∑ i, r i ≤ 1}

/-- The relative-entropy summand `t log (t / p)`, with `0 log 0 = 0 log (0/0) = 0` and the value
`⊤` when `t ≠ 0 = p`. -/
noncomputable def entropyTerm (t p : ℝ) : EReal :=
  if t = 0 then 0 else if p = 0 then ⊤ else ((t * Real.log (t / p) : ℝ) : EReal)

/-- The multinomial rate function
`I_K(p, t) = ∑_{k ≤ K} t_k log (t_k / p_k) + (1 - |t|) log ((1 - |t|) / (1 - |p|))`. -/
noncomputable def multinomialRate (K : ℕ) (p t : Fin (K + 1) → ℝ) : EReal :=
  ∑ i, entropyTerm (t i) (p i) + entropyTerm (1 - ∑ i, t i) (1 - ∑ i, p i)

/-- The map `limitMap` restricted to the coordinates `0, …, K`. -/
noncomputable def truncatedLimitMap (A : ℕ → ℝ) (K : ℕ) (a : ℝ) (r : Fin (K + 1) → ℝ) :
    Fin (K + 1) → ℝ :=
  fun i ↦ limitMap A K a (fun h ↦ if hh : h < K + 1 then r ⟨h, hh⟩ else 0) i

/-- The one-step cost `V_1(r, t) = I_K(G(r), t)`. -/
noncomputable def oneStepCost (A : ℕ → ℝ) (K : ℕ) (a : ℝ) (r t : Fin (K + 1) → ℝ) : EReal :=
  multinomialRate K (truncatedLimitMap A K a r) t

/-- The `l`-step cost `V_l(r, t)`: the infimum of `∑ V_1(s^j, s^{j+1})` over paths
`s^0 = r, …, s^l = t` in `D^K`. -/
noncomputable def pathCost (A : ℕ → ℝ) (K : ℕ) (a : ℝ) (l : ℕ) (r t : Fin (K + 1) → ℝ) :
    EReal :=
  ⨅ (s : Fin (l + 1) → Fin (K + 1) → ℝ) (_ : s 0 = r) (_ : s (Fin.last l) = t)
    (_ : ∀ j, s j ∈ truncatedSimplex K),
    ∑ j : Fin l, oneStepCost A K a (s j.castSucc) (s j.succ)

/-- The quasipotential `V(r, t) = inf_{l ≥ 1} V_l(r, t)`. -/
noncomputable def quasipotential (A : ℕ → ℝ) (K : ℕ) (a : ℝ) (r t : Fin (K + 1) → ℝ) : EReal :=
  ⨅ l : ℕ, pathCost A K a (l + 1) r t

open MathlibExt.Biology.Dynamics.Quasispecies in
/-- `ψ(a)`: the cost `V(ρ⁰, 0)` of moving from the fixed point `ρ⁰` to the state with no
individual in classes `0, …, K` for `a < log (A 0)`, and `0` for `a ≥ log (A 0)`. The case split
is written as the error threshold `0 < masterEquilibrium (A 0) (exp (-a))` of the sharp-peak
master equilibrium `(A 0 e^{-a} - 1) / (A 0 - 1)`; for `1 < A 0` it is equivalent to
`a < log (A 0)` by `masterEquilibrium_pos_iff`. -/
noncomputable def criticalExponent (A : ℕ → ℝ) (K : ℕ) (a : ℝ) : EReal :=
  if 0 < masterEquilibrium (A 0) (Real.exp (-a)) then
    quasipotential A K a (fun i ↦ mainFixedPoint A K a i) 0
  else 0

end WantedExt.Biology.WrightFisherClassDependent

end

open MeasureTheory Filter Topology

namespace WantedExt.Biology.WrightFisherClassDependent

/-! ### Finite Markov chains: hitting probabilities and invariant laws -/

section FiniteChain

variable {S : Type*} [Fintype S]

/-- A stochastic matrix on a finite type. -/
private structure IsStoch (P : S → S → ℝ) : Prop where
  nonneg : ∀ o o', 0 ≤ P o o'
  sum_one : ∀ o, ∑ o', P o o' = 1

/-- The action of a transition matrix on functions: `(P g)(o) = ∑ o', P o o' g(o')`. -/
private noncomputable def act (P : S → S → ℝ) (g : S → ℝ) (o : S) : ℝ :=
  ∑ o', P o o' * g o'

/-- The indicator function of a set, with real values. -/
private noncomputable def ind {X : Type*} (B : Set X) (x : X) : ℝ :=
  B.indicator (fun _ ↦ 1) x

open scoped Classical in
/-- The probability that the chain with matrix `P` started at `o` visits `B` in its first `n`
steps, time `0` included. -/
private noncomputable def hit (P : S → S → ℝ) (B : Set S) : ℕ → S → ℝ
  | 0, o => if o ∈ B then 1 else 0
  | n + 1, o => if o ∈ B then 1 else act P (hit P B n) o

omit [Fintype S] in
private theorem ind_of_mem {B : Set S} {o : S} (h : o ∈ B) : ind B o = 1 := by
  simp [ind, h]

omit [Fintype S] in
private theorem ind_of_notMem {B : Set S} {o : S} (h : o ∉ B) : ind B o = 0 := by
  simp [ind, h]

omit [Fintype S] in
private theorem ind_nonneg (B : Set S) (o : S) : 0 ≤ ind B o := by
  by_cases h : o ∈ B
  · simp [ind_of_mem h]
  · simp [ind_of_notMem h]

omit [Fintype S] in
private theorem ind_le_one (B : Set S) (o : S) : ind B o ≤ 1 := by
  by_cases h : o ∈ B
  · simp [ind_of_mem h]
  · simp [ind_of_notMem h]

variable {P : S → S → ℝ}

private theorem act_mono (hP : IsStoch P) {g g' : S → ℝ} (h : ∀ o, g o ≤ g' o) (o : S) :
    act P g o ≤ act P g' o :=
  Finset.sum_le_sum fun o' _ ↦ mul_le_mul_of_nonneg_left (h o') (hP.nonneg o o')

private theorem act_affine (hP : IsStoch P) (g : S → ℝ) (c d : ℝ) (o : S) :
    act P (fun o' ↦ c + d * g o') o = c + d * act P g o := by
  simp only [act, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hP.sum_one, one_mul,
    Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem act_const (hP : IsStoch P) (c : ℝ) (o : S) : act P (fun _ ↦ c) o = c := by
  simpa using act_affine hP (fun _ ↦ 0) c 0 o

private theorem act_add (g g' : S → ℝ) (o : S) :
    act P (fun o' ↦ g o' + g' o') o = act P g o + act P g' o := by
  simp only [act, mul_add, Finset.sum_add_distrib]

private theorem act_nonneg (hP : IsStoch P) {g : S → ℝ} (h : ∀ o, 0 ≤ g o) (o : S) :
    0 ≤ act P g o :=
  Finset.sum_nonneg fun o' _ ↦ mul_nonneg (hP.nonneg o o') (h o')

private theorem hit_of_mem {B : Set S} {o : S} (ho : o ∈ B) (n : ℕ) : hit P B n o = 1 := by
  cases n <;> simp [hit, ho]

private theorem hit_zero_of_notMem {B : Set S} {o : S} (ho : o ∉ B) : hit P B 0 o = 0 := by
  simp [hit, ho]

private theorem hit_succ_of_notMem {B : Set S} {o : S} (ho : o ∉ B) (n : ℕ) :
    hit P B (n + 1) o = act P (hit P B n) o := by
  simp [hit, ho]

private theorem hit_nonneg (hP : IsStoch P) (B : Set S) (n : ℕ) (o : S) : 0 ≤ hit P B n o := by
  induction n generalizing o with
  | zero =>
    by_cases ho : o ∈ B
    · simp [hit_of_mem ho]
    · simp [hit_zero_of_notMem ho]
  | succ n ih =>
    by_cases ho : o ∈ B
    · simp [hit_of_mem ho]
    · rw [hit_succ_of_notMem ho]
      exact act_nonneg hP ih o

private theorem hit_le_one (hP : IsStoch P) (B : Set S) (n : ℕ) (o : S) : hit P B n o ≤ 1 := by
  induction n generalizing o with
  | zero =>
    by_cases ho : o ∈ B
    · simp [hit_of_mem ho]
    · simp [hit_zero_of_notMem ho]
  | succ n ih =>
    by_cases ho : o ∈ B
    · simp [hit_of_mem ho]
    · rw [hit_succ_of_notMem ho]
      exact (act_mono hP ih o).trans_eq (act_const hP 1 o)

private theorem act_hit_le (hP : IsStoch P) (B : Set S) (n : ℕ) (o : S) :
    act P (hit P B n) o ≤ hit P B (n + 1) o := by
  by_cases ho : o ∈ B
  · rw [hit_of_mem ho]
    exact (act_mono hP (hit_le_one hP B n) o).trans_eq (act_const hP 1 o)
  · rw [hit_succ_of_notMem ho]

private theorem hit_le_succ (hP : IsStoch P) (B : Set S) (n : ℕ) (o : S) :
    hit P B n o ≤ hit P B (n + 1) o := by
  induction n generalizing o with
  | zero =>
    by_cases ho : o ∈ B
    · simp [hit_of_mem ho]
    · rw [hit_zero_of_notMem ho]
      exact hit_nonneg hP B 1 o
  | succ n ih =>
    by_cases ho : o ∈ B
    · simp [hit_of_mem ho]
    · rw [hit_succ_of_notMem ho, hit_succ_of_notMem ho]
      exact act_mono hP ih o

private theorem hit_mono (hP : IsStoch P) (B : Set S) {n n' : ℕ} (h : n ≤ n') (o : S) :
    hit P B n o ≤ hit P B n' o :=
  monotone_nat_of_le_succ (f := fun n ↦ hit P B n o) (fun n ↦ hit_le_succ hP B n o) h

private theorem hit_mono_set (hP : IsStoch P) {B B' : Set S} (h : B ⊆ B') (n : ℕ) (o : S) :
    hit P B n o ≤ hit P B' n o := by
  induction n generalizing o with
  | zero =>
    by_cases ho : o ∈ B
    · simp [hit_of_mem ho, hit_of_mem (h ho)]
    · rw [hit_zero_of_notMem ho]
      exact hit_nonneg hP B' 0 o
  | succ n ih =>
    by_cases ho : o ∈ B
    · simp [hit_of_mem ho, hit_of_mem (h ho)]
    · rw [hit_succ_of_notMem ho]
      exact (act_mono hP ih o).trans (act_hit_le hP B' n o)

/-- Hitting probabilities compose: reach `C` first, then `B` from any point of `C`. -/
private theorem mul_hit_le_hit_add (hP : IsStoch P) {B C : Set S} {j : ℕ} {p : ℝ}
    (h : ∀ o ∈ C, p ≤ hit P B j o) (i : ℕ) (o : S) :
    p * hit P C i o ≤ hit P B (i + j) o := by
  induction i generalizing o with
  | zero =>
    by_cases ho : o ∈ C
    · simpa [hit_of_mem ho] using h o ho
    · simpa [hit_zero_of_notMem ho] using hit_nonneg hP B j o
  | succ i ih =>
    by_cases ho : o ∈ C
    · rw [hit_of_mem ho, mul_one]
      exact (h o ho).trans (hit_mono hP B (by omega) o)
    · rw [hit_succ_of_notMem ho]
      have h1 := act_affine hP (hit P C i) 0 p o
      simp only [zero_add] at h1
      rw [← h1, show i + 1 + j = i + j + 1 by omega]
      exact (act_mono hP ih o).trans (act_hit_le hP B _ o)

private theorem iterate_act_ind_le_hit (hP : IsStoch P) (B : Set S) (n : ℕ) (o : S) :
    (act P)^[n] (ind B) o ≤ hit P B n o := by
  induction n generalizing o with
  | zero =>
    by_cases ho : o ∈ B
    · simp [hit_of_mem ho, ind_of_mem ho]
    · simp [hit_zero_of_notMem ho, ind_of_notMem ho]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (act_mono hP ih o).trans (act_hit_le hP B n o)

/-- An invariant probability vector of the matrix `P`. -/
private structure IsInv (P : S → S → ℝ) (μ : S → ℝ) : Prop where
  nonneg : ∀ o, 0 ≤ μ o
  sum_one : ∑ o, μ o = 1
  inv : ∀ o', μ o' = ∑ o, μ o * P o o'

variable {μ : S → ℝ}

private theorem IsInv.sum_mul_act (hμ : IsInv P μ) (g : S → ℝ) :
    ∑ o, μ o * act P g o = ∑ o, μ o * g o := by
  simp only [act, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o' _ ↦ ?_
  rw [hμ.inv o', Finset.sum_mul]
  exact Finset.sum_congr rfl fun o _ ↦ by ring

private theorem IsInv.sum_mul_iterate (hμ : IsInv P μ) (g : S → ℝ) (n : ℕ) :
    ∑ o, μ o * (act P)^[n] g o = ∑ o, μ o * g o := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    rw [hμ.sum_mul_act, ih]

/-- A bounded function that is almost superharmonic bounds the invariant mass of a set from which
its low values are reached. -/
private theorem IsInv.mass_le (hμ : IsInv P μ) (hP : IsStoch P) {f : S → ℝ} {ε p : ℝ}
    {B W : Set S} {J : ℕ} (hf1 : ∀ o, f o ≤ 1) (hε : 0 ≤ ε)
    (hf : ∀ o, act P f o ≤ f o + ε) (hB : ∀ o ∈ B, f o ≤ 1 / 2) (hW : ∀ o ∈ W, f o = 1)
    (hp : 0 < p) (hreach : ∀ o ∈ W, p ≤ hit P B J o) :
    ∑ o, μ o * ind W o ≤ 2 * J * ε / p := by
  have h1 : ∀ (n : ℕ) (o : S), (act P)^[n] f o ≤ f o + n * ε := by
    intro n
    induction n with
    | zero => intro o; simp
    | succ n ih =>
      intro o
      rw [Function.iterate_succ_apply']
      have h2 := act_affine hP f (n * ε) 1 o
      have h3 : act P ((act P)^[n] f) o ≤ act P (fun o' ↦ n * ε + 1 * f o') o :=
        act_mono hP (fun o' ↦ by linarith [ih o']) o
      push_cast
      linarith [hf o]
  have h2 : ∀ (n : ℕ) (o : S), (act P)^[n] f o ≤ 1 - hit P B n o / 2 + n * ε := by
    intro n
    induction n with
    | zero =>
      intro o
      by_cases ho : o ∈ B
      · have := hB o ho
        simp only [Function.iterate_zero, id_eq, hit_of_mem ho, Nat.cast_zero, zero_mul]
        linarith
      · have := hf1 o
        simpa [hit_zero_of_notMem ho] using this
    | succ n ih =>
      intro o
      by_cases ho : o ∈ B
      · have h3 := h1 (n + 1) o
        rw [hit_of_mem ho]
        linarith [hB o ho]
      · rw [Function.iterate_succ_apply', hit_succ_of_notMem ho]
        have h3 := act_affine hP (hit P B n) (1 + n * ε) (-(1 / 2)) o
        have h4 : act P ((act P)^[n] f) o ≤
            act P (fun o' ↦ 1 + n * ε + -(1 / 2) * hit P B n o') o :=
          act_mono hP (fun o' ↦ by linarith [ih o']) o
        push_cast
        linarith
  have h3 : ∀ o, (act P)^[J] f o ≤ f o + J * ε - p / 2 * ind W o := by
    intro o
    by_cases ho : o ∈ W
    · have := hreach o ho
      have := h2 J o
      rw [hW o ho, ind_of_mem ho]
      linarith
    · rw [ind_of_notMem ho]
      linarith [h1 J o]
  have h4 : ∑ o, μ o * f o ≤ ∑ o, μ o * (f o + J * ε - p / 2 * ind W o) := by
    rw [← hμ.sum_mul_iterate f J]
    exact Finset.sum_le_sum fun o _ ↦ mul_le_mul_of_nonneg_left (h3 o) (hμ.nonneg o)
  have h5 : ∑ o, μ o * (f o + J * ε - p / 2 * ind W o) =
      ∑ o, μ o * f o + J * ε - p / 2 * ∑ o, μ o * ind W o := by
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      hμ.sum_one, one_mul]
    rw [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [le_div_iff₀ hp]
  linarith

/-- The mass of a set `N` on which a function `F ≥ 1` takes its maximal value `R`, when `F`
rarely increases along the chain and its minimal value is reached from everywhere. -/
private theorem IsInv.mass_top_le (hμ : IsInv P μ) (hP : IsStoch P) {F : S → ℝ} {R ε q₁ q₂ : ℝ}
    {N B : Set S} {J : ℕ} (hF1 : ∀ o, 1 ≤ F o) (hFR : ∀ o, F o ≤ R) (hFN : ∀ o ∈ N, F o = R)
    (hFB : ∀ o ∈ B, F o = 1) (hε : 0 ≤ ε)
    (hF : ∀ o, act P (fun o' ↦ max (F o' - F o) 0) o ≤ ε * F o) (hJ : (1 + ε) ^ J ≤ 2)
    (hq : 2 * ((1 + ε) ^ J - 1) ≤ q₁) (hq₁ : ∀ o ∉ N, q₁ ≤ hit P B J o)
    (hq₂ : ∀ o ∈ N, q₂ ≤ hit P B J o) (hR : 2 < R) (hq₂0 : 0 < q₂) :
    ∑ o, μ o * ind N o ≤ 1 / ((R - 2) * q₂) := by
  have h1ε : (1 : ℝ) ≤ 1 + ε := by linarith
  have hstep : ∀ (c : ℝ), 0 ≤ c → ∀ o,
      act P (fun o' ↦ max (F o' - c) 0) o ≤ (1 + ε) * max (F o - c) 0 + ε * c := by
    intro c hc o
    have h2 : act P (fun o' ↦ max (F o' - c) 0) o ≤
        act P (fun o' ↦ max (F o - c) 0 + 1 * max (F o' - F o) 0) o := by
      refine act_mono hP (fun o' ↦ ?_) o
      rcases le_total (F o - c) 0 with h | h <;> rcases le_total (F o' - F o) 0 with h' | h' <;>
        simp only [max_eq_left, max_eq_right, h, h'] <;>
        refine max_le ?_ ?_ <;> linarith
    rw [act_affine hP] at h2
    have h3 : F o ≤ max (F o - c) 0 + c := by linarith [le_max_left (F o - c) 0]
    nlinarith [hF o]
  have h0 : ∀ (n : ℕ) (o : S), (act P)^[n] F o ≤ (1 + ε) ^ n * F o := by
    intro n
    induction n with
    | zero => intro o; simp
    | succ n ih =>
      intro o
      rw [Function.iterate_succ_apply']
      have h2 := act_affine hP F 0 ((1 + ε) ^ n) o
      simp only [zero_add] at h2
      have h3 : act P F o ≤ (1 + ε) * F o := by
        have h4 : act P F o ≤ act P (fun o' ↦ F o + 1 * max (F o' - F o) 0) o :=
          act_mono hP (fun o' ↦ by linarith [le_max_left (F o' - F o) 0]) o
        rw [act_affine hP] at h4
        linarith [hF o]
      calc act P ((act P)^[n] F) o ≤ (1 + ε) ^ n * act P F o := (act_mono hP ih o).trans_eq h2
        _ ≤ (1 + ε) ^ n * ((1 + ε) * F o) :=
          mul_le_mul_of_nonneg_left h3 (pow_nonneg (by linarith) n)
        _ = (1 + ε) ^ (n + 1) * F o := by ring
  have h1 : ∀ (c : ℝ), 1 ≤ c → ∀ (n : ℕ) (o : S), (act P)^[n] F o ≤
      (1 + ε) ^ n * (c + max (F o - c) 0) - (c - 1) * hit P B n o := by
    intro c hc n
    induction n with
    | zero =>
      intro o
      by_cases ho : o ∈ B
      · simp [hit_of_mem ho, hFB o ho, hc]
      · simp only [Function.iterate_zero, id_eq, hit_zero_of_notMem ho]
        linarith [le_max_left (F o - c) 0]
    | succ n ih =>
      intro o
      by_cases ho : o ∈ B
      · have h2 := h0 (n + 1) o
        have h3 : (1 : ℝ) ≤ (1 + ε) ^ (n + 1) := one_le_pow₀ h1ε
        rw [hit_of_mem ho]
        rw [hFB o ho] at h2 ⊢
        nlinarith [le_max_right (1 - c) 0]
      · rw [Function.iterate_succ_apply', hit_succ_of_notMem ho]
        have h2 : act P ((act P)^[n] F) o ≤ act P (fun o' ↦ ((1 + ε) ^ n * c +
            (1 + ε) ^ n * max (F o' - c) 0) + (0 + -(c - 1) * hit P B n o')) o :=
          act_mono hP (fun o' ↦ by linarith [ih o']) o
        rw [act_add, act_affine hP, act_affine hP] at h2
        have h3 := hstep c (by linarith) o
        have h4 : (0 : ℝ) ≤ (1 + ε) ^ n := pow_nonneg (by linarith) n
        have h5 := mul_le_mul_of_nonneg_left h3 h4
        calc act P ((act P)^[n] F) o ≤ _ := h2
          _ ≤ (1 + ε) ^ n * c + (1 + ε) ^ n * ((1 + ε) * max (F o - c) 0 + ε * c) +
              (0 + -(c - 1) * act P (hit P B n) o) := by linarith
          _ = _ := by ring
  have h2 : ∀ (n : ℕ), n ≤ J → ∀ o, (act P)^[n] F o ≤ R - (R - 2) * hit P B n o := by
    intro n
    induction n with
    | zero =>
      intro _ o
      by_cases ho : o ∈ B
      · simp only [Function.iterate_zero, id_eq, hit_of_mem ho, hFB o ho]
        linarith
      · simpa [hit_zero_of_notMem ho] using hFR o
    | succ n ih =>
      intro hn o
      by_cases ho : o ∈ B
      · have h3 := h0 (n + 1) o
        have h4 : (1 + ε) ^ (n + 1) ≤ (1 + ε) ^ J := pow_le_pow_right₀ h1ε hn
        rw [hit_of_mem ho]
        rw [hFB o ho] at h3
        linarith
      · rw [Function.iterate_succ_apply', hit_succ_of_notMem ho]
        have h3 : act P ((act P)^[n] F) o ≤ act P (fun o' ↦ R + -(R - 2) * hit P B n o') o :=
          act_mono hP (fun o' ↦ by linarith [ih (by omega) o']) o
        rw [act_affine hP] at h3
        linarith
  have h3 : ∀ o, (act P)^[J] F o ≤ F o + 1 - (R - 2) * q₂ * ind N o := by
    intro o
    by_cases ho : o ∈ N
    · have h4 := h2 J le_rfl o
      have h5 := mul_le_mul_of_nonneg_left (hq₂ o ho) (by linarith : (0 : ℝ) ≤ R - 2)
      rw [hFN o ho, ind_of_mem ho]
      linarith
    · have h4 := h1 (F o) (hF1 o) J o
      have h5 := mul_le_mul_of_nonneg_left (hq.trans (hq₁ o ho))
        (by linarith [hF1 o] : (0 : ℝ) ≤ F o - 1)
      have h6 : (1 : ℝ) ≤ (1 + ε) ^ J := one_le_pow₀ h1ε
      rw [ind_of_notMem ho]
      simp only [sub_self, max_self, add_zero] at h4
      nlinarith [hF1 o]
  have h4 : ∑ o, μ o * F o ≤ ∑ o, μ o * (F o + 1 - (R - 2) * q₂ * ind N o) := by
    rw [← hμ.sum_mul_iterate F J]
    exact Finset.sum_le_sum fun o _ ↦ mul_le_mul_of_nonneg_left (h3 o) (hμ.nonneg o)
  have h5 : ∑ o, μ o * (F o + 1 - (R - 2) * q₂ * ind N o) =
      ∑ o, μ o * F o + 1 - (R - 2) * q₂ * ∑ o, μ o * ind N o := by
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_one,
      hμ.sum_one]
    rw [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [le_div_iff₀ (mul_pos (by linarith) hq₂0)]
  linarith

end FiniteChain

/-! ### The step weight `exp (-I(p, t))` -/

section Weight

variable {ι : Type*} [Fintype ι]

/-- The probability vectors on a finite type. -/
private def smp (ι : Type*) [Fintype ι] : Set (ι → ℝ) := {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

private theorem le_one_of_smp {p : ι → ℝ} (hp : p ∈ smp ι) (i : ι) : p i ≤ 1 :=
  hp.2 ▸ Finset.single_le_sum (fun j _ ↦ hp.1 j) (Finset.mem_univ i)

private theorem isCompact_smp : IsCompact (smp ι) := by
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)) ?_
    fun p hp ↦ ⟨hp.1, le_one_of_smp hp⟩
  change IsClosed ({p : ι → ℝ | ∀ i, 0 ≤ p i} ∩ {p : ι → ℝ | ∑ i, p i = 1})
  refine IsClosed.inter ?_ ?_
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
  · exact isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const

/-- The weight `∏ i, (p i / t i) ^ t i`, equal to `exp (-I(p, t))` for the relative entropy
`I(p, t) = ∑ i, t i log (t i / p i)`, and to `0` when `p i = 0 < t i` for some `i`. -/
private noncomputable def wt (p t : ι → ℝ) : ℝ := ∏ i, (p i / t i) ^ t i

private theorem wt_nonneg {p t : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (ht : ∀ i, 0 ≤ t i) : 0 ≤ wt p t :=
  Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (div_nonneg (hp i) (ht i)) _

private theorem wt_self {t : ι → ℝ} : wt t t = 1 := by
  refine Finset.prod_eq_one fun i _ ↦ ?_
  by_cases h : t i = 0
  · simp [h]
  · rw [div_self h, Real.one_rpow]

/-- The weight dominates `c` times the weight of a smaller vector. -/
private theorem mul_wt_le {p p' t : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (hp : ∀ i, 0 ≤ p i)
    (ht : t ∈ smp ι) (h : ∀ i, c * p i ≤ p' i) : c * wt p t ≤ wt p' t := by
  have h1 : c = ∏ i, c ^ t i := by
    rw [← Real.rpow_sum_of_nonneg hc fun i _ ↦ ht.1 i, ht.2, Real.rpow_one]
  calc c * wt p t = ∏ i, c ^ t i * (p i / t i) ^ t i := by
        rw [Finset.prod_mul_distrib, ← h1, wt]
    _ ≤ wt p' t := by
        refine Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg (Real.rpow_nonneg hc _)
          (Real.rpow_nonneg (div_nonneg (hp i) (ht.1 i)) _)) fun i _ ↦ ?_
        rw [← Real.mul_rpow hc (div_nonneg (hp i) (ht.1 i)), ← mul_div_assoc]
        exact Real.rpow_le_rpow (div_nonneg (mul_nonneg hc (hp i)) (ht.1 i))
          (div_le_div_of_nonneg_right (h i) (ht.1 i)) (ht.1 i)

/-- The Hellinger form of Pinsker's inequality for the step weight. -/
private theorem wt_le_exp {p t : ι → ℝ} (hp : p ∈ smp ι) (ht : t ∈ smp ι)
    (i : ι) : wt p t ≤ Real.exp (-(p i - t i) ^ 2 / 4) := by
  have hs0 : 0 ≤ ∑ j, √(p j) * √(t j) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  -- the weight is at most the square of the affinity
  have h1 : wt p t ≤ (∑ j, √(p j) * √(t j)) ^ 2 := by
    have h2 := Real.geom_mean_le_arith_mean_weighted Finset.univ t (fun j ↦ √(p j / t j))
      (fun j _ ↦ ht.1 j) ht.2 (fun j _ ↦ Real.sqrt_nonneg _)
    have h3 : ∑ j, t j * √(p j / t j) = ∑ j, √(p j) * √(t j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Real.sqrt_div (hp.1 j)]
      rcases (ht.1 j).eq_or_lt with h | h
      · simp [← h]
      · have h4 := Real.sq_sqrt (ht.1 j)
        have h5 : √(t j) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
        field_simp
        rw [h4]
        ring
    have h4 : wt p t = (∏ j, √(p j / t j) ^ t j) ^ 2 := by
      rw [← Finset.prod_pow, wt]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg _), mul_comm, Real.rpow_mul
        (Real.sqrt_nonneg _), Real.rpow_natCast, Real.sq_sqrt (div_nonneg (hp.1 j) (ht.1 j))]
    rw [h4]
    exact pow_le_pow_left₀ (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (Real.sqrt_nonneg _) _)
      (h2.trans_eq h3) 2
  have h2 : ∑ j, √(p j) * √(t j) ≤ 1 - (√(p i) - √(t i)) ^ 2 / 2 := by
    have h3 : ∑ j, (√(p j) - √(t j)) ^ 2 = 2 - 2 * ∑ j, √(p j) * √(t j) := by
      have h4 : ∀ j, (√(p j) - √(t j)) ^ 2 = p j + t j - 2 * (√(p j) * √(t j)) := fun j ↦ by
        linear_combination Real.sq_sqrt (hp.1 j) + Real.sq_sqrt (ht.1 j)
      simp only [h4, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hp.2, ht.2]
      ring
    have h5 := Finset.single_le_sum (f := fun j ↦ (√(p j) - √(t j)) ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    linarith
  have h3 : (p i - t i) ^ 2 ≤ 4 * (√(p i) - √(t i)) ^ 2 := by
    have hpi : √(p i) ≤ 1 := Real.sqrt_le_one.mpr
      (hp.2 ▸ Finset.single_le_sum (fun j _ ↦ hp.1 j) (Finset.mem_univ i))
    have hti : √(t i) ≤ 1 := Real.sqrt_le_one.mpr
      (ht.2 ▸ Finset.single_le_sum (fun j _ ↦ ht.1 j) (Finset.mem_univ i))
    have h4 : p i - t i = (√(p i) - √(t i)) * (√(p i) + √(t i)) := by
      linear_combination -Real.sq_sqrt (hp.1 i) + Real.sq_sqrt (ht.1 i)
    have h5 : (√(p i) + √(t i)) ^ 2 ≤ 4 := by
      nlinarith [Real.sqrt_nonneg (p i), Real.sqrt_nonneg (t i)]
    rw [h4, mul_pow]
    nlinarith [sq_nonneg (√(p i) - √(t i))]
  have h4 : ∑ j, √(p j) * √(t j) ≤ Real.exp (-(p i - t i) ^ 2 / 8) := by
    linarith [Real.add_one_le_exp (-(p i - t i) ^ 2 / 8)]
  calc wt p t ≤ (∑ j, √(p j) * √(t j)) ^ 2 := h1
    _ ≤ Real.exp (-(p i - t i) ^ 2 / 8) ^ 2 := pow_le_pow_left₀ hs0 h4 2
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

private theorem wt_le_one {p t : ι → ℝ} (hp : p ∈ smp ι) (ht : t ∈ smp ι) :
    wt p t ≤ 1 := by
  obtain ⟨i⟩ : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simpa using ht.2
  refine (wt_le_exp hp ht i).trans (Real.exp_le_one_iff.mpr ?_)
  have := sq_nonneg (p i - t i)
  linarith

private theorem le_wt {p t : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (hp : ∀ i, c ≤ p i)
    (ht : t ∈ smp ι) : c ≤ wt p t := by
  have h1 : c = ∏ i, c ^ t i := by
    rw [← Real.rpow_sum_of_nonneg hc fun i _ ↦ ht.1 i, ht.2, Real.rpow_one]
  rw [h1]
  refine Finset.prod_le_prod₀ (fun i _ ↦ Real.rpow_nonneg hc _) fun i _ ↦ ?_
  rcases (ht.1 i).eq_or_lt with h | h
  · simp [← h]
  · refine Real.rpow_le_rpow hc ((hp i).trans ?_) (ht.1 i)
    have h2 : t i ≤ 1 := ht.2 ▸ Finset.single_le_sum (fun j _ ↦ ht.1 j) (Finset.mem_univ i)
    rw [le_div_iff₀ h]
    nlinarith [hc.trans (hp i)]

/-- Mixing with a common positive vector does not decrease the step weight: the relative entropy
is jointly convex. -/
private theorem wt_le_wt_mix {p t ρ : ι → ℝ} (hp : p ∈ smp ι) (ht : t ∈ smp ι)
    (hρ : ∀ i, 0 < ρ i) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    wt p t ≤ wt (fun i ↦ (1 - η) * p i + η * ρ i) (fun i ↦ (1 - η) * t i + η * ρ i) := by
  have h0 := wt_nonneg hp.1 ht.1
  have h1 : wt p t ≤ wt p t ^ (1 - η) := by
    rcases h0.eq_or_lt with h | h
    · rw [← h, Real.zero_rpow (by linarith)]
    · simpa using Real.rpow_le_rpow_of_exponent_ge h (wt_le_one hp ht)
        (by linarith : 1 - η ≤ 1)
  refine h1.trans ?_
  rw [wt, ← Real.finsetProd_rpow _ _ fun i _ ↦ Real.rpow_nonneg (div_nonneg (hp.1 i) (ht.1 i)) _]
  refine Finset.prod_le_prod₀ (fun i _ ↦ Real.rpow_nonneg (Real.rpow_nonneg
    (div_nonneg (hp.1 i) (ht.1 i)) _) _) fun i _ ↦ ?_
  have hs : 0 < (1 - η) * t i + η * ρ i := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - η) (ht.1 i)
    have := mul_pos hη0 (hρ i)
    linarith
  set s := (1 - η) * t i + η * ρ i with hsdef
  have h2 := Real.geom_mean_le_arith_mean2_weighted
    (div_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - η) (ht.1 i)) hs.le)
    (div_nonneg (mul_pos hη0 (hρ i)).le hs.le) (div_nonneg (hp.1 i) (ht.1 i)) zero_le_one
    (by rw [← add_div, ← hsdef, div_self hs.ne'])
  rw [Real.one_rpow, mul_one, mul_one] at h2
  have h3 : (1 - η) * t i / s * (p i / t i) + η * ρ i / s ≤ ((1 - η) * p i + η * ρ i) / s := by
    rw [add_div]
    refine add_le_add ?_ le_rfl
    rcases (ht.1 i).eq_or_lt with h | h
    · rw [← h]
      simp only [mul_zero, zero_div, zero_mul]
      exact div_nonneg (mul_nonneg (by linarith) (hp.1 i)) hs.le
    · refine le_of_eq ?_
      field_simp
  have h4 := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg (hp.1 i) (ht.1 i)) _) (h2.trans h3)
    hs.le
  refine le_trans (le_of_eq ?_) h4
  rw [← Real.rpow_mul (div_nonneg (hp.1 i) (ht.1 i)), ← Real.rpow_mul (div_nonneg (hp.1 i)
    (ht.1 i)), div_mul_cancel₀ _ hs.ne', mul_comm]

private theorem div_rpow_eq_exp {p t : ℝ} (hp : 0 < p) (ht : 0 ≤ t) :
    (p / t) ^ t = Real.exp (t * Real.log p + Real.negMulLog t) := by
  rcases ht.eq_or_lt with h | h
  · simp [← h]
  · rw [Real.rpow_def_of_pos (div_pos hp h), Real.log_div hp.ne' h.ne', Real.negMulLog]
    congr 1
    ring

private theorem wt_eq_exp {p t : ι → ℝ} (hp : ∀ i, 0 < p i) (ht : ∀ i, 0 ≤ t i) :
    wt p t = Real.exp (∑ i, (t i * Real.log (p i) + Real.negMulLog (t i))) := by
  rw [Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ ↦ div_rpow_eq_exp (hp i) (ht i)

/-- Lower semicontinuity of the weight along vectors `t` that vanish where both `p₀` and `t₀`
do. -/
private theorem exists_lt_wt {p₀ t₀ : ι → ℝ} (hp₀ : ∀ i, 0 ≤ p₀ i) (ht₀ : ∀ i, 0 ≤ t₀ i) {a : ℝ}
    (ha : a < wt p₀ t₀) :
    ∃ ε > 0, ∀ p t : ι → ℝ, (∀ i, 0 ≤ t i) → (∀ i, |p i - p₀ i| ≤ ε) → (∀ i, |t i - t₀ i| ≤ ε) →
      (∀ i, p₀ i = 0 → t₀ i = 0 → t i = 0) → a < wt p t := by
  set s : Set ((ι → ℝ) × (ι → ℝ)) :=
    {x | (∀ i, 0 ≤ x.2 i) ∧ ∀ i, p₀ i = 0 → t₀ i = 0 → x.2 i = 0} with hs
  have h1 : Tendsto (fun x : (ι → ℝ) × (ι → ℝ) ↦ wt x.1 x.2) (𝓝[s] (p₀, t₀))
      (𝓝 (wt p₀ t₀)) := by
    refine tendsto_finsetProd _ fun i _ ↦ ?_
    have c1 : Tendsto (fun x : (ι → ℝ) × (ι → ℝ) ↦ x.1 i) (𝓝[s] (p₀, t₀)) (𝓝 (p₀ i)) :=
      ((continuous_apply i).comp continuous_fst).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have c2 : Tendsto (fun x : (ι → ℝ) × (ι → ℝ) ↦ x.2 i) (𝓝[s] (p₀, t₀)) (𝓝 (t₀ i)) :=
      ((continuous_apply i).comp continuous_snd).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    rcases (ht₀ i).eq_or_lt with h | h
    · rcases (hp₀ i).eq_or_lt with h' | h'
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        simp [hx.2 i h'.symm h.symm, ← h]
      · rw [div_rpow_eq_exp h' (ht₀ i)]
        have c3 : Tendsto (fun x : (ι → ℝ) × (ι → ℝ) ↦
            Real.exp (x.2 i * Real.log (x.1 i) + Real.negMulLog (x.2 i))) (𝓝[s] (p₀, t₀))
            (𝓝 (Real.exp (t₀ i * Real.log (p₀ i) + Real.negMulLog (t₀ i)))) :=
          (Real.continuous_exp.tendsto _).comp ((c2.mul (c1.log h'.ne')).add
            ((Real.continuous_negMulLog.tendsto _).comp c2))
        refine c3.congr' ?_
        filter_upwards [self_mem_nhdsWithin, c1.eventually (lt_mem_nhds h')] with x hx hx'
        exact (div_rpow_eq_exp hx' (hx.1 i)).symm
    · exact (c1.div c2 h.ne').rpow c2 (Or.inr h)
  obtain ⟨ε, hε, h2⟩ := Metric.mem_nhdsWithin_iff.mp (h1.eventually (lt_mem_nhds ha))
  refine ⟨ε / 2, by positivity, fun p t ht hp htt hsupp ↦ ?_⟩
  have h3 : (p, t) ∈ Metric.ball (p₀, t₀) ε ∩ s := by
    refine ⟨?_, ht, hsupp⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    have h4 : (0 : ℝ) ≤ ε / 2 := by positivity
    exact ⟨lt_of_le_of_lt ((dist_pi_le_iff h4).mpr fun i ↦ by rw [Real.dist_eq]; exact hp i)
      (by linarith), lt_of_le_of_lt ((dist_pi_le_iff h4).mpr fun i ↦ by
        rw [Real.dist_eq]; exact htt i) (by linarith)⟩
  exact h2 h3

end Weight

/-! ### Triangular projective recursions -/

section Recursion

private theorem tendsto_zero_of_le_mul_add {e d : ℕ → ℝ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (he : ∀ n, 0 ≤ e n) (hd : Tendsto d atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, e (n + 1) ≤ θ * e n + d n) : Tendsto e atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1 : ∀ᶠ n in atTop, d n < ε / 2 * (1 - θ) :=
    hd.eventually (gt_mem_nhds (by have : 0 < 1 - θ := by linarith
                                   positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.and h1)
  have h2 : ∀ k, e (N + k) ≤ θ ^ k * e N + ε / 2 := by
    intro k
    induction k with
    | zero =>
      rw [add_zero, pow_zero, one_mul]
      linarith
    | succ k ih =>
      obtain ⟨h3, h4⟩ := hN (N + k) (by omega)
      have h5 := mul_le_mul_of_nonneg_left ih hθ0
      rw [← add_assoc, pow_succ]
      nlinarith
  have h3 : Tendsto (fun k ↦ θ ^ k * e N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const (e N)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (h3.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨N + M, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ n by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (he _)]
  linarith [h2 k, hM k (by omega)]

private theorem tendsto_of_recursion_lt {α μ b : ℝ} {ζ β g : ℕ → ℝ} (hα : 0 ≤ α) (hαμ : α < μ)
    (hg : Tendsto g atTop (𝓝 μ)) (hβ : Tendsto β atTop (𝓝 b))
    (hζ : ∀ n, ζ (n + 1) = (β n + α * ζ n) / g n) : Tendsto ζ atTop (𝓝 (b / (μ - α))) := by
  have hμ : 0 < μ := by linarith
  set z := b / (μ - α) with hz
  have hz' : b + α * z - z * μ = 0 := by
    rw [hz]
    have : μ - α ≠ 0 := by linarith
    field_simp
    ring
  obtain ⟨θ, hθ1, hθ2⟩ := exists_between ((div_lt_one hμ).mpr hαμ)
  have h1 : Tendsto (fun n ↦ |ζ n - z|) atTop (𝓝 0) := by
    refine tendsto_zero_of_le_mul_add (d := fun n ↦ |(β n + α * z - z * g n) / g n|)
      ((div_nonneg hα hμ.le).trans hθ1.le) hθ2 (fun n ↦ abs_nonneg _) ?_ ?_
    · have h2 := (((hβ.add_const (α * z)).sub (hg.const_mul z)).div hg hμ.ne').abs
      rw [hz', zero_div, abs_zero] at h2
      exact h2
    · filter_upwards [(tendsto_const_nhds.div hg hμ.ne').eventually (gt_mem_nhds hθ1),
        hg.eventually (lt_mem_nhds hμ)] with n hn hgn
      have h3 : ζ (n + 1) - z = α / g n * (ζ n - z) + (β n + α * z - z * g n) / g n := by
        rw [hζ n]
        field_simp
        ring
      rw [h3]
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_mul, abs_of_nonneg (div_nonneg hα hgn.le)]
      exact mul_le_mul_of_nonneg_right hn.le (abs_nonneg _)
  exact tendsto_sub_nhds_zero_iff.mp (tendsto_zero_iff_abs_tendsto_zero _ |>.mpr h1)

private theorem tendsto_atTop_of_recursion_le {α μ b : ℝ} {ζ β g : ℕ → ℝ} (hμ : 0 < μ)
    (hαμ : μ ≤ α) (hb : 0 < b) (hg : Tendsto g atTop (𝓝 μ)) (hβ : Tendsto β atTop (𝓝 b))
    (hζ0 : ∀ n, 0 ≤ ζ n) (hζ : ∀ n, ζ (n + 1) = (β n + α * ζ n) / g n) :
    Tendsto ζ atTop atTop := by
  rw [tendsto_atTop]
  intro M
  set c := b / (4 * μ) with hc
  have hc0 : 0 < c := by positivity
  set ε := min (1 / 2) (c / (|M| + 1)) with hε
  have hM : 0 < |M| + 1 := by positivity
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1 / 2 := min_le_left _ _
  have hε2 : |M| + 1 ≤ c / ε := by
    rw [le_div_iff₀ hε0]
    calc (|M| + 1) * ε ≤ (|M| + 1) * (c / (|M| + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hM.le
      _ = c := by field_simp
  have h1 : Tendsto (fun n ↦ max (c / ε - ζ n) 0) atTop (𝓝 0) := by
    refine tendsto_zero_of_le_mul_add (θ := 1 - ε) (d := fun _ ↦ 0) (by linarith) (by linarith)
      (fun n ↦ le_max_right _ _) tendsto_const_nhds ?_
    have h2 : Tendsto (fun n ↦ α / g n) atTop (𝓝 (α / μ)) := tendsto_const_nhds.div hg hμ.ne'
    have h3 : 1 - ε < α / μ := by
      have : 1 ≤ α / μ := (one_le_div hμ).mpr hαμ
      linarith
    filter_upwards [h2.eventually (lt_mem_nhds h3), hg.eventually (lt_mem_nhds hμ),
      hg.eventually (gt_mem_nhds (by linarith : μ < 2 * μ)),
      hβ.eventually (lt_mem_nhds (by linarith : b / 2 < b))] with n hn1 hn2 hn3 hn4
    have h4 : (1 - ε) * ζ n + c ≤ ζ (n + 1) := by
      rw [hζ n, add_div, add_comm, mul_div_right_comm]
      refine add_le_add ?_ (mul_le_mul_of_nonneg_right hn1.le (hζ0 n))
      rw [hc, div_le_div_iff₀ (by positivity) hn2]
      nlinarith
    have h5 : c / ε - ζ (n + 1) ≤ (1 - ε) * (c / ε - ζ n) := by
      have h6 : ε * (c / ε) = c := by field_simp
      nlinarith
    rw [add_zero]
    refine max_le (h5.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)))
      (mul_nonneg (by linarith) (le_max_right _ _))
  filter_upwards [h1.eventually (gt_mem_nhds one_pos)] with n hn
  have h2 := (le_max_left (c / ε - ζ n) 0).trans_lt hn
  linarith [le_abs_self M]

variable {W : ℕ → ℕ → ℝ} {N : ℕ}

private theorem sum_range_eq_of_triangular (hW0 : ∀ h i, i < h → W h i = 0) (y : ℕ → ℝ) {i j : ℕ}
    (hij : i < j) (hj : j ≤ N) :
    ∑ h ∈ Finset.range N, y h * W h i = ∑ h ∈ Finset.range j, y h * W h i := by
  refine (Finset.sum_subset (Finset.range_mono hj) fun h _ hh ↦ ?_).symm
  rw [Finset.mem_range, not_lt] at hh
  rw [hW0 h i (by omega), mul_zero]

/-- The normalized prefixes of the orbits of a triangular projective recursion converge, with
limits in a finite set; the growth rate of a limit is one of the diagonal entries. -/
private theorem exists_finite_orbit_limits (hW0 : ∀ h i, i < h → W h i = 0)
    (hWpos : ∀ h i, h ≤ i → i < N → 0 < W h i) (j : ℕ) (hj : j ≤ N) :
    ∃ S : Set (ℕ → ℝ), S.Finite ∧
      (∀ L ∈ S, (∀ i < j, 0 ≤ L i) ∧ ∑ i ∈ Finset.range j, L i = 1 ∧ ∃ h < j,
        ∑ h' ∈ Finset.range j, L h' * ∑ i ∈ Finset.range j, W h' i = W h h) ∧
      (∀ L ∈ S, 0 < j → (∀ h, h + 1 < j → W h h ≤ W (j - 1) (j - 1)) → ∀ i < j,
        L i = if i = j - 1 then 1 else 0) ∧
      ∀ (x : ℕ → ℕ → ℝ) (c : ℕ → ℝ), (∀ n i, 0 ≤ x n i) → (∀ n, 0 < c n) →
        (∀ n i, i < N → x (n + 1) i = c n * ∑ h ∈ Finset.range N, x n h * W h i) →
        (∀ n, ∀ i < j, x n i = 0) ∨ ∃ L ∈ S, (∀ n, 0 < ∑ i ∈ Finset.range j, x n i) ∧
          ∀ i < j, Tendsto (fun n ↦ x n i / ∑ i' ∈ Finset.range j, x n i') atTop (𝓝 (L i)) := by
  induction j with
  | zero =>
    exact ⟨∅, Set.finite_empty, by simp, by simp, fun x c _ _ _ ↦ Or.inl (by simp)⟩
  | succ j ih =>
    obtain ⟨S, hSfin, hS, -, hlim⟩ := ih (by omega)
    have hjN : j < N := by omega
    set δ : ℕ → ℝ := fun i ↦ if i = j then 1 else 0 with hδ
    -- the data of a limit `L` of the prefix of length `j`
    set M : (ℕ → ℝ) → ℝ := fun L ↦
      ∑ h ∈ Finset.range j, L h * ∑ i ∈ Finset.range j, W h i with hM
    set b : (ℕ → ℝ) → ℝ := fun L ↦ ∑ h ∈ Finset.range j, L h * W h j with hb
    set z : (ℕ → ℝ) → ℝ := fun L ↦ b L / (M L - W j j) with hz
    set ext : (ℕ → ℝ) → ℕ → ℝ := fun L i ↦
      if i = j then z L / (1 + z L) else L i / (1 + z L) with hext
    have hδsum : ∀ f : ℕ → ℝ, ∑ i ∈ Finset.range (j + 1), δ i * f i = f j := by
      intro f
      simp [hδ]
    have hWjj : 0 < W j j := hWpos j j le_rfl hjN
    have hbpos : ∀ L ∈ S, 0 < b L := by
      intro L hL
      obtain ⟨h1, h2, -⟩ := hS L hL
      refine Finset.sum_pos' (fun h hh ↦ mul_nonneg (h1 h (Finset.mem_range.mp hh))
        (hWpos h j (Finset.mem_range.mp hh).le hjN).le) ?_
      by_contra h3
      push Not at h3
      have h4 : ∑ i ∈ Finset.range j, L i = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ le_antisymm ?_ (h1 i (Finset.mem_range.mp hi))
        have := h3 i hi
        have h5 := hWpos i j (Finset.mem_range.mp hi).le hjN
        nlinarith
      linarith
    have hMpos : ∀ L ∈ S, 0 < M L := by
      intro L hL
      obtain ⟨-, -, h, hh, h3⟩ := hS L hL
      rw [hM]
      simp only [h3]
      exact hWpos h h le_rfl (by omega)
    refine ⟨{δ} ∪ ext '' {L ∈ S | W j j < M L}, (Set.finite_singleton _).union
      ((hSfin.subset (Set.sep_subset _ _)).image _), ?_, ?_, ?_⟩
    · rintro L (rfl | ⟨L, ⟨hL, hlt⟩, rfl⟩)
      · refine ⟨fun i _ ↦ ?_, ?_, j, by omega, ?_⟩
        · simp only [hδ]; split <;> norm_num
        · simpa using hδsum fun _ ↦ 1
        · rw [hδsum fun h' ↦ ∑ i ∈ Finset.range (j + 1), W h' i, Finset.sum_range_succ,
            Finset.sum_eq_zero fun i hi ↦ hW0 j i (Finset.mem_range.mp hi), zero_add]
      · obtain ⟨h1, h2, h, hh, h3⟩ := hS L hL
        have hz0 : 0 < z L := div_pos (hbpos L hL) (by linarith)
        have hz1 : (1 : ℝ) + z L ≠ 0 := by linarith
        have hzb : b L = z L * (M L - W j j) := by
          rw [hz]
          have : M L - W j j ≠ 0 := by linarith
          field_simp
        have hlow : ∀ i ∈ Finset.range j, ext L i = L i / (1 + z L) := fun i hi ↦ by
          simp [hext, (Finset.mem_range.mp hi).ne]
        have htop : ext L j = z L / (1 + z L) := by simp [hext]
        refine ⟨fun i hi ↦ ?_, ?_, h, by omega, ?_⟩
        · simp only [hext]
          split
          · positivity
          · exact div_nonneg (h1 i (by omega)) (by linarith)
        · rw [Finset.sum_range_succ, Finset.sum_congr rfl hlow, ← Finset.sum_div, h2, htop]
          field_simp
        · have h4 : ∀ h' ∈ Finset.range j, ext L h' * ∑ i ∈ Finset.range (j + 1), W h' i =
              (L h' * ∑ i ∈ Finset.range j, W h' i + L h' * W h' j) / (1 + z L) := by
            intro h' hh'
            rw [hlow h' hh', Finset.sum_range_succ]
            ring
          rw [Finset.sum_range_succ, Finset.sum_congr rfl h4, ← Finset.sum_div,
            Finset.sum_add_distrib, htop, Finset.sum_range_succ,
            Finset.sum_eq_zero fun i hi ↦ hW0 j i (Finset.mem_range.mp hi), zero_add, ← h3]
          change (M L + b L) / (1 + z L) + z L / (1 + z L) * W j j = M L
          rw [hzb]
          field_simp
          ring
    · rintro L (rfl | ⟨L, ⟨hL, hlt⟩, rfl⟩) _ hdiag i hi
      · simp [hδ]
      · exfalso
        obtain ⟨-, -, h, hh, h3⟩ := hS L hL
        have h4 := hdiag h (by omega)
        simp only [Nat.add_sub_cancel] at h4
        have h5 : M L = W h h := h3
        linarith
    · intro x c hx hc hrec
      have hrecj : ∀ n, x (n + 1) j =
          c n * (∑ h ∈ Finset.range j, x n h * W h j + x n j * W j j) := fun n ↦ by
        rw [hrec n j hjN, sum_range_eq_of_triangular hW0 _ (by omega : j < j + 1) hjN,
          Finset.sum_range_succ]
      rcases hlim x c hx hc hrec with hzero | ⟨L, hL, hu, hratio⟩
      · by_cases hx0 : x 0 j = 0
        · refine Or.inl fun n ↦ ?_
          have h1 : x n j = 0 := by
            induction n with
            | zero => exact hx0
            | succ n ihn =>
              rw [hrecj n, ihn, Finset.sum_eq_zero fun h hh ↦ by
                rw [hzero n h (Finset.mem_range.mp hh), zero_mul]]
              simp
          intro i hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
          · exact hzero n i h
          · exact h1
        · have h1 : ∀ n, 0 < x n j := by
            intro n
            induction n with
            | zero => exact lt_of_le_of_ne (hx 0 j) (Ne.symm hx0)
            | succ n ihn =>
              rw [hrecj n, Finset.sum_eq_zero fun h hh ↦ by
                rw [hzero n h (Finset.mem_range.mp hh), zero_mul], zero_add]
              exact mul_pos (hc n) (mul_pos ihn hWjj)
          have h2 : ∀ n, ∑ i ∈ Finset.range (j + 1), x n i = x n j := fun n ↦ by
            rw [Finset.sum_range_succ, Finset.sum_eq_zero fun i hi ↦
              hzero n i (Finset.mem_range.mp hi), zero_add]
          refine Or.inr ⟨δ, Or.inl rfl, fun n ↦ by rw [h2]; exact h1 n, fun i hi ↦ ?_⟩
          refine tendsto_const_nhds.congr fun n ↦ ?_
          rw [h2]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
          · simp [hδ, h.ne, hzero n i h]
          · simp [hδ, (h1 n).ne']
      · set u : ℕ → ℝ := fun n ↦ ∑ i ∈ Finset.range j, x n i with hudef
        set ζ : ℕ → ℝ := fun n ↦ x n j / u n with hζdef
        have hζ0 : ∀ n, 0 ≤ ζ n := fun n ↦ div_nonneg (hx n j) (hu n).le
        have hg : Tendsto (fun n ↦ ∑ h ∈ Finset.range j,
            x n h / u n * ∑ i ∈ Finset.range j, W h i) atTop (𝓝 (M L)) :=
          tendsto_finsetSum _ fun h hh ↦ (hratio h (Finset.mem_range.mp hh)).mul_const _
        have hβ : Tendsto (fun n ↦ ∑ h ∈ Finset.range j, x n h / u n * W h j) atTop
            (𝓝 (b L)) :=
          tendsto_finsetSum _ fun h hh ↦ (hratio h (Finset.mem_range.mp hh)).mul_const _
        have husucc : ∀ n, u (n + 1) =
            c n * ∑ h ∈ Finset.range j, x n h * ∑ i ∈ Finset.range j, W h i := by
          intro n
          simp only [hudef]
          rw [Finset.sum_congr rfl fun i hi ↦ hrec n i ((Finset.mem_range.mp hi).trans hjN),
            ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_congr rfl fun i hi ↦ sum_range_eq_of_triangular hW0 _
            (Finset.mem_range.mp hi) hjN.le, Finset.sum_comm]
          exact Finset.sum_congr rfl fun h _ ↦ by rw [Finset.mul_sum]
        have hζrec : ∀ n, ζ (n + 1) = (∑ h ∈ Finset.range j, x n h / u n * W h j +
            W j j * ζ n) / ∑ h ∈ Finset.range j, x n h / u n * ∑ i ∈ Finset.range j, W h i := by
          intro n
          have hun := (hu n).ne'
          have h1 : ∑ h ∈ Finset.range j, x n h / u n * W h j =
              (∑ h ∈ Finset.range j, x n h * W h j) / u n := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          have h2 : ∑ h ∈ Finset.range j, x n h / u n * ∑ i ∈ Finset.range j, W h i =
              (∑ h ∈ Finset.range j, x n h * ∑ i ∈ Finset.range j, W h i) / u n := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          have h3 : (∑ h ∈ Finset.range j, x n h * ∑ i ∈ Finset.range j, W h i) ≠ 0 := by
            intro h4
            have := hu (n + 1)
            rw [show ∑ i ∈ Finset.range j, x (n + 1) i = u (n + 1) from rfl, husucc n, h4,
              mul_zero] at this
            exact lt_irrefl _ this
          rw [h1, h2]
          simp only [hζdef]
          rw [hrecj n, husucc n]
          have hcn := (hc n).ne'
          have hun' : u n ≠ 0 := hun
          field_simp
        have hsum : ∀ n, ∑ i ∈ Finset.range (j + 1), x n i = u n * (1 + ζ n) := fun n ↦ by
          have hun' : u n ≠ 0 := (hu n).ne'
          rw [Finset.sum_range_succ]
          simp only [hζdef]
          field_simp
          rfl
        have hpos : ∀ n, 0 < ∑ i ∈ Finset.range (j + 1), x n i := fun n ↦ by
          rw [hsum]
          exact mul_pos (hu n) (by linarith [hζ0 n])
        have hlow : ∀ i < j, ∀ n, x n i / ∑ i' ∈ Finset.range (j + 1), x n i' =
            x n i / u n / (1 + ζ n) := fun i _ n ↦ by
          rw [hsum, div_div]
        have htop : ∀ n, x n j / ∑ i' ∈ Finset.range (j + 1), x n i' = ζ n / (1 + ζ n) :=
          fun n ↦ by
          rw [hsum, ← div_div]
        by_cases hlt : W j j < M L
        · have hlimζ : Tendsto ζ atTop (𝓝 (z L)) :=
            tendsto_of_recursion_lt hWjj.le hlt hg hβ hζrec
          have hz0 : 0 < z L := div_pos (hbpos L hL) (by linarith)
          have hden : Tendsto (fun n ↦ 1 + ζ n) atTop (𝓝 (1 + z L)) := hlimζ.const_add 1
          refine Or.inr ⟨ext L, Or.inr ⟨L, ⟨hL, hlt⟩, rfl⟩, hpos, fun i hi ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
          · simp only [hlow i h, hext, h.ne, ite_false]
            exact (hratio i h).div hden (by linarith)
          · simp only [htop, hext, ite_true]
            exact hlimζ.div hden (by linarith)
        · have hlimζ : Tendsto ζ atTop atTop :=
            tendsto_atTop_of_recursion_le (hMpos L hL) (not_lt.mp hlt) (hbpos L hL) hg hβ hζ0 hζrec
          have hinv : Tendsto (fun n ↦ (1 + ζ n)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 hlimζ)
          refine Or.inr ⟨δ, Or.inl rfl, hpos, fun i hi ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
          · simp only [hlow i h, hδ, h.ne, ite_false, div_eq_mul_inv _ (1 + ζ _)]
            simpa using (hratio i h).mul hinv
          · simp only [htop, hδ, ite_true]
            have h1 : ∀ n, 1 - (1 + ζ n)⁻¹ = ζ n / (1 + ζ n) := fun n ↦ by
              have : 1 + ζ n ≠ 0 := by linarith [hζ0 n]
              field_simp
              ring
            simp only [← h1]
            simpa using hinv.const_sub 1

/-- When the first diagonal entry dominates, the orbits with positive first coordinate converge to
the fixed direction with the coordinates `C`. -/
private theorem tendsto_ratio_first (hW0 : ∀ h i, i < h → W h i = 0) (hN : 0 < N)
    (hWpos : ∀ h i, h ≤ i → i < N → 0 < W h i) (hdom : ∀ j, 0 < j → j < N → W j j < W 0 0)
    {C : ℕ → ℝ} (hC0 : C 0 = 1)
    (hC : ∀ j, 0 < j → j < N → (W 0 0 - W j j) * C j = ∑ h ∈ Finset.range j, C h * W h j)
    {x : ℕ → ℕ → ℝ} {c : ℕ → ℝ} (hc : ∀ n, 0 < c n)
    (hrec : ∀ n i, i < N → x (n + 1) i = c n * ∑ h ∈ Finset.range N, x n h * W h i)
    (hx0 : 0 < x 0 0) :
    (∀ n, 0 < x n 0) ∧ ∀ j < N, Tendsto (fun n ↦ x n j / x n 0) atTop (𝓝 (C j)) := by
  have hW00 : 0 < W 0 0 := hWpos 0 0 le_rfl hN
  have hrecj : ∀ n j, j < N → x (n + 1) j =
      c n * (∑ h ∈ Finset.range j, x n h * W h j + x n j * W j j) := fun n j hj ↦ by
    rw [hrec n j hj, sum_range_eq_of_triangular hW0 _ (by omega : j < j + 1) hj,
      Finset.sum_range_succ]
  have hpos : ∀ n, 0 < x n 0 := by
    intro n
    induction n with
    | zero => exact hx0
    | succ n ih =>
      rw [hrecj n 0 hN]
      simpa using mul_pos (hc n) (mul_pos ih hW00)
  refine ⟨hpos, fun j ↦ ?_⟩
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [hC0]
      exact tendsto_const_nhds.congr fun n ↦ (div_self (hpos n).ne').symm
    · have h1 : C j = (∑ h ∈ Finset.range j, C h * W h j) / (W 0 0 - W j j) := by
        rw [eq_div_iff (by linarith [hdom j hj0 hj]), ← hC j hj0 hj]
        ring
      rw [h1]
      refine tendsto_of_recursion_lt (β := fun n ↦ ∑ h ∈ Finset.range j, x n h / x n 0 * W h j)
        (g := fun _ ↦ W 0 0) (hWpos j j le_rfl hj).le (hdom j hj0 hj) tendsto_const_nhds
        (tendsto_finsetSum _ fun h hh ↦ (ih h (Finset.mem_range.mp hh)
          ((Finset.mem_range.mp hh).trans hj)).mul_const _) fun n ↦ ?_
      have h2 : ∑ h ∈ Finset.range j, x n h / x n 0 * W h j =
          (∑ h ∈ Finset.range j, x n h * W h j) / x n 0 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have h3 := (hpos n).ne'
      have h4 := (hc n).ne'
      rw [h2, hrecj n j hj, hrecj n 0 hN]
      simp only [Finset.range_zero, Finset.sum_empty, zero_add]
      field_simp

end Recursion

/-! ### More on the step weight -/

section Weight2

variable {ι : Type*} [Fintype ι]

private theorem wt_eq_exp_neg {p t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) (hpt : ∀ i, 0 < t i → 0 < p i) :
    wt p t = Real.exp (-∑ i, t i * Real.log (t i / p i)) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rcases (ht i).eq_or_lt with h | h
  · simp [← h]
  · rw [Real.rpow_def_of_pos (div_pos (hpt i h) h), Real.log_div (hpt i h).ne' h.ne',
      Real.log_div h.ne' (hpt i h).ne']
    congr 1
    ring

private theorem wt_eq_zero {p t : ι → ℝ} {i : ι} (hi : 0 < t i) (hp : p i = 0) : wt p t = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hp, zero_div, Real.zero_rpow hi.ne'])

/-- For a positive vector `q`, the weight `wt q` is continuous on the simplex. -/
private theorem continuousOn_wt {q : ι → ℝ} (hq : ∀ i, 0 < q i) :
    ContinuousOn (fun t ↦ wt q t) (smp ι) := by
  have h : ContinuousOn (fun t : ι → ℝ ↦
      Real.exp (∑ i, (t i * Real.log (q i) + Real.negMulLog (t i)))) (smp ι) := by
    refine (Real.continuous_exp.comp (continuous_finsetSum _ fun i _ ↦ ?_)).continuousOn
    exact ((continuous_apply i).mul continuous_const).add
      (Real.continuous_negMulLog.comp (continuous_apply i))
  exact h.congr fun t ht ↦ wt_eq_exp hq ht.1

/-- The weight is upper semicontinuous in its second argument, uniformly in the first one. -/
private theorem eventually_wt_le {t₀ : ι → ℝ} (ht₀ : t₀ ∈ smp ι) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[smp ι] t₀, ∀ p ∈ smp ι, wt p t ≤ wt p t₀ + ε := by
  classical
  set u : (ι → ℝ) → (ι → ℝ) → ℝ := fun p t ↦ ∏ i,
    if t₀ i = 0 then Real.exp (Real.negMulLog (t i)) else (p i / t i) ^ t i with hu
  have h1 : ∀ p ∈ smp ι, ∀ t ∈ smp ι, wt p t ≤ u p t := by
    intro p hp t ht
    refine Finset.prod_le_prod₀ (fun i _ ↦ Real.rpow_nonneg (div_nonneg (hp.1 i) (ht.1 i)) _)
      fun i _ ↦ ?_
    split
    · rcases (ht.1 i).eq_or_lt with h | h
      · simp [← h]
      · calc (p i / t i) ^ t i ≤ (1 / t i) ^ t i :=
              Real.rpow_le_rpow (div_nonneg (hp.1 i) h.le)
                (div_le_div_of_nonneg_right (le_one_of_smp hp i) h.le) h.le
          _ = _ := by
              rw [div_rpow_eq_exp one_pos h.le]
              simp
    · exact le_rfl
  have h2 : ∀ p ∈ smp ι, u p t₀ = wt p t₀ := by
    intro p _
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    split
    · next h => simp [h]
    · rfl
  have h3 : ∀ p ∈ smp ι, ∀ᶠ z : (ι → ℝ) × (ι → ℝ) in 𝓝 (p, t₀), u z.1 z.2 < wt z.1 t₀ + ε := by
    intro p hp
    have c1 : ContinuousAt (fun z : (ι → ℝ) × (ι → ℝ) ↦ u z.1 z.2) (p, t₀) := by
      refine tendsto_finsetProd _ fun i _ ↦ ?_
      have d2 : ContinuousAt (fun z : (ι → ℝ) × (ι → ℝ) ↦ z.2 i) (p, t₀) :=
        ((continuous_apply i).comp continuous_snd).continuousAt
      have d1 : ContinuousAt (fun z : (ι → ℝ) × (ι → ℝ) ↦ z.1 i) (p, t₀) :=
        ((continuous_apply i).comp continuous_fst).continuousAt
      by_cases h : t₀ i = 0
      · simp only [h, ite_true]
        have := (Real.continuous_exp.comp Real.continuous_negMulLog).continuousAt.comp
          (x := (p, t₀)) d2
        simpa [ContinuousAt, Function.comp_def, h] using this
      · simp only [h, ite_false]
        exact (d1.div d2 h).rpow d2 (Or.inr (lt_of_le_of_ne (ht₀.1 i) (Ne.symm h)))
    have c2 : ContinuousAt (fun z : (ι → ℝ) × (ι → ℝ) ↦ wt z.1 t₀ + ε) (p, t₀) := by
      refine ContinuousAt.add (tendsto_finsetProd _ fun i _ ↦ ?_) continuousAt_const
      have d1 : ContinuousAt (fun z : (ι → ℝ) × (ι → ℝ) ↦ z.1 i / t₀ i) (p, t₀) :=
        (((continuous_apply i).comp continuous_fst).div_const _).continuousAt
      rcases (ht₀.1 i).eq_or_lt with h | h
      · simp only [← h, Real.rpow_zero]
        exact tendsto_const_nhds
      · exact d1.rpow continuousAt_const (Or.inr h)
    refine c1.eventually_lt c2 ?_
    simp only
    rw [h2 p hp]
    linarith
  have h4 := isCompact_smp (ι := ι) |>.eventually_forall_of_forall_eventually
    (x₀ := t₀) (P := fun t p ↦ u p t < wt p t₀ + ε) fun p hp ↦ by
      exact (continuous_swap.tendsto (t₀, p)).eventually (h3 p hp)
  filter_upwards [nhdsWithin_le_nhds h4, self_mem_nhdsWithin] with t ht hts p hp
  exact (h1 p hp t hts).trans (ht p hp).le

open MathlibExt.InformationTheory.MethodOfTypes in
private theorem iidProb_typeClass_le_wt [DecidableEq ι] {n : ℕ} (hn : n ≠ 0) (s : Sym ι n)
    {q : ι → ℝ} (hq : ∀ a, 0 ≤ q a) : iidProb q (typeClass s) ≤ wt q (empirical s) ^ n := by
  by_cases h : ∀ a, 0 < empirical s a → 0 < q a
  · refine (iidProb_typeClass_le_exp hn s hq).trans_eq ?_
    rw [wt_eq_exp_neg (empirical_nonneg s) h, ← Real.exp_nat_mul]
    congr 1
    ring
  · push Not at h
    obtain ⟨a, ha, h'⟩ := h
    rw [iidProb_typeClass_eq_zero s ((empirical_pos_iff hn s a).mp ha) (le_antisymm h' (hq a))]
    exact pow_nonneg (wt_nonneg hq (empirical_nonneg s)) n

open MathlibExt.InformationTheory.MethodOfTypes in
private theorem wt_le_iidProb_typeClass [DecidableEq ι] {n : ℕ} (hn : n ≠ 0) (s : Sym ι n)
    {q : ι → ℝ} (hq : ∀ a, 0 ≤ q a) :
    wt q (empirical s) ^ n ≤ ((n : ℝ) + 1) ^ Fintype.card ι * iidProb q (typeClass s) := by
  by_cases h : ∀ a, 0 < empirical s a → 0 < q a
  · refine Eq.trans_le ?_ (exp_le_pow_mul_iidProb_typeClass hn s hq h)
    rw [wt_eq_exp_neg (empirical_nonneg s) h, ← Real.exp_nat_mul]
    congr 1
    ring
  · push Not at h
    obtain ⟨a, ha, h'⟩ := h
    rw [wt_eq_zero ha (le_antisymm h' (hq a)), zero_pow hn]
    exact mul_nonneg (by positivity) (iidProb_nonneg hq _)

end Weight2

/-! ### Selection maps on the simplex and the value function -/

section Potential

variable {ι : Type*} [Fintype ι]

/-- The mean fitness `∑ h, s h * B h`. -/
private def fit (B s : ι → ℝ) : ℝ := ∑ h, s h * B h

/-- The normalized linear map `s ↦ s W / fit B s`. -/
private noncomputable def gmap (W : ι → ι → ℝ) (B s : ι → ℝ) (i : ι) : ℝ :=
  (∑ h, s h * W h i) / fit B s

/-- `W` is a nonnegative matrix with positive row sums `B`. -/
private structure IsSel (W : ι → ι → ℝ) (B : ι → ℝ) : Prop where
  nonneg : ∀ h i, 0 ≤ W h i
  sum_eq : ∀ h, ∑ i, W h i = B h
  pos : ∀ h, 0 < B h

variable {W : ι → ι → ℝ} {B ρ : ι → ℝ}

private theorem fit_pos (hW : IsSel W B) {s : ι → ℝ} (hs : s ∈ smp ι) : 0 < fit B s := by
  obtain ⟨i, hi⟩ : ∃ i, 0 < s i := by
    by_contra h
    push Not at h
    have := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) ↦ h i
    rw [hs.2] at this
    linarith
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hs.1 j) (hW.pos j).le)
    ⟨i, Finset.mem_univ i, mul_pos hi (hW.pos i)⟩

private theorem gmap_mem (hW : IsSel W B) {s : ι → ℝ} (hs : s ∈ smp ι) : gmap W B s ∈ smp ι := by
  have h := fit_pos hW hs
  refine ⟨fun i ↦ div_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hs.1 j) (hW.nonneg j i))
    h.le, ?_⟩
  simp only [gmap]
  rw [← Finset.sum_div, Finset.sum_comm, div_eq_one_iff_eq h.ne']
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum, hW.sum_eq]

private theorem continuousOn_gmap (hW : IsSel W B) : ContinuousOn (gmap W B) (smp ι) := by
  refine continuousOn_pi.mpr fun i ↦ ContinuousOn.div ?_ ?_ fun s hs ↦ (fit_pos hW hs).ne'
  · exact (continuous_finsetSum _ fun j _ ↦ (continuous_apply j).mul
      continuous_const).continuousOn
  · exact (continuous_finsetSum _ fun j _ ↦ (continuous_apply j).mul
      continuous_const).continuousOn

private theorem iterate_gmap_mem (hW : IsSel W B) {s : ι → ℝ} (hs : s ∈ smp ι) (n : ℕ) :
    (gmap W B)^[n] s ∈ smp ι := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact gmap_mem hW ih

private theorem continuousOn_iterate_gmap (hW : IsSel W B) (n : ℕ) :
    ContinuousOn ((gmap W B)^[n]) (smp ι) := by
  induction n with
  | zero => exact continuousOn_id
  | succ n ih =>
    rw [Function.iterate_succ']
    exact (continuousOn_gmap hW).comp ih fun s hs ↦ iterate_gmap_mem hW hs n

/-- The mixture `(1 - θ) s + θ ρ`. -/
private def mix (ρ : ι → ℝ) (θ : ℝ) (s : ι → ℝ) (i : ι) : ℝ := (1 - θ) * s i + θ * ρ i

private theorem mix_mem {s : ι → ℝ} (hs : s ∈ smp ι) (hρ : ρ ∈ smp ι) {θ : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1) : mix ρ θ s ∈ smp ι := by
  refine ⟨fun i ↦ add_nonneg (mul_nonneg (by linarith) (hs.1 i)) (mul_nonneg h0 (hρ.1 i)), ?_⟩
  simp only [mix, Finset.sum_add_distrib, ← Finset.mul_sum, hs.2, hρ.2]
  ring

private theorem fit_mix (s : ι → ℝ) (θ : ℝ) :
    fit B (mix ρ θ s) = (1 - θ) * fit B s + θ * fit B ρ := by
  simp only [fit, mix, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The map sends mixtures with a fixed point to mixtures with it. -/
private theorem gmap_mix (hW : IsSel W B) (hρ : ρ ∈ smp ι) (hfix : gmap W B ρ = ρ) {s : ι → ℝ}
    (hs : s ∈ smp ι) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    gmap W B (mix ρ θ s) = mix ρ (θ * fit B ρ / fit B (mix ρ θ s)) (gmap W B s) := by
  have hm := fit_pos hW (mix_mem hs hρ h0 h1)
  have hs' := fit_pos hW hs
  have hr' := fit_pos hW hρ
  funext i
  have h2 : ∑ h, ρ h * W h i = ρ i * fit B ρ := by
    have := congrFun hfix i
    rwa [gmap, div_eq_iff hr'.ne'] at this
  have h3 : ∑ h, mix ρ θ s h * W h i =
      (1 - θ) * ∑ h, s h * W h i + θ * (ρ i * fit B ρ) := by
    rw [← h2]
    simp only [mix, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [gmap, h3]
  simp only [mix, gmap]
  have h4 := fit_mix (B := B) (ρ := ρ) s θ
  have h5 : 1 - θ * fit B ρ / fit B (mix ρ θ s) =
      (1 - θ) * fit B s / fit B (mix ρ θ s) := by
    rw [h4] at hm ⊢
    field_simp
    ring
  change _ = (1 - θ * fit B ρ / fit B (mix ρ θ s)) * _ + _
  rw [h5]
  field_simp

/-- `Rch W B ρ x t`: a finite path of the simplex goes from `ρ` to `t`, and the product of its
step weights is `x`. -/
private inductive Rch (W : ι → ι → ℝ) (B ρ : ι → ℝ) : ℝ → (ι → ℝ) → Prop
  | base : Rch W B ρ 1 ρ
  | step {x : ℝ} {s t : ι → ℝ} : Rch W B ρ x s → t ∈ smp ι →
      Rch W B ρ (x * wt (gmap W B s) t) t

private theorem Rch.mem (hρ : ρ ∈ smp ι) {x : ℝ} {t : ι → ℝ} (h : Rch W B ρ x t) :
    t ∈ smp ι := by
  cases h with
  | base => exact hρ
  | step _ ht => exact ht

private theorem Rch.bounds (hW : IsSel W B) (hρ : ρ ∈ smp ι) {x : ℝ} {t : ι → ℝ}
    (h : Rch W B ρ x t) : 0 ≤ x ∧ x ≤ 1 := by
  induction h with
  | base => exact ⟨zero_le_one, le_rfl⟩
  | @step x s t hs ht ih =>
    have hg := gmap_mem hW (hs.mem hρ)
    exact ⟨mul_nonneg ih.1 (wt_nonneg hg.1 ht.1),
      (mul_le_of_le_one_left (wt_nonneg hg.1 ht.1) ih.2).trans (wt_le_one hg ht)⟩

private theorem Rch.last (hfix : gmap W B ρ = ρ) {x : ℝ} {t : ι → ℝ} (h : Rch W B ρ x t) :
    ∃ x₀ s, Rch W B ρ x₀ s ∧ x = x₀ * wt (gmap W B s) t := by
  cases h with
  | base => exact ⟨1, ρ, .base, by rw [hfix, wt_self, one_mul]⟩
  | step hs _ => exact ⟨_, _, hs, rfl⟩

/-- Mixing a path with the fixed point does not decrease its weight. -/
private theorem Rch.mixed (hW : IsSel W B) (hρ : ρ ∈ smp ι) (hρ0 : ∀ i, 0 < ρ i)
    (hfix : gmap W B ρ = ρ) {x : ℝ} {t : ι → ℝ} (h : Rch W B ρ x t) :
    ∀ θ, 0 < θ → θ < 1 → ∃ x', x ≤ x' ∧ Rch W B ρ x' (mix ρ θ t) := by
  induction h with
  | base =>
    intro θ _ _
    refine ⟨1, le_rfl, ?_⟩
    have : mix ρ θ ρ = ρ := by
      funext i
      simp only [mix]
      ring
    rw [this]
    exact .base
  | @step x s t hs ht ih =>
    intro θ h0 h1
    have hsm := hs.mem hρ
    have hfs := fit_pos hW hsm
    have hfr := fit_pos hW hρ
    have h1' : 0 < 1 - θ := by linarith
    set D := (1 - θ) * fit B ρ + θ * fit B s with hD
    have hD0 : 0 < D := by positivity
    set τ := θ * fit B s / D with hτ
    have hτ0 : 0 < τ := by positivity
    have hτ1 : τ < 1 := by
      rw [hτ, div_lt_one hD0, hD]
      have : 0 < (1 - θ) * fit B ρ := by positivity
      linarith
    obtain ⟨x', hx', hr⟩ := ih τ hτ0 hτ1
    refine ⟨x' * wt (gmap W B (mix ρ τ s)) (mix ρ θ t), ?_,
      hr.step (mix_mem ht hρ h0.le h1.le)⟩
    have h2 : τ * fit B ρ / fit B (mix ρ τ s) = θ := by
      have h3 : fit B (mix ρ τ s) = fit B ρ * fit B s / D := by
        rw [fit_mix, hτ]
        field_simp
        rw [hD]
        ring
      rw [h3, hτ]
      field_simp
    rw [gmap_mix hW hρ hfix hsm hτ0.le hτ1.le, h2]
    have hg := gmap_mem hW hsm
    exact mul_le_mul hx' (wt_le_wt_mix hg ht hρ0 h0 h1) (wt_nonneg hg.1 ht.1)
      ((hs.bounds hW hρ).1.trans hx')

/-- The best weight of a path from `ρ` to `t`. -/
private noncomputable def val (W : ι → ι → ℝ) (B ρ t : ι → ℝ) : ℝ := sSup {x | Rch W B ρ x t}

private structure Hyp (W : ι → ι → ℝ) (B ρ : ι → ℝ) : Prop where
  sel : IsSel W B
  mem : ρ ∈ smp ι
  pos : ∀ i, 0 < ρ i
  fix : gmap W B ρ = ρ

private theorem Hyp.le_val (H : Hyp W B ρ) {x : ℝ} {t : ι → ℝ} (h : Rch W B ρ x t) :
    x ≤ val W B ρ t :=
  le_csSup ⟨1, fun _ hy ↦ (Rch.bounds H.sel H.mem hy).2⟩ h

private theorem Hyp.direct (H : Hyp W B ρ) {t : ι → ℝ} (ht : t ∈ smp ι) :
    Rch W B ρ (wt ρ t) t := by
  have := Rch.base (W := W) (B := B) (ρ := ρ) |>.step ht
  rwa [H.fix, one_mul] at this

private theorem Hyp.exists_lt (H : Hyp W B ρ) {t : ι → ℝ} (ht : t ∈ smp ι) {y : ℝ}
    (hy : y < val W B ρ t) : ∃ x, Rch W B ρ x t ∧ y < x := by
  obtain ⟨x, hx, h⟩ := exists_lt_of_lt_csSup ⟨_, H.direct ht⟩ hy
  exact ⟨x, hx, h⟩

private theorem Hyp.val_le_one (H : Hyp W B ρ) {t : ι → ℝ} (ht : t ∈ smp ι) :
    val W B ρ t ≤ 1 :=
  csSup_le ⟨_, H.direct ht⟩ fun _ hy ↦ (Rch.bounds H.sel H.mem hy).2

private theorem Hyp.exists_lower (H : Hyp W B ρ) :
    ∃ c > 0, ∀ t ∈ smp ι, c ≤ val W B ρ t := by
  obtain ⟨c, hc, h⟩ : ∃ c > 0, ∀ i, c ≤ ρ i := by
    rcases isEmpty_or_nonempty ι with h | h
    · exact ⟨1, one_pos, fun i ↦ h.elim i⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min ρ
      exact ⟨ρ i, H.pos i, hi⟩
  exact ⟨c, hc, fun t ht ↦ (le_wt hc.le h ht).trans (H.le_val (H.direct ht))⟩

private theorem Hyp.val_pos (H : Hyp W B ρ) {t : ι → ℝ} (ht : t ∈ smp ι) : 0 < val W B ρ t := by
  obtain ⟨c, hc, h⟩ := H.exists_lower
  exact hc.trans_le (h t ht)

private theorem Hyp.val_self (H : Hyp W B ρ) : val W B ρ ρ = 1 :=
  le_antisymm (H.val_le_one H.mem) (H.le_val .base)

private theorem Hyp.val_step (H : Hyp W B ρ) {s t : ι → ℝ} (hs : s ∈ smp ι) (ht : t ∈ smp ι) :
    val W B ρ s * wt (gmap W B s) t ≤ val W B ρ t := by
  have hw := wt_nonneg (gmap_mem H.sel hs).1 ht.1
  rcases hw.eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact (H.val_pos ht).le
  · rw [← le_div_iff₀ h]
    refine csSup_le ⟨_, H.direct hs⟩ fun x hx ↦ ?_
    rw [le_div_iff₀ h]
    exact H.le_val (Rch.step hx ht)

private theorem Hyp.val_mix (H : Hyp W B ρ) {s : ι → ℝ} (hs : s ∈ smp ι) {θ : ℝ} (h0 : 0 < θ)
    (h1 : θ < 1) : val W B ρ s ≤ val W B ρ (mix ρ θ s) := by
  refine csSup_le ⟨_, H.direct hs⟩ fun x hx ↦ ?_
  obtain ⟨x', hx', h⟩ := Rch.mixed H.sel H.mem H.pos H.fix hx θ h0 h1
  exact hx'.trans (H.le_val h)

/-- Bounds, uniform on the simplex, for the image of a mixture. -/
private theorem Hyp.exists_mix (H : Hyp W B ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ, 0 < θ ∧ θ < 1 ∧ ∃ δ > 0, ∀ s ∈ smp ι, ∀ i,
      (1 - ε) * gmap W B s i + δ ≤ gmap W B (mix ρ θ s) i := by
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simpa using H.mem.2
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min ρ
  obtain ⟨b, hb⟩ := Finite.exists_min B
  obtain ⟨M, hM⟩ := Finite.exists_max B
  have hb0 := H.sel.pos b
  have hM0 := H.sel.pos M
  have hfit : ∀ s ∈ smp ι, B b ≤ fit B s ∧ fit B s ≤ B M := by
    intro s hs
    constructor
    · calc B b = ∑ i, s i * B b := by rw [← Finset.sum_mul, hs.2, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hb i) (hs.1 i)
    · calc fit B s ≤ ∑ i, s i * B M :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hM i) (hs.1 i)
        _ = _ := by rw [← Finset.sum_mul, hs.2, one_mul]
  set θ := min (1 / 2) (ε * B b / B M) with hθ
  have h0 : 0 < θ := lt_min (by norm_num) (by positivity)
  have h1 : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨θ, h0, h1, θ * B b / B M * ρ i₀, mul_pos (by positivity) (H.pos i₀), fun s hs i ↦ ?_⟩
  have hm := mix_mem hs H.mem h0.le h1.le
  rw [gmap_mix H.sel H.mem H.fix hs h0.le h1.le]
  set θ' := θ * fit B ρ / fit B (mix ρ θ s) with hθ'
  have hfm := fit_pos H.sel hm
  have h2 : θ' ≤ ε := by
    rw [hθ', div_le_iff₀ hfm]
    calc θ * fit B ρ ≤ ε * B b / B M * B M :=
          mul_le_mul (min_le_right _ _) (hfit ρ H.mem).2 (fit_pos H.sel H.mem).le (by positivity)
      _ = ε * B b := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hfit _ hm).1 hε.le
  have h3 : θ * B b / B M ≤ θ' := by
    rw [hθ', div_le_div_iff₀ hM0 hfm]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hfit ρ H.mem).1 h0.le) (hfit _ hm).2 hfm.le
      (mul_nonneg h0.le (fit_pos H.sel H.mem).le)
  have h4 : 0 ≤ θ' := le_trans (by positivity) h3
  simp only [mix]
  have h5 := mul_le_mul_of_nonneg_right (by linarith : 1 - ε ≤ 1 - θ') ((gmap_mem H.sel hs).1 i)
  have h6 := mul_le_mul h3 (hi₀ i) (H.pos i₀).le h4
  linarith

/-- The value function is stable under small perturbations of the step law. -/
private theorem Hyp.val_perturb (H : Hyp W B ρ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ δ > 0, ∀ s ∈ smp ι, ∀ p ∈ smp ι, ∀ t ∈ smp ι, (∀ i, |p i - gmap W B s i| ≤ δ) →
      (1 - ε) * val W B ρ s * wt p t ≤ val W B ρ t := by
  obtain ⟨θ, h0, h1, δ, hδ, h⟩ := H.exists_mix hε
  refine ⟨δ, hδ, fun s hs p hp t ht hps ↦ ?_⟩
  have hm := mix_mem hs H.mem h0.le h1.le
  have h2 : (1 - ε) * wt p t ≤ wt (gmap W B (mix ρ θ s)) t := by
    refine mul_wt_le (by linarith) hp.1 ht fun i ↦ (le_trans ?_ (h s hs i))
    have := (abs_le.mp (hps i)).2
    nlinarith
  calc (1 - ε) * val W B ρ s * wt p t = val W B ρ s * ((1 - ε) * wt p t) := by ring
    _ ≤ val W B ρ (mix ρ θ s) * wt (gmap W B (mix ρ θ s)) t :=
      mul_le_mul (H.val_mix hs h0 h1) h2 (mul_nonneg (by linarith) (wt_nonneg hp.1 ht.1))
        (H.val_pos hm).le
    _ ≤ _ := H.val_step hm ht

private theorem Hyp.continuousOn_val (H : Hyp W B ρ) : ContinuousOn (val W B ρ) (smp ι) := by
  intro t₀ ht₀
  rw [ContinuousWithinAt, tendsto_order]
  constructor
  · intro y hy
    obtain ⟨x, hx, hyx⟩ := H.exists_lt ht₀ hy
    obtain ⟨x₀, s, hs, rfl⟩ := hx.last H.fix
    have hsm := hs.mem H.mem
    have hx₀ := hs.bounds H.sel H.mem
    have hw1 := wt_le_one (gmap_mem H.sel hsm) ht₀
    have hw0 := wt_nonneg (gmap_mem H.sel hsm).1 ht₀.1
    set ε := x₀ * wt (gmap W B s) t₀ - y with hε
    have hε0 : 0 < ε := by linarith
    obtain ⟨θ, h0, h1, δ, hδ, h⟩ := H.exists_mix (half_pos hε0)
    have hm := mix_mem hsm H.mem h0.le h1.le
    have hgm := gmap_mem H.sel hm
    have hpos : 0 < ε / 2 ∨ True := Or.inr trivial
    obtain ⟨x', hx', hr⟩ := hs.mixed H.sel H.mem H.pos H.fix θ h0 h1
    have hgpos : ∀ i, 0 < gmap W B (mix ρ θ s) i := by
      intro i
      rw [gmap_mix H.sel H.mem H.fix hsm h0.le h1.le]
      have hfm := fit_pos H.sel hm
      have hfr := fit_pos H.sel H.mem
      have hfs := fit_pos H.sel hsm
      have h2 : θ * fit B ρ / fit B (mix ρ θ s) ≤ 1 := by
        rw [div_le_one hfm, fit_mix]
        have : 0 ≤ (1 - θ) * fit B s := mul_nonneg (by linarith) hfs.le
        linarith
      have h3 : 0 < θ * fit B ρ / fit B (mix ρ θ s) := by positivity
      have h4 := mul_nonneg (by linarith : 0 ≤ 1 - θ * fit B ρ / fit B (mix ρ θ s))
        ((gmap_mem H.sel hsm).1 i)
      have h5 := mul_pos h3 (H.pos i)
      exact add_pos_of_nonneg_of_pos h4 h5
    have hw2 : wt (gmap W B s) t₀ - ε / 2 ≤ wt (gmap W B (mix ρ θ s)) t₀ := by
      by_cases hc : 0 ≤ 1 - ε / 2
      · have h2 := mul_wt_le hc (gmap_mem H.sel hsm).1 ht₀ (p' := gmap W B (mix ρ θ s))
          fun i ↦ by linarith [h s hsm i]
        nlinarith
      · push Not at hc
        linarith [wt_nonneg hgm.1 ht₀.1]
    have hlim := ((continuousOn_wt hgpos) t₀ ht₀).const_smul x'
    have h6 : y < x' • wt (gmap W B (mix ρ θ s)) t₀ := by
      rw [smul_eq_mul]
      have h7 : x₀ * wt (gmap W B (mix ρ θ s)) t₀ ≤ x' * wt (gmap W B (mix ρ θ s)) t₀ :=
        mul_le_mul_of_nonneg_right hx' (wt_nonneg hgm.1 ht₀.1)
      nlinarith
    filter_upwards [hlim.eventually (lt_mem_nhds h6), self_mem_nhdsWithin] with t ht hts
    exact ht.trans_le (H.le_val (hr.step hts))
  · intro y hy
    set ε := (y - val W B ρ t₀) / 2 with hε
    have hε0 : 0 < ε := by linarith
    filter_upwards [eventually_wt_le ht₀ hε0, self_mem_nhdsWithin] with t ht hts
    refine lt_of_le_of_lt (csSup_le ⟨_, H.direct hts⟩ fun x hx ↦ ?_)
      (by linarith : val W B ρ t₀ + ε < y)
    obtain ⟨x₀, s, hs, rfl⟩ := hx.last H.fix
    have hsm := hs.mem H.mem
    have hx₀ := hs.bounds H.sel H.mem
    have h1 := mul_le_mul_of_nonneg_left (ht _ (gmap_mem H.sel hsm)) hx₀.1
    have h2 := H.le_val (hs.step ht₀)
    nlinarith

end Potential

/-! ### A potential with strict increments -/

section Flat

/-- A monotone `1`-Lipschitz function on the half-line that is constant near finitely many
points. -/
private theorem exists_flat (Z : Finset ℝ) {r : ℝ} (hr : 0 < r) : ∃ χ : ℝ → ℝ, Monotone χ ∧
    (∀ u v, 0 ≤ u → u ≤ v → χ v - χ u ≤ v - u) ∧
    (∀ z ∈ Z, ∀ u v, |u - z| ≤ r → |v - z| ≤ r → χ u = χ v) ∧
    (∀ u, 0 ≤ u → u - 2 * r * Z.card ≤ χ u) ∧ χ 0 = 0 := by
  set F : Set ℝ := ⋃ z ∈ Z, Set.Icc (z - r) (z + r) with hF
  have hfin : ∀ u : ℝ, volume (Set.Ioc 0 u \ F) ≠ ⊤ := fun u ↦
    ((measure_mono Set.sdiff_subset).trans_lt measure_Ioc_lt_top).ne
  have hFfin : volume F ≠ ⊤ := by
    refine ((measure_biUnion_finset_le Z _).trans_lt ?_).ne
    exact ENNReal.sum_lt_top.mpr fun z _ ↦ measure_Icc_lt_top
  have hmono : Monotone fun u : ℝ ↦ volume.real (Set.Ioc 0 u \ F) := fun u v huv ↦
    measureReal_mono (Set.sdiff_subset_sdiff_left (Set.Ioc_subset_Ioc_right huv)) (hfin v)
  refine ⟨fun u ↦ volume.real (Set.Ioc 0 u \ F), hmono, fun u v hu huv ↦ ?_,
    fun z hz ↦ ?_, fun u hu ↦ ?_, by simp⟩
  · have h1 : Set.Ioc 0 v \ F ⊆ (Set.Ioc 0 u \ F) ∪ Set.Ioc u v := by
      rintro x ⟨⟨h0, h1⟩, h2⟩
      by_cases h : x ≤ u
      · exact Or.inl ⟨⟨h0, h⟩, h2⟩
      · exact Or.inr ⟨not_le.mp h, h1⟩
    have h2 := (measureReal_mono h1 (by
      exact (measure_union_lt_top (hfin u).lt_top measure_Ioc_lt_top).ne)).trans
      (measureReal_union_le _ _)
    rw [Real.volume_real_Ioc_of_le huv] at h2
    simp only
    linarith
  · have key : ∀ u v, u ≤ v → |u - z| ≤ r → |v - z| ≤ r →
        volume.real (Set.Ioc 0 v \ F) ≤ volume.real (Set.Ioc 0 u \ F) := by
      intro u v _ hu hv
      refine measureReal_mono ?_ (hfin u)
      rintro x ⟨⟨h0, h1⟩, h2⟩
      refine ⟨⟨h0, ?_⟩, h2⟩
      by_contra h
      refine h2 (Set.mem_biUnion hz ⟨?_, ?_⟩)
      · linarith [(abs_le.mp hu).1, not_le.mp h]
      · linarith [(abs_le.mp hv).2]
    intro u v hu hv
    rcases le_total u v with h | h
    · exact le_antisymm (hmono h) (key u v h hu hv)
    · exact le_antisymm (key v u h hv hu) (hmono h)
  · have h1 : Set.Ioc 0 u ⊆ (Set.Ioc 0 u \ F) ∪ F := fun x hx ↦ by
      by_cases h : x ∈ F
      · exact Or.inr h
      · exact Or.inl ⟨hx, h⟩
    have h2 := (measureReal_mono h1
      (measure_union_lt_top (hfin u).lt_top hFfin.lt_top).ne).trans (measureReal_union_le _ _)
    have h3 : volume.real F ≤ 2 * r * Z.card := by
      refine (measureReal_biUnion_finset_le Z _).trans ?_
      have : ∀ z ∈ Z, volume.real (Set.Icc (z - r) (z + r)) = 2 * r := fun z _ ↦ by
        rw [Real.volume_real_Icc_of_le (by linarith)]
        ring
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
      linarith
    rw [Real.volume_real_Ioc_of_le hu] at h2
    simp only
    linarith

variable {ι : Type*} [Fintype ι] {W : ι → ι → ℝ} {B ρ : ι → ℝ}

/-- The cost `-log` of the best weight. -/
private noncomputable def pot (W : ι → ι → ℝ) (B ρ s : ι → ℝ) : ℝ := -Real.log (val W B ρ s)

private theorem Hyp.pot_nonneg (H : Hyp W B ρ) {s : ι → ℝ} (hs : s ∈ smp ι) :
    0 ≤ pot W B ρ s :=
  neg_nonneg.mpr (Real.log_nonpos (H.val_pos hs).le (H.val_le_one hs))

private theorem Hyp.continuousOn_pot (H : Hyp W B ρ) : ContinuousOn (pot W B ρ) (smp ι) :=
  (H.continuousOn_val.log fun _ hs ↦ (H.val_pos hs).ne').neg

private theorem Hyp.exists_pot_le (H : Hyp W B ρ) : ∃ C > 0, ∀ s ∈ smp ι, pot W B ρ s ≤ C := by
  obtain ⟨c, hc, h⟩ := H.exists_lower
  refine ⟨|Real.log c| + 1, by positivity, fun s hs ↦ ?_⟩
  have h1 := Real.log_le_log hc (h s hs)
  have h2 := neg_abs_le (Real.log c)
  simp only [pot]
  linarith

private theorem Hyp.pot_step (H : Hyp W B ρ) {ω : ℝ} (hω : 0 < ω) :
    ∃ δ > 0, ∀ s ∈ smp ι, ∀ p ∈ smp ι, ∀ t ∈ smp ι, (∀ i, |p i - gmap W B s i| ≤ δ) →
      0 < wt p t → pot W B ρ t ≤ pot W B ρ s - Real.log (wt p t) + ω := by
  have h1 : Real.exp (-ω) < 1 := by
    simpa using Real.exp_lt_exp.mpr (by linarith : -ω < 0)
  obtain ⟨δ, hδ, h⟩ := H.val_perturb (ε := 1 - Real.exp (-ω)) (by linarith)
    (by linarith [Real.exp_pos (-ω)])
  refine ⟨δ, hδ, fun s hs p hp t ht hps hw ↦ ?_⟩
  have h2 := h s hs p hp t ht hps
  have hv := H.val_pos hs
  have h3 := Real.log_le_log (by rw [sub_sub_cancel]; positivity) h2
  rw [sub_sub_cancel, Real.log_mul (by positivity) hw.ne', Real.log_mul (Real.exp_pos _).ne' hv.ne',
    Real.log_exp] at h3
  simp only [pot]
  linarith

private theorem Hyp.pot_gmap (H : Hyp W B ρ) {s : ι → ℝ} (hs : s ∈ smp ι) :
    pot W B ρ (gmap W B s) ≤ pot W B ρ s := by
  have h := H.val_step hs (gmap_mem H.sel hs)
  rw [wt_self, mul_one] at h
  exact neg_le_neg (Real.log_le_log (H.val_pos hs) h)

private theorem Hyp.pot_iterate (H : Hyp W B ρ) {s : ι → ℝ} (hs : s ∈ smp ι) :
    Antitone fun n ↦ pot W B ρ ((gmap W B)^[n] s) :=
  antitone_nat_of_succ_le fun n ↦ by
    rw [Function.iterate_succ_apply']
    exact H.pot_gmap (iterate_gmap_mem H.sel hs n)

private theorem Hyp.iterate_fix (H : Hyp W B ρ) (n : ℕ) : (gmap W B)^[n] ρ = ρ :=
  Function.iterate_fixed H.fix n

private theorem Hyp.pot_self (H : Hyp W B ρ) : pot W B ρ ρ = 0 := by
  simp [pot, H.val_self]

/-- Away from the values at the limit points, a bounded number of steps decreases the cost. -/
private theorem Hyp.exists_strict (H : Hyp W B ρ) {S : Set (ι → ℝ)}
    (hlim : ∀ s ∈ smp ι, ∃ x ∈ S, Tendsto (fun n ↦ (gmap W B)^[n] s) atTop (𝓝 x)) {r : ℝ}
    (hr : 0 < r) : ∃ M : ℕ, ∀ s ∈ smp ι,
      (∀ x ∈ S, x ∈ smp ι → r ≤ |pot W B ρ s - pot W B ρ x|) →
      pot W B ρ ((gmap W B)^[M] s) ≤ pot W B ρ s - r / 2 := by
  suffices h : ∃ M : ℕ, ∀ s ∈ smp ι, s ∈ smp ι →
      (∀ x ∈ S, x ∈ smp ι → r ≤ |pot W B ρ s - pot W B ρ x|) →
      pot W B ρ ((gmap W B)^[M] s) ≤ pot W B ρ s - r / 2 by
    obtain ⟨M, hM⟩ := h
    exact ⟨M, fun s hs ↦ hM s hs hs⟩
  refine isCompact_smp.induction_on (p := fun A ↦ ∃ M : ℕ, ∀ s ∈ A, s ∈ smp ι →
      (∀ x ∈ S, x ∈ smp ι → r ≤ |pot W B ρ s - pot W B ρ x|) →
      pot W B ρ ((gmap W B)^[M] s) ≤ pot W B ρ s - r / 2) ⟨0, by simp⟩
    (fun A A' h ⟨M, hM⟩ ↦ ⟨M, fun s hs ↦ hM s (h hs)⟩) ?_ ?_
  · rintro A A' ⟨M, hM⟩ ⟨M', hM'⟩
    refine ⟨max M M', fun s hs hsm hfar ↦ ?_⟩
    rcases hs with hs | hs
    · exact (H.pot_iterate hsm (le_max_left _ _)).trans (hM s hs hsm hfar)
    · exact (H.pot_iterate hsm (le_max_right _ _)).trans (hM' s hs hsm hfar)
  · intro s₀ hs₀
    obtain ⟨x, hxS, hx⟩ := hlim s₀ hs₀
    have hxm : x ∈ smp ι := isCompact_smp.isClosed.mem_of_tendsto hx
      (Eventually.of_forall fun n ↦ iterate_gmap_mem H.sel hs₀ n)
    have hV := H.continuousOn_pot
    have h1 : Tendsto (fun n ↦ pot W B ρ ((gmap W B)^[n] s₀)) atTop (𝓝 (pot W B ρ x)) :=
      (hV x hxm).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hx, Eventually.of_forall fun n ↦ iterate_gmap_mem H.sel hs₀ n⟩)
    have h2 : pot W B ρ x ≤ pot W B ρ s₀ := (H.pot_iterate hs₀).le_of_tendsto h1 0
    by_cases hc : pot W B ρ s₀ - pot W B ρ x < 3 / 4 * r
    · refine ⟨{s | |pot W B ρ s - pot W B ρ x| < r}, ?_, 0, fun s hs _ hfar ↦
        absurd (hfar x hxS hxm) (not_le.mpr hs)⟩
      have h3 : ContinuousWithinAt (fun s ↦ |pot W B ρ s - pot W B ρ x|) (smp ι) s₀ :=
        ((hV s₀ hs₀).sub continuousWithinAt_const).abs
      refine h3.eventually (gt_mem_nhds ?_)
      change |pot W B ρ s₀ - pot W B ρ x| < r
      rw [abs_of_nonneg (by linarith)]
      linarith
    · push Not at hc
      obtain ⟨M, hM⟩ := (h1.eventually (gt_mem_nhds
        (by linarith : pot W B ρ x < pot W B ρ s₀ - r / 2))).exists
      refine ⟨{s | pot W B ρ ((gmap W B)^[M] s) < pot W B ρ s - r / 2}, ?_, M,
        fun s hs _ _ ↦ (Set.mem_ofPred_eq ▸ hs).le⟩
      have h3 : ContinuousWithinAt (fun s ↦ pot W B ρ ((gmap W B)^[M] s)) (smp ι) s₀ :=
        (hV.comp (continuousOn_iterate_gmap H.sel M)
          fun s hs ↦ iterate_gmap_mem H.sel hs M) s₀ hs₀
      exact h3.eventually_lt ((hV s₀ hs₀).sub continuousWithinAt_const) hM

private theorem flat_far {χ : ℝ → ℝ} (hm : Monotone χ)
    (hl : ∀ u v, 0 ≤ u → u ≤ v → χ v - χ u ≤ v - u) {u v I η : ℝ} (hu : 0 ≤ u)
    (h : v ≤ u + I - η) : χ v ≤ max (χ u) (χ u + I - η) := by
  rcases le_total v u with h6 | h6
  · exact (hm h6).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    linarith [hl _ _ hu h6]

private theorem flat_near {χ : ℝ → ℝ} (hm : Monotone χ)
    (hl : ∀ u v, 0 ≤ u → u ≤ v → χ v - χ u ≤ v - u) {u v I η z r : ℝ}
    (hf : ∀ u v, |u - z| ≤ 5 * r → |v - z| ≤ 5 * r → χ u = χ v) (hz : 0 ≤ z) (hr : 0 < r)
    (hη : η ≤ r) (hu : |u - z| ≤ 2 * r) (h : v ≤ u + I + η + r) :
    χ v ≤ max (χ u) (χ u + I - η) := by
  have h9 : χ (z + 5 * r) = χ u := by
    refine hf _ _ ?_ (hu.trans (by linarith))
    rw [add_sub_cancel_left, abs_of_pos (by positivity)]
  rcases le_total v (z + 5 * r) with h7 | h7
  · exact (hm h7).trans (h9.le.trans (le_max_left _ _))
  · refine le_trans ?_ (le_max_right _ _)
    have h8 := hl _ _ (by linarith) h7
    linarith [(abs_le.mp hu).2]

private theorem near_bound {v x r c e : ℝ} (h : -r < v - x ∧ v - x < r) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1 / 2) (he0 : 0 ≤ e) (her : e ≤ r) :
    |(1 - c) * v + e - (1 - c) * x| ≤ 2 * r := by
  have h1 := mul_le_mul_of_nonneg_left h.1.le (by linarith : 0 ≤ 1 - c)
  have h2 := mul_le_mul_of_nonneg_left h.2.le (by linarith : 0 ≤ 1 - c)
  have h3 : 0 ≤ c * r := mul_nonneg hc0 (he0.trans her)
  rw [abs_le]
  constructor <;> linarith

/-- A potential on the simplex, close to the cost from below, such that any positive increase
along a step of the perturbed dynamics is at most the step cost minus a positive constant `η`. -/
private theorem Hyp.exists_potential (H : Hyp W B ρ) {S : Set (ι → ℝ)} (hS : S.Finite)
    (hlim : ∀ s ∈ smp ι, ∃ x ∈ S, Tendsto (fun n ↦ (gmap W B)^[n] s) atTop (𝓝 x)) {ε : ℝ}
    (hε : 0 < ε) : ∃ Θ : (ι → ℝ) → ℝ, ∃ η > 0, ∃ δ > 0, ∃ r > 0,
      (∀ s ∈ smp ι, 0 ≤ Θ s ∧ pot W B ρ s - ε ≤ Θ s) ∧
      (∀ s ∈ smp ι, (∀ i, |s i - ρ i| ≤ r) → Θ s = 0) ∧
      ∀ s ∈ smp ι, ∀ p ∈ smp ι, ∀ t ∈ smp ι, (∀ i, |p i - gmap W B s i| ≤ δ) → 0 < wt p t →
        Θ t ≤ max (Θ s) (Θ s - Real.log (wt p t) - η) := by
  classical
  obtain ⟨C, hC, hVC⟩ := H.exists_pot_le
  have hVc := H.continuousOn_pot
  set V := pot W B ρ with hV
  set G := gmap W B with hG
  have hρS : ρ ∈ S := by
    obtain ⟨x, hx, h⟩ := hlim ρ H.mem
    have h1 : Tendsto (fun _ : ℕ ↦ ρ) atTop (𝓝 x) := h.congr fun n ↦ H.iterate_fix n
    rwa [tendsto_nhds_unique tendsto_const_nhds h1]
  set ε₁ := min (1 / 2) (ε / (2 * C)) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min (by norm_num) (by positivity)
  have hε₁1 : ε₁ ≤ 1 / 2 := min_le_left _ _
  have hε₁C : ε₁ * C ≤ ε / 2 := by
    calc ε₁ * C ≤ ε / (2 * C) * C := mul_le_mul_of_nonneg_right (min_le_right _ _) hC.le
      _ = ε / 2 := by field_simp
  set Z : Finset ℝ := hS.toFinset.image fun x ↦ (1 - ε₁) * V x with hZ
  set r := ε / (20 * (Z.card + 1)) with hr
  have hr0 : 0 < r := by positivity
  have hrZ : 2 * (5 * r) * Z.card ≤ ε / 2 := by
    rw [hr]
    have : (0 : ℝ) ≤ Z.card := Nat.cast_nonneg _
    field_simp
    nlinarith
  obtain ⟨χ, hχm, hχl, hχf, hχb, hχ0⟩ := exists_flat Z (r := 5 * r) (by positivity)
  obtain ⟨M₀, hM₀⟩ := H.exists_strict hlim hr0
  set M := M₀ + 1 with hM
  have hstrict : ∀ s ∈ smp ι, (∀ x ∈ S, x ∈ smp ι → r ≤ |V s - V x|) →
      V (G^[M] s) ≤ V s - r / 2 := fun s hs hfar ↦
    (H.pot_iterate hs (Nat.le_succ M₀)).trans (hM₀ s hs hfar)
  have hM1 : (0 : ℝ) < M := by positivity
  -- the time average of the cost along the orbit
  set T : (ι → ℝ) → ℝ := fun s ↦ (∑ i ∈ Finset.range M, V (G^[i] s)) / M with hT
  have hTc : ContinuousOn T (smp ι) :=
    (continuousOn_finsetSum _ fun i _ ↦ hVc.comp (continuousOn_iterate_gmap H.sel i)
      fun s hs ↦ iterate_gmap_mem H.sel hs i).div_const _
  have hT0 : ∀ s ∈ smp ι, 0 ≤ T s := fun s hs ↦
    div_nonneg (Finset.sum_nonneg fun i _ ↦ H.pot_nonneg (iterate_gmap_mem H.sel hs i)) hM1.le
  have hTC : ∀ s ∈ smp ι, T s ≤ C := fun s hs ↦ by
    rw [hT, div_le_iff₀ hM1]
    calc _ ≤ ∑ _i ∈ Finset.range M, C :=
          Finset.sum_le_sum fun i _ ↦ hVC _ (iterate_gmap_mem H.sel hs i)
      _ = _ := by simp; ring
  have hTG : ∀ s, T (G s) = T s - (V s - V (G^[M] s)) / M := by
    intro s
    simp only [hT, ← Function.iterate_succ_apply]
    rw [← sub_div]
    congr 1
    have h1 := Finset.sum_range_succ (fun i ↦ V (G^[i] s)) M
    have h2 := Finset.sum_range_succ' (fun i ↦ V (G^[i] s)) M
    simp only [Function.iterate_zero, id_eq] at h2
    linarith
  set h' := r / 2 / M with hh'
  have hh'0 : 0 < h' := by positivity
  obtain ⟨β₀, hβ₀, hTu⟩ : ∃ β₀ > 0, ∀ s ∈ smp ι, ∀ t ∈ smp ι, (∀ i, |s i - t i| ≤ β₀) →
      |T s - T t| ≤ h' / 2 := by
    have := isCompact_smp.uniformContinuousOn_of_continuous hTc
    rw [Metric.uniformContinuousOn_iff_le] at this
    obtain ⟨β₀, hβ₀, h⟩ := this (h' / 2) (by positivity)
    exact ⟨β₀, hβ₀, fun s hs t ht hst ↦ h s hs t ht ((dist_pi_le_iff hβ₀.le).mpr hst)⟩
  set β := β₀ ^ 2 / 16 with hβ
  have hβ0 : 0 < β := by positivity
  set ε₂ := min r (ε₁ * β / 2) / C with hε₂
  have hε₂0 : 0 < ε₂ := div_pos (lt_min hr0 (by positivity)) hC
  have hε₂C : ε₂ * C = min r (ε₁ * β / 2) := by
    rw [hε₂]
    field_simp
  have hε₂r : ε₂ * C ≤ r := hε₂C.trans_le (min_le_left _ _)
  have hε₂β : ε₂ * C ≤ ε₁ * β / 2 := hε₂C.trans_le (min_le_right _ _)
  set η := min (ε₁ * β / 4) (min (ε₂ * h' / 4) r) with hη
  have hη0 : 0 < η := lt_min (by positivity) (lt_min (by positivity) hr0)
  have hη1 : η ≤ ε₁ * β / 4 := min_le_left _ _
  have hη2 : η ≤ ε₂ * h' / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hη3 : η ≤ r := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨δ₀, hδ₀, hVs⟩ := H.pot_step hη0
  set U : (ι → ℝ) → ℝ := fun s ↦ (1 - ε₁) * V s + ε₂ * T s with hU
  have hU0 : ∀ s ∈ smp ι, 0 ≤ U s := fun s hs ↦
    add_nonneg (mul_nonneg (by linarith) (H.pot_nonneg hs)) (mul_nonneg hε₂0.le (hT0 s hs))
  have hUc : ContinuousOn U (smp ι) :=
    (continuousOn_const.mul hVc).add (continuousOn_const.mul hTc)
  have hVρ : V ρ = 0 := H.pot_self
  have hUρ : U ρ = 0 := by
    simp only [hU, hT, hG, H.iterate_fix, hVρ]
    simp
  obtain ⟨r', hr', hUr⟩ : ∃ r' > 0, ∀ s ∈ smp ι, (∀ i, |s i - ρ i| ≤ r') → |U s| ≤ 5 * r := by
    obtain ⟨r', hr', h⟩ := Metric.continuousWithinAt_iff.mp (hUc ρ H.mem) (5 * r) (by positivity)
    refine ⟨r' / 2, by positivity, fun s hs hsr ↦ ?_⟩
    have := h hs (lt_of_le_of_lt ((dist_pi_le_iff (by positivity)).mpr hsr) (by linarith))
    rw [hUρ, Real.dist_eq, sub_zero] at this
    exact this.le
  refine ⟨fun s ↦ χ (U s), η, hη0, min δ₀ (β₀ / 2), lt_min hδ₀ (by positivity), r', hr',
    fun s hs ↦ ⟨?_, ?_⟩, fun s hs hsr ↦ ?_, fun s hs p hp t ht hps hw ↦ ?_⟩
  · rw [← hχ0]
    exact hχm (hU0 s hs)
  · have h1 := hχb (U s) (hU0 s hs)
    have h2 := mul_nonneg hε₂0.le (hT0 s hs)
    have h3 := mul_le_mul_of_nonneg_left (hVC s hs) hε₁0.le
    have h4 : U s = (1 - ε₁) * V s + ε₂ * T s := rfl
    simp only
    linarith
  · have hz : (1 - ε₁) * V ρ ∈ Z :=
      Finset.mem_image_of_mem (fun x ↦ (1 - ε₁) * V x) (hS.mem_toFinset.mpr hρS)
    rw [hVρ, mul_zero] at hz
    simp only
    rw [hχf 0 hz (U s) 0 (by simpa using hUr s hs hsr) (by simpa using hr0.le), hχ0]
  · set I := -Real.log (wt p t) with hI
    have hI0 : 0 ≤ I := neg_nonneg.mpr (Real.log_nonpos hw.le (wt_le_one hp ht))
    have hVI : V t ≤ V s + I + η := by
      have := hVs s hs p hp t ht (fun i ↦ (hps i).trans (min_le_left _ _)) hw
      linarith
    have hTt := hTC t ht
    have hTs := hT0 s hs
    have hUt : U t = (1 - ε₁) * V t + ε₂ * T t := rfl
    have hUs : U s = (1 - ε₁) * V s + ε₂ * T s := rfl
    have h1 : (1 - ε₁) * V t ≤ (1 - ε₁) * V s + (1 - ε₁) * I + η := by
      have h2 := mul_le_mul_of_nonneg_left hVI (by linarith : (0 : ℝ) ≤ 1 - ε₁)
      nlinarith [mul_pos hε₁0 hη0]
    have h2 : ε₂ * T t ≤ ε₂ * C := mul_le_mul_of_nonneg_left hTt hε₂0.le
    have h3 : 0 ≤ ε₂ * T s := mul_nonneg hε₂0.le hTs
    have h4 : 0 ≤ ε₁ * I := mul_nonneg hε₁0.le hI0
    simp only
    by_cases hfar : ∀ x ∈ S, x ∈ smp ι → r ≤ |V s - V x|
    · have h5 : U t ≤ U s + I - η := by
        by_cases hIβ : β ≤ I
        · have h6 := mul_le_mul_of_nonneg_left hIβ hε₁0.le
          rw [hUt, hUs]
          linarith
        · push Not at hIβ
          have h6 : ∀ i, |t i - G s i| ≤ β₀ := by
            intro i
            have h7 := Real.log_le_log hw (wt_le_exp hp ht i)
            rw [Real.log_exp] at h7
            have h8 : |p i - t i| ≤ β₀ / 2 := by
              refine abs_le_of_sq_le_sq ?_ (by positivity)
              rw [hβ] at hIβ
              linarith
            have h9 := (hps i).trans (min_le_right _ _)
            calc |t i - G s i| ≤ |t i - p i| + |p i - G s i| := abs_sub_le _ _ _
              _ ≤ _ := by rw [abs_sub_comm]; linarith
          have h7 := (abs_le.mp (hTu t ht _ (gmap_mem H.sel hs) h6)).2
          have h8 := hTG s
          have h9 : h' ≤ (V s - V (G^[M] s)) / M :=
            div_le_div_of_nonneg_right (by linarith [hstrict s hs hfar]) hM1.le
          have h10 : ε₂ * T t ≤ ε₂ * T s - ε₂ * h' / 2 := by
            have : T t ≤ T s - h' / 2 := by
              change T t - T (G s) ≤ _ at h7
              linarith
            have := mul_le_mul_of_nonneg_left this hε₂0.le
            linarith
          rw [hUt, hUs]
          linarith
      have h6 := flat_far hχm hχl (hU0 s hs) h5
      simpa only [hI, sub_eq_add_neg] using h6
    · push Not at hfar
      obtain ⟨x, hxS, hxm, hx⟩ := hfar
      have hz : (1 - ε₁) * V x ∈ Z :=
        Finset.mem_image_of_mem (fun x ↦ (1 - ε₁) * V x) (hS.mem_toFinset.mpr hxS)
      set z := (1 - ε₁) * V x with hzdef
      have hVx := H.pot_nonneg hxm
      have hz0 : 0 ≤ z := mul_nonneg (by linarith) hVx
      have h5 : ε₂ * T s ≤ ε₂ * C := mul_le_mul_of_nonneg_left (hTC s hs) hε₂0.le
      obtain ⟨hx1, hx2⟩ := abs_lt.mp hx
      have h6 : |U s - z| ≤ 2 * r := near_bound (abs_lt.mp hx) hε₁0.le hε₁1 h3 (h5.trans hε₂r)
      have h7 : U t ≤ U s + I + η + r := by
        rw [hUt, hUs]
        linarith
      have h8 := flat_near hχm hχl (hχf z hz) hz0 hr0 hη3 h6 h7
      simpa only [hI, sub_eq_add_neg] using h8

end Flat

/-! ### Expectations under the multinomial transition law -/

section Multi

open MathlibExt.InformationTheory.MethodOfTypes

variable {ℓ m : ℕ}

private noncomputable instance instFintypeOccupancy : Fintype (Occupancy ℓ m) :=
  Fintype.ofInjective (fun (o : Occupancy ℓ m) (b : Fin (ℓ + 1)) ↦
    (⟨o.1 b, Nat.lt_succ_of_le (by
      calc o.1 b ≤ ∑ i, o.1 i := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ b)
        _ = m := o.2)⟩ : Fin (m + 1))) fun o o' h ↦ Subtype.ext (funext fun b ↦ by
      simpa using congrFun h b)

/-- The occupancy vector of a sequence of classes. -/
private def occ (f : Fin m → Fin (ℓ + 1)) : Occupancy ℓ m :=
  ⟨fun b ↦ (seqType f : Multiset (Fin (ℓ + 1))).count b, sum_count _⟩

private theorem exists_sym (o : Occupancy ℓ m) :
    ∃ s : Sym (Fin (ℓ + 1)) m, ∀ b, (s : Multiset (Fin (ℓ + 1))).count b = o.1 b := by
  refine ⟨⟨∑ b, Multiset.replicate (o.1 b) b, ?_⟩, fun b ↦ ?_⟩
  · rw [Multiset.card_sum]
    simpa using o.2
  · simp [Multiset.count_sum', Multiset.count_replicate]

private theorem occ_eq_iff {o : Occupancy ℓ m} {s : Sym (Fin (ℓ + 1)) m}
    (hs : ∀ b, (s : Multiset (Fin (ℓ + 1))).count b = o.1 b) (f : Fin m → Fin (ℓ + 1)) :
    occ f = o ↔ f ∈ typeClass s := by
  rw [mem_typeClass]
  constructor
  · intro h
    apply Subtype.ext
    ext b
    have := congrFun (congrArg Subtype.val h) b
    exact this.trans (hs b).symm
  · intro h
    apply Subtype.ext
    funext b
    rw [← hs b, ← h]
    rfl

private theorem multinomial_eq_iidProb (p : Fin (ℓ + 1) → ℝ) {o : Occupancy ℓ m}
    {s : Sym (Fin (ℓ + 1)) m} (hs : ∀ b, (s : Multiset (Fin (ℓ + 1))).count b = o.1 b) :
    (Nat.multinomial Finset.univ o.1 : ℝ) * ∏ h, p h ^ o.1 h = iidProb p (typeClass s) := by
  rw [iidProb_typeClass]
  simp only [hs]
  congr 1
  have h1 := card_typeClass_mul_prod_factorial s
  have h2 := Nat.multinomial_spec Finset.univ o.1
  simp only [hs] at h1
  rw [o.2, ← h1, mul_comm] at h2
  have h3 : 0 < ∏ i, (o.1 i).factorial := Finset.prod_pos fun i _ ↦ Nat.factorial_pos _
  exact_mod_cast Nat.eq_of_mul_eq_mul_right h3 h2

/-- Expectations under the multinomial law are expectations over independent draws. -/
private theorem sum_multinomial (p : Fin (ℓ + 1) → ℝ) (g : Occupancy ℓ m → ℝ) :
    ∑ o : Occupancy ℓ m, (Nat.multinomial Finset.univ o.1 : ℝ) * (∏ h, p h ^ o.1 h) * g o =
      ∑ f : Fin m → Fin (ℓ + 1), (∏ i, p (f i)) * g (occ f) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ occ]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  obtain ⟨s, hs⟩ := exists_sym o
  rw [multinomial_eq_iidProb p hs, iidProb, Finset.sum_mul]
  refine Finset.sum_congr ?_ fun f hf ↦ ?_
  · ext f
    simp [occ_eq_iff hs]
  · rw [(Finset.mem_filter.mp hf).2]

private theorem occ_apply (f : Fin m → Fin (ℓ + 1)) (b : Fin (ℓ + 1)) :
    ((occ f).1 b : ℝ) = ∑ i, if f i = b then 1 else 0 := by
  change (((seqType f : Multiset (Fin (ℓ + 1))).count b : ℕ) : ℝ) = _
  rw [count_seqType, Fintype.card_subtype, Finset.sum_boole]

private theorem prod_pow_occ (u : Fin (ℓ + 1) → ℝ) (f : Fin m → Fin (ℓ + 1)) :
    ∏ b, u b ^ (occ f).1 b = ∏ i, u (f i) := (prod_apply_eq_prod_pow u f).symm

private theorem sum_mul_occ (u : Fin (ℓ + 1) → ℝ) (f : Fin m → Fin (ℓ + 1)) :
    ∑ b, ((occ f).1 b : ℝ) * u b = ∑ i, u (f i) := by
  simp only [occ_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

private theorem sum_prod_fun {α : Type*} [Fintype α] {n : ℕ} (u : Fin n → α → ℝ) :
    ∑ f : Fin n → α, ∏ i, u i (f i) = ∏ i, ∑ a, u i a := by
  classical
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- The first moment of the counts of independent draws. -/
private theorem sum_prod_mul_sum {α : Type*} [Fintype α] {n : ℕ} {p : α → ℝ}
    (hp : ∑ a, p a = 1) (u : α → ℝ) :
    ∑ f : Fin n → α, (∏ i, p (f i)) * ∑ j, u (f j) = n * ∑ a, p a * u a := by
  classical
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h : ∀ j : Fin n, ∑ f : Fin n → α, (∏ i, p (f i)) * u (f j) = ∑ a, p a * u a := by
    intro j
    have h1 : ∀ f : Fin n → α, (∏ i, p (f i)) * u (f j) =
        ∏ i, p (f i) * (if i = j then u (f i) else 1) := fun f ↦ by
      rw [Finset.prod_mul_distrib]
      simp
    simp only [h1]
    rw [sum_prod_fun fun i a ↦ p a * (if i = j then u a else 1),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    rw [Finset.prod_eq_one fun i hi ↦ by
      simp [Finset.ne_of_mem_erase hi, hp]]
    simp
  simp only [h]
  simp [Finset.mul_sum]

/-- All of the first `y` draws fall in the class `a`. -/
private theorem pow_le_sum_prod {α : Type*} [Fintype α] [DecidableEq α] {n y : ℕ} (hy : y ≤ n)
    {p : α → ℝ} (hp0 : ∀ a, 0 ≤ p a) (hp : ∑ a, p a = 1) (a : α) {g : (Fin n → α) → ℝ}
    (hg0 : ∀ f, 0 ≤ g f)
    (hg : ∀ f : Fin n → α, y ≤ (Finset.univ.filter fun i ↦ f i = a).card → 1 ≤ g f) :
    p a ^ y ≤ ∑ f : Fin n → α, (∏ i, p (f i)) * g f := by
  have h1 : p a ^ y = ∑ f : Fin n → α,
      ∏ i : Fin n, (if (i : ℕ) < y then (if f i = a then p a else 0) else p (f i)) := by
    rw [sum_prod_fun fun (i : Fin n) b ↦
      if (i : ℕ) < y then (if b = a then p a else 0) else p b]
    have h2 : ∀ i : Fin n, ∑ b, (if (i : ℕ) < y then (if b = a then p a else 0) else p b) =
        if (i : ℕ) < y then p a else 1 := fun i ↦ by
      split
      · simp
      · exact hp
    simp only [h2]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 1
    rw [Fin.card_filter_val_lt, min_eq_right hy]
  rw [h1]
  refine Finset.sum_le_sum fun f _ ↦ ?_
  by_cases h : ∀ i : Fin n, (i : ℕ) < y → f i = a
  · have h3 : ∏ i : Fin n, (if (i : ℕ) < y then (if f i = a then p a else 0) else p (f i)) =
        ∏ i, p (f i) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      split
      · next hi => rw [h i hi]; simp
      · rfl
    rw [h3]
    refine le_mul_of_one_le_right (Finset.prod_nonneg fun i _ ↦ hp0 _) (hg f ?_)
    calc y = (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < y).card := by
          rw [Fin.card_filter_val_lt, min_eq_right hy]
      _ ≤ _ := Finset.card_le_card fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact h i hi
  · push Not at h
    obtain ⟨i, hi, hia⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hia])]
    exact mul_nonneg (Finset.prod_nonneg fun i _ ↦ hp0 _) (hg0 f)

/-- Lumping the letters of independent draws. -/
private theorem sum_prod_lump {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] {n : ℕ}
    (p : α → ℝ) (c : α → β) (g : (Fin n → β) → ℝ) :
    ∑ f : Fin n → α, (∏ i, p (f i)) * g (c ∘ f) =
      ∑ f' : Fin n → β, (∏ i, ∑ a, if c a = f' i then p a else 0) * g f' := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ fun f : Fin n → α ↦ c ∘ f]
  refine Finset.sum_congr rfl fun f' _ ↦ ?_
  rw [← sum_prod_fun fun i a ↦ if c a = f' i then p a else 0, Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  split
  · next h =>
    subst h
    simp
  · next h =>
    obtain ⟨i, hi⟩ : ∃ i, c (f i) ≠ f' i := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), zero_mul]

end Multi

/-! ### Lumping the classes beyond `K` -/

section Lump

open MathlibExt.InformationTheory.MethodOfTypes

variable {ℓ m : ℕ}

/-- The lumped class of the Hamming class `k`: classes beyond `K` are merged into one. -/
private def cl (K k : ℕ) : Fin (K + 2) := ⟨min k (K + 1), by omega⟩

/-- The frequencies of the lumped classes. -/
private noncomputable def frq (K : ℕ) (o : Occupancy ℓ m) (i : Fin (K + 2)) : ℝ :=
  (∑ b : Fin (ℓ + 1), if cl K b = i then (o.1 b : ℝ) else 0) / m

/-- The lumped class probabilities of an offspring. -/
private noncomputable def lumpLaw (K : ℕ) (p : Fin (ℓ + 1) → ℝ) (i : Fin (K + 2)) : ℝ :=
  ∑ b : Fin (ℓ + 1), if cl K b = i then p b else 0

private theorem lumpLaw_nonneg (K : ℕ) {p : Fin (ℓ + 1) → ℝ} (hp : ∀ b, 0 ≤ p b)
    (i : Fin (K + 2)) : 0 ≤ lumpLaw K p i :=
  Finset.sum_nonneg fun b _ ↦ by split_ifs <;> simp [hp b]

private theorem sum_lumpLaw (K : ℕ) (p : Fin (ℓ + 1) → ℝ) : ∑ i, lumpLaw K p i = ∑ b, p b := by
  simp only [lumpLaw]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ by simp

private theorem frq_mem (K : ℕ) (hm : m ≠ 0) (o : Occupancy ℓ m) : frq K o ∈ smp (Fin (K + 2)) := by
  refine ⟨fun i ↦ div_nonneg (Finset.sum_nonneg fun b _ ↦ by split_ifs <;> simp)
    (Nat.cast_nonneg _), ?_⟩
  have h : ∑ i, (∑ b : Fin (ℓ + 1), if cl K b = i then (o.1 b : ℝ) else 0) = m := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact_mod_cast o.2
  simp only [frq]
  rw [← Finset.sum_div, h, div_self (by exact_mod_cast hm)]

private theorem frq_occ (K : ℕ) (f : Fin m → Fin (ℓ + 1)) :
    frq K (occ f) = empirical (seqType fun j ↦ cl K (f j)) := by
  funext i
  simp only [frq, empirical]
  congr 1
  rw [count_seqType, Fintype.card_subtype, ← Finset.sum_boole]
  simp only [occ_apply]
  have h : ∀ b : Fin (ℓ + 1), (if cl K b = i then ∑ j, (if f j = b then (1 : ℝ) else 0) else 0)
      = ∑ j, if f j = b then (if cl K b = i then 1 else 0) else 0 := fun b ↦ by
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun b _ ↦ h b, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- Expectations of functions of the lumped frequencies. -/
private theorem sum_multinomial_frq (K : ℕ) (p : Fin (ℓ + 1) → ℝ) (g : (Fin (K + 2) → ℝ) → ℝ) :
    ∑ o : Occupancy ℓ m, (Nat.multinomial Finset.univ o.1 : ℝ) * (∏ h, p h ^ o.1 h) * g (frq K o)
      = ∑ s : Sym (Fin (K + 2)) m, iidProb (lumpLaw K p) (typeClass s) * g (empirical s) := by
  rw [sum_multinomial p fun o ↦ g (frq K o)]
  simp only [frq_occ]
  have h := sum_prod_lump (n := m) p (fun b : Fin (ℓ + 1) ↦ cl K b)
    (fun f' ↦ g (empirical (seqType f')))
  refine (Eq.trans (by rfl) h).trans ?_
  rw [← Finset.sum_fiberwise Finset.univ seqType]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [iidProb, Finset.sum_mul]
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  rw [(Finset.mem_filter.mp hf).2]
  rfl

private theorem sum_multinomial_frq_le (K : ℕ) (hm : m ≠ 0) {p : Fin (ℓ + 1) → ℝ}
    (hp : ∀ b, 0 ≤ p b) {g : (Fin (K + 2) → ℝ) → ℝ} {c : ℝ}
    (hg : ∀ t ∈ smp (Fin (K + 2)), wt (lumpLaw K p) t ^ m * g t ≤ c)
    (hg0 : ∀ t ∈ smp (Fin (K + 2)), 0 ≤ g t) (hc : 0 ≤ c) :
    ∑ o : Occupancy ℓ m, (Nat.multinomial Finset.univ o.1 : ℝ) * (∏ h, p h ^ o.1 h) * g (frq K o)
      ≤ ((m : ℝ) + 1) ^ (K + 2) * c := by
  rw [sum_multinomial_frq]
  calc ∑ s : Sym (Fin (K + 2)) m, iidProb (lumpLaw K p) (typeClass s) * g (empirical s)
      ≤ ∑ _s : Sym (Fin (K + 2)) m, c := Finset.sum_le_sum fun s _ ↦
        (mul_le_mul_of_nonneg_right (iidProb_typeClass_le_wt hm s (lumpLaw_nonneg K hp))
          (hg0 _ ⟨empirical_nonneg s, sum_empirical hm s⟩)).trans
          (hg _ ⟨empirical_nonneg s, sum_empirical hm s⟩)
    _ = (Fintype.card (Sym (Fin (K + 2)) m) : ℝ) * c := by simp
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ hc
      have := card_sym_le_pow (α := Fin (K + 2)) (n := m)
      rw [Fintype.card_fin] at this
      exact_mod_cast this

private theorem le_sum_multinomial_frq (K : ℕ) (hm : m ≠ 0) {p : Fin (ℓ + 1) → ℝ}
    (hp : ∀ b, 0 ≤ p b) {g : (Fin (K + 2) → ℝ) → ℝ}
    (hg0 : ∀ t ∈ smp (Fin (K + 2)), 0 ≤ g t) (s : Sym (Fin (K + 2)) m) :
    wt (lumpLaw K p) (empirical s) ^ m / ((m : ℝ) + 1) ^ (K + 2) * g (empirical s) ≤
      ∑ o : Occupancy ℓ m,
        (Nat.multinomial Finset.univ o.1 : ℝ) * (∏ h, p h ^ o.1 h) * g (frq K o) := by
  rw [sum_multinomial_frq]
  have h1 := wt_le_iidProb_typeClass hm s (lumpLaw_nonneg K hp)
  rw [Fintype.card_fin] at h1
  refine le_trans ?_ (Finset.single_le_sum (f := fun s : Sym (Fin (K + 2)) m ↦
    iidProb (lumpLaw K p) (typeClass s) * g (empirical s)) (fun s _ ↦ mul_nonneg
      (iidProb_nonneg (lumpLaw_nonneg K hp) _)
      (hg0 _ ⟨empirical_nonneg s, sum_empirical hm s⟩)) (Finset.mem_univ s))
  refine mul_le_mul_of_nonneg_right ?_ (hg0 _ ⟨empirical_nonneg s, sum_empirical hm s⟩)
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact h1

end Lump

/-! ### The lumped mutation matrix -/

section Mutation

variable {κ ℓ : ℕ} {q : ℝ}

/-- Generating function of a row of the lumped mutation matrix. -/
private theorem sum_lumpedMutation_mul_pow (κ : ℕ) {b : ℕ} (hb : b ≤ ℓ) (q z : ℝ) :
    ∑ c : Fin (ℓ + 1), lumpedMutation κ ℓ q b c * z ^ (c : ℕ) =
      (q / ((κ : ℝ) - 1) + (1 - q / ((κ : ℝ) - 1)) * z) ^ b * (q * z + (1 - q)) ^ (ℓ - b) := by
  simp only [lumpedMutation, Finset.sum_mul]
  rw [Finset.sum_comm, add_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.sum_comm, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [Finset.mem_range] at hx hy
  rw [Finset.sum_eq_single ⟨b - x + y, by omega⟩]
  · simp only [ite_true]
    rw [mul_pow, mul_pow, pow_add]
    ring
  · intro c _ hc
    rw [ite_eq_right fun h ↦ hc (Fin.ext h.symm), zero_mul]
  · simp

private theorem sum_lumpedMutation (κ : ℕ) {b : ℕ} (hb : b ≤ ℓ) (q : ℝ) :
    ∑ c : Fin (ℓ + 1), lumpedMutation κ ℓ q b c = 1 := by
  have := sum_lumpedMutation_mul_pow κ hb q 1
  simpa using this

private theorem div_mem_unit (hκ : 2 ≤ κ) (hq : 0 < q ∧ q < 1) :
    0 < q / ((κ : ℝ) - 1) ∧ q / ((κ : ℝ) - 1) ≤ q := by
  have h1 : (1 : ℝ) ≤ (κ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ κ := by exact_mod_cast hκ
    linarith
  exact ⟨div_pos hq.1 (by linarith), div_le_self hq.1.le h1⟩

private theorem lumpedMutation_nonneg (hκ : 2 ≤ κ) (hq : 0 < q ∧ q < 1) (b c : ℕ) :
    0 ≤ lumpedMutation κ ℓ q b c := by
  obtain ⟨h1, h2⟩ := div_mem_unit hκ hq
  have h3 : 0 ≤ 1 - q / ((κ : ℝ) - 1) := by linarith [hq.2]
  have h4 : 0 ≤ 1 - q := by linarith [hq.2]
  have h5 := hq.1.le
  refine Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ ?_
  split_ifs
  · positivity
  · exact le_rfl

private theorem lumpedMutation_eq (b c : Fin (ℓ + 1)) : lumpedMutation κ ℓ q b c =
    Domains.Biology.Dynamics.QuasispeciesLongGenome.mutationMatrix κ ℓ q b c := by
  simp only [lumpedMutation, Domains.Biology.Dynamics.QuasispeciesLongGenome.mutationMatrix,
    Matrix.of_apply]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs
  · ring
  · rfl

/-- One factor of the lumped mutation matrix: revert all the non-master sites. -/
private theorem pow_le_lumpedMutation_zero (hκ : 2 ≤ κ) (hq : 0 < q ∧ q < 1) {b : ℕ} :
    (q / ((κ : ℝ) - 1)) ^ b * (1 - q) ^ ℓ ≤ lumpedMutation κ ℓ q b 0 := by
  obtain ⟨h1, h2⟩ := div_mem_unit hκ hq
  have h3 : 0 ≤ 1 - q / ((κ : ℝ) - 1) := by linarith [hq.2]
  have h4 : 0 ≤ 1 - q := by linarith [hq.2]
  have h5 := hq.1.le
  have hnn : ∀ x y : ℕ, 0 ≤ (if b - x + y = 0 then
      (b.choose x : ℝ) * (q / ((κ : ℝ) - 1)) ^ x * (1 - q / ((κ : ℝ) - 1)) ^ (b - x) *
        ((ℓ - b).choose y : ℝ) * q ^ y * (1 - q) ^ (ℓ - b - y) else 0) := fun x y ↦ by
    split_ifs
    · positivity
    · exact le_rfl
  refine le_trans ?_ (Finset.single_le_sum (fun x _ ↦ Finset.sum_nonneg fun y _ ↦ hnn x y)
    (Finset.mem_range.mpr (Nat.lt_succ_self b)))
  refine le_trans ?_ (Finset.single_le_sum (fun y _ ↦ hnn b y)
    (Finset.mem_range.mpr (Nat.succ_pos (ℓ - b))))
  simp only [Nat.sub_self, add_zero, ite_true, Nat.choose_self, Nat.choose_zero_right, pow_zero,
    Nat.cast_one, mul_one, one_mul, Nat.sub_zero]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h4 (by linarith) (Nat.sub_le _ _))
    (by positivity)

end Mutation

/-! ### The transition matrix -/

section Transition

variable {A : ℕ → ℝ} {κ ℓ m : ℕ} {q : ℝ}

private theorem sum_fitness_pos (hA : ∀ k, 0 < A k) (hm : m ≠ 0) (o : Occupancy ℓ m) :
    0 < ∑ k, (o.1 k : ℝ) * A k := by
  obtain ⟨k, hk⟩ : ∃ k, o.1 k ≠ 0 := by
    by_contra h
    push Not at h
    exact hm (by rw [← o.2]; simp [h])
  exact Finset.sum_pos' (fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (hA k).le)
    ⟨k, Finset.mem_univ _, mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hk) (hA k)⟩

private theorem offspringClassProb_nonneg (hκ : 2 ≤ κ) (hA : ∀ k, 0 < A k) (hq : 0 < q ∧ q < 1)
    (o : Fin (ℓ + 1) → ℕ) (h : Fin (ℓ + 1)) : 0 ≤ offspringClassProb A κ ℓ q o h :=
  div_nonneg (Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA k).le)
    (lumpedMutation_nonneg hκ hq k h)) (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (Nat.cast_nonneg _) (hA k).le)

/-- The mean of a function of the class of an offspring. -/
private theorem sum_offspring_mul (o : Fin (ℓ + 1) → ℕ) (u : Fin (ℓ + 1) → ℝ) :
    ∑ h, offspringClassProb A κ ℓ q o h * u h =
      (∑ k, (o k : ℝ) * A k * ∑ h : Fin (ℓ + 1), lumpedMutation κ ℓ q k h * u h) /
        ∑ k, (o k : ℝ) * A k := by
  simp only [offspringClassProb, div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  congr 1
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun h _ ↦ by ring

private theorem sum_offspring (hA : ∀ k, 0 < A k) (hm : m ≠ 0) (o : Occupancy ℓ m) :
    ∑ h, offspringClassProb A κ ℓ q o.1 h = 1 := by
  have h := sum_offspring_mul (A := A) (κ := κ) (q := q) o.1 (fun _ ↦ 1)
  simp only [mul_one] at h
  rw [h, Finset.sum_congr rfl fun k _ ↦ by
    rw [sum_lumpedMutation κ (Nat.lt_succ_iff.mp k.2) q, mul_one]]
  exact div_self (sum_fitness_pos hA hm o).ne'

/-- The occupancy transition matrix as an expectation over independent draws. -/
private theorem act_transition (o : Occupancy ℓ m) (g : Occupancy ℓ m → ℝ) :
    act (occupancyTransition A κ ℓ m q) g o =
      ∑ f : Fin m → Fin (ℓ + 1), (∏ i, offspringClassProb A κ ℓ q o.1 (f i)) * g (occ f) :=
  sum_multinomial _ g

private theorem isStoch_transition (hκ : 2 ≤ κ) (hA : ∀ k, 0 < A k) (hq : 0 < q ∧ q < 1)
    (hm : m ≠ 0) : IsStoch (occupancyTransition A κ ℓ m q) := by
  refine ⟨fun o o' ↦ mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun h _ ↦
    pow_nonneg (offspringClassProb_nonneg hκ hA hq o.1 h) _), fun o ↦ ?_⟩
  have h := act_transition (A := A) (κ := κ) (q := q) o (fun _ ↦ 1)
  simp only [act, mul_one] at h
  rw [h, sum_prod_fun fun _ b ↦ offspringClassProb A κ ℓ q o.1 b]
  simp [sum_offspring hA hm o]

end Transition

/-! ### Convergence of the lumped offspring law -/

section Mean

/-- The limiting probability that a parent of class `h` has an offspring of class `i`. -/
private noncomputable def pw (a : ℝ) (h i : ℕ) : ℝ :=
  if h ≤ i then Real.exp (-a) * a ^ (i - h) / (i - h).factorial else 0

private theorem pw_nonneg {a : ℝ} (ha : 0 < a) (h i : ℕ) : 0 ≤ pw a h i := by
  unfold pw
  split_ifs
  · positivity
  · exact le_rfl

private theorem sum_pw_lt {a : ℝ} (ha : 0 < a) (h N : ℕ) : ∑ i ∈ Finset.range N, pw a h i < 1 := by
  have h1 : ∑ i ∈ Finset.range N, pw a h i ≤
      ∑ j ∈ Finset.range N, Real.exp (-a) * a ^ j / j.factorial := by
    have h2 : ∑ i ∈ Finset.range N, pw a h i = ∑ i ∈ Finset.Ico h N, pw a h i := by
      refine (Finset.sum_subset (fun i hi ↦ ?_) fun i hi hi' ↦ ?_).symm
      · exact Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
      · have : ¬ h ≤ i := fun h' ↦ hi' (Finset.mem_Ico.mpr ⟨h', Finset.mem_range.mp hi⟩)
        simp [pw, this]
    rw [h2, Finset.sum_Ico_eq_sum_range]
    refine (Finset.sum_le_sum fun j _ ↦ (?_ : _ ≤ Real.exp (-a) * a ^ j / j.factorial)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le _ _))
        fun j _ _ ↦ by positivity)
    simp [pw]
  have h3 := Real.sum_le_exp_of_nonneg ha.le (N + 1)
  rw [Finset.sum_range_succ] at h3
  have h4 : 0 < a ^ N / (N.factorial : ℝ) := by positivity
  have h5 : ∑ j ∈ Finset.range N, Real.exp (-a) * a ^ j / j.factorial =
      Real.exp (-a) * ∑ j ∈ Finset.range N, a ^ j / j.factorial := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h6 : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add]; simp
  have h7 := Real.exp_pos (-a)
  nlinarith

/-- The limiting lumped offspring probabilities. -/
private noncomputable def lp (K : ℕ) (a : ℝ) (h i : ℕ) : ℝ :=
  if i ≤ K then pw a h i else 1 - ∑ j ∈ Finset.range (K + 1), pw a h j

/-- The weighted lumped mutation matrix of the limit. -/
private noncomputable def wmat (A : ℕ → ℝ) (K : ℕ) (a : ℝ) (h i : ℕ) : ℝ := A h * lp K a h i

/-- The matrix `wmat` on the lumped classes. -/
private noncomputable def wfin (A : ℕ → ℝ) (K : ℕ) (a : ℝ) (h i : Fin (K + 2)) : ℝ :=
  wmat A K a h i

/-- The fitness on the lumped classes. -/
private def bfin (A : ℕ → ℝ) (K : ℕ) (h : Fin (K + 2)) : ℝ := A h

private theorem sum_lp (K : ℕ) (a : ℝ) (h : ℕ) : ∑ i : Fin (K + 2), lp K a h i = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ lp K a h i) (K + 2), Finset.sum_range_succ]
  have h1 : ∑ i ∈ Finset.range (K + 1), lp K a h i = ∑ i ∈ Finset.range (K + 1), pw a h i :=
    Finset.sum_congr rfl fun i hi ↦ by
      have : i ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp [lp, this]
  rw [h1]
  simp [lp]

private theorem lp_nonneg {a : ℝ} (ha : 0 < a) (K h i : ℕ) : 0 ≤ lp K a h i := by
  unfold lp
  split_ifs
  · exact pw_nonneg ha h i
  · linarith [sum_pw_lt ha h (K + 1)]

private theorem isSel_wfin {A : ℕ → ℝ} (hA : ∀ k, 0 < A k) (K : ℕ) {a : ℝ} (ha : 0 < a) :
    IsSel (wfin A K a) (bfin A K) := by
  refine ⟨fun h i ↦ mul_nonneg (hA _).le (lp_nonneg ha _ _ _), fun h ↦ ?_, fun h ↦ hA _⟩
  simp only [wfin, wmat, bfin]
  rw [← Finset.mul_sum, sum_lp, mul_one]

variable {A : ℕ → ℝ} {κ K ℓ m : ℕ} {q : ℝ}

private theorem sum_frq_mul (K : ℕ) (o : Occupancy ℓ m) (g : Fin (K + 2) → ℝ) :
    ∑ h, frq K o h * g h = (∑ b : Fin (ℓ + 1), (o.1 b : ℝ) * g (cl K b)) / m := by
  simp only [frq, div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ by simp [ite_mul]

private theorem lp_cl (K : ℕ) (a : ℝ) (b : ℕ) (i : Fin (K + 2)) :
    lp K a (cl K b : Fin (K + 2)) i = lp K a b i := by
  by_cases hb : b ≤ K + 1
  · simp [cl, hb]
  · have h1 : ((cl K b : Fin (K + 2)) : ℕ) = K + 1 := by simp only [cl]; omega
    rw [h1]
    have h2 : ∀ c : ℕ, K < c → ∀ j ≤ K, pw a c j = 0 := fun c hc j hj ↦ by
      simp [pw, show ¬ c ≤ j by omega]
    have h3 : ∀ c : ℕ, K < c → ∑ j ∈ Finset.range (K + 1), pw a c j = 0 := fun c hc ↦
      Finset.sum_eq_zero fun j hj ↦ h2 c hc j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    unfold lp
    split_ifs with hi
    · rw [h2 _ (by omega) _ hi, h2 _ (by omega) _ hi]
    · rw [h3 _ (by omega), h3 _ (by omega)]

private theorem fitness_cl (hA_one : ∀ k, K < k → A k = 1) (b : ℕ) :
    A (cl K b : Fin (K + 2)) = A b := by
  by_cases hb : b ≤ K + 1
  · simp [cl, hb]
  · have h1 : ((cl K b : Fin (K + 2)) : ℕ) = K + 1 := by simp only [cl]; omega
    rw [h1, hA_one _ (by omega), hA_one _ (by omega)]

private theorem lumpLaw_eq_sum (K : ℕ) (p : Fin (ℓ + 1) → ℝ) (i : Fin (K + 2)) :
    lumpLaw K p i = ∑ b : Fin (ℓ + 1), p b * if cl K b = i then 1 else 0 := by
  simp [lumpLaw]

private theorem lumpLaw_sub_gmap_le (hA : ∀ k, 0 < A k) (hA_one : ∀ k, K < k → A k = 1)
    {a δ : ℝ} (hm : m ≠ 0) (o : Occupancy ℓ m) (i : Fin (K + 2))
    (h : ∀ b : Fin (ℓ + 1),
      |lumpLaw K (fun c : Fin (ℓ + 1) ↦ lumpedMutation κ ℓ q b c) i - lp K a b i| ≤ δ) :
    |lumpLaw K (offspringClassProb A κ ℓ q o.1) i -
      gmap (wfin A K a) (bfin A K) (frq K o) i| ≤ δ := by
  have hS := sum_fitness_pos hA hm o
  have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have h1 : lumpLaw K (offspringClassProb A κ ℓ q o.1) i =
      (∑ k, (o.1 k : ℝ) * A k * lumpLaw K (fun c : Fin (ℓ + 1) ↦ lumpedMutation κ ℓ q k c) i) /
        ∑ k, (o.1 k : ℝ) * A k := by
    rw [lumpLaw_eq_sum, sum_offspring_mul]
    simp only [lumpLaw_eq_sum]
  have h2 : gmap (wfin A K a) (bfin A K) (frq K o) i =
      (∑ k : Fin (ℓ + 1), (o.1 k : ℝ) * A k * lp K a k i) / ∑ k, (o.1 k : ℝ) * A k := by
    unfold gmap fit
    rw [sum_frq_mul K o (fun h ↦ wfin A K a h i), sum_frq_mul K o (bfin A K),
      div_div_div_cancel_right₀ hm'.ne']
    simp only [wfin, wmat, bfin, fitness_cl hA_one, lp_cl]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hS, div_le_iff₀ hS]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have h3 : 0 ≤ (o.1 k : ℝ) * A k := mul_nonneg (Nat.cast_nonneg _) (hA _).le
  rw [← mul_sub, abs_mul, abs_of_nonneg h3, mul_comm]
  exact mul_le_mul_of_nonneg_right (h k) h3

end Mean

section Regime

/-- The parameter regime of the critical-curve theorem. -/
private structure Reg (κ : ℕ) (A : ℕ → ℝ) (K : ℕ) (a α : ℝ) (ℓ m : ℕ → ℕ) (q : ℕ → ℝ) : Prop where
  two_le : 2 ≤ κ
  pos : ∀ k, 0 < A k
  dom : ∀ k, 1 ≤ k → A k < A 0
  one : ∀ k, K < k → A k = 1
  ha : 0 < a
  hα : 0 < α
  m_one : ∀ n, 1 ≤ m n
  hq : ∀ n, 0 < q n ∧ q n < 1
  hℓ : Tendsto ℓ atTop atTop
  hm : Tendsto m atTop atTop
  hq0 : Tendsto q atTop (𝓝 0)
  hℓq : Tendsto (fun n ↦ (ℓ n : ℝ) * q n) atTop (𝓝 a)
  hmℓ : Tendsto (fun n ↦ (m n : ℝ) / ℓ n) atTop (𝓝 α)

variable {κ : ℕ} {A : ℕ → ℝ} {K : ℕ} {a α : ℝ} {ℓ m : ℕ → ℕ} {q : ℕ → ℝ}

private theorem Reg.eventually_mutation (R : Reg κ A K a α ℓ m q) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ (b : Fin (ℓ n + 1)) (i : Fin (K + 2)),
      |lumpLaw K (fun c : Fin (ℓ n + 1) ↦ lumpedMutation κ (ℓ n) (q n) b c) i -
        lp K a b i| ≤ δ := by
  obtain ⟨h1, h2⟩ := Domains.Biology.Dynamics.QuasispeciesLongGenome.tendsto_mutationMatrix
    R.two_le R.ha.le (fun n ↦ ⟨(R.hq n).1.le, (R.hq n).2.le⟩) R.hℓ R.hq0 R.hℓq
  set ε := δ / (K + 1) with hε
  have hε0 : 0 < ε := by positivity
  have hεδ : ε ≤ δ := div_le_self hδ.le (by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)])
  have h3 : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (K + 1), ∀ b ∈ Finset.range (i + 1),
      |(if h : b < ℓ n + 1 ∧ i < ℓ n + 1 then
        Domains.Biology.Dynamics.QuasispeciesLongGenome.mutationMatrix κ (ℓ n) (q n)
          ⟨b, h.1⟩ ⟨i, h.2⟩ else 0) - Real.exp (-a) * a ^ (i - b) / (i - b).factorial| < ε := by
    rw [Filter.eventually_all_finset]
    intro i _
    rw [Filter.eventually_all_finset]
    intro b hb
    have := (Metric.tendsto_nhds.mp (h1 b i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)))) ε hε0
    simpa only [Real.dist_eq] using this
  have h4 : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (K + 1), ∀ b (hb : b < ℓ n + 1) (hi : i < ℓ n + 1),
      i < b → Domains.Biology.Dynamics.QuasispeciesLongGenome.mutationMatrix κ (ℓ n) (q n)
        ⟨b, hb⟩ ⟨i, hi⟩ ≤ ε := by
    rw [Filter.eventually_all_finset]
    exact fun i _ ↦ h2 i ε hε0
  filter_upwards [h3, h4, R.hℓ.eventually_ge_atTop (K + 1)] with n h3 h4 hn
  intro b i
  have key : ∀ j : ℕ, j ≤ K →
      |lumpLaw K (fun c : Fin (ℓ n + 1) ↦ lumpedMutation κ (ℓ n) (q n) b c) (cl K j) - pw a b j|
        ≤ ε := by
    intro j hj
    have hjl : j < ℓ n + 1 := by omega
    have e1 : lumpLaw K (fun c : Fin (ℓ n + 1) ↦ lumpedMutation κ (ℓ n) (q n) b c) (cl K j) =
        lumpedMutation κ (ℓ n) (q n) b j := by
      unfold lumpLaw
      rw [Finset.sum_eq_single ⟨j, hjl⟩]
      · simp
      · intro c _ hc
        have : cl K c ≠ cl K j := fun h ↦ by
          have := congrArg Fin.val h
          simp only [cl] at this
          exact hc (Fin.ext (by simp only; omega))
        simp [this]
      · simp
    have e2 := lumpedMutation_eq (κ := κ) (q := q n) b ⟨j, hjl⟩
    simp only at e2
    rw [e1, e2]
    by_cases hbj : (b : ℕ) ≤ j
    · have := h3 j (Finset.mem_range.mpr (by omega)) b (Finset.mem_range.mpr (by omega))
      rw [dite_eq_left ⟨b.2, hjl⟩] at this
      simpa [pw, hbj] using this.le
    · have h5 := h4 j (Finset.mem_range.mpr (by omega)) b b.2 hjl (by omega)
      have h6 := lumpedMutation_nonneg R.two_le (R.hq n) (ℓ := ℓ n) b j
      rw [e2] at h6
      simp only [pw, hbj, ite_false, sub_zero]
      rw [abs_of_nonneg h6]
      exact h5
  by_cases hi : (i : ℕ) ≤ K
  · have h5 := key i hi
    have h6 : cl K i = i := Fin.ext (by simp only [cl]; omega)
    rw [h6] at h5
    simpa [lp, hi] using h5.trans hεδ
  · have hi' : i = Fin.last (K + 1) := Fin.ext (by simp only [Fin.val_last]; omega)
    have h5 := sum_lumpLaw K (fun c : Fin (ℓ n + 1) ↦ lumpedMutation κ (ℓ n) (q n) b c)
    rw [sum_lumpedMutation κ (Nat.lt_succ_iff.mp b.2) (q n), Fin.sum_univ_castSucc] at h5
    have h6 := sum_lp K a b
    rw [Fin.sum_univ_castSucc] at h6
    have h7 : ∀ j : Fin (K + 1), |lumpLaw K (fun c : Fin (ℓ n + 1) ↦
        lumpedMutation κ (ℓ n) (q n) b c) j.castSucc - lp K a b (j.castSucc : Fin (K + 2))|
        ≤ ε := by
      intro j
      have hj : (j : ℕ) ≤ K := by omega
      have h8 := key j hj
      have h9 : cl K j = j.castSucc := Fin.ext (by simp only [cl, Fin.val_castSucc]; omega)
      rw [h9] at h8
      simpa [lp, hj] using h8
    rw [hi']
    have h8 : lumpLaw K (fun c : Fin (ℓ n + 1) ↦ lumpedMutation κ (ℓ n) (q n) b c)
        (Fin.last (K + 1)) - lp K a b (Fin.last (K + 1) : Fin (K + 2)) =
        -∑ j : Fin (K + 1), (lumpLaw K (fun c : Fin (ℓ n + 1) ↦
          lumpedMutation κ (ℓ n) (q n) b c) j.castSucc -
            lp K a b (j.castSucc : Fin (K + 2))) := by
      rw [Finset.sum_sub_distrib]
      linarith
    rw [h8, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ h7 j).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hε]
    push_cast
    field_simp
    exact le_rfl

/-- The lumped offspring law converges to the limiting map, uniformly in the population. -/
private theorem Reg.eventually_close (R : Reg κ A K a α ℓ m q) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ (o : Occupancy (ℓ n) (m n)) (i : Fin (K + 2)),
      |lumpLaw K (offspringClassProb A κ (ℓ n) (q n) o.1) i -
        gmap (wfin A K a) (bfin A K) (frq K o) i| ≤ δ := by
  filter_upwards [R.eventually_mutation hδ] with n hn o i
  exact lumpLaw_sub_gmap_le R.pos R.one (by have := R.m_one n; omega) o i fun b ↦ hn b i

end Regime

/-! ### Neutral lineages -/

section Lineage

variable {κ ℓ m : ℕ} {q : ℝ}

/-- Two-variable generating function of a row of the lumped mutation matrix. -/
private theorem sum_lumpedMutation_mul_pow_pow (κ : ℕ) {b : ℕ} (hb : b ≤ ℓ) (q u v : ℝ) :
    ∑ c : Fin (ℓ + 1), lumpedMutation κ ℓ q b c * (u ^ (c : ℕ) * v ^ (ℓ - c)) =
      (q / ((κ : ℝ) - 1) * v + (1 - q / ((κ : ℝ) - 1)) * u) ^ b *
        (q * u + (1 - q) * v) ^ (ℓ - b) := by
  simp only [lumpedMutation, Finset.sum_mul]
  rw [Finset.sum_comm, add_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.sum_comm, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [Finset.mem_range] at hx hy
  rw [Finset.sum_eq_single ⟨b - x + y, by omega⟩]
  · simp only [ite_true]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, pow_add,
      show ℓ - (b - x + y) = x + (ℓ - b - y) by omega, pow_add]
    ring
  · intro c _ hc
    rw [ite_eq_right fun h ↦ hc (Fin.ext h.symm), zero_mul]
  · simp

/-- Generating functions of a site after `j` generations, starting from a mutant letter (first
component, value `z` at `j = 0`) and from a master letter (second component, value `1` at
`j = 0`). -/
private noncomputable def uv (κ : ℕ) (q z : ℝ) : ℕ → ℝ × ℝ
  | 0 => (z, 1)
  | j + 1 => (q / ((κ : ℝ) - 1) * (uv κ q z j).2 + (1 - q / ((κ : ℝ) - 1)) * (uv κ q z j).1,
      q * (uv κ q z j).1 + (1 - q) * (uv κ q z j).2)

/-- The generating function of the class of a neutral lineage after `j` generations. -/
private noncomputable def lin (κ ℓ : ℕ) (q z : ℝ) (j k : ℕ) : ℝ :=
  (uv κ q z j).1 ^ k * (uv κ q z j).2 ^ (ℓ - k)

private theorem sum_mutation_lin {b : ℕ} (hb : b ≤ ℓ) (z : ℝ) (j : ℕ) :
    ∑ c : Fin (ℓ + 1), lumpedMutation κ ℓ q b c * lin κ ℓ q z j c = lin κ ℓ q z (j + 1) b :=
  sum_lumpedMutation_mul_pow_pow κ hb q _ _

private theorem uv_eq (hκ : 2 ≤ κ) (q z : ℝ) (j : ℕ) :
    (uv κ q z j).1 = (((κ : ℝ) - 1) * z + 1) / κ -
        (1 - z) * (1 - (q + q / ((κ : ℝ) - 1))) ^ j / κ ∧
      (uv κ q z j).2 = (((κ : ℝ) - 1) * z + 1) / κ +
        ((κ : ℝ) - 1) * (1 - z) * (1 - (q + q / ((κ : ℝ) - 1))) ^ j / κ := by
  have h1 : (0 : ℝ) < (κ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ κ := by exact_mod_cast hκ
    linarith
  have h2 : (κ : ℝ) ≠ 0 := by linarith
  induction j with
  | zero =>
    simp only [uv, pow_zero, mul_one]
    constructor <;> field_simp <;> ring
  | succ j ih =>
    simp only [uv, ih.1, ih.2, pow_succ]
    constructor <;> field_simp <;> ring

private theorem uv_bounds (hκ : 2 ≤ κ) (hq : 0 < q ∧ q < 1) (hs : q + q / ((κ : ℝ) - 1) ≤ 1)
    {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) (j : ℕ) :
    0 ≤ (uv κ q z j).1 ∧ (uv κ q z j).1 ≤ (uv κ q z j).2 ∧ (uv κ q z j).2 ≤ 1 := by
  obtain ⟨h1, h2⟩ := div_mem_unit hκ hq
  induction j with
  | zero => exact ⟨hz, hz1, le_rfl⟩
  | succ j ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have e1 := mul_nonneg h1.le (i1.trans i2)
    have e2 := mul_nonneg (by linarith [hq.2] : 0 ≤ 1 - q / ((κ : ℝ) - 1)) i1
    have e3 := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr i2)
    have e4 := mul_nonneg hq.1.le (sub_nonneg.mpr i2)
    simp only [uv]
    refine ⟨by linarith, ?_, ?_⟩ <;> linarith

/-- The states with no individual in the classes `0, …, K`. -/
private def Zs (K : ℕ) : Set (Occupancy ℓ m) := {o | ∀ b : Fin (ℓ + 1), (b : ℕ) ≤ K → o.1 b = 0}

variable {A : ℕ → ℝ} {K : ℕ}

/-- In a neutral population the offspring mean is the average over the population. -/
private theorem sum_offspring_mul_neutral (hA_one : ∀ k, K < k → A k = 1) {o : Occupancy ℓ m}
    (ho : o ∈ Zs K) (u : Fin (ℓ + 1) → ℝ) :
    ∑ h, offspringClassProb A κ ℓ q o.1 h * u h =
      (∑ k, (o.1 k : ℝ) * ∑ h : Fin (ℓ + 1), lumpedMutation κ ℓ q k h * u h) / m := by
  have h1 : ∀ k : Fin (ℓ + 1), (o.1 k : ℝ) * A k = o.1 k := fun k ↦ by
    by_cases hk : (k : ℕ) ≤ K
    · simp [ho k hk]
    · rw [hA_one k (not_le.mp hk), mul_one]
  rw [sum_offspring_mul]
  simp only [h1]
  congr 1
  exact_mod_cast o.2

/-- Mean of an additive functional of the next population. -/
private theorem act_sum (hA : ∀ k, 0 < A k) (hm : m ≠ 0) (o : Occupancy ℓ m)
    (u : Fin (ℓ + 1) → ℝ) :
    act (occupancyTransition A κ ℓ m q) (fun o' ↦ ∑ k, (o'.1 k : ℝ) * u k) o =
      m * ∑ h, offspringClassProb A κ ℓ q o.1 h * u h := by
  rw [act_transition]
  simp only [sum_mul_occ]
  exact sum_prod_mul_sum (sum_offspring hA hm o) u

/-- Mean of a multiplicative functional of the next population. -/
private theorem act_prod (o : Occupancy ℓ m) (u : Fin (ℓ + 1) → ℝ) :
    act (occupancyTransition A κ ℓ m q) (fun o' ↦ ∏ k, u k ^ o'.1 k) o =
      (∑ h, offspringClassProb A κ ℓ q o.1 h * u h) ^ m := by
  rw [act_transition]
  simp only [prod_pow_occ, ← Finset.prod_mul_distrib]
  rw [sum_prod_fun fun _ b ↦ offspringClassProb A κ ℓ q o.1 b * u b]
  simp

/-- Neutral drift finds the classes `0, …, K`. -/
private theorem lin_le_hit (hκ : 2 ≤ κ) (hA : ∀ k, 0 < A k) (hA_one : ∀ k, K < k → A k = 1)
    (hq : 0 < q ∧ q < 1) (hs : q + q / ((κ : ℝ) - 1) ≤ 1) (hm : m ≠ 0) (j : ℕ)
    (o : Occupancy ℓ m) :
    (uv κ q 0 j).1 ^ ℓ ≤ hit (occupancyTransition A κ ℓ m q) (Zs K)ᶜ j o := by
  have hP := isStoch_transition (A := A) (ℓ := ℓ) hκ hA hq hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hB : ∀ j, 0 ≤ (uv κ q 0 j).1 ∧ (uv κ q 0 j).1 ≤ (uv κ q 0 j).2 ∧ (uv κ q 0 j).2 ≤ 1 :=
    fun j ↦ uv_bounds hκ hq hs le_rfl zero_le_one j
  have hle : ∀ j k, lin κ ℓ q 0 j k ≤ 1 := fun j k ↦
    (mul_le_of_le_one_left (pow_nonneg ((hB j).1.trans (hB j).2.1) _)
      (pow_le_one₀ (hB j).1 ((hB j).2.1.trans (hB j).2.2))).trans
        (pow_le_one₀ ((hB j).1.trans (hB j).2.1) (hB j).2.2)
  have key : ∀ (j : ℕ) (o : Occupancy ℓ m), (∑ k, (o.1 k : ℝ) * lin κ ℓ q 0 j k) / m ≤
      hit (occupancyTransition A κ ℓ m q) (Zs K)ᶜ j o := by
    intro j
    induction j with
    | zero =>
      intro o
      by_cases ho : o ∈ Zs K
      · rw [hit_zero_of_notMem (by simpa using ho)]
        refine le_of_eq (div_eq_zero_iff.mpr (Or.inl (Finset.sum_eq_zero fun k _ ↦ ?_)))
        by_cases hk : (k : ℕ) ≤ K
        · simp [ho k hk]
        · simp [lin, uv, show (k : ℕ) ≠ 0 by omega]
      · rw [hit_of_mem ho, div_le_one hm']
        calc ∑ k, (o.1 k : ℝ) * lin κ ℓ q 0 0 k ≤ ∑ k, (o.1 k : ℝ) :=
              Finset.sum_le_sum fun k _ ↦ mul_le_of_le_one_right (Nat.cast_nonneg _) (hle 0 k)
          _ = m := by exact_mod_cast o.2
    | succ j ih =>
      intro o
      by_cases ho : o ∈ Zs K
      · rw [hit_succ_of_notMem (by simpa using ho)]
        refine le_trans (le_of_eq ?_) (act_mono hP ih o)
        have e1 : (fun o' : Occupancy ℓ m ↦ (∑ k, (o'.1 k : ℝ) * lin κ ℓ q 0 j k) / m) =
            fun o' ↦ 0 + (1 / m) * ∑ k : Fin (ℓ + 1), (o'.1 k : ℝ) * lin κ ℓ q 0 j k := by
          funext o'
          ring
        rw [e1, act_affine hP, act_sum hA hm o fun k ↦ lin κ ℓ q 0 j k,
          sum_offspring_mul_neutral hA_one ho]
        simp only [sum_mutation_lin (Nat.lt_succ_iff.mp (Fin.is_lt _))]
        field_simp
        ring
      · rw [hit_of_mem ho, div_le_one hm']
        calc ∑ k, (o.1 k : ℝ) * lin κ ℓ q 0 (j + 1) k ≤ ∑ k, (o.1 k : ℝ) :=
              Finset.sum_le_sum fun k _ ↦ mul_le_of_le_one_right (Nat.cast_nonneg _) (hle _ k)
          _ = m := by exact_mod_cast o.2
  refine le_trans ?_ (key j o)
  rw [le_div_iff₀ hm']
  have h1 : (uv κ q 0 j).1 ^ ℓ * m = ∑ k, (o.1 k : ℝ) * (uv κ q 0 j).1 ^ ℓ := by
    rw [← Finset.sum_mul, mul_comm]
    congr 1
    exact_mod_cast o.2.symm
  rw [h1]
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [lin, show (uv κ q 0 j).1 ^ ℓ = (uv κ q 0 j).1 ^ (k : ℕ) * (uv κ q 0 j).1 ^ (ℓ - k) by
    rw [← pow_add]; congr 1; omega]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hB j).1 (hB j).2.1 _)
    (pow_nonneg (hB j).1 _)

end Lineage

section Visits

variable {κ ℓ m : ℕ} {q : ℝ} {A : ℕ → ℝ} {K : ℕ}

/-- Weighted arithmetic and geometric means over a population. -/
private theorem prod_pow_le_mean (hm : m ≠ 0) (o : Occupancy ℓ m) {x : Fin (ℓ + 1) → ℝ}
    (hx : ∀ k, 0 ≤ x k) : ∏ k, x k ^ o.1 k ≤ ((∑ k, (o.1 k : ℝ) * x k) / m) ^ m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have h := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun k ↦ (o.1 k : ℝ) / m) x
    (fun k _ ↦ by positivity) (by
      rw [← Finset.sum_div, div_eq_one_iff_eq hm'.ne']
      exact_mod_cast o.2) fun k _ ↦ hx k
  have h1 := pow_le_pow_left₀ (Finset.prod_nonneg fun k _ ↦ Real.rpow_nonneg (hx k) _) h m
  rw [← Finset.prod_pow] at h1
  have h2 : ∀ k, (x k ^ ((o.1 k : ℝ) / m)) ^ m = x k ^ o.1 k := fun k ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hx k), div_mul_cancel₀ _ hm'.ne', Real.rpow_natCast]
  simp only [h2] at h1
  refine h1.trans_eq ?_
  congr 1
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- For `0 < z ≤ 1`, a class-weighted generating-function upper bound on expected visits of a
neutral lineage to classes `0, …, K` over the finite window `i, …, i + T - 1`. -/
private noncomputable def vis (κ ℓ K : ℕ) (q z : ℝ) (i T k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range T, lin κ ℓ q z (i + j) k / z ^ K

private theorem sum_mutation_vis {b : ℕ} (hb : b ≤ ℓ) (z : ℝ) (i T : ℕ) :
    ∑ c : Fin (ℓ + 1), lumpedMutation κ ℓ q b c * vis κ ℓ K q z i T c =
      vis κ ℓ K q z (i + 1) T b := by
  simp only [vis, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show i + 1 + j = i + j + 1 by ring, ← sum_mutation_lin hb, Finset.sum_div]
  exact Finset.sum_congr rfl fun c _ ↦ by ring

/-- The truncated additive functional used below the critical curve. -/
private noncomputable def fz (κ K : ℕ) (q z : ℝ) (T : ℕ) (o : Occupancy ℓ m) : ℝ :=
  min 1 (∑ k, (o.1 k : ℝ) * vis κ ℓ K q z 0 T k)

private theorem act_fz_le (hκ : 2 ≤ κ) (hA : ∀ k, 0 < A k) (hA_one : ∀ k, K < k → A k = 1)
    (hq : 0 < q ∧ q < 1) (hs : q + q / ((κ : ℝ) - 1) ≤ 1) (hm : m ≠ 0) {z : ℝ} (hz : 0 < z)
    (hz1 : z ≤ 1) {T : ℕ} (hT : 0 < T) :
    (∀ o : Occupancy ℓ m, o ∉ Zs K → fz κ K q z T o = 1) ∧
    ∀ o : Occupancy ℓ m, act (occupancyTransition A κ ℓ m q) (fz κ K q z T) o ≤
      fz κ K q z T o + m * ((uv κ q z T).2 ^ ℓ / z ^ K) := by
  have hP := isStoch_transition (A := A) (ℓ := ℓ) hκ hA hq hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hB : ∀ j, 0 ≤ (uv κ q z j).1 ∧ (uv κ q z j).1 ≤ (uv κ q z j).2 ∧ (uv κ q z j).2 ≤ 1 :=
    fun j ↦ uv_bounds hκ hq hs hz.le hz1 j
  have hl0 : ∀ j k, 0 ≤ lin κ ℓ q z j k := fun j k ↦
    mul_nonneg (pow_nonneg (hB j).1 _) (pow_nonneg ((hB j).1.trans (hB j).2.1) _)
  have hv0 : ∀ i k, 0 ≤ vis κ ℓ K q z i T k := fun i k ↦
    Finset.sum_nonneg fun j _ ↦ div_nonneg (hl0 _ _) (by positivity)
  have hε : 0 ≤ (m : ℝ) * ((uv κ q z T).2 ^ ℓ / z ^ K) :=
    mul_nonneg hm'.le (div_nonneg (pow_nonneg ((hB T).1.trans (hB T).2.1) _) (by positivity))
  have h1 : ∀ o : Occupancy ℓ m, o ∉ Zs K → fz κ K q z T o = 1 := by
    intro o ho
    simp only [Zs, Set.mem_ofPred_eq, not_forall] at ho
    obtain ⟨b, hb, hob⟩ := ho
    refine min_eq_left ?_
    have h2 : 1 ≤ vis κ ℓ K q z 0 T b := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun j ↦ lin κ ℓ q z (0 + j) b / z ^ K)
        (fun j _ ↦ div_nonneg (hl0 _ _) (by positivity)) (Finset.mem_range.mpr hT))
      rw [one_le_div (by positivity)]
      simpa [lin, uv] using pow_le_pow_of_le_one hz.le hz1 hb
    have h3 : (1 : ℝ) ≤ o.1 b := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hob
    refine le_trans ?_ (Finset.single_le_sum (f := fun k ↦ (o.1 k : ℝ) * vis κ ℓ K q z 0 T k)
      (fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (hv0 0 k)) (Finset.mem_univ b))
    nlinarith
  refine ⟨h1, fun o ↦ ?_⟩
  by_cases ho : o ∈ Zs K
  · refine le_trans (le_min ((act_mono hP (fun o' ↦ min_le_left _ _) o).trans_eq
      (act_const hP 1 o)) (act_mono hP (fun o' ↦ min_le_right _ _) o)) ?_
    rw [act_sum hA hm o fun k ↦ vis κ ℓ K q z 0 T k, sum_offspring_mul_neutral hA_one ho]
    simp only [sum_mutation_vis (Nat.lt_succ_iff.mp (Fin.is_lt _))]
    rw [mul_div_cancel₀ _ hm'.ne', fz, ← min_add_add_right]
    refine le_min ((min_le_left _ _).trans (by linarith)) ((min_le_right _ _).trans ?_)
    have h2 : (m : ℝ) * ((uv κ q z T).2 ^ ℓ / z ^ K) =
        ∑ k, (o.1 k : ℝ) * ((uv κ q z T).2 ^ ℓ / z ^ K) := by
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast o.2.symm
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h3 := Finset.sum_range_succ (fun j ↦ lin κ ℓ q z (0 + j) k / z ^ K) T
    have h4 := Finset.sum_range_succ' (fun j ↦ lin κ ℓ q z (0 + j) k / z ^ K) T
    have h5 : vis κ ℓ K q z (0 + 1) T k =
        ∑ j ∈ Finset.range T, lin κ ℓ q z (0 + (j + 1)) k / z ^ K :=
      Finset.sum_congr rfl fun j _ ↦ by rw [show 0 + 1 + j = 0 + (j + 1) by ring]
    have h6 : 0 ≤ lin κ ℓ q z (0 + 0) k / z ^ K := div_nonneg (hl0 _ _) (by positivity)
    have h7 : lin κ ℓ q z (0 + T) k / z ^ K ≤ (uv κ q z T).2 ^ ℓ / z ^ K := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [zero_add, lin, show (uv κ q z T).2 ^ ℓ = (uv κ q z T).2 ^ (k : ℕ) *
        (uv κ q z T).2 ^ (ℓ - k) by rw [← pow_add]; congr 1; omega]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hB T).1 (hB T).2.1 _)
        (pow_nonneg ((hB T).1.trans (hB T).2.1) _)
    rw [h5]
    change _ ≤ ∑ j ∈ Finset.range T, lin κ ℓ q z (0 + j) k / z ^ K + _
    linarith
  · rw [h1 o ho]
    have h2 : act (occupancyTransition A κ ℓ m q) (fz κ K q z T) o ≤ 1 :=
      (act_mono hP (g' := fun _ ↦ 1) (fun o' ↦ min_le_left _ _) o).trans_eq (act_const hP 1 o)
    linarith

end Visits

section Avoid

variable {κ ℓ m : ℕ} {q : ℝ} {A : ℕ → ℝ} {K : ℕ}

open scoped Classical in
/-- Probability that a neutral lineage avoids classes `0, …, K` before time `j` and ends in a
state satisfying the visit-bound test `vis κ ℓ K q z 0 T c ≤ θ`. -/
private noncomputable def avd (κ ℓ K : ℕ) (q z θ : ℝ) (T : ℕ) : ℕ → ℕ → ℝ
  | 0, k => if vis κ ℓ K q z 0 T k ≤ θ then 1 else 0
  | j + 1, k => if k ≤ K then 0 else
      ∑ c : Fin (ℓ + 1), lumpedMutation κ ℓ q k c * avd κ ℓ K q z θ T j c

private theorem avd_mem (hκ : 2 ≤ κ) (hq : 0 < q ∧ q < 1) (z θ : ℝ) (T j : ℕ) {k : ℕ}
    (hk : k ≤ ℓ) : 0 ≤ avd κ ℓ K q z θ T j k ∧ avd κ ℓ K q z θ T j k ≤ 1 := by
  induction j generalizing k with
  | zero => simp only [avd]; split_ifs <;> norm_num
  | succ j ih =>
    simp only [avd]
    split_ifs
    · norm_num
    · refine ⟨Finset.sum_nonneg fun c _ ↦ mul_nonneg (lumpedMutation_nonneg hκ hq _ _)
        (ih (Nat.lt_succ_iff.mp c.2)).1, ?_⟩
      rw [← sum_lumpedMutation κ hk q]
      exact Finset.sum_le_sum fun c _ ↦ mul_le_of_le_one_right (lumpedMutation_nonneg hκ hq _ _)
        (ih (Nat.lt_succ_iff.mp c.2)).2

/-- A population avoids the classes `0, …, K` at least as well as independent lineages. -/
private theorem prod_avd_le_hit (hκ : 2 ≤ κ) (hA : ∀ k, 0 < A k) (hA_one : ∀ k, K < k → A k = 1)
    (hq : 0 < q ∧ q < 1) (hm : m ≠ 0) (z : ℝ) (T j : ℕ) (o : Occupancy ℓ m) :
    ∏ k : Fin (ℓ + 1), avd κ ℓ K q z (1 / (2 * m)) T j k ^ o.1 k ≤
      hit (occupancyTransition A κ ℓ m q) {o | fz κ K q z T o ≤ 1 / 2} j o := by
  have hP := isStoch_transition (A := A) (ℓ := ℓ) hκ hA hq hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hav : ∀ j (k : Fin (ℓ + 1)), 0 ≤ avd κ ℓ K q z (1 / (2 * m)) T j k ∧
      avd κ ℓ K q z (1 / (2 * m)) T j k ≤ 1 := fun j k ↦
    avd_mem hκ hq z _ T j (Nat.lt_succ_iff.mp k.2)
  have h0 : ∀ j (o : Occupancy ℓ m) (k : Fin (ℓ + 1)), o.1 k ≠ 0 →
      avd κ ℓ K q z (1 / (2 * m)) T j k = 0 →
      ∏ k : Fin (ℓ + 1), avd κ ℓ K q z (1 / (2 * m)) T j k ^ o.1 k = 0 := fun j o k h1 h2 ↦
    Finset.prod_eq_zero (Finset.mem_univ k) (by rw [h2, zero_pow h1])
  induction j generalizing o with
  | zero =>
    by_cases h : ∀ k : Fin (ℓ + 1), o.1 k ≠ 0 → vis κ ℓ K q z 0 T k ≤ 1 / (2 * m)
    · rw [hit_of_mem]
      · exact (Finset.prod_le_prod₀ (g := fun _ ↦ 1) (fun k _ ↦ pow_nonneg (hav 0 k).1 _)
          fun k _ ↦ pow_le_one₀ (hav 0 k).1 (hav 0 k).2).trans (by simp)
      · change fz κ K q z T o ≤ 1 / 2
        refine (min_le_right _ _).trans ?_
        calc ∑ k : Fin (ℓ + 1), (o.1 k : ℝ) * vis κ ℓ K q z 0 T k
            ≤ ∑ k : Fin (ℓ + 1), (o.1 k : ℝ) * (1 / (2 * m)) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              by_cases hk : o.1 k = 0
              · simp [hk]
              · exact mul_le_mul_of_nonneg_left (h k hk) (Nat.cast_nonneg _)
          _ = m * (1 / (2 * m)) := by
              rw [← Finset.sum_mul]
              congr 1
              exact_mod_cast o.2
          _ = 1 / 2 := by field_simp
    · push Not at h
      obtain ⟨k, h1, h2⟩ := h
      rw [h0 0 o k h1 (by simp only [avd]; exact ite_eq_right (not_le.mpr h2))]
      exact hit_nonneg hP _ _ _
  | succ j ih =>
    by_cases ho : o ∈ Zs K
    · refine le_trans ?_ (act_hit_le hP _ j o)
      refine le_trans ?_ (act_mono hP ih o)
      rw [act_prod o fun k ↦ avd κ ℓ K q z (1 / (2 * m)) T j k,
        sum_offspring_mul_neutral hA_one ho]
      have h1 : ∏ k : Fin (ℓ + 1), avd κ ℓ K q z (1 / (2 * m)) T (j + 1) k ^ o.1 k =
          ∏ k : Fin (ℓ + 1), (∑ c : Fin (ℓ + 1), lumpedMutation κ ℓ q k c *
            avd κ ℓ K q z (1 / (2 * m)) T j c) ^ o.1 k := by
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        by_cases hk : (k : ℕ) ≤ K
        · rw [ho k hk, pow_zero, pow_zero]
        · simp only [avd, hk, ite_false]
      rw [h1]
      exact prod_pow_le_mean hm o fun k ↦ Finset.sum_nonneg fun c _ ↦
        mul_nonneg (lumpedMutation_nonneg hκ hq _ _) (hav j c).1
    · simp only [Zs, Set.mem_ofPred_eq, not_forall] at ho
      obtain ⟨b, hb, hob⟩ := ho
      rw [h0 (j + 1) o b hob (by simp [avd, hb])]
      exact hit_nonneg hP _ _ _

/-- The failure probability of a lineage in terms of discounted visits. -/
private theorem one_sub_avd_le (hκ : 2 ≤ κ) (hq : 0 < q ∧ q < 1) (hs : q + q / ((κ : ℝ) - 1) ≤ 1)
    (hm : m ≠ 0) {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) (T j : ℕ) {k : ℕ} (hk : k ≤ ℓ) :
    1 - avd κ ℓ K q z (1 / (2 * m)) T j k ≤
      vis κ ℓ K q z 0 j k + 2 * m * vis κ ℓ K q z j T k := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hB : ∀ j, 0 ≤ (uv κ q z j).1 ∧ (uv κ q z j).1 ≤ (uv κ q z j).2 ∧ (uv κ q z j).2 ≤ 1 :=
    fun j ↦ uv_bounds hκ hq hs hz.le hz1 j
  have hl0 : ∀ j k, 0 ≤ lin κ ℓ q z j k / z ^ K := fun j k ↦ div_nonneg
    (mul_nonneg (pow_nonneg (hB j).1 _) (pow_nonneg ((hB j).1.trans (hB j).2.1) _)) (by positivity)
  have hv0 : ∀ i T k, 0 ≤ vis κ ℓ K q z i T k := fun i T k ↦ Finset.sum_nonneg fun j _ ↦ hl0 _ _
  induction j generalizing k with
  | zero =>
    simp only [avd]
    split_ifs with h
    · have := hv0 0 T k
      have := hv0 0 0 k
      nlinarith
    · push Not at h
      rw [div_lt_iff₀ (by positivity)] at h
      have := hv0 0 0 k
      linarith
  | succ j ih =>
    have e1 : vis κ ℓ K q z 0 (j + 1) k = vis κ ℓ K q z 1 j k + lin κ ℓ q z 0 k / z ^ K := by
      simp only [vis]
      rw [Finset.sum_range_succ']
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by rw [show 0 + (i + 1) = 1 + i by ring]
    simp only [avd]
    split_ifs with h
    · have h1 : 1 ≤ lin κ ℓ q z 0 k / z ^ K := by
        rw [one_le_div (by positivity)]
        simpa [lin, uv] using pow_le_pow_of_le_one hz.le hz1 h
      have h2 := hv0 1 j k
      have h3 := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * m) (hv0 (j + 1) T k)
      rw [e1]
      linarith
    · have h1 : 1 - ∑ c : Fin (ℓ + 1), lumpedMutation κ ℓ q k c *
          avd κ ℓ K q z (1 / (2 * m)) T j c = ∑ c : Fin (ℓ + 1), lumpedMutation κ ℓ q k c *
            (1 - avd κ ℓ K q z (1 / (2 * m)) T j c) := by
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, sum_lumpedMutation κ hk q]
      have h2 : ∑ c : Fin (ℓ + 1), lumpedMutation κ ℓ q k c *
          (vis κ ℓ K q z 0 j c + 2 * m * vis κ ℓ K q z j T c) =
          vis κ ℓ K q z 1 j k + 2 * m * vis κ ℓ K q z (j + 1) T k := by
        have h3 := sum_mutation_vis (κ := κ) (K := K) (q := q) hk z 0 j
        rw [zero_add] at h3
        rw [← sum_mutation_vis hk z j T, ← h3, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ ↦ by ring
      rw [h1, e1]
      refine (Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left
        (ih (Nat.lt_succ_iff.mp c.2)) (lumpedMutation_nonneg hκ hq _ _)).trans ?_
      rw [h2]
      linarith [hl0 0 k]

end Avoid

/-! ### Neutral estimates in the asymptotic regime -/

section Asym

private theorem eventually_poly_le_exp (C : ℝ) (N : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, C * (x + 1) ^ N ≤ Real.exp (c * x) := by
  have h := (isLittleO_pow_exp_pos_mul_atTop (k := N) hc).bound
    (by positivity : 0 < 1 / ((|C| + 1) * 2 ^ N))
  filter_upwards [h, eventually_ge_atTop 1] with x hx hx1
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    one_div_mul_eq_div, le_div_iff₀ (by positivity)] at hx
  have h1 : (x + 1) ^ N ≤ 2 ^ N * x ^ N := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) N
  calc C * (x + 1) ^ N ≤ (|C| + 1) * (2 ^ N * x ^ N) :=
        mul_le_mul (by linarith [le_abs_self C]) h1 (by positivity) (by positivity)
    _ ≤ _ := by linarith

variable {κ : ℕ} {q : ℝ}

/-- Short-time estimates of the site generating functions. -/
private theorem uv_short (hκ : 2 ≤ κ) (hq : 0 < q ∧ q < 1) (hs : q + q / ((κ : ℝ) - 1) ≤ 1)
    {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) (j : ℕ) :
    (uv κ q z j).1 ≤ z + j * q ∧ 1 - z - 2 * j * q ≤ (uv κ q z j).2 - (uv κ q z j).1 := by
  obtain ⟨h1, h2⟩ := div_mem_unit hκ hq
  induction j with
  | zero => simp [uv]
  | succ j ih =>
    obtain ⟨i1, i2, i3⟩ := uv_bounds hκ hq hs hz hz1 j
    have e1 : (uv κ q z j).2 - (uv κ q z j).1 ≤ 1 := by linarith
    have e2 := mul_le_mul h2 e1 (sub_nonneg.mpr i2) hq.1.le
    have e3 := mul_le_mul_of_nonneg_left e1 hq.1.le
    simp only [uv]
    push_cast
    constructor
    · linarith [ih.1]
    · linarith [ih.2]

private theorem uv_snd_le (hκ : 2 ≤ κ) (hq : 0 < q ∧ q < 1) (hs : q + q / ((κ : ℝ) - 1) ≤ 1)
    {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1 / 2) {J : ℕ} (hJ : 2 * J * q ≤ 1 / 4) {j : ℕ} (hj : j ≤ J) :
    (uv κ q z j).2 ≤ Real.exp (-(j * q / 4)) := by
  suffices h : (uv κ q z j).2 ≤ 1 - j * q / 4 by
    linarith [Real.add_one_le_exp (-((j : ℝ) * q / 4))]
  induction j with
  | zero => simp [uv]
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 := (uv_short hκ hq hs hz (by linarith) j).2
    have h3 : (j : ℝ) ≤ J := by exact_mod_cast (by omega : j ≤ J)
    have h4 : 2 * (j : ℝ) * q ≤ 1 / 4 := le_trans (by nlinarith [hq.1]) hJ
    have h5 : q * (1 / 4) ≤ q * ((uv κ q z j).2 - (uv κ q z j).1) :=
      mul_le_mul_of_nonneg_left (by linarith) hq.1.le
    simp only [uv]
    push_cast
    linarith

private theorem uv_snd_antitone (hκ : 2 ≤ κ) (hq : 0 < q ∧ q < 1)
    (hs : q + q / ((κ : ℝ) - 1) ≤ 1) {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    Antitone fun j ↦ (uv κ q z j).2 :=
  antitone_nat_of_succ_le fun j ↦ by
    have := uv_bounds hκ hq hs hz hz1 j
    simp only [uv]
    nlinarith [hq.1, this.2.1]

private theorem rho_pow_le (hκ : 2 ≤ κ) (hq : 0 < q ∧ q < 1) (hs : q + q / ((κ : ℝ) - 1) ≤ 1)
    (j : ℕ) : 0 ≤ (1 - (q + q / ((κ : ℝ) - 1))) ^ j ∧
      (1 - (q + q / ((κ : ℝ) - 1))) ^ j ≤ Real.exp (-(j * q)) := by
  have h1 := (div_mem_unit hκ hq).1
  refine ⟨pow_nonneg (by linarith) _, ?_⟩
  calc (1 - (q + q / ((κ : ℝ) - 1))) ^ j ≤ Real.exp (-q) ^ j :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-q)]) j
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

variable {A : ℕ → ℝ} {K : ℕ} {a α : ℝ} {ℓ m : ℕ → ℕ} {q : ℕ → ℝ}

private theorem Reg.basic (R : Reg κ A K a α ℓ m q) : ∀ᶠ n in atTop,
    q n + q n / ((κ : ℝ) - 1) ≤ 1 ∧ a / 2 ≤ ℓ n * q n ∧ ℓ n * q n ≤ 2 * a ∧
      (m n : ℝ) ≤ 2 * α * ℓ n ∧ α / 2 * ℓ n ≤ m n := by
  filter_upwards [R.hq0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    R.hℓq.eventually (lt_mem_nhds (by linarith [R.ha] : a / 2 < a)),
    R.hℓq.eventually (gt_mem_nhds (by linarith [R.ha] : a < 2 * a)),
    R.hmℓ.eventually (gt_mem_nhds (by linarith [R.hα] : α < 2 * α)),
    R.hmℓ.eventually (lt_mem_nhds (by linarith [R.hα] : α / 2 < α)),
    R.hℓ.eventually_ge_atTop 1] with n h1 h2 h3 h4 h5 h6
  have h7 : (0 : ℝ) < ℓ n := by exact_mod_cast h6
  rw [div_lt_iff₀ h7] at h4
  rw [lt_div_iff₀ h7] at h5
  exact ⟨by linarith [(div_mem_unit R.two_le (R.hq n)).2], h2.le, h3.le, h4.le, h5.le⟩

/-- Discovery of the classes `0, …, K` by neutral drift. -/
private theorem Reg.discovery (R : Reg κ A K a α ℓ m q) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, ∀ᶠ n in atTop, ∀ o : Occupancy (ℓ n) (m n),
      Real.exp (-((Real.log κ + ε) * ℓ n)) ≤
        hit (occupancyTransition A κ (ℓ n) (m n) (q n)) (Zs K)ᶜ (T * ℓ n) o := by
  have hκ0 : (0 : ℝ) < κ := by exact_mod_cast (by have := R.two_le; omega : 0 < κ)
  have h1 : Real.exp (-ε) < 1 := by simpa using hε
  have ha := R.ha
  obtain ⟨T, hT⟩ : ∃ T : ℕ, Real.exp (-(T * (a / 2))) ≤ 1 - Real.exp (-ε) := by
    have h2 : Tendsto (fun T : ℕ ↦ Real.exp (-((T : ℝ) * (a / 2)))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
    obtain ⟨T, hT⟩ := (h2.eventually (gt_mem_nhds (by linarith : 0 < 1 - Real.exp (-ε)))).exists
    exact ⟨T, hT.le⟩
  refine ⟨T, ?_⟩
  filter_upwards [R.basic] with n ⟨hs, h2, _, _, _⟩ o
  refine le_trans ?_ (lin_le_hit R.two_le R.pos R.one (R.hq n) hs
    (by have := R.m_one n; omega) (T * ℓ n) o)
  have h3 := (rho_pow_le R.two_le (R.hq n) hs (T * ℓ n)).2
  have h4 : Real.exp (-(((T * ℓ n : ℕ) : ℝ) * q n)) ≤ Real.exp (-(T * (a / 2))) := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  have h5 : Real.exp (-(Real.log κ + ε)) ≤ (uv κ (q n) 0 (T * ℓ n)).1 := by
    rw [(uv_eq R.two_le (q n) 0 _).1, neg_add, Real.exp_add, Real.exp_neg (Real.log κ),
      Real.exp_log hκ0, inv_mul_eq_div, ← sub_div]
    refine div_le_div_of_nonneg_right ?_ hκ0.le
    linarith
  calc Real.exp (-((Real.log κ + ε) * ℓ n)) = Real.exp (-(Real.log κ + ε)) ^ ℓ n := by
        rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h5 _

/-- Generating-function decay estimate with exponent slack `ε` (combined with `act_fz_le`, it
gives a one-sided bound on the conditional mean increase of `fz` over a step). -/
private theorem Reg.exists_drift (R : Reg κ A K a α ℓ m q) {ε z : ℝ} (hε : 0 < ε) (hz : 0 ≤ z)
    (hzε : ((κ : ℝ) - 1) * z ≤ ε / 2) : ∃ T : ℕ, 0 < T ∧ ∀ᶠ n in atTop,
      (uv κ (q n) z (T * ℓ n)).2 ^ ℓ n ≤ Real.exp (-((Real.log κ - ε) * ℓ n)) := by
  have hκ0 : (0 : ℝ) < κ := by exact_mod_cast (by have := R.two_le; omega : 0 < κ)
  have hκ1 : (1 : ℝ) ≤ (κ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ κ := by exact_mod_cast R.two_le
    linarith
  have ha := R.ha
  obtain ⟨T, hT, hT0⟩ : ∃ T : ℕ, Real.exp (-(T * (a / 2))) ≤ ε / (2 * κ) ∧ 0 < T := by
    have h2 : Tendsto (fun T : ℕ ↦ Real.exp (-((T : ℝ) * (a / 2)))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
    obtain ⟨T, hT, h0⟩ := ((h2.eventually (gt_mem_nhds (by positivity : 0 < ε / (2 * κ)))).and
      (eventually_gt_atTop 0)).exists
    exact ⟨T, hT.le, h0⟩
  refine ⟨T, hT0, ?_⟩
  filter_upwards [R.basic] with n ⟨hs, h2, _, _, _⟩
  obtain ⟨h30, h3⟩ := rho_pow_le R.two_le (R.hq n) hs (T * ℓ n)
  have h4 : Real.exp (-(((T * ℓ n : ℕ) : ℝ) * q n)) ≤ Real.exp (-(T * (a / 2))) := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  have h6 := (h3.trans h4).trans hT
  have h5 : (uv κ (q n) z (T * ℓ n)).2 ≤ Real.exp (-(Real.log κ - ε)) := by
    have h10 : Real.exp (-(Real.log κ - ε)) = Real.exp ε / κ := by
      rw [neg_sub, Real.exp_sub, Real.exp_log hκ0]
    rw [(uv_eq R.two_le (q n) z _).2, h10, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hκ0.le
    have h7 : ((κ : ℝ) - 1) * (1 - z) * (1 - (q n + q n / ((κ : ℝ) - 1))) ^ (T * ℓ n) ≤
        κ * (ε / (2 * κ)) := by
      refine mul_le_mul ?_ h6 h30 hκ0.le
      nlinarith
    have h8 : (κ : ℝ) * (ε / (2 * κ)) = ε / 2 := by field_simp
    linarith [Real.add_one_le_exp ε]
  have h9 : 0 ≤ (uv κ (q n) z (T * ℓ n)).2 := by
    rw [(uv_eq R.two_le (q n) z _).2]
    by_cases hz1 : z ≤ 1
    · have := mul_nonneg (mul_nonneg (by linarith : 0 ≤ (κ : ℝ) - 1) (sub_nonneg.mpr hz1)) h30
      positivity
    · have h10 : (1 - (q n + q n / ((κ : ℝ) - 1))) ^ (T * ℓ n) ≤ 1 :=
        pow_le_one₀ (by linarith) (by linarith [(R.hq n).1, (div_mem_unit R.two_le (R.hq n)).1])
      rw [← add_div]
      refine div_nonneg ?_ hκ0.le
      nlinarith [mul_nonneg (by linarith : 0 ≤ (κ : ℝ) - 1) (by linarith : 0 ≤ z - 1)]
  calc (uv κ (q n) z (T * ℓ n)).2 ^ ℓ n ≤ Real.exp (-(Real.log κ - ε)) ^ ℓ n :=
        pow_le_pow_left₀ h9 h5 _
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

end Asym

section AvoidAsym

variable {κ : ℕ} {A : ℕ → ℝ} {K : ℕ} {a α : ℝ} {ℓ m : ℕ → ℕ} {q : ℕ → ℝ}

private theorem tendsto_sqrt (hℓ : Tendsto ℓ atTop atTop) :
    Tendsto (fun n ↦ Nat.sqrt (ℓ n)) atTop atTop :=
  tendsto_atTop.mpr fun b ↦ by
    filter_upwards [hℓ.eventually_ge_atTop (b * b)] with n hn
    exact Nat.le_sqrt.mpr hn

/-- A neutral population moves away from the classes `0, …, K` with a probability that is not
exponentially small. -/
private theorem Reg.avoid (R : Reg κ A K a α ℓ m q) {ε : ℝ} (hε : 0 < ε) :
    ∃ z₀ > 0, z₀ ≤ 1 / 2 ∧ ∀ z, 0 < z → z ≤ z₀ → ∀ T : ℕ, ∀ᶠ n in atTop,
      ∀ o ∈ (Zs K : Set (Occupancy (ℓ n) (m n))), Real.exp (-(ε * m n)) ≤
        hit (occupancyTransition A κ (ℓ n) (m n) (q n))
          {o | fz κ K (q n) z (T * ℓ n) o ≤ 1 / 2} (Nat.sqrt (ℓ n)) o := by
  have ha := R.ha
  have hα := R.hα
  set δ := 1 - Real.exp (-ε) with hδ
  have hδ0 : 0 < δ := by
    have : Real.exp (-ε) < 1 := by simpa using hε
    linarith
  set θ := Real.exp (-(a / 16)) with hθ
  have hθ0 : 0 < θ := Real.exp_pos _
  have hθ1 : θ < 1 := by simpa [hθ] using ha
  have hθ2 : 0 < 1 - θ := by linarith
  refine ⟨min (1 / 2) (δ * (1 - θ) / (2 * 2 ^ (K + 1))), by positivity, min_le_left _ _,
    fun z hz hz₀ T ↦ ?_⟩
  have hz1 : z ≤ 1 / 2 := hz₀.trans (min_le_left _ _)
  have hz2 : 2 ^ (K + 1) * z / (1 - θ) ≤ δ / 2 := by
    have := hz₀.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    rw [div_le_iff₀ hθ2]
    linarith
  have hsq := tendsto_sqrt R.hℓ
  have hsqR : Tendsto (fun n ↦ ((Nat.sqrt (ℓ n) : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hsq
  filter_upwards [R.basic, hsqR.eventually_ge_atTop (2 * a / min (1 / 8) z),
    hsqR.eventually (eventually_poly_le_exp (4 * α * T / z ^ K * (2 / δ)) 4
      (by positivity : 0 < a / 8)), hsq.eventually_ge_atTop 1,
    R.hℓ.eventually_ge_atTop (2 * (K + 1))] with n ⟨hs, h1, h2, h3, _⟩ h4 h5 h6 h7
  intro o ho
  set J := Nat.sqrt (ℓ n) with hJ
  have hq := R.hq n
  have hm : m n ≠ 0 := by have := R.m_one n; omega
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast h6
  have hJ1 : (J : ℝ) * J ≤ ℓ n := by exact_mod_cast Nat.sqrt_le (ℓ n)
  have hJ2 : (ℓ n : ℝ) ≤ (J + 1) * (J + 1) := by
    exact_mod_cast (Nat.lt_succ_sqrt (ℓ n)).le
  have hmin : 0 < min (1 / 8 : ℝ) z := lt_min (by norm_num) hz
  have hJq : (J : ℝ) * q n ≤ min (1 / 8) z := by
    rw [div_le_iff₀ hmin] at h4
    have h8 : (J : ℝ) * (J * q n) ≤ J * min (1 / 8) z := by
      calc (J : ℝ) * (J * q n) = J * J * q n := by ring
        _ ≤ ℓ n * q n := mul_le_mul_of_nonneg_right hJ1 hq.1.le
        _ ≤ _ := h2.trans h4
    exact le_of_mul_le_mul_left h8 hJ0
  have hJq1 : 2 * (J : ℝ) * q n ≤ 1 / 4 := by linarith [min_le_left (1 / 8 : ℝ) z]
  have hB : ∀ j, 0 ≤ (uv κ (q n) z j).1 ∧ (uv κ (q n) z j).1 ≤ (uv κ (q n) z j).2 ∧
      (uv κ (q n) z j).2 ≤ 1 := fun j ↦ uv_bounds R.two_le hq hs hz.le (by linarith) j
  have hv := fun j (hj : j ≤ J) ↦ uv_snd_le R.two_le hq hs hz.le hz1 hJq1 hj
  have key : ∀ k : ℕ, K < k → k ≤ ℓ n →
      1 - avd κ (ℓ n) K (q n) z (1 / (2 * m n)) (T * ℓ n) J k ≤ δ := by
    intro k hk hkl
    refine (one_sub_avd_le R.two_le hq hs hm hz (by linarith) (T * ℓ n) J hkl).trans ?_
    have t1 : vis κ (ℓ n) K (q n) z 0 J k ≤ δ / 2 := by
      refine le_trans ?_ hz2
      calc vis κ (ℓ n) K (q n) z 0 J k ≤ ∑ j ∈ Finset.range J, 2 ^ (K + 1) * z * θ ^ j := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj' : j ≤ J := (Finset.mem_range.mp hj).le
            rw [zero_add, div_le_iff₀ (by positivity)]
            obtain ⟨b0, b1, b2⟩ := hB j
            have b3 := b0.trans b1
            have e1 : (uv κ (q n) z j).1 ≤ 2 * z := by
              have := (uv_short R.two_le hq hs hz.le (by linarith) j).1
              have h9 : (j : ℝ) * q n ≤ J * q n :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hj') hq.1.le
              linarith [min_le_right (1 / 8 : ℝ) z]
            have e2 : (uv κ (q n) z j).2 ^ (ℓ n - (K + 1)) ≤ θ ^ j := by
              refine (pow_le_pow_left₀ b3 (hv j hj') _).trans ?_
              rw [← Real.exp_nat_mul, hθ, ← Real.exp_nat_mul, Nat.cast_sub (by omega)]
              refine Real.exp_le_exp.mpr ?_
              have h9 : (ℓ n : ℝ) / 2 ≤ ℓ n - ((K + 1 : ℕ) : ℝ) := by
                have : (2 * (K + 1) : ℕ) ≤ (ℓ n : ℝ) := by exact_mod_cast h7
                push_cast at this ⊢
                linarith
              have h10 := mul_le_mul_of_nonneg_right h9 hq.1.le
              have h11 : a / 4 ≤ (ℓ n - ((K + 1 : ℕ) : ℝ)) * q n := by linarith
              have h12 := mul_le_mul_of_nonneg_left h11 (Nat.cast_nonneg (α := ℝ) j)
              linarith
            have e3 : lin κ (ℓ n) (q n) z j k ≤
                (uv κ (q n) z j).1 ^ (K + 1) * (uv κ (q n) z j).2 ^ (ℓ n - (K + 1)) := by
              rw [lin, show (uv κ (q n) z j).1 ^ k = (uv κ (q n) z j).1 ^ (K + 1) *
                (uv κ (q n) z j).1 ^ (k - (K + 1)) by rw [← pow_add]; congr 1; omega,
                show (uv κ (q n) z j).2 ^ (ℓ n - (K + 1)) = (uv κ (q n) z j).2 ^ (k - (K + 1)) *
                (uv κ (q n) z j).2 ^ (ℓ n - k) by rw [← pow_add]; congr 1; omega, mul_assoc]
              gcongr
            refine e3.trans ((mul_le_mul (pow_le_pow_left₀ b0 e1 _) e2 (pow_nonneg b3 _)
              (by positivity)).trans (le_of_eq ?_))
            rw [mul_pow, pow_succ z K]
            ring
        _ = 2 ^ (K + 1) * z * ∑ j ∈ Finset.range J, θ ^ j := by rw [Finset.mul_sum]
        _ ≤ 2 ^ (K + 1) * z * (1 - θ)⁻¹ :=
            mul_le_mul_of_nonneg_left ((Summable.sum_le_tsum _ (fun j _ ↦ by positivity)
              (summable_geometric_of_lt_one hθ0.le hθ1)).trans_eq
                (tsum_geometric_of_lt_one hθ0.le hθ1)) (by positivity)
        _ = _ := by rw [div_eq_mul_inv]
    have t2 : 2 * (m n : ℝ) * vis κ (ℓ n) K (q n) z J (T * ℓ n) k ≤ δ / 2 := by
      have e1 : vis κ (ℓ n) K (q n) z J (T * ℓ n) k ≤
          (T * ℓ n : ℕ) * (Real.exp (-(a / 8 * J)) / z ^ K) := by
        rw [← nsmul_eq_mul, ← Finset.card_range (T * ℓ n), ← Finset.sum_const,
          Finset.card_range]
        refine Finset.sum_le_sum fun j _ ↦ div_le_div_of_nonneg_right ?_ (by positivity)
        obtain ⟨b0, b1, b2⟩ := hB (J + j)
        have b3 := b0.trans b1
        calc lin κ (ℓ n) (q n) z (J + j) k ≤
              (uv κ (q n) z (J + j)).2 ^ k * (uv κ (q n) z (J + j)).2 ^ (ℓ n - k) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ b0 b1 _) (pow_nonneg b3 _)
          _ = (uv κ (q n) z (J + j)).2 ^ ℓ n := by rw [← pow_add]; congr 1; omega
          _ ≤ Real.exp (-(J * q n / 4)) ^ ℓ n := pow_le_pow_left₀ b3
              ((uv_snd_antitone R.two_le hq hs hz.le (by linarith) (Nat.le_add_right J j)).trans
                (hv J le_rfl)) _
          _ ≤ _ := by
              rw [← Real.exp_nat_mul]
              refine Real.exp_le_exp.mpr ?_
              have := mul_le_mul_of_nonneg_left h1 hJ0.le
              linarith
      have hE := Real.exp_pos (-(a / 8 * J))
      have e2 : Real.exp (-(a / 8 * J)) * Real.exp (a / 8 * J) = 1 := by
        rw [← Real.exp_add]; simp
      have e3 : (m n : ℝ) * ℓ n ≤ 2 * α * (J + 1) ^ 4 := by
        have h8 : (ℓ n : ℝ) * ℓ n ≤ ((J + 1) * (J + 1)) * ((J + 1) * (J + 1)) :=
          mul_le_mul hJ2 hJ2 (Nat.cast_nonneg _) (by positivity)
        calc (m n : ℝ) * ℓ n ≤ 2 * α * ℓ n * ℓ n :=
              mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _)
          _ = 2 * α * (ℓ n * ℓ n) := by ring
          _ ≤ 2 * α * (((J + 1) * (J + 1)) * ((J + 1) * (J + 1))) :=
              mul_le_mul_of_nonneg_left h8 (by positivity)
          _ = _ := by ring
      calc 2 * (m n : ℝ) * vis κ (ℓ n) K (q n) z J (T * ℓ n) k
          ≤ 2 * (m n : ℝ) * ((T * ℓ n : ℕ) * (Real.exp (-(a / 8 * J)) / z ^ K)) :=
            mul_le_mul_of_nonneg_left e1 (by positivity)
        _ = (m n * ℓ n) * (2 * T / z ^ K * Real.exp (-(a / 8 * J))) := by push_cast; ring
        _ ≤ (2 * α * (J + 1) ^ 4) * (2 * T / z ^ K * Real.exp (-(a / 8 * J))) :=
            mul_le_mul_of_nonneg_right e3 (by positivity)
        _ = δ / 2 * ((4 * α * T / z ^ K * (2 / δ) * (J + 1) ^ 4) * Real.exp (-(a / 8 * J))) := by
            field_simp
            ring
        _ ≤ δ / 2 * (Real.exp (a / 8 * J) * Real.exp (-(a / 8 * J))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5 hE.le) (by positivity)
        _ = δ / 2 := by rw [mul_comm (Real.exp _), e2, mul_one]
    linarith
  refine le_trans ?_ (prod_avd_le_hit R.two_le R.pos R.one hq hm z (T * ℓ n) J o)
  have hsum : Real.exp (-(ε * m n)) = ∏ k : Fin (ℓ n + 1), Real.exp (-ε) ^ o.1 k := by
    rw [Finset.prod_pow_eq_pow_sum, o.2, ← Real.exp_nat_mul]
    congr 1
    ring
  rw [hsum]
  refine Finset.prod_le_prod₀ (fun k _ ↦ by positivity) fun k _ ↦ ?_
  by_cases hk : (k : ℕ) ≤ K
  · rw [ho k hk, pow_zero, pow_zero]
  · refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ _
    linarith [key k (not_le.mp hk) (Nat.lt_succ_iff.mp k.2)]

end AvoidAsym

/-! ### The fixed point and the orbits of the limiting map -/

section Fix

/-- The triangular matrix behind `wmat`. -/
private noncomputable def wtri (A : ℕ → ℝ) (K : ℕ) (a : ℝ) (h i : ℕ) : ℝ :=
  if h ≤ i then wmat A K a h i else 0

/-- The coordinates of the dominant direction. -/
private noncomputable def coef (W : ℕ → ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => (∑ h : Fin (j + 1), coef W h * W h (j + 1)) / (W 0 0 - W (j + 1) (j + 1))

variable {A : ℕ → ℝ} {K : ℕ} {a : ℝ}

private theorem wfin_eq (h i : Fin (K + 2)) : wfin A K a h i = wtri A K a h i := by
  unfold wfin wtri
  split_ifs with hh
  · rfl
  · have h1 : (i : ℕ) ≤ K := by omega
    simp [wmat, lp, pw, h1, hh]

private theorem wtri_lt (h i : ℕ) (hi : i < h) : wtri A K a h i = 0 := by
  simp [wtri, not_le.mpr hi]

private theorem wtri_pos (hA : ∀ k, 0 < A k) (ha : 0 < a) (h i : ℕ) (hi : h ≤ i) :
    0 < wtri A K a h i := by
  simp only [wtri, hi, ite_true, wmat, lp]
  refine mul_pos (hA h) ?_
  split_ifs
  · simp only [pw, hi, ite_true]
    positivity
  · linarith [sum_pw_lt ha h (K + 1)]

private theorem wtri_diag (hA_one : ∀ k, K < k → A k = 1) (j : ℕ) :
    wtri A K a j j = if j ≤ K then A j * Real.exp (-a) else 1 := by
  simp only [wtri, le_refl, ite_true, wmat, lp]
  split_ifs with h
  · simp [pw]
  · rw [hA_one j (not_le.mp h), one_mul, Finset.sum_eq_zero, sub_zero]
    intro i hi
    have := Finset.mem_range.mp hi
    simp [pw, show ¬ j ≤ i by omega]

/-- The orbit of a point of the simplex, as a sequence of functions on `ℕ`. -/
private noncomputable def orb (A : ℕ → ℝ) (K : ℕ) (a : ℝ) (s : Fin (K + 2) → ℝ) (n i : ℕ) : ℝ :=
  if hi : i < K + 2 then ((gmap (wfin A K a) (bfin A K))^[n] s) ⟨i, hi⟩ else 0

private theorem orb_apply (s : Fin (K + 2) → ℝ) (n : ℕ) (i : Fin (K + 2)) :
    orb A K a s n i = ((gmap (wfin A K a) (bfin A K))^[n] s) i := by
  simp [orb]

private theorem orb_rec (s : Fin (K + 2) → ℝ) (n i : ℕ) (hi : i < K + 2) :
    orb A K a s (n + 1) i = (fit (bfin A K) ((gmap (wfin A K a) (bfin A K))^[n] s))⁻¹ *
      ∑ h ∈ Finset.range (K + 2), orb A K a s n h * wtri A K a h i := by
  have h1 := orb_apply (A := A) (a := a) s (n + 1) ⟨i, hi⟩
  simp only at h1
  rw [h1, Function.iterate_succ_apply', ← Fin.sum_univ_eq_sum_range
    (fun h ↦ orb A K a s n h * wtri A K a h i) (K + 2)]
  simp only [gmap, orb_apply, ← wfin_eq _ (⟨i, hi⟩ : Fin (K + 2))]
  rw [div_eq_inv_mul]

private theorem sum_orb (hA : ∀ k, 0 < A k) (ha : 0 < a) {s : Fin (K + 2) → ℝ}
    (hs : s ∈ smp (Fin (K + 2))) (n : ℕ) : ∑ i ∈ Finset.range (K + 2), orb A K a s n i = 1 := by
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ orb A K a s n i) (K + 2)]
  simp only [orb_apply]
  exact (iterate_gmap_mem (isSel_wfin hA K ha) hs n).2

private theorem orb_nonneg (hA : ∀ k, 0 < A k) (ha : 0 < a) {s : Fin (K + 2) → ℝ}
    (hs : s ∈ smp (Fin (K + 2))) (n i : ℕ) : 0 ≤ orb A K a s n i := by
  unfold orb
  split_ifs with hi
  · exact (iterate_gmap_mem (isSel_wfin hA K ha) hs n).1 _
  · exact le_rfl

/-- The limits of the orbits form a finite set, reduced to the master-free state below the error
threshold. -/
private theorem exists_limits (hA : ∀ k, 0 < A k) (hA_one : ∀ k, K < k → A k = 1) (ha : 0 < a) :
    ∃ S : Set (Fin (K + 2) → ℝ), S.Finite ∧
      (∀ s ∈ smp (Fin (K + 2)), ∃ x ∈ S,
        Tendsto (fun n ↦ (gmap (wfin A K a) (bfin A K))^[n] s) atTop (𝓝 x)) ∧
      ((∀ h ≤ K, A h * Real.exp (-a) ≤ 1) → ∀ x ∈ S, x (Fin.last (K + 1)) = 1) := by
  obtain ⟨S, hS, _, h2, h3⟩ := exists_finite_orbit_limits (N := K + 2) (W := wtri A K a)
    wtri_lt (fun h i hi _ ↦ wtri_pos hA ha h i hi) (K + 2) le_rfl
  refine ⟨(fun L (i : Fin (K + 2)) ↦ L i) '' S, hS.image _, fun s hs ↦ ?_, fun hsub x hx ↦ ?_⟩
  · have hsel := isSel_wfin hA K ha
    rcases h3 (orb A K a s) (fun n ↦ (fit (bfin A K) ((gmap (wfin A K a) (bfin A K))^[n] s))⁻¹)
      (orb_nonneg hA ha hs) (fun n ↦ inv_pos.mpr (fit_pos hsel (iterate_gmap_mem hsel hs n)))
      (orb_rec s) with h | ⟨L, hL, _, h⟩
    · exact absurd (sum_orb hA ha hs 0) (by
        rw [Finset.sum_eq_zero fun i hi ↦ h 0 i (Finset.mem_range.mp hi)]
        norm_num)
    · refine ⟨_, Set.mem_image_of_mem _ hL, tendsto_pi_nhds.mpr fun i ↦ ?_⟩
      have := h i i.2
      simp only [sum_orb hA ha hs, div_one, orb_apply] at this
      exact this
  · obtain ⟨L, hL, rfl⟩ := hx
    have := h2 L hL (by omega) (fun h hh ↦ by
      rw [wtri_diag hA_one, wtri_diag hA_one, show K + 2 - 1 = K + 1 by omega]
      have h1 : h ≤ K := by omega
      simp only [h1, ite_true, show ¬ K + 1 ≤ K by omega, ite_false]
      exact hsub h h1) (K + 1) (by omega)
    simpa using this

/-- The fixed point with positive master proportion, above the error threshold. -/
private theorem exists_rho (hA : ∀ k, 0 < A k) (hA_max : ∀ k, 1 ≤ k → A k < A 0)
    (hA_one : ∀ k, K < k → A k = 1) (ha : 0 < a) (hth : 1 < A 0 * Real.exp (-a)) :
    ∃ ρ : Fin (K + 2) → ℝ, Hyp (wfin A K a) (bfin A K) ρ ∧
      fit (bfin A K) ρ = A 0 * Real.exp (-a) ∧
      ∀ s ∈ smp (Fin (K + 2)), 0 < s 0 →
        Tendsto (fun n ↦ (gmap (wfin A K a) (bfin A K))^[n] s) atTop (𝓝 ρ) := by
  have hsel := isSel_wfin hA K ha
  set W := wtri A K a with hW
  set C := coef W with hC
  have hW00 : W 0 0 = A 0 * Real.exp (-a) := by rw [hW, wtri_diag hA_one]; simp
  have hdom : ∀ j, 0 < j → W j j < W 0 0 := by
    intro j hj
    rw [hW00, hW, wtri_diag hA_one]
    split_ifs
    · exact mul_lt_mul_of_pos_right (hA_max j hj) (Real.exp_pos _)
    · exact hth
  have hCpos : ∀ j, 0 < C j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      cases j with
      | zero => simp [hC, coef]
      | succ j =>
        rw [hC, coef]
        refine div_pos (Finset.sum_pos (fun h _ ↦ mul_pos (ih h (by omega))
          (wtri_pos hA ha _ _ (by omega))) ⟨0, Finset.mem_univ _⟩)
          (sub_pos.mpr (hdom _ (Nat.succ_pos j)))
  have hCrec : ∀ j, 0 < j → (W 0 0 - W j j) * C j = ∑ h ∈ Finset.range j, C h * W h j := by
    intro j hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have h1 : C (j + 1) = (∑ h : Fin (j + 1), C h * W h (j + 1)) /
        (W 0 0 - W (j + 1) (j + 1)) := by rw [hC, coef]
    rw [Nat.succ_eq_add_one, h1, mul_div_cancel₀ _ (sub_pos.mpr (hdom _ hj)).ne',
      Fin.sum_univ_eq_sum_range (fun h ↦ C h * W h (j + 1)) (j + 1)]
  set Q := ∑ i : Fin (K + 2), C i with hQ
  have hQ0 : 0 < Q := Finset.sum_pos (fun i _ ↦ hCpos i) ⟨0, Finset.mem_univ _⟩
  have hlin : ∀ i : Fin (K + 2), ∑ h : Fin (K + 2), C h * wfin A K a h i = W 0 0 * C i := by
    intro i
    simp only [wfin_eq]
    rw [Fin.sum_univ_eq_sum_range (fun h ↦ C h * W h i) (K + 2),
      sum_range_eq_of_triangular (N := K + 2) wtri_lt C (Nat.lt_succ_self i) (by omega),
      Finset.sum_range_succ]
    rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
    · rw [h]; simp; ring
    · rw [← hCrec i h]; ring
  set ρ : Fin (K + 2) → ℝ := fun i ↦ C i / Q with hρ
  have hρm : ρ ∈ smp (Fin (K + 2)) :=
    ⟨fun i ↦ (div_pos (hCpos i) hQ0).le, by
      simp only [hρ]
      rw [← Finset.sum_div, div_self hQ0.ne']⟩
  have hlin' : ∀ i : Fin (K + 2), ∑ h : Fin (K + 2), ρ h * wfin A K a h i = W 0 0 * ρ i := by
    intro i
    simp only [hρ, div_mul_eq_mul_div]
    rw [← Finset.sum_div, hlin i]
    ring
  have hfit : fit (bfin A K) ρ = W 0 0 := by
    have h1 : ∑ i, ∑ h, ρ h * wfin A K a h i = fit (bfin A K) ρ := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hsel.sum_eq]
      rfl
    rw [← h1, Finset.sum_congr rfl fun i _ ↦ hlin' i, ← Finset.mul_sum, hρm.2, mul_one]
  have hW0 : 0 < W 0 0 := by rw [hW00]; linarith
  refine ⟨ρ, ⟨hsel, hρm, fun i ↦ div_pos (hCpos i) hQ0, ?_⟩, hfit.trans hW00, fun s hs hs0 ↦ ?_⟩
  · funext i
    rw [gmap, hlin' i, hfit, mul_div_cancel_left₀ _ hW0.ne']
  · obtain ⟨h1, h2⟩ := tendsto_ratio_first (N := K + 2) (W := W) wtri_lt (by omega)
      (fun h i hi _ ↦ wtri_pos hA ha h i hi) (fun j hj _ ↦ hdom j hj) (C := C)
      (by rw [hC, coef]) (fun j hj _ ↦ hCrec j hj) (x := orb A K a s)
      (c := fun n ↦ (fit (bfin A K) ((gmap (wfin A K a) (bfin A K))^[n] s))⁻¹)
      (fun n ↦ inv_pos.mpr (fit_pos hsel (iterate_gmap_mem hsel hs n))) (orb_rec s)
      (by have := orb_apply (A := A) (a := a) s 0 0; simp only [Fin.val_zero] at this
          rw [this]; exact hs0)
    have h3 : Tendsto (fun n ↦ ∑ i : Fin (K + 2), orb A K a s n i / orb A K a s n 0) atTop
        (𝓝 Q) := tendsto_finsetSum _ fun i _ ↦ h2 i i.2
    have h4 : ∀ n, ∑ i : Fin (K + 2), orb A K a s n i / orb A K a s n 0 =
        (orb A K a s n 0)⁻¹ := fun n ↦ by
      rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun i ↦ orb A K a s n i) (K + 2),
        sum_orb hA ha hs, one_div]
    simp only [h4] at h3
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    refine ((h2 i i.2).div h3 hQ0.ne').congr fun n ↦ ?_
    have := (h1 n).ne'
    rw [← orb_apply, Pi.div_apply, div_inv_eq_mul, div_mul_cancel₀ _ this]

end Fix

/-! ### Following the limiting map -/

section Flow

variable {κ : ℕ} {A : ℕ → ℝ} {K : ℕ} {a α : ℝ} {ℓ m : ℕ → ℕ} {q : ℕ → ℝ}

private theorem act_frq_le {ℓ m : ℕ} {q : ℝ} (hκ : 2 ≤ κ) (hA : ∀ k, 0 < A k)
    (hq : 0 < q ∧ q < 1) (hm : m ≠ 0) (o : Occupancy ℓ m) {g : (Fin (K + 2) → ℝ) → ℝ} {c : ℝ}
    (hg : ∀ t ∈ smp (Fin (K + 2)),
      wt (lumpLaw K (offspringClassProb A κ ℓ q o.1)) t ^ m * g t ≤ c)
    (hg0 : ∀ t ∈ smp (Fin (K + 2)), 0 ≤ g t) (hc : 0 ≤ c) :
    act (occupancyTransition A κ ℓ m q) (fun o' ↦ g (frq K o')) o ≤ ((m : ℝ) + 1) ^ (K + 2) * c :=
  sum_multinomial_frq_le K hm (offspringClassProb_nonneg hκ hA hq o.1) hg hg0 hc

private theorem lumpLaw_mem {ℓ m : ℕ} {q : ℝ} (hκ : 2 ≤ κ) (hA : ∀ k, 0 < A k)
    (hq : 0 < q ∧ q < 1) (hm : m ≠ 0) (o : Occupancy ℓ m) :
    lumpLaw K (offspringClassProb A κ ℓ q o.1) ∈ smp (Fin (K + 2)) :=
  ⟨lumpLaw_nonneg K (offspringClassProb_nonneg hκ hA hq o.1), by
    rw [sum_lumpLaw, sum_offspring hA hm o]⟩

private theorem Reg.eventually_poly (R : Reg κ A K a α ℓ m q) (C : ℝ) (N : ℕ) {c : ℝ}
    (hc : 0 < c) : ∀ᶠ n in atTop, C * ((m n : ℝ) + 1) ^ N ≤ Real.exp (c * m n) :=
  (tendsto_natCast_atTop_atTop.comp R.hm).eventually (eventually_poly_le_exp C N hc)

/-- One step of the chain stays close to the limiting map up to an exponentially small
probability. -/
private theorem Reg.step_far (R : Reg κ A K a α ℓ m q) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ o : Occupancy (ℓ n) (m n),
      act (occupancyTransition A κ (ℓ n) (m n) (q n)) (fun o' ↦ ind
        {t : Fin (K + 2) → ℝ | ∃ i, δ < |t i - gmap (wfin A K a) (bfin A K) (frq K o) i|}
          (frq K o')) o ≤ Real.exp (-(δ ^ 2 / 32 * m n)) := by
  filter_upwards [R.eventually_close (half_pos hδ),
    R.eventually_poly 1 (K + 2) (by positivity : 0 < δ ^ 2 / 32)] with n h1 h2 o
  have hm : m n ≠ 0 := by have := R.m_one n; omega
  refine (act_frq_le R.two_le R.pos (R.hq n) hm o (g := ind {t : Fin (K + 2) → ℝ |
    ∃ i, δ < |t i - gmap (wfin A K a) (bfin A K) (frq K o) i|})
    (c := Real.exp (-(δ ^ 2 / 16 * m n)))
    (fun t ht ↦ ?_) (fun t _ ↦ ind_nonneg _ _) (Real.exp_pos _).le).trans ?_
  · by_cases h : t ∈ {t : Fin (K + 2) → ℝ |
        ∃ i, δ < |t i - gmap (wfin A K a) (bfin A K) (frq K o) i|}
    · rw [ind_of_mem h, mul_one]
      obtain ⟨i, hi⟩ := h
      have hp := lumpLaw_mem (K := K) R.two_le R.pos (R.hq n) hm o
      have h3 := wt_le_exp hp ht i
      have h4 : δ / 2 ≤ |lumpLaw K (offspringClassProb A κ (ℓ n) (q n) o.1) i - t i| := by
        have h5 := h1 o i
        have h6 := abs_sub_le (t i) (lumpLaw K (offspringClassProb A κ (ℓ n) (q n) o.1) i)
          (gmap (wfin A K a) (bfin A K) (frq K o) i)
        rw [abs_sub_comm (t i) (lumpLaw K _ i)] at h6
        linarith
      have h7 : (δ / 2) ^ 2 ≤
          (lumpLaw K (offspringClassProb A κ (ℓ n) (q n) o.1) i - t i) ^ 2 := by
        rw [← sq_abs (lumpLaw K _ i - t i)]
        exact pow_le_pow_left₀ (by positivity) h4 2
      calc wt (lumpLaw K (offspringClassProb A κ (ℓ n) (q n) o.1)) t ^ m n
          ≤ Real.exp (-(δ ^ 2 / 16)) ^ m n := pow_le_pow_left₀ (wt_nonneg hp.1 ht.1)
            (h3.trans (Real.exp_le_exp.mpr (by linarith))) _
        _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
    · rw [ind_of_notMem h, mul_zero]
      exact (Real.exp_pos _).le
  · rw [one_mul] at h2
    calc ((m n : ℝ) + 1) ^ (K + 2) * Real.exp (-(δ ^ 2 / 16 * m n))
        ≤ Real.exp (δ ^ 2 / 32 * m n) * Real.exp (-(δ ^ 2 / 16 * m n)) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- One step of the chain stays close to the limiting map with probability at least `1 / 2`. -/
private theorem Reg.step_near (R : Reg κ A K a α ℓ m q) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ (o : Occupancy (ℓ n) (m n)) (g : Occupancy (ℓ n) (m n) → ℝ) (c : ℝ),
      0 ≤ c → (∀ o', 0 ≤ g o') → (∀ o', (∀ i, |frq K o' i -
        gmap (wfin A K a) (bfin A K) (frq K o) i| ≤ δ) → c ≤ g o') →
      1 / 2 * c ≤ act (occupancyTransition A κ (ℓ n) (m n) (q n)) g o := by
  filter_upwards [R.step_far hδ, R.eventually_poly 2 0 (by positivity : 0 < δ ^ 2 / 32)]
    with n h1 h2 o g c hc hg0 hg
  have hP := isStoch_transition (A := A) (ℓ := ℓ n) R.two_le R.pos (R.hq n)
    (by have := R.m_one n; omega : m n ≠ 0)
  have h3 : Real.exp (-(δ ^ 2 / 32 * m n)) ≤ 1 / 2 := by
    rw [pow_zero, mul_one] at h2
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h2
  have h4 := act_mono hP (g := fun o' ↦ c + -c * ind {t : Fin (K + 2) → ℝ |
    ∃ i, δ < |t i - gmap (wfin A K a) (bfin A K) (frq K o) i|} (frq K o')) (g' := g)
    (fun o' ↦ by
      by_cases h : ∃ i, δ < |frq K o' i - gmap (wfin A K a) (bfin A K) (frq K o) i|
      · rw [ind_of_mem h]; linarith [hg0 o']
      · rw [ind_of_notMem h]
        push Not at h
        linarith [hg o' h]) o
  rw [act_affine hP] at h4
  have h5 := mul_le_mul_of_nonneg_left ((h1 o).trans h3) hc
  linarith

/-- From a compact set whose points are driven into an open set by the limiting map, the chain
reaches the open set in a bounded number of steps with probability bounded below. -/
private theorem Reg.flow (R : Reg κ A K a α ℓ m q) {C U : Set (Fin (K + 2) → ℝ)} (hC : IsCompact C)
    (hCs : C ⊆ smp (Fin (K + 2))) (hU : IsOpen U)
    (hCU : ∀ s ∈ C, ∃ k, (gmap (wfin A K a) (bfin A K))^[k] s ∈ U) :
    ∃ M : ℕ, ∀ᶠ n in atTop, ∀ o : Occupancy (ℓ n) (m n), frq K o ∈ C →
      (1 / 2 : ℝ) ^ M ≤ hit (occupancyTransition A κ (ℓ n) (m n) (q n)) {o | frq K o ∈ U} M o := by
  have hsel := isSel_wfin R.pos K R.ha
  have hP := fun n ↦ isStoch_transition (A := A) (ℓ := ℓ n) R.two_le R.pos (R.hq n)
    (by have := R.m_one n; omega : m n ≠ 0)
  have hmem := fun n (o : Occupancy (ℓ n) (m n)) ↦
    frq_mem K (by have := R.m_one n; omega : m n ≠ 0) o
  have key : ∀ k, ∀ s ∈ smp (Fin (K + 2)), (gmap (wfin A K a) (bfin A K))^[k] s ∈ U →
      ∃ r > 0, ∀ᶠ n in atTop, ∀ o : Occupancy (ℓ n) (m n), (∀ i, |frq K o i - s i| ≤ r) →
        (1 / 2 : ℝ) ^ k ≤
          hit (occupancyTransition A κ (ℓ n) (m n) (q n)) {o | frq K o ∈ U} k o := by
    intro k
    induction k with
    | zero =>
      intro s _ hsU
      obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU s hsU
      refine ⟨r / 2, by positivity, Eventually.of_forall fun n o ho ↦ ?_⟩
      rw [hit_of_mem, pow_zero]
      refine hrU (lt_of_le_of_lt ((dist_pi_le_iff (by positivity)).mpr fun i ↦ ?_)
        (half_lt_self hr))
      rw [Real.dist_eq]
      exact ho i
    | succ k ih =>
      intro s hs hsU
      rw [Function.iterate_succ_apply] at hsU
      obtain ⟨r, hr, h⟩ := ih _ (gmap_mem hsel hs) hsU
      obtain ⟨r', hr', h'⟩ := Metric.continuousWithinAt_iff.mp
        (continuousOn_gmap hsel s hs) (r / 2) (by positivity)
      refine ⟨r' / 2, by positivity, ?_⟩
      filter_upwards [h, R.step_near (half_pos hr)] with n h1 h2 o ho
      have h3 : dist (gmap (wfin A K a) (bfin A K) (frq K o)) (gmap (wfin A K a) (bfin A K) s)
          < r / 2 := h' (hmem n o) (lt_of_le_of_lt ((dist_pi_le_iff (by positivity)).mpr
            fun i ↦ by rw [Real.dist_eq]; exact ho i) (half_lt_self hr'))
      have h4 := (dist_pi_lt_iff (by positivity)).mp h3
      refine le_trans ?_ (act_hit_le (hP n) _ k o)
      rw [pow_succ, mul_comm]
      refine h2 o _ _ (by positivity) (fun o' ↦ hit_nonneg (hP n) _ _ _) fun o' ho' ↦ h1 o' ?_
      intro i
      have h5 := (h4 i).le
      rw [Real.dist_eq] at h5
      linarith [ho' i, abs_sub_le (frq K o' i) (gmap (wfin A K a) (bfin A K) (frq K o) i)
        (gmap (wfin A K a) (bfin A K) s i)]
  have h2 := hC.induction_on (p := fun D ↦ ∃ M : ℕ, ∀ᶠ n in atTop, ∀ o : Occupancy (ℓ n) (m n),
      frq K o ∈ D → (1 / 2 : ℝ) ^ M ≤
        hit (occupancyTransition A κ (ℓ n) (m n) (q n)) {o | frq K o ∈ U} M o)
    ⟨0, Eventually.of_forall fun n o ho ↦ absurd ho (Set.notMem_empty _)⟩
    (fun D D' hD ⟨M, hM⟩ ↦ ⟨M, hM.mono fun n h o ho ↦ h o (hD ho)⟩)
    (fun D D' ⟨M, hM⟩ ⟨M', hM'⟩ ↦ ⟨max M M', by
      filter_upwards [hM, hM'] with n h h' o ho
      rcases ho with ho | ho
      · exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)).trans
          ((h o ho).trans (hit_mono (hP n) _ (le_max_left _ _) o))
      · exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right _ _)).trans
          ((h' o ho).trans (hit_mono (hP n) _ (le_max_right _ _) o))⟩)
    (fun s hs ↦ by
      obtain ⟨k, hk⟩ := hCU s hs
      obtain ⟨r, hr, h⟩ := key k s (hCs hs) hk
      refine ⟨Metric.ball s r, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds s hr), k, ?_⟩
      filter_upwards [h] with n h o ho
      refine h o fun i ↦ ?_
      have := (dist_pi_lt_iff hr).mp (Metric.mem_ball.mp ho) i
      rw [Real.dist_eq] at this
      exact this.le)
  exact h2

end Flow

/-! ### Growth of the master class -/

section Growth

variable {κ : ℕ} {A : ℕ → ℝ} {K : ℕ} {a α : ℝ} {ℓ m : ℕ → ℕ} {q : ℕ → ℝ}

/-- The probability that at least `y` offspring fall in the master class. -/
private theorem pow_le_act {ℓ m : ℕ} {q : ℝ} (hκ : 2 ≤ κ) (hA : ∀ k, 0 < A k) (hq : 0 < q ∧ q < 1)
    (hm : m ≠ 0) (o : Occupancy ℓ m) {y : ℕ} (hy : y ≤ m) {c : ℝ} (hc : 0 < c)
    {g : Occupancy ℓ m → ℝ} (hg0 : ∀ o', 0 ≤ g o') (hg : ∀ o', y ≤ o'.1 0 → c ≤ g o') :
    offspringClassProb A κ ℓ q o.1 0 ^ y * c ≤ act (occupancyTransition A κ ℓ m q) g o := by
  rw [act_transition, ← le_div_iff₀ hc, Finset.sum_div]
  refine (pow_le_sum_prod hy (offspringClassProb_nonneg hκ hA hq o.1) (sum_offspring hA hm o) 0
    (g := fun f ↦ g (occ f) / c) (fun f ↦ div_nonneg (hg0 _) hc.le) fun f hf ↦ ?_).trans_eq
      (Finset.sum_congr rfl fun f _ ↦ by rw [mul_div_assoc])
  rw [one_le_div hc]
  refine hg _ ?_
  have h1 := occ_apply f 0
  rw [Finset.sum_boole] at h1
  have h2 : (occ f).1 0 = (Finset.univ.filter fun i ↦ f i = 0).card := by exact_mod_cast h1
  rw [h2]
  exact hf

/-- Lower bound on the master-class probability of an offspring. -/
private theorem le_offspring_zero {ℓ m : ℕ} {q : ℝ} (hκ : 2 ≤ κ) (hA : ∀ k, 0 < A k)
    (hA_max : ∀ k, 1 ≤ k → A k < A 0) (hq : 0 < q ∧ q < 1) (hm : m ≠ 0) (o : Occupancy ℓ m)
    (b : Fin (ℓ + 1)) : (o.1 b : ℝ) * A b * lumpedMutation κ ℓ q b 0 / (m * A 0) ≤
      offspringClassProb A κ ℓ q o.1 0 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have h1 : ∑ k, (o.1 k : ℝ) * A k ≤ m * A 0 := by
    calc ∑ k, (o.1 k : ℝ) * A k ≤ ∑ k, (o.1 k : ℝ) * A 0 := by
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          rcases Nat.eq_zero_or_pos (k : ℕ) with h | h
          · rw [h]
          · exact (hA_max k h).le
      _ = m * A 0 := by
          rw [← Finset.sum_mul]
          congr 1
          exact_mod_cast o.2
  have h2 : (o.1 b : ℝ) * A b * lumpedMutation κ ℓ q b 0 ≤
      ∑ k, (o.1 k : ℝ) * A k * lumpedMutation κ ℓ q k ((0 : Fin (ℓ + 1)) : ℕ) :=
    Finset.single_le_sum (f := fun k : Fin (ℓ + 1) ↦ (o.1 k : ℝ) * A k * lumpedMutation κ ℓ q k 0)
      (fun k _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA k).le)
        (lumpedMutation_nonneg hκ hq _ _)) (Finset.mem_univ b)
  have h3 : 0 ≤ (o.1 b : ℝ) * A b * lumpedMutation κ ℓ q b 0 :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA b).le) (lumpedMutation_nonneg hκ hq _ _)
  exact div_le_div₀ (h3.trans h2) h2 (sum_fitness_pos hA hm o) h1

private theorem Reg.one_sub_pow (R : Reg κ A K a α ℓ m q) :
    ∀ᶠ n in atTop, Real.exp (-(4 * a)) ≤ (1 - q n) ^ ℓ n := by
  filter_upwards [R.basic, R.hq0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with n ⟨_, _, h1, _, _⟩ h2
  have hq := R.hq n
  have h3 : Real.exp (-(2 * q n)) ≤ 1 - q n := by
    have h4 : 1 / (1 - q n) ≤ Real.exp (2 * q n) := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      rw [div_le_iff₀ (by linarith)]
      nlinarith [hq.1]
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith), ← one_div]
    exact h4
  calc Real.exp (-(4 * a)) ≤ Real.exp (-(2 * q n)) ^ ℓ n := by
        rw [← Real.exp_nat_mul]
        exact Real.exp_le_exp.mpr (by linarith)
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h3 _

private theorem exists_small_cost {c D : ℝ} (hc : 0 < c) (hD : 0 < D) :
    ∃ δ > 0, δ ≤ 1 / 2 ∧ ∀ u, 0 < u → u < δ →
      2 * u * -Real.log (c * u) ≤ D * (√(2 * u) - √u) := by
  have h1 : Tendsto (fun u : ℝ ↦ -(√u * Real.log u) * 2 + √u * (-2 * Real.log c)) (𝓝[>] 0)
      (𝓝 (-(0) * 2 + 0 * (-2 * Real.log c))) := by
    have h2 : Tendsto (fun u : ℝ ↦ √u * Real.log u) (𝓝[>] 0) (𝓝 0) := by
      have := tendsto_log_mul_rpow_nhdsGT_zero (r := 1 / 2) (by norm_num)
      refine this.congr fun u ↦ ?_
      rw [Real.sqrt_eq_rpow, mul_comm]
    have h3 : Tendsto (fun u : ℝ ↦ √u) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using this
    exact (h2.neg.mul_const 2).add (h3.mul_const _)
  have h4 : (-(0 : ℝ) * 2 + 0 * (-2 * Real.log c)) < D * (√2 - 1) := by
    have : (1 : ℝ) < √2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have := mul_pos hD (sub_pos.mpr this)
    linarith
  obtain ⟨δ, hδ, h5⟩ := Metric.mem_nhdsWithin_iff.mp (h1.eventually (gt_mem_nhds h4))
  refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), min_le_right _ _, fun u hu huδ ↦ ?_⟩
  have h6 : u ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi 0 := by
    refine ⟨?_, hu⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu]
    exact huδ.trans_le (min_le_left _ _)
  have h7 : -(√u * Real.log u) * 2 + √u * (-2 * Real.log c) < D * (√2 - 1) := h5 h6
  have hs := Real.sqrt_pos.mpr hu
  have h8 := mul_le_mul_of_nonneg_left h7.le hs.le
  rw [Real.log_mul hc.ne' hu.ne', Real.sqrt_mul (by norm_num)]
  have h9 := Real.mul_self_sqrt hu.le
  calc 2 * u * -(Real.log c + Real.log u) =
        √u * (-(√u * Real.log u) * 2 + √u * (-2 * Real.log c)) := by
          linear_combination (-(2 : ℝ) * (Real.log c + Real.log u)) * (-h9)
    _ ≤ _ := h8.trans_eq (by ring)

/-- For every exponential tolerance `D > 0`, there is a target fraction `δ ∈ (0, 1/2]` such that
from one individual of the master class, fraction `δ` is reached with probability at least
`exp (-(D * m n))`. -/
private theorem Reg.growth (R : Reg κ A K a α ℓ m q) {D : ℝ} (hD : 0 < D) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ᶠ n in atTop, ∀ o : Occupancy (ℓ n) (m n), o.1 0 ≠ 0 →
      Real.exp (-(D * m n)) ≤ hit (occupancyTransition A κ (ℓ n) (m n) (q n))
        {o | δ * m n ≤ o.1 0} (m n) o := by
  obtain ⟨δ, hδ, hδ2, hcost⟩ := exists_small_cost (Real.exp_pos (-(4 * a))) hD
  refine ⟨δ, hδ, hδ2, ?_⟩
  filter_upwards [R.one_sub_pow] with n hn
  have hq := R.hq n
  have hm : m n ≠ 0 := by have := R.m_one n; omega
  have hm' : (0 : ℝ) < m n := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hP := isStoch_transition (A := A) (ℓ := ℓ n) R.two_le R.pos hq hm
  have key : ∀ (i : ℕ) (o : Occupancy (ℓ n) (m n)), o.1 0 ≠ 0 → δ * m n ≤ 2 ^ i * o.1 0 →
      Real.exp (-(m n * (D * (1 - √((o.1 0 : ℝ) / m n))))) ≤
        hit (occupancyTransition A κ (ℓ n) (m n) (q n)) {o | δ * m n ≤ o.1 0} i o := by
    intro i
    have h1 : ∀ o : Occupancy (ℓ n) (m n), Real.exp (-(m n * (D * (1 - √((o.1 0 : ℝ) / m n))))) ≤
        1 := by
      intro o
      refine Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hm'.le (mul_nonneg hD.le
        (sub_nonneg.mpr (Real.sqrt_le_one.mpr ?_)))))
      rw [div_le_one hm']
      have : o.1 0 ≤ m n :=
        (Finset.single_le_sum (f := o.1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)).trans_eq
          o.2
      exact_mod_cast this
    induction i with
    | zero =>
      intro o _ ho
      rw [hit_of_mem (by simpa using ho)]
      exact h1 o
    | succ i ih =>
      intro o ho0 ho
      by_cases hmem : δ * m n ≤ o.1 0
      · rw [hit_of_mem hmem]
        exact h1 o
      · push Not at hmem
        have hx : (0 : ℝ) < o.1 0 := by exact_mod_cast Nat.pos_of_ne_zero ho0
        set u := (o.1 0 : ℝ) / m n with hu
        have hu0 : 0 < u := div_pos hx hm'
        have huδ : u < δ := by rwa [hu, div_lt_iff₀ hm']
        have hxu : (o.1 0 : ℝ) = u * m n := by rw [hu, div_mul_cancel₀ _ hm'.ne']
        have hy : 2 * o.1 0 ≤ m n := by
          have : (2 * o.1 0 : ℝ) ≤ m n := by rw [hxu]; nlinarith
          exact_mod_cast this
        refine le_trans ?_ (act_hit_le hP _ i o)
        refine le_trans ?_ (pow_le_act R.two_le R.pos hq hm o hy
          (Real.exp_pos (-(m n * (D * (1 - √(2 * u)))))) (fun o' ↦ hit_nonneg hP _ _ _)
          fun o' ho' ↦ ?_)
        · have h2 := le_offspring_zero R.two_le R.pos R.dom hq hm o 0
          have h3 := pow_le_lumpedMutation_zero (ℓ := ℓ n) (b := 0) R.two_le hq
          rw [pow_zero, one_mul] at h3
          have h4 : Real.exp (-(4 * a)) * u ≤ offspringClassProb A κ (ℓ n) (q n) o.1 0 := by
            refine le_trans ?_ h2
            rw [le_div_iff₀ (mul_pos hm' (R.pos 0)), hxu]
            have h5 := mul_le_mul_of_nonneg_left (hn.trans h3)
              (mul_nonneg (mul_nonneg hu0.le hm'.le) (R.pos 0).le)
            simp only [Fin.val_zero]
            linarith
          have h6 : 0 < Real.exp (-(4 * a)) * u := by positivity
          have h7 := pow_le_pow_left₀ h6.le h4 (2 * o.1 0)
          refine le_trans ?_ (mul_le_mul_of_nonneg_right h7 (Real.exp_pos _).le)
          rw [← Real.exp_log h6, ← Real.exp_nat_mul, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          push_cast
          rw [hxu]
          have h8 := mul_le_mul_of_nonneg_left (hcost u hu0 huδ) hm'.le
          linarith
        · have ho'R : (2 * o.1 0 : ℝ) ≤ o'.1 0 := by exact_mod_cast ho'
          refine le_trans (Real.exp_le_exp.mpr ?_) (ih o' (by omega) ?_)
          · refine neg_le_neg (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (sub_le_sub_left (Real.sqrt_le_sqrt ?_) 1) hD.le) hm'.le)
            rw [le_div_iff₀ hm']
            linarith
          · rw [pow_succ] at ho
            have := mul_le_mul_of_nonneg_left ho'R (by positivity : (0 : ℝ) ≤ 2 ^ i)
            linarith
  intro o ho
  refine le_trans (Real.exp_le_exp.mpr ?_) (key (m n) o ho ?_)
  · have := mul_nonneg (mul_nonneg hm'.le hD.le) (Real.sqrt_nonneg ((o.1 0 : ℝ) / m n))
    linarith
  · have h1 : (m n : ℝ) ≤ 2 ^ m n := by exact_mod_cast (Nat.lt_two_pow_self).le
    have h2 : (1 : ℝ) ≤ o.1 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ho
    nlinarith

/-- Creation of a first individual of the master class from an individual of the classes
`0, …, K`. -/
private theorem Reg.creation (R : Reg κ A K a α ℓ m q) {D : ℝ} (hD : 0 < D) :
    ∀ᶠ n in atTop, ∀ o : Occupancy (ℓ n) (m n), o ∉ Zs K → Real.exp (-(D * m n)) ≤
      hit (occupancyTransition A κ (ℓ n) (m n) (q n)) {o | o.1 0 ≠ 0} 1 o := by
  obtain ⟨c, hc, hcA⟩ : ∃ c > 0, ∀ b ≤ K, c ≤ A b := by
    obtain ⟨b, _, hb⟩ := Finset.exists_min_image (Finset.range (K + 1)) A ⟨0, by simp⟩
    exact ⟨A b, R.pos b, fun b' hb' ↦ hb b' (Finset.mem_range.mpr (by omega))⟩
  have hκ1 : (0 : ℝ) < (κ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ κ := by exact_mod_cast R.two_le
    linarith
  have ha := R.ha
  have hα := R.hα
  set E := c * Real.exp (-(4 * a)) / A 0 * (α * a / (4 * ((κ : ℝ) - 1))) ^ K with hE
  have hE0 : 0 < E := by have := R.pos 0; positivity
  filter_upwards [R.one_sub_pow, R.basic, R.eventually_poly (1 / E) (K + 1) hD]
    with n hn ⟨_, hb1, _, _, hb2⟩ hpoly o ho
  have hq := R.hq n
  have hm : m n ≠ 0 := by have := R.m_one n; omega
  have hm' : (0 : ℝ) < m n := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hP := isStoch_transition (A := A) (ℓ := ℓ n) R.two_le R.pos hq hm
  simp only [Zs, Set.mem_ofPred_eq, not_forall] at ho
  obtain ⟨b, hb, hob⟩ := ho
  refine le_trans ?_ (act_hit_le hP _ 0 o)
  refine le_trans ?_ (pow_le_act R.two_le R.pos hq hm o (Nat.one_le_iff_ne_zero.mpr hm)
    zero_lt_one (fun o' ↦ hit_nonneg hP _ _ _) fun o' ho' ↦ by
      rw [hit_of_mem (show o'.1 0 ≠ 0 by omega)])
  rw [pow_one, mul_one]
  refine le_trans ?_ (le_offspring_zero R.two_le R.pos R.dom hq hm o b)
  obtain ⟨p1, p2⟩ := div_mem_unit R.two_le hq
  have h1 := pow_le_lumpedMutation_zero (ℓ := ℓ n) (b := b) R.two_le hq
  have hob' : (1 : ℝ) ≤ o.1 b := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hob
  -- the per-site reversion probability is at least of order `1 / m`
  have h2 : α * a / (4 * ((κ : ℝ) - 1)) / m n ≤ q n / ((κ : ℝ) - 1) := by
    rw [div_le_div_iff₀ hm' hκ1]
    have h3 : α * a / (4 * ((κ : ℝ) - 1)) * ((κ : ℝ) - 1) = α * a / 4 := by field_simp
    rw [h3]
    have h4 := mul_le_mul_of_nonneg_right hb2 hq.1.le
    have h5 := mul_le_mul_of_nonneg_left hb1 (by positivity : 0 ≤ α / 2)
    linarith
  have h3 : (α * a / (4 * ((κ : ℝ) - 1)) / m n) ^ K ≤ (q n / ((κ : ℝ) - 1)) ^ (b : ℕ) :=
    (pow_le_pow_left₀ (by positivity) h2 K).trans
      (pow_le_pow_of_le_one p1.le (p2.trans hq.2.le) hb)
  have h4 : (α * a / (4 * ((κ : ℝ) - 1)) / m n) ^ K * Real.exp (-(4 * a)) ≤
      lumpedMutation κ (ℓ n) (q n) b 0 :=
    (mul_le_mul h3 hn (Real.exp_pos _).le (by positivity)).trans h1
  have h5 : c * ((α * a / (4 * ((κ : ℝ) - 1)) / m n) ^ K * Real.exp (-(4 * a))) ≤
      (o.1 b : ℝ) * A b * lumpedMutation κ (ℓ n) (q n) b 0 :=
    mul_le_mul ((hcA b hb).trans (le_mul_of_one_le_left (R.pos _).le hob')) h4 (by positivity)
      (mul_nonneg (by linarith) (R.pos _).le)
  have h6 : E / (m n) ^ (K + 1) ≤ (o.1 b : ℝ) * A b * lumpedMutation κ (ℓ n) (q n) b 0 /
      (m n * A 0) := by
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right h5
      (mul_nonneg hm'.le (R.pos 0).le))
    have := (R.pos 0).ne'
    rw [hE, div_pow _ (m n : ℝ)]
    field_simp
    ring
  refine le_trans ?_ h6
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
  refine le_trans ?_ hpoly
  rw [div_eq_mul_one_div, mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm'.le (by linarith) _) (by positivity)

end Growth

/-! ### Following a path of the variational problem -/

section Descent

open MathlibExt.InformationTheory.MethodOfTypes

variable {κ : ℕ} {A : ℕ → ℝ} {K : ℕ} {a α : ℝ} {ℓ m : ℕ → ℕ} {q : ℕ → ℝ}

/-- Points of the simplex are approximated by empirical distributions whose support is contained
in that of the target (preserving target zeros). -/
private theorem exists_lattice {t : Fin (K + 2) → ℝ} (ht : t ∈ smp (Fin (K + 2))) {m : ℕ}
    (hm : m ≠ 0) : ∃ s : Sym (Fin (K + 2)) m,
      (∀ i, |empirical s i - t i| ≤ (K + 2) / m) ∧ ∀ i, t i = 0 → empirical s i = 0 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  obtain ⟨i₀, hi₀⟩ : ∃ i, t i ≠ 0 := by
    by_contra h
    push Not at h
    have := ht.2
    simp [h] at this
  have hF1 : ∀ i, ((⌊(m : ℝ) * t i⌋₊ : ℕ) : ℝ) ≤ m * t i := fun i ↦
    Nat.floor_le (mul_nonneg hm'.le (ht.1 i))
  have hF2 : ∀ i, (m : ℝ) * t i - 1 ≤ (⌊(m : ℝ) * t i⌋₊ : ℕ) := fun i ↦ by
    linarith [Nat.lt_floor_add_one ((m : ℝ) * t i)]
  have hsum : ∑ i, (m : ℝ) * t i = m := by rw [← Finset.mul_sum, ht.2, mul_one]
  have hS1 : ∑ i, ⌊(m : ℝ) * t i⌋₊ ≤ m := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hF1 i
    rw [hsum] at this
    exact_mod_cast this
  have hS2 : (m : ℝ) - ∑ i, ((⌊(m : ℝ) * t i⌋₊ : ℕ) : ℝ) ≤ K + 2 := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hF2 i
    rw [Finset.sum_sub_distrib, hsum] at this
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
    push_cast at this
    linarith
  set c : Fin (K + 2) → ℕ := fun i ↦ ⌊(m : ℝ) * t i⌋₊ +
    if i = i₀ then m - ∑ j, ⌊(m : ℝ) * t j⌋₊ else 0 with hc
  have hcm : ∑ i, c i = m := by
    simp only [hc, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    omega
  obtain ⟨s, hs⟩ := exists_sym (ℓ := K + 1) (m := m) ⟨c, hcm⟩
  have hR : 0 ≤ (m : ℝ) - ∑ i, ((⌊(m : ℝ) * t i⌋₊ : ℕ) : ℝ) :=
    sub_nonneg.mpr (by exact_mod_cast hS1)
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  refine ⟨s, fun i ↦ ?_, fun i hi ↦ ?_⟩
  · have h1 : empirical s i - t i = ((c i : ℝ) - m * t i) / m := by
      rw [empirical, hs i, sub_div, mul_div_cancel_left₀ _ hm'.ne']
    rw [h1, abs_div, abs_of_pos hm']
    refine div_le_div_of_nonneg_right ?_ hm'.le
    have h2 : (c i : ℝ) = (⌊(m : ℝ) * t i⌋₊ : ℕ) +
        if i = i₀ then (m : ℝ) - ∑ j, ((⌊(m : ℝ) * t j⌋₊ : ℕ) : ℝ) else 0 := by
      simp only [hc]
      split_ifs
      · push_cast [Nat.cast_sub hS1]
        rfl
      · simp
    rw [h2, abs_le]
    split_ifs
    · constructor <;> linarith [hF1 i, hF2 i]
    · constructor <;> linarith [hF1 i, hF2 i]
  · have h1 : i ≠ i₀ := fun h ↦ hi₀ (h ▸ hi)
    rw [empirical, hs i]
    simp [hc, hi, h1]

/-- One step of the chain to a prescribed lattice point. -/
private theorem wt_le_act {ℓ m : ℕ} {q : ℝ} (hκ : 2 ≤ κ) (hA : ∀ k, 0 < A k)
    (hq : 0 < q ∧ q < 1) (hm : m ≠ 0) (o : Occupancy ℓ m) (s : Sym (Fin (K + 2)) m)
    {g : Occupancy ℓ m → ℝ} (hg0 : ∀ o', 0 ≤ g o')
    (hg : ∀ o' : Occupancy ℓ m, frq K o' = empirical s → 1 ≤ g o') :
    wt (lumpLaw K (offspringClassProb A κ ℓ q o.1)) (empirical s) ^ m / ((m : ℝ) + 1) ^ (K + 2) ≤
      act (occupancyTransition A κ ℓ m q) g o := by
  have h := le_sum_multinomial_frq K hm (offspringClassProb_nonneg hκ hA hq o.1)
    (g := ind {empirical s}) (fun t _ ↦ ind_nonneg _ _) s
  rw [ind_of_mem (Set.mem_singleton _), mul_one] at h
  refine h.trans (act_mono (isStoch_transition hκ hA hq hm) (g := fun o' ↦
    ind {empirical s} (frq K o')) (fun o' ↦ ?_) o)
  by_cases h1 : frq K o' = empirical s
  · rw [ind_of_mem h1]; exact hg o' h1
  · rw [ind_of_notMem h1]; exact hg0 o'

private theorem Reg.descent (R : Reg κ A K a α ℓ m q) {ρ : Fin (K + 2) → ℝ}
    (H : Hyp (wfin A K a) (bfin A K) ρ) {x : ℝ} {t : Fin (K + 2) → ℝ}
    (h : Rch (wfin A K a) (bfin A K) ρ x t) : ∀ y, 0 < y → y < x → ∀ r, 0 < r →
      ∃ L : ℕ, ∃ r' > 0, ∀ᶠ n in atTop, ∀ o : Occupancy (ℓ n) (m n),
        (∀ i, |frq K o i - ρ i| ≤ r') → y ^ m n / (((m n : ℝ) + 1) ^ (K + 2)) ^ L ≤
          hit (occupancyTransition A κ (ℓ n) (m n) (q n))
            {o | (∀ i, |frq K o i - t i| ≤ r) ∧ ∀ i, t i = 0 → frq K o i = 0} L o := by
  have hsel := H.sel
  induction h with
  | base =>
    intro y hy hy1 r hr
    refine ⟨0, r, hr, Eventually.of_forall fun n o ho ↦ ?_⟩
    have ho' : o ∈ {o : Occupancy (ℓ n) (m n) | (∀ i, |frq K o i - ρ i| ≤ r) ∧
        ∀ i, ρ i = 0 → frq K o i = 0} := ⟨ho, fun i hi ↦ absurd hi (H.pos i).ne'⟩
    rw [hit_of_mem ho', pow_zero, div_one]
    exact pow_le_one₀ hy.le hy1.le
  | @step x₀ s t hs ht ih =>
    intro y hy hyx r hr
    have hsm := hs.mem H.mem
    have hgs := gmap_mem hsel hsm
    set w := wt (gmap (wfin A K a) (bfin A K) s) t with hw
    have hx₀0 := (hs.bounds hsel H.mem).1
    have hw0 : 0 ≤ w := wt_nonneg hgs.1 ht.1
    have hxw : 0 < x₀ * w := hy.trans hyx
    have hx₀ : 0 < x₀ := pos_of_mul_pos_left hxw hw0
    have hwp : 0 < w := pos_of_mul_pos_right hxw hx₀0
    set θ := √(y / (x₀ * w)) with hθ
    have hθ0 : 0 < θ := Real.sqrt_pos.mpr (div_pos hy hxw)
    have hθ1 : θ < 1 := by
      rw [hθ, Real.sqrt_lt' one_pos, one_pow, div_lt_one hxw]
      exact hyx
    have hθ2 : θ * θ = y / (x₀ * w) := Real.mul_self_sqrt (div_pos hy hxw).le
    obtain ⟨ε, hε, hεw⟩ := exists_lt_wt hgs.1 ht.1 (a := w * θ) (by
      rw [← hw]; exact mul_lt_of_lt_one_right hwp hθ1)
    obtain ⟨r₁, hr₁, hr₁'⟩ := Metric.continuousWithinAt_iff.mp
      (continuousOn_gmap hsel s hsm) (ε / 2) (by positivity)
    obtain ⟨L, r', hr', hL⟩ := ih (x₀ * θ) (mul_pos hx₀ hθ0) (mul_lt_of_lt_one_right hx₀ hθ1)
      (r₁ / 2) (by positivity)
    refine ⟨L + 1, r', hr', ?_⟩
    have hmR : Tendsto (fun n ↦ (m n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp R.hm
    filter_upwards [hL, R.eventually_close (half_pos hε),
      hmR.eventually_ge_atTop ((K + 2) / min ε r)] with n h1 h2 h3 o ho
    have hm : m n ≠ 0 := by have := R.m_one n; omega
    have hm' : (0 : ℝ) < m n := by exact_mod_cast Nat.pos_of_ne_zero hm
    have hq := R.hq n
    have hP := isStoch_transition (A := A) (ℓ := ℓ n) R.two_le R.pos hq hm
    have h4 : ((K : ℝ) + 2) / m n ≤ min ε r := by
      rw [div_le_iff₀ (lt_min hε hr)] at h3
      rw [div_le_iff₀ hm']
      linarith
    obtain ⟨σ, hσ1, hσ2⟩ := exists_lattice ht hm
    have hpoly : (0 : ℝ) < ((m n : ℝ) + 1) ^ (K + 2) := by positivity
    have h5 := mul_hit_le_hit_add hP (C := {o | (∀ i, |frq K o i - s i| ≤ r₁ / 2) ∧
        ∀ i, s i = 0 → frq K o i = 0})
      (B := {o | (∀ i, |frq K o i - t i| ≤ r) ∧ ∀ i, t i = 0 → frq K o i = 0}) (j := 1)
      (p := (w * θ) ^ m n / ((m n : ℝ) + 1) ^ (K + 2)) (fun o' ho' ↦ by
        refine le_trans ?_ (act_hit_le hP _ 0 o')
        refine le_trans ?_ (wt_le_act (K := K) R.two_le R.pos hq hm o' σ
          (fun o'' ↦ hit_nonneg hP _ _ _) fun o'' ho'' ↦ by
            rw [hit_of_mem]
            refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
            · rw [ho'']; exact (hσ1 i).trans (h4.trans (min_le_right _ _))
            · rw [ho'']; exact hσ2 i hi)
        refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) hpoly.le
        refine (hεw _ _ (empirical_nonneg σ) (fun i ↦ ?_)
          (fun i ↦ (hσ1 i).trans (h4.trans (min_le_left _ _))) fun i _ hi ↦ hσ2 i hi).le
        have h6 := hr₁' (frq_mem K hm o') (lt_of_le_of_lt
          ((dist_pi_le_iff (by positivity)).mpr fun i ↦ by
            rw [Real.dist_eq]; exact ho'.1 i) (half_lt_self hr₁))
        have h7 := (dist_pi_lt_iff (by positivity)).mp h6 i
        rw [Real.dist_eq] at h7
        linarith [h2 o' i, abs_sub_le (lumpLaw K (offspringClassProb A κ (ℓ n) (q n) o'.1) i)
          (gmap (wfin A K a) (bfin A K) (frq K o') i) (gmap (wfin A K a) (bfin A K) s i)]) L o
    refine le_trans ?_ h5
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h1 o ho) (by positivity))
    have h6 : y = (w * θ) * (x₀ * θ) := by
      calc y = y / (x₀ * w) * (x₀ * w) := (div_mul_cancel₀ _ hxw.ne').symm
        _ = _ := by rw [← hθ2]; ring
    rw [pow_succ (((m n : ℝ) + 1) ^ (K + 2)) L, div_mul_div_comm, ← mul_pow, ← h6, mul_comm
      (((m n : ℝ) + 1) ^ (K + 2)) _]

end Descent

/-! ### Local stability of the fixed point -/

section Stab

variable {A : ℕ → ℝ} {K : ℕ} {a : ℝ}

/-- Positive exactly near the fixed point, in projective coordinates. -/
private noncomputable def gap (ρ : Fin (K + 2) → ℝ) (ω c : ℝ) (s : Fin (K + 2) → ℝ) : ℝ :=
  c * s 0 - ∑ i : Fin (K + 2), ω ^ (i : ℕ) * |s i * ρ 0 - ρ i * s 0|

private theorem continuous_gap (ρ : Fin (K + 2) → ℝ) (ω c : ℝ) : Continuous (gap ρ ω c) := by
  unfold gap
  fun_prop

/-- Trapping neighbourhoods of the fixed point. -/
private theorem exists_gap (hA : ∀ k, 0 < A k) (hA_max : ∀ k, 1 ≤ k → A k < A 0)
    (hA_one : ∀ k, K < k → A k = 1) (hth : 1 < A 0 * Real.exp (-a))
    {ρ : Fin (K + 2) → ℝ} (H : Hyp (wfin A K a) (bfin A K) ρ)
    (hfit : fit (bfin A K) ρ = A 0 * Real.exp (-a)) : ∃ ω > 0, ω ≤ 1 ∧
      ∀ c > 0, ∃ δ > 0, ∀ s ∈ smp (Fin (K + 2)), 0 ≤ gap ρ ω c s → ∀ t ∈ smp (Fin (K + 2)),
        (∀ i, |t i - gmap (wfin A K a) (bfin A K) s i| ≤ δ) → 0 < gap ρ ω c t := by
  have hsel := H.sel
  have hW00 : 0 < A 0 * Real.exp (-a) := by linarith
  set w₀ := A 0 * Real.exp (-a) with hw₀
  have hdiag : ∀ h : Fin (K + 2), h ≠ 0 → wfin A K a h h < w₀ := by
    intro h hh
    have h1 : 0 < (h : ℕ) := Nat.pos_of_ne_zero fun h' ↦ hh (Fin.ext h')
    rw [wfin_eq, wtri_diag hA_one]
    split_ifs
    · exact mul_lt_mul_of_pos_right (hA_max _ h1) (Real.exp_pos _)
    · exact hth
  -- the weights and the contraction factor
  obtain ⟨g, hg, hgap⟩ : ∃ g > 0, ∀ h : Fin (K + 2), h ≠ 0 → wfin A K a h h + g ≤ w₀ := by
    obtain ⟨h, hh, hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter fun h : Fin (K + 2) ↦ h ≠ 0) (fun h ↦ w₀ - wfin A K a h h)
      ⟨Fin.last (K + 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Fin.last_pos).ne'⟩⟩
    refine ⟨w₀ - wfin A K a h h, sub_pos.mpr (hdiag h (by simpa using hh)), fun h' hh' ↦ ?_⟩
    have := hmin h' (by simpa using hh')
    linarith
  have hA0 := hA 0
  set ω := min 1 (g / (2 * A 0)) with hω
  have hω0 : 0 < ω := lt_min one_pos (by positivity)
  have hω1 : ω ≤ 1 := min_le_left _ _
  have hωg : ω * A 0 ≤ g / 2 := by
    calc ω * A 0 ≤ g / (2 * A 0) * A 0 := mul_le_mul_of_nonneg_right (min_le_right _ _) hA0.le
      _ = g / 2 := by field_simp
  have hrow : ∀ h : Fin (K + 2), h ≠ 0 →
      ∑ i : Fin (K + 2), ω ^ (i : ℕ) * wfin A K a h i ≤ (w₀ - g / 2) * ω ^ (h : ℕ) := by
    intro h hh
    have h1 : ∀ i : Fin (K + 2), ω ^ (i : ℕ) * wfin A K a h i ≤
        ω ^ (h : ℕ) * ((if i = h then wfin A K a h h else 0) + ω * wfin A K a h i) := by
      intro i
      have h2 := hsel.nonneg h i
      rcases lt_trichotomy i h with hlt | heq | hgt
      · rw [wfin_eq, wtri_lt _ _ hlt]
        simp [hlt.ne]
      · subst heq
        simp only [ite_true]
        nlinarith [mul_nonneg (pow_nonneg hω0.le (i : ℕ)) (mul_nonneg hω0.le h2)]
      · have h3 : ω ^ (i : ℕ) ≤ ω ^ (h : ℕ) * ω := by
          rw [← pow_succ]
          exact pow_le_pow_of_le_one hω0.le hω1 hgt
        simp only [hgt.ne', ite_false, zero_add, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right h3 h2
    refine (Finset.sum_le_sum fun i _ ↦ h1 i).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hsel.sum_eq,
      mul_comm (w₀ - g / 2)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hω0.le _)
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have h4 : bfin A K h ≤ A 0 := (hA_max _ (Nat.pos_of_ne_zero fun h' ↦ hh (Fin.ext h'))).le
    have h5 := mul_le_mul_of_nonneg_left h4 hω0.le
    linarith [hgap h hh]
  have hg0 : g / 2 < w₀ := by
    have := hgap (Fin.last (K + 1)) (by simp [Fin.ext_iff])
    linarith [hsel.nonneg (Fin.last (K + 1)) (Fin.last (K + 1))]
  refine ⟨ω, hω0, hω1, fun c hc ↦ ?_⟩
  have hcol0 : ∀ s : Fin (K + 2) → ℝ, ∑ h, s h * wfin A K a h 0 = s 0 * w₀ := by
    intro s
    rw [Finset.sum_eq_single 0]
    · rw [wfin_eq, wtri_diag hA_one]; simp [hw₀]
    · intro h _ hh
      rw [wfin_eq, wtri_lt _ _ (by simpa using Nat.pos_of_ne_zero fun h' ↦ hh (Fin.ext h')),
        mul_zero]
    · simp
  have hρi : ∀ i, ∑ h, ρ h * wfin A K a h i = w₀ * ρ i := by
    intro i
    have := congrFun H.fix i
    rw [gmap, hfit, div_eq_iff hW00.ne'] at this
    rw [this, mul_comm]
  -- the image of a trapping region has a definite gap
  have hstep : ∀ s ∈ smp (Fin (K + 2)), 0 ≤ gap ρ ω c s →
      c * (g / 2) / w₀ * gmap (wfin A K a) (bfin A K) s 0 ≤
        gap ρ ω c (gmap (wfin A K a) (bfin A K) s) := by
    intro s hs hgs
    have hf := fit_pos hsel hs
    have e0 : gmap (wfin A K a) (bfin A K) s 0 = s 0 * w₀ / fit (bfin A K) s := by
      rw [gmap, hcol0]
    have e1 : ∀ i, gmap (wfin A K a) (bfin A K) s i * ρ 0 -
        ρ i * gmap (wfin A K a) (bfin A K) s 0 =
          (∑ h, (s h * ρ 0 - ρ h * s 0) * wfin A K a h i) / fit (bfin A K) s := by
      intro i
      have e2 : ∑ h, (s h * ρ 0 - ρ h * s 0) * wfin A K a h i =
          ρ 0 * ∑ h, s h * wfin A K a h i - s 0 * ∑ h, ρ h * wfin A K a h i := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [e2, hρi, e0, gmap]
      field_simp
    have e3 : ∑ i : Fin (K + 2), ω ^ (i : ℕ) * |gmap (wfin A K a) (bfin A K) s i * ρ 0 -
        ρ i * gmap (wfin A K a) (bfin A K) s 0| ≤ (w₀ - g / 2) *
          (∑ h : Fin (K + 2), ω ^ (h : ℕ) * |s h * ρ 0 - ρ h * s 0|) / fit (bfin A K) s := by
      rw [le_div_iff₀ hf, Finset.sum_mul]
      calc ∑ i : Fin (K + 2), ω ^ (i : ℕ) * |gmap (wfin A K a) (bfin A K) s i * ρ 0 -
            ρ i * gmap (wfin A K a) (bfin A K) s 0| * fit (bfin A K) s
          ≤ ∑ i : Fin (K + 2), ∑ h, |s h * ρ 0 - ρ h * s 0| * (ω ^ (i : ℕ) * wfin A K a h i) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [e1 i, abs_div, abs_of_pos hf, mul_assoc, div_mul_cancel₀ _ hf.ne']
            refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
              (pow_nonneg hω0.le _)).trans (le_of_eq ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun h _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (hsel.nonneg h i)]
            ring
        _ = ∑ h : Fin (K + 2), |s h * ρ 0 - ρ h * s 0| *
              ∑ i : Fin (K + 2), ω ^ (i : ℕ) * wfin A K a h i := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun h _ ↦ (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ h : Fin (K + 2), |s h * ρ 0 - ρ h * s 0| * ((w₀ - g / 2) * ω ^ (h : ℕ)) := by
            refine Finset.sum_le_sum fun h _ ↦ ?_
            by_cases hh : h = 0
            · subst hh
              rw [show s 0 * ρ 0 - ρ 0 * s 0 = 0 by ring]
              simp
            · exact mul_le_mul_of_nonneg_left (hrow h hh) (abs_nonneg _)
        _ = _ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have e4 : ∑ h : Fin (K + 2), ω ^ (h : ℕ) * |s h * ρ 0 - ρ h * s 0| ≤ c * s 0 := by
      unfold gap at hgs
      linarith
    have e5 : (w₀ - g / 2) * (∑ h : Fin (K + 2), ω ^ (h : ℕ) * |s h * ρ 0 - ρ h * s 0|) /
        fit (bfin A K) s ≤ (w₀ - g / 2) * (c * s 0) / fit (bfin A K) s :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e4 (by linarith)) hf.le
    unfold gap
    have e6 : c * (g / 2) / w₀ * gmap (wfin A K a) (bfin A K) s 0 =
        c * gmap (wfin A K a) (bfin A K) s 0 -
          (w₀ - g / 2) * (c * s 0) / fit (bfin A K) s := by
      rw [e0]
      field_simp
      ring
    linarith
  have hpos0 : ∀ s ∈ smp (Fin (K + 2)), 0 ≤ gap ρ ω c s → 0 < s 0 := by
    intro s hs hgs
    refine lt_of_le_of_ne (hs.1 0) fun h0 ↦ ?_
    unfold gap at hgs
    rw [← h0] at hgs
    simp only [mul_zero, sub_zero, zero_sub] at hgs
    have h1 : ∑ i : Fin (K + 2), ω ^ (i : ℕ) * |s i * ρ 0| = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun i _ ↦ by positivity)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by positivity).mp h1
    have h3 : ∀ i, s i = 0 := fun i ↦ by
      have h4 := h2 i (Finset.mem_univ _)
      have h5 : |s i * ρ 0| = 0 := by
        rcases mul_eq_zero.mp h4 with h | h
        · exact absurd h (pow_pos hω0 _).ne'
        · exact h
      rcases mul_eq_zero.mp (abs_eq_zero.mp h5) with h | h
      · exact h
      · exact absurd h (H.pos 0).ne'
    have := hs.2
    simp [h3] at this
  set D := {s | s ∈ smp (Fin (K + 2)) ∧ 0 ≤ gap ρ ω c s} with hD
  have hDc : IsCompact D := isCompact_smp.inter_right
    (isClosed_le continuous_const (continuous_gap ρ ω c))
  obtain ⟨b, hb, hbD⟩ : ∃ b > 0, ∀ s ∈ D, b ≤ gmap (wfin A K a) (bfin A K) s 0 := by
    rcases D.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun s hs ↦ by simp [h] at hs⟩
    · obtain ⟨s, hs, hmin⟩ := hDc.exists_isMinOn h (((continuous_apply 0).comp_continuousOn
        (continuousOn_gmap hsel)).mono fun s hs ↦ hs.1)
      refine ⟨_, ?_, fun t ht ↦ hmin ht⟩
      simp only [Function.comp_apply]
      rw [gmap, hcol0]
      exact div_pos (mul_pos (hpos0 s hs.1 hs.2) hW00) (fit_pos hsel hs.1)
  have hη : 0 < c * (g / 2) / w₀ * b := by positivity
  have hu := isCompact_smp.uniformContinuousOn_of_continuous
    (continuous_gap ρ ω c).continuousOn
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨δ, hδ, h⟩ := hu _ hη
  refine ⟨δ / 2, by positivity, fun s hs hgs t ht hts ↦ ?_⟩
  have h1 := h t ht _ (gmap_mem hsel hs) (lt_of_le_of_lt ((dist_pi_le_iff (by positivity)).mpr
    fun i ↦ by rw [Real.dist_eq]; exact hts i) (half_lt_self hδ))
  have h2 := hstep s hs hgs
  have h3 := mul_le_mul_of_nonneg_left (hbD s ⟨hs, hgs⟩)
    (by positivity : 0 ≤ c * (g / 2) / w₀)
  rw [Real.dist_eq] at h1
  linarith [(abs_lt.mp h1).1]

/-- Small gap parameters give small neighbourhoods. -/
private theorem gap_near {ρ : Fin (K + 2) → ℝ} (hρ : ρ ∈ smp (Fin (K + 2))) (hρ0 : 0 < ρ 0)
    {ω : ℝ} (hω : 0 < ω) (hω1 : ω ≤ 1) {r : ℝ} (hr : 0 < r) :
    ∃ c > 0, ∀ s ∈ smp (Fin (K + 2)), 0 ≤ gap ρ ω c s → ∀ i, |s i - ρ i| ≤ r := by
  set E := ω ^ (K + 1) with hE
  have hE0 : 0 < E := pow_pos hω _
  refine ⟨r * ρ 0 * E / 2, by positivity, fun s hs hgs i ↦ ?_⟩
  have h1 : ∑ i : Fin (K + 2), |s i * ρ 0 - ρ i * s 0| ≤ r * ρ 0 / 2 := by
    have h2 : E * ∑ i : Fin (K + 2), |s i * ρ 0 - ρ i * s 0| ≤
        ∑ i : Fin (K + 2), ω ^ (i : ℕ) * |s i * ρ 0 - ρ i * s 0| := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hω.le hω1 (by omega)) (abs_nonneg _)
    have h3 : r * ρ 0 * E / 2 * s 0 ≤ r * ρ 0 * E / 2 :=
      mul_le_of_le_one_right (by positivity) (le_one_of_smp hs 0)
    unfold gap at hgs
    have h4 : E * ∑ i : Fin (K + 2), |s i * ρ 0 - ρ i * s 0| ≤ E * (r * ρ 0 / 2) := by linarith
    exact le_of_mul_le_mul_left h4 hE0
  have h2 : |ρ 0 - s 0| ≤ r * ρ 0 / 2 := by
    refine le_trans (le_of_eq ?_) ((Finset.abs_sum_le_sum_abs _ _).trans h1)
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hs.2, hρ.2, one_mul, one_mul]
  have h3 := (Finset.single_le_sum (f := fun i ↦ |s i * ρ 0 - ρ i * s 0|)
    (fun i _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans h1
  have h4 : |(s i - ρ i) * ρ 0| ≤ r * ρ 0 := by
    have h5 : (s i - ρ i) * ρ 0 = (s i * ρ 0 - ρ i * s 0) - ρ i * (ρ 0 - s 0) := by ring
    rw [h5]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (hρ.1 i)]
    have h6 : ρ i * |ρ 0 - s 0| ≤ |ρ 0 - s 0| :=
      mul_le_of_le_one_left (abs_nonneg _) (le_one_of_smp hρ i)
    linarith
  rw [abs_mul, abs_of_pos hρ0] at h4
  exact le_of_mul_le_mul_right h4 hρ0

private theorem gap_self {ρ : Fin (K + 2) → ℝ} (hρ0 : 0 < ρ 0) {ω c : ℝ} (hc : 0 < c) :
    0 < gap ρ ω c ρ := by
  have : gap ρ ω c ρ = c * ρ 0 := by simp [gap]
  rw [this]
  positivity

end Stab

/-! ### The quasipotential in terms of path weights -/

section Cost

variable {A : ℕ → ℝ} {K : ℕ} {a : ℝ}

/-- The probability vector on the lumped classes with first coordinates `r`. -/
private noncomputable def lift (r : Fin (K + 1) → ℝ) : Fin (K + 2) → ℝ :=
  Fin.snoc (α := fun _ ↦ ℝ) r (1 - ∑ i, r i)

private theorem lift_castSucc (r : Fin (K + 1) → ℝ) (i : Fin (K + 1)) :
    lift r i.castSucc = r i := by simp [lift]

private theorem lift_last (r : Fin (K + 1) → ℝ) : lift r (Fin.last (K + 1)) = 1 - ∑ i, r i := by
  simp [lift]

private theorem lift_mem {r : Fin (K + 1) → ℝ} (hr : r ∈ truncatedSimplex K) :
    lift r ∈ smp (Fin (K + 2)) := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [lift_last]; linarith [hr.2]
    · rw [lift_castSucc]; exact hr.1 j
  · rw [Fin.sum_univ_castSucc, lift_last]
    simp only [lift_castSucc]
    ring

private theorem trunc_mem {t : Fin (K + 2) → ℝ} (ht : t ∈ smp (Fin (K + 2))) :
    (fun i : Fin (K + 1) ↦ t i.castSucc) ∈ truncatedSimplex K := by
  refine ⟨fun i ↦ ht.1 _, ?_⟩
  have := ht.2
  rw [Fin.sum_univ_castSucc] at this
  linarith [ht.1 (Fin.last (K + 1))]

private theorem lift_trunc {t : Fin (K + 2) → ℝ} (ht : t ∈ smp (Fin (K + 2))) :
    lift (fun i : Fin (K + 1) ↦ t i.castSucc) = t := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [lift_last]
    have := ht.2
    rw [Fin.sum_univ_castSucc] at this
    linarith
  · rw [lift_castSucc]

private theorem multinomialRate_eq {p t : Fin (K + 1) → ℝ} :
    multinomialRate K p t = ∑ i, entropyTerm (lift t i) (lift p i) := by
  rw [Fin.sum_univ_castSucc, lift_last, lift_last]
  simp only [lift_castSucc]
  rfl

/-- The relative entropy is minus the logarithm of the step weight. -/
private theorem sum_entropyTerm {p t : Fin (K + 2) → ℝ} (hp : p ∈ smp (Fin (K + 2)))
    (ht : t ∈ smp (Fin (K + 2))) :
    (0 < wt p t ∧ ∑ i, entropyTerm (t i) (p i) = ((-Real.log (wt p t) : ℝ) : EReal)) ∨
      (wt p t = 0 ∧ ∑ i, entropyTerm (t i) (p i) = ⊤) := by
  by_cases h : ∀ i, 0 < t i → 0 < p i
  · left
    have h1 := wt_eq_exp_neg ht.1 h
    refine ⟨h1 ▸ Real.exp_pos _, ?_⟩
    rw [h1, Real.log_exp, neg_neg]
    have h2 : ∀ i, entropyTerm (t i) (p i) = ((t i * Real.log (t i / p i) : ℝ) : EReal) := by
      intro i
      unfold entropyTerm
      split_ifs with h3 h4
      · simp [h3]
      · exact absurd h4 (h i (lt_of_le_of_ne (ht.1 i) (Ne.symm h3))).ne'
      · rfl
    simp only [h2]
    exact (map_sum (⟨⟨((↑) : ℝ → EReal), EReal.coe_zero⟩, EReal.coe_add⟩ : ℝ →+ EReal) _ _).symm
  · right
    push Not at h
    obtain ⟨i, hi, hpi⟩ := h
    have hpi' : p i = 0 := le_antisymm hpi (hp.1 i)
    refine ⟨wt_eq_zero hi hpi', ?_⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have h3 : entropyTerm (t i) (p i) = ⊤ := by simp [entropyTerm, hi.ne', hpi']
    rw [h3]
    refine EReal.top_add_of_ne_bot ?_
    have h4 : ∀ s : Finset (Fin (K + 2)), ∑ j ∈ s, entropyTerm (t j) (p j) ≠ ⊥ := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons j s hj ih =>
        rw [Finset.sum_cons]
        refine EReal.add_ne_bot_iff.mpr ⟨?_, ih⟩
        unfold entropyTerm
        split_ifs
        · simp
        · simp
        · exact EReal.coe_ne_bot _
    exact h4 _

private theorem truncatedLimitMap_eq (hA : ∀ k, 0 < A k) (hA_one : ∀ k, K < k → A k = 1)
    (ha : 0 < a) {r : Fin (K + 1) → ℝ} (hr : r ∈ truncatedSimplex K) :
    lift (truncatedLimitMap A K a r) = gmap (wfin A K a) (bfin A K) (lift r) := by
  have h1 : (fun i : Fin (K + 1) ↦ gmap (wfin A K a) (bfin A K) (lift r) i.castSucc) =
      truncatedLimitMap A K a r := by
    funext i
    have hfit : meanFitness A K (fun h ↦ if hh : h < K + 1 then r ⟨h, hh⟩ else 0) =
        fit (bfin A K) (lift r) := by
      unfold meanFitness fit bfin
      rw [Fin.sum_univ_castSucc, lift_last, ← Fin.sum_univ_eq_sum_range
        (fun h ↦ (if hh : h < K + 1 then r ⟨h, hh⟩ else 0) * (A h - 1)) (K + 1)]
      simp only [lift_castSucc, Fin.is_lt, dite_true, Fin.eta, Fin.val_castSucc, Fin.val_last,
        hA_one (K + 1) (Nat.lt_succ_self K), mul_sub, mul_one, Finset.sum_sub_distrib]
      ring
    unfold truncatedLimitMap limitMap gmap
    rw [hfit, div_eq_inv_mul]
    congr 1
    rw [Fin.sum_univ_castSucc]
    have h2 : wfin A K a (Fin.last (K + 1)) i.castSucc = 0 := by
      rw [wfin_eq, wtri_lt _ _ (by simp only [Fin.val_castSucc, Fin.val_last]; omega)]
    rw [h2, mul_zero, add_zero]
    have h3 : ∀ h : Fin (K + 1), lift r h.castSucc * wfin A K a h.castSucc i.castSucc =
        (fun h : ℕ ↦ if h ≤ i then (if hh : h < K + 1 then r ⟨h, hh⟩ else 0) * A h *
          (Real.exp (-a) * a ^ ((i : ℕ) - h) / ((i : ℕ) - h).factorial) else 0) h := by
      intro h
      have h4 : (i : ℕ) ≤ K := by omega
      simp only [lift_castSucc, wfin, wmat, lp, pw, Fin.val_castSucc, h4, ite_true, Fin.is_lt,
        dite_true, Fin.eta]
      split_ifs
      · ring
      · ring
    rw [Finset.sum_congr rfl fun h _ ↦ h3 h, Fin.sum_univ_eq_sum_range (fun h : ℕ ↦ if h ≤ i then
      (if hh : h < K + 1 then r ⟨h, hh⟩ else 0) * A h *
        (Real.exp (-a) * a ^ ((i : ℕ) - h) / ((i : ℕ) - h).factorial) else 0) (K + 1)]
    symm
    refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega)) (fun h hh ↦ ?_)
      fun h hh ↦ ?_
    · have := (Finset.mem_sdiff.mp hh).2
      rw [Finset.mem_range] at this
      rw [ite_eq_right (by omega)]
    · rw [Finset.mem_range] at hh
      rw [ite_eq_left (by omega)]
  rw [← h1]
  exact lift_trunc (gmap_mem (isSel_wfin hA K ha) (lift_mem hr))

private theorem oneStepCost_eq (hA : ∀ k, 0 < A k) (hA_one : ∀ k, K < k → A k = 1)
    (ha : 0 < a) {r t : Fin (K + 1) → ℝ} (hr : r ∈ truncatedSimplex K)
    (ht : t ∈ truncatedSimplex K) :
    (0 < wt (gmap (wfin A K a) (bfin A K) (lift r)) (lift t) ∧ oneStepCost A K a r t =
      ((-Real.log (wt (gmap (wfin A K a) (bfin A K) (lift r)) (lift t)) : ℝ) : EReal)) ∨
      (wt (gmap (wfin A K a) (bfin A K) (lift r)) (lift t) = 0 ∧ oneStepCost A K a r t = ⊤) := by
  unfold oneStepCost
  rw [multinomialRate_eq, truncatedLimitMap_eq hA hA_one ha hr]
  exact sum_entropyTerm (gmap_mem (isSel_wfin hA K ha) (lift_mem hr)) (lift_mem ht)

/-- Paths of positive weight have finite cost. -/
private theorem rch_to_path (hA : ∀ k, 0 < A k) (hA_one : ∀ k, K < k → A k = 1) (ha : 0 < a)
    {ρ : Fin (K + 2) → ℝ} (hρ : ρ ∈ smp (Fin (K + 2))) {x : ℝ} {t : Fin (K + 2) → ℝ}
    (h : Rch (wfin A K a) (bfin A K) ρ x t) : 0 < x → ∃ (l : ℕ)
      (s : Fin (l + 1) → Fin (K + 1) → ℝ), s 0 = (fun i : Fin (K + 1) ↦ ρ i.castSucc) ∧
        s (Fin.last l) = (fun i : Fin (K + 1) ↦ t i.castSucc) ∧ (∀ j, s j ∈ truncatedSimplex K) ∧
        ∑ j : Fin l, oneStepCost A K a (s j.castSucc) (s j.succ) = ((-Real.log x : ℝ) : EReal) := by
  have hsel := isSel_wfin hA K ha
  induction h with
  | base =>
    intro _
    exact ⟨0, fun _ i ↦ ρ i.castSucc, rfl, rfl, fun _ ↦ trunc_mem hρ, by simp⟩
  | @step x₀ s t hs ht ih =>
    intro hx
    have hsm := hs.mem hρ
    have hw0 := wt_nonneg (gmap_mem hsel hsm).1 ht.1
    have hx₀0 := (hs.bounds hsel hρ).1
    have hx₀ : 0 < x₀ := pos_of_mul_pos_left hx hw0
    have hw : 0 < wt (gmap (wfin A K a) (bfin A K) s) t := pos_of_mul_pos_right hx hx₀0
    obtain ⟨l, σ, h0, hl, hmem, hsum⟩ := ih hx₀
    refine ⟨l + 1, Fin.snoc (α := fun _ ↦ Fin (K + 1) → ℝ) σ fun i ↦ t i.castSucc, ?_, ?_, ?_, ?_⟩
    · rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
      exact h0
    · simp
    · intro j
      refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · rw [Fin.snoc_last]; exact trunc_mem ht
      · rw [Fin.snoc_castSucc]; exact hmem j
    · rw [Fin.sum_univ_castSucc]
      have e1 : ∀ j : Fin l, oneStepCost A K a
          (Fin.snoc (α := fun _ ↦ Fin (K + 1) → ℝ) σ (fun i ↦ t i.castSucc) j.castSucc.castSucc)
          (Fin.snoc (α := fun _ ↦ Fin (K + 1) → ℝ) σ (fun i ↦ t i.castSucc) j.castSucc.succ) =
          oneStepCost A K a (σ j.castSucc) (σ j.succ) := by
        intro j
        rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
      rw [Finset.sum_congr rfl fun j _ ↦ e1 j, hsum, Fin.snoc_castSucc, Fin.succ_last,
        Fin.snoc_last, hl]
      rcases oneStepCost_eq hA hA_one ha (trunc_mem hsm) (trunc_mem ht) with ⟨_, h2⟩ | ⟨h1, _⟩
      · rw [h2, lift_trunc hsm, lift_trunc ht, ← EReal.coe_add,
          Real.log_mul hx₀.ne' hw.ne', neg_add]
      · rw [lift_trunc hsm, lift_trunc ht] at h1
        exact absurd h1 hw.ne'

/-- Paths of finite cost have positive weight. -/
private theorem path_to_rch (hA : ∀ k, 0 < A k) (hA_one : ∀ k, K < k → A k = 1) (ha : 0 < a)
    {ρ : Fin (K + 2) → ℝ} (hρ : ρ ∈ smp (Fin (K + 2))) (l : ℕ)
    (s : Fin (l + 1) → Fin (K + 1) → ℝ) (h0 : s 0 = fun i : Fin (K + 1) ↦ ρ i.castSucc)
    (hs : ∀ j, s j ∈ truncatedSimplex K) :
    (∃ x > 0, Rch (wfin A K a) (bfin A K) ρ x (lift (s (Fin.last l))) ∧
      ∑ j : Fin l, oneStepCost A K a (s j.castSucc) (s j.succ) = ((-Real.log x : ℝ) : EReal)) ∨
      ∑ j : Fin l, oneStepCost A K a (s j.castSucc) (s j.succ) = ⊤ := by
  induction l with
  | zero =>
    refine Or.inl ⟨1, one_pos, ?_, by simp⟩
    rw [show Fin.last 0 = 0 from rfl, h0, lift_trunc hρ]
    exact Rch.base
  | succ l ih =>
    rw [Fin.sum_univ_castSucc]
    have h1 := ih (fun j ↦ s j.castSucc) (by simpa using h0) fun j ↦ hs _
    simp only [← Fin.succ_castSucc] at h1 ⊢
    rw [Fin.succ_last]
    have h2 := oneStepCost_eq hA hA_one ha (hs (Fin.last l).castSucc) (hs (Fin.last (l + 1)))
    rcases h1 with ⟨x, hx, hR, hsum⟩ | hsum
    · rw [hsum]
      rcases h2 with ⟨hw, h2⟩ | ⟨_, h2⟩
      · refine Or.inl ⟨_, mul_pos hx hw, hR.step (lift_mem (hs _)), ?_⟩
        rw [h2, ← EReal.coe_add, Real.log_mul hx.ne' hw.ne', neg_add]
      · exact Or.inr (by rw [h2]; exact EReal.add_top_of_ne_bot (EReal.coe_ne_bot _))
    · right
      rw [hsum]
      rcases h2 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2]
      · exact EReal.top_add_coe _
      · rfl

/-- The master-free state on the lumped classes. -/
private noncomputable def emp (K : ℕ) : Fin (K + 2) → ℝ := lift 0

private theorem emp_castSucc (i : Fin (K + 1)) : emp K i.castSucc = 0 := by
  simp [emp, lift_castSucc]

private theorem zero_mem : (0 : Fin (K + 1) → ℝ) ∈ truncatedSimplex K := by
  simp [truncatedSimplex]

/-- Below any level `c` above the quasipotential, there is a path of weight `x > 0` with cost
`-Real.log x < c`. -/
private theorem exists_rch_of_quasipotential_lt (hA : ∀ k, 0 < A k)
    (hA_one : ∀ k, K < k → A k = 1) (ha : 0 < a) {ρ : Fin (K + 2) → ℝ}
    (hρ : ρ ∈ smp (Fin (K + 2))) {c : ℝ}
    (h : quasipotential A K a (fun i : Fin (K + 1) ↦ ρ i.castSucc) 0 < (c : EReal)) :
    ∃ x > 0, Rch (wfin A K a) (bfin A K) ρ x (emp K) ∧ -Real.log x < c := by
  simp only [quasipotential, pathCost, iInf_lt_iff] at h
  obtain ⟨l, s, h0, hl, hs, hc⟩ := h
  rcases path_to_rch hA hA_one ha hρ (l + 1) s h0 hs with ⟨x, hx, hR, hsum⟩ | hsum
  · rw [hsum] at hc
    rw [hl] at hR
    exact ⟨x, hx, hR, by exact_mod_cast hc⟩
  · rw [hsum] at hc
    exact absurd hc (not_lt.mpr le_top)

/-- The quasipotential is at most the cost read off from the best weight. -/
private theorem quasipotential_le_pot (hA : ∀ k, 0 < A k) (hA_one : ∀ k, K < k → A k = 1)
    (ha : 0 < a) {ρ : Fin (K + 2) → ℝ} (H : Hyp (wfin A K a) (bfin A K) ρ) :
    quasipotential A K a (fun i : Fin (K + 1) ↦ ρ i.castSucc) 0 ≤
      ((pot (wfin A K a) (bfin A K) ρ (emp K) : ℝ) : EReal) := by
  have he : emp K ∈ smp (Fin (K + 2)) := lift_mem zero_mem
  have he0 : emp K ≠ ρ := fun h ↦ by
    have := H.pos (Fin.castSucc (0 : Fin (K + 1)))
    rw [← h, emp_castSucc] at this
    exact lt_irrefl _ this
  have key : ∀ x, 0 < x → Rch (wfin A K a) (bfin A K) ρ x (emp K) →
      quasipotential A K a (fun i : Fin (K + 1) ↦ ρ i.castSucc) 0 ≤
        ((-Real.log x : ℝ) : EReal) := by
    intro x hx hR
    obtain ⟨l, s, h0, hl, hs, hsum⟩ := rch_to_path hA hA_one ha H.mem hR hx
    have hl' : s (Fin.last l) = 0 := by
      rw [hl]
      funext i
      exact emp_castSucc i
    cases l with
    | zero =>
      exfalso
      have h1 : (fun i : Fin (K + 1) ↦ ρ i.castSucc) = 0 := by
        rw [← h0, show (0 : Fin (0 + 1)) = Fin.last 0 from rfl, hl']
      have h2 := congrFun h1 0
      exact (H.pos _).ne' h2
    | succ l =>
      rw [← hsum]
      simp only [quasipotential, pathCost]
      exact iInf_le_of_le l (iInf_le_of_le s (iInf_le_of_le h0 (iInf_le_of_le hl'
        (iInf_le_of_le hs le_rfl))))
  by_contra hlt
  push Not at hlt
  obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
  have hc1' : pot (wfin A K a) (bfin A K) ρ (emp K) < c := by exact_mod_cast hc1
  have hv := H.val_pos he
  have h1 : Real.exp (-c) < val (wfin A K a) (bfin A K) ρ (emp K) := by
    rw [← Real.lt_log_iff_exp_lt hv]
    unfold pot at hc1'
    linarith
  obtain ⟨x, hR, hx⟩ := H.exists_lt he h1
  have hx0 : 0 < x := (Real.exp_pos _).trans hx
  have h2 := hc2.trans_le (key x hx0 hR)
  have h3 : c < -Real.log x := by exact_mod_cast h2
  have h4 := (Real.lt_log_iff_exp_lt hx0).mpr hx
  linarith

end Cost

/-! ### Invariant laws as probability vectors -/

section Bridge

variable {A : ℕ → ℝ} {κ K ℓ m : ℕ} {q : ℝ}

/-- The weights of a probability measure on the occupancies. -/
private noncomputable def wgt (μ : ProbabilityMeasure (Occupancy ℓ m)) (o : Occupancy ℓ m) : ℝ :=
  (μ : Measure (Occupancy ℓ m)).real {o}

private theorem integral_eq_sum_wgt (μ : ProbabilityMeasure (Occupancy ℓ m))
    (g : Occupancy ℓ m → ℝ) :
    ∫ o, g o ∂(μ : Measure (Occupancy ℓ m)) = ∑ o, wgt μ o * g o := by
  rw [integral_fintype .of_finite]
  rfl

private theorem isInv_wgt (hκ : 2 ≤ κ) (hA : ∀ k, 0 < A k) (hq : 0 < q ∧ q < 1) (hm : m ≠ 0)
    {μ : ProbabilityMeasure (Occupancy ℓ m)} (h : IsInvariantOccupancyLaw A κ ℓ m q μ) :
    IsInv (occupancyTransition A κ ℓ m q) (wgt μ) := by
  refine ⟨fun o ↦ measureReal_nonneg, ?_, fun o' ↦ ?_⟩
  · have h1 := integral_eq_sum_wgt μ fun _ ↦ 1
    simpa using h1.symm
  · unfold wgt
    rw [measureReal_def, h o', tsum_fintype, ENNReal.toReal_sum fun o _ ↦
      ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ((isStoch_transition hκ hA hq hm).nonneg o o')]
    rfl

/-- Means of uniformly bounded functions that are close to a constant off sets of vanishing
mass. -/
private theorem tendsto_sum_of_mass {ℓ m : ℕ → ℕ} {w : ∀ n, Occupancy (ℓ n) (m n) → ℝ}
    (hw0 : ∀ n o, 0 ≤ w n o) (hw1 : ∀ n, ∑ o, w n o = 1)
    {g : ∀ n, Occupancy (ℓ n) (m n) → ℝ} {c C : ℝ} (hC : ∀ n o, |g n o - c| ≤ C)
    (h : ∀ ε > 0, ∃ E : ∀ n, Set (Occupancy (ℓ n) (m n)),
      Tendsto (fun n ↦ ∑ o, w n o * ind (E n) o) atTop (𝓝 0) ∧
        ∀ n, ∀ o ∉ E n, |g n o - c| ≤ ε) :
    Tendsto (fun n ↦ ∑ o, w n o * g n o) atTop (𝓝 c) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨E, hE, hg⟩ := h (ε / 2) (half_pos hε)
  have h1 : Tendsto (fun n ↦ C * ∑ o, w n o * ind (E n) o) atTop (𝓝 0) := by
    simpa using hE.const_mul C
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h1.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨N, fun n hn ↦ ?_⟩
  have h2 : ∑ o, w n o * g n o - c = ∑ o, w n o * (g n o - c) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
  have h3 : ∀ o, |w n o * (g n o - c)| ≤ w n o * (ε / 2) + C * (w n o * ind (E n) o) := by
    intro o
    rw [abs_mul, abs_of_nonneg (hw0 n o)]
    by_cases ho : o ∈ E n
    · rw [ind_of_mem ho]
      have h4 := mul_le_mul_of_nonneg_left (hC n o) (hw0 n o)
      have h5 := mul_nonneg (hw0 n o) (half_pos hε).le
      linarith
    · rw [ind_of_notMem ho, mul_zero, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_left (hg n o ho) (hw0 n o)
  rw [Real.dist_eq, h2]
  refine lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun o _ ↦ h3 o))
    ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw1, ← Finset.mul_sum]
  linarith [hN n hn]

private theorem classProportions_eq {k : ℕ} (hk : k ≤ K) (o : Occupancy ℓ m) (i : Fin (k + 1)) :
    classProportions k o i = frq K o ⟨i, by omega⟩ := by
  unfold classProportions frq
  have h1 : ∀ b : Fin (ℓ + 1), cl K b = (⟨i, by omega⟩ : Fin (K + 2)) ↔ (b : ℕ) = i := by
    intro b
    simp only [cl, Fin.mk.injEq]
    omega
  simp only [h1]
  split_ifs with hi
  · rw [Finset.sum_eq_single ⟨i, hi⟩]
    · simp
    · intro b _ hb
      rw [ite_eq_right fun h ↦ hb (Fin.ext h)]
    · simp
  · rw [Finset.sum_eq_zero fun b _ ↦ ite_eq_right fun h ↦ hi (by have := b.2; omega), zero_div]

/-- Concentration of the class proportions gives the three limits of the theorem. -/
private theorem limits_of_mass {ℓ m : ℕ → ℕ} (hm : ∀ n, m n ≠ 0)
    (μ : ∀ n, ProbabilityMeasure (Occupancy (ℓ n) (m n))) {k : ℕ} (hk : k ≤ K)
    {x : Fin (K + 2) → ℝ} (hx : x ∈ smp (Fin (K + 2)))
    (h : ∀ r > 0, Tendsto (fun n ↦ ∑ o, wgt (μ n) o *
      ind {o : Occupancy (ℓ n) (m n) | ∃ i, r < |frq K o i - x i|} o) atTop (𝓝 0))
    {y : Fin (k + 1) → ℝ} (hy : ∀ i : Fin (k + 1), y i = x ⟨i, by omega⟩) :
    Tendsto (fun n ↦ classProportionLaw (μ n) k) atTop (𝓝 (diracProba y)) ∧
      Tendsto (fun n ↦ stationaryMeanProportion (μ n) k) atTop (𝓝 (y (Fin.last k))) ∧
      Tendsto (fun n ↦ stationaryVarianceProportion (μ n) k) atTop (𝓝 0) := by
  have hw0 : ∀ n o, 0 ≤ wgt (μ n) o := fun n o ↦ measureReal_nonneg
  have hw1 : ∀ n, ∑ o, wgt (μ n) o = 1 := fun n ↦ by
    simpa using (integral_eq_sum_wgt (μ n) fun _ ↦ 1).symm
  -- functions of the proportions that are continuous at the limit point
  have key : ∀ (f : (Fin (k + 1) → ℝ) → ℝ) (C : ℝ), ContinuousAt f y →
      (∀ n (o : Occupancy (ℓ n) (m n)), |f (classProportions k o) - f y| ≤ C) →
      Tendsto (fun n ↦ ∑ o, wgt (μ n) o * f (classProportions k o)) atTop (𝓝 (f y)) := by
    intro f C hf hC
    refine tendsto_sum_of_mass hw0 hw1 hC fun ε hε ↦ ?_
    obtain ⟨r, hr, hfr⟩ := Metric.continuousAt_iff.mp hf ε hε
    refine ⟨fun n ↦ {o | ∃ i, r / 2 < |frq K o i - x i|}, h _ (half_pos hr), fun n o ho ↦ ?_⟩
    have h1 : dist (classProportions k o) y < r := by
      refine lt_of_le_of_lt ((dist_pi_le_iff (half_pos hr).le).mpr fun i ↦ ?_) (half_lt_self hr)
      rw [Real.dist_eq, classProportions_eq hk, hy]
      simp only [Set.mem_ofPred_eq, not_exists, not_lt] at ho
      exact ho _
    have h2 := hfr h1
    rw [Real.dist_eq] at h2
    exact h2.le
  have hbd : ∀ n (o : Occupancy (ℓ n) (m n)),
      0 ≤ classProportion k o ∧ classProportion k o ≤ 1 := by
    intro n o
    have h1 := frq_mem K (hm n) o
    rw [classProportion, classProportions_eq hk]
    exact ⟨h1.1 _, le_one_of_smp h1 _⟩
  have hyb : 0 ≤ y (Fin.last k) ∧ y (Fin.last k) ≤ 1 := by
    rw [hy]
    exact ⟨hx.1 _, le_one_of_smp hx _⟩
  have hc : Continuous fun v : Fin (k + 1) → ℝ ↦ v (Fin.last k) := continuous_apply _
  have hmean : Tendsto (fun n ↦ stationaryMeanProportion (μ n) k) atTop
      (𝓝 (y (Fin.last k))) := by
    have h1 := key (fun v ↦ v (Fin.last k)) 1 hc.continuousAt fun n o ↦ by
      have h2 := hbd n o
      rw [classProportion] at h2
      rw [abs_le]
      constructor <;> linarith [h2.1, h2.2, hyb.1, hyb.2]
    refine h1.congr fun n ↦ ?_
    rw [stationaryMeanProportion, integral_eq_sum_wgt]
    rfl
  refine ⟨?_, hmean, ?_⟩
  · rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have h1 : ∫ v, f v ∂(diracProba y : Measure (Fin (k + 1) → ℝ)) = f y := by
      simp [diracProba]
    rw [h1]
    have h2 := key f (2 * ‖f‖) f.continuous.continuousAt fun n o ↦ by
      have h3 := f.norm_coe_le_norm (classProportions k o)
      have h4 := f.norm_coe_le_norm y
      rw [Real.norm_eq_abs] at h3 h4
      linarith [abs_sub (f (classProportions k o)) (f y)]
    refine h2.congr fun n ↦ ?_
    rw [classProportionLaw, ProbabilityMeasure.toMeasure_map, integral_map
      (measurable_of_finite _).aemeasurable f.continuous.aestronglyMeasurable, integral_eq_sum_wgt]
  · have h1 := key (fun v ↦ v (Fin.last k) ^ 2) 1 (hc.pow 2).continuousAt fun n o ↦ by
      have h2 := hbd n o
      rw [classProportion] at h2
      rw [abs_le]
      constructor <;> nlinarith [h2.1, h2.2, hyb.1, hyb.2]
    have h3 := h1.sub (hmean.pow 2)
    rw [sub_self] at h3
    refine h3.congr fun n ↦ ?_
    rw [stationaryVarianceProportion, ProbabilityTheory.variance_eq_sub MemLp.of_discrete,
      integral_eq_sum_wgt, stationaryMeanProportion]
    rfl

end Bridge

/-! ### Identification of the fixed point -/

section Ident

variable {A : ℕ → ℝ} {K : ℕ} {a : ℝ}

/-- The weights of the limiting map without lumping. -/
private noncomputable def wun (A : ℕ → ℝ) (a : ℝ) (h i : ℕ) : ℝ :=
  A h * (Real.exp (-a) * a ^ (i - h) / (i - h).factorial)

private theorem wun_diag (i : ℕ) : wun A a i i = A i * Real.exp (-a) := by simp [wun]

/-- Two solutions of the triangular eigenvalue equations are proportional. -/
private theorem eigen_unique {N : ℕ} {w₀ : ℝ} (hd : ∀ i, 0 < i → i ≤ N → wun A a i i < w₀)
    {r s : ℕ → ℝ} (hr : ∀ i ≤ N, ∑ h ∈ Finset.range (i + 1), r h * wun A a h i = w₀ * r i)
    (hs : ∀ i ≤ N, ∑ h ∈ Finset.range (i + 1), s h * wun A a h i = w₀ * s i) :
    ∀ i ≤ N, r i * s 0 = s i * r 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · ring
    have h1 := hr i hi
    have h2 := hs i hi
    rw [Finset.sum_range_succ] at h1 h2
    have h3 : (∑ h ∈ Finset.range i, r h * wun A a h i) * s 0 =
        (∑ h ∈ Finset.range i, s h * wun A a h i) * r 0 := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun h hh ↦ ?_
      rw [Finset.mem_range] at hh
      linear_combination wun A a h i * ih h hh (by omega)
    have h4 : (w₀ - wun A a i i) * (r i * s 0 - s i * r 0) = 0 := by
      linear_combination h3 - s 0 * h1 + r 0 * h2
    rcases mul_eq_zero.mp h4 with h5 | h5
    · linarith [hd i h0 hi]
    · linarith

private theorem limitMap_eq (r : ℕ → ℝ) (i : ℕ) : limitMap A K a r i =
    (meanFitness A K r)⁻¹ * ∑ h ∈ Finset.range (i + 1), r h * wun A a h i := by
  unfold limitMap wun
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The fixed point of the lumped map extends to the fixed point of the limiting map. -/
private theorem mainFixedPoint_eq {K₀ : ℕ} (hK : K₀ ≤ K)
    (hA_max : ∀ k, 1 ≤ k → A k < A 0) (hA_one : ∀ k, K₀ < k → A k = 1)
    (hth : 1 < A 0 * Real.exp (-a)) {ρ : Fin (K + 2) → ℝ}
    (H : Hyp (wfin A K a) (bfin A K) ρ) (hfit : fit (bfin A K) ρ = A 0 * Real.exp (-a))
    (i : Fin (K + 2)) (hi : (i : ℕ) ≤ K) : mainFixedPoint A K₀ a i = ρ i := by
  have hw : 0 < A 0 * Real.exp (-a) := by linarith
  have hd : ∀ i, 0 < i → wun A a i i < A 0 * Real.exp (-a) := fun i hi ↦ by
    rw [wun_diag]
    exact mul_lt_mul_of_pos_right (hA_max i hi) (Real.exp_pos _)
  set w₀ := A 0 * Real.exp (-a) with hw₀
  -- the lumped fixed point as a sequence
  set s : ℕ → ℝ := fun j ↦ if hj : j < K + 2 then ρ ⟨j, hj⟩ else 0 with hs
  have hsρ : ∀ j : Fin (K + 2), s j = ρ j := fun j ↦ by simp [hs]
  have hs0 : 0 < s 0 := by
    have := hsρ 0
    rw [Fin.val_zero] at this
    rw [this]
    exact H.pos 0
  have hse : ∀ i ≤ K, ∑ h ∈ Finset.range (i + 1), s h * wun A a h i = w₀ * s i := by
    intro i hi
    have h1 := congrFun H.fix (⟨i, by omega⟩ : Fin (K + 2))
    rw [gmap, hfit, div_eq_iff hw.ne', ← hsρ] at h1
    rw [mul_comm w₀, ← h1]
    have h2 : ∀ h : Fin (K + 2), ρ h * wfin A K a h ⟨i, by omega⟩ =
        (fun h : ℕ ↦ s h * if h ≤ i then wun A a h i else 0) h := by
      intro h
      simp only [hsρ, wfin, wmat, lp, pw, hi, ite_true, wun]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun h _ ↦ h2 h, Fin.sum_univ_eq_sum_range (fun h : ℕ ↦ s h *
      if h ≤ i then wun A a h i else 0) (K + 2)]
    refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega)) (fun h hh ↦ ?_)
      fun h hh ↦ ?_
    · have := (Finset.mem_sdiff.mp hh).2
      rw [Finset.mem_range] at this
      rw [ite_eq_right (by omega), mul_zero]
    · rw [Finset.mem_range] at hh
      rw [ite_eq_left (by omega)]
  have hsm : 1 + ∑ h ∈ Finset.range (K₀ + 1), s h * (A h - 1) = w₀ := by
    have h1 : ∑ h : Fin (K + 2), ρ h * (A h - 1) = w₀ - 1 := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, H.mem.2]
      rw [← hfit]
      rfl
    have h2 : ∑ h : Fin (K + 2), ρ h * (A h - 1) =
        ∑ h ∈ Finset.range (K + 2), s h * (A h - 1) := by
      rw [← Fin.sum_univ_eq_sum_range (fun h ↦ s h * (A h - 1)) (K + 2)]
      exact Finset.sum_congr rfl fun h _ ↦ by rw [hsρ]
    have h3 : ∑ h ∈ Finset.range (K₀ + 1), s h * (A h - 1) =
        ∑ h ∈ Finset.range (K + 2), s h * (A h - 1) := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun h _ hh ↦ ?_
      rw [Finset.mem_range] at hh
      rw [hA_one h (by omega), sub_self, mul_zero]
    linarith
  -- a fixed point exists
  have hex : ∃ ρ : ℕ → ℝ, (∀ i, limitMap A K₀ a ρ i = ρ i) ∧ 0 < ρ 0 := by
    set c := coef (wun A a) with hc
    have hce : ∀ i, ∑ h ∈ Finset.range (i + 1), c h * wun A a h i = w₀ * c i := by
      intro i
      cases i with
      | zero => simp [hc, coef, wun, hw₀]
      | succ j =>
        have h1 : c (j + 1) * (w₀ - wun A a (j + 1) (j + 1)) =
            ∑ h ∈ Finset.range (j + 1), c h * wun A a h (j + 1) := by
          have h2 := (sub_pos.mpr (hd (j + 1) (by omega))).ne'
          rw [← Fin.sum_univ_eq_sum_range (fun h ↦ c h * wun A a h (j + 1)) (j + 1), hc, coef,
            wun_diag 0]
          exact div_mul_cancel₀ _ h2
        rw [Finset.sum_range_succ, ← h1]
        ring
    have hc0 : c 0 = 1 := by rw [hc, coef]
    have hcs := eigen_unique (fun i hi _ ↦ hd i hi) (fun i (_ : i ≤ K) ↦ hce i) hse
    rw [hc0] at hcs
    refine ⟨fun j ↦ s 0 * c j, fun i ↦ ?_, by simpa [hc0] using hs0⟩
    have h1 : meanFitness A K₀ (fun j ↦ s 0 * c j) = w₀ := by
      rw [← hsm, meanFitness]
      congr 1
      refine Finset.sum_congr rfl fun h hh ↦ ?_
      rw [Finset.mem_range] at hh
      linear_combination (A h - 1) * hcs h (by omega)
    rw [limitMap_eq, h1, inv_mul_eq_iff_eq_mul₀ hw.ne']
    simp only [mul_assoc, ← Finset.mul_sum, hce]
    ring
  -- and it is the only one
  have hr : (∀ i, limitMap A K₀ a (mainFixedPoint A K₀ a) i = mainFixedPoint A K₀ a i) ∧
      0 < mainFixedPoint A K₀ a 0 := by
    rw [mainFixedPoint, dite_eq_left hex]
    exact hex.choose_spec
  set r := mainFixedPoint A K₀ a with hrdef
  have hφ : meanFitness A K₀ r = w₀ := by
    have h1 := hr.1 0
    have h2 : meanFitness A K₀ r ≠ 0 := fun h ↦ by
      rw [limitMap_eq, h, inv_zero, zero_mul] at h1
      exact hr.2.ne h1
    rw [limitMap_eq, inv_mul_eq_iff_eq_mul₀ h2, Finset.sum_range_one, wun_diag, mul_comm] at h1
    exact (mul_right_cancel₀ hr.2.ne' h1).symm
  have hre : ∀ i, ∑ h ∈ Finset.range (i + 1), r h * wun A a h i = w₀ * r i := by
    intro i
    have h1 := hr.1 i
    rwa [limitMap_eq, hφ, inv_mul_eq_iff_eq_mul₀ hw.ne'] at h1
  have hrs := eigen_unique (fun i hi _ ↦ hd i hi) (fun i (_ : i ≤ K) ↦ hre i) hse
  have h0 : r 0 = s 0 := by
    have h1 : (∑ h ∈ Finset.range (K₀ + 1), r h * (A h - 1)) * s 0 =
        (∑ h ∈ Finset.range (K₀ + 1), s h * (A h - 1)) * r 0 := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun h hh ↦ ?_
      rw [Finset.mem_range] at hh
      linear_combination (A h - 1) * hrs h (by omega)
    rw [meanFitness] at hφ
    have h2 : (w₀ - 1) * (s 0 - r 0) = 0 := by
      linear_combination h1 - s 0 * hφ + r 0 * hsm
    rcases mul_eq_zero.mp h2 with h3 | h3 <;> linarith
  have h1 := hrs i hi
  rw [h0, hsρ] at h1
  exact mul_right_cancel₀ hs0.ne' h1

end Ident

/-! ### Below the critical curve -/

section Below

variable {κ : ℕ} {A : ℕ → ℝ} {K : ℕ} {a α : ℝ} {ℓ m : ℕ → ℕ} {q : ℕ → ℝ}

private theorem tendsto_poly_exp (hℓ : Tendsto ℓ atTop atTop) (C : ℝ) (N : ℕ) {d : ℝ}
    (hd : 0 < d) :
    Tendsto (fun n ↦ C * ((ℓ n : ℝ) + 1) ^ N * Real.exp (-(d * ℓ n))) atTop (𝓝 0) := by
  have hℓ' : Tendsto (fun n ↦ (ℓ n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hℓ
  have h1 : Tendsto (fun n ↦ Real.exp (-(d / 2 * ℓ n))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (hℓ'.const_mul_atTop (half_pos hd))
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [hℓ'.eventually (eventually_poly_le_exp |C| N (half_pos hd))] with n hn
  have h2 : (0 : ℝ) ≤ ((ℓ n : ℝ) + 1) ^ N := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h2, abs_of_pos (Real.exp_pos _)]
  calc |C| * ((ℓ n : ℝ) + 1) ^ N * Real.exp (-(d * ℓ n))
      ≤ Real.exp (d / 2 * ℓ n) * Real.exp (-(d * ℓ n)) :=
        mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- Comparison of the exponential rates in the population size and in the genome length. -/
private theorem Reg.eventually_rate (R : Reg κ A K a α ℓ m q) {b c : ℝ} (h : c * α < b) :
    ∀ᶠ n in atTop, c * m n ≤ b * ℓ n := by
  have h1 := (R.hmℓ.const_mul c).eventually (gt_mem_nhds h)
  filter_upwards [h1, R.hℓ.eventually_ge_atTop 1] with n hn h2
  have h3 : (0 : ℝ) < ℓ n := by exact_mod_cast h2
  rw [← mul_div_assoc, div_lt_iff₀ h3] at hn
  exact hn.le

/-- If the states without individuals in the classes `0, …, K` are reached at an exponential rate
below the critical one, they carry almost all of the invariant mass. -/
private theorem Reg.below (R : Reg κ A K a α ℓ m q) {w : ∀ n, Occupancy (ℓ n) (m n) → ℝ}
    (hw : ∀ n, IsInv (occupancyTransition A κ (ℓ n) (m n) (q n)) (w n)) {c : ℝ}
    (hcκ : c * α < Real.log κ) {J : ℕ}
    (hreach : ∀ᶠ n in atTop, ∀ o : Occupancy (ℓ n) (m n), Real.exp (-(c * m n)) ≤
      hit (occupancyTransition A κ (ℓ n) (m n) (q n)) (Zs K) (J * ℓ n) o) :
    Tendsto (fun n ↦ ∑ o, w n o * ind (Zs K)ᶜ o) atTop (𝓝 0) := by
  have hα := R.hα
  have hκ0 : (0 : ℝ) < κ := by exact_mod_cast (by have := R.two_le; omega : 0 < κ)
  set ε := (Real.log κ - c * α) / (4 * (1 + α)) with hε
  have hε0 : 0 < ε := div_pos (by linarith) (by positivity)
  have hεα : ε * (4 * (1 + α)) = Real.log κ - c * α := div_mul_cancel₀ _ (by positivity)
  obtain ⟨z₀, hz₀, hz₀1, hav⟩ := R.avoid hε0
  set z := min z₀ (ε / (2 * κ)) with hz
  have hz0 : 0 < z := lt_min hz₀ (by positivity)
  have hz1 : z ≤ 1 := (min_le_left _ _).trans (by linarith)
  have hzε : ((κ : ℝ) - 1) * z ≤ ε / 2 := by
    calc ((κ : ℝ) - 1) * z ≤ κ * (ε / (2 * κ)) :=
          mul_le_mul (by linarith) (min_le_right _ _) hz0.le hκ0.le
      _ = ε / 2 := by field_simp
  obtain ⟨T, hT, hdr⟩ := R.exists_drift hε0 hz0.le hzε
  have hrate := R.eventually_rate (b := Real.log κ - 2 * ε) (c := c + ε) (by nlinarith)
  have hlim := tendsto_poly_exp R.hℓ (2 * (J + 1) * (2 * α / z ^ K)) 2 hε0
  refine squeeze_zero' (Eventually.of_forall fun n ↦ Finset.sum_nonneg fun o _ ↦
    mul_nonneg ((hw n).nonneg o) (ind_nonneg _ _)) ?_ hlim
  filter_upwards [hav z hz0 (min_le_left _ _) T, hdr, hrate, hreach, R.basic,
    R.hℓ.eventually_ge_atTop 1] with n h1 h2 h3 h4 h5 hℓ1
  obtain ⟨hs, -, -, hb, -⟩ := h5
  have hm : m n ≠ 0 := by have := R.m_one n; omega
  have hP := isStoch_transition (A := A) (ℓ := ℓ n) R.two_le R.pos (R.hq n) hm
  have hℓ0 : (0 : ℝ) < ℓ n := by exact_mod_cast hℓ1
  obtain ⟨hf1, hf2⟩ := act_fz_le (ℓ := ℓ n) (K := K) R.two_le R.pos R.one (R.hq n) hs hm hz0 hz1
    (T := T * ℓ n) (Nat.mul_pos hT hℓ1)
  have hu := (uv_bounds R.two_le (R.hq n) hs hz0.le hz1 (T * ℓ n))
  have hu0 : 0 ≤ (uv κ (q n) z (T * ℓ n)).2 := hu.1.trans hu.2.1
  have key := (hw n).mass_le hP (f := fz κ K (q n) z (T * ℓ n))
    (p := Real.exp (-(ε * m n)) * Real.exp (-(c * m n)))
    (B := {o | fz κ K (q n) z (T * ℓ n) o ≤ 1 / 2}) (W := (Zs K)ᶜ)
    (J := J * ℓ n + Nat.sqrt (ℓ n)) (fun o ↦ min_le_left _ _) (by positivity) hf2
    (fun o ho ↦ ho) (fun o ho ↦ hf1 o ho) (by positivity) (fun o _ ↦
      (mul_le_mul_of_nonneg_left (h4 o) (Real.exp_pos _).le).trans
        (mul_hit_le_hit_add hP h1 _ o))
  refine key.trans ?_
  rw [div_le_iff₀ (by positivity)]
  have e1 : ((J * ℓ n + Nat.sqrt (ℓ n) : ℕ) : ℝ) ≤ (J + 1) * ((ℓ n : ℝ) + 1) := by
    have : ((Nat.sqrt (ℓ n) : ℕ) : ℝ) ≤ ℓ n := by exact_mod_cast Nat.sqrt_le_self _
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) J]
  have e2 : (m n : ℝ) * ((uv κ (q n) z (T * ℓ n)).2 ^ ℓ n / z ^ K) ≤
      2 * α / z ^ K * ((ℓ n : ℝ) + 1) * Real.exp (-((Real.log κ - ε) * ℓ n)) := by
    calc (m n : ℝ) * ((uv κ (q n) z (T * ℓ n)).2 ^ ℓ n / z ^ K)
        ≤ (2 * α * ((ℓ n : ℝ) + 1)) * (Real.exp (-((Real.log κ - ε) * ℓ n)) / z ^ K) := by
          refine mul_le_mul (hb.trans ?_) (div_le_div_of_nonneg_right h2 (by positivity))
            (by positivity) (by positivity)
          nlinarith
      _ = _ := by ring
  have e3 : Real.exp (-((Real.log κ - ε) * ℓ n)) ≤ Real.exp (-(ε * ℓ n)) *
      (Real.exp (-(ε * m n)) * Real.exp (-(c * m n))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  calc 2 * ((J * ℓ n + Nat.sqrt (ℓ n) : ℕ) : ℝ) *
        ((m n : ℝ) * ((uv κ (q n) z (T * ℓ n)).2 ^ ℓ n / z ^ K))
      ≤ 2 * ((J + 1) * ((ℓ n : ℝ) + 1)) * (2 * α / z ^ K * ((ℓ n : ℝ) + 1) *
          (Real.exp (-(ε * ℓ n)) * (Real.exp (-(ε * m n)) * Real.exp (-(c * m n))))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left e1 zero_le_two)
          (e2.trans (mul_le_mul_of_nonneg_left e3 (by positivity))) (by positivity) (by positivity)
    _ = _ := by ring

private theorem mem_Zs_iff {ℓ m : ℕ} (hm : m ≠ 0) (o : Occupancy ℓ m) :
    o ∈ Zs K ↔ ∀ i : Fin (K + 2), (i : ℕ) ≤ K → frq K o i = 0 := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  constructor
  · intro h i hi
    unfold frq
    rw [Finset.sum_eq_zero, zero_div]
    intro b _
    split_ifs with hb
    · have h1 : (b : ℕ) ≤ K := by
        have := congrArg Fin.val hb
        simp only [cl] at this
        omega
      rw [h b h1, Nat.cast_zero]
    · rfl
  · intro h b hb
    have h1 := h (cl K b) (by simp only [cl]; omega)
    unfold frq at h1
    rw [div_eq_zero_iff, or_iff_left hm', Finset.sum_eq_zero_iff_of_nonneg fun b' _ ↦ by
      split_ifs <;> positivity] at h1
    simpa using h1 b (Finset.mem_univ _)

private theorem frq_eq_emp {ℓ m : ℕ} (hm : m ≠ 0) {o : Occupancy ℓ m} (ho : o ∈ Zs K) :
    frq K o = emp K := by
  rw [← lift_trunc (frq_mem K hm o), emp]
  congr 1
  funext i
  exact (mem_Zs_iff hm o).mp ho _ (by simp only [Fin.val_castSucc]; omega)

/-- One step to a population without individuals in the classes `0, …, K`. -/
private theorem act_ind_Zs {ℓ m : ℕ} {q : ℝ} (o : Occupancy ℓ m) :
    act (occupancyTransition A κ ℓ m q) (ind (Zs K)) o =
      lumpLaw K (offspringClassProb A κ ℓ q o.1) (Fin.last (K + 1)) ^ m := by
  have h1 : (ind (Zs K) : Occupancy ℓ m → ℝ) =
      fun o' ↦ ∏ k : Fin (ℓ + 1), (if K < (k : ℕ) then (1 : ℝ) else 0) ^ o'.1 k := by
    funext o'
    by_cases h : o' ∈ Zs K
    · rw [ind_of_mem h, Finset.prod_eq_one]
      intro k _
      split_ifs with hk
      · exact one_pow _
      · rw [h k (by omega), pow_zero]
    · rw [ind_of_notMem h]
      simp only [Zs, Set.mem_ofPred_eq, not_forall] at h
      obtain ⟨b, hb, hb'⟩ := h
      refine (Finset.prod_eq_zero (Finset.mem_univ b) ?_).symm
      rw [ite_eq_right (by omega), zero_pow hb']
  rw [h1, act_prod]
  congr 1
  rw [lumpLaw_eq_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  congr 1
  have h2 : cl K h = Fin.last (K + 1) ↔ K < (h : ℕ) := by
    rw [Fin.ext_iff]
    simp only [cl, Fin.val_last]
    omega
  simp only [h2]

/-- From a compact set driven to the master-free state, the classes `0, …, K` empty with a
probability that is not exponentially small. -/
private theorem Reg.sweep (R : Reg κ A K a α ℓ m q) {C : Set (Fin (K + 2) → ℝ)} (hC : IsCompact C)
    (hCs : C ⊆ smp (Fin (K + 2)))
    (hlim : ∀ s ∈ C, ∃ x : Fin (K + 2) → ℝ, x (Fin.last (K + 1)) = 1 ∧
      Tendsto (fun n ↦ (gmap (wfin A K a) (bfin A K))^[n] s) atTop (𝓝 x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ᶠ n in atTop, ∀ o : Occupancy (ℓ n) (m n), frq K o ∈ C →
      Real.exp (-(ε * m n)) ≤ hit (occupancyTransition A κ (ℓ n) (m n) (q n)) (Zs K) M o := by
  have hA0 := R.pos 0
  have hsel := isSel_wfin R.pos K R.ha
  -- a neighbourhood of the master-free state
  have hexp : Real.exp (-(ε / 4)) < 1 :=
    (Real.exp_lt_exp.mpr (by linarith)).trans_eq Real.exp_zero
  obtain ⟨θ, hθ0, hθ1, hθ⟩ : ∃ θ > 0, θ < 1 ∧
      Real.exp (-(ε / 4)) < (1 - θ) / (1 + θ * A 0) := by
    have h1 : ContinuousAt (fun θ : ℝ ↦ (1 - θ) / (1 + θ * A 0)) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
    have h2 : ∀ᶠ θ in 𝓝 (0 : ℝ), Real.exp (-(ε / 4)) < (1 - θ) / (1 + θ * A 0) :=
      h1.eventually (lt_mem_nhds (by
        simp only [sub_zero, zero_mul, add_zero, div_one]
        exact hexp))
    have h3 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
    obtain ⟨θ, h3, h4⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and h3).exists
    exact ⟨θ, h4.1, h4.2, h3⟩
  have hUo : IsOpen {s : Fin (K + 2) → ℝ | 1 - θ < s (Fin.last (K + 1))} :=
    isOpen_lt continuous_const (continuous_apply _)
  obtain ⟨M, hM⟩ := R.flow hC hCs hUo fun s hs ↦ by
    obtain ⟨x, hx, hxl⟩ := hlim s hs
    exact ((((continuous_apply (Fin.last (K + 1))).tendsto x).comp hxl).eventually
      (lt_mem_nhds (by rw [hx]; linarith))).exists
  have hδ : 0 < Real.exp (-(ε / 4)) - Real.exp (-(ε / 2)) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  refine ⟨M + 1, ?_⟩
  filter_upwards [hM, R.eventually_close hδ, R.eventually_poly (2 ^ M) 0 (half_pos hε)]
    with n h1 h2 h3 o ho
  have hm : m n ≠ 0 := by have := R.m_one n; omega
  have hP := isStoch_transition (A := A) (ℓ := ℓ n) R.two_le R.pos (R.hq n) hm
  have h4 : ∀ o ∈ {o : Occupancy (ℓ n) (m n) | frq K o ∈
      {s : Fin (K + 2) → ℝ | 1 - θ < s (Fin.last (K + 1))}}, Real.exp (-(ε / 2 * m n)) ≤
        hit (occupancyTransition A κ (ℓ n) (m n) (q n)) (Zs K) 1 o := by
    intro o ho
    have hs := frq_mem K hm o
    simp only [Set.mem_ofPred_eq] at ho
    refine le_trans ?_ (iterate_act_ind_le_hit hP (Zs K) 1 o)
    rw [Function.iterate_one, act_ind_Zs, show -(ε / 2 * m n) = (m n : ℝ) * -(ε / 2) by ring,
      Real.exp_nat_mul]
    refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ _
    have h5 := (abs_le.mp (h2 o (Fin.last (K + 1)))).1
    have h6 : (1 - θ) / (1 + θ * A 0) ≤
        gmap (wfin A K a) (bfin A K) (frq K o) (Fin.last (K + 1)) := by
      have hf := fit_pos hsel hs
      have h7 : fit (bfin A K) (frq K o) ≤ 1 + θ * A 0 := by
        have h8 : ∀ i : Fin (K + 1), frq K o i.castSucc * bfin A K i.castSucc ≤
            frq K o i.castSucc * A 0 := fun i ↦ by
          refine mul_le_mul_of_nonneg_left ?_ (hs.1 _)
          rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
          · simp [bfin, h]
          · exact (R.dom (i : ℕ) h).le
        have h9 := hs.2
        rw [Fin.sum_univ_castSucc] at h9
        unfold fit
        rw [Fin.sum_univ_castSucc]
        have h10 : bfin A K (Fin.last (K + 1)) = 1 := R.one _ (by simp)
        rw [h10]
        have h11 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ h8 i
        rw [← Finset.sum_mul] at h11
        have h12 := le_one_of_smp hs (Fin.last (K + 1))
        nlinarith
      have h8 : frq K o (Fin.last (K + 1)) ≤ ∑ h, frq K o h * wfin A K a h (Fin.last (K + 1)) := by
        have h9 := Finset.single_le_sum (f := fun h ↦ frq K o h * wfin A K a h (Fin.last (K + 1)))
          (fun h _ ↦ mul_nonneg (hs.1 h) (hsel.nonneg h _)) (Finset.mem_univ (Fin.last (K + 1)))
        have h10 : wfin A K a (Fin.last (K + 1)) (Fin.last (K + 1)) = 1 := by
          rw [wfin_eq, wtri_diag R.one, ite_eq_right (by simp)]
        simpa [h10] using h9
      unfold gmap
      rw [div_le_div_iff₀ (by positivity) hf]
      exact mul_le_mul (ho.le.trans h8) h7 hf.le
        (Finset.sum_nonneg fun h _ ↦ mul_nonneg (hs.1 h) (hsel.nonneg h _))
    linarith
  refine le_trans ?_ (mul_hit_le_hit_add hP h4 M o)
  have h5 : Real.exp (-(ε / 2 * m n)) ≤ (1 / 2 : ℝ) ^ M := by
    rw [Real.exp_neg, one_div, inv_pow]
    exact inv_anti₀ (by positivity) (by simpa using h3)
  calc Real.exp (-(ε * m n)) = Real.exp (-(ε / 2 * m n)) * Real.exp (-(ε / 2 * m n)) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h5.trans (h1 o ho)) (Real.exp_pos _).le

/-- Neutral orbits converge to the master-free state. -/
private theorem lim_neutral {K₀ : ℕ} (hA_one : ∀ k, K₀ < k → A k = 1) (ha : 0 < a)
    {s : Fin (K + 2) → ℝ} (hs : s ∈ smp (Fin (K + 2)))
    (h0 : ∀ i : Fin (K + 2), (i : ℕ) ≤ K₀ → s i = 0) :
    ∃ x : Fin (K + 2) → ℝ, x (Fin.last (K + 1)) = 1 ∧
      Tendsto (fun n ↦ (gmap (wfin A K a) (bfin A K))^[n] s) atTop (𝓝 x) := by
  obtain ⟨S, -, hS, hS1⟩ := exists_limits (A := fun _ ↦ 1) (K := K) (fun _ ↦ one_pos)
    (fun _ _ ↦ rfl) ha
  obtain ⟨x, hx, hxl⟩ := hS s hs
  refine ⟨x, hS1 (fun h _ ↦ by simpa using ha.le) x hx, ?_⟩
  have h1 : ∀ n, (gmap (wfin A K a) (bfin A K))^[n] s =
      (gmap (wfin (fun _ ↦ 1) K a) (bfin (fun _ ↦ 1) K))^[n] s ∧
        ∀ i : Fin (K + 2), (i : ℕ) ≤ K₀ → (gmap (wfin A K a) (bfin A K))^[n] s i = 0 := by
    intro n
    induction n with
    | zero => exact ⟨rfl, h0⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih.1]
      set t := (gmap (wfin A K a) (bfin A K))^[n] s with ht
      have h2 : ∀ h : Fin (K + 2), t h = 0 ∨ A h = 1 := fun h ↦ by
        rcases Nat.lt_or_ge K₀ h with h' | h'
        · exact Or.inr (hA_one h h')
        · exact Or.inl (ih.2 h h')
      refine ⟨?_, fun i hi ↦ ?_⟩
      · funext i
        have h3 : fit (bfin A K) t = fit (bfin (fun _ ↦ 1) K) t := by
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          rcases h2 h with h' | h'
          · rw [h', zero_mul, zero_mul]
          · simp only [bfin, h']
        unfold gmap
        rw [h3]
        congr 1
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rcases h2 h with h' | h'
        · rw [h', zero_mul, zero_mul]
        · simp only [wfin, wmat, h']
      · unfold gmap
        rw [Finset.sum_eq_zero, zero_div]
        intro h _
        rcases Nat.lt_or_ge K₀ h with h' | h'
        · rw [wfin_eq, wtri_lt _ _ (by omega), mul_zero]
        · rw [ih.2 h h', zero_mul]
  exact hxl.congr fun n ↦ (h1 n).1.symm

end Below

/-! ### Reaching the fixed point and leaving it -/

section Above

variable {κ : ℕ} {A : ℕ → ℝ} {K : ℕ} {a α : ℝ} {ℓ m : ℕ → ℕ} {q : ℕ → ℝ}

/-- From every population with an individual in the classes `0, …, K`, a neighbourhood of the
fixed point is reached with a probability that is not exponentially small. -/
private theorem Reg.reach (R : Reg κ A K a α ℓ m q) {ρ : Fin (K + 2) → ℝ}
    (hconv : ∀ s ∈ smp (Fin (K + 2)), 0 < s 0 →
      Tendsto (fun n ↦ (gmap (wfin A K a) (bfin A K))^[n] s) atTop (𝓝 ρ))
    {U : Set (Fin (K + 2) → ℝ)} (hU : IsOpen U) (hρU : ρ ∈ U) {D : ℝ} (hD : 0 < D) :
    ∃ M : ℕ, ∀ᶠ n in atTop, ∀ o : Occupancy (ℓ n) (m n), o ∉ Zs K → Real.exp (-(D * m n)) ≤
      hit (occupancyTransition A κ (ℓ n) (m n) (q n)) {o | frq K o ∈ U} (1 + (m n + M)) o := by
  have hD3 : 0 < D / 3 := by positivity
  obtain ⟨δ, hδ, -, hgr⟩ := R.growth hD3
  set C : Set (Fin (K + 2) → ℝ) := smp (Fin (K + 2)) ∩ {s | δ ≤ s 0} with hC
  have hCc : IsCompact C := isCompact_smp.inter_right
    (isClosed_le continuous_const (continuous_apply _))
  obtain ⟨M, hM⟩ := R.flow hCc Set.inter_subset_left hU fun s hs ↦
    ((hconv s hs.1 (hδ.trans_le hs.2)).eventually (hU.mem_nhds hρU)).exists
  refine ⟨M, ?_⟩
  filter_upwards [hgr, R.creation hD3, hM, R.eventually_poly (2 ^ M) 0 hD3] with n h1 h2 h3 h4 o ho
  have hm : m n ≠ 0 := by have := R.m_one n; omega
  have hm' : (0 : ℝ) < m n := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hP := isStoch_transition (A := A) (ℓ := ℓ n) R.two_le R.pos (R.hq n) hm
  have h5 : Real.exp (-(D / 3 * m n)) ≤ (1 / 2 : ℝ) ^ M := by
    rw [Real.exp_neg, one_div, inv_pow]
    exact inv_anti₀ (by positivity) (by simpa using h4)
  have h6 : ∀ o ∈ {o : Occupancy (ℓ n) (m n) | δ * m n ≤ o.1 0}, (1 / 2 : ℝ) ^ M ≤
      hit (occupancyTransition A κ (ℓ n) (m n) (q n)) {o | frq K o ∈ U} M o := by
    intro o ho
    refine h3 o ⟨frq_mem K hm o, ?_⟩
    have h7 : frq K o 0 = (o.1 0 : ℝ) / m n := by
      unfold frq
      congr 1
      have h8 : ∀ b : Fin (ℓ n + 1), cl K b = 0 ↔ b = 0 := fun b ↦ by
        rw [Fin.ext_iff, Fin.ext_iff]
        simp only [cl, Fin.val_zero]
        omega
      simp [h8]
    rw [Set.mem_ofPred_eq, h7, le_div_iff₀ hm']
    exact ho
  have h7 : ∀ o ∈ {o : Occupancy (ℓ n) (m n) | o.1 0 ≠ 0},
      (1 / 2 : ℝ) ^ M * Real.exp (-(D / 3 * m n)) ≤
        hit (occupancyTransition A κ (ℓ n) (m n) (q n)) {o | frq K o ∈ U} (m n + M) o :=
    fun o ho ↦ (mul_le_mul_of_nonneg_left (h1 o ho) (by positivity)).trans
      (mul_hit_le_hit_add hP h6 _ o)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (h2 o ho) (by positivity)).trans
    (mul_hit_le_hit_add hP h7 1 o))
  calc Real.exp (-(D * m n)) = Real.exp (-(D / 3 * m n)) * Real.exp (-(D / 3 * m n)) *
        Real.exp (-(D / 3 * m n)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ _ := by gcongr

private theorem Reg.eventually_steps (R : Reg κ A K a α ℓ m q) (M : ℕ) :
    ∃ J : ℕ, ∀ᶠ n in atTop, 1 + (m n + M) ≤ J * ℓ n := by
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * α)
  refine ⟨N + 1, ?_⟩
  filter_upwards [R.basic, R.hℓ.eventually_ge_atTop (1 + M)] with n h1 h2
  obtain ⟨-, -, -, hb, -⟩ := h1
  have h3 : m n ≤ N * ℓ n := by
    have : (m n : ℝ) ≤ N * ℓ n := hb.trans (mul_le_mul_of_nonneg_right hN (Nat.cast_nonneg _))
    exact_mod_cast this
  rw [add_mul, one_mul]
  omega

/-- The classes `0, …, K` empty at an exponential rate as close as wanted to the
quasipotential. -/
private theorem Reg.reach_empty (R : Reg κ A K a α ℓ m q) {ρ : Fin (K + 2) → ℝ}
    (H : Hyp (wfin A K a) (bfin A K) ρ)
    (hconv : ∀ s ∈ smp (Fin (K + 2)), 0 < s 0 →
      Tendsto (fun n ↦ (gmap (wfin A K a) (bfin A K))^[n] s) atTop (𝓝 ρ)) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : quasipotential A K a (fun i : Fin (K + 1) ↦ ρ i.castSucc) 0 < (c : EReal)) :
    ∃ J : ℕ, ∀ᶠ n in atTop, ∀ o : Occupancy (ℓ n) (m n), Real.exp (-(c * m n)) ≤
      hit (occupancyTransition A κ (ℓ n) (m n) (q n)) (Zs K) (J * ℓ n) o := by
  obtain ⟨c', hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.mp hc
  have hcc : c' < c := by exact_mod_cast hc2
  obtain ⟨x, hx, hR, hxc⟩ := exists_rch_of_quasipotential_lt R.pos R.one R.ha H.mem hc1
  have hD : 0 < (c - c') / 2 := by linarith
  have hyx : Real.exp (-c') < x := by
    rw [← Real.lt_log_iff_exp_lt hx]
    linarith
  obtain ⟨L, r, hr, hdesc⟩ := R.descent H hR _ (Real.exp_pos _) hyx 1 one_pos
  set U : Set (Fin (K + 2) → ℝ) := {s | ∀ i, |s i - ρ i| < r} with hU
  have hUo : IsOpen U := by
    rw [hU, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt (by fun_prop) continuous_const
  obtain ⟨M, hM⟩ := R.reach hconv hUo (by simp [hU, hr]) hD
  obtain ⟨J, hJ⟩ := R.eventually_steps (M + L)
  refine ⟨J, ?_⟩
  filter_upwards [hdesc, hM, hJ, R.eventually_poly 1 ((K + 2) * L) hD] with n h1 h2 h3 h4 o
  have hm : m n ≠ 0 := by have := R.m_one n; omega
  have hP := isStoch_transition (A := A) (ℓ := ℓ n) R.two_le R.pos (R.hq n) hm
  by_cases ho : o ∈ Zs K
  · rw [hit_of_mem ho]
    exact Real.exp_le_one_iff.mpr (by have := mul_nonneg hc0 (Nat.cast_nonneg (α := ℝ) (m n))
                                      linarith)
  have h5 : ∀ o ∈ {o : Occupancy (ℓ n) (m n) | frq K o ∈ U},
      Real.exp (-((c' + (c - c') / 2) * m n)) ≤
        hit (occupancyTransition A κ (ℓ n) (m n) (q n)) (Zs K) L o := by
    intro o ho
    refine le_trans ?_ ((h1 o fun i ↦ (ho i).le).trans (hit_mono_set hP (fun o' ho' ↦ ?_) L o))
    · rw [← pow_mul, le_div_iff₀ (by positivity), ← Real.exp_nat_mul]
      rw [one_mul] at h4
      refine (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le).trans (le_of_eq ?_)
      rw [← Real.exp_add]
      congr 1
      ring
    · rw [mem_Zs_iff hm]
      intro i hi
      refine ho'.2 i ?_
      have h6 := emp_castSucc (K := K) ⟨i, by omega⟩
      exact h6
  refine le_trans ?_ (((mul_le_mul_of_nonneg_left (h2 o ho) (Real.exp_pos _).le).trans
    (mul_hit_le_hit_add hP h5 _ o)).trans (hit_mono hP _ (by omega) o))
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr (le_of_eq ?_)
  ring

/-- Above the critical curve the states without individuals in the classes `0, …, K` carry
almost no invariant mass. -/
private theorem Reg.above_mass (R : Reg κ A K a α ℓ m q) {ρ : Fin (K + 2) → ℝ}
    (H : Hyp (wfin A K a) (bfin A K) ρ)
    (hconv : ∀ s ∈ smp (Fin (K + 2)), 0 < s 0 →
      Tendsto (fun n ↦ (gmap (wfin A K a) (bfin A K))^[n] s) atTop (𝓝 ρ))
    {w : ∀ n, Occupancy (ℓ n) (m n) → ℝ}
    (hw : ∀ n, IsInv (occupancyTransition A κ (ℓ n) (m n) (q n)) (w n)) {v : ℝ}
    (hv : Real.log κ < v * α) (hvV : v < pot (wfin A K a) (bfin A K) ρ (emp K)) :
    Tendsto (fun n ↦ ∑ o, w n o * ind (Zs K) o) atTop (𝓝 0) := by
  have hα := R.hα
  have hsel := H.sel
  have hlogκ : 0 < Real.log κ := Real.log_pos (by exact_mod_cast R.two_le)
  have hv0 : 0 < v := pos_of_mul_pos_left (hlogκ.trans hv) hα.le
  obtain ⟨S, hSf, hS, -⟩ := exists_limits (K := K) R.pos R.one R.ha
  obtain ⟨Θ, η, hη, δ, hδ, r, hr, hΘ1, hΘ2, hΘ3⟩ := H.exists_potential hSf hS (sub_pos.mpr hvV)
  have hemp : emp K ∈ smp (Fin (K + 2)) := lift_mem zero_mem
  have hΘe : v ≤ Θ (emp K) := by linarith [(hΘ1 _ hemp).2]
  set γ := v * α - Real.log κ with hγ
  have hγ0 : 0 < γ := by linarith
  set D := min (η / 2) (γ / (4 * α)) with hDdef
  have hD : 0 < D := lt_min (by positivity) (by positivity)
  have hDα : D * α ≤ γ / 4 := by
    calc D * α ≤ γ / (4 * α) * α := mul_le_mul_of_nonneg_right (min_le_right _ _) hα.le
      _ = γ / 4 := by field_simp
  set U : Set (Fin (K + 2) → ℝ) := {s | ∀ i, |s i - ρ i| < r} with hU
  have hUo : IsOpen U := by
    rw [hU, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt (by fun_prop) continuous_const
  obtain ⟨M, hM⟩ := R.reach hconv hUo (by simp [hU, hr]) hD
  obtain ⟨T, hT⟩ := R.discovery (by positivity : 0 < γ / 4)
  obtain ⟨J, hJ⟩ := R.eventually_steps M
  have hrate := R.eventually_rate (b := -(Real.log κ + γ / 4 + γ / 4)) (c := -(v - D))
    (by nlinarith)
  have hlim := tendsto_poly_exp R.hℓ 2 0 (by positivity : 0 < γ / 4)
  refine squeeze_zero' (Eventually.of_forall fun n ↦ Finset.sum_nonneg fun o _ ↦
    mul_nonneg ((hw n).nonneg o) (ind_nonneg _ _)) ?_ hlim
  -- the total number of steps, and the exponentially small increment
  have hvm : ∀ᶠ n in atTop, Real.log 4 / v < m n :=
    (tendsto_natCast_atTop_atTop.comp R.hm).eventually_gt_atTop _
  filter_upwards [hM, hT, hJ, hrate, R.eventually_close hδ, R.basic, hvm,
    R.eventually_poly (4 * ((T + J) * (2 / α))) (K + 3) (half_pos hη)]
    with n h1 h2 h3 h4 h5 hb h6 h7
  obtain ⟨-, -, -, -, hb⟩ := hb
  have hm : m n ≠ 0 := by have := R.m_one n; omega
  have hm' : (0 : ℝ) < m n := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hP := isStoch_transition (A := A) (ℓ := ℓ n) R.two_le R.pos (R.hq n) hm
  set F : Occupancy (ℓ n) (m n) → ℝ := fun o ↦ Real.exp (m n * min (Θ (frq K o)) v) with hF
  set e : ℝ := ((m n : ℝ) + 1) ^ (K + 2) * Real.exp (-(η * m n)) with he
  have he0 : 0 ≤ e := by positivity
  have hstep : ∀ o : Occupancy (ℓ n) (m n),
      act (occupancyTransition A κ (ℓ n) (m n) (q n)) (fun o' ↦ max (F o' - F o) 0) o ≤
        e * F o := by
    intro o
    have hs := frq_mem K hm o
    refine (act_frq_le R.two_le R.pos (R.hq n) hm o
      (g := fun t ↦ max (Real.exp (m n * min (Θ t) v) - F o) 0)
      (c := F o * Real.exp (-(η * m n))) (fun t ht ↦ ?_) (fun t _ ↦ le_max_right _ _)
      (by positivity)).trans (le_of_eq (by rw [he]; ring))
    have hp := lumpLaw_mem (K := K) R.two_le R.pos (R.hq n) hm o
    set W := wt (lumpLaw K (offspringClassProb A κ (ℓ n) (q n) o.1)) t with hW
    rcases (wt_nonneg hp.1 ht.1).eq_or_lt with h0 | h0
    · rw [hW, ← h0, zero_pow hm, zero_mul]
      positivity
    have h8 := hΘ3 _ hs _ hp t ht (h5 o) h0
    rcases le_total (min (Θ t) v) (min (Θ (frq K o)) v) with h9 | h9
    · rw [max_eq_right, mul_zero]
      · positivity
      · rw [sub_nonpos]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h9 hm'.le)
    · have h10 : min (Θ t) v ≤ min (Θ (frq K o)) v + (-Real.log W - η) ∨
          min (Θ t) v = min (Θ (frq K o)) v := by
        rcases le_max_iff.mp h8 with h | h
        · exact Or.inr (le_antisymm (min_le_min_right _ h) h9)
        · rcases le_total 0 (-Real.log W - η) with h' | h'
          · left
            rcases le_total (Θ (frq K o)) v with h'' | h''
            · rw [min_eq_left h'']
              exact (min_le_left _ _).trans (by linarith)
            · rw [min_eq_right h'']
              exact (min_le_right _ _).trans (by linarith)
          · exact Or.inr (le_antisymm (min_le_min_right _ (by linarith)) h9)
      rcases h10 with h10 | h10
      · have h11 : Real.exp (m n * min (Θ t) v) ≤
            F o * (Real.exp (-(m n * Real.log W)) * Real.exp (-(η * m n))) := by
          rw [hF, ← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have := mul_le_mul_of_nonneg_left h10 hm'.le
          linarith
        have h12 : W ^ m n * Real.exp (-(m n * Real.log W)) = 1 := by
          have h13 : W ^ m n = Real.exp (m n * Real.log W) := by
            rw [Real.exp_nat_mul, Real.exp_log h0]
          rw [h13, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have h13 : max (Real.exp (m n * min (Θ t) v) - F o) 0 ≤ Real.exp (m n * min (Θ t) v) :=
          max_le (by linarith [Real.exp_pos (m n * min (Θ (frq K o)) v)]) (Real.exp_pos _).le
        calc W ^ m n * max (Real.exp (m n * min (Θ t) v) - F o) 0
            ≤ W ^ m n * (F o * (Real.exp (-(m n * Real.log W)) * Real.exp (-(η * m n)))) :=
              mul_le_mul_of_nonneg_left (h13.trans h11) (pow_nonneg h0.le _)
          _ = W ^ m n * Real.exp (-(m n * Real.log W)) * (F o * Real.exp (-(η * m n))) := by ring
          _ = _ := by rw [h12, one_mul]
      · rw [h10, sub_self, max_self, mul_zero]
        positivity
  -- the number of steps times the increment
  set N : ℕ := T * ℓ n + (1 + (m n + M)) with hN
  have hNe : 4 * (N * e) ≤ Real.exp (-(D * m n)) := by
    have e1 : (N : ℝ) ≤ (T + J) * (2 / α) * ((m n : ℝ) + 1) := by
      have e2 : (N : ℝ) ≤ (T + J) * ℓ n := by
        have : N ≤ (T + J) * ℓ n := by rw [hN, add_mul]; omega
        exact_mod_cast this
      have e3 : (ℓ n : ℝ) ≤ 2 / α * ((m n : ℝ) + 1) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hα]
        linarith
      calc (N : ℝ) ≤ (T + J) * ℓ n := e2
        _ ≤ (T + J) * (2 / α * ((m n : ℝ) + 1)) := mul_le_mul_of_nonneg_left e3 (by positivity)
        _ = _ := by ring
    calc 4 * (N * e) ≤ 4 * ((T + J) * (2 / α) * ((m n : ℝ) + 1) * e) := by gcongr
      _ = 4 * ((T + J) * (2 / α)) * ((m n : ℝ) + 1) ^ (K + 3) * Real.exp (-(η * m n)) := by
          rw [he]; ring
      _ ≤ Real.exp (η / 2 * m n) * Real.exp (-(η * m n)) := by gcongr
      _ = Real.exp (-(η / 2 * m n)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _)
          hm'.le))
  have hD1 : Real.exp (-(D * m n)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have := mul_pos hD hm'
    linarith)
  have hpw : (1 + e) ^ N ≤ 1 + 2 * (N * e) := by
    have hNe0 : 0 ≤ N * e := by positivity
    have e1 : (1 + e) ^ N ≤ Real.exp (N * e) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp e]) _
    have e2 := (abs_le.mp (Real.abs_exp_sub_one_le (x := N * e)
      (by rw [abs_of_nonneg hNe0]; linarith))).2
    rw [abs_of_nonneg hNe0] at e2
    linarith
  have hreach : ∀ o : Occupancy (ℓ n) (m n), o ∉ Zs K → Real.exp (-(D * m n)) ≤
      hit (occupancyTransition A κ (ℓ n) (m n) (q n)) {o | frq K o ∈ U} (1 + (m n + M)) o := h1
  have hv4 : 4 < Real.exp (m n * v) := by
    rw [← Real.log_lt_iff_lt_exp (by norm_num)]
    rwa [div_lt_iff₀ hv0] at h6
  have key := (hw n).mass_top_le hP (F := F) (R := Real.exp (m n * v)) (ε := e)
    (q₁ := Real.exp (-(D * m n)))
    (q₂ := Real.exp (-(D * m n)) * Real.exp (-((Real.log κ + γ / 4) * ℓ n)))
    (N := {o | v ≤ Θ (frq K o)}) (B := {o | frq K o ∈ U}) (J := N)
    (fun o ↦ Real.one_le_exp (mul_nonneg hm'.le (le_min (hΘ1 _ (frq_mem K hm o)).1 hv0.le)))
    (fun o ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_right _ _) hm'.le))
    (fun o ho ↦ by rw [hF]; simp only; rw [min_eq_right ho])
    (fun o ho ↦ by
      rw [hF]
      simp only
      rw [hΘ2 _ (frq_mem K hm o) fun i ↦ (ho i).le, min_eq_left hv0.le, mul_zero, Real.exp_zero])
    he0 hstep (by linarith) (by linarith)
    (fun o ho ↦ (hreach o fun h ↦ ho (by
      rw [Set.mem_ofPred_eq, frq_eq_emp hm h]
      exact hΘe)).trans (hit_mono hP _ (by omega) o))
    (fun o _ ↦ by
      by_cases ho : o ∈ Zs K
      · exact (mul_le_mul_of_nonneg_left (h2 o) (Real.exp_pos _).le).trans
          (mul_hit_le_hit_add hP (fun o ho ↦ hreach o ho) _ o)
      · refine (mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.mpr ?_)).trans
          ((hreach o ho).trans (hit_mono hP _ (by omega) o))
        have := mul_nonneg (by positivity : 0 ≤ Real.log κ + γ / 4) (Nat.cast_nonneg (α := ℝ)
          (ℓ n))
        linarith)
    (by linarith) (by positivity)
  have hsub : ∑ o, w n o * ind (Zs K) o ≤ ∑ o, w n o * ind {o | v ≤ Θ (frq K o)} o := by
    refine Finset.sum_le_sum fun o _ ↦ mul_le_mul_of_nonneg_left ?_ ((hw n).nonneg o)
    by_cases ho : o ∈ Zs K
    · rw [ind_of_mem ho, ind_of_mem (by rw [Set.mem_ofPred_eq, frq_eq_emp hm ho]; exact hΘe)]
    · rw [ind_of_notMem ho]
      exact ind_nonneg _ _
  refine hsub.trans (key.trans ?_)
  rw [div_le_iff₀ (mul_pos (by linarith) (by positivity)), pow_zero, mul_one]
  have h8 : Real.exp (m n * v) / 2 ≤ Real.exp (m n * v) - 2 := by linarith
  have h9 : (1 : ℝ) ≤ Real.exp (-(γ / 4 * ℓ n)) * (Real.exp (m n * v) *
      (Real.exp (-(D * m n)) * Real.exp (-((Real.log κ + γ / 4) * ℓ n)))) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.one_le_exp ?_
    linarith
  calc (1 : ℝ) ≤ _ := h9
    _ = 2 * Real.exp (-(γ / 4 * ℓ n)) * (Real.exp (m n * v) / 2 *
        (Real.exp (-(D * m n)) * Real.exp (-((Real.log κ + γ / 4) * ℓ n)))) := by ring
    _ ≤ _ := by gcongr

/-- When the states without individuals in the classes `0, …, K₀` carry almost no mass, the
lumped frequencies concentrate at the fixed point. -/
private theorem Reg.above (R : Reg κ A K a α ℓ m q) {K₀ : ℕ} (hK : K₀ ≤ K)
    (hth : 1 < A 0 * Real.exp (-a)) {ρ : Fin (K + 2) → ℝ}
    (H : Hyp (wfin A K a) (bfin A K) ρ) (hfit : fit (bfin A K) ρ = A 0 * Real.exp (-a))
    (hconv : ∀ s ∈ smp (Fin (K + 2)), 0 < s 0 →
      Tendsto (fun n ↦ (gmap (wfin A K a) (bfin A K))^[n] s) atTop (𝓝 ρ))
    {w : ∀ n, Occupancy (ℓ n) (m n) → ℝ}
    (hw : ∀ n, IsInv (occupancyTransition A κ (ℓ n) (m n) (q n)) (w n))
    (h0 : Tendsto (fun n ↦ ∑ o, w n o * ind (Zs K₀) o) atTop (𝓝 0)) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n ↦ ∑ o, w n o *
      ind {o : Occupancy (ℓ n) (m n) | ∃ i, r < |frq K o i - ρ i|} o) atTop (𝓝 0) := by
  obtain ⟨ω, hω, hω1, hgap⟩ := exists_gap R.pos R.dom R.one hth H hfit
  obtain ⟨c, hc, hnear⟩ := gap_near H.mem (H.pos 0) hω hω1 hr
  obtain ⟨δ, hδ, htrap⟩ := hgap c hc
  set U : Set (Fin (K + 2) → ℝ) := {s | 0 < gap ρ ω c s} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const (continuous_gap ρ ω c)
  have hD : 0 < δ ^ 2 / 64 := by positivity
  obtain ⟨M, hM⟩ := R.reach hconv hUo (gap_self (H.pos 0) hc) hD
  have hlim : Tendsto (fun n ↦ 2 * ((M : ℝ) + 1) * ((m n : ℝ) + 1) ^ 1 *
      Real.exp (-(δ ^ 2 / 64 * m n)) + ∑ o, w n o * ind (Zs K₀) o) atTop (𝓝 0) := by
    simpa using (tendsto_poly_exp R.hm (2 * ((M : ℝ) + 1)) 1 hD).add h0
  refine squeeze_zero' (Eventually.of_forall fun n ↦ Finset.sum_nonneg fun o _ ↦
    mul_nonneg ((hw n).nonneg o) (ind_nonneg _ _)) ?_ hlim
  filter_upwards [hM, R.step_far hδ] with n h1 h2
  have hm : m n ≠ 0 := by have := R.m_one n; omega
  have hP := isStoch_transition (A := A) (ℓ := ℓ n) R.two_le R.pos (R.hq n) hm
  have key := (hw n).mass_le hP (f := ind {o | frq K o ∉ U})
    (ε := Real.exp (-(δ ^ 2 / 32 * m n))) (p := Real.exp (-(δ ^ 2 / 64 * m n)))
    (B := {o | frq K o ∈ U}) (W := {o | o ∉ Zs K ∧ frq K o ∉ U}) (J := 1 + (m n + M))
    (ind_le_one _) (Real.exp_pos _).le (fun o ↦ by
      by_cases ho : frq K o ∈ U
      · refine le_trans (act_mono hP (fun o' ↦ ?_) o)
          ((h2 o).trans (le_add_of_nonneg_left (ind_nonneg _ _)))
        by_cases ho' : frq K o' ∈ U
        · rw [ind_of_notMem (show o' ∉ {o | frq K o ∉ U} from fun h ↦ h ho')]
          exact ind_nonneg _ _
        · rw [ind_of_mem (show o' ∈ {o | frq K o ∉ U} from ho'), ind_of_mem]
          by_contra h
          simp only [Set.mem_ofPred_eq, not_exists, not_lt] at h
          exact ho' (htrap _ (frq_mem K hm o) (le_of_lt ho) _ (frq_mem K hm o') h)
      · rw [ind_of_mem (show o ∈ {o | frq K o ∉ U} from ho)]
        have h3 := (act_mono hP (ind_le_one {o | frq K o ∉ U}) o).trans_eq (act_const hP 1 o)
        linarith [Real.exp_pos (-(δ ^ 2 / 32 * m n))])
    (fun o ho ↦ by rw [ind_of_notMem (show o ∉ {o | frq K o ∉ U} from fun h ↦ h ho)]; norm_num)
    (fun o ho ↦ ind_of_mem ho.2) (Real.exp_pos _) fun o ho ↦ h1 o ho.1
  have h3 : ∑ o, w n o * ind {o : Occupancy (ℓ n) (m n) | ∃ i, r < |frq K o i - ρ i|} o ≤
      ∑ o, w n o * ind {o | o ∉ Zs K ∧ frq K o ∉ U} o + ∑ o, w n o * ind (Zs K₀) o := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun o _ ↦ ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ ((hw n).nonneg o)
    by_cases ho : o ∈ Zs K₀
    · rw [ind_of_mem ho]
      linarith [ind_le_one {o : Occupancy (ℓ n) (m n) | ∃ i, r < |frq K o i - ρ i|} o,
        ind_nonneg {o : Occupancy (ℓ n) (m n) | o ∉ Zs K ∧ frq K o ∉ U} o]
    · rw [ind_of_notMem ho, add_zero]
      by_cases ho' : frq K o ∈ U
      · rw [ind_of_notMem (B := {o : Occupancy (ℓ n) (m n) | ∃ i, r < |frq K o i - ρ i|})]
        · exact ind_nonneg _ _
        · rintro ⟨i, hi⟩
          exact absurd (hnear _ (frq_mem K hm o) (le_of_lt ho') i) (not_le.mpr hi)
      · rw [ind_of_mem (B := {o : Occupancy (ℓ n) (m n) | o ∉ Zs K ∧ frq K o ∉ U})
          ⟨fun h ↦ ho fun b hb ↦ h b (hb.trans hK), ho'⟩]
        exact ind_le_one _ _
  refine h3.trans (add_le_add_left (key.trans ?_) _)
  rw [div_le_iff₀ (Real.exp_pos _)]
  have h4 : ((1 + (m n + M) : ℕ) : ℝ) ≤ (M + 1) * ((m n : ℝ) + 1) := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) M, Nat.cast_nonneg (α := ℝ) (m n)]
  have h5 : Real.exp (-(δ ^ 2 / 32 * m n)) =
      Real.exp (-(δ ^ 2 / 64 * m n)) * Real.exp (-(δ ^ 2 / 64 * m n)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h5]
  calc 2 * ((1 + (m n + M) : ℕ) : ℝ) *
        (Real.exp (-(δ ^ 2 / 64 * m n)) * Real.exp (-(δ ^ 2 / 64 * m n)))
      ≤ 2 * ((M + 1) * ((m n : ℝ) + 1)) *
        (Real.exp (-(δ ^ 2 / 64 * m n)) * Real.exp (-(δ ^ 2 / 64 * m n))) := by gcongr
    _ = _ := by ring

end Above

/-! ### The critical curve -/

/-- **Critical curve for the Wright–Fisher quasispecies on class-dependent landscapes**
(Dalmau 2021; Theorem 3.1 and Corollary 3.2 of arXiv:1712.00279). Let the fitness `A` be
positive, maximal exactly at the master class (`A k < A 0` for `k ≥ 1`), with `A K ≠ 1` and
`A k = 1` for `k > K`. Along any sequence of parameters `(ℓ, m, q)` with `0 < q < 1`, `ℓ → ∞`,
`m → ∞`, `q → 0`, `ℓ q → a ∈ (0, ∞)` and `m / ℓ → α ∈ (0, ∞)`, and any invariant probability
measures `μ` of the occupancy processes, for every `k`:
* if `α ψ(a) < log κ`, then `ν_k → δ_0` weakly, the stationary mean proportion
  `E_μ[O(k)/m]` tends to `0` and the stationary variance `Var_μ(O(k)/m)` tends to `0`;
* if `α ψ(a) > log κ`, then `ν_k → δ_{(ρ⁰_0, …, ρ⁰_k)}` weakly, `E_μ[O(k)/m] → ρ⁰_k` and
  `Var_μ(O(k)/m) → 0`.

Here `ψ = criticalExponent`, which vanishes off the error threshold `A 0 * exp (-a) > 1`
(`MathlibExt.Biology.Dynamics.Quasispecies.masterEquilibrium_pos_iff`). The stationary moments
are taken under `μ`; for the irreducible, aperiodic finite occupancy chain they are the
long-time limits `lim_n E[O_n(k)/m]` and `lim_n Var(O_n(k)/m)` of the page. The limiting map
includes the Poisson factor `e^{-a}` as in the published version (eq. (2.8)). Positivity of `A`
and `0 < q < 1` are the source's standing assumptions; the occupancy chain is then irreducible,
so its invariant measure is unique. -/
public theorem tendsto_classProportionLaw_critical_curve
    (κ : ℕ) (hκ : 2 ≤ κ) (A : ℕ → ℝ) (K : ℕ)
    (hA_pos : ∀ k, 0 < A k) (hA_max : ∀ k, 1 ≤ k → A k < A 0)
    (hAK : A K ≠ 1) (hA_one : ∀ k, K < k → A k = 1)
    (a α : ℝ) (ha : 0 < a) (hα : 0 < α)
    (ℓ m : ℕ → ℕ) (q : ℕ → ℝ) (hℓ1 : ∀ n, 1 ≤ ℓ n) (hm1 : ∀ n, 1 ≤ m n)
    (hq : ∀ n, 0 < q n ∧ q n < 1)
    (hℓ : Tendsto ℓ atTop atTop) (hm : Tendsto m atTop atTop)
    (hq0 : Tendsto q atTop (𝓝 0))
    (hℓq : Tendsto (fun n ↦ (ℓ n : ℝ) * q n) atTop (𝓝 a))
    (hmℓ : Tendsto (fun n ↦ (m n : ℝ) / ℓ n) atTop (𝓝 α))
    (μ : ∀ n, ProbabilityMeasure (Occupancy (ℓ n) (m n)))
    (hμ : ∀ n, IsInvariantOccupancyLaw A κ (ℓ n) (m n) (q n) (μ n)) :
    ((α : EReal) * criticalExponent A K a < (Real.log κ : EReal) →
      ∀ k : ℕ,
        Tendsto (fun n ↦ classProportionLaw (μ n) k) atTop (𝓝 (diracProba 0)) ∧
        Tendsto (fun n ↦ stationaryMeanProportion (μ n) k) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ stationaryVarianceProportion (μ n) k) atTop (𝓝 0)) ∧
    ((Real.log κ : EReal) < (α : EReal) * criticalExponent A K a →
      ∀ k : ℕ,
        Tendsto (fun n ↦ classProportionLaw (μ n) k) atTop
          (𝓝 (diracProba fun i : Fin (k + 1) ↦ mainFixedPoint A K a i)) ∧
        Tendsto (fun n ↦ stationaryMeanProportion (μ n) k) atTop
          (𝓝 (mainFixedPoint A K a k)) ∧
        Tendsto (fun n ↦ stationaryVarianceProportion (μ n) k) atTop (𝓝 0)) := by
  -- `hAK` makes `K` the last class whose fitness differs from `1`; the proof does not need it
  have _ := hAK
  have hlogκ : 0 < Real.log κ := Real.log_pos (by exact_mod_cast hκ)
  have hquot : 0 < Real.log κ / α := div_pos hlogκ hα
  have hαE : (0 : EReal) < (α : EReal) := by exact_mod_cast hα
  have hA1 : 1 < A 0 := by
    have h1 := hA_max (K + 1) (by omega)
    rwa [hA_one (K + 1) (by omega)] at h1
  have R : ∀ K', K ≤ K' → Reg κ A K' a α ℓ m q := fun K' h ↦
    ⟨hκ, hA_pos, hA_max, fun k hk ↦ hA_one k (by omega), ha, hα, hm1, hq, hℓ, hm, hq0, hℓq, hmℓ⟩
  have hm0 : ∀ n, m n ≠ 0 := fun n ↦ by have := hm1 n; omega
  have hw : ∀ n, IsInv (occupancyTransition A κ (ℓ n) (m n) (q n)) (wgt (μ n)) := fun n ↦
    isInv_wgt hκ hA_pos (hq n) (hm0 n) (hμ n)
  have hthr := MathlibExt.Biology.Dynamics.Quasispecies.masterEquilibrium_pos_iff hA1
    (Real.exp (-a))
  refine ⟨fun hψ k ↦ ?_, fun hψ k ↦ ?_⟩
  · have hK' : K ≤ max k K := le_max_right _ _
    have R' := R _ hK'
    have hmass : Tendsto (fun n ↦ ∑ o, wgt (μ n) o * ind (Zs (max k K))ᶜ o) atTop (𝓝 0) := by
      by_cases hth : 1 < A 0 * Real.exp (-a)
      · obtain ⟨ρ, H, hfit, hconv⟩ := exists_rho hA_pos hA_max hA_one ha hth
        have he : (fun i : Fin (K + 1) ↦ mainFixedPoint A K a i) = fun i ↦ ρ i.castSucc :=
          funext fun i ↦ mainFixedPoint_eq le_rfl hA_max hA_one hth H hfit i.castSucc
            (by simp only [Fin.val_castSucc]; omega)
        rw [criticalExponent, ite_eq_left (hthr.mpr hth), he, mul_comm] at hψ
        have h1 : quasipotential A K a (fun i ↦ ρ i.castSucc) 0 <
            ((Real.log κ / α : ℝ) : EReal) := by
          rwa [EReal.coe_div, EReal.lt_div_iff hαE (EReal.coe_ne_top _)]
        obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.mp
          (max_lt h1 (by exact_mod_cast hquot : (0 : EReal) < ((Real.log κ / α : ℝ) : EReal)))
        have hc0 : 0 ≤ c := by exact_mod_cast ((le_max_right _ _).trans_lt hc1).le
        have hc3 : c < Real.log κ / α := by exact_mod_cast hc2
        obtain ⟨J, hJ⟩ := (R K le_rfl).reach_empty H hconv hc0 ((le_max_left _ _).trans_lt hc1)
        have hε : 0 < (Real.log κ / α - c) / 2 := by linarith
        obtain ⟨M, hM⟩ := R'.sweep (C := smp (Fin (max k K + 2)) ∩
            {s | ∀ i : Fin (max k K + 2), (i : ℕ) ≤ K → s i = 0})
          (isCompact_smp.inter_right (by
            simp only [Set.ofPred_forall]
            exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
              isClosed_eq (continuous_apply i) continuous_const))
          Set.inter_subset_left (fun s hs ↦ lim_neutral hA_one ha hs.1 hs.2) hε
        refine R'.below hw (c := (Real.log κ / α - c) / 2 + c) (J := J + M) ?_ ?_
        · rw [← lt_div_iff₀ hα]
          linarith
        · filter_upwards [hJ, hM, Eventually.of_forall hℓ1] with n h2 h3 h4 o
          have hP := isStoch_transition (A := A) (ℓ := ℓ n) hκ hA_pos (hq n) (hm0 n)
          have h5 : ∀ o ∈ (Zs K : Set (Occupancy (ℓ n) (m n))),
              Real.exp (-((Real.log κ / α - c) / 2 * m n)) ≤
                hit (occupancyTransition A κ (ℓ n) (m n) (q n)) (Zs (max k K)) M o := by
            intro o ho
            refine h3 o ⟨frq_mem _ (hm0 n) o, fun i hi ↦ ?_⟩
            unfold frq
            rw [Finset.sum_eq_zero, zero_div]
            intro b _
            split_ifs with hb
            · have h6 := congrArg Fin.val hb
              simp only [cl] at h6
              rw [ho b (by omega), Nat.cast_zero]
            · rfl
          refine le_trans (le_of_eq ?_) (((mul_le_mul_of_nonneg_left (h2 o)
            (Real.exp_pos _).le).trans (mul_hit_le_hit_add hP h5 _ o)).trans
              (hit_mono hP _ (by nlinarith) o))
          rw [← Real.exp_add]
          congr 1
          ring
      · obtain ⟨S, -, hS, hS1⟩ := exists_limits (K := max k K) hA_pos
          (fun k' hk' ↦ hA_one k' (by omega)) ha
        have h1 : ∀ h ≤ max k K, A h * Real.exp (-a) ≤ 1 := by
          intro h _
          refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) (not_lt.mp hth)
          rcases Nat.eq_zero_or_pos h with rfl | h0
          · exact le_rfl
          · exact (hA_max h h0).le
        obtain ⟨M, hM⟩ := R'.sweep isCompact_smp subset_rfl (fun s hs ↦ by
          obtain ⟨x, hx, hxl⟩ := hS s hs
          exact ⟨x, hS1 h1 x hx, hxl⟩) (half_pos hquot)
        refine R'.below hw (c := Real.log κ / α / 2) (J := M) ?_ ?_
        · rw [← lt_div_iff₀ hα]
          linarith
        · filter_upwards [hM, Eventually.of_forall hℓ1] with n h2 h3 o
          have hP := isStoch_transition (A := A) (ℓ := ℓ n) hκ hA_pos (hq n) (hm0 n)
          exact (h2 o (frq_mem _ (hm0 n) o)).trans (hit_mono hP _ (Nat.le_mul_of_pos_right _ h3) o)
    refine limits_of_mass hm0 μ (le_max_left k K) (x := emp (max k K)) (lift_mem zero_mem)
      (fun r hr ↦ ?_) (y := 0) fun i ↦ (emp_castSucc (K := max k K) ⟨i, by omega⟩).symm
    refine squeeze_zero (fun n ↦ Finset.sum_nonneg fun o _ ↦
      mul_nonneg ((hw n).nonneg o) (ind_nonneg _ _)) (fun n ↦ ?_) hmass
    refine Finset.sum_le_sum fun o _ ↦ mul_le_mul_of_nonneg_left ?_ ((hw n).nonneg o)
    by_cases ho : o ∈ Zs (max k K)
    · rw [ind_of_notMem]
      · exact ind_nonneg _ _
      · rintro ⟨i, hi⟩
        rw [frq_eq_emp (hm0 n) ho, sub_self, abs_zero] at hi
        linarith
    · rw [ind_of_mem (show o ∈ (Zs (max k K))ᶜ from ho)]
      exact ind_le_one _ _
  · have hK' : K ≤ max k K := le_max_right _ _
    have hth : 1 < A 0 * Real.exp (-a) := by
      by_contra hth
      rw [criticalExponent, ite_eq_right fun h ↦ hth (hthr.mp h), mul_zero] at hψ
      exact absurd hlogκ (not_lt.mpr (by exact_mod_cast hψ.le))
    obtain ⟨ρ, H, hfit, hconv⟩ := exists_rho hA_pos hA_max hA_one ha hth
    have he : (fun i : Fin (K + 1) ↦ mainFixedPoint A K a i) = fun i ↦ ρ i.castSucc :=
      funext fun i ↦ mainFixedPoint_eq le_rfl hA_max hA_one hth H hfit i.castSucc
        (by simp only [Fin.val_castSucc]; omega)
    rw [criticalExponent, ite_eq_left (hthr.mpr hth), he, mul_comm] at hψ
    have h1 : Real.log κ / α < pot (wfin A K a) (bfin A K) ρ (emp K) := by
      have h2 : ((Real.log κ / α : ℝ) : EReal) <
          quasipotential A K a (fun i ↦ ρ i.castSucc) 0 := by
        rwa [EReal.coe_div, EReal.div_lt_iff hαE (EReal.coe_ne_top _)]
      exact_mod_cast h2.trans_le (quasipotential_le_pot hA_pos hA_one ha H)
    obtain ⟨v, hv1, hv2⟩ := exists_between h1
    have hmass := (R K le_rfl).above_mass H hconv hw ((div_lt_iff₀ hα).mp hv1) hv2
    obtain ⟨ρ', H', hfit', hconv'⟩ := exists_rho (K := max k K) hA_pos hA_max
      (fun k' hk' ↦ hA_one k' (by omega)) ha hth
    exact limits_of_mass hm0 μ (le_max_left k K) H'.mem
      (fun r hr ↦ (R _ hK').above hK' hth H' hfit' hconv' hw hmass hr)
      (y := fun i : Fin (k + 1) ↦ mainFixedPoint A K a i) fun i ↦
        mainFixedPoint_eq hK' hA_max hA_one hth H' hfit' ⟨i, by omega⟩ (by
          have := i.2
          exact (Nat.lt_succ_iff.mp this).trans (le_max_left k K))

end WantedExt.Biology.WrightFisherClassDependent
