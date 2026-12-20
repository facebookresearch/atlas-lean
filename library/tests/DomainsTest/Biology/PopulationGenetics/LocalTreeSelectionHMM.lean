/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.LocalTreeSelectionHMM
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-!
# Tests for the structured-coalescent HMM for a local tree under selection

* `lineageProb` is evaluated from its definition, as a function of the coalescent time `τ`, for
  `a → b` = `2 → 1`, `2 → 2`, `3 → 1`, `3 → 2`, `3 → 3`, `4 → 3`, `4 → 2`, `5 → 4` and
  `4 → 1`, and `lineageProb 2 3 τ = 0`.
* `classSize` and `coalescentTime` are evaluated at `N = 5`, `x = 2/5` and at `Δt = 3`, `z = 6`.
* The lineage data `D` has epoch boundaries `0, 3, 7, 12` and population sizes `5, 6, 8` on the
  first three epochs. Over epoch `0` the derived class goes from `2` lineages to `1`; the
  ancestral class has `3` lineages at every boundary; the mixed class has `5` lineages at `t₀`,
  `4` at `t₁` and `1` from `t₂` on. Its class factors are evaluated at the frequency `3/5`, the
  derived one also at `0`, and the mixed ones at every frequency.
* `mutationEpoch` is evaluated on three trajectories over three epochs: one positive beyond the
  last epoch, one with a negative frequency, and one positive in all three epochs.
* `treeLikelihood D 2` is evaluated with `i^* = 1` and with `i^* = 0`, and `treeLikelihood D 1`
  with `X = 0`.
* The frequency states are `0` (frequency `0`) and `1` (frequency `3/5`). Both trajectory
  chains start with the law `(1/4, 3/4)` and change their transition weights after epoch `0`:
  `chain` moves from state `0` to state `1` with weight `5/7` at epoch `0`, and `absorbing`
  never does. `AbsenceAbsorbing` holds for `absorbing` and fails for `chain`, for a chain with a
  negative weight on that move, for two chains that make that move only at epoch `0` or only
  from epoch `1` on, and for `chain` with the frequency of state `0` set to `-1/5`.
* For `chain`: frequency paths, trajectory probabilities over two and three epochs, the step
  weights of epoch `0`, the messages `b₁`, `f₁`, `f₀` over two epochs and `f₁` over three
  epochs, and, by brute force over the four trajectories of two epochs, the likelihood and the
  posterior of state `1` in epochs `0` and `1`.
* The theorems on the likelihood and the posterior are applied to `absorbing`, and
  `lineageProb_eq_exp_blockCountingGenerator` to `3 → 2` on `{0, …, 3}`.
-/

@[expose] public section

namespace DomainsTest.Biology.PopulationGenetics.LocalTreeSelectionHMM

open Domains.Biology.PopulationGenetics.LocalTreeSelectionHMM
open MathlibExt.Probability.InhomogeneousPathSums

/-! ## Tavaré's factor -/

/-- Two lineages to one: `1 - e^{-τ}`. -/
theorem lineageProb_two_one (τ : ℝ) : lineageProb 2 1 τ = 1 - Real.exp (-τ) := by
  rw [lineageProb, show Finset.Icc 1 2 = {1, 2} by decide]
  simp [Finset.prod_range_succ, Nat.choose, Nat.factorial]
  ring_nf

/-- Two lineages to two: `e^{-τ}`. -/
theorem lineageProb_two_two (τ : ℝ) : lineageProb 2 2 τ = Real.exp (-τ) := by
  rw [lineageProb, show Finset.Icc 2 2 = {2} by decide]
  simp [Finset.prod_range_succ, Nat.choose, Nat.factorial]
  ring_nf

/-- Three lineages to one: `1 - (3/2) e^{-τ} + (1/2) e^{-3τ}`. -/
theorem lineageProb_three_one (τ : ℝ) :
    lineageProb 3 1 τ = 1 - 3 / 2 * Real.exp (-τ) + 1 / 2 * Real.exp (-(3 * τ)) := by
  rw [lineageProb, show Finset.Icc 1 3 = {1, 2, 3} by decide]
  simp [Finset.prod_range_succ, Nat.choose, Nat.factorial]
  ring_nf

/-- Three lineages to two: `(3/2) (e^{-τ} - e^{-3τ})`. -/
theorem lineageProb_three_two (τ : ℝ) :
    lineageProb 3 2 τ = 3 / 2 * Real.exp (-τ) - 3 / 2 * Real.exp (-(3 * τ)) := by
  rw [lineageProb, show Finset.Icc 2 3 = {2, 3} by decide]
  simp [Finset.prod_range_succ, Nat.choose, Nat.factorial]
  ring_nf

/-- Four lineages to three: `2 e^{-3τ} - 2 e^{-6τ}`. -/
theorem lineageProb_four_three (τ : ℝ) :
    lineageProb 4 3 τ = 2 * Real.exp (-(3 * τ)) - 2 * Real.exp (-(6 * τ)) := by
  rw [lineageProb, show Finset.Icc 3 4 = {3, 4} by decide]
  simp [Finset.prod_range_succ, Nat.choose, Nat.factorial]
  ring_nf

/-- Four lineages to two: `(9/5) e^{-τ} - 3 e^{-3τ} + (6/5) e^{-6τ}`. -/
theorem lineageProb_four_two (τ : ℝ) :
    lineageProb 4 2 τ =
      9 / 5 * Real.exp (-τ) - 3 * Real.exp (-(3 * τ)) + 6 / 5 * Real.exp (-(6 * τ)) := by
  rw [lineageProb, show Finset.Icc 2 4 = {2, 3, 4} by decide]
  simp [Finset.prod_range_succ, Nat.choose, Nat.factorial]
  ring_nf

/-- Two lineages to three: the sum over `k` from `3` to `2` is empty. -/
example (τ : ℝ) : lineageProb 2 3 τ = 0 := by
  simp [lineageProb]

/-- Three lineages to three: `e^{-3τ}`. -/
theorem lineageProb_three_three (τ : ℝ) : lineageProb 3 3 τ = Real.exp (-(3 * τ)) := by
  rw [lineageProb, show Finset.Icc 3 3 = {3} by decide]
  simp [Finset.prod_range_succ, Nat.choose, Nat.factorial]
  ring_nf

/-- Five lineages to four: `(5/2) (e^{-6τ} - e^{-10τ})`. -/
theorem lineageProb_five_four (τ : ℝ) :
    lineageProb 5 4 τ = 5 / 2 * Real.exp (-(6 * τ)) - 5 / 2 * Real.exp (-(10 * τ)) := by
  rw [lineageProb, show Finset.Icc 4 5 = {4, 5} by decide]
  simp [Finset.prod_range_succ, Nat.choose, Nat.factorial]
  ring_nf

/-- Four lineages to one: `1 - (9/5) e^{-τ} + e^{-3τ} - (1/5) e^{-6τ}`. -/
theorem lineageProb_four_one (τ : ℝ) :
    lineageProb 4 1 τ =
      1 - 9 / 5 * Real.exp (-τ) + Real.exp (-(3 * τ)) - 1 / 5 * Real.exp (-(6 * τ)) := by
  rw [lineageProb, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
  simp [Finset.prod_range_succ, Nat.choose, Nat.factorial]
  ring_nf

/-! ## Class sizes and coalescent times -/

/-- With `N = 5` and `x = 2/5` the classes have sizes `2`, `3` and `5`. -/
example : classSize 5 (2 / 5) .der = 2 ∧ classSize 5 (2 / 5) .anc = 3 ∧
    classSize 5 (2 / 5) .mix = 5 := by
  norm_num [classSize]

/-- Three generations in a class of size `6` last `3 / (2 · 6) = 1/4` coalescent units. -/
example : coalescentTime 3 6 = 1 / 4 := by
  norm_num [coalescentTime]

/-! ## The lineage data of the tests

The epochs are `(0, 3]` with `N₀ = 5`, `(3, 7]` with `N₁ = 6` and `(7, 12]` with `N₂ = 8`. The
derived class goes from `2` to `1` lineage over epoch `0`, the ancestral class keeps its `3`
lineages, and the mixed class has `5` lineages at `t₀`, `4` at `t₁` and `1` from `t₂` on. -/

/-- Epoch boundaries `t₀ = 0`, `t₁ = 3`, `t₂ = 7`, `t₃ = 12`. -/
noncomputable def bounds (i : ℕ) : ℝ :=
  if i = 0 then 0 else if i = 1 then 3 else if i = 2 then 7 else 12

/-- Lineage counts at the boundaries. -/
def counts : AlleleClass → ℕ → ℕ
  | .der, i => if i = 0 then 2 else 1
  | .anc, _ => 3
  | .mix, i => if i = 0 then 5 else if i = 1 then 4 else 1

/-- The lineage data: population sizes `N₀ = 5`, `N₁ = 6` and `N i = 8` afterwards. -/
noncomputable def D : LineageData where
  t := bounds
  N := fun i => if i = 0 then 5 else if i = 1 then 6 else 8
  count := counts

/-- The derived factor of epoch `0` at `x = 3/5`: two lineages leave one in time
`3 / (2 · 3) = 1/2`. -/
theorem der_zero : D.classFactor .der 0 (3 / 5) = 1 - Real.exp (-(1 / 2)) := by
  have h : coalescentTime (D.t (0 + 1) - D.t 0) (classSize (D.N 0) (3 / 5) .der) = 1 / 2 := by
    norm_num [coalescentTime, classSize, D, bounds]
  rw [LineageData.classFactor, h]
  simpa [D, counts] using lineageProb_two_one (1 / 2)

/-- The ancestral factor of epoch `0` at `x = 3/5`: three lineages stay three in time
`3 / (2 · 2) = 3/4`. -/
theorem anc_zero : D.classFactor .anc 0 (3 / 5) = Real.exp (-(9 / 4)) := by
  have h : coalescentTime (D.t (0 + 1) - D.t 0) (classSize (D.N 0) (3 / 5) .anc) = 3 / 4 := by
    norm_num [coalescentTime, classSize, D, bounds]
  rw [LineageData.classFactor, h]
  change lineageProb 3 3 (3 / 4) = _
  rw [lineageProb_three_three]
  norm_num

/-- The derived factor of epoch `0` at `x = 0`: the class has size `0`, the coalescent time is
`3 / (2 · 0) = 0` in Lean's division, and the factor for two lineages to one is `1 - e^0 = 0`. -/
theorem der_zero_absent : D.classFactor .der 0 0 = 0 := by
  have h : coalescentTime (D.t (0 + 1) - D.t 0) (classSize (D.N 0) 0 .der) = 0 := by
    norm_num [coalescentTime, classSize, D, bounds]
  rw [LineageData.classFactor, h]
  simpa [D, counts] using lineageProb_two_one 0

/-- The mixed factor of epoch `0`, at any frequency: five lineages leave four in time
`3 / (2 · 5) = 3/10`. -/
theorem mix_zero (x : ℝ) :
    D.classFactor .mix 0 x = 5 / 2 * Real.exp (-(9 / 5)) - 5 / 2 * Real.exp (-3) := by
  have h : coalescentTime (D.t (0 + 1) - D.t 0) (classSize (D.N 0) x .mix) = 3 / 10 := by
    norm_num [coalescentTime, classSize, D, bounds]
  rw [LineageData.classFactor, h]
  change lineageProb 5 4 (3 / 10) = _
  rw [lineageProb_five_four]
  norm_num

/-- The mixed factor of epoch `1`, at any frequency: four lineages leave one in time
`4 / (2 · 6) = 1/3`. -/
theorem mix_one (x : ℝ) :
    D.classFactor .mix 1 x =
      1 - 9 / 5 * Real.exp (-(1 / 3)) + Real.exp (-1) - 1 / 5 * Real.exp (-2) := by
  have h : coalescentTime (D.t (1 + 1) - D.t 1) (classSize (D.N 1) x .mix) = 1 / 3 := by
    norm_num [coalescentTime, classSize, D, bounds]
  rw [LineageData.classFactor, h]
  change lineageProb 4 1 (1 / 3) = _
  rw [lineageProb_four_one]
  norm_num

/-! ## The epoch of the mutation -/

/-- Over three epochs with `X = (2/5, 3/7, 0)` the last positive frequency is in epoch `1`; the
value `X₃ = 1/2` lies outside the three epochs. -/
example : mutationEpoch 3 (fun i => if i = 0 then 2 / 5 else if i = 1 then 3 / 7
    else if i = 2 then 0 else 1 / 2) = 1 := by
  rw [mutationEpoch, Nat.findGreatest_eq_iff]
  refine ⟨by norm_num, fun _ => by norm_num, fun n h1 h2 => ?_⟩
  have : n = 2 := by omega
  subst this
  norm_num

/-- A negative frequency is not positive: with `X = (2/5, -1/3, 0)`, `i^* = 0`. -/
example : mutationEpoch 3 (fun i => if i = 0 then 2 / 5 else if i = 1 then -1 / 3 else 0) = 0 := by
  rw [mutationEpoch, Nat.findGreatest_eq_iff]
  refine ⟨by norm_num, fun h => absurd rfl h, fun n h1 h2 => ?_⟩
  interval_cases n <;> norm_num

/-- With `X = (2/5, 3/7, 1/5)`, `i^* = 2`, the last of the three epochs. -/
example : mutationEpoch 3 (fun i => if i = 0 then 2 / 5 else if i = 1 then 3 / 7 else 1 / 5) =
    2 := by
  rw [mutationEpoch, Nat.findGreatest_eq_iff]
  refine ⟨by norm_num, fun _ => by norm_num, fun n h1 h2 => by omega⟩

/-! ## The probability of the lineage counts given the trajectory -/

/-- With `X = (3/5, 3/5, 0, …)`, `i^* = 1`: the derived and ancestral factors of epoch `0` and
the mixed factor of epoch `1`. -/
example : treeLikelihood D 2 (fun i => if i < 2 then 3 / 5 else 0) =
    (1 - Real.exp (-(1 / 2))) * Real.exp (-(9 / 4)) *
      (1 - 9 / 5 * Real.exp (-(1 / 3)) + Real.exp (-1) - 1 / 5 * Real.exp (-2)) := by
  have hm : mutationEpoch 2 (fun i => if i < 2 then (3 / 5 : ℝ) else 0) = 1 := by
    rw [mutationEpoch, Nat.findGreatest_eq_iff]
    refine ⟨by norm_num, fun _ => by norm_num, fun n h1 h2 => by omega⟩
  rw [treeLikelihood, hm]
  simp only [Finset.range_one, Finset.prod_singleton, show Finset.Ico 1 2 = {1} by decide]
  norm_num only [Nat.lt_irrefl, Nat.zero_lt_two, ite_true, mix_one]
  rw [der_zero, anc_zero]

/-- With `X = (3/5, 0, …)`, `i^* = 0`: the mixed factors of epochs `0` and `1`. -/
example : treeLikelihood D 2 (fun i => if i = 0 then 3 / 5 else 0) =
    (5 / 2 * Real.exp (-(9 / 5)) - 5 / 2 * Real.exp (-3)) *
      (1 - 9 / 5 * Real.exp (-(1 / 3)) + Real.exp (-1) - 1 / 5 * Real.exp (-2)) := by
  have hm : mutationEpoch 2 (fun i => if i = 0 then (3 / 5 : ℝ) else 0) = 0 := by
    rw [mutationEpoch, Nat.findGreatest_eq_iff]
    refine ⟨by norm_num, fun h => absurd rfl h, fun n h1 h2 => ?_⟩
    interval_cases n
    norm_num
  rw [treeLikelihood, hm]
  simp only [Finset.range_zero, Finset.prod_empty, one_mul,
    show Finset.Ico 0 2 = {0, 1} by decide]
  rw [Finset.prod_pair (by norm_num), mix_zero, mix_one]

/-! ## The trajectory chains of the tests

Two frequency states: state `0`, where the derived allele is absent, and state `1`, at
frequency `3/5`. Both chains start with the law `(1/4, 3/4)` and have different transition
weights at epoch `0` and at later epochs. In `chain` the allele can be present in epoch `i + 1`
after being absent in epoch `i` (weight `5/7` at epoch `0`); `absorbing` forbids it. -/

/-- The frequencies of the two states. -/
noncomputable def freq : Fin 2 → ℝ := ![0, 3 / 5]

/-- A trajectory chain in which the allele can be absent in epoch `0` and present in epoch `1`. -/
noncomputable def chain : TrajectoryChain (Fin 2) where
  init := ![1 / 4, 3 / 4]
  trans := fun i y z => if i = 0 then ![![2 / 7, 5 / 7], ![1 / 3, 2 / 3]] y z
    else ![![3 / 8, 5 / 8], ![2 / 9, 7 / 9]] y z

/-- A trajectory chain along which the allele, once absent, stays absent. -/
noncomputable def absorbing : TrajectoryChain (Fin 2) where
  init := ![1 / 4, 3 / 4]
  trans := fun i y z => if i = 0 then ![![2 / 7, 0], ![1 / 3, 2 / 3]] y z
    else ![![3 / 8, 0], ![2 / 9, 7 / 9]] y z

/-- `absorbing` satisfies the hypothesis of the recursions. -/
theorem absenceAbsorbing_absorbing : AbsenceAbsorbing freq absorbing := by
  intro i y z hy hz
  fin_cases y <;> fin_cases z <;> simp_all [freq, absorbing]

/-- `chain` does not: from the absent state in epoch `0` it moves to the present state with
weight `5/7`. -/
example : ¬ AbsenceAbsorbing freq chain := by
  intro h
  have := h 0 0 1 (by norm_num [freq]) (by norm_num [freq])
  norm_num [chain] at this

/-! ### Frequency paths and trajectory probabilities -/

/-- Along the states `(1, 0)` the frequencies are `3/5`, `0`, and `0` after the last epoch. -/
example : freqPath freq ![1, 0] 0 = 3 / 5 ∧ freqPath freq ![1, 0] 1 = 0 ∧
    freqPath freq ![1, 0] 2 = 0 := by
  simp [freqPath, freq]

/-- Along the states `(1, 1)` the frequency of the last epoch is `3/5`, and after the last epoch
it is `0`, not the frequency of the last state. -/
example : freqPath freq ![1, 1] 1 = 3 / 5 ∧ freqPath freq ![1, 1] 2 = 0 := by
  simp [freqPath, freq]

/-- `P(X = (0, 1)) = 1/4 · 5/7`. -/
example : trajectoryProb chain 1 ![0, 1] = 5 / 28 := by
  norm_num [trajectoryProb, pathWeight, chain]

/-- `P(X = (1, 0)) = 3/4 · 1/3`. -/
example : trajectoryProb chain 1 ![1, 0] = 1 / 4 := by
  norm_num [trajectoryProb, pathWeight, chain]

/-- Over three epochs the second step uses the later transition weights:
`P(X = (1, 1, 0)) = 3/4 · 2/3 · 2/9`. -/
example : trajectoryProb chain 2 ![1, 1, 0] = 1 / 9 := by
  norm_num [trajectoryProb, pathWeight, chain, Fin.prod_univ_two]

/-! ### Step weights and messages -/

/-- Abbreviation: the selected factor of epoch `0` at frequency `3/5`. -/
noncomputable abbrev sel : ℝ := (1 - Real.exp (-(1 / 2))) * Real.exp (-(9 / 4))

/-- Abbreviation: the mixed factor of epoch `0`. -/
noncomputable abbrev mix₀ : ℝ := 5 / 2 * Real.exp (-(9 / 5)) - 5 / 2 * Real.exp (-3)

/-- Abbreviation: the mixed factor of epoch `1`. -/
noncomputable abbrev mix₁ : ℝ :=
  1 - 9 / 5 * Real.exp (-(1 / 3)) + Real.exp (-1) - 1 / 5 * Real.exp (-2)

/-- From state `1` to state `1` at epoch `0`: weight `2/3` times the selected factor. -/
theorem stepWeight_one_one : stepWeight D freq chain 0 1 1 = 2 / 3 * sel := by
  simp only [stepWeight, chain, freq]
  norm_num [der_zero, anc_zero]

/-- From state `1` to state `0` at epoch `0`: weight `1/3` times the mixed factor. -/
theorem stepWeight_one_zero : stepWeight D freq chain 0 1 0 = 1 / 3 * mix₀ := by
  simp only [stepWeight, chain, freq]
  norm_num [mix_zero]

/-- From state `0` to state `1` at epoch `0`: the selected factor at frequency `0` vanishes. -/
theorem stepWeight_zero_one : stepWeight D freq chain 0 0 1 = 0 := by
  simp only [stepWeight, chain, freq]
  norm_num [der_zero_absent]

/-- From state `0` to state `0` at epoch `0`: weight `2/7` times the mixed factor. -/
theorem stepWeight_zero_zero : stepWeight D freq chain 0 0 0 = 2 / 7 * mix₀ := by
  simp only [stepWeight, chain, freq]
  norm_num [mix_zero]

/-- `b₁(0) = 1/4 · 2/7 · mix₀ + 3/4 · 1/3 · mix₀`. -/
example : backwardMsg D freq chain 1 0 = 9 / 28 * mix₀ := by
  change ∑ s, chain.init s * stepWeight D freq chain 0 s 0 = _
  rw [Fin.sum_univ_two]
  rw [stepWeight_zero_zero, stepWeight_one_zero]
  norm_num [chain]
  ring

/-- `b₁(1) = 3/4 · 2/3 · sel`. -/
example : backwardMsg D freq chain 1 1 = 1 / 2 * sel := by
  change ∑ s, chain.init s * stepWeight D freq chain 0 s 1 = _
  rw [Fin.sum_univ_two]
  rw [stepWeight_zero_one, stepWeight_one_one]
  norm_num [chain]
  ring

/-- `f₁(y)` is the mixed factor of epoch `1`. -/
example (y : Fin 2) : forwardMsg D freq chain 1 1 y = mix₁ := by
  rw [forwardMsg, Nat.sub_self, backwardVec]
  exact mix_one _

/-- `f₀(1) = (1/3 · mix₀ + 2/3 · sel) · mix₁`. -/
example : forwardMsg D freq chain 1 0 1 = (1 / 3 * mix₀ + 2 / 3 * sel) * mix₁ := by
  change ∑ s, stepWeight D freq chain 0 1 s * D.classFactor .mix 1 (freq s) = _
  rw [Fin.sum_univ_two]
  rw [stepWeight_one_zero, stepWeight_one_one, mix_one, mix_one]
  ring

/-- `f₀(0) = 2/7 · mix₀ · mix₁`. -/
example : forwardMsg D freq chain 1 0 0 = 2 / 7 * mix₀ * mix₁ := by
  change ∑ s, stepWeight D freq chain 0 0 s * D.classFactor .mix 1 (freq s) = _
  rw [Fin.sum_univ_two]
  rw [stepWeight_zero_zero, stepWeight_zero_one, mix_one, mix_one]
  ring

/-- With a negative weight from the absent state to the present one, the hypothesis fails. -/
example : ¬ AbsenceAbsorbing freq
    ⟨![1 / 4, 3 / 4], fun _ => ![![2 / 7, -1 / 2], ![1 / 3, 2 / 3]]⟩ := by
  intro h
  have := h 0 0 1 (by norm_num [freq]) (by norm_num [freq])
  norm_num at this

/-- A chain that breaks the hypothesis only from epoch `1` on: from the absent state it moves to
the present one with weight `0` at epoch `0` and `5/8` at epoch `1`. -/
example : ¬ AbsenceAbsorbing freq
    ⟨![1 / 4, 3 / 4], fun i => if i = 0 then ![![2 / 7, 0], ![1 / 3, 2 / 3]]
      else ![![3 / 8, 5 / 8], ![2 / 9, 7 / 9]]⟩ := by
  intro h
  have := h 1 0 1 (by norm_num [freq]) (by norm_num [freq])
  norm_num at this

/-- A chain that breaks the hypothesis only at epoch `0`. -/
example : ¬ AbsenceAbsorbing freq
    ⟨![1 / 4, 3 / 4], fun i => if i = 0 then ![![2 / 7, 5 / 7], ![1 / 3, 2 / 3]]
      else ![![3 / 8, 0], ![2 / 9, 7 / 9]]⟩ := by
  intro h
  have := h 0 0 1 (by norm_num [freq]) (by norm_num [freq])
  norm_num at this

/-- A state of negative frequency counts as absent: with frequencies `(-1/5, 3/5)`, the move of
`chain` from state `0` to state `1` breaks the hypothesis. -/
example : ¬ AbsenceAbsorbing ![-1 / 5, 3 / 5] chain := by
  intro h
  have := h 0 0 1 (by norm_num) (by norm_num)
  norm_num [chain] at this

/-- The derived factor of epoch `1` at `x = 3/5`: one lineage stays one. -/
theorem der_one : D.classFactor .der 1 (3 / 5) = 1 := by
  rw [LineageData.classFactor]
  change lineageProb 1 1 _ = 1
  rw [lineageProb, show Finset.Icc 1 1 = {1} by decide]
  norm_num

/-- The ancestral factor of epoch `1` at `x = 3/5`: three lineages stay three in time
`4 / (2 · 6 · 2/5) = 5/6`. -/
theorem anc_one : D.classFactor .anc 1 (3 / 5) = Real.exp (-(5 / 2)) := by
  have h : coalescentTime (D.t (1 + 1) - D.t 1) (classSize (D.N 1) (3 / 5) .anc) = 5 / 6 := by
    norm_num [coalescentTime, classSize, D, bounds]
  rw [LineageData.classFactor, h]
  change lineageProb 3 3 (5 / 6) = _
  rw [lineageProb_three_three]
  norm_num

/-- The mixed factor of epoch `2`, at any frequency: one lineage stays one. -/
theorem mix_two (x : ℝ) : D.classFactor .mix 2 x = 1 := by
  rw [LineageData.classFactor]
  change lineageProb 1 1 _ = 1
  rw [lineageProb, show Finset.Icc 1 1 = {1} by decide]
  norm_num

/-- Over three epochs, `f₁(1)` uses the step weights of epoch `1`:
`2/9 · mix₁ · 1 + 7/9 · e^{-5/2} · 1`. -/
example : forwardMsg D freq chain 2 1 1 = 2 / 9 * mix₁ + 7 / 9 * Real.exp (-(5 / 2)) := by
  change ∑ s, stepWeight D freq chain 1 1 s * D.classFactor .mix 2 (freq s) = _
  rw [Fin.sum_univ_two, mix_two, mix_two]
  simp only [stepWeight, chain, freq]
  norm_num [der_one, anc_one, mix_one]

/-- Over one epoch with `X = 0`, `i^* = 0` and `P(C | X, N)` is the mixed factor of epoch `0` alone
(the mixed factor of epoch `1` is not `1`). -/
example : treeLikelihood D 1 (fun _ => 0) = mix₀ := by
  have hm : mutationEpoch 1 (fun _ => (0 : ℝ)) = 0 := by
    simp [mutationEpoch]
  rw [treeLikelihood, hm]
  simp only [Finset.range_zero, Finset.prod_empty, one_mul, show Finset.Ico 0 1 = {0} by decide,
    Finset.prod_singleton]
  exact mix_zero 0

/-! ### The likelihood and the posterior, by brute force over the four trajectories -/

/-- A sum over the four state paths of two epochs. -/
theorem sum_paths (f : (Fin 2 → Fin 2) → ℝ) :
    ∑ x, f x = f ![0, 0] + f ![0, 1] + (f ![1, 0] + f ![1, 1]) := by
  rw [← (piFinTwoEquiv fun _ => Fin 2).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  rfl

/-- Along `(0, 0)`, `i^* = 0` and both epochs are mixed. -/
theorem tree_zero_zero : treeLikelihood D 2 (freqPath freq ![0, 0]) = mix₀ * mix₁ := by
  have hm : mutationEpoch 2 (freqPath freq ![0, 0]) = 0 := by
    rw [mutationEpoch, Nat.findGreatest_eq_iff]
    refine ⟨by norm_num, fun h => absurd rfl h, fun n h1 h2 => ?_⟩
    interval_cases n
    simp [freqPath, freq]
  rw [treeLikelihood, hm]
  simp only [Finset.range_zero, Finset.prod_empty, one_mul,
    show Finset.Ico 0 2 = {0, 1} by decide]
  rw [Finset.prod_pair (by norm_num), mix_zero, mix_one]

/-- Along `(0, 1)`, `i^* = 1` and the derived factor of epoch `0` is taken at frequency `0`,
where it vanishes. -/
theorem tree_zero_one : treeLikelihood D 2 (freqPath freq ![0, 1]) = 0 := by
  have hm : mutationEpoch 2 (freqPath freq ![0, 1]) = 1 := by
    rw [mutationEpoch, Nat.findGreatest_eq_iff]
    refine ⟨by norm_num, fun _ => by simp [freqPath, freq], fun n h1 h2 => by omega⟩
  have h0 : freqPath freq ![0, 1] 0 = 0 := by simp [freqPath, freq]
  rw [treeLikelihood, hm]
  simp only [Finset.range_one, Finset.prod_singleton, h0, der_zero_absent, zero_mul]

/-- Along `(1, 0)`, `i^* = 0` and both epochs are mixed. -/
theorem tree_one_zero : treeLikelihood D 2 (freqPath freq ![1, 0]) = mix₀ * mix₁ := by
  have hm : mutationEpoch 2 (freqPath freq ![1, 0]) = 0 := by
    rw [mutationEpoch, Nat.findGreatest_eq_iff]
    refine ⟨by norm_num, fun h => absurd rfl h, fun n h1 h2 => ?_⟩
    interval_cases n
    simp [freqPath, freq]
  rw [treeLikelihood, hm]
  simp only [Finset.range_zero, Finset.prod_empty, one_mul,
    show Finset.Ico 0 2 = {0, 1} by decide]
  rw [Finset.prod_pair (by norm_num), mix_zero, mix_one]

/-- Along `(1, 1)`, `i^* = 1`: the selected factor of epoch `0`, then the mixed factor of
epoch `1`. -/
theorem tree_one_one : treeLikelihood D 2 (freqPath freq ![1, 1]) = sel * mix₁ := by
  have hm : mutationEpoch 2 (freqPath freq ![1, 1]) = 1 := by
    rw [mutationEpoch, Nat.findGreatest_eq_iff]
    refine ⟨by norm_num, fun _ => by simp [freqPath, freq], fun n h1 h2 => by omega⟩
  have h0 : freqPath freq ![1, 1] 0 = 3 / 5 := by simp [freqPath, freq]
  rw [treeLikelihood, hm]
  simp only [Finset.range_one, Finset.prod_singleton, h0, der_zero, anc_zero,
    show Finset.Ico 1 2 = {1} by decide, mix_one]

/-- `P(C | s)` is the sum of `1/4 · 2/7 · mix₀ mix₁`, `1/4 · 5/7 · 0`, `3/4 · 1/3 · mix₀ mix₁`
and `3/4 · 2/3 · sel · mix₁` over the trajectories `(0, 0)`, `(0, 1)`, `(1, 0)`, `(1, 1)`. -/
theorem likelihood_chain :
    likelihood D freq chain 1 = 9 / 28 * mix₀ * mix₁ + 1 / 2 * sel * mix₁ := by
  rw [likelihood, sum_paths, tree_zero_zero, tree_zero_one, tree_one_zero, tree_one_one]
  norm_num [trajectoryProb, pathWeight, chain]
  ring

/-- The posterior of the frequency state `1` in epoch `1`: only the trajectory `(1, 1)` (and
`(0, 1)`, of weight `0` here) passes through it. -/
example : posterior D freq chain 1 1 1 =
    1 / 2 * sel * mix₁ / (9 / 28 * mix₀ * mix₁ + 1 / 2 * sel * mix₁) := by
  rw [posterior, likelihood_chain, sum_paths]
  norm_num [tree_zero_one, tree_one_one, trajectoryProb, pathWeight, chain]
  ring_nf

/-- The posterior of the frequency state `1` in epoch `0`. -/
example : posterior D freq chain 1 0 1 =
    (1 / 4 * mix₀ * mix₁ + 1 / 2 * sel * mix₁) /
      (9 / 28 * mix₀ * mix₁ + 1 / 2 * sel * mix₁) := by
  rw [posterior, likelihood_chain, sum_paths]
  norm_num [tree_one_zero, tree_one_one, trajectoryProb, pathWeight, chain]
  ring_nf

/-! ### The theorems on the instances -/

open MathlibExt.Biology.PopulationGenetics.Coalescent.KingmanBlockCounting in
/-- On the block-counting process of `3` lineages, the factor for `3 → 2` is the entry
`(3, 2)` of `exp (τ • G₃)`. -/
example (τ : ℝ) : lineageProb 3 2 τ = NormedSpace.exp (τ • blockCountingGenerator 3) 3 2 :=
  lineageProb_eq_exp_blockCountingGenerator (n := 3) τ 3 2 (by decide) (by decide)

/-- The three ways of computing the likelihood of the absorbing chain. -/
example : likelihood D freq absorbing 1 =
      ∑ y, backwardMsg D freq absorbing 1 y * D.classFactor .mix 1 (freq y) ∧
    likelihood D freq absorbing 1 = ∑ y, absorbing.init y * forwardMsg D freq absorbing 1 0 y ∧
    likelihood D freq absorbing 1 =
      ∑ y, backwardMsg D freq absorbing 0 y * forwardMsg D freq absorbing 1 0 y :=
  ⟨likelihood_eq_sum_backwardMsg D absenceAbsorbing_absorbing 1,
    likelihood_eq_sum_forwardMsg D absenceAbsorbing_absorbing 1,
    likelihood_eq_sum_backwardMsg_mul_forwardMsg D absenceAbsorbing_absorbing 0⟩

/-- The posterior of the absorbing chain from the messages. -/
example (i : Fin 2) (y : Fin 2) : posterior D freq absorbing 1 i y =
    backwardMsg D freq absorbing i y * forwardMsg D freq absorbing 1 i y /
      ∑ y', backwardMsg D freq absorbing i y' * forwardMsg D freq absorbing 1 i y' :=
  posterior_eq D absenceAbsorbing_absorbing i y

end DomainsTest.Biology.PopulationGenetics.LocalTreeSelectionHMM
