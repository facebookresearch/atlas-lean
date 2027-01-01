/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import MathlibExt.Probability.IndependentCoins
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import Mathlib.Data.List.OfFn
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.NormNum

/-!
# Discrete distribution generating trees

A DDG tree over a countable outcome type reads a stream of independent bits of common bias
`ρ ∈ [0, 1]`, including the deterministic endpoints. A leaf returns its label without reading
any more bits, so the empty prefix can already terminate the run. A run that never stops has
stopping time `⊤` and contributes no mass to any outcome. The eventual mass at an outcome is
also the limit of the probabilities of having produced it by depth `n`. Each nonnegative cost
`w n` is charged only if bit `n + 1` is read, with possibly infinite total expected cost.

## References

* Donald E. Knuth and Andrew C. Yao, *The Complexity of Nonuniform Random Number Generation*, in
  *Algorithms and Complexity: New Directions and Recent Results*, Academic Press, 1976,
  pp. 357–428 (the DDG-tree model).
* Thomas M. Cover and Joy A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  2006, §5.11, p. 135 and Fig. 5.7 (fair-coin trees, leaf probabilities, and expected depth).

The biased input law, nontermination convention and nonnegative per-flip costs extend the
fair-coin, unit-cost model; the optimal-tree construction is not part of this development.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Cslib.Algorithms.Lean.Sampling

/-- **Discrete distribution generating (DDG) tree.** Over a countable outcome type `α`, a tree
assigns each finite list of bits either `none` (still running) or `some a` (stopped with output
`a`). If it assigns `some a` to `w`, it assigns the same value to every `w ++ u`. The tree may
stop at the empty list or run forever on some streams. This is the binary tree of Knuth and
Yao, *The Complexity of Nonuniform Random Number Generation*, pp. 357–428, and Cover and Thomas,
*Elements of Information Theory*, 2nd ed., §5.11, p. 135, with leaf labels extended to all
longer prefixes. -/
structure DDGTree (α : Type*) [Countable α] where
  eval : List Bool → Option α
  absorbing : ∀ w u a, eval w = some a → eval (w ++ u) = some a

namespace DDGTree

variable {α : Type*} [Countable α] (T : DDGTree α)

/-- **Evaluation after a finite prefix.** Read the first `n` bits of the zero-indexed stream,
in order, and evaluate the tree; at `n = 0` this evaluates the empty prefix. -/
def evalPrefix (n : ℕ) (bits : ℕ → Bool) : Option α :=
  T.eval (List.ofFn fun i : Fin n => bits i)

private theorem evalPrefix_absorb {n m : ℕ} (hnm : n ≤ m) {bits : ℕ → Bool} {a : α}
    (ha : T.evalPrefix n bits = some a) : T.evalPrefix m bits = some a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [evalPrefix, List.ofFn_add]
  exact T.absorbing _ _ _ ha

/-- **Stopping time.** The least `n : ℕ` such that the evaluation after the first `n` bits is
not `none`, or `⊤` if the tree never stops. A leaf at the root stops at time `0`. -/
noncomputable def stopTime (bits : ℕ → Bool) : ℕ∞ := by
  classical
  exact if h : ∃ n, T.evalPrefix n bits ≠ none then ↑(Nat.find h) else ⊤

/-- **Output of a run.** Evaluate the prefix at the stopping time when it is finite; return
`none` when the tree never stops. -/
noncomputable def output (bits : ℕ → Bool) : Option α :=
  ENat.recTopCoe none (fun n => T.evalPrefix n bits) (T.stopTime bits)

/-- **The stopping-time tail.** A run has not stopped after `n` bits exactly when the tree's
evaluation on that prefix is `none`. -/
theorem lt_stopTime_iff (bits : ℕ → Bool) (n : ℕ) :
    (n : ℕ∞) < T.stopTime bits ↔ T.evalPrefix n bits = none := by
  classical
  by_cases h : ∃ k, T.evalPrefix k bits ≠ none
  · rw [stopTime, dite_eq_left h, ENat.natCast_lt_natCast]
    refine ⟨fun hn => not_ne_iff.mp (Nat.find_min h hn), fun hn => lt_of_not_ge fun hk => ?_⟩
    have hs := Nat.find_spec h
    cases he : T.evalPrefix (Nat.find h) bits with
    | none => exact hs he
    | some a => exact (Option.some_ne_none a) ((T.evalPrefix_absorb hk he).symm.trans hn)
  · have hn : T.evalPrefix n bits = none := not_ne_iff.mp fun hn => h ⟨n, hn⟩
    simp [stopTime, h, hn]

private theorem output_eq_some_iff (bits : ℕ → Bool) (a : α) :
    T.output bits = some a ↔ ∃ n, T.evalPrefix n bits = some a := by
  classical
  by_cases h : ∃ k, T.evalPrefix k bits ≠ none
  · rw [output, stopTime, dite_eq_left h]
    change T.evalPrefix (Nat.find h) bits = some a ↔ _
    refine ⟨fun hn => ⟨_, hn⟩, ?_⟩
    rintro ⟨n, hn⟩
    have hk := Nat.find_min' h (show T.evalPrefix n bits ≠ none by simp [hn])
    have hs := Nat.find_spec h
    cases he : T.evalPrefix (Nat.find h) bits with
    | none => exact (hs he).elim
    | some a' => exact T.evalPrefix_absorb hk he |>.symm.trans hn
  · rw [output, stopTime, dite_eq_right h]
    change none = some a ↔ _
    simp only [reduceCtorEq, false_iff]
    rintro ⟨n, hn⟩
    exact h ⟨n, by simp [hn]⟩

/-- **Input stream law.** The product probability measure of independent bits, each `true`
with probability `ρ ∈ [0, 1]` and `false` with probability `1 - ρ`. -/
noncomputable def coinStream (ρ : unitInterval) : Measure (ℕ → Bool) :=
  MathlibExt.Probability.independentCoins ρ

instance (ρ : unitInterval) : IsProbabilityMeasure (coinStream ρ) := by
  unfold coinStream
  infer_instance

/-- **Fair input stream law.** At bias `1 / 2`, the coordinate law is the measure associated to
`PMF.uniformFintype Bool`. -/
theorem coinStream_half :
    coinStream ⟨1 / 2, by constructor <;> norm_num⟩ =
      Measure.infinitePi (fun _ : ℕ => (PMF.uniformFintype Bool).toMeasure) := by
  have h : bernoulliMeasure true false (⟨1 / 2, by constructor <;> norm_num⟩ : unitInterval) =
      (PMF.uniformFintype Bool).toMeasure := by
    classical
    apply Measure.ext
    intro s hs
    rw [bernoulliMeasure_apply _ hs, PMF.toMeasure_apply_fintype, Fintype.sum_bool]
    have hhalf : (2 : ℝ≥0∞)⁻¹ = (↑((2 : ℝ≥0)⁻¹) : ℝ≥0∞) := by
      rw [ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]
    have hunif (b : Bool) : PMF.uniformFintype Bool b = (↑((2 : ℝ≥0)⁻¹) : ℝ≥0∞) := by
      simpa only [PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat] using hhalf
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;>
      simp only [Set.indicator, ht, hf, ite_true, ite_false, hunif, add_zero, zero_add]
    · rw [← ENNReal.coe_add, ← ENNReal.coe_one]
      exact congrArg ENNReal.ofNNReal (by apply Subtype.ext; norm_num)
    · exact congrArg ENNReal.ofNNReal (by apply Subtype.ext; norm_num [unitInterval.toNNReal])
    · exact congrArg ENNReal.ofNNReal (by
        apply Subtype.ext
        norm_num [unitInterval.toNNReal, unitInterval.symm])
  simp only [coinStream, MathlibExt.Probability.independentCoins, h]

/-- **Output mass by a finite depth.** Under the independent `ρ`-coin stream law, the probability
that the tree evaluates to `r` on the first `n` bits. A `some a` result includes every run that
has already stopped with `a`; `none` counts the runs still going after `n` bits. -/
noncomputable def prefixMass (ρ : unitInterval) (n : ℕ) (r : Option α) : ℝ≥0∞ :=
  coinStream ρ {bits | T.evalPrefix n bits = r}

/-- **Eventual output mass.** Under the independent `ρ`-coin stream law, the probability that
the tree stops at a finite time and returns `a`. This is not normalized by the probability
of stopping. -/
noncomputable def outputMass (ρ : unitInterval) (a : α) : ℝ≥0∞ :=
  coinStream ρ {bits | T.output bits = some a}

private theorem monotone_outputEvent (a : α) :
    Monotone (fun n => ({bits | T.evalPrefix n bits = some a} : Set (ℕ → Bool))) :=
  fun _ _ hnm _ hb => T.evalPrefix_absorb hnm hb

/-- **Finite-depth approximation to the output law.** At any bias `ρ ∈ [0, 1]`, the masses
of having output `a` by depth `n` converge to the eventual mass of `a`. -/
theorem tendsto_prefixMass (ρ : unitInterval) (a : α) :
    Filter.Tendsto (fun n => T.prefixMass ρ n (some a)) Filter.atTop (𝓝 (T.outputMass ρ a)) := by
  have h : {bits | T.output bits = some a} = ⋃ n, {bits | T.evalPrefix n bits = some a} := by
    ext bits
    simpa only [Set.mem_iUnion, Set.mem_ofPred_eq] using T.output_eq_some_iff bits a
  rw [outputMass, h]
  exact tendsto_measure_iUnion_atTop (T.monotone_outputEvent a)

/-- **Generation of a distribution.** A tree on a countable outcome type generates the
probability mass function `p` using independent `ρ`-coin flips when its eventual mass equals
`p a` at every outcome `a`, without any conditioning on termination. -/
def Generates (ρ : unitInterval) (p : PMF α) : Prop :=
  ∀ a, T.outputMass ρ a = p a

/-- **Expected cost.** For independent flips of bias `ρ ∈ [0, 1]` and nonnegative charges `w n`,
sum `w n` times the probability that the tree is still running after `n` flips (and thus reads
flip `n + 1`). The sum is in `ℝ≥0∞`, so it can be `⊤`. -/
noncomputable def expectedCost (ρ : unitInterval) (w : ℕ → ℝ≥0) : ℝ≥0∞ :=
  ∑' n, (w n : ℝ≥0∞) * T.prefixMass ρ n none

-- The runs that evaluate to `r` after their first `n` bits form a measurable set.
theorem measurableSet_evalPrefix (n : ℕ) (r : Option α) :
    MeasurableSet {bits | T.evalPrefix n bits = r} := by
  let restrict : (ℕ → Bool) → (Fin n → Bool) := fun bits i => bits i
  have hm : Measurable restrict := measurable_pi_iff.mpr fun i => measurable_pi_apply (i : ℕ)
  exact hm ({v : Fin n → Bool | T.eval (List.ofFn v) = r}.to_countable.measurableSet)

/-- **Expected cost is the integral of incurred charges.** Under independent `ρ`-coin flips,
the tail sum equals the extended nonnegative expectation of the sum of all charges `w n`
for flips actually read, including on runs that never stop. -/
theorem expectedCost_eq_lintegral (ρ : unitInterval) (w : ℕ → ℝ≥0) :
    T.expectedCost ρ w = ∫⁻ bits,
      ∑' n : ℕ, ({b | (n : ℕ∞) < T.stopTime b} : Set (ℕ → Bool)).indicator
        (fun _ => (w n : ℝ≥0∞)) bits ∂coinStream ρ := by
  have h (n : ℕ) : {b | (n : ℕ∞) < T.stopTime b} = {b | T.evalPrefix n b = none} :=
    Set.ext fun b => T.lt_stopTime_iff b n
  simp_rw [h]
  rw [lintegral_tsum fun n => (measurable_const.indicator
    (T.measurableSet_evalPrefix n none)).aemeasurable]
  exact tsum_congr fun n => (lintegral_indicator_const (T.measurableSet_evalPrefix n none) _).symm

/-- **Expected number of flips.** With unit charges, the tail sum is the extended nonnegative
expectation of the stopping time under the independent `ρ`-coin stream law. -/
theorem expectedCost_one (ρ : unitInterval) :
    T.expectedCost ρ (fun _ => 1) = ∫⁻ bits, (T.stopTime bits : ℝ≥0∞) ∂coinStream ρ := by
  rw [expectedCost_eq_lintegral]
  apply lintegral_congr
  intro bits
  change (∑' n : ℕ, {k : ℕ | (k : ℕ∞) < T.stopTime bits}.indicator
    (fun _ => ((1 : ℝ≥0) : ℝ≥0∞)) n) = _
  rw [← tsum_subtype]
  simp only [ENNReal.coe_one, ENNReal.tsum_set_one]
  cases T.stopTime bits using ENat.recTopCoe with
  | top => simp
  | coe n => simp only [ENat.natCast_lt_natCast, Set.Nat.encard_range]

end DDGTree

end Cslib.Algorithms.Lean.Sampling
