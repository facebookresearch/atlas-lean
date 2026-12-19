/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Random.DDGTree
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Timeout and verified restart for randomized algorithms

We fix an input. A clocked decision tree is observed at each step; a fresh fair bit is available
at that step and may be ignored. Thus clock steps, not just bits used by a computation, are
charged. A timeout uses a supplied integer budget: the algorithm does not need to compute its
own expectation. In the converse construction the caller supplies a sound verifier and a
positive chance of obtaining an accepted answer. Each retry uses fresh independent randomness.

Source: Valiant and Wootters, *CS265/CME309: Randomized Algorithms and Probabilistic Analysis*,
Lecture 1 (2022), §2, Definition 2.1 and Question 1. The bounds below are derivations.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators unitInterval

namespace Cslib.Algorithms.Lean.RandomizedConversion

open Sampling (DDGTree)

/-- The fair coin stream, `DDGTree.coinStream` at bias $1/2$: the product law on
$\mathbb N \to \mathrm{Bool}$ of independent bits, each `true` with probability $1/2$, with a fresh
coordinate available at every clock step. -/
noncomputable abbrev fairClock := DDGTree.coinStream ⟨1 / 2, by constructor <;> norm_num⟩

/-- Every terminating observation gives the correct answer on this fixed input. -/
def SoundOn (T : DDGTree Bool) (answer : Bool) : Prop :=
  ∀ w b, T.eval w = some b → b = answer

/-- Run `T` for $k$ clock steps: the answer of `T` on the first $k$ bits if it has stopped by then
(`DDGTree.evalPrefix`), and `fallback` otherwise. -/
def timeout (T : DDGTree Bool) (k : ℕ) (fallback : Bool) (bits : ℕ → Bool) : Bool :=
  (T.evalPrefix k bits).getD fallback

/-- With the correct default there can be no error on this side of a decision problem. -/
theorem timeout_oneSided (T : DDGTree Bool) {answer : Bool} (h : SoundOn T answer)
    (k : ℕ) (bits : ℕ → Bool) : timeout T k answer bits = answer := by
  cases he : T.evalPrefix k bits with
  | none => simp [timeout, he]
  | some b => simpa [timeout, he] using h _ b he

/-- If `T` is sound for `answer` (`SoundOn`), then for every budget $k$ and every `fallback`,
$(k + 1)\,P(\mathrm{timeout} \ne \mathrm{answer}) \le E[\mathrm{steps}]$, where $P$ is the fair coin
stream `fairClock` and $E[\mathrm{steps}]$ is the expected number of clock steps
(`DDGTree.expectedCost` at bias $1/2$ with unit charges). The budget $k = 0$ is included. -/
theorem timeout_error_mul_le (T : DDGTree Bool) {answer : Bool} (h : SoundOn T answer)
    (k : ℕ) (fallback : Bool) :
    (k + 1 : ℕ) * fairClock {b | timeout T k fallback b ≠ answer} ≤
      T.expectedCost ⟨1 / 2, by constructor <;> norm_num⟩ (fun _ ↦ 1) := by
  let ρ : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let tail := fun j ↦ T.prefixMass ρ j none
  have bad : fairClock {b | timeout T k fallback b ≠ answer} ≤ tail k := by
    apply measure_mono
    intro bits hb
    change T.evalPrefix k bits = none
    cases he : T.evalPrefix k bits with
    | none => rfl
    | some b => exact False.elim (hb (by simpa [timeout, he] using h _ b he))
  have anti : Antitone tail := by
    intro j i hji
    apply measure_mono
    intro bits hb
    exact (T.lt_stopTime_iff bits j).mp
      (lt_of_le_of_lt (by exact_mod_cast hji) ((T.lt_stopTime_iff bits i).mpr hb))
  calc
    _ ≤ ((k + 1 : ℕ) : ℝ≥0∞) * tail k := mul_le_mul_right bad _
    _ = ∑ _ ∈ Finset.range (k+1), tail k := by simp
    _ ≤ ∑ j ∈ Finset.range (k+1), tail j :=
      Finset.sum_le_sum fun j hj ↦ anti (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    _ ≤ ∑' j, tail j := sum_le_tsum _
    _ = _ := by simp [DDGTree.expectedCost, tail, ρ]

/-- If `T` is sound for `answer` (`SoundOn`) and $c \ge 0$ satisfies
$E[\mathrm{steps}] \cdot c \le k + 1$, where $E[\mathrm{steps}]$ is the expected number of clock
steps (`DDGTree.expectedCost` at bias $1/2$ with unit charges), then
$P(\mathrm{timeout} \ne \mathrm{answer}) \le c^{-1}$ under `fairClock`, computed in $[0, \infty]$,
so $c = 0$ gives $\infty$. The expected time is never divided by, so it may be zero. -/
theorem timeout_error_le_inv (T : DDGTree Bool) {answer : Bool} (h : SoundOn T answer)
    (k : ℕ) (fallback : Bool) (c : ℝ≥0)
    (hbudget : T.expectedCost ⟨1 / 2, by constructor <;> norm_num⟩ (fun _ ↦ 1) * c ≤
      ((k + 1 : ℕ) : ℝ≥0∞)) : fairClock {b | timeout T k fallback b ≠ answer} ≤ (c : ℝ≥0∞)⁻¹ := by
  apply ENNReal.le_inv_iff_mul_le.mpr
  let N : ℝ≥0∞ := (k + 1 : ℕ)
  have hN : N ≠ 0 := by simp [N]
  have hN' : N ≠ ⊤ := by simp [N]
  apply (ENNReal.mul_le_mul_iff_right hN hN').mp
  rw [← mul_assoc, mul_one]
  exact (mul_le_mul_left (timeout_error_mul_le T h k fallback) (c : ℝ≥0∞)).trans hbudget

/-- Las Vegas correctness at a fixed input: no finite computation gives a wrong answer and
its expected number of clock steps is finite. -/
def LasVegasOn (T : DDGTree Bool) (answer : Bool) : Prop :=
  SoundOn T answer ∧ T.expectedCost ⟨1 / 2, by constructor <;> norm_num⟩ (fun _ ↦ 1) ≠ ∞

/-- A bounded-error computation at this input always stops by its clock budget and gives
an incorrect answer with probability at most `δ`. -/
def MonteCarloOn (T : DDGTree Bool) (answer : Bool) (k : ℕ) (δ : ℝ≥0∞) : Prop :=
  (∀ b, T.stopTime b ≤ (k : ℕ∞)) ∧ fairClock {b | T.evalPrefix k b ≠ some answer} ≤ δ

/-- The fixed-budget tree: on a finite prefix $w$ it gives no answer while $|w| < k$, and once
$k \le |w|$ it answers the value of `T` on the first $k$ bits of $w$, or `fallback` if `T` has not
stopped by then; this is the timeout's value. -/
def truncate (T : DDGTree Bool) (k : ℕ) (fallback : Bool) : DDGTree Bool where
  eval w := if k ≤ w.length then some ((T.eval (w.take k)).getD fallback) else none
  absorbing := by
    intro w u a ha
    by_cases h : k ≤ w.length
    · have h' : k ≤ w.length + u.length := by omega
      simpa [h, h', List.take_append, Nat.sub_eq_zero_of_le h] using ha
    · simp [h] at ha

/-- On reaching the budget, the truncated computation has returned exactly the timeout. -/
theorem truncate_at_budget (T : DDGTree Bool) (k : ℕ) (d : Bool) (b : ℕ → Bool) :
    (truncate T k d).evalPrefix k b = some (timeout T k d b) := by
  have hw : (List.ofFn fun i : Fin k ↦ b i).length ≤ k := by simp
  simp [truncate, DDGTree.evalPrefix, timeout, List.take_of_length_le hw]

/-- Given a finite upper bound `B` on expected time and a positive multiplier `c`, stop at
`⌊c B⌋` steps. This respects the real time budget and has error at most `1/c`. -/
theorem timeout_at_floor (T : DDGTree Bool) {answer : Bool} (h : SoundOn T answer)
    (fallback : Bool) (B c : ℝ≥0) (_hc : 0 < c)
    (hB : T.expectedCost ⟨1 / 2, by constructor <;> norm_num⟩ (fun _ ↦ 1) ≤ B) :
    let k := ⌊c * B⌋₊
    (k : ℝ≥0) ≤ c * B ∧ fairClock {b | timeout T k fallback b ≠ answer} ≤ (c : ℝ≥0∞)⁻¹ := by
  refine ⟨Nat.floor_le zero_le, timeout_error_le_inv T h _ _ _ ?_⟩
  have hf : B * c ≤ (⌊c * B⌋₊ : ℝ≥0) + 1 := by
    rw [mul_comm B c]
    exact (Nat.lt_floor_add_one _).le
  exact (mul_le_mul_left hB (c : ℝ≥0∞)).trans (by exact_mod_cast hf)

/-- If `T` is Las Vegas for `answer` (`LasVegasOn`), its expected number of clock steps
(`DDGTree.expectedCost` at bias $1/2$ with unit charges) is at most $B$, and $c > 0$, then with
$k = \lfloor c B \rfloor$ the truncation of `T` at budget $k$ with fallback `d` is Monte Carlo for
`answer` with budget $k$ and error $c^{-1}$ (`MonteCarloOn`): it stops by step $k$ on every tape,
not just with high probability, and its answer after $k$ steps differs from `answer` with
probability at most $c^{-1}$. -/
theorem lasVegas_to_monteCarlo (T : DDGTree Bool) {answer : Bool} (h : LasVegasOn T answer)
    (d : Bool) (B c : ℝ≥0) (hc : 0 < c)
    (hB : T.expectedCost ⟨1 / 2, by constructor <;> norm_num⟩ (fun _ ↦ 1) ≤ B) :
    let k := ⌊c * B⌋₊
    MonteCarloOn (truncate T k d) answer k (c : ℝ≥0∞)⁻¹ := by
  let k := ⌊c * B⌋₊
  constructor
  · intro b
    apply le_of_not_gt
    intro hlate
    have hnone := ((truncate T k d).lt_stopTime_iff b k).mp hlate
    rw [truncate_at_budget] at hnone
    contradiction
  · have hs : {b | (truncate T k d).evalPrefix k b ≠ some answer} =
        {b | timeout T k d b ≠ answer} := by
      ext b
      simp [truncate_at_budget]
    rw [hs]
    exact (timeout_at_floor T h.1 d B c hc hB).2

/-- A prefix of `n` rejected trials: the event on which trial `n+1` is actually run. -/
def retryPrefix {Ω : Type*} (accept : Set Ω) (n : ℕ) : Set (ℕ → Ω) :=
  (Finset.range n : Set ℕ).pi fun _ ↦ acceptᶜ

/-- For a probability measure $\mu$ and a measurable set $A$, under the law of independent rounds
each with law $\mu$ (`Measure.infinitePi`), the event that the first $n$ rounds all lie outside $A$
has probability $(1 - \mu(A))^n$; $n = 0$ gives $1$. -/
theorem retryPrefix_mass {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A : Set Ω} (hA : MeasurableSet A) (n : ℕ) :
    Measure.infinitePi (fun _ : ℕ ↦ μ) (retryPrefix A n) = (1 - μ A) ^ n := by
  rw [retryPrefix, Measure.infinitePi_pi _ (fun _ _ ↦ hA.compl)]
  simp [prob_compl_eq_one_sub hA]

/-- The trials almost surely produce an accepted proposal if the per-trial probability is
positive. Nonterminating streams are not claimed to be impossible. -/
theorem retry_eventually {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A : Set Ω} (hA : MeasurableSet A) (hp : 0 < μ A) :
    (Measure.infinitePi (fun _ : ℕ ↦ μ)) {b | ¬ ∃ n, b n ∈ A} = 0 := by
  apply ENNReal.eq_zero_of_le_mul_pow (ε := 1) (r := 1 - μ A)
    (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hp.ne')
  intro n
  rw [ENNReal.coe_one, one_mul, ← retryPrefix_mass μ hA n]
  exact measure_mono (fun b hb i _ hi ↦ hb ⟨i, hi⟩)

/-- The work $\sum_{n} \mathbf{1}[b_0, \dots, b_{n-1} \notin A]\,\mathrm{cost}(b_n)$ of a stream
$b$: the costs of the rounds actually run, round $n$ being run exactly when the $n$ earlier rounds
were all rejected, so no round after the first accepted one is charged. On a stream with no accepted
round every round is charged and the sum may be $\infty$. `cost` includes both obtaining and
checking the proposed answer. -/
noncomputable def retryWork {Ω : Type*} (A : Set Ω) (cost : Ω → ℝ≥0∞) (b : ℕ → Ω) : ℝ≥0∞ :=
  ∑' n, (retryPrefix A n).indicator (fun x : ℕ → Ω ↦ cost (x n)) b

/-- With per-round cost bounded by `T+V` and measurable acceptance of probability at least
`q>0`, verified restart costs at most `(T+V)/q` in expectation. No independence between
cost and acceptance *within a single round* is required. -/
theorem expected_retryWork_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A : Set Ω} (hA : MeasurableSet A) (cost : Ω → ℝ≥0∞)
    (T V q : ℝ≥0) (_hq : 0 < q) (hp : (q : ℝ≥0∞) ≤ μ A)
    (hc : ∀ w, cost w ≤ (T : ℝ≥0∞) + V) :
    ∫⁻ b, retryWork A cost b ∂Measure.infinitePi (fun _ : ℕ ↦ μ) ≤
      ((T : ℝ≥0∞) + V) / q := by
  let alive := fun n ↦ retryPrefix A n
  let C : ℝ≥0∞ := T + (V : ℝ≥0∞)
  have hm (n) : MeasurableSet (alive n) := MeasurableSet.pi (Finset.countable_toSet _)
    (fun _ _ ↦ hA.compl)
  calc
    _ ≤ ∫⁻ b, ∑' n, (alive n).indicator (fun _ ↦ C) b ∂Measure.infinitePi (fun _ : ℕ ↦ μ) := by
      apply lintegral_mono
      intro b
      exact tsum_le_tsum fun n ↦ Set.indicator_le_indicator (hc (b n))
    _ = ∑' n, C * (1 - μ A) ^ n := by
      rw [lintegral_tsum (fun n ↦ (measurable_const.indicator (hm n)).aemeasurable)]
      exact tsum_congr fun n ↦ (lintegral_indicator_const (hm n) C).trans
        (congrArg (C * ·) (retryPrefix_mass μ hA n))
    _ = C * (1 - (1 - μ A))⁻¹ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ ≤ _ := by
      rw [← prob_compl_eq_one_sub hA, ← prob_compl_eq_one_sub hA.compl, compl_compl,
        div_eq_mul_inv]
      exact mul_le_mul_right (ENNReal.inv_le_inv.mpr hp) C

/-- On any terminating sequence of proposals, a sound verifier cannot return a wrong answer. -/
theorem verified_output {Ω β : Type*} (propose : Ω → β) (verify : β → Bool)
    (correct : β → Prop) (sound : ∀ a, verify a = true → correct a) (b : ℕ → Ω)
    (hit : ∃ n, verify (propose (b n)) = true) : correct (propose (b (Nat.find hit))) :=
  sound _ (Nat.find_spec hit)

/-- Let the rounds be independent with common law $\mu$ (`Measure.infinitePi`), let `verify` be
sound (an accepted proposal is `correct`), let the per-round cost be measurable and at most $T + V$,
and let the acceptance set $A = \{w \mid \mathrm{verify}(\mathrm{propose}(w)) = \mathrm{true}\}$ be
measurable with $q \le \mu(A)$ for some $q > 0$. Then almost surely some round is accepted and the
proposal of the first accepted round is correct, `retryWork` is measurable, and its expectation is
at most $(T + V)/q$. The cost may depend on the proposal. -/
theorem verified_restart {Ω β : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (propose : Ω → β) (verify : β → Bool) (correct : β → Prop)
    (hs : ∀ a, verify a = true → correct a) (cost : Ω → ℝ≥0∞) (hm : Measurable cost)
    (T V q : ℝ≥0) (hq : 0 < q) (hc : ∀ w, cost w ≤ (T : ℝ≥0∞) + V)
    (hA : MeasurableSet {w | verify (propose w) = true})
    (hp : (q : ℝ≥0∞) ≤ μ {w | verify (propose w) = true}) :
    let A := {w | verify (propose w) = true}
    let law := Measure.infinitePi (fun _ : ℕ ↦ μ)
    (∀ᵐ b ∂law, ∃ hit : ∃ n, verify (propose (b n)) = true, correct (propose (b (Nat.find hit)))) ∧
      Measurable (retryWork A cost) ∧ (∫⁻ b, retryWork A cost b ∂law) ≤ ((T : ℝ≥0∞) + V) / q := by
  dsimp only
  refine ⟨?_, ?_, expected_retryWork_le μ hA cost T V q hq hp hc⟩
  · have hh : ∀ᵐ b ∂Measure.infinitePi (fun _ : ℕ ↦ μ), ∃ n, verify (propose (b n)) = true :=
      ae_iff.mpr (retry_eventually μ hA (lt_of_lt_of_le (by exact_mod_cast hq) hp))
    filter_upwards [hh] with b hb
    exact ⟨hb, verified_output propose verify correct hs b hb⟩
  · unfold retryWork
    have hterm (n : ℕ) : Measurable ((retryPrefix {w | verify (propose w) = true} n).indicator
        (fun b : ℕ → Ω ↦ cost (b n))) :=
      (hm.comp (measurable_pi_apply n)).indicator
        (MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ hA.compl)
    exact Measurable.tsum hterm

end Cslib.Algorithms.Lean.RandomizedConversion
