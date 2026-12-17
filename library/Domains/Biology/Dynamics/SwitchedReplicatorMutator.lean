/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.SwitchedReplicatorMutatorField
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Path
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Probability.BorelCantelli
public import Mathlib.Probability.Process.HittingTime
import Mathlib.Probability.Independence.Integration
import MathlibExt.Probability.Distributions.ExponentialMoments
import Mathlib.Probability.Independence.InfinitePi
import MathlibExt.Probability.Distributions.CompetingExponentialClocks
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Recurrence and transience of the switched two-type replicator–mutator dynamic

The mutation rate of the two-type replicator–mutator field `Y_μ` (`field`) switches between `μ₁`
and `μ₂` according to a continuous-time Markov chain `r(t)` on two regimes, `0` for `μ₁` and `1`
for `μ₂`, which leaves the regime `0` at rate `q₁₂` and the regime `1` at rate `q₂₁`; between the
jumps of `r`, the type-1 frequency follows `x' = Y_{μ_{r(t)}}(x)`. The chain is built from i.i.d.
steps by `MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Path`: `switchingMeasure` is
the law of the steps, `regime` is `r(t)` and `switchedPath` is `x(t)`, from the initial frequency
`x₀` and the initial regime `i`.

`IsRegular`, `IsRecurrentWRT`, `IsPositiveRecurrentWRT` and `IsStochasticallyStable` adapt the
source's Definitions 1.2 and 1.4 to families of paths indexed by the initial condition.

## Main results

In the fixed-point configuration `IsFixedPointConfig`, where `a₁ < a₂ < a₃` are the zeros of
`Y_{μ₁}` and `â` is the zero of `Y_{μ₂}` in `[0, 1]`, and for all switching rates
`q₁₂, q₂₁ > 0`:

* `boundary_repulsion`: from `[0, a₁)` and from `(a₃, 1]` the hitting times of `a₁` and of `a₃`
  have finite expectation; almost surely `x(t)` tends neither to `a₁` nor to `a₃`; from `(0, 1)`
  the path stays in `(0, 1)`, and the family of paths is regular.
* `invariant_recurrent`: for `b₁ < b₂`, the interval `(a₁, â)` is invariant and its open
  subintervals are visited at arbitrarily large times; symmetrically `(â, a₃)` for `b₂ < b₁`.
* `transient_of_lt`: for `b₁ < b₂`, from every start `x(t) < a₂` for all large `t`.
* `positive_recurrent_of_lt`: for `b₁ < b₂`, from every start `x(t)` is in `(a₁, â)` for all
  large `t`, and the family of paths is positive recurrent with respect to each open
  subinterval of `(a₁, â)`.
* `symmetric_payoffs`: for `b₁ = b₂`, `â = a₂ = 1/2`; from `[0, 1/2)` the path stays below
  `1/2`, is in `(a₁, 1/2)` for all large `t` and in every `(c, 1/2)` at arbitrarily large
  times; symmetrically from `(1/2, 1]`.

## References

* A. Y. Vlasic, "Markovian Switching of Mutation Rates in Evolutionary Network Dynamics",
  International Game Theory Review 23(3) (2021) 2150001,
  https://doi.org/10.1142/S0219198921500018; numbering of arXiv:2005.00900v1 (the version read).
-/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Domains.Biology.Dynamics.SwitchedReplicatorMutator

/-! ### The switched process -/

-- The **rate matrix** `Q = [[-q₁₂, q₁₂], [q₂₁, -q₂₁]]` of the switching chain on the two
-- regimes, `0` for the mutation rate `μ₁` and `1` for `μ₂`: it leaves regime `0` at rate `q₁₂` and
-- regime `1` at rate `q₂₁`.
def rateMatrix (q₁₂ q₂₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![-q₁₂, q₁₂; q₂₁, -q₂₁]

-- For nonnegative rates, `rateMatrix` is a rate matrix.
theorem isRateMatrix_rateMatrix {q₁₂ q₂₁ : ℝ} (h₁ : 0 ≤ q₁₂) (h₂ : 0 ≤ q₂₁) :
    IsRateMatrix (rateMatrix q₁₂ q₂₁) where
  nonneg_of_ne := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [rateMatrix]
  sum_row := by
    intro i
    fin_cases i <;> simp [rateMatrix, Fin.sum_univ_two]

/-- **Law of the switching steps.** For rates `q₁₂, q₂₁ ≥ 0`, the law of i.i.d. steps, each a jump
map and an exponential clock of rate `1`: the construction `ProbabilityTheory.ctmcInputMeasure` for
the rate matrix `[[-q₁₂, q₁₂], [q₂₁, -q₂₁]]`. It is the zero measure when a rate is negative.

Source: introduced here, for the switching chain `r(t)` of A. Y. Vlasic, "Markovian Switching of
Mutation Rates in Evolutionary Network Dynamics", International Game Theory Review 23(3) (2021)
2150001, https://doi.org/10.1142/S0219198921500018; numbering of arXiv:2005.00900v1 (the version
read), Section 2.2, which is stated there as a continuous-time Markov chain on the states `1, 2`
with generator `Q = [[-q₁₂, q₁₂], [q₂₁, -q₂₁]]`. -/
noncomputable def switchingMeasure (q₁₂ q₂₁ : ℝ) : Measure (ℕ → (Fin 2 → Fin 2) × ℝ) :=
  if h : 0 ≤ q₁₂ ∧ 0 ≤ q₂₁ then ctmcInputMeasure (isRateMatrix_rateMatrix h.1 h.2) else 0

/-- **Regime of the switching chain.** The regime `r(t)` at time `t` of the switching chain with
rates `q₁₂, q₂₁`, started in the regime `i` and driven by the steps `ω`: the chain
`ProbabilityTheory.ctmcPath` at time `max t 0`. The regime `0` carries the mutation rate `μ₁` and
the regime `1` the rate `μ₂`.

Source: introduced here, for the chain `r(t)` of A. Y. Vlasic, "Markovian Switching of Mutation
Rates in Evolutionary Network Dynamics", International Game Theory Review 23(3) (2021) 2150001,
https://doi.org/10.1142/S0219198921500018; numbering of arXiv:2005.00900v1 (the version read),
Section 2.2, which is stated there on the states `1, 2`. -/
noncomputable def regime (q₁₂ q₂₁ : ℝ) (i : Fin 2) (ω : ℕ → (Fin 2 → Fin 2) × ℝ) (t : ℝ) : Fin 2 :=
  ctmcPath (rateMatrix q₁₂ q₂₁) i ω t.toNNReal

-- The type-1 frequency at the `n`-th jump of the switching chain: `x₀` at the start, and the
-- flow of the regime's field over each holding time.
noncomputable def stateAtJump (b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ : ℝ) (i : Fin 2)
    (ω : ℕ → (Fin 2 → Fin 2) × ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 => flow b₁ b₂ (![μ₁, μ₂] (ctmcJumpChain i ω n))
      (stateAtJump b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω n)
      (ctmcHoldingTime (rateMatrix q₁₂ q₂₁) i ω n).toReal

open Classical in
/-- **Switched replicator–mutator dynamic.** The type-1 frequency `x(t)` at time `t ≥ 0`, started at
`x₀` in the regime `i` and driven by the steps `ω`. Between the jumps `T_n ≤ t < T_{n+1}` of the
switching chain it follows the flow (`flow`) of `Y_{μ_k}`, for the regime `k` of that sojourn, from
its value at `T_n`; when `t` is past every jump time it is `x₀`. Its values at negative times carry
no meaning.

Source: introduced here, for the process `Y(t) = (x(t), r(t))` of A. Y. Vlasic, "Markovian Switching
of Mutation Rates in Evolutionary Network Dynamics", International Game Theory Review 23(3) (2021)
2150001, https://doi.org/10.1142/S0219198921500018; numbering of arXiv:2005.00900v1 (the version
read), Section 2.2, which is stated there by `x' = Y_{μ_{r(t)}}(x)` with `μ₁ < μ_c < μ₂`. -/
noncomputable def switchedPath (b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ : ℝ) (i : Fin 2)
    (ω : ℕ → (Fin 2 → Fin 2) × ℝ) (t : ℝ) : ℝ :=
  if h : ∃ n, ENNReal.ofReal t < ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω (n + 1) then
    flow b₁ b₂ (![μ₁, μ₂] (ctmcJumpChain i ω (Nat.find h)))
      (stateAtJump b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω (Nat.find h))
      (t - (ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω (Nat.find h)).toReal)
  else x₀

/-! ### The path between the jumps -/

section Deterministic

variable {b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ : ℝ} {i : Fin 2} {ω : ℕ → (Fin 2 → Fin 2) × ℝ}

private theorem rateMatrix_apply_self (q₁₂ q₂₁ : ℝ) (k : Fin 2) :
    rateMatrix q₁₂ q₂₁ k k = -![q₁₂, q₂₁] k := by
  fin_cases k <;> simp [rateMatrix]

private theorem rate_pos (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁) (k : Fin 2) : 0 < ![q₁₂, q₂₁] k := by
  fin_cases k <;> simpa

private theorem ctmcHoldingTime_rateMatrix (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁) (n : ℕ) :
    ctmcHoldingTime (rateMatrix q₁₂ q₂₁) i ω n =
      ENNReal.ofReal ((ω n).2 / ![q₁₂, q₂₁] (ctmcJumpChain i ω n)) := by
  simp only [ctmcHoldingTime, rateMatrix_apply_self, neg_neg, neg_eq_zero,
    (rate_pos h₁ h₂ _).ne', ite_false]

private theorem ctmcJumpTime_ne_top (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁) (n : ℕ) :
    ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω n ≠ ∞ :=
  ENNReal.sum_ne_top.2 fun k _ => by
    rw [ctmcHoldingTime_rateMatrix h₁ h₂]; exact ENNReal.ofReal_ne_top

private theorem jumpTime_succ (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁) (n : ℕ) :
    (ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω (n + 1)).toReal =
      (ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω n).toReal +
        (ctmcHoldingTime (rateMatrix q₁₂ q₂₁) i ω n).toReal := by
  have e : ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω (n + 1) =
      ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω n + ctmcHoldingTime (rateMatrix q₁₂ q₂₁) i ω n := by
    simp only [ctmcJumpTime, Finset.sum_range_succ]
  rw [e, ENNReal.toReal_add (ctmcJumpTime_ne_top h₁ h₂ n)
    (by rw [ctmcHoldingTime_rateMatrix h₁ h₂]; exact ENNReal.ofReal_ne_top)]

private theorem holdingTime_toReal_nonneg (n : ℕ) :
    0 ≤ (ctmcHoldingTime (rateMatrix q₁₂ q₂₁) i ω n).toReal := ENNReal.toReal_nonneg

private theorem jumpTime_toReal_mono (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁) :
    Monotone fun n => (ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω n).toReal :=
  monotone_nat_of_le_succ fun n => by
    rw [jumpTime_succ h₁ h₂]; linarith [holdingTime_toReal_nonneg (q₁₂ := q₁₂) (q₂₁ := q₂₁) (i := i)
      (ω := ω) n]

private theorem jumpTime_zero : (ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω 0).toReal = 0 := by
  simp [ctmcJumpTime]

private theorem mu_mem {μ₁ μ₂ : ℝ} (hμ₁ : μ₁ ∈ Icc (0 : ℝ) 1) (hμ₂ : μ₂ ∈ Icc (0 : ℝ) 1)
    (k : Fin 2) :
    ![μ₁, μ₂] k ∈ Icc (0 : ℝ) 1 := by
  fin_cases k <;> simpa

private theorem stateAtJump_mem (hμ₁ : μ₁ ∈ Icc (0 : ℝ) 1) (hμ₂ : μ₂ ∈ Icc (0 : ℝ) 1)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    stateAtJump b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω n ∈ Icc (0 : ℝ) 1 := by
  induction n with
  | zero => exact hx₀
  | succ n ih => exact flow_mem (mu_mem hμ₁ hμ₂ _) ih ENNReal.toReal_nonneg

-- Between the jumps `T_n ≤ t < T_{n+1}`, the path is the flow of the `n`-th regime from the
-- `n`-th state.
private theorem switchedPath_eq_flow (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁) {n : ℕ} {t : ℝ} (ht0 : 0 ≤ t)
    (hn₁ : (ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω n).toReal ≤ t)
    (hn₂ : t < (ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω (n + 1)).toReal) :
    switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω t =
      flow b₁ b₂ (![μ₁, μ₂] (ctmcJumpChain i ω n)) (stateAtJump b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω n)
        (t - (ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω n).toReal) := by
  classical
  have e₂ : ENNReal.ofReal t < ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω (n + 1) :=
    (ENNReal.ofReal_lt_iff_lt_toReal ht0 (ctmcJumpTime_ne_top h₁ h₂ _)).2 hn₂
  have e₁ : ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω n ≤ ENNReal.ofReal t :=
    (ENNReal.le_ofReal_iff_toReal_le (ctmcJumpTime_ne_top h₁ h₂ _) ht0).2 hn₁
  have h : ∃ n, ENNReal.ofReal t < ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω (n + 1) := ⟨n, e₂⟩
  have hfind : Nat.find h = n := by
    refine le_antisymm (Nat.find_min' h e₂) (not_lt.mp fun hlt => ?_)
    have := Nat.find_spec h
    have hmono := ctmcJumpTime_mono (Q := rateMatrix q₁₂ q₂₁) i ω (Nat.succ_le_of_lt hlt)
    exact absurd (lt_of_lt_of_le this hmono) (not_lt.mpr e₁)
  simp only [switchedPath, dite_eq_left_of_eq_true (eq_true h), hfind]

-- Between the jumps the regime is the `n`-th state of the jump chain.
private theorem regime_eq (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁) {n : ℕ} {t : ℝ} (ht0 : 0 ≤ t)
    (hn₁ : (ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω n).toReal ≤ t)
    (hn₂ : t < (ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω (n + 1)).toReal) :
    regime q₁₂ q₂₁ i ω t = ctmcJumpChain i ω n :=
  ctmcPath_eq_of_mem i ω
    ((ENNReal.le_ofReal_iff_toReal_le (ctmcJumpTime_ne_top h₁ h₂ _) ht0).2 hn₁)
    ((ENNReal.ofReal_lt_iff_lt_toReal ht0 (ctmcJumpTime_ne_top h₁ h₂ _)).2 hn₂)

-- The path at a time `t ≥ 0` before the explosion lies between some pair of consecutive jump
-- times.
private theorem exists_jumpTime_le_lt (_h₁ : 0 < q₁₂) (_h₂ : 0 < q₂₁)
    (htend : Tendsto (fun n => (ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω n).toReal) atTop atTop)
    {t : ℝ} (ht0 : 0 ≤ t) :
    ∃ n, (ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω n).toReal ≤ t ∧
      t < (ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω (n + 1)).toReal := by
  classical
  have hex : ∃ n, t < (ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω n).toReal :=
    (htend.eventually_gt_atTop t).exists
  set m := Nat.find hex
  have hm := Nat.find_spec hex
  have hm0 : m ≠ 0 := by
    intro h0
    have : t < (ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω m).toReal := hm
    rw [h0, jumpTime_zero] at this
    linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  refine ⟨k, not_lt.mp (Nat.find_min hex (by omega)), ?_⟩
  have : Nat.find hex = k + 1 := hk
  rw [← this]; exact hm

-- The path stays in `[0, 1]`.
private theorem switchedPath_mem (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁) (hμ₁ : μ₁ ∈ Icc (0 : ℝ) 1)
    (hμ₂ : μ₂ ∈ Icc (0 : ℝ) 1) (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht0 : 0 ≤ t) :
    switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω t ∈ Icc (0 : ℝ) 1 := by
  classical
  by_cases h : ∃ n, ENNReal.ofReal t < ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω (n + 1)
  · obtain ⟨n, hn⟩ := id h
    have e₂ := (ENNReal.ofReal_lt_iff_lt_toReal ht0 (ctmcJumpTime_ne_top h₁ h₂ _)).1
      (Nat.find_spec h)
    have hle : (ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω (Nat.find h)).toReal ≤ t := by
      rcases Nat.eq_zero_or_pos (Nat.find h) with h0 | hpos
      · rw [h0, jumpTime_zero]; exact ht0
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        have := Nat.find_min h (show k < Nat.find h by omega)
        push Not at this
        rw [hk]
        exact (ENNReal.le_ofReal_iff_toReal_le (ctmcJumpTime_ne_top h₁ h₂ _) ht0).1 this
    rw [switchedPath_eq_flow h₁ h₂ ht0 hle e₂]
    exact flow_mem (mu_mem hμ₁ hμ₂ _) (stateAtJump_mem hμ₁ hμ₂ hx₀ _) (by linarith)
  · simp only [switchedPath, dite_eq_right_of_eq_false (eq_false h)]
    exact hx₀

-- At the jump `T_{n+1}`, when it is later than `T_n`, the flow from the `n`-th state over the
-- holding time ends at the `(n + 1)`-th state, which is the path's value at `T_{n+1}`.
private theorem switchedPath_jumpTime (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁) (hμ₁ : μ₁ ∈ Icc (0 : ℝ) 1)
    (hμ₂ : μ₂ ∈ Icc (0 : ℝ) 1) (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) {n : ℕ}
    (hlt : (ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω n).toReal <
      (ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω (n + 1)).toReal) :
    switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω (ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω n).toReal =
      stateAtJump b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω n := by
  rw [switchedPath_eq_flow h₁ h₂ ENNReal.toReal_nonneg le_rfl hlt, sub_self,
    flow_zero (mu_mem hμ₁ hμ₂ _) (stateAtJump_mem hμ₁ hμ₂ hx₀ _)]

-- On `[T_n, T_{n+1}]` the path is the flow of the `n`-th regime, the endpoint included, when the
-- holding times are positive.
private theorem switchedPath_eq_flow_of_mem_Icc (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁) (hμ₁ : μ₁ ∈ Icc
    (0 : ℝ) 1)
    (hμ₂ : μ₂ ∈ Icc (0 : ℝ) 1) (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hpos : ∀ n, 0 < (ctmcHoldingTime (rateMatrix q₁₂ q₂₁) i ω n).toReal) {n : ℕ} {t : ℝ}
    (ht : t ∈ Icc (ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω n).toReal
      (ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω (n + 1)).toReal) :
    switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω t =
      flow b₁ b₂ (![μ₁, μ₂] (ctmcJumpChain i ω n)) (stateAtJump b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω n)
        (t - (ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω n).toReal) := by
  rcases ht.2.lt_or_eq with hlt | heq
  · exact switchedPath_eq_flow h₁ h₂ (ENNReal.toReal_nonneg.trans ht.1) ht.1 hlt
  · have hlt : (ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω (n + 1)).toReal <
        (ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω (n + 1 + 1)).toReal := by
      rw [jumpTime_succ h₁ h₂ (n + 1)]; linarith [hpos (n + 1)]
    rw [heq, switchedPath_jumpTime h₁ h₂ hμ₁ hμ₂ hx₀ hlt, jumpTime_succ h₁ h₂ n,
      add_sub_cancel_left]
    rfl

private theorem continuousOn_switchedPath_Icc (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁) (hμ₁ : μ₁ ∈ Icc
    (0 : ℝ) 1)
    (hμ₂ : μ₂ ∈ Icc (0 : ℝ) 1) (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hpos : ∀ n, 0 < (ctmcHoldingTime (rateMatrix q₁₂ q₂₁) i ω n).toReal) (n : ℕ) :
    ContinuousOn (switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω)
      (Icc (ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω n).toReal
        (ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω (n + 1)).toReal) := by
  set a := (ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω n).toReal
  have hf : ContinuousOn (fun t => flow b₁ b₂ (![μ₁, μ₂] (ctmcJumpChain i ω n))
      (stateAtJump b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω n) (t - a)) (Ici a) := by
    refine (continuousOn_flow (mu_mem hμ₁ hμ₂ _) (stateAtJump_mem hμ₁ hμ₂ hx₀ n)).comp
      (continuous_sub_right a).continuousOn fun t ht => ?_
    simp only [mem_Ici] at ht ⊢; linarith
  exact (hf.mono Icc_subset_Ici_self).congr fun t ht =>
    switchedPath_eq_flow_of_mem_Icc h₁ h₂ hμ₁ hμ₂ hx₀ hpos ht

-- **The path is continuous** on `[0, ∞)` when the holding times are positive and the jump
-- times tend to `∞`.
private theorem continuousOn_switchedPath (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁) (hμ₁ : μ₁ ∈ Icc (0 : ℝ) 1)
    (hμ₂ : μ₂ ∈ Icc (0 : ℝ) 1) (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hpos : ∀ n, 0 < (ctmcHoldingTime (rateMatrix q₁₂ q₂₁) i ω n).toReal)
    (htend : Tendsto (fun n => (ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω n).toReal) atTop atTop) :
    ContinuousOn (switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω) (Ici 0) := by
  set T := fun n => (ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω n).toReal with hT
  have hTs : ∀ n, T n < T (n + 1) := fun n => by
    simp only [hT]; rw [jumpTime_succ h₁ h₂ n]; linarith [hpos n]
  have hpiece := continuousOn_switchedPath_Icc (b₁ := b₁) (b₂ := b₂) h₁ h₂ hμ₁ hμ₂ hx₀ hpos
  intro t ht
  obtain ⟨n, hn₁, hn₂⟩ := exists_jumpTime_le_lt h₁ h₂ htend ht
  rcases Nat.eq_zero_or_pos n with h0 | hpos'
  · -- `0 ≤ t < T 1`
    subst h0
    have hmem : Icc (T 0) (T (0 + 1)) ∈ 𝓝[Ici 0] t := by
      have hT0 : T 0 = 0 := jumpTime_zero
      rw [hT0]
      exact mem_nhdsWithin.2 ⟨Iio (T 1), isOpen_Iio, hn₂, fun s hs => ⟨hs.2, le_of_lt hs.1⟩⟩
    exact ((hpiece 0).continuousWithinAt (by
      refine ⟨hn₁, hn₂.le⟩)).mono_of_mem_nhdsWithin hmem
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos'.ne'
    have hU : ContinuousOn (switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω)
        (Icc (T k) (T (k + 1)) ∪ Icc (T (k + 1)) (T (k + 1 + 1))) :=
      (hpiece k).union_of_isClosed (hpiece (k + 1)) isClosed_Icc isClosed_Icc
    have hmem : Icc (T k) (T (k + 1)) ∪ Icc (T (k + 1)) (T (k + 1 + 1)) ∈ 𝓝 t := by
      refine mem_of_superset (Ioo_mem_nhds (lt_of_lt_of_le (hTs k) hn₁) hn₂) fun s hs => ?_
      rcases le_or_gt s (T (k + 1)) with h | h
      · exact Or.inl ⟨hs.1.le, h⟩
      · exact Or.inr ⟨h.le, hs.2.le⟩
    exact (hU.continuousAt hmem).continuousWithinAt

private theorem stateAtJump_one_sub (hμ₁ : μ₁ ∈ Icc (0 : ℝ) 1) (hμ₂ : μ₂ ∈ Icc (0 : ℝ) 1)
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    stateAtJump b₂ b₁ μ₁ μ₂ q₁₂ q₂₁ (1 - x₀) i ω n =
      1 - stateAtJump b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [stateAtJump]
    rw [ih, flow_one_sub (mu_mem hμ₁ hμ₂ _) (stateAtJump_mem hμ₁ hμ₂ hx₀ n) ENNReal.toReal_nonneg]

-- **Exchanging the two types**: the path for the payoffs `(b₂, b₁)` from `1 - x₀` is `1 - x`.
private theorem switchedPath_one_sub (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁) (hμ₁ : μ₁ ∈ Icc (0 : ℝ) 1)
    (hμ₂ : μ₂ ∈ Icc (0 : ℝ) 1) (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht0 : 0 ≤ t) :
    switchedPath b₂ b₁ μ₁ μ₂ q₁₂ q₂₁ (1 - x₀) i ω t =
      1 - switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω t := by
  classical
  by_cases h : ∃ n, ENNReal.ofReal t < ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω (n + 1)
  · have hle : (ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω (Nat.find h)).toReal ≤ t := by
      rcases Nat.eq_zero_or_pos (Nat.find h) with h0 | hpos
      · rw [h0, jumpTime_zero]; exact ht0
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        have := Nat.find_min h (show k < Nat.find h by omega)
        push Not at this
        rw [hk]
        exact (ENNReal.le_ofReal_iff_toReal_le (ctmcJumpTime_ne_top h₁ h₂ _) ht0).1 this
    simp only [switchedPath, dite_eq_left_of_eq_true (eq_true h)]
    rw [stateAtJump_one_sub hμ₁ hμ₂ hx₀, flow_one_sub (mu_mem hμ₁ hμ₂ _)
      (stateAtJump_mem hμ₁ hμ₂ hx₀ _) (by linarith)]
  · simp only [switchedPath, dite_eq_right_of_eq_false (eq_false h)]

end Deterministic

/-! ### Almost sure properties of the steps -/

-- The jump map exchanging the two regimes.
def swapRegime : Fin 2 → Fin 2 := ![1, 0]

@[simp] private theorem swapRegime_swapRegime (k : Fin 2) : swapRegime (swapRegime k) = k := by
  fin_cases k <;> rfl

private theorem swapRegime_ne (k : Fin 2) : swapRegime k ≠ k := by
  fin_cases k <;> decide

-- The almost sure properties of the steps used below: every jump map exchanges the regimes,
-- every clock is positive, and the jump times tend to `∞`.
structure IsGoodPath (q₁₂ q₂₁ : ℝ) (i : Fin 2) (ω : ℕ → (Fin 2 → Fin 2) × ℝ) : Prop where
  swap : ∀ n, (ω n).1 = swapRegime
  pos : ∀ n, 0 < (ω n).2
  tendsto : Tendsto (fun n => (ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω n).toReal) atTop atTop

section Probability

variable {q₁₂ q₂₁ : ℝ} {i : Fin 2}

private theorem switchingMeasure_eq (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁) :
    switchingMeasure q₁₂ q₂₁ = ctmcInputMeasure (isRateMatrix_rateMatrix h₁.le h₂.le) := by
  simp only [switchingMeasure, dite_eq_left_of_eq_true (eq_true (And.intro h₁.le h₂.le))]

-- For positive rates the law of the switching steps is a probability measure.
instance (q₁₂ q₂₁ : ℝ) [Fact (0 < q₁₂)] [Fact (0 < q₂₁)] :
    IsProbabilityMeasure (switchingMeasure q₁₂ q₂₁) := by
  rw [switchingMeasure_eq Fact.out Fact.out]; infer_instance

private theorem isProbabilityMeasure_switchingMeasure (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁) :
    IsProbabilityMeasure (switchingMeasure q₁₂ q₂₁) := by
  rw [switchingMeasure_eq h₁ h₂]; infer_instance

private theorem ctmcJumpMatrix_rateMatrix (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁) (k j : Fin 2) :
    ctmcJumpMatrix (rateMatrix q₁₂ q₂₁) k j = if j = swapRegime k then 1 else 0 := by
  fin_cases k <;> fin_cases j <;>
    simp [ctmcJumpMatrix, rateMatrix, swapRegime, h₁.ne', h₂.ne', div_self]

-- Under the step law, the jump map exchanges the regimes almost surely.
private theorem ctmcStepMeasure_swap (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁) :
    ctmcStepMeasure (isRateMatrix_rateMatrix h₁.le h₂.le) {e | e.1 ≠ swapRegime} = 0 := by
  set hQ := isRateMatrix_rateMatrix h₁.le h₂.le
  have hpi : (Measure.pi fun k => (hQ.ctmcJumpPMF k).toMeasure) {swapRegime} = 1 := by
    have e : ({swapRegime} : Set (Fin 2 → Fin 2)) = Set.pi univ fun k => {swapRegime k} := by
      ext f; simp [funext_iff]
    rw [e, Measure.pi_pi]
    refine Finset.prod_eq_one fun k _ => ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp [IsRateMatrix.ctmcJumpPMF, ctmcJumpMatrix_rateMatrix h₁ h₂]
  have hset : {e : (Fin 2 → Fin 2) × ℝ | e.1 ≠ swapRegime} = ({swapRegime}ᶜ : Set _) ×ˢ univ := by
    ext e; simp
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [hset, ctmcStepMeasure, Measure.prod_prod, measure_compl (measurableSet_singleton _)
    (measure_ne_top _ _), hpi, measure_univ, tsub_self, zero_mul]

-- Under the step law, the clock is positive almost surely.
private theorem ctmcStepMeasure_clock_nonpos (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁) :
    ctmcStepMeasure (isRateMatrix_rateMatrix h₁.le h₂.le) {e | e.2 ≤ 0} = 0 := by
  set hQ := isRateMatrix_rateMatrix h₁.le h₂.le
  have hmap := hQ.ctmcStepMeasure_map_snd
  have hset : {e : (Fin 2 → Fin 2) × ℝ | e.2 ≤ 0} = Prod.snd ⁻¹' Iic 0 := rfl
  rw [hset, ← Measure.map_apply measurable_snd measurableSet_Iic, hmap]
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have h := expMeasure_real_Ioi_of_nonneg one_pos le_rfl (x := 0)
  simp only [mul_zero, neg_zero, Real.exp_zero] at h
  rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _), measure_univ]
  rw [measureReal_def, ENNReal.toReal_eq_one_iff] at h
  rw [h, tsub_self]

-- Almost every sequence of steps is good.
theorem ae_isGoodPath (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁) (i : Fin 2) :
    ∀ᵐ ω ∂switchingMeasure q₁₂ q₂₁, IsGoodPath q₁₂ q₂₁ i ω := by
  set hQ := isRateMatrix_rateMatrix h₁.le h₂.le
  rw [switchingMeasure_eq h₁ h₂]
  have heval : ∀ n, (ctmcInputMeasure hQ).map (fun ω : ℕ → (Fin 2 → Fin 2) × ℝ => ω n) =
      ctmcStepMeasure hQ := fun n => Measure.infinitePi_map_eval _ n
  have hswap : ∀ᵐ ω ∂ctmcInputMeasure hQ, ∀ n, (ω n).1 = swapRegime := by
    rw [ae_all_iff]
    intro n
    rw [ae_iff]
    have := ctmcStepMeasure_swap h₁ h₂
    rw [← heval n, Measure.map_apply (measurable_pi_apply n)
      (measurableSet_eq_fun measurable_fst measurable_const).compl] at this
    simpa using this
  have hpos : ∀ᵐ ω ∂ctmcInputMeasure hQ, ∀ n, 0 < (ω n).2 := by
    rw [ae_all_iff]
    intro n
    rw [ae_iff]
    have := ctmcStepMeasure_clock_nonpos h₁ h₂
    rw [← heval n, Measure.map_apply (measurable_pi_apply n)
      (measurableSet_le measurable_snd measurable_const)] at this
    simpa using this
  filter_upwards [hswap, hpos, hQ.ae_tendsto_ctmcJumpTime i] with ω hω₁ hω₂ hω₃
  refine ⟨hω₁, hω₂, ?_⟩
  rw [tendsto_atTop]
  intro M
  have := (ENNReal.tendsto_nhds_top_iff_nnreal.1 hω₃) M.toNNReal
  filter_upwards [this] with n hn
  have hne := ctmcJumpTime_ne_top (i := i) (ω := ω) h₁ h₂ n
  have : (M.toNNReal : ℝ≥0∞).toReal < (ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω n).toReal :=
    (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top hne).2 hn
  simp only [ENNReal.coe_toReal, Real.coe_toNNReal'] at this
  exact (le_max_left M 0).trans this.le

end Probability

namespace IsGoodPath

variable {q₁₂ q₂₁ : ℝ} {i : Fin 2} {ω : ℕ → (Fin 2 → Fin 2) × ℝ} (hω : IsGoodPath q₁₂ q₂₁ i ω)
include hω

-- Along a good path the regimes alternate.
theorem jumpChain_eq (n : ℕ) : ctmcJumpChain i ω n = if Even n then i else swapRegime i := by
  induction n with
  | zero => simp [ctmcJumpChain]
  | succ n ih =>
    simp only [ctmcJumpChain, hω.swap n, ih, Nat.even_add_one]
    split_ifs <;> simp

-- Along a good path, the `n`-th holding time is the clock over the regime's rate.
theorem holdingTime_toReal (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁) (n : ℕ) :
    (ctmcHoldingTime (rateMatrix q₁₂ q₂₁) i ω n).toReal =
      (ω n).2 / ![q₁₂, q₂₁] (ctmcJumpChain i ω n) := by
  rw [ctmcHoldingTime_rateMatrix h₁ h₂, ENNReal.toReal_ofReal
    (div_nonneg (hω.pos n).le (rate_pos h₁ h₂ _).le)]

-- Along a good path every holding time is positive.
theorem holdingTime_pos (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁) (n : ℕ) :
    0 < (ctmcHoldingTime (rateMatrix q₁₂ q₂₁) i ω n).toReal := by
  rw [hω.holdingTime_toReal h₁ h₂]
  exact div_pos (hω.pos n) (rate_pos h₁ h₂ _)

end IsGoodPath

section Sojourns

variable {q₁₂ q₂₁ : ℝ}

-- **Long sojourns recur.** Almost surely, for every regime `k` and duration `D`, the switching
-- chain spends at least `D` in regime `k` at infinitely many of its visits.
private theorem ae_frequently_long (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁) (i k : Fin 2) (D : ℝ) :
    ∀ᵐ ω ∂switchingMeasure q₁₂ q₂₁, ∀ N, ∃ n, N ≤ n ∧ ctmcJumpChain i ω n = k ∧
      D ≤ (ctmcHoldingTime (rateMatrix q₁₂ q₂₁) i ω n).toReal := by
  set hQ := isRateMatrix_rateMatrix h₁.le h₂.le
  set p : ℕ := if k = i then 0 else 1
  set c := ![q₁₂, q₂₁] k * D
  set A : ℕ → Set (ℕ → (Fin 2 → Fin 2) × ℝ) := fun m => {ω | c ≤ (ω (2 * m + p)).2}
  have hAm : ∀ m, MeasurableSet (A m) := fun m =>
    measurableSet_le measurable_const (measurable_snd.comp (measurable_pi_apply _))
  have hind : iIndepSet A (ctmcInputMeasure hQ) := by
    have hX := iIndepFun_infinitePi (P := fun _ : ℕ => ctmcStepMeasure hQ)
      (X := fun _ x => x) (fun _ => measurable_id)
    have hg : Function.Injective fun m : ℕ => 2 * m + p := fun a b hab => by
      simp only at hab; omega
    have hX' := hX.precomp hg
    rw [iIndepSet_iff_meas_biInter hAm]
    intro S
    exact hX'.meas_biInter fun m _ =>
      ⟨{e | c ≤ e.2}, measurableSet_le measurable_const measurable_snd, rfl⟩
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  set ε := ENNReal.ofReal (Real.exp (-(max c 0)))
  have hε : ε ≠ 0 := by simp [ε, Real.exp_pos]
  have hAε : ∀ m, ε ≤ ctmcInputMeasure hQ (A m) := by
    intro m
    have hmap : (ctmcInputMeasure hQ).map (fun ω : ℕ → (Fin 2 → Fin 2) × ℝ => ω (2 * m + p)) =
        ctmcStepMeasure hQ := Measure.infinitePi_map_eval _ _
    have hS : MeasurableSet {e : (Fin 2 → Fin 2) × ℝ | c ≤ e.2} :=
      measurableSet_le measurable_const measurable_snd
    have h1 : ctmcInputMeasure hQ (A m) = ctmcStepMeasure hQ {e | c ≤ e.2} := by
      rw [← hmap, Measure.map_apply (measurable_pi_apply (2 * m + p)) hS]; rfl
    rw [h1]
    have hsnd : {e : (Fin 2 → Fin 2) × ℝ | c ≤ e.2} = Prod.snd ⁻¹' Ici c := rfl
    rw [hsnd, ← Measure.map_apply measurable_snd measurableSet_Ici, hQ.ctmcStepMeasure_map_snd]
    have h := expMeasure_real_Ioi_of_nonneg one_pos (le_max_right c 0)
    rw [one_mul] at h
    calc ε = ENNReal.ofReal (Real.exp (-(max c 0))) := rfl
      _ = expMeasure 1 (Ioi (max c 0)) := by
          rw [← h, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ expMeasure 1 (Ici c) := measure_mono fun x hx => (le_max_left c 0).trans (le_of_lt hx)
  have hsum : ∑' m, ctmcInputMeasure hQ (A m) = ∞ :=
    top_le_iff.1 ((ENNReal.tsum_const_eq_top_of_ne_zero hε).symm.le.trans (tsum_le_tsum hAε))
  have hlim : ∀ᵐ ω ∂ctmcInputMeasure hQ, ω ∈ limsup A atTop := by
    rw [ae_iff]
    have hmeas := MeasurableSet.measurableSet_limsup hAm
    rw [show {ω | ¬ω ∈ limsup A atTop} = (limsup A atTop)ᶜ from rfl,
      measure_compl hmeas (measure_ne_top _ _), measure_univ, measure_limsup_eq_one hAm hind hsum,
      tsub_self]
  have hg := ae_isGoodPath h₁ h₂ i
  rw [switchingMeasure_eq h₁ h₂] at hg ⊢
  filter_upwards [hlim, hg] with ω hω hgood
  intro N
  rw [mem_limsup_iff_frequently_mem] at hω
  obtain ⟨m, hmN, hmA⟩ := Filter.frequently_atTop.1 hω N
  refine ⟨2 * m + p, by omega, ?_, ?_⟩
  · rw [hgood.jumpChain_eq]
    by_cases hki : k = i
    · simp [p, hki]
    · have hp : p = 1 := by simp [p, hki]
      have hk : k = swapRegime i := by
        fin_cases k <;> fin_cases i <;> simp_all [swapRegime]
      rw [hp, ite_eq_right_iff.2 (fun h => absurd h
        (by rw [Nat.not_even_iff_odd]; exact ⟨m, by ring⟩)), hk]
  · have hkey : ctmcJumpChain i ω (2 * m + p) = k := by
      rw [hgood.jumpChain_eq]
      by_cases hki : k = i
      · simp [p, hki]
      · have hp : p = 1 := by simp [p, hki]
        have hk : k = swapRegime i := by
          fin_cases k <;> fin_cases i <;> simp_all [swapRegime]
        rw [hp, ite_eq_right_iff.2 (fun h => absurd h
        (by rw [Nat.not_even_iff_odd]; exact ⟨m, by ring⟩)), hk]
    rw [hgood.holdingTime_toReal h₁ h₂, hkey, le_div_iff₀ (rate_pos h₁ h₂ k), mul_comm]
    exact hmA

end Sojourns

/-! ### The regime flows in the fixed-point configuration -/

-- A continuous positive function on `[p, q]` has a positive lower bound there.
private theorem exists_pos_le_of_pos {F : ℝ → ℝ} (hF : Continuous F) {p q : ℝ}
    (hpos : ∀ v ∈ Icc p q, 0 < F v) : ∃ c, 0 < c ∧ ∀ v ∈ Icc p q, c ≤ F v := by
  rcases (Icc p q).eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, fun v hv => by rw [he] at hv; exact absurd hv (notMem_empty v)⟩
  · obtain ⟨v₀, hv₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hF.continuousOn
    exact ⟨F v₀, hpos v₀ hv₀, fun v hv => hmin hv⟩

namespace IsFixedPointConfig

variable {b₁ b₂ μ₁ μ₂ a₁ a₂ a₃ â : ℝ} (h : IsFixedPointConfig b₁ b₂ μ₁ μ₂ a₁ a₂ a₃ â)
include h

private theorem μ₁_mem : μ₁ ∈ Icc (0 : ℝ) 1 := ⟨h.μ₁_nonneg, (h.μ₁_lt_μ₂.trans_le h.μ₂_le_one).le⟩

private theorem μ₂_mem : μ₂ ∈ Icc (0 : ℝ) 1 := ⟨h.μ₂_pos.le, h.μ₂_le_one⟩

-- Below the critical rate, the flow from `(a₁, a₂)` decreases and stays above `a₁`.
private theorem flow_μ₁_mem_of_mem_Ioo₁₂ {y : ℝ} (hy₁ : a₁ < y) (hy₂ : y < a₂) {s : ℝ}
    (hs : 0 ≤ s) :
    a₁ < flow b₁ b₂ μ₁ y s ∧ flow b₁ b₂ μ₁ y s ≤ y := by
  have hy : y ∈ Icc (0 : ℝ) 1 := ⟨h.a₁_nonneg.trans hy₁.le, hy₂.le.trans h.a₂_mem.2⟩
  have hneg : ∀ w ∈ Ioc a₁ y, field b₁ b₂ μ₁ w < 0 := fun w hw =>
    h.field_μ₁_neg_of_mem_Ioo₁₂ hw.1 (hw.2.trans_lt hy₂)
  exact ⟨lt_flow h.μ₁_mem hy hy₁ h.a₁_nonneg h.field_a₁ hneg hs,
    ((flow_antitoneOn h.μ₁_mem hy hy₁.le h.field_a₁ hneg).2 s hs).2⟩

-- Below the critical rate, the flow from `[0, a₁]` stays in `[y, a₁]`.
private theorem flow_μ₁_mem_of_le_a₁ {y : ℝ} (hy0 : 0 ≤ y) (hy₁ : y ≤ a₁) {s : ℝ} (hs : 0 ≤ s) :
    y ≤ flow b₁ b₂ μ₁ y s ∧ flow b₁ b₂ μ₁ y s ≤ a₁ := by
  have hy : y ∈ Icc (0 : ℝ) 1 := ⟨hy0, hy₁.trans h.a₁_mem.2⟩
  exact (flow_monotoneOn h.μ₁_mem hy hy₁ h.field_a₁
    (fun w hw => h.field_μ₁_pos_of_lt_a₁ hw.2)).2 s hs

-- Above the critical rate, the flow from `[0, â)` increases and stays below `â`.
private theorem flow_μ₂_mem_of_lt_hat {y : ℝ} (hy0 : 0 ≤ y) (hy : y < â) {s : ℝ} (hs : 0 ≤ s) :
    y ≤ flow b₁ b₂ μ₂ y s ∧ flow b₁ b₂ μ₂ y s < â := by
  have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hy0, hy.le.trans h.hat_mem.2⟩
  have hpos : ∀ w ∈ Ico y â, 0 < field b₁ b₂ μ₂ w := fun w hw =>
    h.field_μ₂_pos_of_lt_hat (hy0.trans hw.1) hw.2
  exact ⟨((flow_monotoneOn h.μ₂_mem hy' hy.le h.field_hat hpos).2 s hs).1,
    flow_lt h.μ₂_mem hy' hy h.hat_mem.2 h.field_hat hpos hs⟩

-- Above the critical rate, the flow from `[â, 1]` stays in `[â, y]`.
private theorem flow_μ₂_mem_of_hat_le {y : ℝ} (hy : â ≤ y) (hy1 : y ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    â ≤ flow b₁ b₂ μ₂ y s ∧ flow b₁ b₂ μ₂ y s ≤ y := by
  have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨h.hat_mem.1.trans hy, hy1⟩
  exact (flow_antitoneOn h.μ₂_mem hy' hy h.field_hat
    (fun w hw => h.field_μ₂_neg_of_hat_lt hw.1 (hw.2.trans hy1))).2 s hs

-- Above the critical rate, the flow from `[0, â)` passes any `w < â` within a time that does not
-- depend on the start.
private theorem exists_le_flow_μ₂ {w : ℝ} (hw : w < â) :
    ∃ D, 0 ≤ D ∧ ∀ y ∈ Ico (0 : ℝ) â, ∀ s, D ≤ s → w ≤ flow b₁ b₂ μ₂ y s := by
  obtain ⟨c, hc, hcw⟩ := exists_pos_le_of_pos (continuous_field b₁ b₂ μ₂) (p := 0) (q := w)
    fun v hv => h.field_μ₂_pos_of_lt_hat hv.1 (hv.2.trans_lt hw)
  refine ⟨max w 0 / c, div_nonneg (le_max_right _ _) hc.le, fun y hy s hs => ?_⟩
  have hs0 : 0 ≤ s := (div_nonneg (le_max_right _ _) hc.le).trans hs
  have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1, hy.2.le.trans h.hat_mem.2⟩
  rcases le_or_gt w y with hwy | hyw
  · exact hwy.trans (h.flow_μ₂_mem_of_lt_hat hy.1 hy.2 hs0).1
  · refine le_flow h.μ₂_mem hy' hy.2.le h.field_hat
      (fun v hv => h.field_μ₂_pos_of_lt_hat (hy.1.trans hv.1) hv.2) hc
      (fun v hv => hcw v ⟨hy.1.trans hv.1, hv.2⟩) hs0 ?_
    refine le_trans ?_ hs
    gcongr
    linarith [hy.1, le_max_left w 0]

-- Above the critical rate, the flow from `[â, 1]` passes below any `w > â` within a time that
-- does not depend on the start.
private theorem exists_flow_μ₂_le {w : ℝ} (hw : â < w) :
    ∃ D, 0 ≤ D ∧ ∀ y ∈ Icc â 1, ∀ s, D ≤ s → flow b₁ b₂ μ₂ y s ≤ w := by
  obtain ⟨c, hc, hcw⟩ := exists_pos_le_of_pos (continuous_field b₁ b₂ μ₂).neg (p := w) (q := 1)
    fun v hv => by
      have := h.field_μ₂_neg_of_hat_lt (hw.trans_le hv.1) hv.2; simp only [Pi.neg_apply]; linarith
  refine ⟨1 / c, div_nonneg zero_le_one hc.le, fun y hy s hs => ?_⟩
  have hs0 : 0 ≤ s := (div_nonneg zero_le_one hc.le).trans hs
  have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨h.hat_mem.1.trans hy.1, hy.2⟩
  rcases le_or_gt y w with hyw | hwy
  · exact (h.flow_μ₂_mem_of_hat_le hy.1 hy.2 hs0).2.trans hyw
  · refine flow_le h.μ₂_mem hy' hy.1 h.field_hat
      (fun v hv => h.field_μ₂_neg_of_hat_lt hv.1 (hv.2.trans hy.2)) hc
      (fun v hv => by
        have := hcw v ⟨hv.1, hv.2.trans hy.2⟩; simp only [Pi.neg_apply] at this; linarith) hs0 ?_
    refine le_trans ?_ hs
    gcongr
    linarith [hy.2, hw.le, h.hat_mem.1]

-- Below the critical rate, the flow from `(a₁, v]`, for `v < a₂`, passes below any `w > a₁`
-- within a time that does not depend on the start.
private theorem exists_flow_μ₁_le {w v : ℝ} (hw : a₁ < w) (hv : v < a₂) :
    ∃ D, 0 ≤ D ∧ ∀ y ∈ Ioc a₁ v, ∀ s, D ≤ s → flow b₁ b₂ μ₁ y s ≤ w := by
  obtain ⟨c, hc, hcw⟩ := exists_pos_le_of_pos (continuous_field b₁ b₂ μ₁).neg (p := w) (q := v)
    fun u hu => by
      have := h.field_μ₁_neg_of_mem_Ioo₁₂ (hw.trans_le hu.1) (hu.2.trans_lt hv)
      simp only [Pi.neg_apply]; linarith
  refine ⟨1 / c, div_nonneg zero_le_one hc.le, fun y hy s hs => ?_⟩
  have hs0 : 0 ≤ s := (div_nonneg zero_le_one hc.le).trans hs
  have hy' : y ∈ Icc (0 : ℝ) 1 :=
    ⟨h.a₁_nonneg.trans hy.1.le, hy.2.trans (hv.le.trans h.a₂_mem.2)⟩
  rcases le_or_gt y w with hyw | hwy
  · exact (h.flow_μ₁_mem_of_mem_Ioo₁₂ hy.1 (hy.2.trans_lt hv) hs0).2.trans hyw
  · refine flow_le h.μ₁_mem hy' hy.1.le h.field_a₁
      (fun u hu => h.field_μ₁_neg_of_mem_Ioo₁₂ hu.1 (hu.2.trans_lt (hy.2.trans_lt hv))) hc
      (fun u hu => by
        have := hcw u ⟨hu.1, hu.2.trans hy.2⟩; simp only [Pi.neg_apply] at this; linarith) hs0 ?_
    refine le_trans ?_ hs
    gcongr
    linarith [hy.2, hv, h.a₂_mem.2, hw, h.a₁_nonneg]

end IsFixedPointConfig

/-! ### Almost sure long sojourns of every length -/

-- The almost sure properties of the steps used below, with long sojourns of every integer
-- length in each regime.
structure IsGoodPath' (q₁₂ q₂₁ : ℝ) (i : Fin 2) (ω : ℕ → (Fin 2 → Fin 2) × ℝ) : Prop
    extends IsGoodPath q₁₂ q₂₁ i ω where
  long : ∀ k : Fin 2, ∀ D : ℕ, ∀ N, ∃ n, N ≤ n ∧ ctmcJumpChain i ω n = k ∧
    (D : ℝ) ≤ (ctmcHoldingTime (rateMatrix q₁₂ q₂₁) i ω n).toReal

-- Almost every sequence of steps is good with long sojourns of every length.
theorem ae_isGoodPath' {q₁₂ q₂₁ : ℝ} (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁) (i : Fin 2) :
    ∀ᵐ ω ∂switchingMeasure q₁₂ q₂₁, IsGoodPath' q₁₂ q₂₁ i ω := by
  have hl : ∀ᵐ ω ∂switchingMeasure q₁₂ q₂₁, ∀ k : Fin 2, ∀ D : ℕ, ∀ N, ∃ n, N ≤ n ∧
      ctmcJumpChain i ω n = k ∧ (D : ℝ) ≤ (ctmcHoldingTime (rateMatrix q₁₂ q₂₁) i ω n).toReal := by
    rw [ae_all_iff]; intro k
    rw [ae_all_iff]; intro D
    exact ae_frequently_long h₁ h₂ i k D
  filter_upwards [ae_isGoodPath h₁ h₂ i, hl] with ω hω hω' using ⟨hω, hω'⟩

-- Along such a path each regime has sojourns of every real length at late jumps.
theorem IsGoodPath'.long_real {q₁₂ q₂₁ : ℝ} {i : Fin 2} {ω : ℕ → (Fin 2 → Fin 2) × ℝ}
    (hω : IsGoodPath' q₁₂ q₂₁ i ω) (k : Fin 2) (D : ℝ) (N : ℕ) :
    ∃ n, N ≤ n ∧ ctmcJumpChain i ω n = k ∧
      D ≤ (ctmcHoldingTime (rateMatrix q₁₂ q₂₁) i ω n).toReal := by
  obtain ⟨n, hn, hk, hD⟩ := hω.long k ⌈D⌉₊ N
  exact ⟨n, hn, hk, (Nat.le_ceil D).trans hD⟩

/-! ### The path in invariant sets -/

section Invariant

variable {b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ : ℝ} {i : Fin 2} {ω : ℕ → (Fin 2 → Fin 2) × ℝ}

-- If both regime flows keep a set `I`, the states at the jumps stay in `I` once they enter it.
private theorem stateAtJump_mem_of_invariant {I : Set ℝ}
    (hI : ∀ k y, y ∈ I → ∀ s, 0 ≤ s → flow b₁ b₂ (![μ₁, μ₂] k) y s ∈ I) {n : ℕ}
    (hn : stateAtJump b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω n ∈ I) {m : ℕ} (hm : n ≤ m) :
    stateAtJump b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω m ∈ I := by
  induction m, hm using Nat.le_induction with
  | base => exact hn
  | succ m _ ih => exact hI _ _ ih _ ENNReal.toReal_nonneg

-- If both regime flows keep a set `I`, the path stays in `I` from the jump at which it enters.
private theorem switchedPath_mem_of_invariant (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁)
    (htend : Tendsto (fun n => (ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω n).toReal) atTop atTop)
    {I : Set ℝ} (hI : ∀ k y, y ∈ I → ∀ s, 0 ≤ s → flow b₁ b₂ (![μ₁, μ₂] k) y s ∈ I) {n : ℕ}
    (hn : stateAtJump b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω n ∈ I) {t : ℝ}
    (ht : (ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω n).toReal ≤ t) :
    switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω t ∈ I := by
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg.trans ht
  obtain ⟨m, hm₁, hm₂⟩ := exists_jumpTime_le_lt h₁ h₂ htend ht0
  have hnm : n ≤ m := by
    by_contra hlt
    push Not at hlt
    have := jumpTime_toReal_mono (i := i) (ω := ω) h₁ h₂ (Nat.succ_le_of_lt hlt)
    linarith
  rw [switchedPath_eq_flow h₁ h₂ ht0 hm₁ hm₂]
  exact hI _ _ (stateAtJump_mem_of_invariant hI hn hnm) _ (by linarith)

end Invariant

/-! ### Trapping, recurrence and instability along good paths -/

private theorem fin_two_cases (k : Fin 2) : k = 0 ∨ k = 1 := by fin_cases k <;> simp

namespace IsFixedPointConfig

variable {b₁ b₂ μ₁ μ₂ a₁ a₂ a₃ â q₁₂ q₂₁ x₀ : ℝ} {i : Fin 2} {ω : ℕ → (Fin 2 → Fin 2) × ℝ}
  (h : IsFixedPointConfig b₁ b₂ μ₁ μ₂ a₁ a₂ a₃ â)
include h

-- Both regime flows keep `(a₁, â)` when `â ≤ a₂`.
private theorem flow_mem_Ioo_a₁_hat (hâ : â ≤ a₂) (k : Fin 2) (y : ℝ) (hy : y ∈ Ioo a₁ â) (s : ℝ)
    (hs : 0 ≤ s) : flow b₁ b₂ (![μ₁, μ₂] k) y s ∈ Ioo a₁ â := by
  rcases fin_two_cases k with rfl | rfl
  · have := h.flow_μ₁_mem_of_mem_Ioo₁₂ hy.1 (hy.2.trans_le hâ) hs
    exact ⟨this.1, this.2.trans_lt hy.2⟩
  · have := h.flow_μ₂_mem_of_lt_hat (h.a₁_nonneg.trans hy.1.le) hy.2 hs
    exact ⟨hy.1.trans_le this.1, this.2⟩

-- Both regime flows keep `[0, â)` when `â ≤ a₂`.
private theorem flow_mem_Ico_zero_hat (hâ : â ≤ a₂) (k : Fin 2) (y : ℝ) (hy : y ∈ Ico 0 â) (s : ℝ)
    (hs : 0 ≤ s) : flow b₁ b₂ (![μ₁, μ₂] k) y s ∈ Ico 0 â := by
  rcases fin_two_cases k with rfl | rfl
  · rcases le_or_gt y a₁ with hya | hya
    · have := h.flow_μ₁_mem_of_le_a₁ hy.1 hya hs
      exact ⟨hy.1.trans this.1, this.2.trans_lt h.a₁_lt_hat⟩
    · have := h.flow_μ₁_mem_of_mem_Ioo₁₂ hya (hy.2.trans_le hâ) hs
      exact ⟨h.a₁_nonneg.trans this.1.le, this.2.trans_lt hy.2⟩
  · have := h.flow_μ₂_mem_of_lt_hat hy.1 hy.2 hs
    exact ⟨hy.1.trans this.1, this.2⟩

-- Both regime flows keep `(a₁, 1]`.
private theorem flow_mem_Ioc_a₁_one (k : Fin 2) (y : ℝ) (hy : y ∈ Ioc a₁ 1) (s : ℝ) (hs : 0 ≤ s) :
    flow b₁ b₂ (![μ₁, μ₂] k) y s ∈ Ioc a₁ 1 := by
  have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨h.a₁_nonneg.trans hy.1.le, hy.2⟩
  rcases fin_two_cases k with rfl | rfl
  · refine ⟨?_, (flow_mem h.μ₁_mem hy' hs).2⟩
    rcases lt_trichotomy y a₂ with hya | hya | hya
    · exact (h.flow_μ₁_mem_of_mem_Ioo₁₂ hy.1 hya hs).1
    · simp only [Matrix.cons_val_zero]
      rw [hya, flow_eq_self_of_field_eq_zero h.μ₁_mem h.a₂_mem h.field_a₂ hs]
      exact h.a₁_lt_a₂
    · rcases lt_or_ge y a₃ with hy3 | hy3
      · have := ((flow_monotoneOn h.μ₁_mem hy' hy3.le h.field_a₃
          (fun w hw => h.field_μ₁_pos_of_mem_Ioo₂₃ (hya.trans_le hw.1) hw.2)).2 s hs).1
        exact hy.1.trans_le this
      · have := ((flow_antitoneOn h.μ₁_mem hy' hy3 h.field_a₃
          (fun w hw => h.field_μ₁_neg_of_a₃_lt hw.1)).2 s hs).1
        exact (h.a₁_lt_a₂.trans h.a₂_lt_a₃).trans_le this
  · refine ⟨?_, (flow_mem h.μ₂_mem hy' hs).2⟩
    rcases lt_or_ge y â with hyh | hyh
    · exact hy.1.trans_le (h.flow_μ₂_mem_of_lt_hat hy'.1 hyh hs).1
    · exact h.a₁_lt_hat.trans_le (h.flow_μ₂_mem_of_hat_le hyh hy.2 hs).1

-- Both regime flows keep `(0, 1)`.
private theorem flow_mem_Ioo_zero_one (k : Fin 2) (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) (s : ℝ)
    (hs : 0 ≤ s) :
    flow b₁ b₂ (![μ₁, μ₂] k) y s ∈ Ioo (0 : ℝ) 1 := by
  have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
  rcases fin_two_cases k with rfl | rfl
  · simp only [Matrix.cons_val_zero]
    rcases le_or_gt y a₁ with hya | hya
    · have := h.flow_μ₁_mem_of_le_a₁ hy.1.le hya hs
      exact ⟨hy.1.trans_le this.1, this.2.trans_lt (h.a₁_lt_a₂.trans_le h.a₂_mem.2)⟩
    · have hin := h.flow_mem_Ioc_a₁_one 0 y ⟨hya, hy.2.le⟩ s hs
      refine ⟨h.a₁_nonneg.trans_lt hin.1, ?_⟩
      rcases lt_trichotomy y a₂ with h2 | h2 | h2
      · exact (h.flow_μ₁_mem_of_mem_Ioo₁₂ hya h2 hs).2.trans_lt hy.2
      · rw [h2, flow_eq_self_of_field_eq_zero h.μ₁_mem h.a₂_mem h.field_a₂ hs]
        exact h.a₂_lt_a₃.trans_le h.a₃_le_one
      · rcases lt_or_ge y a₃ with hy3 | hy3
        · exact (flow_lt h.μ₁_mem hy' hy3 h.a₃_le_one h.field_a₃
            (fun w hw => h.field_μ₁_pos_of_mem_Ioo₂₃ (h2.trans_le hw.1) hw.2) hs).trans_le
            h.a₃_le_one
        · exact (((flow_antitoneOn h.μ₁_mem hy' hy3 h.field_a₃
            (fun w hw => h.field_μ₁_neg_of_a₃_lt hw.1)).2 s hs).2).trans_lt hy.2
  · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rcases lt_or_ge y â with hyh | hyh
    · have := h.flow_μ₂_mem_of_lt_hat hy.1.le hyh hs
      exact ⟨hy.1.trans_le this.1, this.2.trans h.hat_lt_one⟩
    · have := h.flow_μ₂_mem_of_hat_le hyh hy.2.le hs
      exact ⟨h.hat_pos.trans_le this.1, this.2.trans_lt hy.2⟩

end IsFixedPointConfig

private theorem stateAtJump_succ_of_regime {b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ : ℝ} {i : Fin 2}
    {ω : ℕ → (Fin 2 → Fin 2) × ℝ} {n : ℕ} {k : Fin 2} (hk : ctmcJumpChain i ω n = k) :
    stateAtJump b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω (n + 1) =
      flow b₁ b₂ (![μ₁, μ₂] k) (stateAtJump b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω n)
        (ctmcHoldingTime (rateMatrix q₁₂ q₂₁) i ω n).toReal := by
  simp only [stateAtJump, hk]

namespace IsFixedPointConfig

variable {b₁ b₂ μ₁ μ₂ a₁ a₂ a₃ â q₁₂ q₂₁ x₀ : ℝ} {i : Fin 2} {ω : ℕ → (Fin 2 → Fin 2) × ℝ}
  (h : IsFixedPointConfig b₁ b₂ μ₁ μ₂ a₁ a₂ a₃ â) (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁)
include h h₁ h₂

omit h₁ h₂ in
-- **Trapping in `(a₁, â)`** for `b₁ < b₂`: along a good path, from every start in `[0, 1]`, some
-- state at a jump lies in `(a₁, â)`.
private theorem exists_stateAtJump_mem_Ioo (hb : b₁ < b₂) (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hω : IsGoodPath' q₁₂ q₂₁ i ω) :
    ∃ n, stateAtJump b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω n ∈ Ioo a₁ â := by
  obtain ⟨ha1h, hha2⟩ := h.a₁_lt_hat_and_hat_lt_a₂ hb
  set v := (â + a₂) / 2
  have hv2 : v < a₂ := by simp only [v]; linarith
  have hhv : â < v := by simp only [v]; linarith
  set w := (a₁ + â) / 2
  have hw1 : a₁ < w := by simp only [w]; linarith
  have hwh : w < â := by simp only [w]; linarith
  obtain ⟨Du, -, hDu⟩ := h.exists_le_flow_μ₂ hwh
  obtain ⟨Dd, -, hDd⟩ := h.exists_flow_μ₂_le hhv
  obtain ⟨D₁, -, hD₁⟩ := h.exists_flow_μ₁_le hw1 hv2
  set Y := stateAtJump b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω with hY
  have hYmem : ∀ n, Y n ∈ Icc (0 : ℝ) 1 := stateAtJump_mem h.μ₁_mem h.μ₂_mem hx₀
  have hS0 : ∀ n, 0 ≤ (ctmcHoldingTime (rateMatrix q₁₂ q₂₁) i ω n).toReal :=
    fun n => ENNReal.toReal_nonneg
  obtain ⟨n₂, -, hk₂, hD₂⟩ := hω.long_real 1 (max Du Dd) 0
  set J := Ioc a₁ v
  have hJ2 : Y (n₂ + 1) ∈ J := by
    rw [hY, stateAtJump_succ_of_regime hk₂, ← hY]
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rcases lt_or_ge (Y n₂) â with hy | hy
    · have h1 := hDu (Y n₂) ⟨(hYmem n₂).1, hy⟩ _ ((le_max_left _ _).trans hD₂)
      have h2 := (h.flow_μ₂_mem_of_lt_hat (hYmem n₂).1 hy (hS0 n₂)).2
      exact ⟨hw1.trans_le h1, h2.le.trans hhv.le⟩
    · have h1 := hDd (Y n₂) ⟨hy, (hYmem n₂).2⟩ _ ((le_max_right _ _).trans hD₂)
      have h2 := (h.flow_μ₂_mem_of_hat_le hy (hYmem n₂).2 (hS0 n₂)).1
      exact ⟨ha1h.trans_le h2, h1⟩
  have hJ : ∀ k y, y ∈ J → ∀ s, 0 ≤ s → flow b₁ b₂ (![μ₁, μ₂] k) y s ∈ J := by
    intro k y hy s hs
    rcases fin_two_cases k with rfl | rfl
    · have := h.flow_μ₁_mem_of_mem_Ioo₁₂ hy.1 (hy.2.trans_lt hv2) hs
      exact ⟨this.1, this.2.trans hy.2⟩
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rcases lt_or_ge y â with hyh | hyh
      · have := h.flow_μ₂_mem_of_lt_hat (h.a₁_nonneg.trans hy.1.le) hyh hs
        exact ⟨hy.1.trans_le this.1, this.2.le.trans hhv.le⟩
      · have := h.flow_μ₂_mem_of_hat_le hyh (hy.2.trans (hv2.le.trans h.a₂_mem.2)) hs
        exact ⟨ha1h.trans_le this.1, this.2.trans hy.2⟩
  obtain ⟨n₁, hn₁, hk₁, hD₁'⟩ := hω.long_real 0 D₁ (n₂ + 1)
  have hYn₁ : Y n₁ ∈ J := stateAtJump_mem_of_invariant hJ hJ2 hn₁
  refine ⟨n₁ + 1, ?_⟩
  rw [hY, stateAtJump_succ_of_regime hk₁, ← hY]
  simp only [Matrix.cons_val_zero]
  have h1 := hD₁ (Y n₁) hYn₁ _ hD₁'
  have h2 := (h.flow_μ₁_mem_of_mem_Ioo₁₂ hYn₁.1 (hYn₁.2.trans_lt hv2) (hS0 n₁)).1
  exact ⟨h2, h1.trans_lt hwh⟩

-- **Recurrence in `(a₁, â)`** for `â < a₂`: along a good path that is in `(a₁, â)` from the
-- `n₀`-th jump on, the path visits every interval `(c, d)` with `a₁ ≤ c < d ≤ â` at arbitrarily
-- large times.
private theorem frequently_mem_Ioo (hha2 : â < a₂) (hx₀ : x₀ ∈ Icc (0 : ℝ) 1)
    (hω : IsGoodPath' q₁₂ q₂₁ i ω) {n₀ : ℕ}
    (hn₀ : stateAtJump b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω n₀ ∈ Ioo a₁ â) {c d : ℝ} (hc : a₁ ≤ c)
    (hcd : c < d) (hd : d ≤ â) (T₀ : ℝ) :
    ∃ t, T₀ ≤ t ∧ switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω t ∈ Ioo c d := by
  set c'' := c + (d - c) / 3
  set d'' := c + 2 * (d - c) / 3
  have hcc : c < c'' := by simp only [c'']; linarith
  have hcd'' : c'' < d'' := by simp only [c'', d'']; linarith
  have hdd : d'' < d := by simp only [d'']; linarith
  obtain ⟨Du, -, hDu⟩ := h.exists_le_flow_μ₂ (hdd.trans_le hd)
  obtain ⟨Dd, -, hDd⟩ := h.exists_flow_μ₁_le (hc.trans_lt hcc) hha2
  set Y := stateAtJump b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω with hY
  set T := fun n => (ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω n).toReal
  set X := switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω
  have hinv := h.flow_mem_Ioo_a₁_hat hha2.le
  obtain ⟨N, hN⟩ := (hω.tendsto.eventually_ge_atTop (max T₀ 0)).exists_forall_of_atTop
  obtain ⟨m, hm, hkm, hDm⟩ := hω.long_real 1 Du (max N n₀)
  obtain ⟨m', hm', hkm', hDm'⟩ := hω.long_real 0 Dd (max N n₀)
  have hYm : Y m ∈ Ioo a₁ â := stateAtJump_mem_of_invariant hinv hn₀ ((le_max_right _ _).trans hm)
  have hYm' : Y m' ∈ Ioo a₁ â :=
    stateAtJump_mem_of_invariant hinv hn₀ ((le_max_right _ _).trans hm')
  have hup : d'' ≤ Y (m + 1) := by
    rw [hY, stateAtJump_succ_of_regime hkm, ← hY]
    exact hDu (Y m) ⟨h.a₁_nonneg.trans hYm.1.le, hYm.2⟩ _ hDm
  have hdown : Y (m' + 1) ≤ c'' := by
    rw [hY, stateAtJump_succ_of_regime hkm', ← hY]
    exact hDd (Y m') ⟨hYm'.1, hYm'.2.le⟩ _ hDm'
  have hpos := hω.holdingTime_pos h₁ h₂
  have hjump : ∀ n, X (T n) = Y n := fun n =>
    switchedPath_jumpTime h₁ h₂ h.μ₁_mem h.μ₂_mem hx₀ (by
      rw [jumpTime_succ h₁ h₂ n]; linarith [hpos n])
  have hcont := continuousOn_switchedPath (b₁ := b₁) (b₂ := b₂) h₁ h₂ h.μ₁_mem h.μ₂_mem hx₀
    hpos hω.tendsto
  have hT₁ : max T₀ 0 ≤ T (m + 1) := hN _ (by omega)
  have hT₂ : max T₀ 0 ≤ T (m' + 1) := hN _ (by omega)
  set mid := (c'' + d'') / 2
  have hmid : mid ∈ Ioo c d := ⟨by simp only [mid]; linarith, by simp only [mid]; linarith⟩
  rcases le_total (T (m + 1)) (T (m' + 1)) with hle | hle
  · have hc' : ContinuousOn X (Icc (T (m + 1)) (T (m' + 1))) :=
      hcont.mono fun t ht => (le_max_right _ _).trans (hT₁.trans ht.1)
    have hv : mid ∈ Icc (X (T (m' + 1))) (X (T (m + 1))) := by
      rw [hjump, hjump]; exact ⟨by simp only [mid]; linarith, by simp only [mid]; linarith⟩
    obtain ⟨t, ht, hXt⟩ := intermediate_value_Icc' hle hc' hv
    exact ⟨t, (le_max_left _ _).trans (hT₁.trans ht.1), hXt ▸ hmid⟩
  · have hc' : ContinuousOn X (Icc (T (m' + 1)) (T (m + 1))) :=
      hcont.mono fun t ht => (le_max_right _ _).trans (hT₂.trans ht.1)
    have hv : mid ∈ Icc (X (T (m' + 1))) (X (T (m + 1))) := by
      rw [hjump, hjump]; exact ⟨by simp only [mid]; linarith, by simp only [mid]; linarith⟩
    obtain ⟨t, ht, hXt⟩ := intermediate_value_Icc hle hc' hv
    exact ⟨t, (le_max_left _ _).trans (hT₂.trans ht.1), hXt ▸ hmid⟩

-- **No convergence to `a₁`**: along a good path, the path does not tend to `a₁`.
private theorem not_tendsto_a₁ (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (hω : IsGoodPath' q₁₂ q₂₁ i ω) :
    ¬Tendsto (switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω) atTop (𝓝 a₁) := by
  intro hlim
  set w := (a₁ + â) / 2
  have hwh : w < â := by simp only [w]; linarith [h.a₁_lt_hat]
  have hw1 : a₁ < w := by simp only [w]; linarith [h.a₁_lt_hat]
  obtain ⟨D, -, hD⟩ := h.exists_le_flow_μ₂ hwh
  set Y := stateAtJump b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω with hY
  set T := fun n => (ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω n).toReal
  set X := switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω
  obtain ⟨T₀, hT₀⟩ := (eventually_atTop.1 (hlim.eventually (gt_mem_nhds hw1)))
  obtain ⟨N, hN⟩ := (hω.tendsto.eventually_ge_atTop (max T₀ 0)).exists_forall_of_atTop
  obtain ⟨m, hm, hkm, hDm⟩ := hω.long_real 1 D N
  have hpos := hω.holdingTime_pos h₁ h₂
  have hjump : ∀ n, X (T n) = Y n := fun n =>
    switchedPath_jumpTime h₁ h₂ h.μ₁_mem h.μ₂_mem hx₀ (by
      rw [jumpTime_succ h₁ h₂ n]; linarith [hpos n])
  have hTm : max T₀ 0 ≤ T m := hN m hm
  have hTm1 : max T₀ 0 ≤ T (m + 1) := hN (m + 1) (by omega)
  have hYm : Y m < w := by rw [← hjump]; exact hT₀ _ ((le_max_left _ _).trans hTm)
  have hYm1 : w ≤ Y (m + 1) := by
    rw [hY, stateAtJump_succ_of_regime hkm, ← hY]
    exact hD (Y m) ⟨(stateAtJump_mem h.μ₁_mem h.μ₂_mem hx₀ m).1, hYm.trans hwh⟩ _ hDm
  have := hT₀ _ ((le_max_left _ _).trans hTm1)
  rw [hjump] at this
  linarith

end IsFixedPointConfig

namespace IsFixedPointConfig

variable {b₁ b₂ μ₁ μ₂ a₁ a₂ a₃ â q₁₂ q₂₁ x₀ : ℝ} {i : Fin 2} {ω : ℕ → (Fin 2 → Fin 2) × ℝ}
  (h : IsFixedPointConfig b₁ b₂ μ₁ μ₂ a₁ a₂ a₃ â) (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁)
include h h₁ h₂

omit h₁ h₂ in
-- **Entering `(a₁, â)` from below** for `â ≤ a₂`: along a good path from `[0, â)`, some state at a
-- jump lies in `(a₁, â)`.
private theorem exists_stateAtJump_mem_Ioo_of_lt (hha2 : â ≤ a₂) (hx₀ : x₀ ∈ Ico (0 : ℝ) â)
    (hω : IsGoodPath' q₁₂ q₂₁ i ω) :
    ∃ n, stateAtJump b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω n ∈ Ioo a₁ â := by
  set w := (a₁ + â) / 2
  have hw1 : a₁ < w := by simp only [w]; linarith [h.a₁_lt_hat]
  have hwh : w < â := by simp only [w]; linarith [h.a₁_lt_hat]
  obtain ⟨D, -, hD⟩ := h.exists_le_flow_μ₂ hwh
  set Y := stateAtJump b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω with hY
  obtain ⟨n, -, hk, hDn⟩ := hω.long_real 1 D 0
  have hYn : Y n ∈ Ico (0 : ℝ) â :=
    stateAtJump_mem_of_invariant (h.flow_mem_Ico_zero_hat hha2)
      (show stateAtJump b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω 0 ∈ Ico (0 : ℝ) â from hx₀) (Nat.zero_le n)
  refine ⟨n + 1, ?_⟩
  rw [hY, stateAtJump_succ_of_regime hk, ← hY]
  exact ⟨hw1.trans_le (hD (Y n) hYn _ hDn),
    (h.flow_μ₂_mem_of_lt_hat hYn.1 hYn.2 ENNReal.toReal_nonneg).2⟩

-- **Visits next to `â`** for `â ≤ a₂`: along a good path from `[0, â)`, the path is in `(c, â)`
-- at arbitrarily large times, for every `c < â`.
private theorem frequently_mem_Ioo_hat (hha2 : â ≤ a₂) (hx₀ : x₀ ∈ Ico (0 : ℝ) â)
    (hω : IsGoodPath' q₁₂ q₂₁ i ω) {c : ℝ} (hc : c < â) (T₀ : ℝ) :
    ∃ t, T₀ ≤ t ∧ switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω t ∈ Ioo c â := by
  set c' := (c + â) / 2
  have hcc : c < c' := by simp only [c']; linarith
  have hch : c' < â := by simp only [c']; linarith
  obtain ⟨D, -, hD⟩ := h.exists_le_flow_μ₂ hch
  set Y := stateAtJump b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω with hY
  have hx₀' : x₀ ∈ Icc (0 : ℝ) 1 := ⟨hx₀.1, hx₀.2.le.trans h.hat_mem.2⟩
  obtain ⟨N, hN⟩ := (hω.tendsto.eventually_ge_atTop (max T₀ 0)).exists_forall_of_atTop
  obtain ⟨m, hm, hk, hDm⟩ := hω.long_real 1 D N
  have hYm : Y m ∈ Ico (0 : ℝ) â :=
    stateAtJump_mem_of_invariant (h.flow_mem_Ico_zero_hat hha2)
      (show stateAtJump b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω 0 ∈ Ico (0 : ℝ) â from hx₀) (Nat.zero_le m)
  have hpos := hω.holdingTime_pos h₁ h₂
  refine ⟨(ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω (m + 1)).toReal,
    (le_max_left _ _).trans (hN _ (by omega)), ?_⟩
  rw [switchedPath_jumpTime h₁ h₂ h.μ₁_mem h.μ₂_mem hx₀' (by
    rw [jumpTime_succ h₁ h₂ (m + 1)]; linarith [hpos (m + 1)])]
  rw [stateAtJump_succ_of_regime hk, ← hY]
  exact ⟨hcc.trans_le (hD (Y m) hYm _ hDm),
    (h.flow_μ₂_mem_of_lt_hat hYm.1 hYm.2 ENNReal.toReal_nonneg).2⟩

end IsFixedPointConfig

/-! ### Hitting times -/

-- The hitting time of `s` by `u` from time `0`, read as an extended nonnegative real.
private noncomputable def hitENN {Ω : Type*} (u : ℝ≥0 → Ω → ℝ) (s : Set ℝ) (ω : Ω) : ℝ≥0∞ :=
  hittingAfter u s 0 ω

-- Two processes that are in `s` and in `s'` at the same times hit them at the same time.
private theorem hittingAfter_congr {Ω : Type*} {u v : ℝ≥0 → Ω → ℝ} {s s' : Set ℝ} {ω : Ω}
    (h : ∀ r, u r ω ∈ s ↔ v r ω ∈ s') : hittingAfter u s 0 ω = hittingAfter v s' 0 ω := by
  have e : {i : ℝ≥0 | 0 ≤ i ∧ u i ω ∈ s} = {i | 0 ≤ i ∧ v i ω ∈ s'} :=
    Set.ext fun x => and_congr Iff.rfl (h x)
  have e' : (∃ j, 0 ≤ j ∧ u j ω ∈ s) ↔ (∃ j, 0 ≤ j ∧ v j ω ∈ s') :=
    exists_congr fun j => and_congr Iff.rfl (h j)
  unfold hittingAfter
  split_ifs with h1 h2 h2
  · rw [e]
  · exact absurd (e'.1 h1) h2
  · exact absurd (e'.2 h2) h1
  · rfl

namespace IsFixedPointConfig

variable {b₁ b₂ μ₁ μ₂ a₁ a₂ a₃ â q₁₂ q₂₁ x₀ : ℝ} {i : Fin 2} {ω : ℕ → (Fin 2 → Fin 2) × ℝ}
  (h : IsFixedPointConfig b₁ b₂ μ₁ μ₂ a₁ a₂ a₃ â) (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁)
include h h₁ h₂

-- From `[0, a₁)`, the path reaches `a₁` by the end of any sojourn above the critical rate that
-- is long enough for its flow to pass `a₁`.
private theorem hittingAfter_le_jumpTime (hx₀ : x₀ ∈ Ico (0 : ℝ) a₁)
    (hω : IsGoodPath' q₁₂ q₂₁ i ω) {D : ℝ}
    (hD : ∀ y ∈ Ico (0 : ℝ) â, ∀ s, D ≤ s → a₁ ≤ flow b₁ b₂ μ₂ y s) {n : ℕ}
    (hk : ctmcJumpChain i ω n = 1) (hDn : D ≤ (ctmcHoldingTime (rateMatrix q₁₂ q₂₁) i ω n).toReal) :
    hitENN (fun (u : ℝ≥0) ω' => switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω' u) {a₁} ω ≤
      ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω (n + 1) := by
  set Y := stateAtJump b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω with hY
  set T := fun n => (ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω n).toReal
  set X := switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω
  have hx₀' : x₀ ∈ Icc (0 : ℝ) 1 := ⟨hx₀.1, hx₀.2.le.trans h.a₁_mem.2⟩
  have hpos := hω.holdingTime_pos h₁ h₂
  have hjump : ∀ n, X (T n) = Y n := fun n =>
    switchedPath_jumpTime h₁ h₂ h.μ₁_mem h.μ₂_mem hx₀' (by
      rw [jumpTime_succ h₁ h₂ n]; linarith [hpos n])
  have hX0 : X 0 = x₀ := by
    have := hjump 0
    rwa [show T 0 = 0 from jumpTime_zero] at this
  obtain ⟨t', ht'0, ht'T, ht'⟩ : ∃ t', 0 ≤ t' ∧ t' ≤ T (n + 1) ∧ a₁ ≤ X t' := by
    have hYmem := stateAtJump_mem (b₁ := b₁) (b₂ := b₂) (q₁₂ := q₁₂) (q₂₁ := q₂₁) (i := i) (ω := ω)
      h.μ₁_mem h.μ₂_mem hx₀' n
    rcases lt_or_ge (Y n) â with hy | hy
    · refine ⟨T (n + 1), ENNReal.toReal_nonneg, le_rfl, ?_⟩
      rw [hjump, hY, stateAtJump_succ_of_regime hk, ← hY]
      exact hD (Y n) ⟨hYmem.1, hy⟩ _ hDn
    · refine ⟨T n, ENNReal.toReal_nonneg, jumpTime_toReal_mono h₁ h₂ (Nat.le_succ n), ?_⟩
      rw [hjump]
      exact h.a₁_lt_hat.le.trans hy
  have hcont := (continuousOn_switchedPath (b₁ := b₁) (b₂ := b₂) h₁ h₂ h.μ₁_mem h.μ₂_mem hx₀'
    hpos hω.tendsto).mono (Icc_subset_Ici_self : Icc (0 : ℝ) t' ⊆ Ici 0)
  obtain ⟨t, ht, hXt⟩ := intermediate_value_Icc ht'0 hcont
    (show a₁ ∈ Icc (X 0) (X t') from ⟨by rw [hX0]; exact hx₀.2.le, ht'⟩)
  calc hitENN (fun (u : ℝ≥0) ω' => switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω' u) {a₁} ω
      ≤ ENNReal.ofReal t :=
        hittingAfter_le_of_mem zero_le (by
          simp only [Set.mem_singleton_iff, Real.coe_toNNReal _ ht.1]; exact hXt)
    _ ≤ ENNReal.ofReal (T (n + 1)) := ENNReal.ofReal_le_ofReal (ht.2.trans ht'T)
    _ = ctmcJumpTime (rateMatrix q₁₂ q₂₁) i ω (n + 1) :=
        ENNReal.ofReal_toReal (ctmcJumpTime_ne_top h₁ h₂ _)

end IsFixedPointConfig

/-! ### The expected hitting time of `a₁` from below -/

section Expectation

variable {q₁₂ q₂₁ : ℝ}

private theorem card_filter_regime (i : Fin 2) (k : ℕ) :
    k / 2 ≤ ((Finset.range k).filter fun j => (if Even j then i else swapRegime i) = 1).card := by
  set p : ℕ := if i = 1 then 0 else 1
  have hp : p ≤ 1 := by simp only [p]; split_ifs <;> omega
  have hinj : Set.InjOn (fun m => 2 * m + p) (Finset.range (k / 2) : Set ℕ) :=
    fun a _ b _ hab => by simp only at hab; omega
  have hmaps : Set.MapsTo (fun m => 2 * m + p) (Finset.range (k / 2) : Set ℕ)
      (((Finset.range k).filter fun j => (if Even j then i else swapRegime i) = 1 : Finset ℕ) :
        Set ℕ) := by
    intro m hm
    simp only [Finset.coe_range, Set.mem_Iio] at hm
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    refine ⟨by omega, ?_⟩
    by_cases hi : i = 1
    · have hp0 : p = 0 := by simp [p, hi]
      rw [hp0, add_zero, ite_eq_left_iff.2 (fun h => absurd (even_two_mul m) h), hi]
    · have hp1 : p = 1 := by simp [p, hi]
      have hodd : ¬Even (2 * m + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨m, rfl⟩
      rw [hp1, ite_eq_right_iff.2 (fun h => absurd h hodd)]
      rcases fin_two_cases i with rfl | rfl
      · rfl
      · exact absurd rfl hi
  simpa using Finset.card_le_card_of_injOn _ hmaps hinj

private theorem measure_noLong_le (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁) (i : Fin 2) (c : ℝ) (k : ℕ) :
    ctmcInputMeasure (isRateMatrix_rateMatrix h₁.le h₂.le)
        {ω | ∀ j < k, (if Even j then i else swapRegime i) = 1 → (ω j).2 < c} ≤
      (ctmcStepMeasure (isRateMatrix_rateMatrix h₁.le h₂.le) {e | e.2 < c}) ^ (k / 2) := by
  set hQ := isRateMatrix_rateMatrix h₁.le h₂.le
  set F := (Finset.range k).filter fun j => (if Even j then i else swapRegime i) = 1
  set ρ := ctmcStepMeasure hQ {e | e.2 < c}
  have hX := iIndepFun_infinitePi (P := fun _ : ℕ => ctmcStepMeasure hQ)
    (X := fun _ x => x) (fun _ => measurable_id)
  have hsub : {ω : ℕ → (Fin 2 → Fin 2) × ℝ |
      ∀ j < k, (if Even j then i else swapRegime i) = 1 → (ω j).2 < c} ⊆
      ⋂ j ∈ F, {ω | (ω j).2 < c} := by
    intro ω hω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    intro j hj
    simp only [F, Finset.mem_filter, Finset.mem_range] at hj
    exact hω j hj.1 hj.2
  have hS : MeasurableSet {e : (Fin 2 → Fin 2) × ℝ | e.2 < c} :=
    measurableSet_lt measurable_snd measurable_const
  have hprod : ctmcInputMeasure hQ (⋂ j ∈ F, {ω | (ω j).2 < c}) = ρ ^ F.card := by
    rw [show ctmcInputMeasure hQ = Measure.infinitePi fun _ : ℕ => ctmcStepMeasure hQ from rfl]
    have hm := hX.meas_biInter (S := F) (s := fun j => {ω : ℕ → (Fin 2 → Fin 2) × ℝ | (ω j).2 < c})
      (fun j _ => ⟨{e | e.2 < c}, hS, rfl⟩)
    rw [hm, Finset.prod_eq_pow_card (b := ρ)]
    intro j _
    rw [show {ω : ℕ → (Fin 2 → Fin 2) × ℝ | (ω j).2 < c} =
      (fun ω => ω j) ⁻¹' {e | e.2 < c} from rfl, ← Measure.map_apply (measurable_pi_apply j) hS,
      Measure.infinitePi_map_eval]
  have hρ1 : ρ ≤ 1 := prob_le_one
  calc _ ≤ ctmcInputMeasure hQ (⋂ j ∈ F, {ω | (ω j).2 < c}) := measure_mono hsub
    _ = ρ ^ F.card := hprod
    _ ≤ ρ ^ (k / 2) := pow_le_pow_of_le_one zero_le hρ1 (card_filter_regime i k)

private theorem lintegral_clock (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ∫⁻ ω, ENNReal.ofReal ((ω k).2 / r) ∂ctmcInputMeasure (isRateMatrix_rateMatrix h₁.le h₂.le) =
      ENNReal.ofReal (1 / r) := by
  set hQ := isRateMatrix_rateMatrix h₁.le h₂.le
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hmap : (ctmcInputMeasure hQ).map (fun ω : ℕ → (Fin 2 → Fin 2) × ℝ => (ω k).2) =
      expMeasure 1 := by
    rw [show (fun ω : ℕ → (Fin 2 → Fin 2) × ℝ => (ω k).2) = Prod.snd ∘ fun ω => ω k from rfl,
      ← Measure.map_map measurable_snd (measurable_pi_apply k)]
    rw [show (ctmcInputMeasure hQ).map (fun ω : ℕ → (Fin 2 → Fin 2) × ℝ => ω k) =
      ctmcStepMeasure hQ from Measure.infinitePi_map_eval _ k, hQ.ctmcStepMeasure_map_snd]
  have hm : Measurable fun x : ℝ => ENNReal.ofReal (x / r) := by fun_prop
  have e : ∫⁻ ω, ENNReal.ofReal ((ω k).2 / r) ∂ctmcInputMeasure hQ =
      ∫⁻ x, ENNReal.ofReal (x / r) ∂expMeasure 1 := by
    have hf : Measurable fun ω : ℕ → (Fin 2 → Fin 2) × ℝ => (ω k).2 :=
      (measurable_pi_apply k).snd
    rw [← hmap, lintegral_map hm hf]
  rw [e]
  have hint : Integrable (fun x : ℝ => x / r) (expMeasure 1) :=
    (integrable_id_expMeasure one_pos).div_const r
  have hnn : 0 ≤ᵐ[expMeasure 1] fun x : ℝ => x / r := by
    have h0 : expMeasure 1 (Iio 0) = 0 := by
      have h := expMeasure_real_Ioi_of_nonneg one_pos le_rfl (x := 0)
      simp only [mul_zero, neg_zero, Real.exp_zero] at h
      rw [measureReal_def, ENNReal.toReal_eq_one_iff] at h
      have hc : expMeasure 1 (Ioi 0)ᶜ = 0 := by
        rw [measure_compl measurableSet_Ioi (measure_ne_top _ _), measure_univ, h, tsub_self]
      exact measure_mono_null (fun x hx => by
        simp only [mem_compl_iff, mem_Ioi, not_lt]; exact (mem_Iio.1 hx).le) hc
    rw [Filter.EventuallyLE, ae_iff]
    refine measure_mono_null (fun x hx => ?_) h0
    simp only [Pi.zero_apply, not_le, Set.mem_ofPred_eq] at hx
    exact (div_neg_iff.1 hx).elim (fun h => absurd h.2 (not_lt.2 hr.le)) (fun h => h.1)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_div, integral_id_expMeasure one_pos,
    inv_one]

end Expectation

namespace IsFixedPointConfig

variable {b₁ b₂ μ₁ μ₂ a₁ a₂ a₃ â q₁₂ q₂₁ x₀ : ℝ}
  (h : IsFixedPointConfig b₁ b₂ μ₁ μ₂ a₁ a₂ a₃ â) (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁)
include h h₁ h₂

-- **Finite expected hitting time of `a₁` from below.**
private theorem lintegral_hittingAfter_lt_top (hx₀ : x₀ ∈ Ico (0 : ℝ) a₁) (i : Fin 2) :
    ∫⁻ ω, hittingAfter (fun (u : ℝ≥0) ω => switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω u) {a₁} 0 ω
      ∂switchingMeasure q₁₂ q₂₁ < ∞ := by
  classical
  set hQ := isRateMatrix_rateMatrix h₁.le h₂.le
  obtain ⟨D, hD0, hD⟩ := h.exists_le_flow_μ₂ h.a₁_lt_hat
  set c := q₂₁ * D
  set qm := min q₁₂ q₂₁
  have hqm : 0 < qm := lt_min h₁ h₂
  set P₁ : ℕ → Prop := fun j => (if Even j then i else swapRegime i) = 1
  set B : ℕ → Set (ℕ → (Fin 2 → Fin 2) × ℝ) := fun k => {ω | ∀ j < k, P₁ j → (ω j).2 < c}
  set F : ℕ → (ℕ → (Fin 2 → Fin 2) × ℝ) → ℝ≥0∞ :=
    fun k ω => (B k).indicator 1 ω * ENNReal.ofReal ((ω k).2 / qm)
  have hBmeas : ∀ k, MeasurableSet[⨆ j ∈ Set.Iio k,
      MeasurableSpace.comap (fun ω : ℕ → (Fin 2 → Fin 2) × ℝ => ω j) inferInstance] (B k) := by
    intro k
    have hB : B k = ⋂ j ∈ Finset.range k, {ω | P₁ j → (ω j).2 < c} := by
      ext ω; simp [B]
    rw [hB]
    refine Finset.measurableSet_biInter _ fun j hj => ?_
    have hj' : j ∈ Set.Iio k := Finset.mem_range.1 hj
    refine (le_iSup₂ (f := fun j (_ : j ∈ Set.Iio k) =>
      MeasurableSpace.comap (fun ω : ℕ → (Fin 2 → Fin 2) × ℝ => ω j) inferInstance) j hj') _ ?_
    refine ⟨{e | P₁ j → e.2 < c}, ?_, rfl⟩
    by_cases hp : P₁ j
    · simpa [hp] using measurableSet_lt measurable_snd measurable_const
    · simp [hp]
  -- the integral of each term
  have hterm : ∀ k, ∫⁻ ω, F k ω ∂ctmcInputMeasure hQ =
      ctmcInputMeasure hQ (B k) * ENNReal.ofReal (1 / qm) := by
    intro k
    have hMf : (⨆ j ∈ Set.Iio k, MeasurableSpace.comap
        (fun ω : ℕ → (Fin 2 → Fin 2) × ℝ => ω j) inferInstance) ≤ MeasurableSpace.pi :=
      iSup₂_le fun j _ => (measurable_pi_apply j).comap_le
    have hMg : (⨆ j ∈ Set.Ici k, MeasurableSpace.comap
        (fun ω : ℕ → (Fin 2 → Fin 2) × ℝ => ω j) inferInstance) ≤ MeasurableSpace.pi :=
      iSup₂_le fun j _ => (measurable_pi_apply j).comap_le
    have hmf : Measurable[⨆ j ∈ Set.Iio k, MeasurableSpace.comap
        (fun ω : ℕ → (Fin 2 → Fin 2) × ℝ => ω j) inferInstance] ((B k).indicator 1) :=
      (measurable_const (a := (1 : ℝ≥0∞))).indicator (hBmeas k)
    have hmg : Measurable[⨆ j ∈ Set.Ici k, MeasurableSpace.comap
        (fun ω : ℕ → (Fin 2 → Fin 2) × ℝ => ω j) inferInstance]
        (fun ω : ℕ → (Fin 2 → Fin 2) × ℝ => ENNReal.ofReal ((ω k).2 / qm)) := by
      have h0 : Measurable[MeasurableSpace.comap (fun ω : ℕ → (Fin 2 → Fin 2) × ℝ => ω k)
          inferInstance] (fun ω : ℕ → (Fin 2 → Fin 2) × ℝ => ENNReal.ofReal ((ω k).2 / qm)) :=
        (ENNReal.measurable_ofReal.comp (measurable_snd.div_const qm)).comp
          (comap_measurable _)
      exact h0.mono (le_iSup₂ (f := fun j (_ : j ∈ Set.Ici k) => MeasurableSpace.comap
        (fun ω : ℕ → (Fin 2 → Fin 2) × ℝ => ω j) inferInstance) k (Set.mem_Ici.2 le_rfl)) le_rfl
    rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace hMf hMg
      (hQ.ctmc_indep k) hmf hmg, lintegral_indicator_one (hMf _ (hBmeas k)),
      lintegral_clock h₁ h₂ hqm k]
  -- the pathwise bound
  have hgood := ae_isGoodPath' h₁ h₂ i
  rw [switchingMeasure_eq h₁ h₂] at hgood ⊢
  have hbound : ∀ᵐ ω ∂ctmcInputMeasure hQ,
      hitENN (fun (u : ℝ≥0) ω => switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω u) {a₁} ω ≤
        ∑' k, F k ω := by
    filter_upwards [hgood] with ω hω
    have hex : ∃ n, ctmcJumpChain i ω n = 1 ∧
        D ≤ (ctmcHoldingTime (rateMatrix q₁₂ q₂₁) i ω n).toReal := by
      obtain ⟨n, -, hk, hDn⟩ := hω.long_real 1 D 0
      exact ⟨n, hk, hDn⟩
    set n := Nat.find hex
    obtain ⟨hkn, hDn⟩ := Nat.find_spec hex
    refine (h.hittingAfter_le_jumpTime h₁ h₂ hx₀ hω hD hkn hDn).trans ?_
    refine le_trans ?_ (sum_le_tsum (Finset.range (n + 1)))
    refine Finset.sum_le_sum fun k hk => ?_
    have hkn' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hBk : ω ∈ B k := by
      intro j hj hP
      have hRj : ctmcJumpChain i ω j = 1 := by rw [hω.jumpChain_eq]; exact hP
      have hnot := Nat.find_min hex (lt_of_lt_of_le hj hkn')
      have hS : (ctmcHoldingTime (rateMatrix q₁₂ q₂₁) i ω j).toReal < D := by
        by_contra hge; exact hnot ⟨hRj, not_lt.1 hge⟩
      rw [hω.holdingTime_toReal h₁ h₂, hRj, div_lt_iff₀ (rate_pos h₁ h₂ 1)] at hS
      simp only [c, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hS ⊢
      linarith
    simp only [F, Set.indicator_of_mem hBk, Pi.one_apply, one_mul]
    rw [ctmcHoldingTime_rateMatrix h₁ h₂]
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (hω.pos k).le hqm ?_)
    rcases fin_two_cases (ctmcJumpChain i ω k) with hk' | hk' <;> rw [hk'] <;> simp [qm]
  -- the sum of the terms
  set ρ := ctmcStepMeasure hQ {e | e.2 < c}
  have hρ : ρ < 1 := by
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    set m := max c 0
    have hIoi : ctmcStepMeasure hQ {e | m < e.2} = ENNReal.ofReal (Real.exp (-m)) := by
      have hsnd : {e : (Fin 2 → Fin 2) × ℝ | m < e.2} = Prod.snd ⁻¹' Ioi m := rfl
      rw [hsnd, ← Measure.map_apply measurable_snd measurableSet_Ioi,
        hQ.ctmcStepMeasure_map_snd]
      have h' := expMeasure_real_Ioi_of_nonneg one_pos (le_max_right c 0)
      rw [one_mul] at h'
      rw [← h', measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hdisj : Disjoint {e : (Fin 2 → Fin 2) × ℝ | e.2 < c} {e | m < e.2} :=
      Set.disjoint_left.2 fun e he he' => by
        simp only [Set.mem_ofPred_eq] at he he'
        linarith [le_max_left c 0]
    have hsum := measure_union hdisj (measurableSet_lt measurable_const measurable_snd)
      (μ := ctmcStepMeasure hQ)
    have hle : ρ + ENNReal.ofReal (Real.exp (-m)) ≤ 1 := by
      rw [← hIoi, ← hsum]; exact prob_le_one
    have hpos : 0 < ENNReal.ofReal (Real.exp (-m)) := ENNReal.ofReal_pos.2 (Real.exp_pos _)
    have hle' : ρ ≤ 1 - ENNReal.ofReal (Real.exp (-m)) :=
      ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hle
    exact hle'.trans_lt (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos.ne')
  have hgeom : ∑' k : ℕ, ρ ^ (k / 2) = 2 * (1 - ρ)⁻¹ := by
    rw [← tsum_even_add_odd CompleteLattice.summable CompleteLattice.summable]
    have e1 : ∀ k : ℕ, 2 * k / 2 = k := fun k => by omega
    have e2 : ∀ k : ℕ, (2 * k + 1) / 2 = k := fun k => by omega
    simp only [e1, e2]
    rw [ENNReal.tsum_geometric, two_mul]
  change ∫⁻ ω, hitENN (fun (u : ℝ≥0) ω => switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω u) {a₁} ω
    ∂ctmcInputMeasure hQ < ∞
  calc ∫⁻ ω, hitENN (fun (u : ℝ≥0) ω => switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω u) {a₁} ω
      ∂ctmcInputMeasure hQ
      ≤ ∫⁻ ω, ∑' k, F k ω ∂ctmcInputMeasure hQ := lintegral_mono_ae hbound
    _ = ∑' k, ∫⁻ ω, F k ω ∂ctmcInputMeasure hQ := by
        refine lintegral_tsum fun k => ?_
        exact ((measurable_const.indicator (MeasurableSpace.le_def.mp
          (iSup₂_le fun j _ => (measurable_pi_apply j).comap_le) _ (hBmeas k))).mul
          (ENNReal.measurable_ofReal.comp ((measurable_pi_apply k).snd.div_const qm))).aemeasurable
    _ = ∑' k, ctmcInputMeasure hQ (B k) * ENNReal.ofReal (1 / qm) := by simp only [hterm]
    _ ≤ ∑' k : ℕ, ρ ^ (k / 2) * ENNReal.ofReal (1 / qm) :=
        tsum_le_tsum fun k => by gcongr; exact measure_noLong_le h₁ h₂ i c k
    _ = 2 * (1 - ρ)⁻¹ * ENNReal.ofReal (1 / qm) := by rw [ENNReal.tsum_mul_right, hgeom]
    _ < ∞ := by
        refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofNat_lt_top ?_) ENNReal.ofReal_lt_top
        exact ENNReal.inv_lt_top.2 (tsub_pos_of_lt hρ)

end IsFixedPointConfig

/-! ### The source's notions of regularity, recurrence and stability -/

section Notions

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- **Regular family of paths.** A family of paths `X x₀ i ω t`, indexed by the initial frequency
`x₀` and the initial regime `i`, is regular under the law `P` when for every `x₀ ∈ (0, 1)`, every
`i` and every `T > 0`, the event that `inf_{0 ≤ t ≤ T} X(t) = 0` or `sup_{0 ≤ t ≤ T} X(t) = 1` has
probability `0`. An infimum of values that are not bounded below, or a supremum of values that are
not bounded above, is taken to be `0`.

Source: introduced here, for the regular processes of A. Y. Vlasic, "Markovian Switching of Mutation
Rates in Evolutionary Network Dynamics", International Game Theory Review 23(3) (2021) 2150001,
https://doi.org/10.1142/S0219198921500018; numbering of arXiv:2005.00900v1 (the version read),
Definition 1.2, which is stated there for a Markov process with a switching component, started at
`(x₀, i)`, that evolves strictly in the unit interval. -/
def IsRegular (X : ℝ → ι → Ω → ℝ → ℝ) (P : Measure Ω) : Prop :=
  ∀ x₀ ∈ Ioo (0 : ℝ) 1, ∀ i, ∀ T, 0 < T →
    P {ω | sInf (X x₀ i ω '' Icc 0 T) = 0 ∨ sSup (X x₀ i ω '' Icc 0 T) = 1} = 0

/-- **Recurrence with respect to `D × J`.** A family of paths `X x₀ i ω t` with regimes `R i ω t` is
recurrent with respect to `D × J` under the law `P` when it is regular (`IsRegular`), `D` is a
nonempty proper subset of `[0, 1]`, and from every initial frequency `x₀ ∈ (0, 1) \ D` and every
initial regime `i`, almost surely `X(t) ∈ D` and `R(t) ∈ J` at some time `t ≥ 0`.

Source: introduced here, for the recurrence with respect to `U = D × J` of A. Y. Vlasic, "Markovian
Switching of Mutation Rates in Evolutionary Network Dynamics", International Game Theory Review
23(3) (2021) 2150001, https://doi.org/10.1142/S0219198921500018; numbering of arXiv:2005.00900v1
(the version read), Definition 1.2, which is stated there for a Markov process with a switching
component that evolves strictly in the unit interval, with `D ⊊ [0, 1]` nonempty and the initial
conditions in `Dᶜ × I`; there a process that is not recurrent is called transient. -/
def IsRecurrentWRT (X : ℝ → ι → Ω → ℝ → ℝ) (R : ι → Ω → ℝ → ι) (P : Measure Ω) (D : Set ℝ)
    (J : Set ι) : Prop :=
  IsRegular X P ∧ D.Nonempty ∧ D ⊂ Icc 0 1 ∧
    ∀ x₀ ∈ Ioo (0 : ℝ) 1 \ D, ∀ i, ∀ᵐ ω ∂P, ∃ t, 0 ≤ t ∧ X x₀ i ω t ∈ D ∧ R i ω t ∈ J

/-- **Positive recurrence with respect to `D × J`.** A family of paths `X` with regimes `R` is
positive recurrent with respect to `D × J` under the law `P` when it is recurrent with respect to
`D × J` (`IsRecurrentWRT`) and `D` is a nonempty proper subset of `[0, 1]`.

Source: introduced here, for the positive recurrence of A. Y. Vlasic, "Markovian Switching of
Mutation Rates in Evolutionary Network Dynamics", International Game Theory Review 23(3) (2021)
2150001, https://doi.org/10.1142/S0219198921500018; numbering of arXiv:2005.00900v1 (the version
read), Definition 1.2, which is stated there for a Markov process with a switching component that
evolves strictly in the unit interval, recurrent with respect to `U = D × J` with `D` a nonempty
proper subset of the unit interval. -/
def IsPositiveRecurrentWRT (X : ℝ → ι → Ω → ℝ → ℝ) (R : ι → Ω → ℝ → ι) (P : Measure Ω)
    (D : Set ℝ) (J : Set ι) : Prop :=
  IsRecurrentWRT X R P D J ∧ D.Nonempty ∧ D ⊂ Icc 0 1

/-- **Stochastically stable point.** A point `a` is stochastically stable for a family of paths
`X x₀ i ω t` under the law `P`, approached from initial frequencies in `S`, when, as `x₀ → a` within
`S`, for every `ε > 0` and every initial regime `i` the probability that `|X(t) - a| > ε` at some
time `t ≥ 0` tends to `0` (stability in probability), and for every `i` the probability that
`X(t) → a` tends to `1`. The point is stochastically unstable when it is not stochastically stable.

Source: introduced here, for the stability in probability and the stochastic stability of A. Y.
Vlasic, "Markovian Switching of Mutation Rates in Evolutionary Network Dynamics", International Game
Theory Review 23(3) (2021) 2150001, https://doi.org/10.1142/S0219198921500018; numbering of
arXiv:2005.00900v1 (the version read), Definition 1.4, which is stated there for the stationary
point `0` of a Markov process with a switching component in the unit interval, with `x₀ → 0` and the
event `sup_{t ≥ 0} X(t) > ε`. -/
def IsStochasticallyStable (X : ℝ → ι → Ω → ℝ → ℝ) (P : Measure Ω) (a : ℝ) (S : Set ℝ) :
    Prop :=
  (∀ ε, 0 < ε → ∀ i,
    Tendsto (fun x₀ => P {ω | ∃ t, 0 ≤ t ∧ ε < |X x₀ i ω t - a|}) (𝓝[S] a) (𝓝 0)) ∧
    ∀ i, Tendsto (fun x₀ => P {ω | Tendsto (X x₀ i ω) atTop (𝓝 a)}) (𝓝[S] a) (𝓝 1)

end Notions

/-! ### Almost sure dynamics -/

namespace IsFixedPointConfig

variable {b₁ b₂ μ₁ μ₂ a₁ a₂ a₃ â q₁₂ q₂₁ x₀ : ℝ}
  (h : IsFixedPointConfig b₁ b₂ μ₁ μ₂ a₁ a₂ a₃ â) (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁)
include h h₁ h₂

private theorem switchedPath_eq_one_sub_mirror (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (i : Fin 2)
    (ω : ℕ → (Fin 2 → Fin 2) × ℝ) {t : ℝ} (ht : 0 ≤ t) :
    switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω t =
      1 - switchedPath b₂ b₁ μ₁ μ₂ q₁₂ q₂₁ (1 - x₀) i ω t := by
  rw [switchedPath_one_sub h₁ h₂ h.μ₁_mem h.μ₂_mem hx₀ ht]; ring

-- From `(a₁, â)`, for `â ≤ a₂`, the path stays in `(a₁, â)` almost surely.
private theorem ae_forall_mem_Ioo_of_mem (hha2 : â ≤ a₂) (hx₀ : x₀ ∈ Ioo a₁ â) (i : Fin 2) :
    ∀ᵐ ω ∂switchingMeasure q₁₂ q₂₁, ∀ t, 0 ≤ t →
      switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω t ∈ Ioo a₁ â := by
  filter_upwards [ae_isGoodPath' h₁ h₂ i] with ω hω t ht
  exact switchedPath_mem_of_invariant h₁ h₂ hω.tendsto (h.flow_mem_Ioo_a₁_hat hha2) (n := 0)
    (show stateAtJump b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω 0 ∈ Ioo a₁ â from hx₀)
    (by rw [jumpTime_zero]; exact ht)

-- For `b₁ < b₂`, from `[0, 1]`, the path is almost surely in `(a₁, â)` from some time on, and
-- in every `(c, d)` with `a₁ ≤ c < d ≤ â` at arbitrarily large times.
private theorem ae_trapped_recurrent (hb : b₁ < b₂) (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (i : Fin 2) :
    ∀ᵐ ω ∂switchingMeasure q₁₂ q₂₁,
      (∃ T₀, ∀ t, T₀ ≤ t → switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω t ∈ Ioo a₁ â) ∧
      ∀ c d, a₁ ≤ c → c < d → d ≤ â → ∀ T₀, ∃ t, T₀ ≤ t ∧
        switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω t ∈ Ioo c d := by
  have hha2 := (h.a₁_lt_hat_and_hat_lt_a₂ hb).2
  filter_upwards [ae_isGoodPath' h₁ h₂ i] with ω hω
  obtain ⟨n, hn⟩ := h.exists_stateAtJump_mem_Ioo hb hx₀ hω
  exact ⟨⟨_, fun t ht => switchedPath_mem_of_invariant h₁ h₂ hω.tendsto
      (h.flow_mem_Ioo_a₁_hat hha2.le) hn ht⟩,
    fun c d hc hcd hd T₀ => h.frequently_mem_Ioo h₁ h₂ hha2 hx₀ hω hn hc hcd hd T₀⟩

-- For `b₂ < b₁`, from `(â, a₃)`, the path stays in `(â, a₃)` almost surely.
private theorem ae_forall_mem_Ioo_of_mem_of_gt (hb : b₂ < b₁) (hx₀ : x₀ ∈ Ioo â a₃) (i : Fin 2) :
    ∀ᵐ ω ∂switchingMeasure q₁₂ q₂₁, ∀ t, 0 ≤ t →
      switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω t ∈ Ioo â a₃ := by
  have h2h := (h.a₂_lt_hat_and_hat_lt_a₃ hb).1
  have hx₀' : x₀ ∈ Icc (0 : ℝ) 1 :=
    ⟨h.hat_pos.le.trans hx₀.1.le, hx₀.2.le.trans h.a₃_le_one⟩
  filter_upwards [h.mirror.ae_forall_mem_Ioo_of_mem h₁ h₂ (by linarith)
    (x₀ := 1 - x₀) ⟨by linarith [hx₀.2], by linarith [hx₀.1]⟩ i] with ω hω t ht
  have := hω t ht
  rw [h.switchedPath_eq_one_sub_mirror h₁ h₂ hx₀' i ω ht]
  exact ⟨by linarith [this.2], by linarith [this.1]⟩

-- For `b₂ < b₁`, from `[0, 1]`, the path is almost surely in `(â, a₃)` from some time on, and
-- in every `(c, d)` with `â ≤ c < d ≤ a₃` at arbitrarily large times.
private theorem ae_trapped_recurrent_of_gt (hb : b₂ < b₁) (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (i : Fin 2) :
    ∀ᵐ ω ∂switchingMeasure q₁₂ q₂₁,
      (∃ T₀, ∀ t, T₀ ≤ t → switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω t ∈ Ioo â a₃) ∧
      ∀ c d, â ≤ c → c < d → d ≤ a₃ → ∀ T₀, ∃ t, T₀ ≤ t ∧
        switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω t ∈ Ioo c d := by
  filter_upwards [h.mirror.ae_trapped_recurrent h₁ h₂ hb (x₀ := 1 - x₀)
    ⟨by linarith [hx₀.2], by linarith [hx₀.1]⟩ i] with ω ⟨⟨T₀, hT₀⟩, hrec⟩
  refine ⟨⟨max T₀ 0, fun t ht => ?_⟩, fun c d hc hcd hd T₁ => ?_⟩
  · have := hT₀ t ((le_max_left _ _).trans ht)
    rw [h.switchedPath_eq_one_sub_mirror h₁ h₂ hx₀ i ω ((le_max_right _ _).trans ht)]
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  · obtain ⟨t, ht, hX⟩ := hrec (1 - d) (1 - c) (by linarith) (by linarith) (by linarith)
      (max T₁ 0)
    refine ⟨t, (le_max_left _ _).trans ht, ?_⟩
    rw [h.switchedPath_eq_one_sub_mirror h₁ h₂ hx₀ i ω ((le_max_right _ _).trans ht)]
    exact ⟨by linarith [hX.2], by linarith [hX.1]⟩

-- From `[0, 1]`, the path almost surely does not tend to `a₁`.
private theorem ae_not_tendsto_a₁ (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (i : Fin 2) :
    ∀ᵐ ω ∂switchingMeasure q₁₂ q₂₁,
      ¬Tendsto (switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω) atTop (𝓝 a₁) := by
  filter_upwards [ae_isGoodPath' h₁ h₂ i] with ω hω
  exact h.not_tendsto_a₁ h₁ h₂ hx₀ hω

-- From `[0, 1]`, the path almost surely does not tend to `a₃`.
private theorem ae_not_tendsto_a₃ (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (i : Fin 2) :
    ∀ᵐ ω ∂switchingMeasure q₁₂ q₂₁,
      ¬Tendsto (switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω) atTop (𝓝 a₃) := by
  have hx₀' : 1 - x₀ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx₀.2], by linarith [hx₀.1]⟩
  filter_upwards [ae_isGoodPath' h₁ h₂ i] with ω hω hlim
  refine h.mirror.not_tendsto_a₁ h₁ h₂ hx₀' hω ?_
  refine (tendsto_const_nhds.sub hlim).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [h.switchedPath_eq_one_sub_mirror h₁ h₂ hx₀ i ω ht]; ring

-- From `(0, 1)`, the path stays in `(0, 1)` almost surely.
private theorem ae_forall_mem_Ioo_zero_one (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (i : Fin 2) :
    ∀ᵐ ω ∂switchingMeasure q₁₂ q₂₁, ∀ t, 0 ≤ t →
      switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω t ∈ Ioo (0 : ℝ) 1 := by
  filter_upwards [ae_isGoodPath' h₁ h₂ i] with ω hω t ht
  exact switchedPath_mem_of_invariant h₁ h₂ hω.tendsto h.flow_mem_Ioo_zero_one (n := 0)
    (show stateAtJump b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω 0 ∈ Ioo (0 : ℝ) 1 from hx₀)
    (by rw [jumpTime_zero]; exact ht)

private theorem isRegular :
    IsRegular (switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁) (switchingMeasure q₁₂ q₂₁) := by
  intro x₀ hx₀ i T hT
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_isGoodPath' h₁ h₂ i, h.ae_forall_mem_Ioo_zero_one h₁ h₂ hx₀ i]
    with ω hω hmem
  have hx₀' : x₀ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx₀
  have hcont := (continuousOn_switchedPath (b₁ := b₁) (b₂ := b₂) h₁ h₂ h.μ₁_mem h.μ₂_mem hx₀'
    (hω.holdingTime_pos h₁ h₂) hω.tendsto).mono (Icc_subset_Ici_self : Icc (0 : ℝ) T ⊆ Ici 0)
  have hK := isCompact_Icc.image_of_continuousOn hcont
  have hne := (nonempty_Icc.2 hT.le).image (switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω)
  obtain ⟨t₁, ht₁, e₁⟩ := hK.sInf_mem hne
  obtain ⟨t₂, ht₂, e₂⟩ := hK.sSup_mem hne
  simp only [not_or]
  rw [← e₁, ← e₂]
  exact ⟨(hmem t₁ ht₁.1).1.ne', (hmem t₂ ht₂.1).2.ne⟩

end IsFixedPointConfig

/-! ### Main results -/

section Main

variable {b₁ b₂ μ₁ μ₂ a₁ a₂ a₃ â q₁₂ q₂₁ : ℝ}

/-- **Repulsion from the boundary.** In the fixed-point configuration (`IsFixedPointConfig`), for
all switching rates `q₁₂, q₂₁ > 0` and every initial regime:
* from `x₀ ∈ [0, a₁)` the hitting time `inf {t ≥ 0 : x(t) = a₁}` (`∞` when there is none) has finite
  expectation, and from `x₀ ∈ (a₃, 1]` so does the hitting time of `a₃`;
* from every `x₀ ∈ [0, 1]`, almost surely `x(t)` tends neither to `a₁` nor to `a₃`; `a₁`, approached
  from above, and `a₃`, approached from below, are not stochastically stable
  (`IsStochasticallyStable`);
* from `x₀ ∈ (0, 1)`, almost surely `x(t) ∈ (0, 1)` for all `t ≥ 0`, and the family of paths is
  regular (`IsRegular`);
* from `x₀ ∈ [0, 1]`, the expectation of `x(t)^p` is at most `1` for every `p ∈ ℕ` and `t ≥ 0`, and
  for every `ε > 0` there is a compact set `K` with `P(x(t) ∈ K) ≥ 1 - ε` for all `t ≥ 0`.

Source: A. Y. Vlasic, "Markovian Switching of Mutation Rates in Evolutionary Network Dynamics",
International Game Theory Review 23(3) (2021) 2150001, https://doi.org/10.1142/S0219198921500018;
numbering of arXiv:2005.00900v1 (the version read), Lemmas 3.1–3.4, Remark 3.5, Proposition 3.6 and
Corollary 3.7, for the process `Y(t) = (x(t), r(t))` of Section 2.2 with `μ₁ < μ_c < μ₂`, with the
hitting times from `(0, a₁)` and `(a₃, 1)` and the instability of `a₁` from above and of `a₃` from
below; the starts `0` and `1` and the absence of convergence to `a₁` and to `a₃` from every start
are derived here. -/
theorem boundary_repulsion (h : IsFixedPointConfig b₁ b₂ μ₁ μ₂ a₁ a₂ a₃ â) (h₁ : 0 < q₁₂)
    (h₂ : 0 < q₂₁) :
    (∀ x₀ ∈ Ico (0 : ℝ) a₁, ∀ i, ∫⁻ ω,
      hittingAfter (fun (u : ℝ≥0) ω => switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω u) {a₁} 0 ω
        ∂switchingMeasure q₁₂ q₂₁ < ∞) ∧
    (∀ x₀ ∈ Ioc a₃ 1, ∀ i, ∫⁻ ω,
      hittingAfter (fun (u : ℝ≥0) ω => switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω u) {a₃} 0 ω
        ∂switchingMeasure q₁₂ q₂₁ < ∞) ∧
    (∀ x₀ ∈ Icc (0 : ℝ) 1, ∀ i, ∀ᵐ ω ∂switchingMeasure q₁₂ q₂₁,
      ¬Tendsto (switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω) atTop (𝓝 a₁) ∧
      ¬Tendsto (switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω) atTop (𝓝 a₃)) ∧
    ¬IsStochasticallyStable (switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁) (switchingMeasure q₁₂ q₂₁) a₁
      (Ioi a₁) ∧
    ¬IsStochasticallyStable (switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁) (switchingMeasure q₁₂ q₂₁) a₃
      (Iio a₃) ∧
    (∀ x₀ ∈ Ioo (0 : ℝ) 1, ∀ i, ∀ᵐ ω ∂switchingMeasure q₁₂ q₂₁, ∀ t, 0 ≤ t →
      switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω t ∈ Ioo (0 : ℝ) 1) ∧
    IsRegular (switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁) (switchingMeasure q₁₂ q₂₁) ∧
    (∀ x₀ ∈ Icc (0 : ℝ) 1, ∀ i (p : ℕ) (t : ℝ), 0 ≤ t →
      ∫⁻ ω, ENNReal.ofReal (switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω t ^ p)
        ∂switchingMeasure q₁₂ q₂₁ ≤ 1) ∧
    (∀ x₀ ∈ Icc (0 : ℝ) 1, ∀ i, ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set ℝ, IsCompact K ∧ ∀ t, 0 ≤ t →
      1 - ε ≤ switchingMeasure q₁₂ q₂₁ {ω | switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω t ∈ K}) := by
  have hP := isProbabilityMeasure_switchingMeasure h₁ h₂
  have hzero₁ : ∀ x₀ ∈ Icc (0 : ℝ) 1, switchingMeasure q₁₂ q₂₁
      {ω | Tendsto (switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ 0 ω) atTop (𝓝 a₁)} = 0 := fun x₀ hx₀ =>
    measure_eq_zero_iff_ae_notMem.2 (h.ae_not_tendsto_a₁ h₁ h₂ hx₀ 0)
  have hzero₃ : ∀ x₀ ∈ Icc (0 : ℝ) 1, switchingMeasure q₁₂ q₂₁
      {ω | Tendsto (switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ 0 ω) atTop (𝓝 a₃)} = 0 := fun x₀ hx₀ =>
    measure_eq_zero_iff_ae_notMem.2 (h.ae_not_tendsto_a₃ h₁ h₂ hx₀ 0)
  refine ⟨fun x₀ hx₀ i => h.lintegral_hittingAfter_lt_top h₁ h₂ hx₀ i, fun x₀ hx₀ i => ?_,
    fun x₀ hx₀ i => (h.ae_not_tendsto_a₁ h₁ h₂ hx₀ i).and (h.ae_not_tendsto_a₃ h₁ h₂ hx₀ i),
    ?_, ?_, fun x₀ hx₀ i => h.ae_forall_mem_Ioo_zero_one h₁ h₂ hx₀ i, h.isRegular h₁ h₂,
    fun x₀ hx₀ i p t ht => ?_, fun x₀ hx₀ i ε _ => ⟨Icc 0 1, isCompact_Icc, fun t ht => ?_⟩⟩
  · -- the mirror of the hitting time bound
    have hx₀' : x₀ ∈ Icc (0 : ℝ) 1 := ⟨h.a₁_nonneg.trans ((h.a₁_lt_a₂.trans h.a₂_lt_a₃).le.trans
      hx₀.1.le), hx₀.2⟩
    have hm := h.mirror.lintegral_hittingAfter_lt_top h₁ h₂ (x₀ := 1 - x₀)
      ⟨by linarith [hx₀.2], by linarith [hx₀.1]⟩ i
    refine lt_of_eq_of_lt (lintegral_congr fun ω => ?_) hm
    refine hittingAfter_congr fun r => ?_
    rw [Set.mem_singleton_iff, Set.mem_singleton_iff,
      switchedPath_one_sub h₁ h₂ h.μ₁_mem h.μ₂_mem hx₀' r.coe_nonneg]
    constructor <;> intro e <;> linarith
  · rintro ⟨-, hlim⟩
    have hev : (fun x₀ => switchingMeasure q₁₂ q₂₁
        {ω | Tendsto (switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ 0 ω) atTop (𝓝 a₁)}) =ᶠ[𝓝[Ioi a₁] a₁]
        fun _ => 0 := by
      filter_upwards [Ioo_mem_nhdsGT (h.a₁_lt_a₂.trans (h.a₂_lt_a₃.trans_le h.a₃_le_one))]
        with x₀ hx₀
      exact hzero₁ x₀ ⟨h.a₁_nonneg.trans hx₀.1.le, hx₀.2.le⟩
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds ((tendsto_congr' hev).1 (hlim 0)))
  · rintro ⟨-, hlim⟩
    have hev : (fun x₀ => switchingMeasure q₁₂ q₂₁
        {ω | Tendsto (switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ 0 ω) atTop (𝓝 a₃)}) =ᶠ[𝓝[Iio a₃] a₃]
        fun _ => 0 := by
      filter_upwards [Ioo_mem_nhdsLT (h.a₁_nonneg.trans_lt (h.a₁_lt_a₂.trans h.a₂_lt_a₃))]
        with x₀ hx₀
      exact hzero₃ x₀ ⟨hx₀.1.le, hx₀.2.le.trans h.a₃_le_one⟩
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds ((tendsto_congr' hev).1 (hlim 0)))
  · calc ∫⁻ ω, ENNReal.ofReal (switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω t ^ p)
          ∂switchingMeasure q₁₂ q₂₁ ≤ ∫⁻ _, 1 ∂switchingMeasure q₁₂ q₂₁ := by
          refine lintegral_mono fun ω => ?_
          have hm := switchedPath_mem (b₁ := b₁) (b₂ := b₂) (i := i) (ω := ω) h₁ h₂ h.μ₁_mem
            h.μ₂_mem hx₀ ht
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (pow_le_one₀ hm.1 hm.2)
      _ = 1 := by rw [lintegral_const, measure_univ, one_mul]
  · have : {ω | switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω t ∈ Icc (0 : ℝ) 1} = univ :=
      eq_univ_of_forall fun ω => switchedPath_mem h₁ h₂ h.μ₁_mem h.μ₂_mem hx₀ ht
    rw [this, measure_univ]
    exact tsub_le_self

-- MAIN2
private theorem invariant_recurrent_of_lt (h : IsFixedPointConfig b₁ b₂ μ₁ μ₂ a₁ a₂ a₃ â)
    (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁) (hb : b₁ < b₂) :
    (∀ x₀ ∈ Ioo a₁ â, ∀ i, ∀ᵐ ω ∂switchingMeasure q₁₂ q₂₁,
      (∀ t, 0 ≤ t → switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω t ∈ Ioo a₁ â) ∧
      ∀ c d, a₁ ≤ c → c < d → d ≤ â → ∀ T₀, ∃ t, T₀ ≤ t ∧
        switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω t ∈ Ioo c d) ∧
    ∀ c d, a₁ ≤ c → c < d → d ≤ â → IsRecurrentWRT (switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁)
      (regime q₁₂ q₂₁) (switchingMeasure q₁₂ q₂₁) (Ioo c d) univ := by
  have hha2 := (h.a₁_lt_hat_and_hat_lt_a₂ hb).2
  refine ⟨fun x₀ hx₀ i => ?_, fun c d hc hcd hd => ⟨h.isRegular h₁ h₂, nonempty_Ioo.2 hcd, ?_,
    fun x₀ hx₀ i => ?_⟩⟩
  · have hx₀' : x₀ ∈ Icc (0 : ℝ) 1 :=
      ⟨h.a₁_nonneg.trans hx₀.1.le, hx₀.2.le.trans h.hat_mem.2⟩
    filter_upwards [h.ae_forall_mem_Ioo_of_mem h₁ h₂ hha2.le hx₀ i,
      h.ae_trapped_recurrent h₁ h₂ hb hx₀' i] with ω hω hω'
    exact ⟨hω, hω'.2⟩
  · refine (ssubset_iff_of_subset (show Ioo c d ⊆ Icc (0 : ℝ) 1 from fun x hx =>
      ⟨h.a₁_nonneg.trans (hc.trans hx.1.le), (hx.2.le.trans hd).trans h.hat_mem.2⟩)).2
      ⟨1, ⟨zero_le_one, le_rfl⟩, fun h1 => ?_⟩
    exact absurd (h1.2.trans_le hd) (not_lt.2 h.hat_lt_one.le)
  · filter_upwards [h.ae_trapped_recurrent h₁ h₂ hb (Ioo_subset_Icc_self hx₀.1) i] with ω hω
    obtain ⟨t, ht, hX⟩ := hω.2 c d hc hcd hd 0
    exact ⟨t, ht, hX, mem_univ _⟩

-- MAIN2'
private theorem invariant_recurrent_of_gt (h : IsFixedPointConfig b₁ b₂ μ₁ μ₂ a₁ a₂ a₃ â)
    (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁) (hb : b₂ < b₁) :
    (∀ x₀ ∈ Ioo â a₃, ∀ i, ∀ᵐ ω ∂switchingMeasure q₁₂ q₂₁,
      (∀ t, 0 ≤ t → switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω t ∈ Ioo â a₃) ∧
      ∀ c d, â ≤ c → c < d → d ≤ a₃ → ∀ T₀, ∃ t, T₀ ≤ t ∧
        switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω t ∈ Ioo c d) ∧
    ∀ c d, â ≤ c → c < d → d ≤ a₃ → IsRecurrentWRT (switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁)
      (regime q₁₂ q₂₁) (switchingMeasure q₁₂ q₂₁) (Ioo c d) univ := by
  refine ⟨fun x₀ hx₀ i => ?_, fun c d hc hcd hd => ⟨h.isRegular h₁ h₂, nonempty_Ioo.2 hcd, ?_,
    fun x₀ hx₀ i => ?_⟩⟩
  · have hx₀' : x₀ ∈ Icc (0 : ℝ) 1 :=
      ⟨h.hat_pos.le.trans hx₀.1.le, hx₀.2.le.trans h.a₃_le_one⟩
    filter_upwards [h.ae_forall_mem_Ioo_of_mem_of_gt h₁ h₂ hb hx₀ i,
      h.ae_trapped_recurrent_of_gt h₁ h₂ hb hx₀' i] with ω hω hω'
    exact ⟨hω, hω'.2⟩
  · refine (ssubset_iff_of_subset (show Ioo c d ⊆ Icc (0 : ℝ) 1 from fun x hx =>
      ⟨h.hat_pos.le.trans (hc.trans hx.1.le), (hx.2.le.trans hd).trans h.a₃_le_one⟩)).2
      ⟨0, ⟨le_rfl, zero_le_one⟩, fun h0 => ?_⟩
    exact absurd (hc.trans_lt h0.1) (not_lt.2 h.hat_pos.le)
  · filter_upwards [h.ae_trapped_recurrent_of_gt h₁ h₂ hb (Ioo_subset_Icc_self hx₀.1) i]
      with ω hω
    obtain ⟨t, ht, hX⟩ := hω.2 c d hc hcd hd 0
    exact ⟨t, ht, hX, mem_univ _⟩


/-- **An invariant recurrent interval.** In the fixed-point configuration (`IsFixedPointConfig`),
for all switching rates `q₁₂, q₂₁ > 0`:
* if `b₁ < b₂`, then from every `x₀ ∈ (a₁, â)` and every initial regime, almost surely
  `x(t) ∈ (a₁, â)` for all `t ≥ 0` and `x` is in every `(c, d)` with `a₁ ≤ c < d ≤ â` at arbitrarily
  large times; and for each such `(c, d)` the family of paths is recurrent with respect to
  `(c, d) × {0, 1}` (`IsRecurrentWRT`);
* if `b₂ < b₁`, the same holds for `(â, a₃)` and its subintervals `(c, d)` with `â ≤ c < d ≤ a₃`.

Source: A. Y. Vlasic, "Markovian Switching of Mutation Rates in Evolutionary Network Dynamics",
International Game Theory Review 23(3) (2021) 2150001, https://doi.org/10.1142/S0219198921500018;
numbering of arXiv:2005.00900v1 (the version read), Theorem 3.10 and Corollary 3.11, for the process
`Y(t) = (x(t), r(t))` of Section 2.2 with `μ₁ < μ_c < μ₂`, which state that `x(t)` stays in
`(a₁, â)`, or in `(â, a₃)`, and that the process is recurrent there; the visits at arbitrarily large
times are derived here. -/
theorem invariant_recurrent (h : IsFixedPointConfig b₁ b₂ μ₁ μ₂ a₁ a₂ a₃ â) (h₁ : 0 < q₁₂)
    (h₂ : 0 < q₂₁) :
    (b₁ < b₂ →
      (∀ x₀ ∈ Ioo a₁ â, ∀ i, ∀ᵐ ω ∂switchingMeasure q₁₂ q₂₁,
        (∀ t, 0 ≤ t → switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω t ∈ Ioo a₁ â) ∧
        ∀ c d, a₁ ≤ c → c < d → d ≤ â → ∀ T₀, ∃ t, T₀ ≤ t ∧
          switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω t ∈ Ioo c d) ∧
      ∀ c d, a₁ ≤ c → c < d → d ≤ â → IsRecurrentWRT (switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁)
        (regime q₁₂ q₂₁) (switchingMeasure q₁₂ q₂₁) (Ioo c d) univ) ∧
    (b₂ < b₁ →
      (∀ x₀ ∈ Ioo â a₃, ∀ i, ∀ᵐ ω ∂switchingMeasure q₁₂ q₂₁,
        (∀ t, 0 ≤ t → switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω t ∈ Ioo â a₃) ∧
        ∀ c d, â ≤ c → c < d → d ≤ a₃ → ∀ T₀, ∃ t, T₀ ≤ t ∧
          switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω t ∈ Ioo c d) ∧
      ∀ c d, â ≤ c → c < d → d ≤ a₃ → IsRecurrentWRT (switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁)
        (regime q₁₂ q₂₁) (switchingMeasure q₁₂ q₂₁) (Ioo c d) univ) :=
  ⟨invariant_recurrent_of_lt h h₁ h₂, invariant_recurrent_of_gt h h₁ h₂⟩

/-- **Transience above the unstable point.** In the fixed-point configuration (`IsFixedPointConfig`)
with `b₁ < b₂`, for all switching rates `q₁₂, q₂₁ > 0`, from every `x₀ ∈ [0, 1]` and every initial
regime, almost surely `x(t) < a₂` for all large `t`; and the family of paths is not recurrent
(`IsRecurrentWRT`) with respect to `D × J` for any `D ⊆ (a₂, a₃)` and any set `J` of regimes.

Source: derived here. A. Y. Vlasic, "Markovian Switching of Mutation Rates in Evolutionary Network
Dynamics", International Game Theory Review 23(3) (2021) 2150001,
https://doi.org/10.1142/S0219198921500018; numbering of arXiv:2005.00900v1 (the version read),
Theorem 3.12 and Corollary 3.13, for the process `Y(t) = (x(t), r(t))` of Section 2.2 with
`μ₁ < μ_c < μ₂`, state transience from `(a₂, a₂ + ε)` for some `ε > 0` and, for some switching
rates, transience in `(a₂, a₃)`. -/
theorem transient_of_lt (h : IsFixedPointConfig b₁ b₂ μ₁ μ₂ a₁ a₂ a₃ â) (h₁ : 0 < q₁₂)
    (h₂ : 0 < q₂₁) (hb : b₁ < b₂) :
    (∀ x₀ ∈ Icc (0 : ℝ) 1, ∀ i, ∀ᵐ ω ∂switchingMeasure q₁₂ q₂₁, ∃ T₀, ∀ t, T₀ ≤ t →
      switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω t < a₂) ∧
    ∀ D ⊆ Ioo a₂ a₃, ∀ J, ¬IsRecurrentWRT (switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁) (regime q₁₂ q₂₁)
      (switchingMeasure q₁₂ q₂₁) D J := by
  obtain ⟨ha1h, hha2⟩ := h.a₁_lt_hat_and_hat_lt_a₂ hb
  refine ⟨fun x₀ hx₀ i => ?_, fun D hD J => ?_⟩
  · filter_upwards [h.ae_trapped_recurrent h₁ h₂ hb hx₀ i] with ω hω
    obtain ⟨T₀, hT₀⟩ := hω.1
    exact ⟨T₀, fun t ht => (hT₀ t ht).2.trans hha2⟩
  · rintro ⟨-, -, -, hvisit⟩
    have hP := isProbabilityMeasure_switchingMeasure h₁ h₂
    set x₀ := (a₁ + â) / 2
    have hx₀ : x₀ ∈ Ioo a₁ â := ⟨by simp only [x₀]; linarith, by simp only [x₀]; linarith⟩
    have hx₀D : x₀ ∉ D := fun hx => absurd ((hD hx).1) (not_lt.2 (hx₀.2.trans hha2).le)
    have hx₀01 : x₀ ∈ Ioo (0 : ℝ) 1 := ⟨h.a₁_nonneg.trans_lt hx₀.1, hx₀.2.trans h.hat_lt_one⟩
    obtain ⟨ω, ⟨t, ht, hXD, -⟩, hω⟩ := ((hvisit x₀ ⟨hx₀01, hx₀D⟩ 0).and
      (h.ae_forall_mem_Ioo_of_mem h₁ h₂ hha2.le hx₀ 0)).exists
    exact absurd ((hD hXD).1) (not_lt.2 ((hω t ht).2.trans hha2).le)

/-- **Positive recurrence.** In the fixed-point configuration (`IsFixedPointConfig`) with `b₁ < b₂`,
for all switching rates `q₁₂, q₂₁ > 0`, from every `x₀ ∈ [0, 1]` and every initial regime, almost
surely `x(t) ∈ (a₁, â)` for all large `t` and `x` is in every `(c, d)` with `a₁ ≤ c < d ≤ â` at
arbitrarily large times; and for each such `(c, d)` the family of paths is positive recurrent with
respect to `(c, d) × {0, 1}` (`IsPositiveRecurrentWRT`).

Source: derived here. A. Y. Vlasic, "Markovian Switching of Mutation Rates in Evolutionary Network
Dynamics", International Game Theory Review 23(3) (2021) 2150001,
https://doi.org/10.1142/S0219198921500018; numbering of arXiv:2005.00900v1 (the version read),
Theorem 3.19, for the process `Y(t) = (x(t), r(t))` of Section 2.2 with `μ₁ < μ_c < μ₂`, states
positive recurrence for the switching rates of Corollary 3.13. -/
theorem positive_recurrent_of_lt (h : IsFixedPointConfig b₁ b₂ μ₁ μ₂ a₁ a₂ a₃ â)
    (h₁ : 0 < q₁₂) (h₂ : 0 < q₂₁) (hb : b₁ < b₂) :
    (∀ x₀ ∈ Icc (0 : ℝ) 1, ∀ i, ∀ᵐ ω ∂switchingMeasure q₁₂ q₂₁,
      (∃ T₀, ∀ t, T₀ ≤ t → switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω t ∈ Ioo a₁ â) ∧
      ∀ c d, a₁ ≤ c → c < d → d ≤ â → ∀ T₀, ∃ t, T₀ ≤ t ∧
        switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω t ∈ Ioo c d) ∧
    ∀ c d, a₁ ≤ c → c < d → d ≤ â → IsPositiveRecurrentWRT (switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁)
      (regime q₁₂ q₂₁) (switchingMeasure q₁₂ q₂₁) (Ioo c d) univ := by
  refine ⟨fun x₀ hx₀ i => h.ae_trapped_recurrent h₁ h₂ hb hx₀ i, fun c d hc hcd hd => ?_⟩
  have hrec := (invariant_recurrent_of_lt h h₁ h₂ hb).2 c d hc hcd hd
  exact ⟨hrec, hrec.2.1, hrec.2.2.1⟩

/-- **Symmetric payoffs.** In the fixed-point configuration (`IsFixedPointConfig`) with `b₁ = b₂`,
`â = a₂ = 1/2`, and for all switching rates `q₁₂, q₂₁ > 0` and every initial regime:
* from `x₀ ∈ [0, 1/2)`, almost surely `x(t) < 1/2` for all `t ≥ 0`, `x(t) ∈ (a₁, 1/2)` for all large
  `t`, and `x` is in every `(c, 1/2)` with `c < 1/2` at arbitrarily large times;
* from `x₀ ∈ (1/2, 1]`, almost surely `x(t) > 1/2` for all `t ≥ 0`, `x(t) ∈ (1/2, a₃)` for all large
  `t`, and `x` is in every `(1/2, c)` with `c > 1/2` at arbitrarily large times.

Source: derived here. A. Y. Vlasic, "Markovian Switching of Mutation Rates in Evolutionary Network
Dynamics", International Game Theory Review 23(3) (2021) 2150001,
https://doi.org/10.1142/S0219198921500018; numbering of arXiv:2005.00900v1 (the version read),
Theorem 3.21, for the process `Y(t) = (x(t), r(t))` of Section 2.2 with `μ₁ < μ_c < μ₂`, states that
from `[0, â)` or `(â, 1]` the process eventually evolves in `(a₁, â)` or `(â, a₃)` and is recurrent
there. -/
theorem symmetric_payoffs (h : IsFixedPointConfig b₁ b₂ μ₁ μ₂ a₁ a₂ a₃ â) (h₁ : 0 < q₁₂)
    (h₂ : 0 < q₂₁) (hb : b₁ = b₂) :
    â = 1 / 2 ∧ a₂ = 1 / 2 ∧
    (∀ x₀ ∈ Ico (0 : ℝ) (1 / 2), ∀ i, ∀ᵐ ω ∂switchingMeasure q₁₂ q₂₁,
      (∀ t, 0 ≤ t → switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω t < 1 / 2) ∧
      (∃ T₀, ∀ t, T₀ ≤ t → switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω t ∈ Ioo a₁ (1 / 2)) ∧
      ∀ c < 1 / 2, ∀ T₀, ∃ t, T₀ ≤ t ∧
        switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω t ∈ Ioo c (1 / 2)) ∧
    (∀ x₀ ∈ Ioc (1 / 2 : ℝ) 1, ∀ i, ∀ᵐ ω ∂switchingMeasure q₁₂ q₂₁,
      (∀ t, 0 ≤ t → 1 / 2 < switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω t) ∧
      (∃ T₀, ∀ t, T₀ ≤ t → switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω t ∈ Ioo (1 / 2) a₃) ∧
      ∀ c > 1 / 2, ∀ T₀, ∃ t, T₀ ≤ t ∧
        switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω t ∈ Ioo (1 / 2) c) := by
  obtain ⟨hhat, ha₂⟩ := h.hat_eq_half_and_a₂_eq_half hb
  -- the side below `1 / 2`, for any configuration with `â = a₂ = 1 / 2`
  have below : ∀ {b₁ b₂ a₁ a₂ a₃ â : ℝ}, IsFixedPointConfig b₁ b₂ μ₁ μ₂ a₁ a₂ a₃ â →
      â = 1 / 2 → a₂ = 1 / 2 → ∀ x₀ ∈ Ico (0 : ℝ) (1 / 2), ∀ i,
      ∀ᵐ ω ∂switchingMeasure q₁₂ q₂₁,
      (∀ t, 0 ≤ t → switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω t < 1 / 2) ∧
      (∃ T₀, ∀ t, T₀ ≤ t → switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω t ∈ Ioo a₁ (1 / 2)) ∧
      ∀ c < 1 / 2, ∀ T₀, ∃ t, T₀ ≤ t ∧
        switchedPath b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω t ∈ Ioo c (1 / 2) := by
    intro b₁ b₂ a₁ a₂ a₃ â h hhat ha₂ x₀ hx₀ i
    subst hhat
    have hle : 1 / 2 ≤ a₂ := ha₂.symm.le
    filter_upwards [ae_isGoodPath' h₁ h₂ i] with ω hω
    obtain ⟨n, hn⟩ := h.exists_stateAtJump_mem_Ioo_of_lt hle hx₀ hω
    refine ⟨fun t ht => ?_, ⟨_, fun t ht => switchedPath_mem_of_invariant h₁ h₂ hω.tendsto
      (h.flow_mem_Ioo_a₁_hat hle) hn ht⟩,
      fun c hc T₀ => h.frequently_mem_Ioo_hat h₁ h₂ hle hx₀ hω hc T₀⟩
    exact (switchedPath_mem_of_invariant h₁ h₂ hω.tendsto (h.flow_mem_Ico_zero_hat hle) (n := 0)
      (show stateAtJump b₁ b₂ μ₁ μ₂ q₁₂ q₂₁ x₀ i ω 0 ∈ Ico (0 : ℝ) (1 / 2) from hx₀)
      (by rw [jumpTime_zero]; exact ht)).2
  refine ⟨hhat, ha₂, below h hhat ha₂, fun x₀ hx₀ i => ?_⟩
  have hx₀' : x₀ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx₀.1], hx₀.2⟩
  filter_upwards [below h.mirror (by rw [hhat]; norm_num) (by rw [ha₂]; norm_num) (1 - x₀)
    ⟨by linarith [hx₀.2], by linarith [hx₀.1]⟩ i] with ω ⟨hlt, ⟨T₀, hT₀⟩, hvis⟩
  refine ⟨fun t ht => ?_, ⟨max T₀ 0, fun t ht => ?_⟩, fun c hc T₁ => ?_⟩
  · have := hlt t ht
    rw [h.switchedPath_eq_one_sub_mirror h₁ h₂ hx₀' i ω ht]; linarith
  · have := hT₀ t ((le_max_left _ _).trans ht)
    rw [h.switchedPath_eq_one_sub_mirror h₁ h₂ hx₀' i ω ((le_max_right _ _).trans ht)]
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  · obtain ⟨t, ht, hX⟩ := hvis (1 - c) (by linarith) (max T₁ 0)
    refine ⟨t, (le_max_left _ _).trans ht, ?_⟩
    rw [h.switchedPath_eq_one_sub_mirror h₁ h₂ hx₀' i ω ((le_max_right _ _).trans ht)]
    exact ⟨by linarith [hX.2], by linarith [hX.1]⟩

end Main

end Domains.Biology.Dynamics.SwitchedReplicatorMutator
