/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.ScreeningMoralHazard
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Order.Compact

/-!
# Large payments are never optimal

In the screening model, `Payments.pointwise` compares the principal's payoff at each type
with the payoff from paying nothing. This comparison needs neither a measure on types nor a
choice of least-cost efforts. `Payments.result` separates existence of such a choice from the
measurability condition used for expected profit.

Outputs are indexed by `Fin (N + 1)`. The lowest and highest outputs coincide when `N = 0`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Finset Domains.Economics.ScreeningMoralHazard

namespace Payments

variable {Θ E : Type*} [MetricSpace E] {N : ℕ} {M : Model Θ E (N + 1)}

/-- The principal's profit at type `θ`, namely `Model.principalPayoff` at the effort and
contract assigned by `m`. -/
def profit (m : Mechanism M) (θ : Θ) : ℝ := M.principalPayoff θ (m.effort θ) (m.contract θ)

/-- The highest output minus the lowest, zero for a single output. -/
def spread (M : Model Θ E (N + 1)) : ℝ := M.output (Fin.last N) - M.output 0

private lemma bounds (M : Model Θ E (N + 1)) (θ : Θ) (e : E) :
    M.output 0 ≤ M.principalPayoff θ e 0 ∧ M.principalPayoff θ e 0 ≤ M.output (Fin.last N) := by
  have av (x : ℝ) : ∑ i, M.prob θ e i * x = x := by rw [← sum_mul, M.sum_prob, one_mul]
  simp only [Model.principalPayoff, Pi.zero_apply, sub_zero]
  constructor
  · exact (av _).symm.le.trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (M.output_strictMono.monotone (Fin.zero_le i)) (M.prob_nonneg θ e i))
  · exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (M.output_strictMono.monotone
      (Fin.le_last i)) (M.prob_nonneg θ e i)).trans (av _).le

/-- **Pointwise comparison with the zero contract.** Consider a screening model with a metric
effort space and a nonempty finite list of strictly increasing real outputs. Every output has
probability at least `p > 0` at every type and effort. If an incentive-compatible mechanism
with nonnegative payments pays strictly more than `spread M / p²` at some report and output,
the principal's profit at every type is strictly below the lowest output. Under the zero
contract the profit at that type is at least the lowest output for every effort. No measure
on types or choice of least-cost efforts is required.

Source: [D. Gottlieb and H. Moreira, Simple contracts with adverse selection and moral hazard,
Theoretical Economics 17(3) (2022), 1357–1401 (Assumption 1 and Lemma 1, Appendix A,
Steps 1 and 2)][gottlieb2022simple] (not read; unverified). -/
lemma pointwise (m : Mechanism M) {p : ℝ} (hp : 0 < p) (low : ∀ θ e i, p ≤ M.prob θ e i)
    (θ₀ : Θ) (i₀ : Fin (N + 1)) (hi : spread M / p ^ 2 < m.contract θ₀ i₀) (θ : Θ) :
    profit m θ < M.output 0 ∧ ∀ e, M.output 0 ≤ M.principalPayoff θ e 0 := by
  refine ⟨?_, fun e => (bounds M θ e).1⟩
  let e := m.effort θ
  have lp := low θ e i₀
  have sp : M.prob θ e i₀ ≤ 1 :=
    (single_le_sum (fun i _ => M.prob_nonneg θ e i) (mem_univ i₀)).trans_eq (M.sum_prob θ e)
  have big : spread M < ∑ i, M.prob θ e i * m.contract θ₀ i := calc
    _ < m.contract θ₀ i₀ * p ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hp)).mp hi
    _ ≤ m.contract θ₀ i₀ * M.prob θ e i₀ := mul_le_mul_of_nonneg_left
      ((sq_le hp.le (lp.trans sp)).trans lp) (m.limitedLiability θ₀ i₀)
    _ = M.prob θ e i₀ * m.contract θ₀ i₀ := mul_comm _ _
    _ ≤ _ := single_le_sum (fun i _ => mul_nonneg (M.prob_nonneg θ e i)
      (m.limitedLiability θ₀ i)) (mem_univ i₀)
  -- Use the same effort on both sides of incentive compatibility.
  have ic := m.incentiveCompatible θ θ₀ e
  unfold Model.agentPayoff at ic
  have cap := (bounds M θ e).2
  change M.principalPayoff θ e (m.contract θ) < _
  simp only [Model.principalPayoff, Pi.zero_apply, sub_zero, mul_sub, sum_sub_distrib] at cap ⊢
  exact sub_lt_comm.mpr ((sub_le_sub_right cap _).trans_lt
    (big.trans_le ((sub_le_sub_iff_right _).mp ic)))

/-- A mechanism offering the zero contract to every type and recommending the specified
cost-minimizing effort for each type. -/
def free (M : Model Θ E (N + 1)) (e : Θ → E)
    (h : ∀ θ a, M.cost θ (e θ) ≤ M.cost θ a) : Mechanism M where
  contract _ _ := 0
  effort := e
  limitedLiability _ _ := le_rfl
  incentiveCompatible := by
    intro θ _ a
    simpa [Model.agentPayoff] using h θ a

/-- A mechanism is optimal if its profit is integrable and its expectation is at least that
of every mechanism with integrable profit under the same measure on types. -/
def optimal [MeasurableSpace Θ] (μ : Measure Θ) (m : Mechanism M) : Prop :=
  Integrable (profit m) μ ∧ ∀ n : Mechanism M, Integrable (profit n) μ →
    (∫ θ, profit n θ ∂μ) ≤ ∫ θ, profit m θ ∂μ

variable [TopologicalSpace Θ] [MeasurableSpace Θ] [CompactSpace E] [Nonempty E]

/-- **Large payments are never optimal.** Consider the screening model with nonempty type
space carrying a Borel probability measure and a nonempty compact metric effort space. The
`N + 1` real outputs are strictly increasing; `spread M` is the highest minus the lowest.
Costs and output probabilities are jointly continuous in effort and type. Each output has
probability at least `p > 0` at every type and effort.

There exists a choice of least-cost efforts for which offering zero payments to every type
is incentive compatible and satisfies limited liability. For any such choice with measurable
output probabilities, the resulting profit is integrable. Its expectation strictly exceeds
that of any mechanism with integrable profit paying more than `spread M / p²` at some report
and output, so that mechanism is not optimal. Every optimum pays at most this bound at every
report and output and hence is bounded. The comparison is over mechanisms with integrable
profit, not just those offering a single contract.

The pointwise comparison is `Payments.pointwise`. Here the measurability of the probabilities
under the chosen efforts is an additional hypothesis, not a conclusion about selection.
The probability measure already implies that types exist. The Borel convention and joint
continuity are retained as model assumptions; effort continuity suffices for existence of
minimizers by `IsCompact.exists_isMinOn`.

Source: [D. Gottlieb and H. Moreira, Simple contracts with adverse selection and moral hazard,
Theoretical Economics 17(3) (2022), 1357–1401 (Assumption 1 and Lemma 1, Appendix A,
Steps 1 and 2)][gottlieb2022simple] (not read; unverified). -/
lemma result [_nt : Nonempty Θ] [_bt : BorelSpace Θ] (M : Model Θ E (N + 1))
    (μ : Measure Θ) [IsProbabilityMeasure μ]
    (_hc : Continuous (fun z : E × Θ => M.cost z.2 z.1))
    (_hq : ∀ i, Continuous (fun z : E × Θ => M.prob z.2 z.1 i))
    (p : ℝ) (hp : 0 < p) (low : ∀ θ e i, p ≤ M.prob θ e i) :
    (∃ e : Θ → E, ∃ h : ∀ θ a, M.cost θ (e θ) ≤ M.cost θ a, (free M e h).OffersSingleContract 0) ∧
    ∀ e : Θ → E, ∀ h : ∀ θ a, M.cost θ (e θ) ≤ M.cost θ a,
    (∀ i, Measurable (fun θ => M.prob θ (e θ) i)) →
    Integrable (profit (free M e h)) μ ∧
    (∀ m : Mechanism M, Integrable (profit m) μ → ∀ θ i, spread M / p ^ 2 < m.contract θ i →
      (∫ y, profit m y ∂μ) < (∫ y, profit (free M e h) y ∂μ) ∧ ¬optimal μ m) ∧
    ∀ m : Mechanism M, optimal μ m → (∀ θ i, m.contract θ i ≤ spread M / p ^ 2) ∧ m.IsBounded := by
  constructor
  · have ex (θ : Θ) :=
      isCompact_univ.exists_isMinOn Set.univ_nonempty (M.continuous_cost θ).continuousOn
    choose e he using ex
    exact ⟨e, fun θ a => (he θ).2 (Set.mem_univ a), fun _ => rfl⟩
  intro e h hm
  have hz : Integrable (profit (free M e h)) μ := by
    have meas : Measurable (profit (free M e h)) := by
      change Measurable (fun θ => ∑ i, M.prob θ (e θ) i * (M.output i - 0))
      exact Finset.measurable_fun_sum _ fun i _ => (hm i).mul_const _
    exact Integrable.of_mem_Icc (M.output 0) (M.output (Fin.last N)) meas.aemeasurable
      (Eventually.of_forall fun θ => bounds M θ (e θ))
  have better (m : Mechanism M) (hi : Integrable (profit m) μ) (θ i)
      (hover : spread M / p ^ 2 < m.contract θ i) :
      (∫ y, profit m y ∂μ) < (∫ y, profit (free M e h) y ∂μ) ∧ ¬optimal μ m := by
    have g (y : Θ) : 0 < profit (free M e h) y - profit m y := by
      have t := pointwise m hp low θ i hover y
      exact sub_pos.mpr (t.1.trans_le (t.2 (e y)))
    have gap : 0 < ∫ y, profit (free M e h) y - profit m y ∂μ := by
      rw [integral_pos_iff_support_of_nonneg (fun y => (g y).le) (hz.sub hi),
        Function.support_eq_univ (fun y => (g y).ne'), measure_univ]
      exact zero_lt_one
    rw [integral_sub hz hi] at gap
    exact ⟨sub_pos.mp gap, fun hopt => (sub_pos.mp gap).not_ge (hopt.2 _ hz)⟩
  refine ⟨hz, better, ?_⟩
  intro m hopt
  have b (θ i) : m.contract θ i ≤ spread M / p ^ 2 :=
    le_of_not_gt fun hi => (better m hopt.1 θ i hi).2 hopt
  exact ⟨b, _, b⟩

end Payments
