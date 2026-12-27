/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.ScreeningMoralHazard
public import Mathlib.Topology.Order
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Bilateral free disposal and single contracts

In the model of screening with moral hazard under limited liability (`Model`) with a low and a
high effort, Gottlieb and Moreira order the types by a weak order under which higher types have
incremental output distributions larger in the sense of first-order stochastic dominance and
smaller incremental costs. Their Proposition 3 says that an optimal mechanism among those whose
contracts all satisfy bilateral free disposal, so that both the payment and the principal's net
output are nondecreasing in output, offers a single contract; its proof replaces a mechanism by a
single contract that gives the principal at least as much from every type. This file proves that
step for a mechanism whose types exerting high effort have a least element under the order, or
are absent.

## Main results

* `bilateral_free_disposal_single_contract_dominance`: the theorem.

## Implementation notes

The two efforts are `false` (low, `e = 0`) and `true` (high, `e = 1`). A type's incremental
expected payment `∑_i (p^θ_{1,i} - p^θ_{0,i}) g_i` under a vector `g` is the payment gain
`paymentGain M.prob θ true false g`, and the weak order is a relation `r` with `r θ θ'` read as
`θ ⪰ θ'`. The single contract scales the contract `w*` of the least working type `θ*` by a
factor `α ∈ [0, 1]` (`α = 0` when `θ*`'s incremental cost is not positive): `θ*`'s incentive to
work then binds when that cost is nonnegative and is slack when it is negative. The single
contract is `0` when no type works. Every type then pays no more at its old effort, every working
type still works, and a type that starts working does not lower the principal's payoff, by
assumption 3, since `x - αw*` is nondecreasing.

## References

* [D. Gottlieb and H. Moreira, *Simple contracts with adverse selection and moral hazard*
  (Section 3, Proposition 3, pp. 1370–1371; Appendix A, the proof of Proposition 3, case (i),
  pp. 1391–1392)][gottlieb2022simple]
-/

@[expose] public section

namespace Domains.Economics.ScreeningMoralHazardBilateralFreeDisposal

open Finset
open Domains.Economics.ScreeningMoralHazard

variable {Θ : Type*} {N : ℕ}

-- The high effort's expected payment minus the low effort's is the payment gain.
private theorem sum_prob_sub_sum_prob (M : Model Θ Bool N) (θ : Θ) (w : Fin N → ℝ) :
    ∑ i, M.prob θ true i * w i - ∑ i, M.prob θ false i * w i =
      paymentGain M.prob θ true false w := by
  simp only [paymentGain, ← sum_sub_distrib, sub_mul]

-- Offering the contract `w ≥ 0` to every type, each type working exactly when its payment gain
-- covers its incremental cost, is a mechanism.
private noncomputable def singleContract (M : Model Θ Bool N) (w : Fin N → ℝ)
    (hw : ∀ i, 0 ≤ w i) : Mechanism M where
  contract _ := w
  effort θ := decide (M.cost θ true - M.cost θ false ≤ paymentGain M.prob θ true false w)
  limitedLiability _ i := hw i
  incentiveCompatible θ _ e' := by
    have h := sum_prob_sub_sum_prob M θ w
    simp only [Model.agentPayoff]
    by_cases hθ : M.cost θ true - M.cost θ false ≤ paymentGain M.prob θ true false w
    · simp only [hθ, decide_true]
      cases e' <;> linarith
    · simp only [hθ, decide_false]
      cases e' <;> linarith

-- If a contract `w̄ ≥ 0` with `x - w̄` nondecreasing costs every type no more at its old effort
-- than its own contract, and every working type still works under `w̄`, then offering `w̄` to
-- every type gives the principal at least as much from each type.
private theorem principalPayoff_le_singleContract (M : Model Θ Bool N)
    (hrise : ∀ θ (g : Fin N → ℝ), Monotone g → 0 ≤ paymentGain M.prob θ true false g)
    (m : Mechanism M) (w : Fin N → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hnet : Monotone fun i => M.output i - w i)
    (hpay : ∀ θ, ∑ i, M.prob θ (m.effort θ) i * w i ≤
      ∑ i, M.prob θ (m.effort θ) i * m.contract θ i)
    (hwork : ∀ θ, m.effort θ = true →
      M.cost θ true - M.cost θ false ≤ paymentGain M.prob θ true false w) (θ : Θ) :
    M.principalPayoff θ (m.effort θ) (m.contract θ) ≤
      M.principalPayoff θ ((singleContract M w hw).effort θ) w := by
  have hold : M.principalPayoff θ (m.effort θ) (m.contract θ) ≤
      M.principalPayoff θ (m.effort θ) w := by
    simp only [Model.principalPayoff, mul_sub, sum_sub_distrib]
    linarith [hpay θ]
  have hup : M.principalPayoff θ false w ≤ M.principalPayoff θ true w := by
    have h := hrise θ _ hnet
    have he : M.principalPayoff θ true w - M.principalPayoff θ false w =
        paymentGain M.prob θ true false fun i => M.output i - w i := by
      simp only [Model.principalPayoff, paymentGain, ← sum_sub_distrib, sub_mul]
    linarith
  have heff : (singleContract M w hw).effort θ =
      decide (M.cost θ true - M.cost θ false ≤ paymentGain M.prob θ true false w) := rfl
  cases hθ : m.effort θ with
  | true =>
    rw [hθ] at hold
    rw [heff, decide_eq_true (hwork θ hθ)]
    exact hold
  | false =>
    rw [hθ] at hold
    cases (singleContract M w hw).effort θ with
    | false => exact hold
    | true => exact hold.trans hup

/-- **Under bilateral free disposal a single contract dominates a menu whose working types have a
least element.** In a model `M` of screening with moral hazard under limited liability whose
efforts are `false` (low, $e = 0$) and `true` (high, $e = 1$), let the types form a compact
topological space with a continuous weak order $\succeq$, written `r` ($\theta \succeq \theta'$
when `r θ θ'`): complete and transitive, with closed upper and lower contour sets. Write
$\Delta p^\theta = p^\theta_1 - p^\theta_0$ and $\Delta c^\theta = c^\theta_1 - c^\theta_0$, so
that $\sum_i \Delta p^\theta_i g_i$ is the payment gain of moving from low to high effort under
$g \in \mathbb{R}^N$ (`paymentGain`), and call $g$ nondecreasing if $g_1 \le \dots \le g_N$.
Assume:

1. if $\theta_H \succeq \theta_L$, then
    $\sum_i \Delta p^{\theta_H}_i g_i \ge \sum_i \Delta p^{\theta_L}_i g_i$ for every
    nondecreasing $g$;
2. if $\theta_H \succeq \theta_L$, then $\Delta c^{\theta_H} \le \Delta c^{\theta_L}$;
3. $\sum_i \Delta p^\theta_i g_i \ge 0$ for every type $\theta$ and every nondecreasing $g$.

Let `m` be a mechanism $(w, e)$ every contract of which satisfies bilateral free disposal: both
$w^\theta$ and the principal's net output $x - w^\theta$ are nondecreasing. Suppose that no type
exerts high effort, or that some type $\theta^*$ with $e(\theta^*) = 1$ has
$\theta \succeq \theta^*$ for every type $\theta$ with $e(\theta) = 1$. Then there is a contract
$\bar w$ satisfying limited liability and bilateral free disposal such that offering $\bar w$ to
every type, with type $\theta$ exerting high effort exactly when
$\sum_i \Delta p^\theta_i \bar w_i \ge \Delta c^\theta$, is a mechanism, so that each type's
effort is optimal under $\bar w$, and the principal gets at least as much from every type:
$u^\theta_{\bar e(\theta)}(\bar w) \ge u^\theta_{e(\theta)}(w^\theta)$ for every $\theta$, where $u$
is the principal's payoff (`Model.principalPayoff`).

The compactness of the types and the completeness, transitivity and continuity of the order are
the source's hypotheses, under which the types exerting high effort, when there are some, have an
infimum. Here a least type exerting high effort, or none, is assumed instead, and the proof uses
none of these hypotheses.

Source's version: Gottlieb and Moreira state Proposition 3 for their model with a probability
measure on the types: under assumptions 1 and 2, among the mechanisms satisfying bilateral free
disposal there is an essentially unique optimal one, and it offers a single contract. Assumption 2
is their displayed condition on incremental costs, which their text calls nondecreasing. In case
(i) of their proof, when the infimum of the types exerting high effort exerts high effort itself,
they compare the principal's profit from each type under the mechanism and under the single
contract above, in steps (a)–(c), and integrate; this theorem states that comparison for each
type. Assumption 3, which their step (b) uses, is stated here explicitly. When no type exerts high
effort, the single contract here is $\bar w = 0$, where their case (ii) offers the contract of a
least type.

Source: [D. Gottlieb and H. Moreira, *Simple contracts with adverse selection and moral hazard*
(Section 3, Proposition 3, p. 1371; Appendix A, the proof of Proposition 3, case (i),
pp. 1391–1392)][gottlieb2022simple]. -/
theorem bilateral_free_disposal_single_contract_dominance [TopologicalSpace Θ]
    [_hΘ : CompactSpace Θ] (M : Model Θ Bool N) (r : Θ → Θ → Prop)
    (_htotal : ∀ θ θ', r θ θ' ∨ r θ' θ) (_htrans : ∀ θ θ' θ'', r θ θ' → r θ' θ'' → r θ θ'')
    (_hclosed : ∀ θ, IsClosed {θ' | r θ' θ} ∧ IsClosed {θ' | r θ θ'})
    (hincr : ∀ θH θL, r θH θL → ∀ g : Fin N → ℝ, Monotone g →
      paymentGain M.prob θL true false g ≤ paymentGain M.prob θH true false g)
    (hcost : ∀ θH θL, r θH θL →
      M.cost θH true - M.cost θH false ≤ M.cost θL true - M.cost θL false)
    (hrise : ∀ θ (g : Fin N → ℝ), Monotone g → 0 ≤ paymentGain M.prob θ true false g)
    (m : Mechanism M)
    (hbfd : ∀ θ, Monotone (m.contract θ) ∧ Monotone fun i => M.output i - m.contract θ i)
    (hleast : (∀ θ, m.effort θ = false) ∨
      ∃ θs, m.effort θs = true ∧ ∀ θ, m.effort θ = true → r θ θs) :
    ∃ w : Fin N → ℝ, (∀ i, 0 ≤ w i) ∧ (Monotone w ∧ Monotone fun i => M.output i - w i) ∧
      ∃ m' : Mechanism M, m'.OffersSingleContract w ∧
        (∀ θ, m'.effort θ = true ↔
          M.cost θ true - M.cost θ false ≤ paymentGain M.prob θ true false w) ∧
        ∀ θ, M.principalPayoff θ (m.effort θ) (m.contract θ) ≤
          M.principalPayoff θ (m'.effort θ) w := by
  have hx : Monotone M.output := M.output_strictMono.monotone
  rcases hleast with hnone | ⟨θs, hθs, hleast⟩
  · -- No type works: the zero contract.
    have hnet : Monotone fun i => M.output i - (0 : Fin N → ℝ) i := by simpa using hx
    refine ⟨0, fun _ => le_rfl, ⟨monotone_const, hnet⟩, singleContract M 0 fun _ => le_rfl,
      fun _ => rfl, fun _ => decide_eq_true_iff, fun θ => ?_⟩
    refine principalPayoff_le_singleContract M hrise m 0 (fun _ => le_rfl) hnet (fun θ => ?_)
      (fun θ h => absurd (h.symm.trans (hnone θ)) (by decide)) θ
    simp only [Pi.zero_apply, mul_zero, sum_const_zero]
    exact sum_nonneg fun i _ => mul_nonneg (M.prob_nonneg _ _ _) (m.limitedLiability θ i)
  · -- `θs` is a least working type: scale its contract until its incentive to work binds, or
    -- by `0` when its incremental cost is negative, where that incentive is slack.
    obtain ⟨hws, hws_net⟩ := hbfd θs
    set ws := m.contract θs with hws_def
    set a := paymentGain M.prob θs true false ws with ha_def
    set dc := M.cost θs true - M.cost θs false with hdc_def
    have hIC : dc ≤ a := by
      have h := m.incentiveCompatible θs θs false
      rw [hθs] at h
      simp only [Model.agentPayoff] at h
      linarith [sum_prob_sub_sum_prob M θs ws]
    set α : ℝ := if dc ≤ 0 then 0 else dc / a with hα_def
    have hα : 0 ≤ α ∧ α ≤ 1 ∧ dc ≤ α * a := by
      by_cases hdc : dc ≤ 0
      · rw [hα_def, ite_eq_left hdc, zero_mul]
        exact ⟨le_rfl, zero_le_one, hdc⟩
      · have hdc' : 0 < dc := lt_of_not_ge hdc
        have ha : 0 < a := hdc'.trans_le hIC
        rw [hα_def, ite_eq_right hdc]
        refine ⟨(div_pos hdc' ha).le, (div_le_one ha).2 hIC, ?_⟩
        rw [div_mul_cancel₀ dc ha.ne']
    obtain ⟨hα0, hα1, hαa⟩ := hα
    set w : Fin N → ℝ := fun i => α * ws i with hw_def
    have hw0 (i : Fin N) : 0 ≤ w i := mul_nonneg hα0 (m.limitedLiability θs i)
    have hw : Monotone w := fun i j hij => mul_le_mul_of_nonneg_left (hws hij) hα0
    have hnet : Monotone fun i => M.output i - w i := by
      intro i j hij
      have h : M.output j - w j - (M.output i - w i) = (1 - α) * (M.output j - M.output i) +
          α * (M.output j - ws j - (M.output i - ws i)) := by
        simp only [hw_def]
        ring
      have h1 : 0 ≤ (1 - α) * (M.output j - M.output i) :=
        mul_nonneg (by linarith) (sub_nonneg.2 (hx hij))
      have h2 : 0 ≤ α * (M.output j - ws j - (M.output i - ws i)) :=
        mul_nonneg hα0 (sub_nonneg.2 (hws_net hij))
      linarith
    have hgain (θ : Θ) : paymentGain M.prob θ true false w =
        α * paymentGain M.prob θ true false ws := by
      simp only [paymentGain, hw_def, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    have hwork (θ : Θ) (h : m.effort θ = true) :
        M.cost θ true - M.cost θ false ≤ paymentGain M.prob θ true false w := by
      have hr := hleast θ h
      have h1 := hincr θ θs hr w hw
      have h2 := hcost θ θs hr
      rw [hgain θs] at h1
      linarith
    have hpay (θ : Θ) : ∑ i, M.prob θ (m.effort θ) i * w i ≤
        ∑ i, M.prob θ (m.effort θ) i * m.contract θ i := by
      have h := m.incentiveCompatible θ θs (m.effort θ)
      simp only [Model.agentPayoff] at h
      have hle : ∑ i, M.prob θ (m.effort θ) i * w i ≤ ∑ i, M.prob θ (m.effort θ) i * ws i :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (m.limitedLiability θs i) hα1) (M.prob_nonneg _ _ _)
      linarith
    exact ⟨w, hw0, ⟨hw, hnet⟩, singleContract M w hw0, fun _ => rfl, fun _ => decide_eq_true_iff,
      principalPayoff_le_singleContract M hrise m w hw0 hnet hpay hwork⟩

end Domains.Economics.ScreeningMoralHazardBilateralFreeDisposal
