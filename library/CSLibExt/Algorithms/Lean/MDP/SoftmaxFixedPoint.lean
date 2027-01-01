/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.PerformanceDifference
public import MathlibExt.Analysis.SpecialFunctions.LogSumExp
import MathlibExt.Analysis.Convex.BrouwerFixedPoint
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-! # Policies that are the soft-max of their own action values

In a finite discounted Markov decision process, this file studies the policies with `π(a | s) ∝ exp
(Q^π(s, a) / α)` for every state `s`: the soft-max of their own action values at temperature `α > 0`
(`IsSoftmaxFixedPoint`). In the tabular case, when every state is visited, they are the fixed points
of policy gradient with an entropy bonus of coefficient `α` at each state and the plain action
values `Q^π`: this is in Section 3 of the paper of O'Donoghue, Munos, Kavukcuoglu and Mnih cited
below.

With `k ≥ 1` actions let `w` solve `w e^w = (k - 1) / e` (the value of the Lambert function at
`(k - 1) / e`; `w ≈ 0.278` for two actions).

* `softmax_average_gap`: the soft-max average of a vector at temperature `α` is below its largest
  entry by at most `α w`, with equality for one entry `m` and all others `m - α (1 + w)`; `w`
  exists, is unique, and `w ≤ log k`.
* `softmaxFixedPoint_loss`: such policies exist (Brouwer's theorem on the product of simplices);
  each of them has `0 ≤ T*Q^π - Q^π ≤ γ α w`, `0 ≤ Q* - Q^π ≤ γ α w / (1 - γ)` and
  `0 ≤ V* - V^π ≤ α w / (1 - γ)`; and a process with one state attains the last bound.
* `two_softmaxFixedPoints`: for `γ = 99/100` and `α = 1`, a process with two states and two actions
  has two such policies with values at most `3/4` and at least `5` at the same state.

## References

* [B. O'Donoghue, R. Munos, K. Kavukcuoglu and V. Mnih, *Combining Policy Gradient and
  Q-Learning*, ICLR 2017 (read: Section 3)][odonoghue2017combining]
-/

@[expose] public section

open Finset

namespace Cslib.Algorithms.Lean.MarkovDecision.SoftmaxFixedPoint

/-! ### The soft-max average and the largest entry -/

section Gap

open Real

-- `v ↦ v e^v` is strictly increasing on `[0, ∞)`.
private theorem mul_exp_strictMonoOn : StrictMonoOn (fun v : ℝ ↦ v * exp v) (Set.Ici 0) := by
  intro a ha b _ hab
  simp only [Set.mem_Ici] at ha
  exact mul_lt_mul hab (exp_le_exp.2 hab.le) (exp_pos a) (by linarith)

-- A solution of `v e^v = c` with `c ≥ 0` is nonnegative.
private theorem nonneg_of_mul_exp_eq {c v : ℝ} (hc : 0 ≤ c) (hv : v * exp v = c) : 0 ≤ v :=
  nonneg_of_mul_nonneg_left (hc.trans_eq hv.symm) (exp_pos v)

-- For `c ≥ 0` the equation `v e^v = c` has exactly one solution.
private theorem existsUnique_mul_exp_eq {c : ℝ} (hc : 0 ≤ c) : ∃! v : ℝ, v * exp v = c := by
  obtain ⟨v, hv, hve⟩ : c ∈ (fun v : ℝ ↦ v * exp v) '' Set.Icc 0 c := by
    refine intermediate_value_Icc hc (by fun_prop) ⟨by simpa using hc, ?_⟩
    simpa using le_mul_of_one_le_right hc (one_le_exp hc)
  exact ⟨v, hve, fun u hue ↦ mul_exp_strictMonoOn.injOn (nonneg_of_mul_exp_eq hc hue) hv.1
    (hue.trans hve.symm)⟩

-- One entry: `(u - w) e^{-u} ≤ e^{-(1 + w)}`, from `1 + t ≤ e^t`, written for `x ≤ m`.
private theorem exp_mul_sub_le {α m w x : ℝ} (hα : 0 < α) :
    exp (x / α) * ((m - x) - α * w) ≤ α * exp (m / α) * exp (-(1 + w)) := by
  have h := add_one_le_exp ((m - x) / α - w - 1)
  have hx : exp (x / α) = exp (m / α) * exp (-((m - x) / α)) := by
    rw [← exp_add]
    congr 1
    field_simp
    ring
  have e1 : exp ((m - x) / α - w - 1) = exp ((m - x) / α) * exp (-(1 + w)) := by
    rw [← exp_add]
    congr 1
    ring
  rw [e1] at h
  have hpos : 0 < exp (m / α) * exp (-((m - x) / α)) := by positivity
  rw [hx]
  have key : (m - x) - α * w = α * ((m - x) / α - w - 1 + 1) := by field_simp; ring
  rw [key]
  calc exp (m / α) * exp (-((m - x) / α)) * (α * ((m - x) / α - w - 1 + 1))
      ≤ exp (m / α) * exp (-((m - x) / α)) * (α * (exp ((m - x) / α) * exp (-(1 + w)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hα.le) hpos.le
    _ = α * exp (m / α) * exp (-(1 + w)) * (exp (-((m - x) / α)) * exp ((m - x) / α)) := by
        ring
    _ = α * exp (m / α) * exp (-(1 + w)) := by rw [← exp_add, neg_add_cancel, exp_zero, mul_one]

variable {ι : Type*} [Fintype ι] [Nonempty ι]

-- The gap `max x - ∑ i, softmax (x / α) i * x i` as a weighted average of `max x - x i`.
private theorem gap_eq (α : ℝ) (x : ι → ℝ) :
    univ.sup' univ_nonempty x - ∑ i, Real.softmax (fun j ↦ x j / α) i * x i =
      (∑ i, exp (x i / α) * (univ.sup' univ_nonempty x - x i)) / ∑ j, exp (x j / α) := by
  have hZ := Real.sum_exp_pos (fun j ↦ x j / α)
  rw [eq_div_iff hZ.ne']
  simp only [Real.softmax, mul_sub, sum_sub_distrib, sub_mul, ← sum_mul]
  rw [mul_comm]
  congr 1
  rw [sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  field_simp

/-- **For $k \ge 1$ entries and a temperature $\alpha > 0$, the soft-max average of a vector is
below its largest entry by at most $\alpha w$, where $w e^w = (k - 1)/e$, and this bound is
attained.** Let $k \ge 1$ be the number of entries and $\alpha > 0$. There is exactly one real
number $w$ with $w e^w = (k - 1)/e$, and $0 \le w \le \log k$: it is the value of the Lambert
function at $(k - 1)/e$, about $0.278$ for $k = 2$, $0.463$ for $k = 3$ and $1.101$ for $k = 10$.
For $x \in \mathbb{R}^k$ let $p_i = e^{x_i/\alpha} / \sum_j e^{x_j/\alpha}$ be the soft-max weights
at temperature $\alpha$. Then $$0 \le \max_i x_i - \sum_i p_i x_i \le \alpha w,$$ with equality on
the right when one entry is the largest and all the others are smaller than it by $\alpha (1 + w)$.

Since $w \le \log k$, the bound $\alpha w$ is at most $\alpha \log k$.

Source: [B. O'Donoghue, R. Munos, K. Kavukcuoglu and V. Mnih, *Combining Policy Gradient and
Q-Learning*, ICLR 2017 (read: Section 3)][odonoghue2017combining], who bound $\sum_i p_i (\max_j
x_j - x_i)$ by $k \alpha / e$, term by term, for the action values of a policy that is the soft-max
of its own action values. Derived here: the constant $w$ and its optimality, with their proofs. -/
theorem softmax_average_gap (ι : Type*) [Fintype ι] [Nonempty ι] :
    (∃! v : ℝ, v * exp v = (Fintype.card ι - 1) / exp 1) ∧
    ∀ α w : ℝ, 0 < α → w * exp w = (Fintype.card ι - 1) / exp 1 →
      0 ≤ w ∧ w ≤ log (Fintype.card ι) ∧
      (∀ x : ι → ℝ,
        0 ≤ univ.sup' univ_nonempty x - ∑ i, Real.softmax (fun j ↦ x j / α) i * x i ∧
        univ.sup' univ_nonempty x - ∑ i, Real.softmax (fun j ↦ x j / α) i * x i ≤ α * w) ∧
      ∀ (x : ι → ℝ) (i₀ : ι), (∀ i, i ≠ i₀ → x i = x i₀ - α * (1 + w)) →
        univ.sup' univ_nonempty x - ∑ i, Real.softmax (fun j ↦ x j / α) i * x i = α * w := by
  classical
  have hk1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hc0 : 0 ≤ ((Fintype.card ι : ℝ) - 1) / exp 1 := div_nonneg (by linarith) (exp_pos 1).le
  refine ⟨existsUnique_mul_exp_eq hc0, fun α w hα hw ↦ ?_⟩
  have hw0 : 0 ≤ w := nonneg_of_mul_exp_eq hc0 hw
  -- `(k - 1) e^{-(1 + w)} = w`.
  have hkw : ((Fintype.card ι : ℝ) - 1) * exp (-(1 + w)) = w := by
    have : exp (-(1 + w)) = exp (-1) * exp (-w) := by rw [← exp_add]; ring_nf
    rw [this, ← mul_assoc, exp_neg 1, ← div_eq_mul_inv, ← hw, mul_assoc, ← exp_add,
      add_neg_cancel, exp_zero, mul_one]
  refine ⟨hw0, ?_, ?_, ?_⟩
  · -- `w ≤ log k`, since `k log k ≥ k - 1 ≥ (k - 1) / e`.
    by_contra h
    rw [not_le] at h
    have hlog0 : 0 ≤ log (Fintype.card ι) := log_nonneg hk1
    have h1 := mul_exp_strictMonoOn (Set.mem_Ici.2 hlog0) (Set.mem_Ici.2 hw0) h
    simp only [exp_log (by linarith : (0 : ℝ) < Fintype.card ι)] at h1
    have h2 : 1 - (Fintype.card ι : ℝ)⁻¹ ≤ log (Fintype.card ι) :=
      one_sub_inv_le_log_of_pos (by linarith)
    have h3 : (Fintype.card ι : ℝ) - 1 ≤ log (Fintype.card ι) * Fintype.card ι := by
      have := mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ Fintype.card ι)
      rwa [sub_mul, one_mul, inv_mul_cancel₀ (by linarith)] at this
    have h4 : ((Fintype.card ι : ℝ) - 1) / exp 1 ≤ (Fintype.card ι : ℝ) - 1 :=
      div_le_self (by linarith) (one_le_exp zero_le_one)
    rw [hw] at h1
    linarith
  · intro x
    obtain ⟨i₀, -, hi₀⟩ := exists_mem_eq_sup' univ_nonempty x
    set m := univ.sup' univ_nonempty x
    have hle : ∀ i, x i ≤ m := fun i ↦ le_sup' x (mem_univ i)
    have hZ := Real.sum_exp_pos (fun j ↦ x j / α)
    rw [gap_eq]
    constructor
    · exact div_nonneg (sum_nonneg fun i _ ↦ mul_nonneg (exp_pos _).le (by linarith [hle i]))
        hZ.le
    rw [div_le_iff₀ hZ, mul_sum]
    rw [← sub_nonneg, ← sum_sub_distrib]
    -- The terms, with the sign reversed.
    have hterm : ∀ i, exp (x i / α) * ((m - x i) - α * w) ≤ α * exp (m / α) * exp (-(1 + w)) :=
      fun i ↦ exp_mul_sub_le hα
    have hi₀' : exp (x i₀ / α) * ((m - x i₀) - α * w) = -(α * w * exp (m / α)) := by
      rw [← hi₀, sub_self]; ring
    have hsum : ∑ i, exp (x i / α) * ((m - x i) - α * w) ≤ 0 := by
      rw [← add_sum_erase _ _ (mem_univ i₀), hi₀']
      have hcard : ((univ.erase i₀).card : ℝ) = (Fintype.card ι : ℝ) - 1 := by
        rw [card_erase_of_mem (mem_univ i₀), card_univ, Nat.cast_sub Fintype.card_pos]
        simp
      calc -(α * w * exp (m / α)) + ∑ i ∈ univ.erase i₀, exp (x i / α) * ((m - x i) - α * w)
          ≤ -(α * w * exp (m / α)) + ∑ _i ∈ univ.erase i₀, α * exp (m / α) * exp (-(1 + w)) :=
            add_le_add le_rfl (sum_le_sum fun i _ ↦ hterm i)
        _ = α * exp (m / α) * (((Fintype.card ι : ℝ) - 1) * exp (-(1 + w)) - w) := by
            rw [sum_const, nsmul_eq_mul, hcard]
            ring
        _ = 0 := by rw [hkw, sub_self, mul_zero]
    have e : ∀ i, α * w * exp (x i / α) - exp (x i / α) * (m - x i) =
        -(exp (x i / α) * ((m - x i) - α * w)) := fun i ↦ by ring
    change 0 ≤ ∑ i, (α * w * exp (x i / α) - exp (x i / α) * (m - x i))
    rw [sum_congr rfl fun i _ ↦ e i, sum_neg_distrib]
    linarith
  · intro x i₀ hx
    have hpos : 0 < α * (1 + w) := by positivity
    have hm : univ.sup' univ_nonempty x = x i₀ := by
      refine le_antisymm (sup'_le _ _ fun i _ ↦ ?_) (le_sup' x (mem_univ i₀))
      by_cases hi : i = i₀
      · rw [hi]
      · rw [hx i hi]; linarith
    rw [gap_eq, hm, div_eq_iff (Real.sum_exp_pos _).ne']
    -- Both sums split into the term `i₀` and `k - 1` equal terms.
    have hcard : ((univ.erase i₀).card : ℝ) = (Fintype.card ι : ℝ) - 1 := by
      rw [card_erase_of_mem (mem_univ i₀), card_univ, Nat.cast_sub Fintype.card_pos]
      simp
    have hexp : ∀ i ∈ univ.erase i₀, exp (x i / α) = exp (x i₀ / α) * exp (-(1 + w)) := by
      intro i hi
      rw [hx i (ne_of_mem_erase hi), ← exp_add]
      congr 1
      field_simp
      ring
    rw [← add_sum_erase _ _ (mem_univ i₀), ← add_sum_erase _ _ (mem_univ i₀)]
    rw [sum_congr rfl fun i hi ↦ by rw [hexp i hi, hx i (ne_of_mem_erase hi)],
      sum_congr rfl fun i hi ↦ hexp i hi]
    rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hcard, sub_self, mul_zero, zero_add]
    have : ((Fintype.card ι : ℝ) - 1) * (exp (x i₀ / α) * exp (-(1 + w)) * (x i₀ - (x i₀ - α *
        (1 + w)))) = exp (x i₀ / α) * (α * (1 + w)) * (((Fintype.card ι : ℝ) - 1) *
        exp (-(1 + w))) := by ring
    rw [this, hkw]
    have : ((Fintype.card ι : ℝ) - 1) * (exp (x i₀ / α) * exp (-(1 + w))) =
        exp (x i₀ / α) * (((Fintype.card ι : ℝ) - 1) * exp (-(1 + w))) := by ring
    rw [this, hkw]
    ring

end Gap

/-! ### Policies at a fixed point -/

open Simplex StochasticPolicy Filter Topology

section FixedPoint

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A] {M : MDP S A ℝ}
  {γ : ℝ}

/-- **Policy equal to the soft-max of its own action values.** Let a Markov decision process have a
finite set $S$ of states, a nonempty finite set of actions, real rewards $r(s, a)$ and transition
probabilities $P(s, a, s')$, nonnegative and summing to one over $s'$, and let $0 \le \gamma < 1$.
For a stochastic policy $\pi$ let $V^\pi$ be its value and $Q^\pi(s, a) = r(s, a) + \gamma \sum_{s'}
P(s, a, s') V^\pi(s')$ its action values, and let $\alpha$ be a real number. The property is that
$\pi(a \mid s) = e^{Q^\pi(s, a)/\alpha} / \sum_b e^{Q^\pi(s, b)/\alpha}$ for every state $s$ and
action $a$, where $Q/\alpha$ is read as $0$ when $\alpha = 0$.

Source: the policies that are the soft-max of their own action values, which [B. O'Donoghue, R.
Munos, K. Kavukcuoglu and V. Mnih, *Combining Policy Gradient and Q-Learning*, ICLR 2017 (read:
Section 3)][odonoghue2017combining] show to be the fixed points of policy gradient regularized by
the entropy. -/
def IsSoftmaxFixedPoint (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (α : ℝ)
    (π : StochasticPolicy S A) : Prop :=
  ∀ s a, π.prob s a = Real.softmax (fun b ↦ stochQValue hM hγ0 hγ1 π s b / α) a

variable (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

-- At a fixed point, the largest action value exceeds the value by at most `α w`.
private theorem bellman_sub_stochValue_mem {α w : ℝ} (hα : 0 < α)
    (hw : w * Real.exp w = (Fintype.card A - 1) / Real.exp 1) {π : StochasticPolicy S A}
    (hπ : IsSoftmaxFixedPoint hM hγ0 hγ1 α π) (s : S) :
    0 ≤ bellman M γ (stochValue M γ hM hγ0 hγ1 π) s - stochValue M γ hM hγ0 hγ1 π s ∧
      bellman M γ (stochValue M γ hM hγ0 hγ1 π) s - stochValue M γ hM hγ0 hγ1 π s ≤ α * w := by
  have hV : stochValue M γ hM hγ0 hγ1 π s = ∑ a, Real.softmax
      (fun b ↦ stochQValue hM hγ0 hγ1 π s b / α) a * stochQValue hM hγ0 hγ1 π s a := by
    rw [stochValue_eq hM hγ0 hγ1 π s]
    exact sum_congr rfl fun a _ ↦ by rw [hπ s a]; rfl
  have hB : bellman M γ (stochValue M γ hM hγ0 hγ1 π) s =
      univ.sup' univ_nonempty (stochQValue hM hγ0 hγ1 π s) := rfl
  rw [hB, hV]
  exact (((softmax_average_gap A).2 α w hα hw).2.2.1 (stochQValue hM hγ0 hγ1 π s))

omit [DecidableEq S] [Fintype A] [Nonempty A] in
-- `qValue V' - qValue V = γ ∑ s', P(s, a, s') (V' s' - V s')`.
private theorem qValue_sub_qValue (V V' : S → ℝ) (s : S) (a : A) :
    qValue M γ V' s a - qValue M γ V s a = γ * ∑ s', M.prob s a s' * (V' s' - V s') := by
  simp only [qValue, mul_sub, sum_sub_distrib]
  ring

omit [DecidableEq S] [Fintype A] [Nonempty A] in
include hM in
-- Averages of a function between `0` and `c` under the transition law lie between `0` and `c`.
private theorem sum_prob_mul_mem {f : S → ℝ} {c : ℝ} (hf : ∀ s', 0 ≤ f s' ∧ f s' ≤ c)
    (s : S) (a : A) : 0 ≤ ∑ s', M.prob s a s' * f s' ∧ ∑ s', M.prob s a s' * f s' ≤ c := by
  constructor
  · exact sum_nonneg fun s' _ ↦ mul_nonneg (hM.1 s a s') (hf s').1
  · calc ∑ s', M.prob s a s' * f s' ≤ ∑ s', M.prob s a s' * c :=
          sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (hf s').2 (hM.1 s a s')
      _ = c := by rw [← sum_mul, hM.2 s a, one_mul]

-- Item 2: the Bellman residual and the loss of a fixed point.
private theorem loss_of_fixedPoint {α w : ℝ} (hα : 0 < α)
    (hw : w * Real.exp w = (Fintype.card A - 1) / Real.exp 1) {π : StochasticPolicy S A}
    (hπ : IsSoftmaxFixedPoint hM hγ0 hγ1 α π) :
    (∀ s a, 0 ≤ qValue M γ (bellman M γ (stochValue M γ hM hγ0 hγ1 π)) s a -
        stochQValue hM hγ0 hγ1 π s a ∧
      qValue M γ (bellman M γ (stochValue M γ hM hγ0 hγ1 π)) s a -
        stochQValue hM hγ0 hγ1 π s a ≤ γ * α * w) ∧
    (∀ s a, 0 ≤ qValue M γ (optimalValue M γ hM hγ0 hγ1) s a - stochQValue hM hγ0 hγ1 π s a ∧
      qValue M γ (optimalValue M γ hM hγ0 hγ1) s a - stochQValue hM hγ0 hγ1 π s a ≤
        γ * α * w / (1 - γ)) ∧
    (∀ s, 0 ≤ optimalValue M γ hM hγ0 hγ1 s - stochValue M γ hM hγ0 hγ1 π s ∧
      optimalValue M γ hM hγ0 hγ1 s - stochValue M γ hM hγ0 hγ1 π s ≤ α * w / (1 - γ)) := by
  set V := stochValue M γ hM hγ0 hγ1 π
  set Vs := optimalValue M γ hM hγ0 hγ1
  have h1γ : 0 < 1 - γ := by linarith
  have hgap := bellman_sub_stochValue_mem hM hγ0 hγ1 hα hw hπ
  have hw0 : 0 ≤ w := ((softmax_average_gap A).2 α w hα hw).1
  -- The loss in values.
  have hdist : dist V (bellman M γ V) ≤ α * w := by
    refine (dist_pi_le_iff (by positivity)).2 fun s ↦ ?_
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (hgap s).1]
    exact (hgap s).2
  have hloss : ∀ s, 0 ≤ Vs s - V s ∧ Vs s - V s ≤ α * w / (1 - γ) := by
    intro s
    refine ⟨sub_nonneg.2 (stochValue_le_optimalValue hM hγ0 hγ1 π s), ?_⟩
    have h1 := dist_optimalValue_le hM hγ0 hγ1 V
    have h2 : Vs s - V s ≤ dist V Vs := by
      calc Vs s - V s ≤ |V s - Vs s| := by rw [abs_sub_comm]; exact le_abs_self _
        _ = dist (V s) (Vs s) := (Real.dist_eq _ _).symm
        _ ≤ dist V Vs := dist_le_pi_dist V Vs s
    calc Vs s - V s ≤ dist V Vs := h2
      _ ≤ dist V (bellman M γ V) / (1 - γ) := h1
      _ ≤ α * w / (1 - γ) := div_le_div_of_nonneg_right hdist h1γ.le
  refine ⟨fun s a ↦ ?_, fun s a ↦ ?_, hloss⟩
  · change 0 ≤ qValue M γ (bellman M γ V) s a - qValue M γ V s a ∧
      qValue M γ (bellman M γ V) s a - qValue M γ V s a ≤ γ * α * w
    rw [qValue_sub_qValue]
    have h := sum_prob_mul_mem hM (f := fun s' ↦ bellman M γ V s' - V s') hgap s a
    constructor
    · exact mul_nonneg hγ0 h.1
    · calc γ * ∑ s', M.prob s a s' * (bellman M γ V s' - V s') ≤ γ * (α * w) :=
            mul_le_mul_of_nonneg_left h.2 hγ0
        _ = γ * α * w := by ring
  · change 0 ≤ qValue M γ Vs s a - qValue M γ V s a ∧
      qValue M γ Vs s a - qValue M γ V s a ≤ γ * α * w / (1 - γ)
    rw [qValue_sub_qValue]
    have h := sum_prob_mul_mem hM (f := fun s' ↦ Vs s' - V s') hloss s a
    refine ⟨mul_nonneg hγ0 h.1, ?_⟩
    calc γ * ∑ s', M.prob s a s' * (Vs s' - V s') ≤ γ * (α * w / (1 - γ)) :=
          mul_le_mul_of_nonneg_left h.2 hγ0
      _ = γ * α * w / (1 - γ) := by ring

-- The policies as points of `S → A → ℝ`: nonnegative rows of sum `1`.
private def policySet (S A : Type*) [Fintype A] : Set (S → A → ℝ) :=
  {x | (∀ s a, 0 ≤ x s a) ∧ ∀ s, ∑ a, x s a = 1}

open Classical in
-- The policy of a point of `policySet`; the uniform policy elsewhere.
private noncomputable def toPolicy (x : S → A → ℝ) : StochasticPolicy S A :=
  if hx : x ∈ policySet S A then
    fun s ↦ Convexity.StdSimplex.ofWeights (x s) (fun a ↦ hx.1 s a) (hx.2 s)
  else fun _ ↦ Real.softmaxDist fun _ ↦ 0

omit [Fintype S] [DecidableEq S] in
-- On `policySet`, the probabilities of `toPolicy x` are the coordinates of `x`.
private theorem toPolicy_prob {x : S → A → ℝ} (hx : x ∈ policySet S A) (s : S) (a : A) :
    (toPolicy x).prob s a = x s a := by
  simp only [toPolicy, hx, ↓reduceDIte, StochasticPolicy.prob,
    Convexity.StdSimplex.ofWeights_weights]

omit [Fintype S] [DecidableEq S] [Nonempty A] in
-- The soft-max is continuous in the scores.
private theorem continuous_softmax_apply (a : A) [Nonempty A] :
    Continuous fun z : A → ℝ ↦ Real.softmax z a := by
  simp only [Real.softmax]
  exact (Real.continuous_exp.comp (continuous_apply a)).div
    (continuous_finsetSum _ fun b _ ↦ Real.continuous_exp.comp (continuous_apply b))
    fun z ↦ (Real.sum_exp_pos z).ne'

-- The value of `toPolicy x` depends continuously on `x ∈ policySet`, by the performance
-- difference identity: `|V^π - V^{π₀}| ≤ max_s |∑ a, (π - π₀)(a | s) A^{π₀}(s, a)| / (1 - γ)`.
private theorem tendsto_stochValue_toPolicy {x₀ : S → A → ℝ} (hx₀ : x₀ ∈ policySet S A)
    (s : S) :
    Tendsto (fun x ↦ stochValue M γ hM hγ0 hγ1 (toPolicy x) s) (𝓝[policySet S A] x₀)
      (𝓝 (stochValue M γ hM hγ0 hγ1 (toPolicy x₀) s)) := by
  set π₀ := toPolicy (S := S) (A := A) x₀
  set Adv := advantage hM hγ0 hγ1 π₀
  set c : (S → A → ℝ) → S → ℝ := fun x s' ↦ ∑ a, (x s' a - x₀ s' a) * Adv s' a
  set bound : (S → A → ℝ) → ℝ := fun x ↦ (∑ s', |c x s'|) / (1 - γ)
  have hbound : ∀ x ∈ policySet S A,
      ‖stochValue M γ hM hγ0 hγ1 (toPolicy x) s - stochValue M γ hM hγ0 hγ1 π₀ s‖ ≤
        bound x := by
    intro x hx
    have h := congrFun (stochValue_sub_eq_mrpValue hM hγ0 hγ1 π₀ (toPolicy x)) s
    rw [Pi.sub_apply] at h
    rw [Real.norm_eq_abs, h]
    have hc : (fun s' ↦ ∑ a, (toPolicy x).prob s' a * Adv s' a) = c x := by
      funext s'
      have h0 := sum_prob_mul_advantage hM hγ0 hγ1 π₀ s'
      simp only [c, sub_mul, sum_sub_distrib]
      rw [show ∑ a, x₀ s' a * Adv s' a = 0 by
        rw [← h0]; exact sum_congr rfl fun a _ ↦ by rw [toPolicy_prob hx₀]]
      simp only [toPolicy_prob hx, sub_zero]
    rw [hc]
    exact abs_mrpValue_le _ hγ0 hγ1 (fun s' ↦ single_le_sum (f := fun s' ↦ |c x s'|)
      (fun _ _ ↦ abs_nonneg _) (mem_univ s')) s
  have hcont : Continuous bound := by
    simp only [bound, c]
    fun_prop
  have hb0 : bound x₀ = 0 := by simp [bound, c]
  have hlim : Tendsto bound (𝓝[policySet S A] x₀) (𝓝 0) := by
    rw [← hb0]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [← tendsto_sub_nhds_zero_iff]
  exact squeeze_zero_norm' (eventually_nhdsWithin_of_forall hbound) hlim

-- Item 4: a fixed point exists, by Brouwer's theorem on the product of simplices.
private theorem exists_softmaxFixedPoint (α : ℝ) :
    ∃ π : StochasticPolicy S A, IsSoftmaxFixedPoint hM hγ0 hγ1 α π := by
  set K := policySet S A
  have hcard : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hKsub : ∀ x ∈ K, ∀ s a, |x s a| ≤ 1 := fun x hx s a ↦ by
    rw [abs_of_nonneg (hx.1 s a), ← hx.2 s]
    exact single_le_sum (f := fun a ↦ x s a) (fun a _ ↦ hx.1 s a) (mem_univ a)
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have : K = (⋂ s, ⋂ a, {x : S → A → ℝ | 0 ≤ x s a}) ∩
          ⋂ s, {x : S → A → ℝ | ∑ a, x s a = 1} := by
        ext x
        simp [K, policySet]
      rw [this]
      refine IsClosed.inter (isClosed_iInter fun s ↦ isClosed_iInter fun a ↦ ?_)
        (isClosed_iInter fun s ↦ ?_)
      · exact isClosed_le continuous_const (by fun_prop)
      · exact isClosed_eq (by fun_prop) continuous_const
    · refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, fun x hx ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun s ↦ ?_
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun a ↦ ?_
      rw [Real.norm_eq_abs]
      exact hKsub x hx s a
  have hKcv : Convex ℝ K := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun s c ↦ ?_, fun s ↦ ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hx.1 s c)) (mul_nonneg hb (hy.1 s c))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hx.2 s,
        hy.2 s, mul_one, hab]
  have hKne : K.Nonempty := by
    refine ⟨fun _ _ ↦ 1 / Fintype.card A, fun s a ↦ by positivity, fun s ↦ ?_⟩
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div_cancel hcard.ne']
  set f : (S → A → ℝ) → S → A → ℝ := fun x s a ↦
    Real.softmax (fun b ↦ stochQValue hM hγ0 hγ1 (toPolicy x) s b / α) a
  have hfK : Set.MapsTo f K K := fun x _ ↦
    ⟨fun s a ↦ (Real.softmax_pos _ a).le, fun s ↦ Real.sum_softmax _⟩
  have hf : ContinuousOn f K := by
    intro x₀ hx₀
    refine tendsto_pi_nhds.2 fun s ↦ tendsto_pi_nhds.2 fun a ↦ ?_
    refine Tendsto.comp (f := fun x b ↦ stochQValue hM hγ0 hγ1 (toPolicy x) s b / α)
      ((continuous_softmax_apply a).tendsto _) (tendsto_pi_nhds.2 fun b ↦ ?_)
    refine Tendsto.div_const ?_ α
    simp only [stochQValue, qValue]
    refine tendsto_const_nhds.add (Tendsto.const_mul γ (tendsto_finsetSum _ fun s' _ ↦ ?_))
    exact (tendsto_stochValue_toPolicy hM hγ0 hγ1 hx₀ s').const_mul _
  obtain ⟨x, hx, hfx⟩ :=
    MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint hKc hKcv hKne hf hfK
  refine ⟨toPolicy x, fun s a ↦ ?_⟩
  rw [toPolicy_prob hx]
  exact (congrFun (congrFun hfx s) a).symm

-- Item 3: with one state, reward `0` for the action `a₀` and `-α (1 + w)` for the others, the
-- soft-max of the rewards is a fixed point whose loss is exactly `α w / (1 - γ)`.
private theorem attained [DecidableEq A] {α w : ℝ} (hα : 0 < α)
    (hw : w * Real.exp w = (Fintype.card A - 1) / Real.exp 1) (a₀ : A) :
    ∃ (hM₁ : (MDP.mk (fun (_ : Unit) a ↦ if a = a₀ then 0 else -(α * (1 + w)))
        (fun _ _ _ ↦ 1) : MDP Unit A ℝ).Stochastic) (π : StochasticPolicy Unit A),
      IsSoftmaxFixedPoint hM₁ hγ0 hγ1 α π ∧
      optimalValue _ γ hM₁ hγ0 hγ1 () - stochValue _ γ hM₁ hγ0 hγ1 π () = α * w / (1 - γ) := by
  set r : A → ℝ := fun a ↦ if a = a₀ then 0 else -(α * (1 + w)) with hr
  have hM₁ : (MDP.mk (fun (_ : Unit) a ↦ r a) (fun _ _ _ ↦ 1) : MDP Unit A ℝ).Stochastic :=
    ⟨fun _ _ _ ↦ zero_le_one, fun _ _ ↦ by simp⟩
  set M₁ : MDP Unit A ℝ := MDP.mk (fun (_ : Unit) a ↦ r a) (fun _ _ _ ↦ 1) with hM₁def
  set π : StochasticPolicy Unit A := fun _ ↦ Real.softmaxDist fun a ↦ r a / α
  have h1γ : 0 < 1 - γ := by linarith
  have hw0 : 0 ≤ w := ((softmax_average_gap A).2 α w hα hw).1
  have hpos : 0 < α * (1 + w) := by positivity
  have hr0 : ∀ a, r a ≤ 0 := fun a ↦ by
    simp only [hr]
    split_ifs
    · exact le_rfl
    · linarith
  have hsup : univ.sup' univ_nonempty r = 0 :=
    le_antisymm (sup'_le _ _ fun a _ ↦ hr0 a)
      (le_of_eq_of_le (by simp [hr]) (le_sup' r (mem_univ a₀)))
  -- The gap of the rewards is `α w`.
  have hgap := ((softmax_average_gap A).2 α w hα hw).2.2.2 r a₀ fun i hi ↦ by simp [hr, hi]
  rw [hsup, zero_sub] at hgap
  refine ⟨hM₁, π, fun s a ↦ ?_, ?_⟩
  · simp only [π, StochasticPolicy.prob, Real.softmaxDist_weights, stochQValue, qValue]
    have e : (fun b ↦ (M₁.reward s b + γ * ∑ s', M₁.prob s b s' *
        stochValue M₁ γ hM₁ hγ0 hγ1 π s') / α) = fun b ↦ r b / α +
        γ * (∑ s', stochValue M₁ γ hM₁ hγ0 hγ1 π s') / α := by
      funext b
      simp only [M₁, one_mul]
      ring
    rw [e, Real.softmax_add_const]
  · -- The two values.
    have hVs : optimalValue M₁ γ hM₁ hγ0 hγ1 = 0 := by
      refine (eq_optimalValue_of_bellman_eq hM₁ hγ0 hγ1 (funext fun s ↦ ?_)).symm
      have hq : qValue M₁ γ 0 s = r := funext fun a ↦ by simp [qValue, M₁]
      simp only [bellman, hq, Pi.zero_apply]
      exact hsup
    set c := (∑ a, Real.softmax (fun j ↦ r j / α) a * r a) / (1 - γ)
    have hVπ : stochValue M₁ γ hM₁ hγ0 hγ1 π = fun _ ↦ c := by
      refine (eq_stochValue hM₁ hγ0 hγ1 π fun s ↦ ?_).symm
      simp only [π, StochasticPolicy.prob, Real.softmaxDist_weights, qValue, M₁, one_mul,
        sum_const, card_univ, Fintype.card_unit, one_smul, mul_add, sum_add_distrib, ← sum_mul,
        Real.sum_softmax, one_mul]
      simp only [c]
      field_simp
      ring
    rw [hVs, hVπ, Pi.zero_apply, zero_sub]
    simp only [c]
    rw [← hgap, neg_div]

/-- **In a finite discounted Markov decision process with $k \ge 1$ actions and $0 \le \gamma < 1$,
policies that are the soft-max of their own action values at a temperature $\alpha > 0$ exist and
lose at most $\alpha w/(1 - \gamma)$, where $w e^w = (k - 1)/e$, and this bound is attained.** Let a
Markov decision process have a finite set of states, $k \ge 1$ actions, rewards $r(s, a)$,
transition probabilities $P(s, a, s')$ and discount $0 \le \gamma < 1$, let $\alpha > 0$, and let
$w$ be the solution of $w e^w = (k - 1)/e$, which is nonnegative. For a stochastic policy $\pi$ let
$V^\pi$ be its value and $Q^\pi(s, a) = r(s, a) + \gamma \sum_{s'} P(s, a, s') V^\pi(s')$ its action
values; let $V^*$ and $Q^*$ be the optimal values and $T^*$ the Bellman optimality operator on
action values, $T^* Q(s, a) = r(s, a) + \gamma \sum_{s'} P(s, a, s') \max_b Q(s', b)$. Consider the
policies with $$\pi(a \mid s) = \frac{e^{Q^\pi(s, a)/\alpha}}{\sum_b e^{Q^\pi(s, b)/\alpha}}$$ for
all $s$ and $a$, the soft-max of their own action values. 

1. Such a policy exists.
2. Every such policy satisfies $0 \le T^* Q^\pi - Q^\pi \le \gamma \alpha w$,
   $0 \le Q^* - Q^\pi \le \gamma \alpha w/(1 - \gamma)$ and
   $0 \le V^* - V^\pi \le \alpha w/(1 - \gamma)$.
3. For every number of actions and every $\gamma$, a process with one state has such a policy
   with $V^* - V^\pi = \alpha w/(1 - \gamma)$: the reward is $0$ for one action $a_0$ and
   $-\alpha (1 + w)$ for the others.



Source: [B. O'Donoghue, R. Munos, K. Kavukcuoglu and V. Mnih, *Combining Policy Gradient and
Q-Learning*, ICLR 2017 (read: Section 3)][odonoghue2017combining]. They show that the fixed points
of regularized policy gradient are these policies, that $0 \le T^* Q^\pi - Q^\pi \le |A| \alpha /
e$, and that $Q^\pi$ therefore tends to $Q^*$ when $\alpha \to 0$. Derived here: the constant
$\gamma \alpha w$ in place of $|A| \alpha / e$, the explicit loss $\alpha w/(1 - \gamma)$ and its
optimality, and the existence, with their proofs. -/
theorem softmaxFixedPoint_loss [DecidableEq A] {α w : ℝ} (hα : 0 < α)
    (hw : w * Real.exp w = (Fintype.card A - 1) / Real.exp 1) :
    (∃ π, IsSoftmaxFixedPoint hM hγ0 hγ1 α π) ∧
    (∀ π, IsSoftmaxFixedPoint hM hγ0 hγ1 α π →
      (∀ s a, 0 ≤ qValue M γ (bellman M γ (stochValue M γ hM hγ0 hγ1 π)) s a -
          stochQValue hM hγ0 hγ1 π s a ∧
        qValue M γ (bellman M γ (stochValue M γ hM hγ0 hγ1 π)) s a -
          stochQValue hM hγ0 hγ1 π s a ≤ γ * α * w) ∧
      (∀ s a, 0 ≤ qValue M γ (optimalValue M γ hM hγ0 hγ1) s a - stochQValue hM hγ0 hγ1 π s a ∧
        qValue M γ (optimalValue M γ hM hγ0 hγ1) s a - stochQValue hM hγ0 hγ1 π s a ≤
          γ * α * w / (1 - γ)) ∧
      (∀ s, 0 ≤ optimalValue M γ hM hγ0 hγ1 s - stochValue M γ hM hγ0 hγ1 π s ∧
        optimalValue M γ hM hγ0 hγ1 s - stochValue M γ hM hγ0 hγ1 π s ≤ α * w / (1 - γ))) ∧
    ∀ a₀ : A, ∃ (hM₁ : (MDP.mk (fun (_ : Unit) a ↦ if a = a₀ then 0 else -(α * (1 + w)))
        (fun _ _ _ ↦ 1) : MDP Unit A ℝ).Stochastic) (π : StochasticPolicy Unit A),
      IsSoftmaxFixedPoint hM₁ hγ0 hγ1 α π ∧
      optimalValue _ γ hM₁ hγ0 hγ1 () - stochValue _ γ hM₁ hγ0 hγ1 π () = α * w / (1 - γ) :=
  ⟨exists_softmaxFixedPoint hM hγ0 hγ1 α, fun _ hπ ↦ loss_of_fixedPoint hM hγ0 hγ1 hα hw hπ,
    attained hγ0 hγ1 hα hw⟩

end FixedPoint

/-! ### Two fixed points -/

/-- **Process with two states in which staying pays a little.** The states and the actions are $0$
and $1$. In state $0$, action $0$ earns $3/20$ and stays in state $0$, and action $1$ earns $0$ and
moves to state $1$; state $1$ keeps itself under both actions, with reward $0$.

Source: introduced here. -/
noncomputable def twoFixedPointsMDP : MDP (Fin 2) (Fin 2) ℝ where
  reward s a := if s = 0 ∧ a = 0 then 3 / 20 else 0
  prob s a s' := if s = 0 ∧ a = 0 then (if s' = 0 then 1 else 0) else (if s' = 1 then 1 else 0)

/-- **The process with two states in which staying pays a little has transition probabilities.** In
the process on the states and actions $0$ and $1$ in which action $0$ in state $0$ stays in state
$0$, action $1$ in state $0$ moves to state $1$, and state $1$ keeps itself, every transition weight
is $0$ or $1$ and the weights from each state and action sum to one.

Source: derived here. -/
theorem twoFixedPointsMDP_stochastic : twoFixedPointsMDP.Stochastic := by
  refine ⟨fun s a s' ↦ ?_, fun s a ↦ ?_⟩
  · simp only [twoFixedPointsMDP]
    split_ifs <;> norm_num
  · simp only [twoFixedPointsMDP, Fin.sum_univ_two]
    split_ifs <;> simp_all

-- `σ(x) = e^x / (e^x + 1)`.
private theorem sigmoid_eq (x : ℝ) : Real.sigmoid x = Real.exp x / (Real.exp x + 1) := by
  rw [Real.sigmoid_def, Real.exp_neg]
  have := (Real.exp_pos x).ne'
  field_simp

-- The equation of the fixed points: `x (1 - γ σ(x)) = r` with `x = r + γ V(0)`.
private noncomputable def fixedEq (x : ℝ) : ℝ := x * (1 - 99 / 100 * Real.sigmoid x)

-- The equation is continuous in `x`.
private theorem continuous_fixedEq : Continuous fixedEq :=
  continuous_id.mul (continuous_const.sub (continuous_const.mul continuous_sigmoid))

-- The action values of the fixed point attached to `x`.
private noncomputable def fixedQ (x : ℝ) (s a : Fin 2) : ℝ := if s = 0 ∧ a = 0 then x else 0

-- The policy attached to `x`: the soft-max of `fixedQ x`.
private noncomputable def fixedPolicy (x : ℝ) : StochasticPolicy (Fin 2) (Fin 2) :=
  fun s ↦ Real.softmaxDist (fixedQ x s)

-- A solution of `fixedEq x = 3 / 20` gives a fixed point with value `(x - 3 / 20) / γ` at `0`.
private theorem fixedPolicy_spec {x : ℝ} (hx : fixedEq x = 3 / 20) :
    IsSoftmaxFixedPoint twoFixedPointsMDP_stochastic (γ := 99 / 100) (by norm_num) (by norm_num)
      1 (fixedPolicy x) ∧
    stochValue twoFixedPointsMDP (99 / 100) twoFixedPointsMDP_stochastic (by norm_num)
      (by norm_num) (fixedPolicy x) 0 = (x - 3 / 20) / (99 / 100) := by
  set V : Fin 2 → ℝ := fun s ↦ if s = 0 then (x - 3 / 20) / (99 / 100) else 0
  have hQ : ∀ s a, qValue twoFixedPointsMDP (99 / 100) V s a = fixedQ x s a := by
    intro s a
    fin_cases s <;> fin_cases a
    · simp [qValue, twoFixedPointsMDP, fixedQ, V]
      field_simp
      ring
    all_goals simp [qValue, twoFixedPointsMDP, fixedQ, V]
  have hsig : Real.softmax (fixedQ x 0) 0 = Real.sigmoid x := by
    simp [Real.softmax, fixedQ, Fin.sum_univ_two, sigmoid_eq]
  have hV : stochValue twoFixedPointsMDP (99 / 100) twoFixedPointsMDP_stochastic (by norm_num)
      (by norm_num) (fixedPolicy x) = V := by
    refine (eq_stochValue twoFixedPointsMDP_stochastic (by norm_num) (by norm_num) _
      fun s ↦ ?_).symm
    simp only [hQ, fixedPolicy, StochasticPolicy.prob, Real.softmaxDist_weights,
      Fin.sum_univ_two]
    fin_cases s
    · simp only [Fin.zero_eta, Fin.isValue, V, ↓reduceIte]
      rw [hsig]
      simp only [fixedQ, and_self, ↓reduceIte, Fin.isValue, one_ne_zero, and_false, mul_zero,
        add_zero]
      simp only [fixedEq] at hx
      field_simp
      linarith
    · simp [V, fixedQ]
  refine ⟨fun s a ↦ ?_, by rw [hV]; simp [V]⟩
  simp only [stochQValue, hV, hQ, div_one, fixedPolicy, StochasticPolicy.prob,
    Real.softmaxDist_weights]

/-- **A process can have two policies that are the soft-max of their own action values, with very
different values.** Take the discount $\gamma = 99/100$, the temperature $\alpha = 1$ and the
process with the states $0$, $1$ and the actions $0$, $1$ in which action $0$ in state $0$ earns
$3/20$ and stays in state $0$, action $1$ earns $0$ and moves to state $1$, and state $1$ is
absorbing with reward $0$. There are two policies, each the soft-max of its own action values, whose
values at state $0$ are at most $3/4$ and at least $5$. So these policies are not unique, and they
can be far from each other.



Source: derived here: the example and the proof. -/
theorem two_softmaxFixedPoints :
    ∃ π₁ π₂ : StochasticPolicy (Fin 2) (Fin 2),
      IsSoftmaxFixedPoint twoFixedPointsMDP_stochastic (γ := 99 / 100) (by norm_num)
        (by norm_num) 1 π₁ ∧
      IsSoftmaxFixedPoint twoFixedPointsMDP_stochastic (γ := 99 / 100) (by norm_num)
        (by norm_num) 1 π₂ ∧
      stochValue twoFixedPointsMDP (99 / 100) twoFixedPointsMDP_stochastic (by norm_num)
        (by norm_num) π₁ 0 ≤ 3 / 4 ∧
      5 ≤ stochValue twoFixedPointsMDP (99 / 100) twoFixedPointsMDP_stochastic (by norm_num)
        (by norm_num) π₂ 0 := by
  have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hs1 : Real.sigmoid 1 ≤ 3 / 4 := by
    have h := Real.exp_pos 1
    rw [sigmoid_eq]
    rw [div_le_iff₀ (by linarith)]
    linarith
  have he6 : 66 ≤ Real.exp 6 := by
    have h2 := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    have : Real.exp 6 = Real.exp 2 * Real.exp 2 * Real.exp 2 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    rw [this]
    have h5 : (5 : ℝ) ≤ Real.exp 2 := by linarith
    nlinarith
  have hs6 : 66 / 67 ≤ Real.sigmoid 6 := by
    have h := Real.exp_pos 6
    rw [sigmoid_eq]
    rw [le_div_iff₀ (by linarith)]
    linarith
  -- The values of `fixedEq` at `0`, `1`, `6` and `20`.
  have g0 : fixedEq 0 = 0 := by simp [fixedEq]
  have g1 : 3 / 20 ≤ fixedEq 1 := by
    simp only [fixedEq, one_mul]
    linarith
  have g6 : fixedEq 6 ≤ 3 / 20 := by
    simp only [fixedEq]
    linarith
  have g20 : 3 / 20 ≤ fixedEq 20 := by
    have := Real.sigmoid_lt_one 20
    simp only [fixedEq]
    nlinarith
  obtain ⟨x₁, hx₁, hgx₁⟩ := intermediate_value_Icc (zero_le_one' ℝ)
    continuous_fixedEq.continuousOn ⟨by rw [g0]; norm_num, g1⟩
  obtain ⟨x₂, hx₂, hgx₂⟩ := intermediate_value_Icc (by norm_num : (6 : ℝ) ≤ 20)
    continuous_fixedEq.continuousOn ⟨g6, g20⟩
  obtain ⟨h₁, hV₁⟩ := fixedPolicy_spec hgx₁
  obtain ⟨h₂, hV₂⟩ := fixedPolicy_spec hgx₂
  refine ⟨fixedPolicy x₁, fixedPolicy x₂, h₁, h₂, ?_, ?_⟩
  · rw [hV₁]
    -- `(x₁ - r) / γ = x₁ σ(x₁) ≤ σ(1) ≤ 3 / 4`.
    have e : (x₁ - 3 / 20) / (99 / 100) = x₁ * Real.sigmoid x₁ := by
      simp only [fixedEq] at hgx₁
      field_simp
      linarith
    rw [e]
    have h1 := Real.sigmoid_le hx₁.2
    have h2 := Real.sigmoid_pos x₁
    nlinarith [hx₁.1, hx₁.2]
  · rw [hV₂]
    rw [le_div_iff₀ (by norm_num)]
    linarith [hx₂.1]

end Cslib.Algorithms.Lean.MarkovDecision.SoftmaxFixedPoint
