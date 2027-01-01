/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.QBellman
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.RateMatrix
import CSLibExt.Algorithms.Lean.MDP.PolicyIteration

/-!
# Decisions at small time steps

A controller may act every second or every millisecond. When the time between decisions shrinks,
the values of the actions of a state come closer to each other. This module makes this exact in the
uniformized model of a jump process. For a reward `r` per unit of time, jump rates `G` forming a
rate matrix for every action and a discount rate `ρ > 0`, the uniformized process with the time
step `h` (`stepMDP`) has the reward `h r(s, a)`, the transition probabilities
`P_h(s' | s, a) = 1[s = s'] + h G(s, a, s') / (1 - ρ h)` and the discount `1 - ρ h`. It is the jump
process with a decision at each tick of a Poisson clock of rate `1/h - ρ`, the jumps being among
the ticks. The step `h` is admissible (`IsAdmissible`) when `h > 0`, `ρ h < 1` and
`h (ρ - G(s, a, s)) ≤ 1` for every pair: then `P_h` is a transition matrix and the discount
`1 - ρ h` is positive and smaller than `1`. There is an admissible step, and every smaller positive
step is admissible as well (the second part is not formalized). The advantage
`A(s, a) = r(s, a) + ∑ s', G(s, a, s') V(s') - ρ V(s)` (`advantageRate`) is per unit of time.

* `stepValue_eq_iff`: the optimal value does not depend on the time step: for every admissible `h`
  it is the unique solution `V` of `ρ V(s) = max_a [r(s, a) + ∑ s', G(s, a, s') V(s')]`. So the
  advantage does not depend on the time step either.
* `stepQ_eq`: the optimal action values are `Q_h(s, a) = V(s) + h A(s, a)`, with `A ≤ 0` and
  `max_a A(s, a) = 0`, so the gaps between the actions of a state are `h` times the gaps
  between their advantages.
* `stepPolicyValue_loss_le`: a policy greedy for action values within `ε` of `Q_h`
  loses at most `2 ε / (ρ h)`, and a policy greedy for advantages within `ε` of `A` loses at
  most `2 ε / ρ`, whatever the time step.
* `exists_greedy_loss_eq`: the bound `2 ε / (ρ h)` is attained at every admissible time step,
  with one state and two actions.

So in this model, for the same worst-case guarantee with a step ten times smaller, the action
values must be known ten times more precisely, while the advantages, the gaps divided by the step,
need not. Decisions at the fixed times `k h`, between which the action is held, give another model,
whose optimal value depends on `h` in general (not formalized). There is no noise in the
observations and no function approximation.

## Proof outline

* Since `(1 - ρ h) P_h = (1 - ρ h) I + h G`, the value of an action against `V` is
  `V(s) + h A(s, a)`, so the Bellman optimality operator of the process sends `V` to
  `V + h max_a A`; its fixed points are the solutions of `max_a A(s, a) = 0`, whatever `h`.
* The optimal action values are the values of the actions against the optimal value.
* For a policy `π` greedy for `Q̂` with `|Q̂ - Q_h| ≤ ε`, `Q_h(s, π s) ≥ V(s) - 2ε`, so `V - c`
  lies below its image under the Bellman operator of `π` for `c = 2ε / (ρ h)`, hence below the
  value of `π`. An estimate `D` of the advantages gives the action values `V + h D`, within
  `h ε` of `Q_h`, with the same greedy policies.
* In the example the optimal value is `0`, the action values are `0` and `-h g`, the estimate
  `-h g / 2` makes both actions greedy, and the policy of the second action is worth `-g / ρ`.

## References

* C. Tallec, L. Blier and Y. Ollivier, *Making Deep Q-learning Methods Robust to Time
  Discretization*, ICML 2019 (not read; unverified)
* A. Jensen, *Markoff chains as an aid in the study of Markoff processes*, Skand.
  Aktuarietidskr. 36 (1953), 87–91 (not read; unverified)
* R. F. Serfozo, *An equivalence between continuous and discrete time Markov decision processes*,
  Operations Research 27, 1979 (not read; unverified)
* Agarwal, Jiang, Kakade and Sun, *Reinforcement Learning: Theory and Algorithms*, Lemma 1.11
  (not read; unverified)
-/

@[expose] public section

open ProbabilityTheory

namespace Cslib.Algorithms.Lean.MarkovDecision.SmallTimeSteps

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]

/-! ### The uniformized process with the time step `h` -/

-- The uniformized process with the time step `h`: reward `h r(s, a)` and transition probabilities
-- `1[s = s'] + h G(s, a, s') / (1 - ρ h)`, to be used with the discount `1 - ρ h`.
@[nolint docBlame]
noncomputable def stepMDP (r : S → A → ℝ) (G : S → A → S → ℝ) (ρ h : ℝ) : MDP S A ℝ where
  reward s a := h * r s a
  prob s a s' := (if s = s' then 1 else 0) + h * G s a s' / (1 - ρ * h)

-- The conditions on the jump rates `G`, the discount rate `ρ` and the time step `h`: for every
-- action the jump rates form a rate matrix, `ρ > 0`, `h > 0`, `ρ h < 1` and
-- `h (ρ - G(s, a, s)) ≤ 1` for every pair.
@[nolint docBlame]
def IsAdmissible (G : S → A → S → ℝ) (ρ h : ℝ) : Prop :=
  (∀ a, IsRateMatrix (Matrix.of fun s s' ↦ G s a s')) ∧ 0 < ρ ∧ 0 < h ∧ ρ * h < 1 ∧
    ∀ s a, h * (ρ - G s a s) ≤ 1

omit [Fintype A] [Nonempty A] in
-- The process is a stochastic one.
theorem IsAdmissible.stochastic {G : S → A → S → ℝ} {ρ h : ℝ} (r : S → A → ℝ)
    (hh : IsAdmissible G ρ h) : (stepMDP r G ρ h).Stochastic := by
  obtain ⟨hG, -, hh0, hρh, hle⟩ := hh
  have hd : 0 < 1 - ρ * h := by linarith
  refine ⟨fun s a s' ↦ ?_, fun s a ↦ ?_⟩
  · simp only [stepMDP]
    by_cases hss : s = s'
    · subst hss
      simp only [ite_true]
      have h1 := hle s a
      rw [add_div' _ _ _ hd.ne', one_mul]
      have e : h * (ρ - G s a s) = ρ * h - h * G s a s := by ring
      exact div_nonneg (by linarith) hd.le
    · simp only [hss, ite_false, zero_add]
      have := (hG a).nonneg_of_ne hss
      simp only [Matrix.of_apply] at this
      positivity
  · simp only [stepMDP, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Finset.sum_div, ← Finset.mul_sum]
    have := (hG a).sum_row s
    simp only [Matrix.of_apply] at this
    rw [this, mul_zero, zero_div, add_zero]

omit [DecidableEq S] [Fintype A] [Nonempty A] in
-- The discount `1 - ρ h` is nonnegative.
theorem IsAdmissible.discount_nonneg {G : S → A → S → ℝ} {ρ h : ℝ} (hh : IsAdmissible G ρ h) :
    0 ≤ 1 - ρ * h := by
  linarith [hh.2.2.2.1]

omit [DecidableEq S] [Fintype A] [Nonempty A] in
-- The discount `1 - ρ h` is smaller than `1`.
theorem IsAdmissible.discount_lt_one {G : S → A → S → ℝ} {ρ h : ℝ} (hh : IsAdmissible G ρ h) :
    1 - ρ * h < 1 := by
  have := mul_pos hh.2.1 hh.2.2.1
  linarith

-- The optimal value of the uniformized process with the time step `h`.
@[nolint docBlame]
noncomputable def stepValue (r : S → A → ℝ) {G : S → A → S → ℝ} {ρ h : ℝ}
    (hh : IsAdmissible G ρ h) : S → ℝ :=
  optimalValue (stepMDP r G ρ h) (1 - ρ * h) (hh.stochastic r) hh.discount_nonneg
    hh.discount_lt_one

-- The optimal action values of the uniformized process with the time step `h`.
@[nolint docBlame]
noncomputable def stepQ (r : S → A → ℝ) {G : S → A → S → ℝ} {ρ h : ℝ}
    (hh : IsAdmissible G ρ h) : S × A → ℝ :=
  optimalQ (stepMDP r G ρ h) (1 - ρ * h) (hh.stochastic r) hh.discount_nonneg
    hh.discount_lt_one

-- The value of the policy `π` in the uniformized process with the time step `h`.
@[nolint docBlame]
noncomputable def stepPolicyValue (r : S → A → ℝ) {G : S → A → S → ℝ} {ρ h : ℝ}
    (hh : IsAdmissible G ρ h) (π : S → A) : S → ℝ :=
  policyValue (stepMDP r G ρ h) (1 - ρ * h) (hh.stochastic r) hh.discount_nonneg
    hh.discount_lt_one π

-- The advantage `r(s, a) + ∑ s', G(s, a, s') V(s') - ρ V(s)` of the action `a` in the state `s`
-- for the value `V`, per unit of time.
@[nolint docBlame]
def advantageRate (r : S → A → ℝ) (G : S → A → S → ℝ) (ρ : ℝ) (V : S → ℝ) (s : S) (a : A) : ℝ :=
  r s a + ∑ s', G s a s' * V s' - ρ * V s

/-! ### One step of the process -/

omit [Fintype A] [Nonempty A] in
-- The value of an action in the process: `V(s) + h A(s, a)`, for `ρ h ≠ 1`.
private theorem qValue_stepMDP (r : S → A → ℝ) (G : S → A → S → ℝ) {ρ h : ℝ}
    (hd : 1 - ρ * h ≠ 0) (V : S → ℝ) (s : S) (a : A) :
    qValue (stepMDP r G ρ h) (1 - ρ * h) V s a = V s + h * advantageRate r G ρ V s a := by
  simp only [qValue, stepMDP, advantageRate, add_mul, Finset.sum_add_distrib, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have e : ∑ x, h * G s a x / (1 - ρ * h) * V x = h / (1 - ρ * h) * ∑ x, G s a x * V x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  have e2 : (1 - ρ * h) * (h / (1 - ρ * h) * ∑ x, G s a x * V x) = h * ∑ x, G s a x * V x := by
    field_simp
  rw [e, mul_add, e2]
  ring

omit [DecidableEq S] in
-- The largest advantage in a state.
private theorem sup'_advantage (r : S → A → ℝ) (G : S → A → S → ℝ) (ρ : ℝ) (V : S → ℝ)
    (s : S) :
    Finset.univ.sup' Finset.univ_nonempty (advantageRate r G ρ V s) =
      (Finset.univ.sup' Finset.univ_nonempty fun a ↦ r s a + ∑ s', G s a s' * V s') -
        ρ * V s := by
  rw [Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty (fun x ↦ x - ρ * V s)
    fun x y ↦ (max_sub_sub_right x y (ρ * V s)).symm]
  rfl

-- The Bellman optimality operator of the process: `V(s) + h max_a A(s, a)`, for `h ≥ 0` and
-- `ρ h ≠ 1`.
private theorem bellman_stepMDP (r : S → A → ℝ) (G : S → A → S → ℝ) {ρ h : ℝ} (hh0 : 0 ≤ h)
    (hd : 1 - ρ * h ≠ 0) (V : S → ℝ) (s : S) :
    bellman (stepMDP r G ρ h) (1 - ρ * h) V s =
      V s + h * Finset.univ.sup' Finset.univ_nonempty (advantageRate r G ρ V s) := by
  simp only [bellman, qValue_stepMDP r G hd]
  have hmono : Monotone fun x ↦ V s + h * x := fun x y hxy ↦ by
    have := mul_le_mul_of_nonneg_left hxy hh0
    dsimp only
    linarith
  rw [Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty (fun x ↦ V s + h * x)
    fun x y ↦ hmono.map_max]
  rfl

-- For `h > 0` and `ρ h ≠ 1`, the fixed points of the Bellman optimality operator of the process
-- are the solutions of `ρ V(s) = max_a (r(s, a) + ∑ s', G(s, a, s') V(s'))`.
private theorem bellman_stepMDP_eq_iff (r : S → A → ℝ) (G : S → A → S → ℝ) {ρ h : ℝ}
    (hh0 : 0 < h) (hd : 1 - ρ * h ≠ 0) (V : S → ℝ) :
    bellman (stepMDP r G ρ h) (1 - ρ * h) V = V ↔
      ∀ s, ρ * V s = Finset.univ.sup' Finset.univ_nonempty fun a ↦
        r s a + ∑ s', G s a s' * V s' := by
  constructor
  · intro hV s
    have h1 := congrFun hV s
    rw [bellman_stepMDP r G hh0.le hd, sup'_advantage] at h1
    have : h * ((Finset.univ.sup' Finset.univ_nonempty fun a ↦ r s a + ∑ s', G s a s' * V s') -
        ρ * V s) = 0 := by linarith
    rcases mul_eq_zero.1 this with h2 | h2
    · exact absurd h2 hh0.ne'
    · linarith
  · intro hV
    funext s
    rw [bellman_stepMDP r G hh0.le hd, sup'_advantage, ← hV s, sub_self, mul_zero, add_zero]

/-- **In the uniformized model of a discounted jump process the optimal value does not depend on
the time step: it is the unique solution of
$\rho V(s) = \max_a [r(s, a) + \sum_{s'} G(s, a, s') V(s')]$.** Let $S$ and $A$ be finite sets of
states and actions, $A$ nonempty, $r(s, a)$ a reward per unit of time, $G(s, a, s')$ jump rates
such that for every action $a$ the matrix $(G(s, a, s'))_{s, s'}$ is a rate matrix (nonnegative
entries off the diagonal and rows of sum $0$), and $\rho > 0$ a discount rate. For a time step $h$,
the uniformized process, with a decision at each tick of a Poisson clock of rate $1/h - \rho$, the
jumps being among the ticks, has the reward $h\, r(s, a)$, the transition probabilities
$P_h(s' \mid s, a) = 1[s = s'] + h\, G(s, a, s') / (1 - \rho h)$ and the discount $1 - \rho h$; the
step $h$ is admissible when $h > 0$, $\rho h < 1$ and $h (\rho - G(s, a, s)) \le 1$ for every pair,
so that $P_h$ is a transition matrix and the discount is in $[0, 1)$. Let $V_h$ and $Q_h$ be the
optimal value and the optimal action values of this process. Then:

1. there is an admissible time step;
2. for every admissible time step $h$ and every function $V$ on the states, $V = V_h$ if and only
   if $\rho V(s) = \max_a [r(s, a) + \sum_{s'} G(s, a, s') V(s')]$ for every state $s$;
3. $V_h = V_{h'}$ for any two admissible time steps $h$ and $h'$;
4. the equation $\rho V(s) = \max_a [r(s, a) + \sum_{s'} G(s, a, s') V(s')]$ has exactly one
   solution.

Source: derived here. Background: A. Jensen, *Markoff chains as an aid in the study of Markoff
processes*, Skand. Aktuarietidskr. 36 (1953), 87–91 (not read; unverified); R. F. Serfozo, *An
equivalence between continuous and discrete time Markov decision processes*, Operations Research
27, 1979 (not read; unverified); C. Tallec, L. Blier and Y. Ollivier, *Making Deep Q-learning
Methods Robust to Time Discretization*, ICML 2019 (not read; unverified). -/
theorem stepValue_eq_iff (r : S → A → ℝ) {G : S → A → S → ℝ} {ρ : ℝ}
    (hG : ∀ a, IsRateMatrix (Matrix.of fun s s' ↦ G s a s')) (hρ : 0 < ρ) :
    (∃ h, IsAdmissible G ρ h) ∧
    (∀ h (hh : IsAdmissible G ρ h) (V : S → ℝ), V = stepValue r hh ↔
      ∀ s, ρ * V s = Finset.univ.sup' Finset.univ_nonempty fun a ↦
        r s a + ∑ s', G s a s' * V s') ∧
    (∀ h h' (hh : IsAdmissible G ρ h) (hh' : IsAdmissible G ρ h'),
      stepValue r hh = stepValue r hh') ∧
    ∃! V : S → ℝ, ∀ s, ρ * V s = Finset.univ.sup' Finset.univ_nonempty fun a ↦
      r s a + ∑ s', G s a s' * V s' := by
  -- an admissible time step
  have hex : ∃ h, IsAdmissible G ρ h := by
    set c := ∑ p : S × A, -G p.1 p.2 p.1 with hc
    have hdiag : ∀ s a, -G s a s ≤ c := fun s a ↦ by
      have := (hG a).diag_nonpos s
      simp only [Matrix.of_apply] at this
      exact Finset.single_le_sum (f := fun p : S × A ↦ -G p.1 p.2 p.1)
        (fun p _ ↦ by
          have := (hG p.2).diag_nonpos p.1
          simp only [Matrix.of_apply] at this
          linarith) (Finset.mem_univ (s, a))
    have hc0 : 0 ≤ c := Finset.sum_nonneg fun p _ ↦ by
      have := (hG p.2).diag_nonpos p.1
      simp only [Matrix.of_apply] at this
      linarith
    have hpos : 0 < 2 * (ρ + c) := by linarith
    refine ⟨1 / (2 * (ρ + c)), hG, hρ, by positivity, ?_, fun s a ↦ ?_⟩
    · rw [mul_one_div, div_lt_one hpos]
      linarith
    · rw [one_div_mul_eq_div, div_le_one hpos]
      linarith [hdiag s a]
  have hiff : ∀ h (hh : IsAdmissible G ρ h) (V : S → ℝ), V = stepValue r hh ↔
      ∀ s, ρ * V s = Finset.univ.sup' Finset.univ_nonempty fun a ↦
        r s a + ∑ s', G s a s' * V s' := by
    intro h hh V
    have hd : 1 - ρ * h ≠ 0 := by linarith [hh.2.2.2.1]
    rw [← bellman_stepMDP_eq_iff r G hh.2.2.1 hd]
    constructor
    · rintro rfl
      exact bellman_optimalValue _ _ _
    · exact fun hV ↦ eq_optimalValue_of_bellman_eq _ _ _ hV
  refine ⟨hex, hiff, fun h h' hh hh' ↦ ((hiff h' hh' _).2 ((hiff h hh _).1 rfl)).symm ▸ rfl,
    ?_⟩
  obtain ⟨h, hh⟩ := hex
  exact ⟨stepValue r hh, (hiff h hh _).1 rfl, fun V hV ↦ (hiff h hh V).2 hV⟩

/-- **The action values are the value plus the time step times the advantage: the gaps between
actions are proportional to the time step.** Let $S$ and $A$ be finite sets of states and actions,
$A$ nonempty, $r(s, a)$ a reward per unit of time, $G(s, a, s')$ jump rates such that for every
action $a$ the matrix $(G(s, a, s'))_{s, s'}$ is a rate matrix (nonnegative entries off the
diagonal and rows of sum $0$), and $\rho > 0$ a discount rate. For a time step $h$, the uniformized
process, with a decision at each tick of a Poisson clock of rate $1/h - \rho$, the jumps being
among the ticks, has the reward $h\, r(s, a)$, the transition probabilities
$P_h(s' \mid s, a) = 1[s = s'] + h\, G(s, a, s') / (1 - \rho h)$ and the discount $1 - \rho h$; the
step $h$ is admissible when $h > 0$, $\rho h < 1$ and $h (\rho - G(s, a, s)) \le 1$ for every pair,
so that $P_h$ is a transition matrix and the discount is in $[0, 1)$. Let $V_h$ and $Q_h$ be the
optimal value and the optimal action values of this process. Let $h$ be admissible and
$A(s, a) = r(s, a) + \sum_{s'} G(s, a, s') V_h(s') - \rho V_h(s)$ the advantage, per unit of time.
Then for every state $s$ and action $a$:

1. $Q_h(s, a) = V_h(s) + h\, A(s, a)$;
2. $A(s, a) \le 0$;
3. $\max_b A(s, b) = 0$;
4. $Q_h(s, a) - Q_h(s, b) = h\, (A(s, a) - A(s, b))$ for every action $b$.

Source: derived here. Background: C. Tallec, L. Blier and Y. Ollivier, *Making Deep Q-learning
Methods Robust to Time Discretization*, ICML 2019 (not read; unverified). -/
theorem stepQ_eq (r : S → A → ℝ) {G : S → A → S → ℝ} {ρ h : ℝ} (hh : IsAdmissible G ρ h)
    (s : S) (a : A) :
    stepQ r hh (s, a) = stepValue r hh s + h * advantageRate r G ρ (stepValue r hh) s a ∧
    advantageRate r G ρ (stepValue r hh) s a ≤ 0 ∧
    Finset.univ.sup' Finset.univ_nonempty (advantageRate r G ρ (stepValue r hh) s) = 0 ∧
    ∀ b, stepQ r hh (s, a) - stepQ r hh (s, b) =
      h * (advantageRate r G ρ (stepValue r hh) s a -
        advantageRate r G ρ (stepValue r hh) s b) := by
  have hd : 1 - ρ * h ≠ 0 := by linarith [hh.2.2.2.1]
  have hV := ((stepValue_eq_iff r hh.1 hh.2.1).2.1 h hh _).1 rfl s
  have hQ : ∀ b, stepQ r hh (s, b) =
      stepValue r hh s + h * advantageRate r G ρ (stepValue r hh) s b := fun b ↦ by
    rw [stepQ, optimalQ_eq_qValue, ← stepValue, qValue_stepMDP r G hd]
  refine ⟨hQ a, ?_, ?_, fun b ↦ by rw [hQ a, hQ b]; ring⟩
  · have := Finset.le_sup' (fun a ↦ r s a + ∑ s', G s a s' * stepValue r hh s')
      (Finset.mem_univ a)
    simp only [advantageRate]
    linarith
  · rw [sup'_advantage, ← hV, sub_self]

/-! ### Greedy policies of approximate action values -/

omit [DecidableEq S] in
-- A policy greedy for action values within `ε` of the optimal ones loses at most `2 ε / (1 - γ)`.
private theorem optimalValue_sub_policyValue_le_of_greedyQ {M : MDP S A ℝ} {γ : ℝ}
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {Q : S × A → ℝ} {ε : ℝ} {π : S → A}
    (hQ : ∀ p, |Q p - optimalQ M γ hM hγ0 hγ1 p| ≤ ε) (hπ : ∀ s b, Q (s, b) ≤ Q (s, π s))
    (s : S) :
    optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π s ≤ 2 * ε / (1 - γ) := by
  set Vs := optimalValue M γ hM hγ0 hγ1
  set c := 2 * ε / (1 - γ)
  have h1γ : 0 < 1 - γ := by linarith
  -- `V* - c` lies below its Bellman image under `π`, hence below `V^π`
  have key : (fun s ↦ Vs s - c) ≤ policyBellman M γ π (fun s ↦ Vs s - c) := by
    intro s
    have hshift : policyBellman M γ π (fun s ↦ Vs s - c) s =
        optimalQ M γ hM hγ0 hγ1 (s, π s) - γ * c := by
      rw [optimalQ_eq_qValue]
      simp only [policyBellman, qValue, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        hM.2 s (π s), one_mul]
      ring
    -- an action attaining the optimal value
    obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      fun b ↦ optimalQ M γ hM hγ0 hγ1 (s, b)
    have hVa : Vs s = optimalQ M γ hM hγ0 hγ1 (s, a) := by
      have := congrFun (qMax_optimalQ hM hγ0 hγ1) s
      rw [qMax] at this
      rw [← ha, this]
    have h1 := abs_le.1 (hQ (s, π s))
    have h2 := abs_le.1 (hQ (s, a))
    have h3 := hπ s a
    have hc : c - γ * c = 2 * ε := by
      simp only [c]
      field_simp
    rw [hshift]
    linarith [h1.1, h2.2]
  have := le_policyValue_of_le_policyBellman hM hγ0 hγ1 π key s
  simp only at this
  linarith

/-- **An error $\varepsilon$ on the action values costs at most $2\varepsilon/(\rho h)$, an error
$\varepsilon$ on the advantages at most $2\varepsilon/\rho$, whatever the time step.** Let $S$ and
$A$ be finite sets of states and actions, $A$ nonempty, $r(s, a)$ a reward per unit of time,
$G(s, a, s')$ jump rates such that for every action $a$ the matrix $(G(s, a, s'))_{s, s'}$ is a
rate matrix (nonnegative entries off the diagonal and rows of sum $0$), and $\rho > 0$ a discount
rate. For a time step $h$, the uniformized process, with a decision at each tick of a Poisson clock
of rate $1/h - \rho$, the jumps being among the ticks, has the reward $h\, r(s, a)$, the transition
probabilities $P_h(s' \mid s, a) = 1[s = s'] + h\, G(s, a, s') / (1 - \rho h)$ and the discount
$1 - \rho h$; the step $h$ is admissible when $h > 0$, $\rho h < 1$ and
$h (\rho - G(s, a, s)) \le 1$ for every pair, so that $P_h$ is a transition matrix and the discount
is in $[0, 1)$. Let $V_h$ and $Q_h$ be the optimal value and the optimal action values of this
process. Let $h$ be admissible, $A(s, a) = r(s, a) + \sum_{s'} G(s, a, s') V_h(s') - \rho V_h(s)$
the advantage, per unit of time, and $\pi$ a policy, a map from states to actions, with value
$V^\pi_h$ in the process. Then:

1. if $|\hat Q(s, a) - Q_h(s, a)| \le \varepsilon$ for every pair and $\pi$ is greedy for
   $\hat Q$, that is, $\hat Q(s, b) \le \hat Q(s, \pi(s))$ for all $s$ and $b$, then
   $0 \le V_h(s) - V^\pi_h(s) \le 2\varepsilon/(\rho h)$ for every state $s$;
2. if $|D(s, a) - A(s, a)| \le \varepsilon$ for every pair and $\pi$ is greedy for $D$, then
   $V_h(s) - V^\pi_h(s) \le 2\varepsilon/\rho$ for every state $s$.

Source: derived here, except item 1, the bound for greedy policies of approximate action values:
Agarwal, Jiang, Kakade and Sun, *Reinforcement Learning: Theory and Algorithms*, Lemma 1.11 (not
read; unverified). Background: C. Tallec, L. Blier and Y. Ollivier, *Making Deep Q-learning Methods
Robust to Time Discretization*, ICML 2019 (not read; unverified). -/
theorem stepPolicyValue_loss_le (r : S → A → ℝ) {G : S → A → S → ℝ} {ρ h : ℝ}
    (hh : IsAdmissible G ρ h) (π : S → A) :
    (∀ (Q : S × A → ℝ) (ε : ℝ), (∀ p, |Q p - stepQ r hh p| ≤ ε) →
      (∀ s b, Q (s, b) ≤ Q (s, π s)) → ∀ s,
        0 ≤ stepValue r hh s - stepPolicyValue r hh π s ∧
        stepValue r hh s - stepPolicyValue r hh π s ≤ 2 * ε / (ρ * h)) ∧
    ∀ (D : S → A → ℝ) (ε : ℝ), (∀ s a, |D s a - advantageRate r G ρ (stepValue r hh) s a| ≤ ε) →
      (∀ s b, D s b ≤ D s (π s)) → ∀ s,
        stepValue r hh s - stepPolicyValue r hh π s ≤ 2 * ε / ρ := by
  have hd : 1 - (1 - ρ * h) = ρ * h := by ring
  have h0 := hh.2.2.1
  have hρ := hh.2.1
  have hQ := fun p : S × A ↦ (stepQ_eq r hh p.1 p.2).1
  refine ⟨fun Q ε hQε hπ s ↦ ⟨sub_nonneg.2 (policyValue_le_optimalValue _ _ _ π s), ?_⟩,
    fun D ε hD hπ s ↦ ?_⟩
  · have := optimalValue_sub_policyValue_le_of_greedyQ (hh.stochastic r) hh.discount_nonneg
      hh.discount_lt_one hQε hπ s
    rwa [hd] at this
  · -- the action values `V(s) + h D(s, a)` are within `h ε` of the optimal ones
    set Q : S × A → ℝ := fun p ↦ stepValue r hh p.1 + h * D p.1 p.2
    have hQε : ∀ p, |Q p - stepQ r hh p| ≤ h * ε := fun p ↦ by
      rw [hQ p]
      simp only [Q]
      rw [show stepValue r hh p.1 + h * D p.1 p.2 -
          (stepValue r hh p.1 + h * advantageRate r G ρ (stepValue r hh) p.1 p.2) =
          h * (D p.1 p.2 - advantageRate r G ρ (stepValue r hh) p.1 p.2) by ring, abs_mul,
        abs_of_pos h0]
      exact mul_le_mul_of_nonneg_left (hD p.1 p.2) h0.le
    have hπ' : ∀ s b, Q (s, b) ≤ Q (s, π s) := fun s b ↦ by
      simp only [Q]
      have := mul_le_mul_of_nonneg_left (hπ s b) h0.le
      linarith
    have := optimalValue_sub_policyValue_le_of_greedyQ (hh.stochastic r) hh.discount_nonneg
      hh.discount_lt_one hQε hπ' s
    rw [hd] at this
    calc stepValue r hh s - stepPolicyValue r hh π s ≤ 2 * (h * ε) / (ρ * h) := this
      _ = 2 * ε / ρ := by field_simp

/-! ### The bound is attained -/

-- The rewards of the example: `0` for action `0` and `-g` for action `1`, in a single state.
@[nolint docBlame]
def twoActionReward (g : ℝ) : Unit → Fin 2 → ℝ := fun _ a ↦ if a = 0 then 0 else -g

-- With no jump, every time step `h > 0` with `ρ h < 1` is admissible, for `ρ > 0`.
theorem isAdmissible_zero {ρ h : ℝ} (hρ : 0 < ρ) (hh : 0 < h) (hρh : ρ * h < 1) :
    IsAdmissible (fun (_ : Unit) (_ : Fin 2) (_ : Unit) ↦ (0 : ℝ)) ρ h :=
  ⟨fun _ ↦ ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ by simp⟩, hρ, hh, hρh, fun _ _ ↦ by linarith [mul_comm ρ h]⟩

/-- **At every admissible time step, an error of at most $\varepsilon$ on the action values can
cost $2\varepsilon/(\rho h)$.** Let $\rho > 0$, $g > 0$ and $h > 0$ with $\rho h < 1$. Consider one
state, two actions with rewards $0$ and $-g$ per unit of time, and no jump, and the uniformized
process with the time step $h$: reward $h\, r(a)$ for the action $a$ with reward $r(a)$ per unit of
time, the state kept with probability $1$ and the discount $1 - \rho h$; let $V_h$ and $Q_h$ be its
optimal value and optimal action values. Then there are action values $\hat Q$ with:

1. $|\hat Q(a) - Q_h(a)| \le h g / 2$ for both actions;
2. the second action greedy for $\hat Q$: its estimated value is at least that of the first;
3. the policy $\pi$ of the second action losing $V_h - V^\pi_h = g / \rho$;
4. $g / \rho = 2\varepsilon/(\rho h)$ for $\varepsilon = h g / 2$.

Source: derived here. Background: C. Tallec, L. Blier and Y. Ollivier, *Making Deep Q-learning
Methods Robust to Time Discretization*, ICML 2019 (not read; unverified). -/
theorem exists_greedy_loss_eq {ρ g h : ℝ} (hρ : 0 < ρ) (hg : 0 < g) (hh : 0 < h)
    (hρh : ρ * h < 1) :
    ∃ Q : Unit × Fin 2 → ℝ,
      (∀ p, |Q p - stepQ (twoActionReward g) (isAdmissible_zero hρ hh hρh) p| ≤ h * g / 2) ∧
      (∀ s b, Q (s, b) ≤ Q (s, 1)) ∧
      stepValue (twoActionReward g) (isAdmissible_zero hρ hh hρh) () -
          stepPolicyValue (twoActionReward g) (isAdmissible_zero hρ hh hρh) (fun _ ↦ 1) () =
        g / ρ ∧
      g / ρ = 2 * (h * g / 2) / (ρ * h) := by
  set hm := isAdmissible_zero hρ hh hρh
  -- the optimal value is `0`
  have hV : stepValue (twoActionReward g) hm = fun _ ↦ 0 := by
    refine (((stepValue_eq_iff (twoActionReward g) hm.1 hρ).2.1 h hm _).2 fun s ↦ ?_).symm
    simp only [mul_zero, Finset.sum_const_zero, add_zero]
    refine le_antisymm ?_ (Finset.sup'_le _ _ fun a _ ↦ ?_)
    · exact (Finset.le_sup' (fun a ↦ twoActionReward g s a) (Finset.mem_univ 0)).trans'
        (by simp [twoActionReward])
    · fin_cases a <;> simp [twoActionReward, hg.le]
  -- the optimal action values are `0` and `-h g`
  have hQ : ∀ a, stepQ (twoActionReward g) hm ((), a) = h * twoActionReward g () a := fun a ↦ by
    rw [(stepQ_eq (twoActionReward g) hm () a).1, hV]
    simp [advantageRate]
  -- the value of the policy of action `1` is `-g / ρ`
  have hW : stepPolicyValue (twoActionReward g) hm (fun _ ↦ 1) = fun _ ↦ -g / ρ := by
    refine (eq_policyValue_of_policyBellman_eq _ _ _ _ ?_).symm
    funext s
    simp only [policyBellman, qValue, stepMDP, twoActionReward]
    simp
    field_simp
    ring
  refine ⟨fun _ ↦ -(h * g / 2), fun p ↦ ?_, fun _ _ ↦ le_rfl, ?_, by field_simp⟩
  · obtain ⟨⟨⟩, a⟩ := p
    rw [hQ]
    have hpos : 0 < h * g / 2 := by positivity
    have h0 : twoActionReward g () 0 = 0 := rfl
    have h1 : twoActionReward g () 1 = -g := rfl
    fin_cases a
    · simp only [Fin.zero_eta, Fin.isValue]
      rw [h0, mul_zero, sub_zero, abs_neg, abs_of_pos hpos]
    · simp only [Fin.mk_one, Fin.isValue]
      rw [h1, show -(h * g / 2) - h * -g = h * g / 2 by ring, abs_of_pos hpos]
  · rw [hV, hW]
    ring

end Cslib.Algorithms.Lean.MarkovDecision.SmallTimeSteps
