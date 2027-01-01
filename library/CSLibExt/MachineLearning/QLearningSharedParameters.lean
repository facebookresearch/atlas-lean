/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.QBellman
import CSLibExt.MachineLearning.Regression.LeastSquares

/-!
# Q-learning with shared parameters

In the process below, with positive weights, the expected Q-learning update, written without
normalization, vanishes exactly at the solutions of the projected Bellman optimality equation. This
module computes this solution in a process of two steps where one parameter is shared by the two
states, and shows that its greedy policy can be the worst greedy policy of the class.

The process (`exampleMDP`), without discount: in state `0`, action `0` leads to state `1` with
reward `0` and action `1` ends the episode with reward `c`; in state `1`, action `0` ends with
reward `0` and action `1` ends with reward `1`. The action values with the parameters `(u, v, θ)`
(`qParam`) are `Q(0, 0) = u + θ`, `Q(0, 1) = u`, `Q(1, 0) = v + θ` and `Q(1, 1) = v`, so the greedy
action is the same in both states: the greedy policies of the class are action `0` in both states
(for `θ ≥ 0`, ties going to action `0`, which is harmless) and action `1` in both states (for `θ <
0`), worth `0` and `c`. The policy taking action `0` in state `0` and action `1` in state `1` is
worth `1` and is outside the class. The pairs of state `s` have the weight `w s > 0`, and `A = w 0
(1/2 - c) - w 1`.

* `isMinOn_fitError_iff`: the solutions of the projected Bellman optimality equation are exactly
  the zeros of the expected Q-learning update, and there is exactly one, given explicitly; its
  shared parameter `θ` has the sign of `A`.
* `greedyAction_of_isMinOn_fitError` (for `c ≥ 0` and `A > 0`, which forces `c < 1/2`): the greedy
  policy of the solution takes action `0` in both states and is worth `0`, the worst value among
  the greedy policies of the class, while the estimated value `max_b Q(0, b)` of the start is
  larger than `c`, the larger of the values of the two greedy policies of the class.
* `isMinOn_fitError_consistentTarget`: backing up instead the value of the action that the
  policies of the class take at the next state, the same action, gives one solution with
  `θ = A / (w 0 / 2 + w 1)`, of the same sign, and the same solution when `A ≥ 0`.

At the solution of the second theorem, for `c ≥ 0` and `A > 0`, the maximum backed up from state `1`
is the value of the action that the greedy policy takes there. In this example the two states share
a parameter in the weighted fit. Nothing is said about the convergence of the updates.

## Proof outline

* For nonnegative weights, the change of the weighted squared error along a direction `d` of the
  parameters is a nonnegative quadratic form in `d` minus twice the inner product of `d` with the
  expected update; so a zero of the update is a minimum, and a minimum is a zero, by looking at
  each coordinate direction.
* The update vanishes when `2v + θ = 1`, `2u + θ = y + c` and `θ (w 0 + w 1) = w 0 (y - c) - w 1`,
  where `y = max(v + θ, v)` is the target of the pair `(0, 0)`; for `θ ≥ 0` this gives
  `θ (w 0 / 2 + w 1) = A`, and for `θ ≤ 0`, `θ (3 w 0 / 2 + w 1) = A`. Both cases lead to the sign
  of `A`, which gives existence and uniqueness.
* With the consistent target, `y = v + θ` in both cases.
* The values of the policies solve their Bellman equations, which end after two steps.

## References

* D. P. Bertsekas and J. N. Tsitsiklis, *Neuro-Dynamic Programming*, Athena Scientific, 1996 (not
  read; unverified)
* T. Lu, D. Schuurmans and C. Boutilier, *Non-delusional Q-learning and value-iteration*, NeurIPS
  2018 (not read; unverified)
-/

@[expose] public section

open Cslib.Algorithms.Lean.MarkovDecision

namespace Cslib.MachineLearning.QLearningSharedParameters

/-! ### The process and the class of action values -/

/-- **Two-state process whose first action can stop at once with reward $c$.** For a real number
$c$, the process has the states $0$ and $1$ and the actions $0$ and $1$. In state $0$, action $0$
leads to state $1$ with reward $0$ and action $1$ ends the episode with reward $c$; in state $1$,
action $0$ ends the episode with reward $0$ and action $1$ with reward $1$. The end of the episode
is a row of transition probabilities that are all $0$.

Source: introduced here. -/
def exampleMDP (c : ℝ) : MDP (Fin 2) (Fin 2) ℝ where
  reward s a := if s = 0 then (if a = 0 then 0 else c) else (if a = 0 then 0 else 1)
  prob s a s' := if s = 0 ∧ a = 0 ∧ s' = 1 then 1 else 0

/-- **Action values with one parameter shared by the two states.** On the states $0, 1$ and the
actions $0, 1$, the action values with the parameters $p = (u, v, \theta)$ are $Q_p(0, 0) = u +
\theta$, $Q_p(0, 1) = u$, $Q_p(1, 0) = v + \theta$ and $Q_p(1, 1) = v$.

Source: introduced here. -/
def qParam (p : ℝ × ℝ × ℝ) (sa : Fin 2 × Fin 2) : ℝ :=
  (if sa.1 = 0 then p.1 else p.2.1) + (if sa.2 = 0 then p.2.2 else 0)

/-- **Features of the action values with a shared parameter.** The feature vector of the pair of a
state $s \in \{0, 1\}$ and an action $a \in \{0, 1\}$ is $\varphi(s, a) = (\mathbb{1}[s = 0],
\mathbb{1}[s = 1], \mathbb{1}[a = 0])$, so that $Q(s, a) = u \mathbb{1}[s = 0] + v \mathbb{1}[s =
1] + \theta \mathbb{1}[a = 0]$ is the inner product of $\varphi(s, a)$ with the parameters $(u, v,
\theta)$.

Source: introduced here. -/
def feature (sa : Fin 2 × Fin 2) : ℝ × ℝ × ℝ :=
  (if sa.1 = 0 then 1 else 0, if sa.1 = 0 then 0 else 1, if sa.2 = 0 then 1 else 0)

/-- **Weighted squared error of the action values with a shared parameter.** On the states $0, 1$
and the actions $0, 1$, the action values with the parameters $p = (u, v, \theta)$ are $Q_p(0, 0) =
u + \theta$, $Q_p(0, 1) = u$, $Q_p(1, 0) = v + \theta$ and $Q_p(1, 1) = v$. For weights $w_0, w_1$
of the two states and targets $t(s, a)$, the error at $p$ is $\sum_{(s, a)} w_s (t(s, a) - Q_p(s,
a))^2$.

Source: introduced here. -/
def fitError (w : Fin 2 → ℝ) (t : Fin 2 × Fin 2 → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  ∑ sa, w sa.1 * (t sa - qParam p sa) ^ 2

/-- **Weighted sum of update directions for action values with a shared parameter.** On the states
$0, 1$ and the actions $0, 1$, the action values with the parameters $p = (u, v, \theta)$ are
$Q_p(0, 0) = u + \theta$, $Q_p(0, 1) = u$, $Q_p(1, 0) = v + \theta$ and $Q_p(1, 1) = v$, and
$\varphi(s, a) = (\mathbb{1}[s = 0], \mathbb{1}[s = 1], \mathbb{1}[a = 0])$. For weights $w_0, w_1$
of the two states and targets $t(s, a)$, the update at $p$ is the vector $\sum_{(s, a)} w_s (t(s,
a) - Q_p(s, a))\, \varphi(s, a)$ of $\mathbb{R}^3$.

Source: introduced here. -/
def expectedUpdate (w : Fin 2 → ℝ) (t : Fin 2 × Fin 2 → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ∑ sa, (w sa.1 * (t sa - qParam p sa)) • feature sa

/-- **Greedy action, ties going to action 0.** For action values $Q$ on the states $0, 1$ and the
actions $0, 1$, the greedy action in the state $s$ is $0$ if $Q(s, 1) \le Q(s, 0)$ and $1$
otherwise.

Source: introduced here. -/
noncomputable def greedyAction (Q : Fin 2 × Fin 2 → ℝ) (s : Fin 2) : Fin 2 :=
  if Q (s, 1) ≤ Q (s, 0) then 0 else 1

/-- **Target that backs up the same action at the next state.** In the two-state process in which,
in state $0$, action $0$ leads to state $1$ with reward $0$ and action $1$ ends the episode with
reward $c$, and in state $1$ action $0$ ends with reward $0$ and action $1$ with reward $1$, let $Q$
be action values. The target of the pair $(s, a)$ is $r(s, a) + \sum_{s'} P(s, a, s')\, Q(s', a)$,
with $r$ the rewards and $P$ the transition probabilities, all $0$ at the end of the episode,
without discount.

Source: introduced here. -/
noncomputable def consistentTarget (c : ℝ) (Q : Fin 2 × Fin 2 → ℝ) (sa : Fin 2 × Fin 2) : ℝ :=
  qValue (exampleMDP c) 1 (fun s' ↦ Q (s', sa.2)) sa.1 sa.2

/-! ### The weighted fit -/

-- The weighted squared error, written out.
private theorem fitError_eq (w : Fin 2 → ℝ) (t : Fin 2 × Fin 2 → ℝ) (p : ℝ × ℝ × ℝ) :
    fitError w t p = w 0 * (t (0, 0) - (p.1 + p.2.2)) ^ 2 + w 0 * (t (0, 1) - p.1) ^ 2 +
      (w 1 * (t (1, 0) - (p.2.1 + p.2.2)) ^ 2 + w 1 * (t (1, 1) - p.2.1) ^ 2) := by
  simp [fitError, qParam, Fintype.sum_prod_type, Fin.sum_univ_two]

-- The expected update, written out.
private theorem expectedUpdate_eq (w : Fin 2 → ℝ) (t : Fin 2 × Fin 2 → ℝ) (p : ℝ × ℝ × ℝ) :
    expectedUpdate w t p =
      (w 0 * (t (0, 0) - (p.1 + p.2.2)) + w 0 * (t (0, 1) - p.1),
        w 1 * (t (1, 0) - (p.2.1 + p.2.2)) + w 1 * (t (1, 1) - p.2.1),
        w 0 * (t (0, 0) - (p.1 + p.2.2)) + w 1 * (t (1, 0) - (p.2.1 + p.2.2))) := by
  simp [expectedUpdate, qParam, feature, Fintype.sum_prod_type, Fin.sum_univ_two]

-- For nonnegative weights, the parameters minimize the weighted squared error to fixed targets
-- exactly when the expected update vanishes.
private theorem isMinOn_fitError_iff_expectedUpdate {w : Fin 2 → ℝ} (hw : ∀ s, 0 ≤ w s)
    (t : Fin 2 × Fin 2 → ℝ) (p : ℝ × ℝ × ℝ) :
    IsMinOn (fitError w t) Set.univ p ↔ expectedUpdate w t p = 0 := by
  rw [expectedUpdate_eq]
  simp only [Prod.mk_eq_zero]
  set E00 := w 0 * (t (0, 0) - (p.1 + p.2.2))
  set E01 := w 0 * (t (0, 1) - p.1)
  set E10 := w 1 * (t (1, 0) - (p.2.1 + p.2.2))
  set E11 := w 1 * (t (1, 1) - p.2.1)
  -- the change of the error along a direction `d`
  have hdiff : ∀ d : ℝ × ℝ × ℝ, fitError w t (p + d) - fitError w t p =
      w 0 * ((d.1 + d.2.2) ^ 2 + d.1 ^ 2) + w 1 * ((d.2.1 + d.2.2) ^ 2 + d.2.1 ^ 2) -
        2 * (d.1 * (E00 + E01) + d.2.1 * (E10 + E11) + d.2.2 * (E00 + E10)) := by
    intro d
    simp only [fitError_eq, Prod.fst_add, Prod.snd_add, E00, E01, E10, E11]
    ring
  constructor
  · intro h
    have hmin : ∀ d, 0 ≤ fitError w t (p + d) - fitError w t p := fun d ↦
      sub_nonneg.2 (isMinOn_univ_iff.1 h (p + d))
    refine ⟨?_, ?_, ?_⟩
    · refine LeastSquares.eq_zero_of_forall_quadratic (q := 2 * w 0)
        (by linarith [hw 0]) fun τ ↦ ?_
      have h1 := hmin (τ, 0, 0)
      rw [hdiff] at h1
      simp only at h1
      nlinarith
    · refine LeastSquares.eq_zero_of_forall_quadratic (q := 2 * w 1)
        (by linarith [hw 1]) fun τ ↦ ?_
      have h1 := hmin (0, τ, 0)
      rw [hdiff] at h1
      simp only at h1
      nlinarith
    · refine LeastSquares.eq_zero_of_forall_quadratic (q := w 0 + w 1)
        (by linarith [hw 0, hw 1]) fun τ ↦ ?_
      have h1 := hmin (0, 0, τ)
      rw [hdiff] at h1
      simp only at h1
      nlinarith
  · rintro ⟨h1, h2, h3⟩
    refine isMinOn_univ_iff.2 fun p' ↦ ?_
    have h := hdiff (p' - p)
    rw [add_sub_cancel, h1, h2, h3] at h
    have : 0 ≤ w 0 * (((p' - p).1 + (p' - p).2.2) ^ 2 + (p' - p).1 ^ 2) +
        w 1 * (((p' - p).2.1 + (p' - p).2.2) ^ 2 + (p' - p).2.1 ^ 2) :=
      add_nonneg (mul_nonneg (hw 0) (by positivity)) (mul_nonneg (hw 1) (by positivity))
    linarith

-- With positive weights and targets `y`, `c`, `0` and `1`, the parameters minimize the error to
-- the targets exactly when `2v + θ = 1`, `2u + θ = y + c` and `θ (w₀ + w₁) = w₀ (y - c) - w₁`.
private theorem isMinOn_fitError_iff_eqs {w : Fin 2 → ℝ} (hw : ∀ s, 0 < w s)
    {t : Fin 2 × Fin 2 → ℝ} {c y : ℝ} (h00 : t (0, 0) = y) (h01 : t (0, 1) = c)
    (h10 : t (1, 0) = 0) (h11 : t (1, 1) = 1) (p : ℝ × ℝ × ℝ) :
    IsMinOn (fitError w t) Set.univ p ↔ 2 * p.2.1 + p.2.2 = 1 ∧ 2 * p.1 + p.2.2 = y + c ∧
      p.2.2 * (w 0 + w 1) = w 0 * (y - c) - w 1 := by
  rw [isMinOn_fitError_iff_expectedUpdate (fun s ↦ (hw s).le), expectedUpdate_eq, h00, h01,
    h10, h11]
  simp only [Prod.mk_eq_zero]
  have h0 := hw 0
  have h1 := hw 1
  constructor
  · rintro ⟨e1, e2, e3⟩
    have hv : 2 * p.2.1 + p.2.2 = 1 := by
      have : w 1 * (1 - (2 * p.2.1 + p.2.2)) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith
    have hu : 2 * p.1 + p.2.2 = y + c := by
      have : w 0 * (y + c - (2 * p.1 + p.2.2)) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith
    refine ⟨hv, hu, ?_⟩
    have hu' : p.1 = (y + c - p.2.2) / 2 := by linarith
    have hv' : p.2.1 = (1 - p.2.2) / 2 := by linarith
    rw [hu', hv'] at e3
    linarith
  · rintro ⟨hv, hu, hθ⟩
    have hu' : p.1 = (y + c - p.2.2) / 2 := by linarith
    have hv' : p.2.1 = (1 - p.2.2) / 2 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [hu']; ring
    · rw [hv']; ring
    · rw [hu', hv']; linarith

-- The largest value of the two actions in a state.
private theorem qMax_eq (Q : Fin 2 × Fin 2 → ℝ) (s : Fin 2) :
    qMax Q s = max (Q (s, 0)) (Q (s, 1)) :=
  le_antisymm (Finset.sup'_le _ _ fun b _ ↦ by fin_cases b <;> simp)
    (max_le (Finset.le_sup' (fun b ↦ Q (s, b)) (Finset.mem_univ 0))
      (Finset.le_sup' (fun b ↦ Q (s, b)) (Finset.mem_univ 1)))

-- The Q-learning targets of the process.
private theorem qBellman_example (c : ℝ) (Q : Fin 2 × Fin 2 → ℝ) :
    qBellman (exampleMDP c) 1 Q (0, 0) = max (Q (1, 0)) (Q (1, 1)) ∧
    qBellman (exampleMDP c) 1 Q (0, 1) = c ∧ qBellman (exampleMDP c) 1 Q (1, 0) = 0 ∧
    qBellman (exampleMDP c) 1 Q (1, 1) = 1 := by
  have h := qMax_eq Q 1
  simp only [qMax] at h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [qBellman_apply, exampleMDP, h]

-- The targets consistent with the class.
private theorem consistentTarget_example (c : ℝ) (Q : Fin 2 × Fin 2 → ℝ) :
    consistentTarget c Q (0, 0) = Q (1, 0) ∧ consistentTarget c Q (0, 1) = c ∧
    consistentTarget c Q (1, 0) = 0 ∧ consistentTarget c Q (1, 1) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [consistentTarget, qValue, exampleMDP]

-- The projected Bellman optimality equation, written out.
private theorem isMinOn_qBellman_iff {w : Fin 2 → ℝ} (hw : ∀ s, 0 < w s) (c : ℝ)
    (p : ℝ × ℝ × ℝ) :
    IsMinOn (fitError w (qBellman (exampleMDP c) 1 (qParam p))) Set.univ p ↔
      2 * p.2.1 + p.2.2 = 1 ∧ 2 * p.1 + p.2.2 = max (p.2.1 + p.2.2) p.2.1 + c ∧
      p.2.2 * (w 0 + w 1) = w 0 * (max (p.2.1 + p.2.2) p.2.1 - c) - w 1 := by
  obtain ⟨h00, h01, h10, h11⟩ := qBellman_example c (qParam p)
  have e : max (qParam p (1, 0)) (qParam p (1, 1)) = max (p.2.1 + p.2.2) p.2.1 := by
    simp [qParam]
  rw [e] at h00
  exact isMinOn_fitError_iff_eqs hw h00 h01 h10 h11 p

-- The two linear equations of the shared parameter, on each side of `0`.
private theorem theta_eq_of_eqs {w : Fin 2 → ℝ} {c v θ : ℝ} (hv : 2 * v + θ = 1)
    (hθ : θ * (w 0 + w 1) = w 0 * (max (v + θ) v - c) - w 1) :
    (0 ≤ θ → θ * (w 0 / 2 + w 1) = w 0 * (1 / 2 - c) - w 1) ∧
      (θ ≤ 0 → θ * (3 * w 0 / 2 + w 1) = w 0 * (1 / 2 - c) - w 1) := by
  constructor
  · intro h
    rw [max_eq_left (by linarith)] at hθ
    have : v = (1 - θ) / 2 := by linarith
    rw [this] at hθ
    linarith
  · intro h
    rw [max_eq_right (by linarith)] at hθ
    have : v = (1 - θ) / 2 := by linarith
    rw [this] at hθ
    linarith

/-- **With positive weights and one parameter shared by two states, the projected Bellman optimality
equation of a two-step process has exactly one solution, given explicitly.** Consider the following
process, without discount: in state $0$, action $0$ leads to state $1$ with reward $0$ and action
$1$ ends the episode with reward $c$; in state $1$, action $0$ ends with reward $0$ and action $1$
ends with reward $1$. The action values with the parameters $(u, v, \theta)$ are $Q(0, 0) = u +
\theta$, $Q(0, 1) = u$, $Q(1, 0) = v + \theta$ and $Q(1, 1) = v$: the parameter $\theta$ is shared
by the two states. The targets of Q-learning are $\max_b Q(1, b)$ for the pair $(0, 0)$, $c$ for
$(0, 1)$, $0$ for $(1, 0)$ and $1$ for $(1, 1)$; the pairs of state $s$ have the weight $w_s > 0$.
The parameters solve the projected Bellman optimality equation when they minimize the weighted
squared error $\sum_{(s, a)} w_s (\text{target}(s, a) - Q'(s, a))^2$ over all action values $Q'$ of
the class, the targets being those of their own action values. Write $A = w_0 (1/2 - c) - w_1$.
Then:

1. the parameters solve the projected Bellman optimality equation if and only if the unnormalized
   expected Q-learning update $\sum_{(s, a)} w_s (\text{target}(s, a) - Q(s, a)) \varphi(s, a)$
   vanishes, where $\varphi(s, a)$ is the vector of the coefficients of $u$, $v$ and $\theta$ in
   $Q(s, a)$;
2. the equation has exactly one solution;
3. at the solution, with $y = \max(v + \theta, v)$:

   1. $v = (1 - \theta)/2$;
   2. $2u + \theta = y + c$;
   3. $\theta (w_0 + w_1) = w_0 (y - c) - w_1$;
   4. $\theta = A / (w_0/2 + w_1)$ if $A \ge 0$;
   5. $\theta = A / (3 w_0/2 + w_1)$ if $A \le 0$;
   6. $\theta > 0$ if and only if $w_1 < w_0 (1/2 - c)$;
   7. $\theta < 0$ if and only if $w_0 (1/2 - c) < w_1$.

Source: derived here. Projected Bellman equations for linear architectures, and the fit of the
targets of Q-learning by least squares, are a subject of D. P. Bertsekas and J. N. Tsitsiklis,
*Neuro-Dynamic Programming*, Athena Scientific, 1996 (not read; unverified). -/
theorem isMinOn_fitError_iff {w : Fin 2 → ℝ} (hw : ∀ s, 0 < w s) (c : ℝ) :
    (∀ p, IsMinOn (fitError w (qBellman (exampleMDP c) 1 (qParam p))) Set.univ p ↔
      expectedUpdate w (qBellman (exampleMDP c) 1 (qParam p)) p = 0) ∧
    (∃! p, IsMinOn (fitError w (qBellman (exampleMDP c) 1 (qParam p))) Set.univ p) ∧
    ∀ p, IsMinOn (fitError w (qBellman (exampleMDP c) 1 (qParam p))) Set.univ p →
      p.2.1 = (1 - p.2.2) / 2 ∧
      2 * p.1 + p.2.2 = max (p.2.1 + p.2.2) p.2.1 + c ∧
      p.2.2 * (w 0 + w 1) = w 0 * (max (p.2.1 + p.2.2) p.2.1 - c) - w 1 ∧
      (0 ≤ w 0 * (1 / 2 - c) - w 1 → p.2.2 = (w 0 * (1 / 2 - c) - w 1) / (w 0 / 2 + w 1)) ∧
      (w 0 * (1 / 2 - c) - w 1 ≤ 0 →
        p.2.2 = (w 0 * (1 / 2 - c) - w 1) / (3 * w 0 / 2 + w 1)) ∧
      (0 < p.2.2 ↔ w 1 < w 0 * (1 / 2 - c)) ∧ (p.2.2 < 0 ↔ w 0 * (1 / 2 - c) < w 1) := by
  have h0 := hw 0
  have h1 := hw 1
  set A := w 0 * (1 / 2 - c) - w 1 with hA
  have hd1 : 0 < w 0 / 2 + w 1 := by positivity
  have hd2 : 0 < 3 * w 0 / 2 + w 1 := by positivity
  -- the shared parameter of a solution
  have htheta : ∀ p, IsMinOn (fitError w (qBellman (exampleMDP c) 1 (qParam p))) Set.univ p →
      (0 ≤ A → p.2.2 = A / (w 0 / 2 + w 1)) ∧ (A ≤ 0 → p.2.2 = A / (3 * w 0 / 2 + w 1)) ∧
      (0 < p.2.2 ↔ 0 < A) ∧ (p.2.2 < 0 ↔ A < 0) := by
    intro p hp
    obtain ⟨hv, -, hθ⟩ := (isMinOn_qBellman_iff hw c p).1 hp
    obtain ⟨hpos, hneg⟩ := theta_eq_of_eqs hv hθ
    refine ⟨fun hA0 ↦ ?_, fun hA0 ↦ ?_, ⟨fun h ↦ ?_, fun h ↦ ?_⟩, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
    · rcases le_or_gt 0 p.2.2 with h | h
      · rw [eq_div_iff hd1.ne']; exact hpos h
      · have := hneg h.le; nlinarith
    · rcases le_or_gt p.2.2 0 with h | h
      · rw [eq_div_iff hd2.ne']; exact hneg h
      · have := hpos h.le; nlinarith
    · have := hpos h.le; nlinarith
    · by_contra h'
      push Not at h'
      have := hneg h'; nlinarith
    · have := hneg h.le; nlinarith
    · by_contra h'
      push Not at h'
      have := hpos h'; nlinarith
  refine ⟨fun p ↦ isMinOn_fitError_iff_expectedUpdate (fun s ↦ (hw s).le) _ p, ?_,
    fun p hp ↦ ?_⟩
  · -- the solution, and its uniqueness
    set θ := if 0 ≤ A then A / (w 0 / 2 + w 1) else A / (3 * w 0 / 2 + w 1) with hθdef
    set v := (1 - θ) / 2
    set u := (max (v + θ) v + c - θ) / 2
    have hsol : IsMinOn (fitError w (qBellman (exampleMDP c) 1 (qParam (u, v, θ)))) Set.univ
        (u, v, θ) := by
      rw [isMinOn_qBellman_iff hw c]
      refine ⟨by simp only [v]; ring, by simp only [u]; ring, ?_⟩
      simp only
      by_cases hA0 : 0 ≤ A
      · have hθ : θ = A / (w 0 / 2 + w 1) := by rw [hθdef]; simp [hA0]
        have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
        rw [max_eq_left (by linarith)]
        simp only [v]
        rw [hθ]
        field_simp
        ring
      · have hθ : θ = A / (3 * w 0 / 2 + w 1) := by rw [hθdef]; simp [hA0]
        have hθ0 : θ ≤ 0 := by
          rw [hθ]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hd2.le
        rw [max_eq_right (by linarith)]
        simp only [v]
        rw [hθ]
        field_simp
        ring
    refine ⟨(u, v, θ), hsol, fun q hq ↦ ?_⟩
    -- two solutions have the same shared parameter, hence the same parameters
    have e1 : q.2.2 = θ := by
      by_cases hA0 : 0 ≤ A
      · rw [(htheta q hq).1 hA0]
        exact ((htheta _ hsol).1 hA0).symm
      · rw [(htheta q hq).2.1 (by linarith)]
        exact ((htheta _ hsol).2.1 (by linarith)).symm
    obtain ⟨hv, hu, -⟩ := (isMinOn_qBellman_iff hw c q).1 hq
    have e2 : q.2.1 = v := by simp only [v]; linarith
    refine Prod.ext ?_ (Prod.ext e2 e1)
    simp only [u]
    rw [e1, e2] at hu
    linarith
  · obtain ⟨hv, hu, hθ⟩ := (isMinOn_qBellman_iff hw c p).1 hp
    obtain ⟨t1, t2, t3, t4⟩ := htheta p hp
    refine ⟨by linarith, hu, hθ, t1, t2, ?_, ?_⟩
    · rw [t3, hA, sub_pos]
    · rw [t4, hA, sub_neg]

-- The value of a policy at the start: a solution of its Bellman equation (without discount) is
-- `r(0, π 0) + [π 0 = 0] r(1, π 1)` at the state `0`.
private theorem policyValue_example (c : ℝ) (π : Fin 2 → Fin 2) (V : Fin 2 → ℝ)
    (hV : policyBellman (exampleMDP c) 1 π V = V) :
    V 0 = (exampleMDP c).reward 0 (π 0) +
      (if π 0 = 0 then (exampleMDP c).reward 1 (π 1) else 0) := by
  have h0 := congrFun hV 0
  have h1 := congrFun hV 1
  simp only [policyBellman, qValue, exampleMDP, Fin.sum_univ_two, one_mul] at h0 h1
  simp only [exampleMDP]
  by_cases hπ : π 0 = 0
  · simp [hπ] at h0 h1 ⊢
    linarith
  · simp [hπ] at h0 h1 ⊢
    linarith

-- The Bellman equation of a policy has exactly one solution.
private theorem existsUnique_policyBellman (c : ℝ) (π : Fin 2 → Fin 2) :
    ∃! V, policyBellman (exampleMDP c) 1 π V = V := by
  refine ⟨![(exampleMDP c).reward 0 (π 0) + if π 0 = 0 then (exampleMDP c).reward 1 (π 1) else 0,
    (exampleMDP c).reward 1 (π 1)], ?_, fun V hV ↦ ?_⟩
  · funext s
    fin_cases s <;> simp [policyBellman, qValue, exampleMDP]
  · have h0 := congrFun hV 0
    have h1 := congrFun hV 1
    have e1 : V 1 = (exampleMDP c).reward 1 (π 1) := by
      rw [← h1]
      simp [policyBellman, qValue, exampleMDP]
    funext s
    fin_cases s
    · exact policyValue_example c π V hV
    · exact e1

/-- **For $c \ge 0$ and weights $w_0, w_1 > 0$ with $w_1 < w_0 (1/2 - c)$, the greedy policy of the
solution of the projected Bellman optimality equation has the least value among the greedy policies
of the class, while its estimated value is larger than the value of each of them.** Consider the
following process, without discount: in state $0$, action $0$ leads to state $1$ with reward $0$ and
action $1$ ends the episode with reward $c$; in state $1$, action $0$ ends with reward $0$ and
action $1$ ends with reward $1$. The action values with the parameters $(u, v, \theta)$ are
$Q(0, 0) = u + \theta$, $Q(0, 1) = u$, $Q(1, 0) = v + \theta$ and $Q(1, 1) = v$: the parameter
$\theta$ is shared by the two states. The targets of Q-learning are $\max_b Q(1, b)$ for the pair
$(0, 0)$, $c$ for $(0, 1)$, $0$ for $(1, 0)$ and $1$ for $(1, 1)$; the pairs of state $s$ have the
weight $w_s > 0$. The parameters solve the projected Bellman optimality equation when they minimize
the weighted squared error $\sum_{(s, a)} w_s (\text{target}(s, a) - Q'(s, a))^2$ over all action
values $Q'$ of the class, the targets being those of their own action values. The greedy policy of
action values takes in each state the action of larger value, action $0$ when the two are equal. Let
$c \ge 0$ and $w_1 < w_0 (1/2 - c)$ (so that $c < 1/2$), and let the parameters solve the projected
Bellman optimality equation. Then:

1. the Bellman equation $V(s) = r(s, \pi(s)) + \sum_{s'} P(s, \pi(s), s') V(s')$ of every policy
   $\pi$ that takes one action in each state has exactly one solution $V$, the value of $\pi$, where
   the transition probabilities at the end of the episode are $0$;
2. in both states action $0$ has a strictly larger value than action $1$;
3. the value of the greedy policy of the solution is $0$ in state $0$;
4. the greedy policy of any parameters takes action $0$ in both states or action $1$ in both
   states;
5. the value of the greedy policy of any parameters is between $0$ and $c$ in state $0$;
6. the value of the policy with action $1$ in both states is $c$ in state $0$;
7. the value of the policy with action $0$ in state $0$ and action $1$ in state $1$ is $1$ in
   state $0$;
8. the largest value $\max_b Q(1, b)$ in state $1$ is $Q(1, 0)$, the value of the action that the
   greedy policy takes there;
9. the estimated value $\max_b Q(0, b)$ of state $0$ is larger than $c$.

Source: derived here. That Q-learning with function approximation can reach a greedy policy that is
not the best of its class, because its backups use actions that no single greedy policy of the class
takes together, is the subject of T. Lu, D. Schuurmans and C. Boutilier, *Non-delusional Q-learning
and value-iteration*, NeurIPS 2018 (not read; unverified). -/
theorem greedyAction_of_isMinOn_fitError {w : Fin 2 → ℝ} (hw : ∀ s, 0 < w s) {c : ℝ}
    (hc : 0 ≤ c) (hA : w 1 < w 0 * (1 / 2 - c)) {p : ℝ × ℝ × ℝ}
    (hp : IsMinOn (fitError w (qBellman (exampleMDP c) 1 (qParam p))) Set.univ p) :
    (∀ π, ∃! V, policyBellman (exampleMDP c) 1 π V = V) ∧
    (∀ s, qParam p (s, 1) < qParam p (s, 0)) ∧
    (∀ V, policyBellman (exampleMDP c) 1 (greedyAction (qParam p)) V = V → V 0 = 0) ∧
    (∀ q, greedyAction (qParam q) = (fun _ ↦ 0) ∨ greedyAction (qParam q) = fun _ ↦ 1) ∧
    (∀ q V, policyBellman (exampleMDP c) 1 (greedyAction (qParam q)) V = V → 0 ≤ V 0 ∧ V 0 ≤ c) ∧
    (∀ V, policyBellman (exampleMDP c) 1 (fun _ ↦ 1) V = V → V 0 = c) ∧
    (∀ V, policyBellman (exampleMDP c) 1 ![0, 1] V = V → V 0 = 1) ∧
    qMax (qParam p) 1 = qParam p (1, 0) ∧ c < qMax (qParam p) 0 := by
  obtain ⟨-, -, hfix⟩ := isMinOn_fitError_iff hw c
  obtain ⟨hv, hu, -, -, -, hpos, -⟩ := hfix p hp
  have hθ : 0 < p.2.2 := hpos.2 hA
  have hc2 : c < 1 / 2 := by
    have h1 := hw 1
    have h0 := hw 0
    by_contra h
    push Not at h
    nlinarith
  have hgreedy : greedyAction (qParam p) = fun _ ↦ 0 := by
    funext s
    fin_cases s <;> simp [greedyAction, qParam, hθ.le]
  have hclass : ∀ q : ℝ × ℝ × ℝ,
      greedyAction (qParam q) = (fun _ ↦ 0) ∨ greedyAction (qParam q) = fun _ ↦ 1 := by
    intro q
    by_cases hq : 0 ≤ q.2.2
    · left
      funext s
      fin_cases s <;> simp [greedyAction, qParam, hq]
    · right
      push Not at hq
      funext s
      fin_cases s <;> simp [greedyAction, qParam, hq]
  refine ⟨existsUnique_policyBellman c, fun s ↦ ?_, fun V hV ↦ ?_, hclass, fun q V hV ↦ ?_,
    fun V hV ↦ ?_, fun V hV ↦ ?_, ?_, ?_⟩
  · fin_cases s <;> simp [qParam, hθ]
  · rw [hgreedy] at hV
    rw [policyValue_example c _ V hV]
    simp [exampleMDP]
  · rw [policyValue_example c _ V hV]
    rcases hclass q with h | h <;> rw [h] <;> simp [exampleMDP, hc]
  · rw [policyValue_example c _ V hV]
    simp [exampleMDP]
  · rw [policyValue_example c _ V hV]
    simp [exampleMDP]
  · rw [qMax_eq]
    simp [qParam, hθ.le]
  · rw [qMax_eq]
    have e1 : qParam p (0, 0) = p.1 + p.2.2 := by simp [qParam]
    have e2 : qParam p (0, 1) = p.1 := by simp [qParam]
    rw [e1, e2, max_eq_left (by linarith)]
    rw [max_eq_left (by linarith)] at hu
    linarith

/-- **With positive weights, backing up the value of the action that the class takes at the next
state gives exactly one solution, whose shared parameter has the same sign, and which solves the
projected Bellman optimality equation when that parameter is nonnegative.** Consider the following
process, without discount: in state $0$, action $0$ leads to state $1$ with reward $0$ and action
$1$ ends the episode with reward $c$; in state $1$, action $0$ ends with reward $0$ and action $1$
ends with reward $1$. The action values with the parameters $(u, v, \theta)$ are $Q(0, 0) = u +
\theta$, $Q(0, 1) = u$, $Q(1, 0) = v + \theta$ and $Q(1, 1) = v$: the parameter $\theta$ is shared
by the two states. The targets of Q-learning are $\max_b Q(1, b)$ for the pair $(0, 0)$, $c$ for
$(0, 1)$, $0$ for $(1, 0)$ and $1$ for $(1, 1)$; the pairs of state $s$ have the weight $w_s > 0$.
The parameters solve the projected Bellman optimality equation when they minimize the weighted
squared error $\sum_{(s, a)} w_s (\text{target}(s, a) - Q'(s, a))^2$ over all action values $Q'$ of
the class, the targets being those of their own action values. The policies of the class take the
same action in both states, so the target of the pair $(0, 0)$ consistent with the class is $Q(1,
0)$ instead of $\max_b Q(1, b)$; the other targets are unchanged. Write $A = w_0 (1/2 - c) - w_1$.
Then:

1. the equation with the consistent target has exactly one solution;
2. at this solution:

   1. $\theta = A / (w_0/2 + w_1)$;
   2. $\theta > 0$ if and only if $w_1 < w_0 (1/2 - c)$;
   3. $\theta < 0$ if and only if $w_0 (1/2 - c) < w_1$;
   4. if $w_1 \le w_0 (1/2 - c)$, it also solves the projected Bellman optimality equation.

Source: derived here. Backups restricted to actions that a policy of the class can take, against
this failure of Q-learning with function approximation, are from T. Lu, D. Schuurmans and C.
Boutilier, *Non-delusional Q-learning and value-iteration*, NeurIPS 2018 (not read; unverified). -/
theorem isMinOn_fitError_consistentTarget {w : Fin 2 → ℝ} (hw : ∀ s, 0 < w s) (c : ℝ) :
    (∃! p, IsMinOn (fitError w (consistentTarget c (qParam p))) Set.univ p) ∧
    ∀ p, IsMinOn (fitError w (consistentTarget c (qParam p))) Set.univ p →
      p.2.2 = (w 0 * (1 / 2 - c) - w 1) / (w 0 / 2 + w 1) ∧
      (0 < p.2.2 ↔ w 1 < w 0 * (1 / 2 - c)) ∧ (p.2.2 < 0 ↔ w 0 * (1 / 2 - c) < w 1) ∧
      (w 1 ≤ w 0 * (1 / 2 - c) →
        IsMinOn (fitError w (qBellman (exampleMDP c) 1 (qParam p))) Set.univ p) := by
  have h0 := hw 0
  have h1 := hw 1
  set A := w 0 * (1 / 2 - c) - w 1 with hA
  have hd1 : 0 < w 0 / 2 + w 1 := by positivity
  have hiff : ∀ p, IsMinOn (fitError w (consistentTarget c (qParam p))) Set.univ p ↔
      2 * p.2.1 + p.2.2 = 1 ∧ 2 * p.1 + p.2.2 = (p.2.1 + p.2.2) + c ∧
      p.2.2 * (w 0 + w 1) = w 0 * ((p.2.1 + p.2.2) - c) - w 1 := fun p ↦ by
    obtain ⟨h00, h01, h10, h11⟩ := consistentTarget_example c (qParam p)
    have e : qParam p (1, 0) = p.2.1 + p.2.2 := by simp [qParam]
    rw [e] at h00
    exact isMinOn_fitError_iff_eqs hw h00 h01 h10 h11 p
  -- the shared parameter of a solution
  have htheta : ∀ p, IsMinOn (fitError w (consistentTarget c (qParam p))) Set.univ p →
      p.2.2 = A / (w 0 / 2 + w 1) := fun p hp ↦ by
    obtain ⟨hv, -, hθ⟩ := (hiff p).1 hp
    have : p.2.1 = (1 - p.2.2) / 2 := by linarith
    rw [this] at hθ
    rw [eq_div_iff hd1.ne']
    linarith
  refine ⟨?_, fun p hp ↦ ?_⟩
  · set θ := A / (w 0 / 2 + w 1) with hθdef
    set v := (1 - θ) / 2
    set u := (v + θ + c - θ) / 2
    have hsol : IsMinOn (fitError w (consistentTarget c (qParam (u, v, θ)))) Set.univ
        (u, v, θ) := by
      rw [hiff]
      refine ⟨by simp only [v]; ring, by simp only [u]; ring, ?_⟩
      simp only [v]
      rw [hθdef]
      field_simp
      ring
    refine ⟨(u, v, θ), hsol, fun q hq ↦ ?_⟩
    have e1 : q.2.2 = θ := htheta q hq
    obtain ⟨hv, hu, -⟩ := (hiff q).1 hq
    have e2 : q.2.1 = v := by simp only [v]; linarith
    refine Prod.ext ?_ (Prod.ext e2 e1)
    simp only [u]
    rw [e1, e2] at hu
    linarith
  · have hθ := htheta p hp
    refine ⟨hθ, ?_, ?_, fun hA0 ↦ ?_⟩
    · rw [hθ, div_pos_iff_of_pos_right hd1, hA, sub_pos]
    · rw [hθ, div_neg_iff, hA, sub_neg]
      constructor
      · rintro (⟨-, h⟩ | ⟨h, -⟩)
        · linarith
        · linarith
      · intro h
        exact Or.inr ⟨by linarith, hd1⟩
    · -- for `θ ≥ 0` the two targets agree
      obtain ⟨hv, hu, hθ'⟩ := (hiff p).1 hp
      have hθ0 : 0 ≤ p.2.2 := by rw [hθ]; exact div_nonneg (by linarith) hd1.le
      rw [isMinOn_qBellman_iff hw c, max_eq_left (by linarith)]
      exact ⟨hv, hu, hθ'⟩

end Cslib.MachineLearning.QLearningSharedParameters
