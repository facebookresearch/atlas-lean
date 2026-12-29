/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.QBellman
import Mathlib.Tactic.TFAE

/-!
# The transformed Bellman operator

For a finite Markov decision process with rewards $r(s, a)$, transition probabilities
$P(s' \mid s, a)$ and a discount $\gamma$, and for functions $h, g : \mathbb{R} \to \mathbb{R}$, the
transformed Bellman operator acts on action values by
$$(T_{h,g} Q)(s, a) = \sum_{s'} P(s' \mid s, a)\,
h\bigl(r(s, a) + \gamma \max_{a'} g(Q(s', a'))\bigr),$$
with the expectation outside $h$. The case of interest is $g = h^{-1}$. The operator, the
contraction and the case of deterministic transitions are those of Pohlen et al., Section 3.2,
Proposition A.1 and Proposition 3.1(ii), adapted as the docstrings say; the affine characterization
is derived here.

* If $h$ and $g$ are Lipschitz with constants $L$ and $L'$, the operator is Lipschitz with constant
  $|\gamma| L L'$ in the supremum distance, with a unique fixed point when $|\gamma| L L' < 1$.
* With deterministic transitions and $0 \le \gamma < 1$, $T_{h,g} Q = h \circ T(g \circ Q)$, where
  $T$ is the Bellman optimality operator on action values. So, when $g(h(x)) = x$, $h \circ Q^*$ is
  its only fixed point, where $Q^*$ are the optimal action values, and, for continuous $h$, its
  iterates converge to $h \circ Q^*$, with no Lipschitz condition.
* When $g(h(x)) = x$ and $0 < \gamma < 1$, $h \circ Q^*$ is a fixed point for every stochastic
  process if and only if $h$ is affine: a state that moves to one of two absorbing states forces $h$
  to preserve convex combinations.

## References

* T. Pohlen, B. Piot, T. Hester, M. Gheshlaghi Azar, D. Horgan, D. Budden, G. Barth-Maron,
  H. van Hasselt, J. Quan, M. Večerík, M. Hessel, R. Munos and O. Pietquin, *Observe and Look
  Further: Achieving Consistent Performance on Atari*, arXiv:1805.11593, 2018, Section 3.2, p. 3,
  Proposition 3.1(ii), p. 4, and Proposition A.1, p. 11 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Filter Topology
open scoped NNReal

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

/-- **Transformed Bellman operator.** Let $M$ be a Markov decision process with a finite set of
states $S$, a finite nonempty set of actions $A$, rewards $r(s, a)$ and transition probabilities
$P(s' \mid s, a)$, let $\gamma$ be a real number and let $h, g : \mathbb{R} \to \mathbb{R}$. The
transformed Bellman operator sends an action-value function $Q : S \times A \to \mathbb{R}$ to

$$(T_{h,g} Q)(s, a) = \sum_{s' \in S} P(s' \mid s, a)\,
h\Bigl(r(s, a) + \gamma \max_{a' \in A} g\bigl(Q(s', a')\bigr)\Bigr).$$

Source: T. Pohlen, B. Piot, T. Hester, M. Gheshlaghi Azar, D. Horgan, D. Budden, G. Barth-Maron,
H. van Hasselt, J. Quan, M. Večerík, M. Hessel, R. Munos and O. Pietquin, *Observe and Look Further:
Achieving Consistent Performance on Atari*, arXiv:1805.11593, 2018, Section 3.2, p. 3 (not read;
unverified), where the operator is defined with the expectation outside $h$; adapted: here $g$ is
any function, not only the inverse of $h$. -/
noncomputable def transformedQBellman (M : MDP S A ℝ) (γ : ℝ) (h g : ℝ → ℝ) (Q : S × A → ℝ) :
    S × A → ℝ :=
  fun p => ∑ s', M.prob p.1 p.2 s' * h (M.reward p.1 p.2 + γ * qMax (g ∘ Q) s')

omit [Fintype S] in
-- One-sided bound for state maxima: action values within `d` of each other have state maxima within
-- `d` (the same fact as a private lemma of the Q-form Bellman operator module).
private theorem qMax_le_of_close {Q Q' : S × A → ℝ} {d : ℝ}
    (h : ∀ p, |Q p - Q' p| ≤ d) (s : S) : qMax Q s - qMax Q' s ≤ d := by
  rw [sub_le_iff_le_add]
  apply Finset.sup'_le
  intro b _
  have hb : Q (s, b) - Q' (s, b) ≤ d := (abs_le.mp (h (s, b))).2
  have h1 : Q (s, b) ≤ d + Q' (s, b) := sub_le_iff_le_add.mp hb
  exact h1.trans (add_le_add_right (Finset.le_sup' (fun b => Q' (s, b)) (Finset.mem_univ b)) d)

omit [Fintype S] in
-- State maxima of action values within `d` of each other differ by at most `d`.
private theorem abs_qMax_le_of_close {Q Q' : S × A → ℝ} {d : ℝ}
    (h : ∀ p, |Q p - Q' p| ≤ d) (s : S) : |qMax Q s - qMax Q' s| ≤ d := by
  rw [abs_le]
  refine ⟨?_, qMax_le_of_close h s⟩
  have hswap : ∀ p, |Q' p - Q p| ≤ d := fun p => by rw [abs_sub_comm]; exact h p
  have h2 := qMax_le_of_close hswap s
  linarith

/-- **For transition probabilities and functions $h$ and $g$ that are Lipschitz with constants $L$
and $L'$, the transformed Bellman operator is Lipschitz with constant $|\gamma| L L'$, and when
$|\gamma| L L' < 1$ it has a unique fixed point, the limit of its iterates.** Let $M$ be a Markov
decision process with a finite set of states $S$, a finite nonempty set of actions $A$, rewards
$r(s, a)$ and transition probabilities $P(s' \mid s, a)$ that are nonnegative and sum to $1$ over
$s'$, let $\gamma$ be a real number and let $h, g : \mathbb{R} \to \mathbb{R}$ be Lipschitz with
constants $L \ge 0$ and $L' \ge 0$. Let $T_{h,g}$ be the transformed Bellman operator, $(T_{h,g}
Q)(s, a) = \sum_{s'} P(s' \mid s, a)\, h(r(s, a) + \gamma \max_{a'} g(Q(s', a')))$, and let $d(Q,
Q') = \max_{(s, a)} |Q(s, a) - Q'(s, a)|$ be the supremum distance of action-value functions. Then
for all action-value functions $Q$ and $Q'$,

$$d(T_{h,g} Q, T_{h,g} Q') \le |\gamma| L L'\, d(Q, Q'),$$

and if $|\gamma| L L' < 1$, then $T_{h,g}$ has exactly one fixed point, and the iterates
$T_{h,g}^n Q_0$ converge to it from every action-value function $Q_0$.

Source: the contraction is T. Pohlen, B. Piot, T. Hester, M. Gheshlaghi Azar, D. Horgan, D. Budden,
G. Barth-Maron, H. van Hasselt, J. Quan, M. Večerík, M. Hessel, R. Munos and O. Pietquin, *Observe
and Look Further: Achieving Consistent Performance on Atari*, arXiv:1805.11593, 2018,
Proposition A.1, p. 11 (not read; unverified), there with the constant $\gamma L L'$ for
$g = h^{-1}$, $L'$ the Lipschitz constant of $h^{-1}$; adapted: here $g$ is any Lipschitz function
and $\gamma$ any real number. Derived here: the fixed point and the convergence of the iterates,
from Banach's fixed point theorem. -/
theorem lipschitzWith_transformedQBellman {M : MDP S A ℝ} (hM : M.Stochastic) (γ : ℝ)
    {h g : ℝ → ℝ} {L L' : ℝ≥0} (hh : LipschitzWith L h) (hg : LipschitzWith L' g) :
    LipschitzWith (Real.nnabs γ * L * L') (transformedQBellman M γ h g) ∧
      (|γ| * L * L' < 1 → ∃ Q, transformedQBellman M γ h g Q = Q ∧
        (∀ Q', transformedQBellman M γ h g Q' = Q' → Q' = Q) ∧
        ∀ Q₀, Tendsto (fun n => (transformedQBellman M γ h g)^[n] Q₀) atTop (𝓝 Q)) := by
  have hK : ((Real.nnabs γ * L * L' : ℝ≥0) : ℝ) = |γ| * L * L' := by
    rw [NNReal.coe_mul, NNReal.coe_mul, Real.coe_nnabs]
  have hlip : LipschitzWith (Real.nnabs γ * L * L') (transformedQBellman M γ h g) := by
    refine LipschitzWith.of_dist_le_mul fun Q Q' => ?_
    rw [hK, dist_pi_le_iff (mul_nonneg (by positivity) dist_nonneg)]
    rintro ⟨s, a⟩
    have hg' : ∀ p, |(g ∘ Q) p - (g ∘ Q') p| ≤ L' * dist Q Q' := fun p => by
      rw [← Real.dist_eq]
      exact (hg.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (dist_le_pi_dist Q Q' p) L'.2)
    have hterm : ∀ s', |h (M.reward s a + γ * qMax (g ∘ Q) s') -
        h (M.reward s a + γ * qMax (g ∘ Q') s')| ≤ |γ| * L * L' * dist Q Q' := by
      intro s'
      rw [← Real.dist_eq]
      refine (hh.dist_le_mul _ _).trans ?_
      rw [Real.dist_eq, add_sub_add_left_eq_sub, ← mul_sub, abs_mul]
      calc (L : ℝ) * (|γ| * |qMax (g ∘ Q) s' - qMax (g ∘ Q') s'|)
          ≤ L * (|γ| * (L' * dist Q Q')) := by
            gcongr
            exact abs_qMax_le_of_close hg' s'
        _ = |γ| * L * L' * dist Q Q' := by ring
    rw [Real.dist_eq]
    change |∑ s', M.prob s a s' * h (M.reward s a + γ * qMax (g ∘ Q) s') -
      ∑ s', M.prob s a s' * h (M.reward s a + γ * qMax (g ∘ Q') s')| ≤ _
    rw [← Finset.sum_sub_distrib]
    calc |∑ s', (M.prob s a s' * h (M.reward s a + γ * qMax (g ∘ Q) s') -
          M.prob s a s' * h (M.reward s a + γ * qMax (g ∘ Q') s'))|
        ≤ ∑ s', M.prob s a s' * (|γ| * L * L' * dist Q Q') := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s' _ => ?_)
          rw [← mul_sub, abs_mul, abs_of_nonneg (hM.1 s a s')]
          exact mul_le_mul_of_nonneg_left (hterm s') (hM.1 s a s')
      _ = |γ| * L * L' * dist Q Q' := by rw [← Finset.sum_mul, hM.2 s a, one_mul]
  refine ⟨hlip, fun hlt => ?_⟩
  have hc : ContractingWith (Real.nnabs γ * L * L') (transformedQBellman M γ h g) :=
    ⟨by rw [← NNReal.coe_lt_coe, hK, NNReal.coe_one]; exact hlt, hlip⟩
  exact ⟨ContractingWith.fixedPoint _ hc, hc.fixedPoint_isFixedPt,
    fun Q' hQ' => hc.fixedPoint_unique hQ', hc.tendsto_iterate_fixedPoint⟩

/-- **The transformed Bellman operator with deterministic transitions.** Let $M$ be a Markov
decision process with a finite set of states $S$, a finite nonempty set of actions $A$, rewards
$r(s, a)$ and transition probabilities $P(s' \mid s, a)$ that are nonnegative and sum to $1$ over
$s'$, and let $0 \le \gamma < 1$. Suppose that the transitions are deterministic: for a map
$\nu : S \times A \to S$, $P(\nu(s, a) \mid s, a) = 1$ for every state $s$ and action $a$. Let $T$
be the Bellman optimality operator on action values,
$(TQ)(s, a) = r(s, a) + \gamma \sum_{s'} P(s' \mid s, a) \max_{a'} Q(s', a')$, and $Q^*$ its unique
fixed point, the optimal action values. Let $h, g : \mathbb{R} \to \mathbb{R}$, let $T_{h,g}$ be the
transformed Bellman operator,
$(T_{h,g} Q)(s, a) = \sum_{s'} P(s' \mid s, a)\, h(r(s, a) + \gamma \max_{a'} g(Q(s', a')))$, and
write $h \circ Q$ for $(s, a) \mapsto h(Q(s, a))$. Then:

1. $T_{h,g} Q = h \circ T(g \circ Q)$ for every action-value function $Q$;
2. if $g(h(x)) = x$ for every real $x$, an action-value function is a fixed point of $T_{h,g}$ if
   and only if it is $h \circ Q^*$;
3. if moreover $h$ is continuous, the iterates $T_{h,g}^n Q_0$ converge to $h \circ Q^*$ from every
   action-value function $Q_0$.

Source: items 2 and 3 are T. Pohlen, B. Piot, T. Hester, M. Gheshlaghi Azar, D. Horgan, D. Budden,
G. Barth-Maron, H. van Hasselt, J. Quan, M. Večerík, M. Hessel, R. Munos and O. Pietquin, *Observe
and Look Further: Achieving Consistent Performance on Atari*, arXiv:1805.11593, 2018,
Proposition 3.1(ii), p. 4 (not read; unverified); adapted: here $h$ is continuous instead of
monotone, and only $g(h(x)) = x$ is assumed. Derived here: item 1. -/
theorem transformedQBellman_deterministic {M : MDP S A ℝ} (hM : M.Stochastic) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (h g : ℝ → ℝ) {ν : S → A → S}
    (hν : ∀ s a, M.prob s a (ν s a) = 1) :
    (∀ Q, transformedQBellman M γ h g Q = h ∘ qBellman M γ (g ∘ Q)) ∧
    (Function.LeftInverse g h →
      (∀ Q, transformedQBellman M γ h g Q = Q ↔ Q = h ∘ optimalQ M γ hM hγ0 hγ1) ∧
      (Continuous h → ∀ Q₀, Tendsto (fun n => (transformedQBellman M γ h g)^[n] Q₀) atTop
        (𝓝 (h ∘ optimalQ M γ hM hγ0 hγ1)))) := by
  classical
  have hsum : ∀ s a (f : S → ℝ), ∑ s', M.prob s a s' * f s' = f (ν s a) := fun s a f => by
    have hrest : ∑ s' ∈ Finset.univ.erase (ν s a), M.prob s a s' = 0 := by
      have e := Finset.add_sum_erase Finset.univ (M.prob s a) (Finset.mem_univ (ν s a))
      rw [hM.2 s a, hν s a] at e
      linarith
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun s' _ => hM.1 s a s').1 hrest
    rw [Finset.sum_eq_single (ν s a) (fun s' _ hne => by
      rw [h0 s' (Finset.mem_erase.2 ⟨hne, Finset.mem_univ s'⟩), zero_mul])
      fun hn => absurd (Finset.mem_univ _) hn, hν s a, one_mul]
  have hform : ∀ Q, transformedQBellman M γ h g Q = h ∘ qBellman M γ (g ∘ Q) := fun Q => by
    funext ⟨s, a⟩
    change ∑ s', M.prob s a s' * h (M.reward s a + γ * qMax (g ∘ Q) s') =
      h (M.reward s a + γ * ∑ s', M.prob s a s' * qMax (g ∘ Q) s')
    rw [hsum, hsum]
  refine ⟨hform, fun hgh => ?_⟩
  have hcomp : ∀ Q : S × A → ℝ, g ∘ (h ∘ Q) = Q := fun Q => funext fun p => hgh (Q p)
  refine ⟨fun Q => ⟨fun hQ => ?_, ?_⟩, fun hc Q₀ => ?_⟩
  · have hQ' : Q = h ∘ qBellman M γ (g ∘ Q) := hQ.symm.trans (hform Q)
    have hfix : qBellman M γ (g ∘ Q) = g ∘ Q := by
      conv_rhs => rw [hQ', hcomp]
    rw [hQ', hfix, eq_optimalQ_of_qBellman_eq hM hγ0 hγ1 hfix]
  · rintro rfl
    rw [hform, hcomp, qBellman_optimalQ]
  · have hiter : ∀ n, (transformedQBellman M γ h g)^[n + 1] Q₀ =
        h ∘ (qBellman M γ)^[n + 1] (g ∘ Q₀) := fun n => by
      induction n with
      | zero => exact hform Q₀
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, hform, hcomp,
          Function.iterate_succ_apply' (qBellman M γ) (n + 1) (g ∘ Q₀)]
    refine (tendsto_add_atTop_iff_nat 1).1 ?_
    simp only [hiter]
    have hcont : Continuous fun Q : S × A → ℝ => h ∘ Q :=
      continuous_pi fun p => hc.comp (continuous_apply p)
    exact (hcont.tendsto _).comp ((tendsto_add_atTop_iff_nat 1).2
      ((qBellman_contracting hM hγ0 hγ1).tendsto_iterate_fixedPoint (g ∘ Q₀)))

-- An affine transformation with a left inverse keeps the transformed optimal values a fixed point.
private theorem transformedQBellman_comp_optimalQ_of_affine {M : MDP S A ℝ}
    (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {h g : ℝ → ℝ}
    (hgh : Function.LeftInverse g h) {c d : ℝ} (hcd : ∀ x, h x = c * x + d) :
    transformedQBellman M γ h g (h ∘ optimalQ M γ hM hγ0 hγ1) = h ∘ optimalQ M γ hM hγ0 hγ1 := by
  set Q := optimalQ M γ hM hγ0 hγ1
  have hgQ : g ∘ (h ∘ Q) = Q := funext fun p => hgh (Q p)
  funext ⟨s, a⟩
  have hQ : Q (s, a) = M.reward s a + γ * ∑ s', M.prob s a s' * qMax Q s' :=
    (congrFun (qBellman_optimalQ hM hγ0 hγ1) (s, a)).symm
  change ∑ s', M.prob s a s' * h (M.reward s a + γ * qMax (g ∘ (h ∘ Q)) s') = h (Q (s, a))
  rw [hgQ, hcd, hQ]
  simp only [hcd]
  rw [Finset.sum_congr rfl fun s' _ => show M.prob s a s' * (c * (M.reward s a + γ * qMax Q s') + d)
      = (c * M.reward s a + d) * M.prob s a s' + c * γ * (M.prob s a s' * qMax Q s') by ring,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hM.2 s a]
  ring

/-- **A three-state process with one action.** Let $\gamma$, $p$, $x$ and $y$ be real numbers. The
process has the states $0, 1, 2$ and one action. State $0$ has the reward $0$ and moves to the
states $1$ and $2$ with the weights $p$ and $1 - p$; the states $1$ and $2$ stay where they are,
with the rewards $(1 - \gamma) x / \gamma$ and $(1 - \gamma) y / \gamma$, read as $0$ when $\gamma =
0$. For $0 < \gamma < 1$ and $0 \le p \le 1$ the weights are transition probabilities and the
discounted values of the states $1$ and $2$ are $x / \gamma$ and $y / \gamma$.

Source: introduced here. -/
noncomputable def twoPointMDP (γ p x y : ℝ) : MDP (Fin 3) Unit ℝ where
  reward s _ := ![0, (1 - γ) * x / γ, (1 - γ) * y / γ] s
  prob s _ s' := ![![0, p, 1 - p], ![0, 1, 0], ![0, 0, 1]] s s'

/-- **The transitions of the three-state process are probabilities.** Let $0 \le p \le 1$ and let
$\gamma$, $x$ and $y$ be real numbers. In the process with states $0, 1, 2$ and one action, in which
state $0$ moves to state $1$ with probability $p$ and to state $2$ with probability $1 - p$ and the
states $1$ and $2$ stay where they are, every row of transition probabilities is nonnegative and
sums to $1$.

Source: derived here. -/
theorem twoPointMDP_stochastic (γ : ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x y : ℝ) :
    (twoPointMDP γ p x y).Stochastic := by
  refine ⟨fun s _ s' => ?_, fun s _ => ?_⟩
  · fin_cases s <;> fin_cases s' <;> simp [twoPointMDP, hp0, hp1]
  · fin_cases s <;> simp [twoPointMDP, Fin.sum_univ_three]

/-- **Maximum of an action value over a single action.** If a finite set of actions has exactly one
element $a$, then the maximum over the actions of a real function $Q$ of state-action pairs at a
state $s$ is $Q(s, a)$.

Source: derived here. -/
theorem qMax_unique {T B : Type*} [Fintype B] [Unique B] (Q : T × B → ℝ) (t : T) :
    qMax Q t = Q (t, default) :=
  le_antisymm (Finset.sup'_le _ _ fun b _ => by rw [Unique.eq_default b])
    (Finset.le_sup' (fun b => Q (t, b)) (Finset.mem_univ default))

/-- **Optimal action values of the three-state process.** Let $0 < \gamma < 1$, $0 \le p \le 1$ and
let $x$ and $y$ be real numbers. In the process with states $0, 1, 2$ and one action, state $0$ has
the reward $0$ and moves to state $1$ with probability $p$ and to state $2$ with probability $1 -
p$; the states $1$ and $2$ stay where they are, with the rewards $(1 - \gamma) x / \gamma$ and $(1 -
\gamma) y / \gamma$. Its optimal action values are $p x + (1 - p) y$ at $0$, $x / \gamma$ at $1$ and
$y / \gamma$ at $2$.

Source: derived here. -/
theorem optimalQ_twoPointMDP {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (x y : ℝ) :
    optimalQ (twoPointMDP γ p x y) γ (twoPointMDP_stochastic γ hp0 hp1 x y) hγ0.le hγ1 =
      fun q => ![p * x + (1 - p) * y, x / γ, y / γ] q.1 := by
  refine (eq_optimalQ_of_qBellman_eq _ _ _ ?_).symm
  funext ⟨s, u⟩
  change (twoPointMDP γ p x y).reward s u + γ * ∑ s', (twoPointMDP γ p x y).prob s u s' *
    qMax (fun q : Fin 3 × Unit => ![p * x + (1 - p) * y, x / γ, y / γ] q.1) s' = _
  simp only [qMax_unique, Fin.sum_univ_three]
  fin_cases s <;> simp [twoPointMDP] <;> field_simp <;> ring

/-- **For $0 < \gamma < 1$ and $g$ with $g(h(x)) = x$ for every $x$, $h \circ Q^*$ is a fixed point
of the transformed Bellman operator for every process with stochastic transitions exactly when $h$
is affine.** Let $0 < \gamma < 1$, and let $h, g : \mathbb{R} \to \mathbb{R}$ with $g(h(x)) = x$ for
every real $x$. For a Markov decision process with finitely many states and actions, at least one
action, rewards $r(s, a)$ and transition probabilities $P(s' \mid s, a)$ that are nonnegative and
sum to $1$ over $s'$, let $Q^*$ be the optimal action values for the discount $\gamma$, let
$T_{h,g}$ be the transformed Bellman operator, $(T_{h,g} Q)(s, a) = \sum_{s'} P(s' \mid s, a)\,
h(r(s, a) + \gamma \max_{a'} g(Q(s', a')))$, and write $h \circ Q^*$ for $(s, a) \mapsto h(Q^*(s,
a))$. The following are equivalent:

1. $h$ is affine: $h(x) = c x + d$ for real numbers $c$ and $d$;
2. $h \circ Q^*$ is a fixed point of $T_{h,g}$ for every such Markov decision process;
3. $h \circ Q^*$ is a fixed point of $T_{h,g}$ for every such Markov decision process with three
   states and one action.

Source: derived here. -/
theorem tfae_affine_transformedQBellman_comp_optimalQ {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {h g : ℝ → ℝ} (hgh : Function.LeftInverse g h) :
    List.TFAE
      [∃ c d, ∀ x, h x = c * x + d,
        ∀ (S A : Type) [Fintype S] [Fintype A] [Nonempty A] (M : MDP S A ℝ) (hM : M.Stochastic),
          transformedQBellman M γ h g (h ∘ optimalQ M γ hM hγ0.le hγ1) =
            h ∘ optimalQ M γ hM hγ0.le hγ1,
        ∀ (M : MDP (Fin 3) Unit ℝ) (hM : M.Stochastic),
          transformedQBellman M γ h g (h ∘ optimalQ M γ hM hγ0.le hγ1) =
            h ∘ optimalQ M γ hM hγ0.le hγ1] := by
  tfae_have 1 → 2 := fun ⟨c, d, hcd⟩ S A _ _ _ M hM =>
    transformedQBellman_comp_optimalQ_of_affine hM hγ0.le hγ1 hgh hcd
  tfae_have 2 → 3 := fun H => H (Fin 3) Unit
  tfae_have 3 → 1 := fun H => by
    have hgh' : ∀ x, g (h x) = x := hgh
    -- `h` preserves convex combinations
    have hconv : ∀ p x y, 0 ≤ p → p ≤ 1 → h (p * x + (1 - p) * y) = p * h x + (1 - p) * h y := by
      intro p x y hp0 hp1
      have e := congrFun (H _ (twoPointMDP_stochastic γ hp0 hp1 x y)) (0, ())
      rw [optimalQ_twoPointMDP hγ0 hγ1 hp0 hp1 x y] at e
      change ∑ s', (twoPointMDP γ p x y).prob 0 () s' * h ((twoPointMDP γ p x y).reward 0 () +
        γ * qMax (g ∘ (h ∘ fun q => ![p * x + (1 - p) * y, x / γ, y / γ] q.1)) s') = _ at e
      simp only [qMax_unique, Function.comp_apply, hgh', Fin.sum_univ_three, twoPointMDP] at e
      simpa [mul_div_cancel₀ _ hγ0.ne'] using e.symm
    refine ⟨h 1 - h 0, h 0, fun t => ?_⟩
    rcases lt_or_ge t 0 with ht | ht
    · -- `0` is a convex combination of `t` and `1`
      have h1 : 0 < 1 - t := by linarith
      have e := hconv (1 / (1 - t)) t 1 (by positivity) ((div_le_one h1).2 (by linarith))
      rw [show 1 / (1 - t) * t + (1 - 1 / (1 - t)) * 1 = 0 by field_simp; ring] at e
      field_simp at e
      linarith
    · rcases le_or_gt t 1 with ht1 | ht1
      · have e := hconv t 1 0 ht ht1
        rw [mul_one, mul_zero, add_zero] at e
        rw [e]
        ring
      · -- `1` is a convex combination of `t` and `0`
        have h1 : 0 < t := by linarith
        have e := hconv (1 / t) t 0 (by positivity) ((div_le_one h1).2 ht1.le)
        rw [show 1 / t * t + (1 - 1 / t) * 0 = 1 by field_simp; ring] at e
        field_simp at e
        linarith
  tfae_finish

end Cslib.Algorithms.Lean.MarkovDecision
