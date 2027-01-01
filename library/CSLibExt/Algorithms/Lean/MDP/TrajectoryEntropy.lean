/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.Fintype.Pi
public import MathlibExt.Analysis.SpecialFunctions.LogSumExp
import Mathlib.Algebra.BigOperators.Fin
import MathlibExt.Analysis.SpecialFunctions.SoftmaxLimits

/-!
# The policy with the most random trajectories

A finite-horizon decision process with finite states `S`, finite actions `A`, transition laws
`P h s a` on `S` at the times `h < H` and a start `s₀`. A policy `π h s` is a law on `A`, and the
law of the trajectories `(a₀, s₁, …, a_{H-1}, s_H)` is `trajLaw P π H 0 s₀`, defined by recursion
on the number of steps on tuples `Fin n → A × S`.

The soft values `softValue P H h s` (`V_h(s) = log ∑_a exp Q_h(s, a)` with `V_H = 0`), the soft
action values `softQ` (`Q_h(s, a)`: the entropy of `P h s a` plus the mean of `V_{h+1}`) and the
softmax policy `softPolicy P H` (`π*`) solve the problem of maximizing the entropy of the
trajectories: the entropy of the trajectories of a policy `π` is `V₀(s₀)` minus the relative entropy
of its law to that of `π*`, which is the mean sum of the one-step relative entropies. The chain rule
and the maximality of `V₀(s₀)`, attained by `π*`, are in the work of Tiapkin et al. listed below
(not read; unverified); the exact deficit and, for `H ≥ 2`, the equality case are derived here.

## Main results

* `softValue_eq_entropy_add_kl`: the chain rule for the entropy of the trajectories, the exact
  entropy deficit of every policy, and the maximality of `V₀(s₀)`, attained by `π*`.

## Implementation notes

Entropies and relative entropies are finite sums with Mathlib's `Real.negMulLog` and `Real.log`, in
nats, with `0 log 0 = 0`. The library's `InformationTheory.shannonEntropy` is stated for `PMF` and
in bits, so it is not used. The soft values use `Real.logSumExp` and `Real.softmax`, and the
maximality uses the finite Gibbs inequality `Real.sum_mul_log_div_nonneg_eq_zero_iff`.

The transitions and the policy are plain functions of the time, constrained only at the times
`h < H`; the library's `MarkovDecision` structures have stationary transitions. The identities are
proved for `n` steps from the time `h` with `h + n ≤ H`, by induction on `n`, splitting the sum over
`Fin (n + 1)` tuples by `Fin.consEquiv`. A mean of a sum along the trajectory depends only on the
one-step means of its terms (`expect_pathSum_congr`): this turns the logarithms of the laws into
one-step entropies, and the soft Bellman equation into a telescoping sum.

## References

* D. Tiapkin, D. Belomestny, D. Calandriello, É. Moulines, R. Munos, A. Naumov, P. Perrault,
  Y. Tang, M. Valko and P. Ménard, *Fast Rates for Maximum Entropy Exploration*, ICML 2023,
  arXiv:2303.08059, Section 4 (p. 6), Theorem C.1 and Remark C.2 (p. 24), Lemmas H.2 (p. 56) and H.4
  (p. 57) (not read; unverified).
* R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference
  Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023, Section 4, equation
  (4) (not read; unverified).
* M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A
  General Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024,
  Appendix A.1 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.TrajectoryEntropy

open Finset
open Real (log negMulLog logSumExp softmax log_mul log_div log_softmax softmax_pos
  sum_softmax sum_mul_log_div_nonneg_eq_zero_iff)

variable {S A : Type*}

/-- **Law of the trajectories of a policy that may depend on the time.** Let $S$ and $\mathcal A$ be
sets of states and actions and, for each time $h$, let $P_h(s' \mid s, a)$ and $\pi_h(a \mid s)$ be
real numbers, the transition probabilities and the policy. The trajectory $(a_0, s_1, \dots, a_{n -
1}, s_n)$ of $n$ steps from the state $s = s_0$ at the time $h$ has the weight $\prod_{i < n}
\pi_{h + i}(a_i \mid s_i) \, P_{h + i}(s_{i + 1} \mid s_i, a_i)$, and the empty trajectory has the
weight $1$.

Source: introduced here as notation. -/
noncomputable def trajLaw (P : ℕ → S → A → S → ℝ) (π : ℕ → S → A → ℝ) :
    (n : ℕ) → ℕ → S → (Fin n → A × S) → ℝ
  | 0, _, _, _ => 1
  | n + 1, h, s, τ =>
      π h s (τ 0).1 * P h s (τ 0).1 (τ 0).2 * trajLaw P π n (h + 1) (τ 0).2 (Fin.tail τ)

/-- **Sum of a function of the steps along a trajectory.** Let $S$ and $\mathcal A$ be sets of
states and actions and, for each time $h$, let $f_h(s, a, s')$ be real numbers. For the trajectory
$(a_0, s_1, \dots, a_{n - 1}, s_n)$ of $n$ steps from the state $s = s_0$ at the time $h$ the sum is
$\sum_{i < n} f_{h + i}(s_i, a_i, s_{i + 1})$.

Source: introduced here as notation. -/
noncomputable def pathSum (f : ℕ → S → A → S → ℝ) : (n : ℕ) → ℕ → S → (Fin n → A × S) → ℝ
  | 0, _, _, _ => 0
  | n + 1, h, s, τ => f h s (τ 0).1 (τ 0).2 + pathSum f n (h + 1) (τ 0).2 (Fin.tail τ)

/-- **Soft value with a given number of steps left.** Let $S$ and $\mathcal A$ be finite sets of
states and actions and, for each time $h$, let $P_h(s' \mid s, a)$ be real numbers, the transition
probabilities. With $\mathcal H(p) = -\sum_{s'} p(s') \log p(s')$, with $0 \log 0 = 0$, the soft
values with $n$ steps left at the time $h$, with the logarithm of an empty sum read as $0$ when
$\mathcal A$ is empty, are $V^0_h(s) = 0$ and $$V^{n + 1}_h(s) = \log \sum_a \exp \Bigl( \mathcal
H(P_h(\cdot \mid s, a)) + \sum_{s'} P_h(s' \mid s, a) V^n_{h + 1}(s') \Bigr).$$

Source: the entropy-regularized Bellman equations of D. Tiapkin, D. Belomestny, D. Calandriello, É.
Moulines, R. Munos, A. Naumov, P. Perrault, Y. Tang, M. Valko and P. Ménard, *Fast Rates for Maximum
Entropy Exploration*, ICML 2023, arXiv:2303.08059, Section 4 (p. 6) (not read; unverified), indexed
here by the number of steps left. -/
noncomputable def softValueAux [Fintype S] [Fintype A] (P : ℕ → S → A → S → ℝ) : ℕ → ℕ → S → ℝ
  | 0, _, _ => 0
  | n + 1, h, s => logSumExp fun a =>
      (∑ s', negMulLog (P h s a s')) + ∑ s', P h s a s' * softValueAux P n (h + 1) s'

/-- **Soft value for the entropy of the trajectories.** Let $S$ and $\mathcal A$ be finite sets of
states and actions and, for each time $h$, let $P_h(s' \mid s, a)$ be real numbers, the transition
probabilities, and let $H$ be a natural number, the horizon. With the logarithm of an empty sum read
as $0$ when $\mathcal A$ is empty, the soft values satisfy $V_h(s) = 0$ for $h \ge H$ and, for $h <
H$, $$V_h(s) = \log \sum_a \exp \Bigl( \mathcal H(P_h(\cdot \mid s, a)) + \sum_{s'} P_h(s' \mid s,
a) V_{h + 1}(s') \Bigr),$$ where $\mathcal H(p) = -\sum_{s'} p(s') \log p(s')$, with $0 \log 0 = 0$.

Source: D. Tiapkin, D. Belomestny, D. Calandriello, É. Moulines, R. Munos, A. Naumov, P. Perrault,
Y. Tang, M. Valko and P. Ménard, *Fast Rates for Maximum Entropy Exploration*, ICML 2023,
arXiv:2303.08059, Section 4 (p. 6) (not read; unverified). -/
noncomputable def softValue [Fintype S] [Fintype A] (P : ℕ → S → A → S → ℝ) (H h : ℕ) (s : S) : ℝ :=
  softValueAux P (H - h) h s

/-- **Soft action value for the entropy of the trajectories.** Let $S$ and $\mathcal A$ be finite
sets of states and actions and, for each time $h$, let $P_h(s' \mid s, a)$ be real numbers, the
transition probabilities, and let $H$ be a natural number, the horizon. The soft action value at the
time $h$ is $Q_h(s, a) = \mathcal H(P_h(\cdot \mid s, a)) + \sum_{s'} P_h(s' \mid s, a) V_{h +
1}(s')$, where $\mathcal H(p) = -\sum_{s'} p(s') \log p(s')$, with $0 \log 0 = 0$, and $V$ is the
soft value, with the logarithm of an empty sum read as $0$ when $\mathcal A$ is empty: $V_h = 0$ for
$h \ge H$ and $V_h(s) = \log \sum_a e^{Q_h(s, a)}$ for $h < H$.

Source: D. Tiapkin, D. Belomestny, D. Calandriello, É. Moulines, R. Munos, A. Naumov, P. Perrault,
Y. Tang, M. Valko and P. Ménard, *Fast Rates for Maximum Entropy Exploration*, ICML 2023,
arXiv:2303.08059, Section 4 (p. 6) (not read; unverified). -/
noncomputable def softQ [Fintype S] [Fintype A] (P : ℕ → S → A → S → ℝ) (H h : ℕ) (s : S)
    (a : A) : ℝ :=
  (∑ s', negMulLog (P h s a s')) + ∑ s', P h s a s' * softValue P H (h + 1) s'

/-- **Policy with the most random trajectories.** Let $S$ and $\mathcal A$ be finite sets of states
and actions and, for each time $h$, let $P_h(s' \mid s, a)$ be real numbers, the transition
probabilities, and let $H$ be a natural number, the horizon. At the time $h$ the policy is
$\pi^*_h(a \mid s) = e^{Q_h(s, a)} / \sum_b e^{Q_h(s, b)}$, where $Q_h$ is the soft action value
$Q_h(s, a) = \mathcal H(P_h(\cdot \mid s, a)) + \sum_{s'} P_h(s' \mid s, a) V_{h + 1}(s')$, with
$\mathcal H(p) = -\sum_{s'} p(s') \log p(s')$, with $0 \log 0 = 0$ and the logarithm of an empty sum
read as $0$ when $\mathcal A$ is empty, $V_h = 0$ for $h \ge H$ and $V_h(s) = \log \sum_a e^{Q_h(s,
a)}$ for $h < H$.

Source: D. Tiapkin, D. Belomestny, D. Calandriello, É. Moulines, R. Munos, A. Naumov, P. Perrault,
Y. Tang, M. Valko and P. Ménard, *Fast Rates for Maximum Entropy Exploration*, ICML 2023,
arXiv:2303.08059, Section 4 (p. 6) (not read; unverified). -/
noncomputable def softPolicy [Fintype S] [Fintype A] (P : ℕ → S → A → S → ℝ) (H h : ℕ) (s : S) :
    A → ℝ :=
  softmax (softQ P H h s)

-- A sum over tuples of length `n + 1` splits into the first entry and the rest.
private theorem sum_cons {X : Type*} [Fintype X] {n : ℕ} (F : (Fin (n + 1) → X) → ℝ) :
    ∑ τ, F τ = ∑ x, ∑ τ' : Fin n → X, F (Fin.cons x τ') := by
  rw [← (Fin.consEquiv fun _ => X).sum_comp, Fintype.sum_prod_type]
  rfl

-- The law of a trajectory is the probability of its first step times that of the rest.
private theorem trajLaw_cons (P : ℕ → S → A → S → ℝ) (π : ℕ → S → A → ℝ) (n h : ℕ) (s : S)
    (a : A) (s' : S) (τ : Fin n → A × S) :
    trajLaw P π (n + 1) h s (Fin.cons (a, s') τ) =
      π h s a * P h s a s' * trajLaw P π n (h + 1) s' τ := by
  simp [trajLaw]

-- A sum along a trajectory is the term of its first step plus the sum along the rest.
private theorem pathSum_cons (f : ℕ → S → A → S → ℝ) (n h : ℕ) (s : S) (a : A) (s' : S)
    (τ : Fin n → A × S) :
    pathSum f (n + 1) h s (Fin.cons (a, s') τ) = f h s a s' + pathSum f n (h + 1) s' τ := by
  simp [pathSum]

-- A mean over trajectories of `n + 1` steps, split by the first action and state.
private theorem sum_trajLaw_succ_mul [Fintype S] [Fintype A] (P : ℕ → S → A → S → ℝ)
    (π : ℕ → S → A → ℝ) (n h : ℕ) (s : S) (F : (Fin (n + 1) → A × S) → ℝ) :
    ∑ τ, trajLaw P π (n + 1) h s τ * F τ =
      ∑ a, π h s a * ∑ s', P h s a s' *
        ∑ τ', trajLaw P π n (h + 1) s' τ' * F (Fin.cons (a, s') τ') := by
  rw [sum_cons, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun s' _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun τ' _ => ?_
  rw [trajLaw_cons]
  ring

section Laws

variable {P : ℕ → S → A → S → ℝ} {π : ℕ → S → A → ℝ} {H : ℕ}

-- The law of the trajectories is nonnegative.
private theorem trajLaw_nonneg (hP0 : ∀ h < H, ∀ s a s', 0 ≤ P h s a s')
    (hπ0 : ∀ h < H, ∀ s a, 0 ≤ π h s a) :
    ∀ (n h : ℕ), h + n ≤ H → ∀ (s : S) (τ : Fin n → A × S), 0 ≤ trajLaw P π n h s τ := by
  intro n
  induction n with
  | zero => intro h _ s τ; simp [trajLaw]
  | succ n ih =>
    intro h hn s τ
    simp only [trajLaw]
    exact mul_nonneg (mul_nonneg (hπ0 h (by omega) _ _) (hP0 h (by omega) _ _ _))
      (ih (h + 1) (by omega) _ _)

variable [Fintype S] [Fintype A]


-- The law of the trajectories has total mass one.
private theorem sum_trajLaw (hP1 : ∀ h < H, ∀ s a, ∑ s', P h s a s' = 1)
    (hπ1 : ∀ h < H, ∀ s, ∑ a, π h s a = 1) :
    ∀ (n h : ℕ), h + n ≤ H → ∀ s : S, ∑ τ, trajLaw P π n h s τ = 1 := by
  intro n
  induction n with
  | zero => intro h _ s; simp [trajLaw]
  | succ n ih =>
    intro h hn s
    have e := sum_trajLaw_succ_mul P π n h s fun _ => 1
    simp only [mul_one] at e
    simp only [e, ih (h + 1) (by omega), mul_one, hP1 h (by omega), hπ1 h (by omega)]

variable (hP1 : ∀ h < H, ∀ s a, ∑ s', P h s a s' = 1) (hπ1 : ∀ h < H, ∀ s, ∑ a, π h s a = 1)
include hP1 hπ1

-- The mean of a sum along a trajectory of `n + 1` steps, split by the first step.
private theorem expect_pathSum_succ (f : ℕ → S → A → S → ℝ) {n h : ℕ} (hn : h + (n + 1) ≤ H)
    (s : S) :
    ∑ τ, trajLaw P π (n + 1) h s τ * pathSum f (n + 1) h s τ =
      ∑ a, π h s a * ∑ s', P h s a s' *
        (f h s a s' + ∑ τ', trajLaw P π n (h + 1) s' τ' * pathSum f n (h + 1) s' τ') := by
  rw [sum_trajLaw_succ_mul]
  refine sum_congr rfl fun a _ => ?_
  congr 1
  refine sum_congr rfl fun s' _ => ?_
  simp only [pathSum_cons, mul_add, sum_add_distrib, ← sum_mul,
    sum_trajLaw hP1 hπ1 n (h + 1) (by omega) s', one_mul]

-- The mean of a sum along the trajectory depends only on the one-step means of its terms.
private theorem expect_pathSum_congr (f g : ℕ → S → A → S → ℝ)
    (hfg : ∀ h < H, ∀ s, ∑ a, π h s a * ∑ s', P h s a s' * f h s a s' =
      ∑ a, π h s a * ∑ s', P h s a s' * g h s a s') :
    ∀ (n h : ℕ), h + n ≤ H → ∀ s : S,
      ∑ τ, trajLaw P π n h s τ * pathSum f n h s τ =
        ∑ τ, trajLaw P π n h s τ * pathSum g n h s τ := by
  intro n
  induction n with
  | zero => intro h _ s; simp [pathSum]
  | succ n ih =>
    intro h hn s
    rw [expect_pathSum_succ hP1 hπ1 f hn, expect_pathSum_succ hP1 hπ1 g hn]
    simp only [mul_add, sum_add_distrib, ih (h + 1) (by omega), hfg h (by omega) s]

end Laws

-- A sum along a trajectory is additive in the summed function: differences.
private theorem pathSum_sub (f g : ℕ → S → A → S → ℝ) :
    ∀ (n h : ℕ) (s : S) (τ : Fin n → A × S),
      pathSum (fun h s a s' => f h s a s' - g h s a s') n h s τ =
        pathSum f n h s τ - pathSum g n h s τ := by
  intro n
  induction n with
  | zero => intro h s τ; simp [pathSum]
  | succ n ih => intro h s τ; simp only [pathSum, ih]; ring

-- A sum along a trajectory is additive in the summed function: negation.
private theorem pathSum_neg (f : ℕ → S → A → S → ℝ) :
    ∀ (n h : ℕ) (s : S) (τ : Fin n → A × S),
      pathSum (fun h s a s' => -f h s a s') n h s τ = -pathSum f n h s τ := by
  intro n
  induction n with
  | zero => intro h s τ; simp [pathSum]
  | succ n ih => intro h s τ; simp only [pathSum, ih]; ring

-- The sum of `g_h(s_h) - g_{h+1}(s_{h+1})` along a trajectory telescopes when `g` vanishes at
-- the end.
private theorem pathSum_telescope (g : ℕ → S → ℝ) :
    ∀ (n h : ℕ), (∀ s, g (h + n) s = 0) → ∀ (s : S) (τ : Fin n → A × S),
      pathSum (fun h s _ s' => g h s - g (h + 1) s') n h s τ = g h s := by
  intro n
  induction n with
  | zero => intro h hg s τ; simpa [pathSum] using (hg s).symm
  | succ n ih =>
    intro h hg s τ
    simp only [pathSum]
    rw [ih (h + 1) (fun s' => by rw [show h + 1 + n = h + (n + 1) by omega]; exact hg s')]
    ring

-- Along a trajectory of positive probability under `π`, the law of a policy `ρ` that charges
-- every action charged by `π` is positive, and its logarithm is a sum along the trajectory.
private theorem log_trajLaw (P : ℕ → S → A → S → ℝ) (π ρ : ℕ → S → A → ℝ)
    (hρ : ∀ h s a, π h s a ≠ 0 → ρ h s a ≠ 0) :
    ∀ (n h : ℕ) (s : S) (τ : Fin n → A × S), trajLaw P π n h s τ ≠ 0 →
      trajLaw P ρ n h s τ ≠ 0 ∧ log (trajLaw P ρ n h s τ) =
        pathSum (fun h s a s' => log (ρ h s a) + log (P h s a s')) n h s τ := by
  intro n
  induction n with
  | zero => intro h s τ _; simp [trajLaw, pathSum]
  | succ n ih =>
    intro h s τ hτ
    simp only [trajLaw] at hτ ⊢
    simp only [pathSum]
    obtain ⟨h12, h3⟩ := mul_ne_zero_iff.1 hτ
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h12
    obtain ⟨ih1, ih2⟩ := ih (h + 1) (τ 0).2 (Fin.tail τ) h3
    have h1' := hρ _ _ _ h1
    refine ⟨mul_ne_zero (mul_ne_zero h1' h2) ih1, ?_⟩
    rw [log_mul (mul_ne_zero h1' h2) ih1, log_mul h1' h2, ih2]

-- The soft value vanishes at the horizon.
private theorem softValue_self [Fintype S] [Fintype A] (P : ℕ → S → A → S → ℝ) (H : ℕ) (s : S) :
    softValue P H H s = 0 := by
  simp [softValue, softValueAux]

-- The soft Bellman equation `V_h(s) = log ∑_a exp Q_h(s, a)` before the horizon.
private theorem softValue_eq [Fintype S] [Fintype A] {P : ℕ → S → A → S → ℝ} {H h : ℕ} (hh : h < H)
    (s : S) :
    softValue P H h s = logSumExp (softQ P H h s) := by
  obtain ⟨m, hm⟩ : ∃ m, H - h = m + 1 := ⟨H - h - 1, by omega⟩
  rw [softValue, hm, softValueAux]
  congr 1
  funext a
  rw [softQ]
  congr 2
  funext s'
  rw [softValue, show H - (h + 1) = m by omega]

-- For a probability vector `p`, `∑ p (-(c + log p)) = -c + H(p)`.
private theorem sum_mul_neg_log_add {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp : ∑ i, p i = 1)
    (c : ℝ) : ∑ i, p i * -(c + log (p i)) = -c + ∑ i, negMulLog (p i) := by
  have e : ∀ i, p i * -(c + log (p i)) = -(p i * c) + negMulLog (p i) := fun i => by
    rw [negMulLog]
    ring
  simp only [e, sum_add_distrib, sum_neg_distrib, ← sum_mul, hp, one_mul]

-- The three statements of the theorem below, without the entropy of the trajectories of `π*`.
private theorem softValue_eq_entropy_add_kl_aux [Fintype S] [Fintype A] [Nonempty A]
    {P : ℕ → S → A → S → ℝ} {H : ℕ}
    (hP0 : ∀ h < H, ∀ s a s', 0 ≤ P h s a s') (hP1 : ∀ h < H, ∀ s a, ∑ s', P h s a s' = 1)
    {π : ℕ → S → A → ℝ} (hπ0 : ∀ h < H, ∀ s a, 0 ≤ π h s a)
    (hπ1 : ∀ h < H, ∀ s, ∑ a, π h s a = 1) (s₀ : S) :
    let L := trajLaw P π H 0 s₀
    let L' := trajLaw P (softPolicy P H) H 0 s₀
    (∑ τ, negMulLog (L τ) = ∑ τ, L τ * pathSum (fun h s a _ =>
        (∑ b, negMulLog (π h s b)) + ∑ s', negMulLog (P h s a s')) H 0 s₀ τ) ∧
    (softValue P H 0 s₀ = ∑ τ, negMulLog (L τ) + ∑ τ, L τ * log (L τ / L' τ) ∧
      ∑ τ, L τ * log (L τ / L' τ) = ∑ τ, L τ * pathSum (fun h s _ _ =>
        ∑ b, π h s b * log (π h s b / softPolicy P H h s b)) H 0 s₀ τ) ∧
    (∑ τ, negMulLog (L τ) ≤ softValue P H 0 s₀ ∧
      (∑ τ, negMulLog (L τ) = softValue P H 0 s₀ ↔ L = L')) := by
  intro L L'
  have hLd : L = trajLaw P π H 0 s₀ := rfl
  have hL'd : L' = trajLaw P (softPolicy P H) H 0 s₀ := rfl
  clear_value L L'
  have hσ0 : ∀ h s a, 0 < softPolicy P H h s a := fun h s a => softmax_pos _ a
  have hσ1 : ∀ h < H, ∀ s, ∑ a, softPolicy P H h s a = 1 := fun h _ s => sum_softmax _
  have tower : ∀ f g : ℕ → S → A → S → ℝ, (∀ h < H, ∀ s,
      ∑ a, π h s a * ∑ s', P h s a s' * f h s a s' =
        ∑ a, π h s a * ∑ s', P h s a s' * g h s a s') →
      ∑ τ, L τ * pathSum f H 0 s₀ τ = ∑ τ, L τ * pathSum g H 0 s₀ τ := by
    subst hLd
    exact fun f g hfg => expect_pathSum_congr hP1 hπ1 f g hfg H 0 (by omega) s₀
  have hsupp : ∀ τ, L τ ≠ 0 →
      log (L τ) = pathSum (fun h s a s' => log (π h s a) + log (P h s a s')) H 0 s₀ τ := by
    subst hLd
    exact fun τ hτ => (log_trajLaw P π π (fun _ _ _ h => h) H 0 s₀ τ hτ).2
  have hsupp' : ∀ τ, L τ ≠ 0 → L' τ ≠ 0 ∧ log (L' τ) =
      pathSum (fun h s a s' => log (softPolicy P H h s a) + log (P h s a s')) H 0 s₀ τ := by
    subst hLd hL'd
    exact log_trajLaw P π (softPolicy P H) (fun h s a _ => (hσ0 h s a).ne') H 0 s₀
  have hL0 : ∀ τ, 0 ≤ L τ := hLd ▸ trajLaw_nonneg hP0 hπ0 H 0 (by omega) s₀
  have hL'0 : ∀ τ, 0 ≤ L' τ :=
    hL'd ▸ trajLaw_nonneg hP0 (fun h _ s a => (hσ0 h s a).le) H 0 (by omega) s₀
  have hL1 : ∑ τ, L τ = 1 := hLd ▸ sum_trajLaw hP1 hπ1 H 0 (by omega) s₀
  have hL'1 : ∑ τ, L' τ = 1 := hL'd ▸ sum_trajLaw hP1 hσ1 H 0 (by omega) s₀
  clear hLd hL'd
  -- statement 1
  have item1 : ∑ τ, negMulLog (L τ) = ∑ τ, L τ * pathSum (fun h s a _ =>
      (∑ b, negMulLog (π h s b)) + ∑ s', negMulLog (P h s a s')) H 0 s₀ τ := by
    rw [← tower (fun h s a s' => -(log (π h s a) + log (P h s a s'))) _ (fun h hh s => ?_)]
    · refine sum_congr rfl fun τ _ => ?_
      by_cases hτ : L τ = 0
      · simp [hτ]
      · rw [pathSum_neg, ← hsupp τ hτ, Real.negMulLog]
        ring
    · have e2 : ∀ a, π h s a * (-log (π h s a) + ∑ s', negMulLog (P h s a s')) =
          negMulLog (π h s a) + π h s a * ∑ s', negMulLog (P h s a s') := fun a => by
        rw [Real.negMulLog]
        ring
      simp only [sum_mul_neg_log_add (hP1 h hh s _), e2, mul_add, sum_add_distrib, ← sum_mul,
        hP1 h hh s, hπ1 h hh s, one_mul]
  -- the cross entropy of the law of `π` to that of `π*` is `V₀(s₀)`
  have hcross : ∑ τ, negMulLog (L τ) + ∑ τ, L τ * log (L τ / L' τ) = softValue P H 0 s₀ := by
    rw [← sum_add_distrib]
    rw [show ∑ τ, (negMulLog (L τ) + L τ * log (L τ / L' τ)) =
        ∑ τ, L τ * pathSum (fun h s a s' => -(log (softPolicy P H h s a) + log (P h s a s')))
          H 0 s₀ τ from sum_congr rfl fun τ _ => ?_]
    · rw [tower _ (fun h s _ s' => softValue P H h s - softValue P H (h + 1) s')
        (fun h hh s => sum_congr rfl fun a _ => ?_)]
      · simp only [pathSum_telescope (softValue P H) H 0 (fun s => by
          rw [zero_add, softValue_self]), ← sum_mul, hL1, one_mul]
      · congr 1
        rw [sum_mul_neg_log_add (hP1 h hh s a), softPolicy, log_softmax, ← softValue_eq hh,
          softQ]
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, hP1 h hh s a, one_mul]
        ring
    · by_cases hτ : L τ = 0
      · simp [hτ]
      · obtain ⟨hτ', hlog'⟩ := hsupp' τ hτ
        rw [log_div hτ hτ', pathSum_neg, ← hlog', Real.negMulLog]
        ring
  -- statement 2, the relative entropy as a mean sum of one-step relative entropies
  have hkl : ∑ τ, L τ * log (L τ / L' τ) = ∑ τ, L τ * pathSum (fun h s _ _ =>
      ∑ b, π h s b * log (π h s b / softPolicy P H h s b)) H 0 s₀ τ := by
    rw [← tower (fun h s a _ => log (π h s a) - log (softPolicy P H h s a)) _
      (fun h hh s => ?_)]
    · refine sum_congr rfl fun τ _ => ?_
      by_cases hτ : L τ = 0
      · simp [hτ]
      · obtain ⟨hτ', hlog'⟩ := hsupp' τ hτ
        rw [log_div hτ hτ', hsupp τ hτ, hlog', ← pathSum_sub]
        congr 2
        funext h s a s'
        ring
    · simp only [← sum_mul, hP1 h hh s, one_mul, hπ1 h hh s]
      refine sum_congr rfl fun a _ => ?_
      by_cases ha : π h s a = 0
      · simp [ha]
      · rw [log_div ha (hσ0 h s a).ne']
  refine ⟨item1, ⟨hcross.symm, hkl⟩, ?_⟩
  -- statement 3, by the finite Gibbs inequality
  obtain ⟨hpos, hzero⟩ := sum_mul_log_div_nonneg_eq_zero_iff L L' hL0 hL'0
    (fun τ hτ' => by_contra fun hτ => (hsupp' τ hτ).1 hτ') (by rw [hL1, hL'1])
  refine ⟨by linarith, ?_⟩
  rw [funext_iff, ← hzero]
  constructor <;> intro h <;> linarith

/-- **The policy with the most random trajectories.** Let $S$ be a finite set of states,
$\mathcal A$ a nonempty finite set of actions, $H$ a natural number (the horizon) and
$s_0 \in S$. For each time $h < H$, state $s$ and action $a$, let $P_h(\cdot \mid s, a)$ be a
probability vector on $S$ (the transition law), and let $\pi$ be a policy: for each $h < H$ and
$s$, $\pi_h(\cdot \mid s)$ is a probability vector on $\mathcal A$. A trajectory is a sequence
$\tau = (a_0, s_1, a_1, s_2, \dots, a_{H-1}, s_H)$ of actions and states, with law
$$\mathbf P^\pi(\tau) = \prod_{h < H} \pi_h(a_h \mid s_h)\, P_h(s_{h+1} \mid s_h, a_h).$$
Write $\mathcal H(p) = -\sum_x p(x) \log p(x)$ for the entropy of a probability vector,
$\mathrm{KL}(p \,\|\, q) = \sum_x p(x) \log (p(x) / q(x))$ for the relative entropy, with the
natural logarithm and $0 \log 0 = 0$, and $E^\pi$ for the mean under $\mathbf P^\pi$. Define
backward $V_H = 0$ and, for $h < H$,
$$Q_h(s, a) = \mathcal H(P_h(\cdot \mid s, a)) + \sum_{s'} P_h(s' \mid s, a)\, V_{h+1}(s'), \qquad
V_h(s) = \log \sum_a e^{Q_h(s, a)},$$
and the policy $\pi^*_h(a \mid s) = e^{Q_h(s, a) - V_h(s)}$. Since $\pi^*$ gives every action a
positive probability, $\mathbf P^{\pi^*}(\tau) > 0$ whenever $\mathbf P^\pi(\tau) > 0$, so the
finite sum $\mathrm{KL}(\mathbf P^\pi \,\|\, \mathbf P^{\pi^*})$ is the relative entropy. Then:

1. (chain rule) $\mathcal H(\mathbf P^\pi) = E^\pi \sum_{h < H} [\mathcal H(\pi_h(\cdot \mid s_h)) +
   \mathcal H(P_h(\cdot \mid s_h, a_h))]$;
2. (exact deficit) $V_0(s_0) = \mathcal H(\mathbf P^\pi) +
   \mathrm{KL}(\mathbf P^\pi \,\|\, \mathbf P^{\pi^*})$, and
   $\mathrm{KL}(\mathbf P^\pi \,\|\, \mathbf P^{\pi^*}) =
   E^\pi \sum_{h < H} \mathrm{KL}(\pi_h(\cdot \mid s_h) \,\|\, \pi^*_h(\cdot \mid s_h))$;
3. (maximality) $\mathcal H(\mathbf P^\pi) \le V_0(s_0)$, with equality if and only if
   $\mathbf P^\pi = \mathbf P^{\pi^*}$, and $\mathcal H(\mathbf P^{\pi^*}) = V_0(s_0)$: the largest
   entropy of the trajectories of a policy is $V_0(s_0)$, and $\pi^*$ attains it.

Source: item 1 is D. Tiapkin, D. Belomestny, D. Calandriello, É. Moulines, R. Munos, A. Naumov, P.
Perrault, Y. Tang, M. Valko and P. Ménard, *Fast Rates for Maximum Entropy Exploration*, ICML 2023,
arXiv:2303.08059, Lemma H.2 (p. 56) (not read; unverified). The equations for $V$ and $Q$, the
policy $\pi^*$ and the maximality in item 3, that the largest entropy of the trajectories of a
policy is $V_0(s_0)$ and that $\pi^*$ attains it, are Section 4, paragraph on entropy-regularized
Bellman equations (p. 6), with Theorem C.1 and Remark C.2 (p. 24) of that work (not read;
unverified). For $H = 1$, the maximality and its equality case in item 3 also follow, through item
1, from the result on the optimal policy of KL-regularized rewards, with the reward $\mathcal
H(P_0(\cdot \mid s_0, a))$, the coefficient $1$ and the uniform reference policy (not formalized):
R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference
Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023, Section 4, equation
(4), with its derivation in Appendix A.1 of the supplementary material (not read; unverified); M.
Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A General
Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024, Appendix A.1 (not
read; unverified). Derived here: item 2, the exact deficit of every policy, and the equality case of
item 3 for $H \ge 2$. -/
theorem softValue_eq_entropy_add_kl [Fintype S] [Fintype A] [Nonempty A]
    {P : ℕ → S → A → S → ℝ} {H : ℕ}
    (hP0 : ∀ h < H, ∀ s a s', 0 ≤ P h s a s') (hP1 : ∀ h < H, ∀ s a, ∑ s', P h s a s' = 1)
    {π : ℕ → S → A → ℝ} (hπ0 : ∀ h < H, ∀ s a, 0 ≤ π h s a)
    (hπ1 : ∀ h < H, ∀ s, ∑ a, π h s a = 1) (s₀ : S) :
    let L := trajLaw P π H 0 s₀
    let L' := trajLaw P (softPolicy P H) H 0 s₀
    (∑ τ, negMulLog (L τ) = ∑ τ, L τ * pathSum (fun h s a _ =>
        (∑ b, negMulLog (π h s b)) + ∑ s', negMulLog (P h s a s')) H 0 s₀ τ) ∧
    (softValue P H 0 s₀ = ∑ τ, negMulLog (L τ) + ∑ τ, L τ * log (L τ / L' τ) ∧
      ∑ τ, L τ * log (L τ / L' τ) = ∑ τ, L τ * pathSum (fun h s _ _ =>
        ∑ b, π h s b * log (π h s b / softPolicy P H h s b)) H 0 s₀ τ) ∧
    (∑ τ, negMulLog (L τ) ≤ softValue P H 0 s₀ ∧
      (∑ τ, negMulLog (L τ) = softValue P H 0 s₀ ↔ L = L') ∧
      ∑ τ, negMulLog (L' τ) = softValue P H 0 s₀) := by
  obtain ⟨h1, h2, h3, h4⟩ := softValue_eq_entropy_add_kl_aux hP0 hP1 hπ0 hπ1 s₀
  obtain ⟨-, -, -, h4'⟩ := softValue_eq_entropy_add_kl_aux (π := softPolicy P H) hP0 hP1
    (fun h _ s a => (softmax_pos _ a).le) (fun h _ s => sum_softmax _) s₀
  exact ⟨h1, h2, h3, h4, h4'.2 rfl⟩

end Cslib.Algorithms.Lean.MarkovDecision.TrajectoryEntropy
