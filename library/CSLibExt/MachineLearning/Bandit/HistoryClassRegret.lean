/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.Exp3Regret
import CSLibExt.MachineLearning.Hedge
import MathlibExt.Probability.EXP3

/-!
# One bandit algorithm for each class of histories

A bandit algorithm is often compared with the best single arm. When the losses react to what was
played, or depend on a context, the best arm depends on the situation. Here the situation is a
class of the history of arms played so far, among $C$ classes, and the learner competes with every
rule from classes to arms. The learner runs one copy of exponential weights with
importance-weighted loss estimates for each class, all with the same rate $\eta$; the copy of the
class of the present history chooses the arm.

* `classEst`: the estimated losses $\hat S_t(h)(\kappa, j)$ of each arm $j$ in each class
  $\kappa$, summed over the earlier rounds of the observed history $h$ whose class is $\kappa$.
* `classProb`: the probability $p_t(h)(j)$ with which the learner plays arm $j$ after the observed
  history $h$: exponential weights of the estimates of the class of $h$.
* `played`: the observed history, the arms played and their losses, against an opponent whose
  losses $\ell_t(b, \cdot)$ depend on the round $t$ and on the arms $b$ played before.
* `playWeight`: the probability of a sequence of $n$ arms, the product of the probabilities of its
  arms.
* `historyClass_regret_le`: for $k \ge 1$, losses in $[0, 1]$ and $\eta > 0$, these probabilities
  form a probability law on the arm sequences, and for every rule $g$ from classes to arms the mean
  loss of the learner exceeds the mean loss of $g$, evaluated in each round at the learner's own
  history, by at most $C \log k / \eta + (\eta / 2)\,\mathbb{E} \sum_t \sum_i \ell_t(h_t, i)^2$, the
  mean of the sums of squared losses of all arms along the run, and so by at most $C \log k / \eta +
  \eta k n / 2$.
* `historyClass_regret_tuned`: for losses in $[0, 1]$ and $\eta = \sqrt{2 C \log k / (k n)}$,
  this difference is at most $\sqrt{2 C k n \log k}$ for every $n$ and every $k \ge 1$.
* `context_regret_le`: when the class of round $t$ is a context $x_t$ among $S$ values fixed in
  advance and the losses in $[0, 1]$ depend only on the round and the arm, the mean loss of the
  learner with the rate $\eta = \sqrt{2 S \log k / (k n)}$ exceeds the loss of every rule from
  contexts to arms by at most $\sqrt{2 S k n \log k}$, for every $n$ and every $k \ge 1$.

**Reading.** Take two arms, the class of a history its last arm (with a class of its own for the
empty history, so $C = 3$), and an opponent that gives loss $1$ to the arm played in the previous
round and $0$ to the other one. Over $n = 2$ rounds the learner, which has seen no round of the
class of its second history, plays uniformly in both rounds and has mean loss $1/2$; the rule that
plays the other arm than the last one has loss $0$. With contexts that alternate between two
values and the loss $1$ for the arm that differs from the context, every fixed arm has loss $1/2$
per round while the rule that plays the context has loss $0$.

The comparison is with the losses of the rule at the learner's own histories; nothing is claimed
about the losses of a run in which the rule is played.

## References

* O.-A. Maillard and R. Munos, *Adaptive bandits: towards the best history-dependent strategy*,
  Proceedings of the 14th International Conference on Artificial Intelligence and Statistics,
  PMLR 15 (2011).
* P. Auer, N. Cesa-Bianchi, Y. Freund and R. E. Schapire, *The nonstochastic multiarmed bandit
  problem*, SIAM Journal on Computing 32 (2002).
* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020),
  Theorem 11.2.
* S. Bubeck and N. Cesa-Bianchi, *Regret analysis of stochastic and nonstochastic
  multi-armed bandit problems*, Foundations and Trends in Machine Learning 5(1) (2012), Section 4.1.
-/

@[expose] public section

open Finset
open Cslib.MachineLearning.Bandit.Adversarial (exp3HedgeProb exp3HedgeProb_pos sum_exp3HedgeProb)
open Cslib.MachineLearning.Hedge MathlibExt.Probability.EXP3

namespace Cslib.MachineLearning.Bandit.HistoryClasses

variable {k C : ℕ}

/-- **Estimated losses of one exponential-weights learner for each class of histories.** Let
$k$ be a number of arms, $C$ a number of classes, $\eta$ a real rate, and $c$ a class map, which
gives each round $t \in \mathbb{N}$ and each sequence $b = (b_0, \dots, b_{t-1})$ of arms a class
$c_t(b) \in \{0, \dots, C - 1\}$. For an observed history $h = ((a_0, y_0), \dots, (a_{t-1},
y_{t-1}))$ of arms and losses, the estimated loss of arm $j$ in class $\kappa$ is defined by
recursion on $t$: it is $0$ for $t = 0$, and

$$\hat S_{t+1}(h)(\kappa, j) = \hat S_t(h')(\kappa, j) +
\mathbb{1}[c_t(a_0, \dots, a_{t-1}) = \kappa,\ a_t = j]\,\frac{y_t}{q(j)},\qquad
q(j) = \frac{e^{-\eta \hat S_t(h')(\kappa, j)}}{\sum_{l} e^{-\eta \hat S_t(h')(\kappa, l)}},$$

where $h'$ is $h$ without its last round $(a_t, y_t)$. So only the rounds of class $\kappa$
contribute, each by the loss of the arm played divided by the probability that the exponential
weights of class $\kappa$ gave to it.

Source: the importance-weighted estimates of Exp3, P. Auer, N. Cesa-Bianchi, Y. Freund and R. E.
Schapire, *The nonstochastic multiarmed bandit problem*, SIAM Journal on Computing 32 (2002), kept
for each class of histories as in O.-A. Maillard and R. Munos, *Adaptive bandits: towards the best
history-dependent strategy*, Proceedings of the 14th International Conference on Artificial
Intelligence and Statistics, PMLR 15 (2011); written here as a recursion on the observed history. -/
noncomputable def classEst (η : ℝ) (c : (t : ℕ) → (Fin t → Fin k) → Fin C) :
    (t : ℕ) → (Fin t → Fin k × ℝ) → Fin C → Fin k → ℝ
  | 0, _ => fun _ _ => 0
  | t + 1, h => fun κ j => classEst η c t (Fin.init h) κ j +
      if c t (fun s => (Fin.init h s).1) = κ ∧ (h (Fin.last t)).1 = j then
        (h (Fin.last t)).2 / exp3HedgeProb η (classEst η c t (Fin.init h) κ) j
      else 0

/-- **Distribution of one exponential-weights learner for each class of histories.** Let $k$
be a number of arms, $C$ a number of classes, $\eta$ a real rate, and $c$ a class map giving each
round $t$ and each sequence $b$ of $t$ arms a class $c_t(b) \in \{0, \dots, C - 1\}$. After an
observed history $h = ((a_0, y_0), \dots, (a_{t-1}, y_{t-1}))$ of arms and losses, with class
$\kappa = c_t(a_0, \dots, a_{t-1})$, the learner plays arm $j$ with probability

$$p_t(h)(j) = \frac{e^{-\eta \hat S_t(h)(\kappa, j)}}{\sum_{l} e^{-\eta \hat S_t(h)(\kappa, l)}},$$

where $\hat S_t(h)(\kappa, j)$ is the sum, over the earlier rounds $s < t$ of class $\kappa$ in
which arm $j$ was played, of the loss $y_s$ divided by the probability of $j$ in round $s$.

Source: the exponential weights of Exp3, P. Auer, N. Cesa-Bianchi, Y. Freund and R. E. Schapire,
*The nonstochastic multiarmed bandit problem*, SIAM Journal on Computing 32 (2002), run for each
class of histories as in O.-A. Maillard and R. Munos, *Adaptive bandits: towards the best
history-dependent strategy*, Proceedings of the 14th International Conference on Artificial
Intelligence and Statistics, PMLR 15 (2011); written here with the observed history as argument. -/
noncomputable def classProb (η : ℝ) (c : (t : ℕ) → (Fin t → Fin k) → Fin C) (t : ℕ)
    (h : Fin t → Fin k × ℝ) (j : Fin k) : ℝ :=
  exp3HedgeProb η (classEst η c t h (c t fun s => (h s).1)) j

/-- **Observed history against an opponent that reacts to the arms played.** Let $k$ be a
number of arms and $\ell$ an opponent, which gives each round $s \in \mathbb{N}$, each sequence
$b$ of $s$ arms played before and each arm $i$ a real loss $\ell_s(b, i)$. For a sequence
$a = (a_0, \dots, a_{t-1})$ of arms, the observed history is the sequence of pairs
$(a_s, \ell_s(a_0, \dots, a_{s-1}, a_s))$, $s < t$, of the arm played and its loss.

Source: introduced here as notation. -/
def played (L : (t : ℕ) → (Fin t → Fin k) → Fin k → ℝ) {t : ℕ} (a : Fin t → Fin k) :
    Fin t → Fin k × ℝ :=
  fun s => (a s, L s (Fin.take s s.isLt.le a) (a s))

/-- **Probability of a sequence of arms played by one exponential-weights learner for each
class of histories.** Let $k$ be a number of arms, $C$ a number of classes, $\eta$ a real rate, $c$
a class map giving each round $t$ and each sequence $b$ of $t$ arms a class
$c_t(b) \in \{0, \dots, C - 1\}$, and $\ell$ an opponent giving each round $s$, each sequence $b$ of
$s$ arms and each arm $i$ a real loss $\ell_s(b, i)$. The weight of a sequence
$a = (a_0, \dots, a_{n-1})$ of arms is

$$\prod_{t < n} p_t(h_t)(a_t),$$

where $h_t$ is the observed history $(a_s, \ell_s(a_0, \dots, a_{s-1}, a_s))_{s < t}$ and
$p_t(h)(j) = e^{-\eta \hat S}/\sum_l e^{-\eta \hat S_l}$ is the probability of arm $j$ under the
exponential weights of the estimates $\hat S$ of the class $c_t(a_0, \dots, a_{t-1})$: for each
arm, the sum over the earlier rounds of that class in which it was played of its loss divided by
its probability then.

Source: introduced here as notation. -/
noncomputable def playWeight (η : ℝ) (L : (t : ℕ) → (Fin t → Fin k) → Fin k → ℝ)
    (c : (t : ℕ) → (Fin t → Fin k) → Fin C) {n : ℕ} (a : Fin n → Fin k) : ℝ :=
  ∏ t : Fin n, classProb η c t (played L (Fin.take t t.isLt.le a)) (a t)

/-! ### Arm sequences extended by one round -/

section Helpers

variable {n : ℕ}

-- Adding an arm at the end does not change the earlier prefixes.
private theorem take_snoc_castSucc (b : Fin n → Fin k) (i : Fin k) (t : Fin n) :
    Fin.take (t.castSucc : ℕ) t.castSucc.isLt.le (Fin.snoc b i : Fin (n + 1) → Fin k) =
      Fin.take t t.isLt.le b := by
  funext s
  simp only [Fin.take_apply]
  have : (Fin.castLE t.castSucc.isLt.le s : Fin (n + 1)) = (Fin.castLE t.isLt.le s).castSucc :=
    Fin.ext rfl
  rw [this, Fin.snoc_castSucc]

-- The prefix of length `n` of `snoc b i` is `b`.
private theorem take_snoc_last (b : Fin n → Fin k) (i : Fin k) :
    Fin.take (Fin.last n : ℕ) (Fin.last n).isLt.le (Fin.snoc b i : Fin (n + 1) → Fin k) = b := by
  funext s
  simp only [Fin.take_apply]
  have : (Fin.castLE (Fin.last n).isLt.le s : Fin (n + 1)) = s.castSucc := Fin.ext rfl
  rw [this, Fin.snoc_castSucc]

variable (L : (t : ℕ) → (Fin t → Fin k) → Fin k → ℝ)

-- The observed history of `snoc b i` without its last round is that of `b`.
private theorem init_played_snoc (b : Fin n → Fin k) (i : Fin k) :
    Fin.init (played L (Fin.snoc b i : Fin (n + 1) → Fin k)) = played L b := by
  funext s
  simp only [Fin.init, played, Fin.snoc_castSucc]
  rw [take_snoc_castSucc]
  rfl

-- The last round of the observed history of `snoc b i`.
private theorem played_snoc_last (b : Fin n → Fin k) (i : Fin k) :
    played L (Fin.snoc b i : Fin (n + 1) → Fin k) (Fin.last n) = (i, L n b i) := by
  simp only [played, Fin.snoc_last]
  rw [take_snoc_last]
  rfl

end Helpers

section Learner

variable [NeZero k] (η : ℝ) (L : (t : ℕ) → (Fin t → Fin k) → Fin k → ℝ)
  (c : (t : ℕ) → (Fin t → Fin k) → Fin C)

-- The probabilities of the learner after the arms `b`.
private noncomputable def probAt {t : ℕ} (b : Fin t → Fin k) : Fin k → ℝ :=
  fun j => classProb η c t (played L b) j

private theorem probAt_pos {t : ℕ} (b : Fin t → Fin k) (j : Fin k) : 0 < probAt η L c b j :=
  exp3HedgeProb_pos η _ j

private theorem sum_probAt {t : ℕ} (b : Fin t → Fin k) : ∑ j, probAt η L c b j = 1 :=
  sum_exp3HedgeProb η _

omit [NeZero k] in
-- The probabilities after `b` are the exponential weights of the class of `b`.
private theorem probAt_eq {t : ℕ} (b : Fin t → Fin k) :
    probAt η L c b = exp3HedgeProb η (classEst η c t (played L b) (c t b)) := rfl

omit [NeZero k] in
-- The estimates after `snoc b i`.
private theorem classEst_snoc {n : ℕ} (b : Fin n → Fin k) (i : Fin k) (κ : Fin C) (j : Fin k) :
    classEst η c (n + 1) (played L (Fin.snoc b i : Fin (n + 1) → Fin k)) κ j =
      classEst η c n (played L b) κ j +
        if c n b = κ ∧ i = j then L n b i / exp3HedgeProb η (classEst η c n (played L b) κ) j
        else 0 := by
  rw [classEst, init_played_snoc, played_snoc_last]
  rfl

omit [NeZero k] in
-- The weight of `snoc b i`.
private theorem playWeight_snoc {n : ℕ} (b : Fin n → Fin k) (i : Fin k) :
    playWeight η L c (Fin.snoc b i : Fin (n + 1) → Fin k) =
      playWeight η L c b * probAt η L c b i := by
  rw [playWeight, Fin.prod_univ_castSucc]
  simp only [take_snoc_castSucc, Fin.snoc_castSucc, take_snoc_last, Fin.snoc_last]
  rfl

omit [NeZero k] in
-- Means over `n + 1` rounds through the means over `n` rounds.
private theorem sum_playWeight_succ {n : ℕ} (F : (Fin (n + 1) → Fin k) → ℝ) :
    ∑ a : Fin (n + 1) → Fin k, playWeight η L c a * F a =
      ∑ b : Fin n → Fin k, playWeight η L c b * ∑ i, probAt η L c b i * F (Fin.snoc b i) := by
  rw [← (Fin.snocEquiv fun _ => Fin k).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fin.snocEquiv_apply, playWeight_snoc]
  ring

private theorem playWeight_pos {n : ℕ} (a : Fin n → Fin k) : 0 < playWeight η L c a :=
  prod_pos fun _ _ => probAt_pos η L c _ _

private theorem sum_playWeight : ∀ n : ℕ, ∑ a : Fin n → Fin k, playWeight η L c a = 1
  | 0 => by simp [playWeight]
  | n + 1 => by
    have h := sum_playWeight_succ η L c (n := n) (fun _ => 1)
    simp only [mul_one] at h
    rw [h]
    simp only [sum_probAt, mul_one]
    exact sum_playWeight n

-- The mean of a sum over the rounds is the mean of the sum of the conditional means.
private theorem sum_playWeight_rounds (G : (t : ℕ) → (Fin t → Fin k) → Fin k → ℝ) :
    ∀ n : ℕ, ∑ a : Fin n → Fin k, playWeight η L c a *
        ∑ t : Fin n, G t (Fin.take t t.isLt.le a) (a t) =
      ∑ a : Fin n → Fin k, playWeight η L c a *
        ∑ t : Fin n, ∑ i, probAt η L c (Fin.take t t.isLt.le a) i *
          G t (Fin.take t t.isLt.le a) i
  | 0 => by simp
  | n + 1 => by
    rw [sum_playWeight_succ, sum_playWeight_succ]
    have hL : ∀ b : Fin n → Fin k, ∑ i, probAt η L c b i *
        ∑ t : Fin (n + 1), G t (Fin.take t t.isLt.le (Fin.snoc b i : Fin (n + 1) → Fin k))
          ((Fin.snoc b i : Fin (n + 1) → Fin k) t) =
        ∑ t : Fin n, G t (Fin.take t t.isLt.le b) (b t) + ∑ i, probAt η L c b i * G n b i := by
      intro b
      simp only [Fin.sum_univ_castSucc, take_snoc_castSucc, Fin.snoc_castSucc, take_snoc_last,
        Fin.snoc_last, mul_add, sum_add_distrib, ← sum_mul, sum_probAt, one_mul]
      rfl
    have hR : ∀ b : Fin n → Fin k, ∑ i, probAt η L c b i *
        ∑ t : Fin (n + 1), ∑ j, probAt η L c
          (Fin.take t t.isLt.le (Fin.snoc b i : Fin (n + 1) → Fin k)) j *
          G t (Fin.take t t.isLt.le (Fin.snoc b i : Fin (n + 1) → Fin k)) j =
        ∑ t : Fin n, ∑ j, probAt η L c (Fin.take t t.isLt.le b) j *
          G t (Fin.take t t.isLt.le b) j + ∑ j, probAt η L c b j * G n b j := by
      intro b
      simp only [Fin.sum_univ_castSucc, take_snoc_castSucc, take_snoc_last, mul_add,
        sum_add_distrib, ← sum_mul, sum_probAt, one_mul]
      rfl
    simp only [hL, hR, mul_add, sum_add_distrib]
    rw [sum_playWeight_rounds G n]

end Learner

section Path

variable [NeZero k] (η : ℝ) (L : (t : ℕ) → (Fin t → Fin k) → Fin k → ℝ)
  (c : (t : ℕ) → (Fin t → Fin k) → Fin C)

-- The estimated loss vectors of the rounds of class `κ` along the arms `a`, in order.
private noncomputable def classLosses (κ : Fin C) : {n : ℕ} → (Fin n → Fin k) → List (Fin k → ℝ)
  | 0, _ => []
  | n + 1, a => classLosses κ (Fin.init a) ++
      if c n (Fin.init a) = κ then
        [lossEst (probAt η L c (Fin.init a)) (L n (Fin.init a)) (a (Fin.last n))]
      else []

omit [NeZero k] in
private theorem classLosses_snoc (κ : Fin C) {n : ℕ} (b : Fin n → Fin k) (i : Fin k) :
    classLosses η L c κ (Fin.snoc b i : Fin (n + 1) → Fin k) = classLosses η L c κ b ++
      if c n b = κ then [lossEst (probAt η L c b) (L n b) i] else [] := by
  rw [classLosses, Fin.init_snoc, Fin.snoc_last]

omit [NeZero k] in
-- The total estimated loss of an arm in the class `κ` is the estimate of the learner.
private theorem expertLoss_classLosses (κ : Fin C) :
    ∀ {n : ℕ} (a : Fin n → Fin k) (j : Fin k),
      expertLoss j (classLosses η L c κ a) = classEst η c n (played L a) κ j
  | 0, a, j => by simp [classLosses, expertLoss, classEst]
  | n + 1, a, j => by
    obtain ⟨b, i, rfl⟩ : ∃ b i, a = (Fin.snoc b i : Fin (n + 1) → Fin k) :=
      ⟨Fin.init a, a (Fin.last n), (Fin.snoc_init_self a).symm⟩
    rw [classLosses_snoc, classEst_snoc, ← expertLoss_classLosses κ b j]
    by_cases hκ : c n b = κ
    · subst hκ
      by_cases hij : i = j
      · subst hij
        simp [expertLoss, lossEst, probAt_eq]
      · simp [expertLoss, lossEst, hij]
    · simp [expertLoss, hκ]

omit [NeZero k] in
-- The total estimated loss of an arm in the class `κ`, round by round.
private theorem expertLoss_classLosses_eq_sum (κ : Fin C) :
    ∀ {n : ℕ} (a : Fin n → Fin k) (j : Fin k),
      expertLoss j (classLosses η L c κ a) =
        ∑ t : Fin n, if c t (Fin.take t t.isLt.le a) = κ then
          lossEst (probAt η L c (Fin.take t t.isLt.le a)) (L t (Fin.take t t.isLt.le a)) (a t) j
        else 0
  | 0, a, j => by simp [classLosses, expertLoss]
  | n + 1, a, j => by
    obtain ⟨b, i, rfl⟩ : ∃ b i, a = (Fin.snoc b i : Fin (n + 1) → Fin k) :=
      ⟨Fin.init a, a (Fin.last n), (Fin.snoc_init_self a).symm⟩
    rw [classLosses_snoc, Fin.sum_univ_castSucc]
    simp only [take_snoc_castSucc, Fin.snoc_castSucc, take_snoc_last, Fin.snoc_last]
    change _ = (∑ t : Fin n, if c t (Fin.take t t.isLt.le b) = κ then
        lossEst (probAt η L c (Fin.take t t.isLt.le b)) (L t (Fin.take t t.isLt.le b)) (b t) j
      else 0) + (if c n b = κ then lossEst (probAt η L c b) (L n b) i j else 0)
    rw [← expertLoss_classLosses_eq_sum κ b j]
    by_cases hκ : c n b = κ
    · simp [expertLoss, hκ]
    · simp [expertLoss, hκ]

-- The loss of Hedge on the estimates of the class `κ` is the loss of the rounds of that class.
private theorem algLoss_classLosses (κ : Fin C) :
    ∀ {n : ℕ} (a : Fin n → Fin k),
      algLoss η (classLosses η L c κ a) (fun _ => 1) =
        ∑ t : Fin n, if c t (Fin.take t t.isLt.le a) = κ then
          L t (Fin.take t t.isLt.le a) (a t) else 0
  | 0, a => by simp [classLosses, algLoss]
  | n + 1, a => by
    obtain ⟨b, i, rfl⟩ : ∃ b i, a = (Fin.snoc b i : Fin (n + 1) → Fin k) :=
      ⟨Fin.init a, a (Fin.last n), (Fin.snoc_init_self a).symm⟩
    rw [classLosses_snoc, algLoss_append, algLoss_classLosses κ b, Fin.sum_univ_castSucc]
    simp only [take_snoc_castSucc, Fin.snoc_castSucc, take_snoc_last, Fin.snoc_last]
    change _ = (∑ t : Fin n, if c t (Fin.take t t.isLt.le b) = κ then
        L t (Fin.take t t.isLt.le b) (b t) else 0) + (if c n b = κ then L n b i else 0)
    congr 1
    by_cases hκ : c n b = κ
    · have hW : weights η (classLosses η L c κ b) (fun _ => 1) =
          fun j => Real.exp (-η * classEst η c n (played L b) κ j) := by
        funext j
        rw [weights_apply, one_mul, expertLoss_classLosses]
      subst hκ
      simp only [ite_true, algLoss, add_zero, hW, roundLoss, total]
      rw [sum_eq_single i (fun j _ hj => by simp [lossEst, Ne.symm hj]) (by simp)]
      have hp := probAt_pos η L c b i
      simp only [lossEst, ite_true]
      rw [probAt_eq] at hp ⊢
      simp only [exp3HedgeProb] at hp ⊢
      have hZ : 0 < ∑ l, Real.exp (-η * classEst η c n (played L b) (c n b) l) :=
        sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
      have hE := Real.exp_pos (-η * classEst η c n (played L b) (c n b) i)
      field_simp
    · simp [hκ, algLoss]

-- The summed second moments of Hedge on the estimates of the class `κ`.
private theorem algSq_classLosses (κ : Fin C) :
    ∀ {n : ℕ} (a : Fin n → Fin k),
      algSq η (classLosses η L c κ a) (fun _ => 1) =
        ∑ t : Fin n, if c t (Fin.take t t.isLt.le a) = κ then
          L t (Fin.take t t.isLt.le a) (a t) ^ 2 / probAt η L c (Fin.take t t.isLt.le a) (a t)
        else 0
  | 0, a => by simp [classLosses, algSq]
  | n + 1, a => by
    obtain ⟨b, i, rfl⟩ : ∃ b i, a = (Fin.snoc b i : Fin (n + 1) → Fin k) :=
      ⟨Fin.init a, a (Fin.last n), (Fin.snoc_init_self a).symm⟩
    rw [classLosses_snoc, algSq_append, algSq_classLosses κ b, Fin.sum_univ_castSucc]
    simp only [take_snoc_castSucc, Fin.snoc_castSucc, take_snoc_last, Fin.snoc_last]
    change _ = (∑ t : Fin n, if c t (Fin.take t t.isLt.le b) = κ then
        L t (Fin.take t t.isLt.le b) (b t) ^ 2 / probAt η L c (Fin.take t t.isLt.le b) (b t)
      else 0) + (if c n b = κ then L n b i ^ 2 / probAt η L c b i else 0)
    congr 1
    by_cases hκ : c n b = κ
    · have hW : weights η (classLosses η L c κ b) (fun _ => 1) =
          fun j => Real.exp (-η * classEst η c n (played L b) κ j) := by
        funext j
        rw [weights_apply, one_mul, expertLoss_classLosses]
      subst hκ
      simp only [ite_true, algSq, add_zero, hW, roundSq, total]
      rw [sum_eq_single i (fun j _ hj => by simp [lossEst, Ne.symm hj]) (by simp)]
      have hp := probAt_pos η L c b i
      simp only [lossEst, ite_true]
      rw [probAt_eq] at hp ⊢
      simp only [exp3HedgeProb] at hp ⊢
      have hZ : 0 < ∑ l, Real.exp (-η * classEst η c n (played L b) (c n b) l) :=
        sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
      have hE := Real.exp_pos (-η * classEst η c n (played L b) (c n b) i)
      field_simp
    · simp [hκ, algSq]

-- The estimates are nonnegative when the losses are.
private theorem nonneg_classLosses (κ : Fin C) :
    ∀ {n : ℕ}, (∀ t (h : Fin t → Fin k) i, t < n → 0 ≤ L t h i) → ∀ a : Fin n → Fin k,
      Hedge.Nonneg (classLosses η L c κ a)
  | 0, _, a => by simp [classLosses, Hedge.Nonneg]
  | n + 1, hL, a => by
    obtain ⟨b, i, rfl⟩ : ∃ b i, a = (Fin.snoc b i : Fin (n + 1) → Fin k) :=
      ⟨Fin.init a, a (Fin.last n), (Fin.snoc_init_self a).symm⟩
    intro ℓ hℓ j
    rw [classLosses_snoc, List.mem_append] at hℓ
    rcases hℓ with hℓ | hℓ
    · exact nonneg_classLosses κ (fun t h i ht => hL t h i (by omega)) b ℓ hℓ j
    · split_ifs at hℓ with hκ
      · rw [List.mem_singleton] at hℓ
        subst hℓ
        unfold lossEst
        split_ifs
        · exact div_nonneg (hL n b j (by omega)) (probAt_pos η L c b j).le
        · exact le_rfl
      · simp at hℓ

-- Along every run, the loss is at most the estimated loss of the rule, plus the second moments
-- and `C log k / η`.
private theorem path_bound {η : ℝ} (hη : 0 < η) {n : ℕ}
    (hL : ∀ t (h : Fin t → Fin k) i, t < n → 0 ≤ L t h i) (g : Fin C → Fin k)
    (a : Fin n → Fin k) :
    ∑ t : Fin n, L t (Fin.take t t.isLt.le a) (a t) ≤
      ∑ t : Fin n, lossEst (probAt η L c (Fin.take t t.isLt.le a)) (L t (Fin.take t t.isLt.le a))
          (a t) (g (c t (Fin.take t t.isLt.le a))) +
        η / 2 * ∑ t : Fin n, L t (Fin.take t t.isLt.le a) (a t) ^ 2 /
          probAt η L c (Fin.take t t.isLt.le a) (a t) +
        C * Real.log k / η := by
  have hH : ∀ κ ∈ (univ : Finset (Fin C)), algLoss η (classLosses η L c κ a) (fun _ => 1) ≤
      expertLoss (g κ) (classLosses η L c κ a) +
        η / 2 * algSq η (classLosses η L c κ a) (fun _ => 1) + Real.log k / η :=
    fun κ _ => algLoss_le_half_sq hη _ (nonneg_classLosses η L c κ hL a) (g κ)
  have hsum := sum_le_sum hH
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    algLoss_classLosses, algSq_classLosses, expertLoss_classLosses_eq_sum] at hsum
  rw [sum_comm, sum_comm (f := fun κ t => if _ = κ then _ else _),
    sum_comm (f := fun κ t => if _ = κ then _ else _)] at hsum
  simp only [sum_ite_eq, mem_univ, ite_true] at hsum
  rw [mul_div_assoc]
  exact hsum

end Path

/-- **If the losses lie in $[0, 1]$ and $\eta > 0$, one exponential-weights learner for each of
$C$ classes of histories has, against every rule from classes to arms evaluated at its own
histories, mean regret at most $C \log k / \eta + (\eta / 2) V \le C \log k / \eta + \eta k n / 2$,
where $V$ is the mean of the sums of squared losses of all arms along the run, even when the
losses react to the arms played.** Let $k \ge 1$ be a number of arms, $n$ a number of
rounds, $C$ a number of classes, $c$ a class map giving each round $t$ and each sequence
$b = (b_0, \dots, b_{t-1})$ of arms a class $c_t(b) \in \{0, \dots, C - 1\}$, and $\ell$ an opponent
giving each round $t$, each such $b$ and each arm $i$ a loss $\ell_t(b, i)$, with
$\ell_t(b, i) \in [0, 1]$ for $t < n$; the opponent may react to the arms played. For a rate $\eta$,
the learner plays in round $t$, after the arms $h_t = (a_0, \dots, a_{t-1})$, arm $j$ with
probability $p_t(h_t)(j) = e^{-\eta \hat S_t(j)} / \sum_l e^{-\eta \hat S_t(l)}$, where
$\hat S_t(j)$ is the sum, over the rounds $s < t$ with $c_s(h_s) = c_t(h_t)$ and $a_s = j$, of
$\ell_s(h_s, a_s) / p_s(h_s)(a_s)$. A sequence $a = (a_0, \dots, a_{n-1})$ of arms then has
probability $P(a) = \prod_{t < n} p_t(h_t)(a_t)$, and $\mathbb{E}$ is the mean under $P$. A rule is
a map $g$ from classes to arms; its loss in round $t$ is $\ell_t(h_t, g(c_t(h_t)))$, at the
learner's own history $h_t$. If $\eta > 0$, then:

1. $P(a) > 0$ for every sequence $a$ of $n$ arms, and $\sum_a P(a) = 1$;
2. for every rule $g$,
   $$\mathbb{E} \sum_{t < n} \ell_t(h_t, a_t) - \mathbb{E} \sum_{t < n} \ell_t(h_t, g(c_t(h_t)))
   \le \frac{C \log k}{\eta} + \frac{\eta}{2}\, \mathbb{E} \sum_{t < n} \sum_{i} \ell_t(h_t, i)^2;$$
3. for every rule $g$, the same difference is at most $C \log k / \eta + \eta k n / 2$.

The last term of item 2 is the mean of the sums of squared losses of all arms along the run.

Source: the setting, an opponent whose losses depend on the history through finitely many classes,
the algorithm, one bandit algorithm for each class, and the regret against rules from classes to
arms evaluated along the learner's histories are those of O.-A. Maillard and R. Munos, *Adaptive
bandits: towards the best history-dependent strategy*, Proceedings of the 14th International
Conference on Artificial Intelligence and Statistics, PMLR 15 (2011), who prove bounds of this form.
The estimates and the exponential weights are those of Exp3: P. Auer, N. Cesa-Bianchi, Y. Freund and
R. E. Schapire, *The nonstochastic multiarmed bandit problem*, SIAM Journal on Computing 32 (2002).
For one class and losses fixed in advance, item 3 is the bound obtained in the proof of Theorem 11.2
of T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020). Derived
here: item 1, and the constants of items 2 and 3, with their proofs. -/
theorem historyClass_regret_le [NeZero k] {η : ℝ} (hη : 0 < η) {n : ℕ}
    (L : (t : ℕ) → (Fin t → Fin k) → Fin k → ℝ)
    (hL : ∀ t (h : Fin t → Fin k) i, t < n → L t h i ∈ Set.Icc (0 : ℝ) 1)
    (c : (t : ℕ) → (Fin t → Fin k) → Fin C) :
    ((∀ a : Fin n → Fin k, 0 < playWeight η L c a) ∧
      ∑ a : Fin n → Fin k, playWeight η L c a = 1) ∧
    ∀ g : Fin C → Fin k,
      (∑ a : Fin n → Fin k, playWeight η L c a * ∑ t : Fin n, L t (Fin.take t t.isLt.le a) (a t) -
        ∑ a : Fin n → Fin k, playWeight η L c a *
          ∑ t : Fin n, L t (Fin.take t t.isLt.le a) (g (c t (Fin.take t t.isLt.le a))) ≤
        C * Real.log k / η + η / 2 * ∑ a : Fin n → Fin k, playWeight η L c a *
          ∑ t : Fin n, ∑ i, L t (Fin.take t t.isLt.le a) i ^ 2) ∧
      (∑ a : Fin n → Fin k, playWeight η L c a * ∑ t : Fin n, L t (Fin.take t t.isLt.le a) (a t) -
        ∑ a : Fin n → Fin k, playWeight η L c a *
          ∑ t : Fin n, L t (Fin.take t t.isLt.le a) (g (c t (Fin.take t t.isLt.le a))) ≤
        C * Real.log k / η + η * k * n / 2) := by
  have hL0 : ∀ t (h : Fin t → Fin k) i, t < n → 0 ≤ L t h i := fun t h i ht => (hL t h i ht).1
  refine ⟨⟨playWeight_pos η L c, sum_playWeight η L c n⟩, fun g => ?_⟩
  have hw := sum_playWeight η L c n
  -- The pathwise bound, averaged.
  have key := sum_le_sum fun a (_ : a ∈ (univ : Finset (Fin n → Fin k))) =>
    mul_le_mul_of_nonneg_left (path_bound L c hη hL0 g a) (playWeight_pos η L c a).le
  have hsplit : ∀ (R Q : (Fin n → Fin k) → ℝ) (K : ℝ),
      ∑ a, playWeight η L c a * (R a + η / 2 * Q a + K) =
        ∑ a, playWeight η L c a * R a + η / 2 * ∑ a, playWeight η L c a * Q a + K := by
    intro R Q K
    have e : ∀ a, playWeight η L c a * (R a + η / 2 * Q a + K) =
        playWeight η L c a * R a + η / 2 * (playWeight η L c a * Q a) +
          playWeight η L c a * K := fun a => by ring
    rw [sum_congr rfl fun a _ => e a, sum_add_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, hw,
      one_mul]
  rw [hsplit] at key
  -- Unbiased estimates of the rule's losses.
  have hR := sum_playWeight_rounds η L c
    (fun t b i => lossEst (probAt η L c b) (L t b) i (g (c t b))) n
  have hR' : ∀ a : Fin n → Fin k, ∑ t : Fin n, ∑ i, probAt η L c (Fin.take t t.isLt.le a) i *
      lossEst (probAt η L c (Fin.take t t.isLt.le a)) (L t (Fin.take t t.isLt.le a)) i
        (g (c t (Fin.take t t.isLt.le a))) =
      ∑ t : Fin n, L t (Fin.take t t.isLt.le a) (g (c t (Fin.take t t.isLt.le a))) :=
    fun a => sum_congr rfl fun t _ => lossEst_expectation _ _ _ (probAt_pos η L c _ _).ne'
  simp only [hR'] at hR
  -- The second moments.
  have hQ := sum_playWeight_rounds η L c (fun t b i => L t b i ^ 2 / probAt η L c b i) n
  have hQ' : ∀ a : Fin n → Fin k, ∑ t : Fin n, ∑ i, probAt η L c (Fin.take t t.isLt.le a) i *
      (L t (Fin.take t t.isLt.le a) i ^ 2 / probAt η L c (Fin.take t t.isLt.le a) i) =
      ∑ t : Fin n, ∑ i, L t (Fin.take t t.isLt.le a) i ^ 2 :=
    fun a => sum_congr rfl fun t _ => sum_congr rfl fun i _ => by
      have := (probAt_pos η L c (Fin.take t t.isLt.le a) i).ne'
      field_simp
  simp only [hQ'] at hQ
  rw [hR, hQ] at key
  have hii : ∑ a : Fin n → Fin k, playWeight η L c a *
      ∑ t : Fin n, L t (Fin.take t t.isLt.le a) (a t) -
    ∑ a : Fin n → Fin k, playWeight η L c a *
      ∑ t : Fin n, L t (Fin.take t t.isLt.le a) (g (c t (Fin.take t t.isLt.le a))) ≤
    C * Real.log k / η + η / 2 * ∑ a : Fin n → Fin k, playWeight η L c a *
      ∑ t : Fin n, ∑ i, L t (Fin.take t t.isLt.le a) i ^ 2 := by linarith
  refine ⟨hii, hii.trans ?_⟩
  -- The sums of squared losses are at most `k n`.
  have hsq : ∑ a : Fin n → Fin k, playWeight η L c a *
      ∑ t : Fin n, ∑ i, L t (Fin.take t t.isLt.le a) i ^ 2 ≤ k * n := by
    calc _ ≤ ∑ a : Fin n → Fin k, playWeight η L c a * (k * n) := by
          refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (playWeight_pos η L c a).le
          calc ∑ t : Fin n, ∑ i, L t (Fin.take t t.isLt.le a) i ^ 2
              ≤ ∑ _t : Fin n, ∑ _i : Fin k, (1 : ℝ) := sum_le_sum fun t _ => sum_le_sum
                fun i _ => by
                  have h := hL t (Fin.take t t.isLt.le a) i t.isLt
                  nlinarith [h.1, h.2]
            _ = k * n := by simp [mul_comm]
      _ = k * n := by rw [← sum_mul, hw, one_mul]
  have := mul_le_mul_of_nonneg_left hsq (div_nonneg hη.le (zero_le_two : (0 : ℝ) ≤ 2))
  linarith

/-- **If the losses lie in $[0, 1]$, one exponential-weights learner for each of $C$ classes of
histories with rate $\eta = \sqrt{2 C \log k / (k n)}$ has, against every rule from classes to
arms evaluated at its own histories, mean regret at most $\sqrt{2 C k n \log k}$, for every number
$n$ of rounds and every number $k \ge 1$ of arms, even when the losses react to the arms played.**
Let $k \ge 1$ be a number of arms, $n$ a number of rounds, $C$ a number of classes, $c$ a class
map giving each round $t$ and each sequence $b = (b_0, \dots, b_{t-1})$ of arms a class
$c_t(b) \in \{0, \dots, C - 1\}$, and $\ell$ an opponent giving each round $t$, each such $b$ and
each arm $i$ a loss $\ell_t(b, i)$, with $\ell_t(b, i) \in [0, 1]$ for $t < n$; the opponent may
react to the arms played. For a rate $\eta$, the learner plays in round $t$, after the arms
$h_t = (a_0, \dots, a_{t-1})$, arm $j$ with probability
$p_t(h_t)(j) = e^{-\eta \hat S_t(j)} / \sum_l e^{-\eta \hat S_t(l)}$, where $\hat S_t(j)$ is the
sum, over the rounds $s < t$ with $c_s(h_s) = c_t(h_t)$ and $a_s = j$, of
$\ell_s(h_s, a_s) / p_s(h_s)(a_s)$. A sequence $a = (a_0, \dots, a_{n-1})$ of arms then has
probability $P(a) = \prod_{t < n} p_t(h_t)(a_t)$, and $\mathbb{E}$ is the mean under $P$. A rule is
a map $g$ from classes to arms; its loss in round $t$ is $\ell_t(h_t, g(c_t(h_t)))$, at the
learner's own history $h_t$. Then for every rule $g$ and $\eta = \sqrt{2 C \log k / (k n)}$,

$$\mathbb{E} \sum_{t < n} \ell_t(h_t, a_t) - \mathbb{E} \sum_{t < n} \ell_t(h_t, g(c_t(h_t)))
\le \sqrt{2 C k n \log k}.$$

With the convention $x / 0 = 0$, the rate and the bound are $0$ when $n = 0$ or $k = 1$.

Source: the setting, the algorithm and the regret are those of O.-A. Maillard and R. Munos,
*Adaptive bandits: towards the best history-dependent strategy*, Proceedings of the 14th
International Conference on Artificial Intelligence and Statistics, PMLR 15 (2011), who prove bounds
of this form; the estimates and the exponential weights are those of Exp3: P. Auer, N. Cesa-Bianchi,
Y. Freund and R. E. Schapire, *The nonstochastic multiarmed bandit problem*, SIAM Journal on
Computing 32 (2002). For one class and losses fixed in advance, the bound is that of Exp3 with this
rate, Theorem 11.2 of T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University
Press (2020). Derived here: this constant, for every $n$ and every $k \ge 1$, with its proof. -/
theorem historyClass_regret_tuned [NeZero k] {n : ℕ}
    (L : (t : ℕ) → (Fin t → Fin k) → Fin k → ℝ)
    (hL : ∀ t (h : Fin t → Fin k) i, t < n → L t h i ∈ Set.Icc (0 : ℝ) 1)
    (c : (t : ℕ) → (Fin t → Fin k) → Fin C) (g : Fin C → Fin k) :
    ∑ a : Fin n → Fin k, playWeight (√(2 * C * Real.log k / (k * n))) L c a *
        ∑ t : Fin n, L t (Fin.take t t.isLt.le a) (a t) -
      ∑ a : Fin n → Fin k, playWeight (√(2 * C * Real.log k / (k * n))) L c a *
        ∑ t : Fin n, L t (Fin.take t t.isLt.le a) (g (c t (Fin.take t t.isLt.le a))) ≤
      √(2 * C * k * n * Real.log k) := by
  have hC : 0 < C := (c 0 Fin.elim0).pos
  -- When `n = 0` or `k = 1`, the two means are equal.
  by_cases hdeg : n = 0 ∨ k = 1
  · have heq : ∀ a : Fin n → Fin k, ∑ t : Fin n, L t (Fin.take t t.isLt.le a) (a t) =
        ∑ t : Fin n, L t (Fin.take t t.isLt.le a) (g (c t (Fin.take t t.isLt.le a))) := by
      intro a
      rcases hdeg with rfl | rfl
      · simp
      · exact sum_congr rfl fun t _ => by rw [Subsingleton.elim (a t) (g _)]
    simp only [heq, sub_self]
    exact Real.sqrt_nonneg _
  push Not at hdeg
  obtain ⟨hn0, hk1⟩ := hdeg
  have hk : (2 : ℝ) ≤ k := by
    have : 2 ≤ k := by have := (NeZero.ne k); omega
    exact_mod_cast this
  have hn : (1 : ℝ) ≤ n := by
    have : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn0
    exact_mod_cast this
  have hC' : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hlog : 0 < Real.log k := Real.log_pos (by linarith)
  have hN : (0 : ℝ) < k * n := mul_pos (by linarith) (by linarith)
  set s := √(2 * C * k * n * Real.log k) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hss : s ^ 2 = 2 * C * k * n * Real.log k := Real.sq_sqrt (by positivity)
  have hη : √(2 * C * Real.log k / (k * n)) = s / (k * n) := by
    rw [show 2 * C * Real.log k / (k * n) = (s / (k * n)) ^ 2 by
      rw [div_pow, hss]
      field_simp]
    exact Real.sqrt_sq (by positivity)
  have hη0 : 0 < s / (k * n) := div_pos hs0 hN
  rw [hη]
  obtain ⟨-, h⟩ := historyClass_regret_le hη0 L hL c
  refine (h g).2.trans (le_of_eq ?_)
  have h1 : C * Real.log k / (s / (k * n)) = s / 2 := by
    rw [div_div_eq_mul_div, div_eq_iff hs0.ne']
    nlinarith [hss]
  have h2 : s / (k * n) * k * n / 2 = s / 2 := by
    field_simp
  rw [h1, h2]
  ring

/-- **If the losses lie in $[0, 1]$ and are fixed in advance, and the class of each round is a
context among $S$ values fixed in advance, one exponential-weights learner for each context with
rate $\sqrt{2 S \log k / (k n)}$ has mean loss at most $\sqrt{2 S k n \log k}$ above the loss of
every rule from contexts to arms, for every $n$ and every $k \ge 1$.** Let $k \ge 1$ be a number of
arms, $n$ a number of rounds, $x_0, x_1, \dots$ contexts in $\{0, \dots, S - 1\}$ and $\ell_t(i)$
losses with $\ell_t(i) \in [0, 1]$ for $t < n$. For a rate $\eta$, the learner plays in round $t$,
after the arms $a_0, \dots, a_{t-1}$, arm $j$ with probability
$p_t(j) = e^{-\eta \hat S_t(j)} / \sum_l e^{-\eta \hat S_t(l)}$, where $\hat S_t(j)$ is the sum,
over the rounds $s < t$ with $x_s = x_t$ and $a_s = j$, of $\ell_s(a_s) / p_s(a_s)$; a sequence
$a = (a_0, \dots, a_{n-1})$ of arms has probability $\prod_{t < n} p_t(a_t)$, and $\mathbb{E}$ is
the mean under this law. Then for $\eta = \sqrt{2 S \log k / (k n)}$ and every map $g$ from
contexts to arms,

$$\mathbb{E} \sum_{t < n} \ell_t(a_t) - \sum_{t < n} \ell_t(g(x_t)) \le \sqrt{2 S k n \log k}.$$

With the convention $x / 0 = 0$, the rate and the bound are $0$ when $n = 0$ or $k = 1$.

Source: S. Bubeck and N. Cesa-Bianchi, *Regret analysis of stochastic and nonstochastic multi-armed
bandit problems*, Foundations and Trends in Machine Learning 5(1) (2012), Section 4.1, for one Exp3
for each context, with losses fixed in advance. -/
theorem context_regret_le [NeZero k] {S n : ℕ} (ℓ : ℕ → Fin k → ℝ)
    (hℓ : ∀ t i, t < n → ℓ t i ∈ Set.Icc (0 : ℝ) 1) (x : ℕ → Fin S) (g : Fin S → Fin k) :
    ∑ a : Fin n → Fin k,
        playWeight (√(2 * S * Real.log k / (k * n))) (fun t _ i => ℓ t i) (fun t _ => x t) a *
          ∑ t : Fin n, ℓ t (a t) -
      ∑ t : Fin n, ℓ t (g (x t)) ≤ √(2 * S * k * n * Real.log k) := by
  have h := historyClass_regret_tuned (fun t _ i => ℓ t i)
    (fun t _ i ht => hℓ t i ht) (fun t _ => x t) g
  have hw := sum_playWeight (√(2 * S * Real.log k / (k * n))) (fun t _ i => ℓ t i)
    (fun t _ => x t) n
  rw [← sum_mul, hw, one_mul] at h
  exact h

end Cslib.MachineLearning.Bandit.HistoryClasses
