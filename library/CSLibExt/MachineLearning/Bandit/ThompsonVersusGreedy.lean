/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Bayesian.FinitePosterior
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Thompson sampling against greedy play when exploring is useless

Thompson sampling chooses its arm at random. How much does it pay for that when no play is more
informative than another? Two arms, true and false, are known up to their order: the arm $\theta$
pays $1$ with probability $p$ and the other arm with probability $1 - p$, and each arm is $\theta$
with probability $1/2$. A reward from either arm is evidence of the same strength about the order,
so the posterior probability $\pi$ that arm true is $\theta$ does not depend on the arms played.
Greedy play takes the arm more likely to be $\theta$ (each arm with probability $1/2$ on a tie);
Thompson sampling takes arm true with probability $\pi$.

* `roundLikelihood`, `posterior`, `history`, `greedy`, `wrongPlays`, `bayesWrongPlays`,
  `posteriorMean`: the likelihood of a round under each order; the posterior $\pi(h)$ of a history
  $h$ under the prior $(1/2, 1/2)$; the history made by given arms and coins; greedy play; the
  expected number of plays of the arm other than $\theta$ over $n$ rounds, for a policy that plays
  arm true with probability $\varphi(h)$ after the history $h$; its mean over the two orders; and
  the mean $E_t[F(\pi_t)]$ of a function of the posterior $\pi_t$ after $t$ rounds.
* `posterior_history`: for every real $p$, every arm $\theta$ and all coins, any two sequences of
  arms give histories with the same posterior.
* `bayesWrongPlays_greedy_le_thompson`: for $0 \le p \le 1$, in every round $t$ the chance of a play
  of the arm other than $\theta$ is $E_t[\min(\pi_t, 1 - \pi_t)]$ for greedy play and
  $E_t[2 \pi_t (1 - \pi_t)]$ for Thompson sampling, the first at most the second and the second at
  most twice the first; over every number $n$ of rounds the expected numbers $G_n$ and $T_n$ of such
  plays satisfy $G_n \le T_n \le 2 G_n$.

**Reading.** For $0 \le p \le 1$, the chance of a play of the arm other than $\theta$ in a round is
the mean of $\min(\pi, 1 - \pi)$ under greedy play and of $2 \pi (1 - \pi)$ under Thompson sampling,
for the posterior $\pi$ before the round, and
$\min(\pi, 1 - \pi) \le 2 \pi (1 - \pi) \le 2 \min(\pi, 1 - \pi)$ for $0 \le \pi \le 1$. For
$1/2 < p \le 1$ the arm other than $\theta$ is the worse arm, so choosing at random costs at most a
factor $2$ in the expected number of plays of the worse arm, in every round. In substance, the
optimality of greedy play in this model is in D. Feldman, *Contributions to the "two-armed bandit"
problem*, Annals of Mathematical Statistics 33 (1962). Nothing is stated about the limits of $G_n$
and $T_n$ as $n$ grows.

## References

* W. R. Thompson, *On the likelihood that one unknown probability exceeds another in view of the
  evidence of two samples*, Biometrika 25 (1933).
* D. Feldman, *Contributions to the "two-armed bandit" problem*, Annals of Mathematical Statistics
  33 (1962).
* T. M. Cover and P. E. Hart, *Nearest neighbor pattern classification*, IEEE Transactions on
  Information Theory 13 (1967).
-/

@[expose] public section

namespace Cslib.MachineLearning.Bandit.ThompsonVersusGreedy

open Finset MathlibExt.Probability.Statistics.Bayesian

/-- **Likelihood of one round.** For a real number $p$, a round $(a, x)$ in which the arm
$a \in \{\text{true}, \text{false}\}$ was played and gave the reward $x$ (true for $1$, false for
$0$), and an arm $\theta$, the likelihood is $p$ if $x$ is true exactly when $a = \theta$, and
$1 - p$ otherwise. For $0 \le p \le 1$ it is the probability of the reward $x$ from the arm $a$ when
$\theta$ pays $1$ with probability $p$ and the other arm with probability $1 - p$.

Source: introduced here as notation. -/
def roundLikelihood (p : ℝ) (r : Bool × Bool) (θ : Bool) : ℝ :=
  if r.2 = (r.1 == θ) then p else 1 - p

/-- **Posterior probability that arm true is the arm of probability $p$.** For a real number $p$ and
a history $h$, a list of rounds (arm, reward), the finite Bayes update of the prior $(1/2, 1/2)$ on
the two arms by the product of the likelihoods of the rounds of $h$, at the arm true. It is $0$ when
the product of the likelihoods is $0$ under both arms.

Source: introduced here as notation, from the finite Bayes update. -/
noncomputable def posterior (p : ℝ) (h : List (Bool × Bool)) : ℝ :=
  finitePosterior (fun _ => 1 / 2) (batchLikelihood (h.map (roundLikelihood p))) true

/-- **History made by given arms and coins.** For an arm $\theta$, a number $t$ of rounds, arms
$a_0, \dots, a_{t-1}$ and coins $c_0, \dots, c_{t-1} \in \{\text{true}, \text{false}\}$, the list of
the rounds $(a_s, x_s)$, where $x_s = c_s$ if $a_s = \theta$ and $x_s$ is the negation of $c_s$
otherwise. When the coins are independent and true with probability $p$, it stands for the history
of the rounds in which the arms $a_s$ are played, $\theta$ paying $1$ with probability $p$ and the
other arm with probability $1 - p$.

Source: introduced here as notation. -/
def history (θ : Bool) {t : ℕ} (a c : Fin t → Bool) : List (Bool × Bool) :=
  List.ofFn fun s => (a s, if a s = θ then c s else !c s)

/-- **Greedy play.** For a real number $p$ and a history $h$ with posterior $\pi(h)$ that arm true
is the arm of probability $p$, the probability that greedy play chooses arm true: $1$ if
$\pi(h) > 1/2$, $0$ if $\pi(h) < 1/2$, and $1/2$ if $\pi(h) = 1/2$.

Source: introduced here as notation. -/
noncomputable def greedy (p : ℝ) (h : List (Bool × Bool)) : ℝ :=
  if 1 / 2 < posterior p h then 1 else if posterior p h < 1 / 2 then 0 else 1 / 2

/-- **Expected number of plays of the arm other than $\theta$.** For a real number $p$, an arm
$\theta$, a policy that plays arm true with probability $\varphi(h)$ after the history $h$, a number
$n$ of rounds and a history $h$: with no round left the number is $0$; with $n + 1$ rounds left the
policy plays arm true with weight $\varphi(h)$ and arm false with weight $1 - \varphi(h)$, counts
$1$ for the arm $a$ if $a \ne \theta$, and continues from $h$ with the round $(a, x)$ added. The
reward $x$ is drawn through a coin $c$, true with weight $p$ and false with weight $1 - p$: $x = c$
if $a = \theta$, and $x$ is the negation of $c$ otherwise. For $0 \le p \le 1$ and
$0 \le \varphi \le 1$ it stands for the expected number of plays of the arm other than $\theta$ in
the next $n$ rounds, when $\theta$ pays $1$ with probability $p$ and the other arm with probability
$1 - p$.

Source: introduced here as notation. -/
noncomputable def wrongPlays (p : ℝ) (θ : Bool) (φ : List (Bool × Bool) → ℝ) :
    ℕ → List (Bool × Bool) → ℝ
  | 0, _ => 0
  | n + 1, h => ∑ a : Bool, (if a then φ h else 1 - φ h) * ((if a = θ then 0 else 1) +
      ∑ c : Bool, (if c then p else 1 - p) *
        wrongPlays p θ φ n ((a, if a = θ then c else !c) :: h))

/-- **Bayes expected number of plays of the arm other than $\theta$.** For a real number $p$, a
policy $\varphi$ and a number $n$ of rounds, the mean over $\theta = \text{true}$ and
$\theta = \text{false}$, with weights $1/2$, of the expected number of plays of the arm other than
$\theta$ in $n$ rounds from the empty history.

Source: introduced here as notation. -/
noncomputable def bayesWrongPlays (p : ℝ) (φ : List (Bool × Bool) → ℝ) (n : ℕ) : ℝ :=
  (wrongPlays p true φ n [] + wrongPlays p false φ n []) / 2

/-- **Mean of a function of the posterior after $t$ rounds.** For a real number $p$, a number $t$ of
rounds and a real function $F$, let $P_1(e) = \prod_s (p \text{ if } e_s, 1 - p \text{ otherwise})$
and $P_0(e) = \prod_s (1 - p \text{ if } e_s, p \text{ otherwise})$ for
$e \in \{\text{true}, \text{false}\}^t$; the mean is
$\frac12 \sum_e (P_1(e) + P_0(e)) F(P_1(e)/(P_1(e) + P_0(e)))$. For $0 \le p \le 1$,
$\frac12 (P_1(e) + P_0(e))$ is the probability that arm true, played in each of the $t$ rounds,
gives the rewards $e$, and $P_1(e)/(P_1(e) + P_0(e))$ is then the posterior $\pi_t$; the mean stands
for $E[F(\pi_t)]$.

Source: introduced here as notation. -/
noncomputable def posteriorMean (p : ℝ) (t : ℕ) (F : ℝ → ℝ) : ℝ :=
  1 / 2 * ∑ e : Fin t → Bool,
    ((∏ s, if e s then p else 1 - p) + ∏ s, if e s then 1 - p else p) *
      F ((∏ s, if e s then p else 1 - p) /
        ((∏ s, if e s then p else 1 - p) + ∏ s, if e s then 1 - p else p))

section Proofs

variable (p : ℝ)

-- the likelihood of a history under the hypothesis that `θ` is the arm of probability `p`
private noncomputable def lik (θ : Bool) (h : List (Bool × Bool)) : ℝ :=
  batchLikelihood (h.map (roundLikelihood p)) θ

private lemma lik_nil (θ : Bool) : lik p θ [] = 1 := rfl

private lemma lik_cons (θ : Bool) (r : Bool × Bool) (h : List (Bool × Bool)) :
    lik p θ (r :: h) = roundLikelihood p r θ * lik p θ h := rfl

-- the likelihood of a round does not depend on the arm played, given the coin
private lemma roundLikelihood_reward (θ θ' a c : Bool) :
    roundLikelihood p (a, if a = θ then c else !c) θ' = if c = (θ' == θ) then p else 1 - p := by
  cases a <;> cases θ <;> cases θ' <;> cases c <;> simp [roundLikelihood]

private lemma posterior_eq (h : List (Bool × Bool)) :
    posterior p h = lik p true h / (lik p true h + lik p false h) := by
  simp only [posterior, finitePosterior, finiteEvidence, Fintype.sum_bool, lik]
  rw [← mul_add, mul_div_mul_left _ _ (by norm_num : (1 / 2 : ℝ) ≠ 0)]

variable {p}

-- a policy that sees a history only through its two likelihoods gives the same expected count
private lemma wrongPlays_congr {φ : List (Bool × Bool) → ℝ}
    (hφ : ∀ h h', (∀ θ, lik p θ h = lik p θ h') → φ h = φ h') (θ : Bool) :
    ∀ n h h', (∀ θ', lik p θ' h = lik p θ' h') → wrongPlays p θ φ n h = wrongPlays p θ φ n h'
  | 0, _, _, _ => rfl
  | n + 1, h, h', hl => by
    simp only [wrongPlays, hφ h h' hl]
    refine sum_congr rfl fun a _ => ?_
    congr 2
    refine sum_congr rfl fun c _ => ?_
    exact congrArg _ (wrongPlays_congr hφ θ n _ _ fun θ' => by simp only [lik_cons, hl])

-- one round: the expected count does not depend on the arm played after the coin
private lemma wrongPlays_succ {φ : List (Bool × Bool) → ℝ}
    (hφ : ∀ h h', (∀ θ, lik p θ h = lik p θ h') → φ h = φ h') (θ : Bool) (n : ℕ)
    (h : List (Bool × Bool)) :
    wrongPlays p θ φ (n + 1) h = (if θ then 1 - φ h else φ h) +
      ∑ c : Bool, (if c then p else 1 - p) *
        wrongPlays p θ φ n ((true, if true = θ then c else !c) :: h) := by
  have e : ∀ a c : Bool, wrongPlays p θ φ n ((a, if a = θ then c else !c) :: h) =
      wrongPlays p θ φ n ((true, if true = θ then c else !c) :: h) := fun a c =>
    wrongPlays_congr hφ θ n _ _ fun θ' => by
      rw [lik_cons, lik_cons, roundLikelihood_reward, roundLikelihood_reward]
  simp only [wrongPlays, e]
  cases θ <;> simp only [Fintype.sum_bool] <;> norm_num <;> ring

-- the likelihood-weighted sum of the expected counts under the two hypotheses
private noncomputable def bsum (φ : List (Bool × Bool) → ℝ) (n : ℕ) (h : List (Bool × Bool)) :
    ℝ :=
  lik p true h * wrongPlays p true φ n h + lik p false h * wrongPlays p false φ n h

private lemma bsum_succ {φ : List (Bool × Bool) → ℝ}
    (hφ : ∀ h h', (∀ θ, lik p θ h = lik p θ h') → φ h = φ h') (n : ℕ) (h : List (Bool × Bool)) :
    bsum (p := p) φ (n + 1) h = lik p true h * (1 - φ h) + lik p false h * φ h +
      ∑ c : Bool, bsum (p := p) φ n ((true, c) :: h) := by
  simp only [bsum, wrongPlays_succ hφ, lik_cons, Fintype.sum_bool]
  simp [roundLikelihood]
  ring

-- the history after a sequence of rewards of the arm `true`, newest first
private def ext : (n : ℕ) → (Fin n → Bool) → List (Bool × Bool) → List (Bool × Bool)
  | 0, _, h => h
  | n + 1, e, h => ext n (Fin.tail e) ((true, e 0) :: h)

omit p in
private lemma sum_fun_succ (n : ℕ) (F : (Fin (n + 1) → Bool) → ℝ) :
    ∑ e, F e = ∑ c : Bool, ∑ e' : Fin n → Bool, F (Fin.cons c e') := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Bool) _ _ fun _ => rfl).symm

-- the count of one round is a sum over the rewards of the earlier rounds
private lemma bsum_succ_sub {φ : List (Bool × Bool) → ℝ}
    (hφ : ∀ h h', (∀ θ, lik p θ h = lik p θ h') → φ h = φ h') :
    ∀ (n : ℕ) (h : List (Bool × Bool)), bsum (p := p) φ (n + 1) h - bsum (p := p) φ n h =
      ∑ e : Fin n → Bool, (lik p true (ext n e h) * (1 - φ (ext n e h)) +
        lik p false (ext n e h) * φ (ext n e h))
  | 0, h => by simp [bsum, wrongPlays, ext]
  | n + 1, h => by
    rw [bsum_succ hφ, bsum_succ hφ n, sum_fun_succ]
    simp only [add_sub_add_left_eq_sub, ← sum_sub_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [bsum_succ_sub hφ n]
    rfl

private lemma lik_ext (θ : Bool) : ∀ (n : ℕ) (e : Fin n → Bool) (h : List (Bool × Bool)),
    lik p θ (ext n e h) = (∏ s, if e s = (true == θ) then p else 1 - p) * lik p θ h
  | 0, e, h => by simp [ext]
  | n + 1, e, h => by
    rw [ext, lik_ext θ n, lik_cons, Fin.prod_univ_succ]
    simp only [roundLikelihood, Fin.tail]
    simp only [mul_comm, mul_left_comm, mul_assoc]
    congr 3

private lemma posterior_congr {h h' : List (Bool × Bool)} (hl : ∀ θ, lik p θ h = lik p θ h') :
    posterior p h = posterior p h' := by
  rw [posterior_eq, posterior_eq, hl, hl]

-- the chance of a play of the other arm in round `t` is a mean over the posterior after `t` rounds
private lemma chance_eq (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {φ : List (Bool × Bool) → ℝ} (g : ℝ → ℝ)
    (hg : ∀ h, φ h = g (posterior p h)) (t : ℕ) :
    bayesWrongPlays p φ (t + 1) - bayesWrongPlays p φ t =
      posteriorMean p t fun π => π * (1 - g π) + (1 - π) * g π := by
  have hφ : ∀ h h', (∀ θ, lik p θ h = lik p θ h') → φ h = φ h' := fun h h' hl => by
    rw [hg, hg, posterior_congr hl]
  have hb : ∀ n, bayesWrongPlays p φ n = bsum (p := p) φ n [] / 2 := fun n => by
    simp [bayesWrongPlays, bsum, lik_nil]
  rw [hb, hb, ← sub_div, bsum_succ_sub hφ, posteriorMean, sum_div, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  have ht : lik p true (ext t e []) = ∏ s, if e s then p else 1 - p := by
    rw [lik_ext, lik_nil, mul_one]
    exact prod_congr rfl fun s _ => by cases e s <;> rfl
  have hf : lik p false (ext t e []) = ∏ s, if e s then 1 - p else p := by
    rw [lik_ext, lik_nil, mul_one]
    exact prod_congr rfl fun s _ => by cases e s <;> rfl
  have hpost : posterior p (ext t e []) = (∏ s, if e s then p else 1 - p) /
      ((∏ s, if e s then p else 1 - p) + ∏ s, if e s then 1 - p else p) := by
    rw [posterior_eq, ht, hf]
  rw [hg, hpost, ht, hf]
  set A := ∏ s, if e s then p else 1 - p
  set B := ∏ s, if e s then 1 - p else p
  have hA : 0 ≤ A := prod_nonneg fun s _ => by split_ifs <;> linarith
  have hB : 0 ≤ B := prod_nonneg fun s _ => by split_ifs <;> linarith
  rcases (add_nonneg hA hB).lt_or_eq with hS | hS
  · field_simp
    ring
  · have hA0 : A = 0 := by linarith
    have hB0 : B = 0 := by linarith
    simp [hA0, hB0]

-- the posterior is in `[0, 1]`
private lemma posteriorMean_mono (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℕ) {F G : ℝ → ℝ}
    (hFG : ∀ π, 0 ≤ π → π ≤ 1 → F π ≤ G π) : posteriorMean p t F ≤ posteriorMean p t G := by
  unfold posteriorMean
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun e _ => ?_) (by norm_num)
  set A := ∏ s, if e s then p else 1 - p
  set B := ∏ s, if e s then 1 - p else p
  have hA : 0 ≤ A := prod_nonneg fun s _ => by split_ifs <;> linarith
  have hB : 0 ≤ B := prod_nonneg fun s _ => by split_ifs <;> linarith
  exact mul_le_mul_of_nonneg_left (hFG _ (div_nonneg hA (add_nonneg hA hB))
    (div_le_one_of_le₀ (by linarith) (add_nonneg hA hB))) (add_nonneg hA hB)

omit p in
private lemma posteriorMean_const_mul (p : ℝ) (t : ℕ) (c : ℝ) (F : ℝ → ℝ) :
    c * posteriorMean p t F = posteriorMean p t fun π => c * F π := by
  simp only [posteriorMean, mul_sum]
  exact sum_congr rfl fun e _ => by ring

end Proofs

/-- **When one arm pays $1$ with probability $p$ and the other with probability $1 - p$, the
posterior does not depend on the arms played: for every arm $\theta$ and all coins, any two
sequences of arms give histories with the same posterior.** A reward from either arm is evidence of
the same strength about the order: under each order, the likelihood of a round depends on the coin
only. Let $p$ be a real number, $\theta$ an arm, $t$ a number of rounds and $c_0, \dots, c_{t-1}$
coins. For any arms $a_0, \dots, a_{t-1}$ and $a'_0, \dots, a'_{t-1}$, the histories made by $a$ and
$c$ and by $a'$ and $c$ (the reward of round $s$ being $c_s$ if the arm is $\theta$ and its negation
otherwise) have the same posterior probability that arm true is the arm of probability $p$.

Source: derived here. -/
theorem posterior_history (p : ℝ) (θ : Bool) {t : ℕ} (a a' c : Fin t → Bool) :
    posterior p (history θ a c) = posterior p (history θ a' c) := by
  have h : ∀ (b : Fin t → Bool) (θ' : Bool), lik p θ' (history θ b c) =
      ∏ s, if c s = (θ' == θ) then p else 1 - p := by
    intro b θ'
    simp only [lik, history, batchLikelihood, List.map_ofFn, List.map_ofFn, List.prod_ofFn]
    exact prod_congr rfl fun s _ => roundLikelihood_reward p θ θ' (b s) (c s)
  rw [posterior_eq, posterior_eq, h a, h a, h a', h a']


/-- **For $0 \le p \le 1$, when one arm pays $1$ with probability $p$ and the other with probability
$1 - p$, in an unknown order, so that the posterior does not depend on the arms played: in every
round the chance of a play of the arm other than the arm of probability $p$ is
$E[\min(\pi, 1 - \pi)]$ under greedy play and $E[2 \pi (1 - \pi)]$ under Thompson sampling, for the
posterior $\pi$ before that round; over every number $n$ of rounds the expected numbers $G_n$ and
$T_n$ of such plays satisfy $G_n \le T_n \le 2 G_n$.** Given the history, the arm of probability $p$
is arm true with probability $\pi$: greedy play takes the other arm with probability
$\min(\pi, 1 - \pi)$, Thompson sampling with probability $\pi (1 - \pi) + (1 - \pi) \pi$, and
$\min(\pi, 1 - \pi) \le 2 \pi (1 - \pi) \le 2 \min(\pi, 1 - \pi)$ for $0 \le \pi \le 1$. Let $p$ be
a real number with $0 \le p \le 1$, and let an arm $\theta \in \{\text{true}, \text{false}\}$ pay
$1$ with probability $p$ and the other arm with probability $1 - p$, each arm being $\theta$ with
probability $1/2$. A policy plays arm true with probability $\varphi(h)$ after the history $h$;
Thompson sampling has $\varphi(h) = \pi(h)$, the posterior probability that arm true is $\theta$,
and greedy play has $\varphi(h) = 1$, $0$ or $1/2$ when $\pi(h) > 1/2$, $\pi(h) < 1/2$ or
$\pi(h) = 1/2$. Let $G_n$ and $T_n$ be the expected numbers of plays of the arm other than $\theta$
in the first $n$ rounds under greedy play and under Thompson sampling, and for a function $F$ let
$E_t[F(\pi_t)] = \frac12 \sum_e (P_1(e) + P_0(e)) F(P_1(e)/(P_1(e) + P_0(e)))$, summed over
$e \in \{\text{true}, \text{false}\}^t$, with
$P_1(e) = \prod_s (p \text{ if } e_s, 1 - p \text{ otherwise})$ and
$P_0(e) = \prod_s (1 - p \text{ if } e_s, p \text{ otherwise})$. Then:

1. $G_{t+1} - G_t = E_t[\min(\pi_t, 1 - \pi_t)]$ for every $t$;
2. $T_{t+1} - T_t = E_t[2 \pi_t (1 - \pi_t)]$ for every $t$;
3. $E_t[\min(\pi_t, 1 - \pi_t)] \le E_t[2 \pi_t (1 - \pi_t)] \le 2 E_t[\min(\pi_t, 1 - \pi_t)]$ for
   every $t$;
4. $G_n \le T_n \le 2 G_n$ for every $n$.

Source: Thompson sampling is the rule of W. R. Thompson, *On the likelihood that one unknown
probability exceeds another in view of the evidence of two samples*, Biometrika 25 (1933), in
substance. In substance, the inequalities
$\min(\pi, 1 - \pi) \le 2 \pi (1 - \pi) \le 2 \min(\pi, 1 - \pi)$ behind item 3 are those between
the Bayes risk and the risk of the nearest-neighbour rule for two classes in T. M. Cover and P. E.
Hart, *Nearest neighbor pattern classification*, IEEE Transactions on Information Theory 13 (1967),
and for $1/2 < p \le 1$ the inequality $G_n \le T_n$ is a case of the optimality of greedy play in
this model in D. Feldman, *Contributions to the "two-armed bandit" problem*, Annals of Mathematical
Statistics 33 (1962). Derived here: items 1 and 2, the inequality $T_n \le 2 G_n$, and the proofs.
-/
theorem bayesWrongPlays_greedy_le_thompson {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∀ t, bayesWrongPlays p (greedy p) (t + 1) - bayesWrongPlays p (greedy p) t =
      posteriorMean p t fun π => min π (1 - π)) ∧
    (∀ t, bayesWrongPlays p (posterior p) (t + 1) - bayesWrongPlays p (posterior p) t =
      posteriorMean p t fun π => 2 * π * (1 - π)) ∧
    (∀ t, posteriorMean p t (fun π => min π (1 - π)) ≤
        posteriorMean p t (fun π => 2 * π * (1 - π)) ∧
      posteriorMean p t (fun π => 2 * π * (1 - π)) ≤
        2 * posteriorMean p t fun π => min π (1 - π)) ∧
    ∀ n, bayesWrongPlays p (greedy p) n ≤ bayesWrongPlays p (posterior p) n ∧
      bayesWrongPlays p (posterior p) n ≤ 2 * bayesWrongPlays p (greedy p) n := by
  have hG : ∀ t, bayesWrongPlays p (greedy p) (t + 1) - bayesWrongPlays p (greedy p) t =
      posteriorMean p t fun π => min π (1 - π) := fun t => by
    rw [chance_eq hp0 hp1 (φ := greedy p)
      (fun π => if 1 / 2 < π then 1 else if π < 1 / 2 then 0 else 1 / 2) (fun h => rfl)]
    congr 1
    funext π
    split_ifs with h1 h2
    · rw [min_eq_right (by linarith)]
      ring
    · rw [min_eq_left (by linarith)]
      ring
    · rw [show π = 1 / 2 by linarith]
      norm_num
  have hT : ∀ t, bayesWrongPlays p (posterior p) (t + 1) - bayesWrongPlays p (posterior p) t =
      posteriorMean p t fun π => 2 * π * (1 - π) := fun t => by
    rw [chance_eq hp0 hp1 (φ := posterior p) id (fun h => rfl)]
    congr 1
    funext π
    simp only [id]
    ring
  have hR : ∀ t, posteriorMean p t (fun π => min π (1 - π)) ≤
        posteriorMean p t (fun π => 2 * π * (1 - π)) ∧
      posteriorMean p t (fun π => 2 * π * (1 - π)) ≤
        2 * posteriorMean p t fun π => min π (1 - π) := fun t => by
    rw [posteriorMean_const_mul]
    refine ⟨posteriorMean_mono hp0 hp1 t fun π h0 h1 => ?_,
      posteriorMean_mono hp0 hp1 t fun π h0 h1 => ?_⟩
    · rcases le_total π (1 - π) with h | h
      · rw [min_eq_left h]
        nlinarith
      · rw [min_eq_right h]
        nlinarith
    · rcases le_total π (1 - π) with h | h
      · rw [min_eq_left h]
        nlinarith
      · rw [min_eq_right h]
        nlinarith
  refine ⟨hG, hT, hR, fun n => ?_⟩
  have h0 : ∀ φ, bayesWrongPlays p φ 0 = 0 := fun φ => by simp [bayesWrongPlays, wrongPlays]
  have hsum : ∀ φ, bayesWrongPlays p φ n =
      ∑ t ∈ range n, (bayesWrongPlays p φ (t + 1) - bayesWrongPlays p φ t) := fun φ => by
    rw [sum_range_sub, h0, sub_zero]
  rw [hsum (greedy p), hsum (posterior p), mul_sum]
  simp only [hG, hT]
  exact ⟨sum_le_sum fun t _ => (hR t).1, sum_le_sum fun t _ => (hR t).2⟩


end Cslib.MachineLearning.Bandit.ThompsonVersusGreedy
