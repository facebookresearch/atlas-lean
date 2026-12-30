/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.HedgeHoeffding
import CSLibExt.MachineLearning.HedgeTuning
import MathlibExt.Analysis.Convex.NormalizeWeightsOrZero
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Exponential weights with few changes of expert

For $n \ge 1$, exponential weights give a law on $n$ experts in every round. A learner that draws a
new expert from this law in each round can change its expert often: when all $n \ge 1$ experts have
the same loss in each round, independent draws from consecutive laws differ with probability $1 -
1/n$. If a change costs something, can a learner follow the same laws with few changes?

**Setting.** For the probabilistic interpretation, take $n \ge 1$ experts, a rate $\eta \ge 0$ and
nonnegative losses $\ell_0, \dots, \ell_{T-1} \in \mathbb{R}^n$ fixed in advance. Set $\ell_t = 0$
for $t \ge T$ and read $T-1$ as zero if $T=0$. Write $w_t(i) = e^{-\eta\sum_{s<t}\ell_s(i)}$, $W_t =
\sum_i w_t(i)$ and $p_t = w_t/W_t$. Shrinking dartboard starts with $I_0$ drawn from $p_0$. After
round $t$ it retains $j = I_t$ without redrawing with probability $r_t(j) = e^{-\eta\ell_t(j)} =
w_{t+1}(j)/w_t(j)$; otherwise it draws from $p_{t+1}$, which may give $j$ again. The matrix
$K_t(j,i) = r_t(j)\,[i=j] + (1-r_t(j))\,p_{t+1}(i)$ models this transition. The recursion for the
distributions is $\mu_0=p_0$, $\mu_{t+1}(i)=\sum_j \mu_t(j)K_t(j,i)$. The sequence $I_0, I_1, \dots$
itself is not constructed: $\mu_t$ stands for the law of $I_t$.

* `hedgeLaw`: the normalized weights $p_t$, a law for $n \ge 1$.
* `keepProb`, `dartboardKernel`, `dartboardLaw`: the factors $r_t(j)$, the matrices $K_t$ and the
  vectors $\mu_t$ of the recursion.
* `switchProb`, `dartboardLoss`: the sum $P_t = \sum_j \sum_{i \ne j} \mu_t(j) K_t(j,i)$ and the
  loss $\sum_{t<T} \sum_i \mu_t(i)\ell_t(i)$. Under the sampling assumptions these model the
  probability of a change and the expected total loss.
* `freshSwitchProb`: for $n \ge 1$, the probability $F_t$ that independent draws from $p_t$ and
  $p_{t+1}$ differ; for $n=0$, the empty sum.
* `dartboardLaw_eq_hedgeLaw`: for all real rates and losses, $\mu_t = p_t$ for every $t$ and the two
  loss sums agree. For $\eta \ge 0$, $n \ge 1$ and nonnegative losses, each row of $K_t$ is a law.
* `switches_le`: for $n \ge 1$, $\eta \ge 0$ and nonnegative losses,
  $\sum_{t < T - 1} P_t \le \sum_{t < T - 1} (1 - W_{t+1}/W_t) \le \log W_0 - \log W_{T-1}
  \le \log n + \eta L_i$ for every expert $i$, with $L_i$ its total loss.
* `loss_add_switches_le`: for $n \ge 1$, losses in $[0, 1]$, $\eta > 0$ and a price $c \ge 0$ per
  change, the expected loss plus $c$ times the expected number of changes is at most
  $L_i + \log n / \eta + \eta T / 8 + c (\log n + \eta L_i)$, and with $n \ge 2$, $T \ge 1$ and
  $\eta = \sqrt{\log n / ((c + 1/8) T)}$ at most $L_i + 2 \sqrt{(c + 1/8) T \log n} + c \log n$.
* `switchProb_le_fresh`: $P_t \le F_t$ as real sums. For $n \ge 1$ and common losses $x_t$ in every
  round, extended by zero, $F_t = 1 - 1/n$ and $P_t = (1 - e^{-\eta x_t})(1 - 1/n)$.

**Reading.** For $n \ge 1$, $\eta \ge 0$ and nonnegative losses fixed in advance, shrinking
dartboard has the same expected loss as exponential weights and makes at most $\log n + \eta L_i$
changes in expectation for each expert $i$. At each transition its probability of changing expert is
at most that of independent draws. For arbitrary real rates and losses the vector and loss
identities and the comparison $P_t \le F_t$ hold as statements about finite sums. For $n=0$ the
vectors are empty and the sums over experts are zero.

## References

* S. Geulen, B. Vöcking and M. Winkler, *Regret minimization for online buffering problems using the
  weighted majority algorithm*, Proceedings of the 23rd Conference on Learning Theory (COLT), 2010.
* N. Cesa-Bianchi and G. Lugosi, *Prediction, Learning, and Games*, Cambridge University
  Press, 2006.
-/

@[expose] public section

namespace Cslib.MachineLearning.FewSwitchesHedge

open Finset Real Cslib.MachineLearning.Hedge

variable {n : ℕ}

/-- **Normalized exponential weights in a round, a probability law for $n \ge 1$.** For a real rate
$\eta$ and a list of losses $\ell_0,\dots,\ell_{T-1} \in \mathbb{R}^n$, put
$w_t(i)=e^{-\eta\sum_{s<\min(t,T)}\ell_s(i)}$. For $n \ge 1$ the probability of expert $i$ in round
$t$ is $p_t(i)=w_t(i)/\sum_j w_t(j)$. For $n=0$ the vector is empty.

Source: the exponential weights distribution of N. Cesa-Bianchi and G. Lugosi, *Prediction,
Learning, and Games*, Cambridge University Press, 2006. The formula is used here for arbitrary real
rates and losses. -/
noncomputable def hedgeLaw (η : ℝ) (ls : List (Fin n → ℝ)) (t : ℕ) (i : Fin n) : ℝ :=
  weights η (ls.take t) (fun _ => 1) i / total (weights η (ls.take t) fun _ => 1)

/-- **Weight ratio for an expert, a keep probability when $\eta \ell_t(j) \ge 0$.** For a real rate
$\eta$, a list of losses $\ell_0,\dots,\ell_{T-1} \in \mathbb{R}^n$ and an expert $j$, put
$\ell_t=0$ for $t\ge T$ and $w_t(j)=e^{-\eta\sum_{s<t}\ell_s(j)}$. The factor
$r_t(j)=e^{-\eta\ell_t(j)}=w_{t+1}(j)/w_t(j)$ models the probability of not redrawing after round
$t$ when $\eta\ell_t(j)\ge 0$.

Source: the retention ratio in the shrinking dartboard algorithm of S. Geulen, B. Vöcking and M.
Winkler, *Regret minimization for online buffering problems using the weighted majority algorithm*,
Proceedings of the 23rd Conference on Learning Theory (COLT), 2010, written here for exponential
weights. -/
noncomputable def keepProb (η : ℝ) (ls : List (Fin n → ℝ)) (t : ℕ) (j : Fin n) : ℝ :=
  exp (-η * ls.getD t 0 j)

/-- **Matrix of the shrinking dartboard update, stochastic under the sampling assumptions.** For a
real rate $\eta$ and a list of losses $\ell_0,\dots,\ell_{T-1} \in \mathbb{R}^n$, extend the losses
by zero beyond the list. Write $p_t$ for the normalized exponential weights before round $t$ and
$r_t(j)=e^{-\eta\ell_t(j)}$. The entry from expert $j$ to expert $i$ is
$K_t(j,i)=r_t(j)\,[i=j]+(1-r_t(j))\,p_{t+1}(i)$. For $n\ge 1$, $\eta\ge 0$ and nonnegative losses
this models retaining $j$ without redrawing with probability $r_t(j)$ and otherwise drawing from
$p_{t+1}$, possibly drawing $j$ again.

Source: the shrinking dartboard algorithm of S. Geulen, B. Vöcking and M. Winkler, *Regret
minimization for online buffering problems using the weighted majority algorithm*, Proceedings of
the 23rd Conference on Learning Theory (COLT), 2010; written here as a transition kernel. -/
noncomputable def dartboardKernel (η : ℝ) (ls : List (Fin n → ℝ)) (t : ℕ) (j i : Fin n) : ℝ :=
  (if i = j then keepProb η ls t j else 0) + (1 - keepProb η ls t j) * hedgeLaw η ls (t + 1) i

/-- **Forward recursion for the shrinking dartboard expert vectors.** For a real rate $\eta$ and
losses $\ell_0,\dots,\ell_{T-1} \in \mathbb{R}^n$ extended by zero, let $p_t$ be the normalized
exponential weights before round $t$. Put $r_t(j)=e^{-\eta\ell_t(j)}$ and
$K_t(j,i)=r_t(j)\,[i=j]+(1-r_t(j))\,p_{t+1}(i)$. Set $\mu_0=p_0$ and
$\mu_{t+1}(i)=\sum_j\mu_t(j)K_t(j,i)$. For $n\ge 1$, $\eta\ge 0$ and nonnegative losses this models
the law of the expert in round $t$; for $n=0$ the vectors are empty.

Source: the shrinking dartboard algorithm of S. Geulen, B. Vöcking and M. Winkler, *Regret
minimization for online buffering problems using the weighted majority algorithm*, Proceedings of
the 23rd Conference on Learning Theory (COLT), 2010; written here as the recursion of the laws of
the chain. -/
noncomputable def dartboardLaw (η : ℝ) (ls : List (Fin n → ℝ)) : ℕ → Fin n → ℝ
  | 0 => hedgeLaw η ls 0
  | t + 1 => fun i => ∑ j, dartboardLaw η ls t j * dartboardKernel η ls t j i

/-- **Off-diagonal sum for consecutive shrinking dartboard vectors.** For a real rate $\eta$ and
losses $\ell_0,\dots,\ell_{T-1} \in \mathbb{R}^n$ extended by zero, let $p_t$ be the normalized
exponential weights before round $t$ and $r_t(j)=e^{-\eta\ell_t(j)}$. Write
$K_t(j,i)=r_t(j)\,[i=j]+(1-r_t(j))\,p_{t+1}(i)$, $\mu_0=p_0$ and $\mu_{t+1}=\mu_t K_t$. The sum
$P_t=\sum_j\sum_{i\ne j}\mu_t(j)K_t(j,i)$ is zero for $n=0$. For $n\ge 1$, $\eta\ge 0$ and
nonnegative losses fixed in advance it models the probability of changing expert after round $t$,
excluding redraws of the same expert.

Source: changes of expert in the shrinking dartboard algorithm of S. Geulen, B. Vöcking and M.
Winkler, *Regret minimization for online buffering problems using the weighted majority algorithm*,
Proceedings of the 23rd Conference on Learning Theory (COLT), 2010. The sum here excludes redraws of
the same expert. -/
noncomputable def switchProb (η : ℝ) (ls : List (Fin n → ℝ)) (t : ℕ) : ℝ :=
  ∑ j, ∑ i ∈ univ.erase j, dartboardLaw η ls t j * dartboardKernel η ls t j i

/-- **Total loss weighted by the shrinking dartboard vectors.** For a real rate $\eta$ and a list of
losses $\ell_0,\dots,\ell_{T-1} \in \mathbb{R}^n$, let $p_t$ be the normalized exponential weights
before round $t$. Starting from $\mu_0=p_0$, set $\mu_{t+1}=\mu_t K_t$ with
$K_t(j,i)=r_t(j)\,[i=j]+(1-r_t(j))\,p_{t+1}(i)$ and $r_t(j)=e^{-\eta\ell_t(j)}$ for $t<T$. The sum
$\sum_{t<T}\sum_i\mu_t(i)\,\ell_t(i)$ is zero if $n=0$ or $T=0$. For $n\ge 1$, $\eta\ge 0$ and
nonnegative losses fixed in advance it models the expected total loss.

Source: the expected loss of the shrinking dartboard algorithm of S. Geulen, B. Vöcking and
M. Winkler, *Regret minimization for online buffering problems using the weighted majority
algorithm*, Proceedings of the 23rd Conference on Learning Theory (COLT), 2010; written here with
the laws of the chain. -/
noncomputable def dartboardLoss (η : ℝ) (ls : List (Fin n → ℝ)) : ℝ :=
  ∑ t ∈ range ls.length, ∑ i, dartboardLaw η ls t i * ls.getD t 0 i

/-- **Off-diagonal sum for consecutive exponential-weights vectors.** For a real rate $\eta$ and a
list of losses $\ell_0,\dots,\ell_{T-1} \in \mathbb{R}^n$, let $p_t$ be the normalized exponential
weights after the first $\min(t,T)$ losses. For $n\ge 1$, $F_t=\sum_j\sum_{i\ne j}
p_t(j)\,p_{t+1}(i)$ is the probability that independent draws from $p_t$ and $p_{t+1}$ differ. For
$n=0$ the sum is zero.

Source: introduced here as notation. -/
noncomputable def freshSwitchProb (η : ℝ) (ls : List (Fin n → ℝ)) (t : ℕ) : ℝ :=
  ∑ j, ∑ i ∈ univ.erase j, hedgeLaw η ls t j * hedgeLaw η ls (t + 1) i

/-! ### Weights -/

-- The losses of a round inside and beyond the list.
private theorem getD_of_lt {ls : List (Fin n → ℝ)} {t : ℕ} (ht : t < ls.length) :
    ls.getD t 0 = ls[t] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]

private theorem getD_of_le {ls : List (Fin n → ℝ)} {t : ℕ} (ht : ls.length ≤ t) :
    ls.getD t 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none ht, Option.getD_none]


-- The weights before round `t` are positive.
private theorem weights_pos (η : ℝ) (ls : List (Fin n → ℝ)) (t : ℕ) (i : Fin n) :
    0 < weights η (ls.take t) (fun _ => 1) i := by
  rw [weights_apply]; positivity

private theorem total_pos (hn : 0 < n) (η : ℝ) (ls : List (Fin n → ℝ)) (t : ℕ) :
    0 < total (weights η (ls.take t) fun _ => 1) := by
  have hw := weights_pos η ls t
  apply Cslib.MachineLearning.Hedge.total_pos <;> assumption

-- One round multiplies each weight by the corresponding exponential factor.
private theorem weights_succ (η : ℝ) (ls : List (Fin n → ℝ)) (t : ℕ) (i : Fin n) :
    weights η (ls.take (t + 1)) (fun _ => 1) i =
      weights η (ls.take t) (fun _ => 1) i * keepProb η ls t i := by
  rw [weights_apply, weights_apply, keepProb, one_mul, one_mul, ← exp_add]
  congr 1
  by_cases ht : t < ls.length
  · rw [List.take_add_one, getD_of_lt ht, List.getElem?_eq_getElem ht]
    simp only [expertLoss, List.map_append, List.sum_append, Option.toList_some, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil]
    ring
  · push Not at ht
    rw [List.take_of_length_le ht, List.take_of_length_le (by omega), getD_of_le ht]
    simp

-- Normalized exponential weights are nonnegative and sum to one for `n ≥ 1`.
private theorem hedgeLaw_nonneg (η : ℝ) (ls : List (Fin n → ℝ)) (t : ℕ) (i : Fin n) :
    0 ≤ hedgeLaw η ls t i := by
  rw [hedgeLaw, total, ← Convexity.StdSimplex.normalizeWeightsOrZero_eq_div]
  apply Convexity.StdSimplex.normalizeWeightsOrZero_nonneg
  exact fun j => (weights_pos η ls t j).le

private theorem sum_hedgeLaw (hn : 0 < n) (η : ℝ) (ls : List (Fin n → ℝ)) (t : ℕ) :
    ∑ i, hedgeLaw η ls t i = 1 := by
  have h : (∑ i, weights η (ls.take t) (fun _ => 1) i) ≠ 0 := (total_pos hn η ls t).ne'
  simpa only [hedgeLaw, total, Convexity.StdSimplex.normalizeWeightsOrZero_eq_div] using
    Convexity.StdSimplex.sum_normalizeWeightsOrZero h

-- `∑ p_t r_t = W_{t+1} / W_t`.
private theorem sum_hedgeLaw_mul_keep (η : ℝ) (ls : List (Fin n → ℝ)) (t : ℕ) :
    ∑ j, hedgeLaw η ls t j * keepProb η ls t j =
      total (weights η (ls.take (t + 1)) fun _ => 1) /
        total (weights η (ls.take t) fun _ => 1) := by
  simp only [hedgeLaw, total, weights_succ, div_mul_eq_mul_div, ← sum_div]

-- For `η ≥ 0` and nonnegative losses, the probability of keeping an expert is at most `1`.
private theorem keepProb_le_one {η : ℝ} (hη : 0 ≤ η) {ls : List (Fin n → ℝ)} (hnn : Nonneg ls)
    (t : ℕ) (j : Fin n) : keepProb η ls t j ≤ 1 := by
  rw [keepProb, exp_le_one_iff]
  by_cases ht : t < ls.length
  · have := hnn _ (List.getElem_mem ht) j
    rw [getD_of_lt ht]
    nlinarith
  · push Not at ht
    rw [getD_of_le ht]
    simp

/-! ### The law of the learner -/

-- The kernel applied to the law of exponential weights.
private theorem sum_hedgeLaw_mul_kernel (η : ℝ) (ls : List (Fin n → ℝ)) (t : ℕ) (i : Fin n) :
    ∑ j, hedgeLaw η ls t j * dartboardKernel η ls t j i = hedgeLaw η ls (t + 1) i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact i.elim0
  have hW := total_pos hn η ls t
  have hW' := total_pos hn η ls (t + 1)
  have hsum := sum_hedgeLaw_mul_keep η ls t
  have e1 : ∑ j, hedgeLaw η ls t j * (if i = j then keepProb η ls t j else 0) =
      hedgeLaw η ls t i * keepProb η ls t i := by
    simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  have e2 : ∑ j, hedgeLaw η ls t j * ((1 - keepProb η ls t j) * hedgeLaw η ls (t + 1) i) =
      (∑ j, hedgeLaw η ls t j - ∑ j, hedgeLaw η ls t j * keepProb η ls t j) *
        hedgeLaw η ls (t + 1) i := by
    rw [← sum_sub_distrib, sum_mul]
    exact sum_congr rfl fun j _ => by ring
  simp only [dartboardKernel, mul_add, sum_add_distrib]
  rw [e1, e2, sum_hedgeLaw hn, hsum]
  simp only [hedgeLaw, weights_succ]
  field_simp
  ring

/-- **The shrinking dartboard recursion equals the exponential-weights vectors and loss sum for all
real rates and losses, and its rows are probability laws for $n \ge 1$, $\eta \ge 0$ and nonnegative
losses.** Let $\eta$ be real and $\ell_0,\dots,\ell_{T-1}\in\mathbb{R}^n$ be fixed in advance, with
$\ell_t=0$ for $t\ge T$. Write $w_t(i)=e^{-\eta\sum_{s<t}\ell_s(i)}$, $p_t(i)=w_t(i)/\sum_j w_t(j)$
and $r_t(j)=e^{-\eta\ell_t(j)}$. Put $K_t(j,i)=r_t(j)\,[i=j]+(1-r_t(j))\,p_{t+1}(i)$, $\mu_0=p_0$
and $\mu_{t+1}(i)=\sum_j\mu_t(j)K_t(j,i)$. For $n=0$ the vectors are empty. The first two identities
have no sign restrictions:

1. $\mu_t = p_t$ for every $t$;
2. the sum $\sum_{t<T}\sum_i \mu_t(i)\ell_t(i)$ equals the exponential weights loss
   $\sum_{t<T}\sum_i p_t(i)\ell_t(i)$;
3. if $\eta \ge 0$, $n \ge 1$ and $\ell_t(j) \ge 0$ for every $t < T$ and every $j$, then for
   every round $t$ and every expert $j$, $K_t(j, i) \ge 0$ for every $i$ and
   $\sum_i K_t(j, i) = 1$.

Source: the shrinking dartboard sampling rule and the matching marginals and expected loss in its
probabilistic setting are from S. Geulen, B. Vöcking and M. Winkler, *Regret minimization for online
buffering problems using the weighted majority algorithm*, Proceedings of the 23rd Conference on
Learning Theory (COLT), 2010. Item 3 checks that the rows of the matrix model probability
distributions under the stated sign and nonemptiness assumptions. Derived here: the extension of the
identities in items 1 and 2 to arbitrary real rates and losses as identities of finite sums. -/
theorem dartboardLaw_eq_hedgeLaw (η : ℝ) (ls : List (Fin n → ℝ)) :
    (∀ t, dartboardLaw η ls t = hedgeLaw η ls t) ∧
    dartboardLoss η ls = algLoss η ls (fun _ => 1) ∧
    (0 ≤ η → 0 < n → Nonneg ls → ∀ t j,
      (∀ i, 0 ≤ dartboardKernel η ls t j i) ∧ ∑ i, dartboardKernel η ls t j i = 1) := by
  have hlaw : ∀ t, dartboardLaw η ls t = hedgeLaw η ls t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      funext i
      simp only [dartboardLaw, ih]
      exact sum_hedgeLaw_mul_kernel η ls t i
  refine ⟨hlaw, ?_, ?_⟩
  · -- the loss of exponential weights, round by round
    have key : ∀ (ls' : List (Fin n → ℝ)) (w : Fin n → ℝ), algLoss η ls' w =
        ∑ t ∈ range ls'.length, roundLoss (weights η (ls'.take t) w) (ls'.getD t 0) := by
      intro ls'
      induction ls' with
      | nil => intro w; simp [algLoss]
      | cons ℓ ls' ih =>
        intro w
        rw [algLoss, ih, List.length_cons, sum_range_succ']
        simp [weights, add_comm]
    rw [key, dartboardLoss]
    refine sum_congr rfl fun t _ => ?_
    rw [hlaw t, roundLoss, sum_div]
    exact sum_congr rfl fun i _ => by rw [hedgeLaw]; ring
  · intro hη hn hnn t j
    have hr0 : 0 < keepProb η ls t j := exp_pos _
    have hr1 := keepProb_le_one hη hnn t j
    refine ⟨fun i => ?_, ?_⟩
    · simp only [dartboardKernel]
      have := hedgeLaw_nonneg η ls (t + 1) i
      split_ifs <;> nlinarith
    · simp only [dartboardKernel, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte,
        ← mul_sum, sum_hedgeLaw hn]
      ring

/-! ### Few changes -/

-- The off-diagonal sum in closed form.
private theorem switchProb_eq (η : ℝ) (ls : List (Fin n → ℝ)) (t : ℕ) :
    switchProb η ls t = ∑ j, hedgeLaw η ls t j * (1 - keepProb η ls t j) *
      ∑ i ∈ univ.erase j, hedgeLaw η ls (t + 1) i := by
  simp only [switchProb, (dartboardLaw_eq_hedgeLaw η ls).1 t, mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i hi => ?_
  have hij : i ≠ j := ne_of_mem_erase hi
  simp only [dartboardKernel, hij, ↓reduceIte, zero_add]
  ring

/-- **For $n\ge 1$ experts, a rate $\eta\ge 0$ and nonnegative losses fixed in advance, shrinking
dartboard makes at most $\log n+\eta L_i$ changes in expectation for each expert $i$ of total loss
$L_i$.** Let $n\ge 1$, $\eta\ge 0$ and let the nonnegative loss vectors
$\ell_0,\dots,\ell_{T-1}\in\mathbb{R}^n$ be fixed in advance. Write
$w_t(i)=e^{-\eta\sum_{s<t}\ell_s(i)}$, $W_t=\sum_i w_t(i)$ and $p_t=w_t/W_t$. The learner starts
with a draw from $p_0$ and after round $t$ retains expert $j$ without redrawing with probability
$e^{-\eta\ell_t(j)}$, otherwise drawing from $p_{t+1}$. Write $P_t$ for the probability of changing
expert after round $t$, $L_i=\sum_{t<T}\ell_t(i)$ and $\log$ for the natural logarithm. Read $T-1$
as zero when $T=0$. Then:

1. $\sum_{t < T - 1} P_t \le \sum_{t < T - 1} (1 - W_{t+1}/W_t)$;
2. $\sum_{t < T - 1} (1 - W_{t+1}/W_t) \le \log W_0 - \log W_{T-1}$, where $W_0 = n$;
3. $\log W_0 - \log W_{T-1} \le \log n + \eta L_i$ for every expert $i$.

Source: the shrinking dartboard bound on expected changes via redraws is due to S. Geulen, B.
Vöcking and M. Winkler, *Regret minimization for online buffering problems using the weighted
majority algorithm*, Proceedings of the 23rd Conference on Learning Theory (COLT), 2010. Item 1
bounds changes by redraws. Items 2 and 3 express the estimate through the logarithm of the total
weight ratio and the loss of each expert, counting only transitions between the given rounds. -/
theorem switches_le (hn : 0 < n) {η : ℝ} (hη : 0 ≤ η) {ls : List (Fin n → ℝ)} (hnn : Nonneg ls) :
    ∑ t ∈ range (ls.length - 1), switchProb η ls t ≤
      ∑ t ∈ range (ls.length - 1), (1 - total (weights η (ls.take (t + 1)) fun _ => 1) /
        total (weights η (ls.take t) fun _ => 1)) ∧
    ∑ t ∈ range (ls.length - 1), (1 - total (weights η (ls.take (t + 1)) fun _ => 1) /
        total (weights η (ls.take t) fun _ => 1)) ≤
      log (total (weights η (ls.take 0) fun _ => 1)) -
        log (total (weights η (ls.take (ls.length - 1)) fun _ => 1)) ∧
    (total (weights η (ls.take 0) fun _ => 1) = n) ∧
    ∀ i, log (total (weights η (ls.take 0) fun _ => 1)) -
        log (total (weights η (ls.take (ls.length - 1)) fun _ => 1)) ≤
      log n + η * expertLoss i ls := by
  -- each probability of a change is at most `1 - W_{t+1}/W_t`
  have h1 : ∀ t, switchProb η ls t ≤ 1 - total (weights η (ls.take (t + 1)) fun _ => 1) /
      total (weights η (ls.take t) fun _ => 1) := by
    intro t
    rw [switchProb_eq]
    calc ∑ j, hedgeLaw η ls t j * (1 - keepProb η ls t j) *
          ∑ i ∈ univ.erase j, hedgeLaw η ls (t + 1) i
        ≤ ∑ j, hedgeLaw η ls t j * (1 - keepProb η ls t j) := sum_le_sum fun j _ => by
          have hr1 := keepProb_le_one hη hnn t j
          have hle : ∑ i ∈ univ.erase j, hedgeLaw η ls (t + 1) i ≤ 1 := by
            rw [← sum_hedgeLaw hn η ls (t + 1)]
            exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
              fun i _ _ => hedgeLaw_nonneg η ls (t + 1) i
          exact mul_le_of_le_one_right
            (mul_nonneg (hedgeLaw_nonneg η ls t j) (sub_nonneg.2 hr1)) hle
      _ = ∑ j, hedgeLaw η ls t j - ∑ j, hedgeLaw η ls t j * keepProb η ls t j := by
          rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
      _ = _ := by rw [sum_hedgeLaw hn, sum_hedgeLaw_mul_keep]
  -- `1 - x ≤ log (1 / x)` and telescoping
  have h2 : ∀ m, ∑ t ∈ range m, (1 - total (weights η (ls.take (t + 1)) fun _ => 1) /
      total (weights η (ls.take t) fun _ => 1)) ≤
      log (total (weights η (ls.take 0) fun _ => 1)) -
        log (total (weights η (ls.take m) fun _ => 1)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ]
      have hW := total_pos hn η ls m
      have hW' := total_pos hn η ls (m + 1)
      have hlog := one_sub_inv_le_log_of_pos (div_pos hW hW')
      rw [inv_div, log_div hW.ne' hW'.ne'] at hlog
      linarith
  have h0 : total (weights η (ls.take 0) fun _ => 1) = n := by simp [weights, total]
  refine ⟨sum_le_sum fun t _ => h1 t, h2 _, h0, fun i => ?_⟩
  rw [h0]
  have hw := weights_pos η ls (ls.length - 1) i
  have hle : weights η (ls.take (ls.length - 1)) (fun _ => 1) i ≤
      total (weights η (ls.take (ls.length - 1)) fun _ => 1) :=
    single_le_sum (fun j _ => (weights_pos η ls _ j).le) (mem_univ i)
  have hlog := log_le_log hw hle
  rw [weights_apply, one_mul, log_exp] at hlog
  -- the loss of the first `T - 1` rounds is at most the total loss
  have hpart : expertLoss i (ls.take (ls.length - 1)) ≤ expertLoss i ls := by
    conv_rhs => rw [← List.take_append_drop (ls.length - 1) ls]
    simp only [expertLoss, List.map_append, List.sum_append, le_add_iff_nonneg_right]
    exact List.sum_nonneg fun x hx => by
      obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.1 hx
      exact hnn ℓ (List.mem_of_mem_drop hℓ) i
  nlinarith

/-! ### Changes with a price -/

-- For losses in `[0, 1]`, each expert loses at most the number of rounds.
private theorem expertLoss_le_length {ls : List (Fin n → ℝ)} (hb : Bounded ls) (i : Fin n) :
    expertLoss i ls ≤ ls.length := by
  have h := List.sum_le_length_nsmul (ls.map fun ℓ => ℓ i) 1 fun x hx => by
    obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.1 hx
    exact (hb ℓ hℓ i).2
  simpa [expertLoss] using h

/-- **For $n \ge 1$ experts, losses in $[0,1]$ fixed in advance, $\eta>0$ and a price $c\ge0$ per
change, shrinking dartboard satisfies the loss-plus-changes bound; with $n\ge2$, $T\ge1$ and the
stated tuned rate, it satisfies the displayed square-root bound.** Let $n\ge 1$ be the number of
experts, $\eta>0$ the rate, $c\ge 0$ the price per change and $\ell_0,\dots,\ell_{T-1}\in [0,1]^n$
the losses of $T$ rounds fixed in advance. With $p_t(i)\propto e^{-\eta\sum_{s<t}\ell_s(i)}$, the
learner starts with a draw from $p_0$, retains expert $j$ without redrawing after round $t$ with
probability $e^{-\eta\ell_t(j)}$ and otherwise draws from $p_{t+1}$. Let $\mu_t$ be the law of its
expert in round $t$, $P_t$ the probability of a change after round $t$, $L_i=\sum_{t<T}\ell_t(i)$
the loss of expert $i$ and $\log$ the natural logarithm. Read $T-1$ as zero if $T=0$. Then for every
expert $i$:

1. $\sum_{t < T} \sum_j \mu_t(j) \ell_t(j) + c \sum_{t < T - 1} P_t \le L_i + \log n / \eta +
   \eta T / 8 + c (\log n + \eta L_i)$;
2. if $n \ge 2$, $T \ge 1$ and $\eta = \sqrt{\log n / ((c + 1/8) T)}$, then
   $\sum_{t < T} \sum_j \mu_t(j) \ell_t(j) + c \sum_{t < T - 1} P_t \le L_i +
   2 \sqrt{(c + 1/8) T \log n} + c \log n$.

Source: the shrinking dartboard analysis of loss and changes is due to S. Geulen, B. Vöcking and M.
Winkler, *Regret minimization for online buffering problems using the weighted majority algorithm*,
Proceedings of the 23rd Conference on Learning Theory (COLT), 2010. The exponential weights regret
bound $\log n/\eta+\eta T/8$ for losses in $[0,1]$ and $\eta>0$ is from N. Cesa-Bianchi and G.
Lugosi, *Prediction, Learning, and Games*, Cambridge University Press, 2006. Derived here: the
displayed combination for price $c$ and its constants at the stated choice of rate. -/
theorem loss_add_switches_le {η : ℝ} (hη : 0 < η) {ls : List (Fin n → ℝ)} (hb : Bounded ls)
    {c : ℝ} (hc : 0 ≤ c) (i : Fin n) :
    dartboardLoss η ls + c * ∑ t ∈ range (ls.length - 1), switchProb η ls t ≤
        expertLoss i ls + log n / η + η * ls.length / 8 + c * (log n + η * expertLoss i ls) ∧
    (2 ≤ n → 1 ≤ ls.length → η = √(log n / ((c + 1 / 8) * ls.length)) →
      dartboardLoss η ls + c * ∑ t ∈ range (ls.length - 1), switchProb η ls t ≤
        expertLoss i ls + 2 * √((c + 1 / 8) * ls.length * log n) + c * log n) := by
  have hn : 0 < n := Fin.pos i
  have hnn : Nonneg ls := fun ℓ hℓ j => (hb ℓ hℓ j).1
  obtain ⟨h1, h2, -, h3⟩ := switches_le hn hη.le hnn
  have hsw : ∑ t ∈ range (ls.length - 1), switchProb η ls t ≤ log n + η * expertLoss i ls :=
    (h1.trans h2).trans (h3 i)
  have hloss : dartboardLoss η ls ≤ expertLoss i ls + log n / η + η * ls.length / 8 := by
    rw [(dartboardLaw_eq_hedgeLaw η ls).2.1]
    exact algLoss_le_hoeffding hη ls hb i
  have hfirst : dartboardLoss η ls + c * ∑ t ∈ range (ls.length - 1), switchProb η ls t ≤
      expertLoss i ls + log n / η + η * ls.length / 8 + c * (log n + η * expertLoss i ls) := by
    nlinarith [mul_le_mul_of_nonneg_left hsw hc]
  refine ⟨hfirst, fun hn2 hT hηdef => ?_⟩
  set A := log (n : ℝ) with hA
  set B := (c + 1 / 8) * (ls.length : ℝ) with hB
  have hApos : 0 < A := log_pos (by exact_mod_cast hn2)
  have hBpos : 0 < B := mul_pos (by linarith) (by exact_mod_cast hT)
  have hLT := expertLoss_le_length hb i
  have hcLT : c * (A + η * expertLoss i ls) ≤ c * A + c * η * ls.length := by
    nlinarith [mul_le_mul_of_nonneg_left hLT (mul_nonneg hc hη.le)]
  have hsum : A / η + η * ls.length / 8 + c * η * ls.length = 2 * √(B * A) := by
    have hr : √(8 * A / (8 * B)) = η := by
      rw [show 8 * A / (8 * B) = A / B by field_simp]
      exact hηdef.symm
    calc
      _ = hoeffdingBound A (√(8 * A / (8 * B))) (8 * B) := by
        rw [hr, hoeffdingBound, hB]
        ring
      _ = √(8 * B * A / 2) := hoeffdingBound_tuned (by positivity) hApos
      _ = 2 * √(B * A) := by
        rw [show 8 * B * A / 2 = 2 ^ 2 * (B * A) by ring, sqrt_mul (sq_nonneg (2 : ℝ)),
          sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  calc dartboardLoss η ls + c * ∑ t ∈ range (ls.length - 1), switchProb η ls t
      ≤ expertLoss i ls + A / η + η * ls.length / 8 + c * (A + η * expertLoss i ls) := hfirst
    _ ≤ expertLoss i ls + (A / η + η * ls.length / 8 + c * η * ls.length) + c * A := by linarith
    _ = expertLoss i ls + 2 * √((c + 1 / 8) * ls.length * log n) + c * log n := by
      rw [hsum, hB, hA]

/-! ### Comparison with independent draws -/

/-- **The shrinking dartboard off-diagonal sum is at most the independent-draw sum for every real
rate and losses; for $n \ge 1$ and losses equal across experts, both sums have explicit values.**
For any real rate $\eta$ and losses $\ell_0,\dots,\ell_{T-1}\in\mathbb{R}^n$ extended by zero, let
$p_t$ be the normalized exponential weights before round $t$ and $r_t(j)=e^{-\eta\ell_t(j)}$. Write
$P_t=\sum_j p_t(j)(1-r_t(j))\sum_{i\ne j} p_{t+1}(i)$ and $F_t=\sum_j p_t(j)\sum_{i\ne
j}p_{t+1}(i)$. These are finite sums for all real parameters and both are zero for $n=0$. For $n\ge
1$, $\eta\ge 0$ and nonnegative losses fixed in advance, $P_t$ models a change after round $t$ and
$F_t$ a difference between independent draws from $p_t$ and $p_{t+1}$. Then:

1. $P_t \le F_t$ for every round $t$;
2. if $n \ge 1$ and every loss vector $\ell_s$, $s < T$, has equal coordinates, then for every
   round $t$ and every expert $j$, with $\ell_t = 0$ for $t \ge T$,
   $F_t = 1 - 1/n$ and $P_t = (1 - e^{-\eta \ell_t(j)})(1 - 1/n)$.

Source: derived here. -/
theorem switchProb_le_fresh (η : ℝ) (ls : List (Fin n → ℝ)) :
    (∀ t, switchProb η ls t ≤ freshSwitchProb η ls t) ∧
    (0 < n → (∀ ℓ ∈ ls, ∀ i j, ℓ i = ℓ j) → ∀ t j,
      freshSwitchProb η ls t = 1 - 1 / n ∧
      switchProb η ls t = (1 - exp (-η * ls.getD t 0 j)) * (1 - 1 / n)) := by
  refine ⟨fun t => ?_, fun hn heq t j => ?_⟩
  · rw [switchProb_eq, freshSwitchProb]
    refine sum_le_sum fun j _ => ?_
    rw [← mul_sum]
    have hp := hedgeLaw_nonneg η ls t j
    have hs : 0 ≤ ∑ i ∈ univ.erase j, hedgeLaw η ls (t + 1) i :=
      sum_nonneg fun i _ => hedgeLaw_nonneg η ls (t + 1) i
    have hr : 0 < keepProb η ls t j := exp_pos _
    nlinarith [mul_nonneg hp hs]
  · -- equal losses give the uniform law
    have hloss : ∀ s i k, expertLoss i (ls.take s) = expertLoss k (ls.take s) := by
      intro s i k
      simp only [expertLoss]
      congr 1
      exact List.map_congr_left fun ℓ hℓ => heq ℓ (List.mem_of_mem_take hℓ) i k
    have hunif : ∀ s i, hedgeLaw η ls s i = 1 / n := by
      intro s i
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      have htot : total (weights η (ls.take s) fun _ => 1) =
          n * weights η (ls.take s) (fun _ => 1) i := by
        simp only [total, weights_apply, one_mul]
        rw [sum_congr rfl fun k _ => by rw [hloss s k i], sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      rw [hedgeLaw, htot]
      field_simp [(weights_pos η ls s i).ne']
    have hkeep : ∀ k, keepProb η ls t k = keepProb η ls t j := by
      intro k
      simp only [keepProb]
      by_cases ht : t < ls.length
      · rw [getD_of_lt ht, heq _ (List.getElem_mem ht) k j]
      · push Not at ht
        rw [getD_of_le ht]
        rfl
    have hcard : ∀ k : Fin n, ((univ.erase k).card : ℝ) = n - 1 := by
      intro k
      rw [card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin, Nat.cast_sub hn]
      simp
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    refine ⟨?_, ?_⟩
    · simp only [freshSwitchProb, hunif, sum_const, hcard, nsmul_eq_mul, card_univ,
        Fintype.card_fin]
      field_simp
    · rw [switchProb_eq]
      simp only [hunif, hkeep, sum_const, hcard, nsmul_eq_mul, card_univ, Fintype.card_fin]
      rw [keepProb]
      field_simp

end Cslib.MachineLearning.FewSwitchesHedge
