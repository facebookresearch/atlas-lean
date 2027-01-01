/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteProbability
public import MathlibExt.Analysis.SpecialFunctions.SoftmaxEntropy
import MathlibExt.Algebra.Order.BigOperators.WeightedCauchySchwarzEquality

/-!
# Trees of rollouts: texts that share a beginning

To estimate the expected reward of a model one can write independent texts, or write a beginning
once and continue it several times. When does the tree give a more precise estimate for the same
number of tokens, and how should the reward be shared out among the parts of a text?

A text has $H$ parts from a finite set $X$, each drawn from the model given the parts before it;
$Q(w)$ is the expected reward after a beginning $w$, and $\sigma_h^2$ is the mean of
$(Q(w_h) - Q(w_{h-1}))^2$ for a text drawn from the model, the part of the variance of the reward
that the $h$-th part decides. In a tree with branching numbers $b_1, \dots, b_H \ge 1$, every node
of depth $h - 1$ has $b_h$ children drawn independently given the tree above, and $M(w)$ is the mean
reward of the texts below the node $w$.

* `futureValue`: the expected reward $Q(w)$ after a beginning $w$.
* `stageVariance`: the part $\sigma_h^2$ of the variance decided by the $h$-th part.
* `Tree`, `instFintypeTree`, `treeWeight`, `treeMean`: the trees with given branching numbers, their
  probabilities and the mean reward of their leaves.
* `siblingCredit`: the mean of a child minus the mean of its siblings, for a node with $b \ge 2$
  children.
* `Branch`, `branchText`, `branchCredits`: a branch of a tree, its text, and the sum of the credits
  $M(\text{child}) - M(\text{node})$ along it.
* `mean_and_variance`: for finite sets of parts and every $b_h \ge 1$, the probabilities of the
  trees sum to one, $\mathbb{E} M = Q(\emptyset)$,
  $\operatorname{Var} M = \sum_h \sigma_h^2 / (b_1 \cdots b_h)$, and
  $\sum_h \sigma_h^2 = \operatorname{Var} R$.
* `cost_mul_variance_ge`: for every $b_h \ge 1$ and costs $\ell_h > 0$ per part of stage $h$, cost
  times variance is at least $(\sum_h \sqrt{\ell_h}\, \sigma_h)^2$; for positive real numbers $n_h$
  of parts the bound is reached exactly when $\sigma_h / (\sqrt{\ell_h}\, n_h)$ is the same for
  every $h$.
* `split_helps_iff`: for two parts, $m \ge 1$ beginnings, $k \ge 2$ continuations of each, costs
  $\ell_1, \ell_2 > 0$ and $N \ge 1$ independent texts, the tree has the smaller cost times variance
  exactly when $k \sigma_1^2 / \ell_1 < \sigma_2^2 / \ell_2$.
* `sibling_credit_mean`: for a root with $b \ge 2$ children and every later $b_h \ge 1$, the mean of
  the siblings is an unbiased baseline, and with a softmax model at the root the credits give the
  derivative of $Q(\emptyset)$ in the logits.
* `credits_add_up`: for a root with $b \ge 2$ children and every later $b_h \ge 1$, the credit
  $M(\text{child}) - M(\text{root})$ is $1 - 1/b$ times the sibling credit, and along every branch
  of every tree the credits add up to the reward of the text minus $M$.

**Reading.** Let the reward be $0$ or $1$, let the first part of a text (900 tokens) be one of two
parts, each with probability $1/2$, after which the probability of the reward $1$ is $1/2 -
\sqrt{5}/10$ or $1/2 + \sqrt{5}/10$, and let the second part (100 tokens) decide the reward with
that probability. Then $Q(\emptyset) = 1/2$, $\sigma_1^2 = 1/20$, $\sigma_2^2 = 1/5$, and the
variance of the reward is $1/4$. With the costs $900$ and $100$ per part, $N \ge 1$ independent
texts give cost times variance $1000 \cdot 1/4 = 250$, and $m \ge 1$ beginnings with $k \ge 2$
continuations each give $(900 + 100 k)(1/20 + 1/(5k)) = 65 + 180/k + 5k$, which is $125$ for $k =
6$. Neither product depends on $m$ or $N$. Here $125 = (\sqrt{45} + \sqrt{20})^2$ is the lower bound
for every tree, reached by six continuations per beginning, $n_2 = 6 n_1$. Every number of
continuations from $2$ to $35$ helps, and $36$ gives the same product as independent texts. At the
root, the sibling credits are unbiased for the advantages $Q(x) - Q(\emptyset)$ given parts $x$ of
positive probability, and with a softmax model at the root the averaged credits have the derivative
of $Q(\emptyset)$ in the logits as their mean; the credits $M(\text{child}) - M(\text{node})$ add up
along every branch, and at the root their conditional means are $1 - 1/b$ times the advantages.

Not claimed: anything on training, on where to split a text, or on estimates of the $\sigma_h$.

## References

* C. P. Robert and G. Casella, *Monte Carlo Statistical Methods*, 2nd ed., Springer, 2004, §3.2 (not
  read; unverified).
* C. Jin, Z. Allen-Zhu, S. Bubeck and M. I. Jordan, *Is Q-learning Provably Efficient?*, full
  version, arXiv:1807.03765v1, Appendix C: the variance operator `𝕍_h` and the first display of the
  proof of Lemma C.5 (not read; unverified).
* M. G. Azar, I. Osband and R. Munos, *Minimax Regret Bounds for Reinforcement Learning*, ICML 2017,
  PMLR 70; arXiv:1703.05449v2, Section 5, Step 3'-b, and Eq. (26) of the appendix (not read;
  unverified).
* W. G. Cochran, *Sampling Techniques*, 3rd ed., Wiley, 1977, Chapter 10 (not read; unverified).
* Art B. Owen, *Monte Carlo Theory, Methods and Examples*, 2013, chapter 8, §8.4, equations (8.8),
  (8.9), (8.12)–(8.14) (not read; unverified).
* A. Agarwal, S. M. Kakade, J. D. Lee and G. Mahajan, *On the Theory of Policy Gradient Methods:
  Optimality, Approximation, and Distribution Shift*, arXiv:1908.00261v5, equation (10) and Lemma
  C.1; JMLR 22(98) (2021), equation (10) and Lemma 40 (not read; unverified).
* A. Agarwal, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and Algorithms*,
  https://rltheorybook.github.io/rltheorybook_AJKS_V3.pdf, Lemma 12.2 (not read; unverified).
-/

@[expose] public section

open Finset MathlibExt.Probability.FiniteProbability

namespace Cslib.MachineLearning.VerifiableRewards.RolloutTree

universe u

variable {X : Type u} [Fintype X]

/-- **Expected reward after a beginning.** Let $X$ be a finite set of parts of a text. A model
gives, after the parts $w$ written so far, a probability law $\pi(\cdot \mid w)$ on $X$ for the next
part, and $R$ gives a real reward to every finite sequence of parts. With $n$ parts to go, the
expected reward is $Q_0 = R(\emptyset)$ and
$Q_{n+1} = \sum_{x \in X} \pi(x \mid \emptyset)\, Q_n(\pi_x, R_x)$, where
$\pi_x(\cdot \mid w) = \pi(\cdot \mid x w)$ and $R_x(w) = R(x w)$ are the model and the reward
continued after the first part $x$: the mean reward of a text of $n$ parts drawn from the model,
each part after the parts before it. For a beginning $w$ and $H$ parts in all, $Q(w)$ is this number
with $H - |w|$ parts to go for the model and reward continued after $w$.

Source: introduced here. -/
noncomputable def futureValue : ℕ → (List X → PMF X) → (List X → ℝ) → ℝ
  | 0, _, R => R []
  | n + 1, q, R => ∑ a, (q [] a).toReal *
      futureValue n (fun w ↦ q (a :: w)) (fun w ↦ R (a :: w))

/-- **The part of the variance decided by a stage.** Let $X$ be a finite set of parts, $\pi$ a model
giving after the parts $w$ written so far a probability law $\pi(\cdot \mid w)$ on $X$, and $R$ a
real reward of finite sequences of parts. For $n$ parts in all, let $Q$ be the expected reward after
a beginning, with the other parts drawn from the model. For $h = 1, \dots, n$, the number
$\sigma_h^2$ is the mean, over the beginnings $w$ of $h - 1$ parts of a text drawn from the model,
of $\sum_{x \in X} \pi(x \mid w) (Q(w x) - Q(w))^2$, that is the mean of $(Q(w_h) - Q(w_{h-1}))^2$.
It is computed by recursion on the first part:
$\sigma_1^2 = \sum_x \pi(x \mid \emptyset) (Q(x) - Q(\emptyset))^2$, and $\sigma_{h+1}^2$ is
$\sum_x \pi(x \mid \emptyset)$ times the number $\sigma_h^2$ of the model and reward continued after
$x$, with $n - 1$ parts. The arguments are $n$ and $h - 1$; the number is $0$ when $n = 0$ or
$h > n$.

Source: introduced here. -/
noncomputable def stageVariance : ℕ → ℕ → (List X → PMF X) → (List X → ℝ) → ℝ
  | 0, _, _, _ => 0
  | n + 1, 0, q, R => ∑ a, (q [] a).toReal *
      (futureValue n (fun w ↦ q (a :: w)) (fun w ↦ R (a :: w)) - futureValue (n + 1) q R) ^ 2
  | n + 1, k + 1, q, R => ∑ a, (q [] a).toReal *
      stageVariance n k (fun w ↦ q (a :: w)) (fun w ↦ R (a :: w))

/-- **Trees with given branching numbers.** For a set $X$ of parts and integers $b_1, \dots, b_H$, a
tree has a root with $b_1$ children, each labelled by a part, and every node of depth $h - 1$ has
$b_h$ children labelled by parts: a tree with the branching numbers $b_1 :: bs$ is a family, indexed
by $i < b_1$, of a part and a tree with the branching numbers $bs$.

Source: introduced here. -/
@[reducible] def Tree (X : Type u) : List ℕ → Type u
  | [] => PUnit.{u + 1}
  | b :: bs => Fin b → X × Tree X bs

/-- **There are finitely many trees.** For a finite set of parts and given branching numbers, the
set of trees is finite.

Source: introduced here. -/
instance instFintypeTree : (bs : List ℕ) → Fintype (Tree X bs)
  | [] => inferInstanceAs (Fintype PUnit.{u + 1})
  | b :: bs =>
    letI : Fintype (Tree X bs) := instFintypeTree bs
    inferInstanceAs (Fintype (Fin b → X × Tree X bs))

/-- **The probability of a tree.** Let $X$ be a finite set of parts and $\pi$ a model giving, after
the parts $w$ written so far, a probability law $\pi(\cdot \mid w)$ on $X$. For branching numbers
$b_1, \dots, b_H$, the probability of a tree is the product, over its nodes $w x$ other than the
root, of $\pi(x \mid w)$: the root has $b_1$ children whose parts are drawn independently from
$\pi(\cdot \mid \emptyset)$, and below each child $x$ the tree is drawn in the same way with the
model continued after $x$. It is $1$ for the tree of no level.

Source: introduced here. -/
noncomputable def treeWeight : (bs : List ℕ) → (List X → PMF X) → Tree X bs → ℝ
  | [], _, _ => 1
  | _ :: bs, q, τ => ∏ i, (q [] (τ i).1).toReal * treeWeight bs (fun w ↦ q ((τ i).1 :: w)) (τ i).2

/-- **The mean reward of the leaves of a tree.** For a real reward $R$ of finite sequences of parts
and a tree with branching numbers $b_1, \dots, b_H$, the mean reward is $R(\emptyset)$ for the tree
of no level, and otherwise $M = \frac{1}{b_1} \sum_{i < b_1} M_i$, where $M_i$ is the mean reward of
the subtree below the $i$-th child $x_i$, with the reward $R_{x_i}(w) = R(x_i w)$. For
$b_1, \dots, b_H \ge 1$ it is the mean of $R$ over the $b_1 \cdots b_H$ texts at the leaves; if some
$b_h$ is $0$ it is $0$, by the convention $y / 0 = 0$.

Source: introduced here. -/
noncomputable def treeMean : (bs : List ℕ) → (List X → ℝ) → Tree X bs → ℝ
  | [], R, _ => R []
  | b :: bs, R, τ => (∑ i, treeMean bs (fun w ↦ R ((τ i).1 :: w)) (τ i).2) / b

/-- **The sibling credit.** For a real reward $R$ of finite sequences of parts and a tree whose root
has $b$ children $x_1, \dots, x_b$, let $M_j$ be the mean reward of the subtree below the $j$-th
child, with the reward $R_{x_j}(w) = R(x_j w)$. The credit of the child $i$ is
$C_i = M_i - \frac{1}{b - 1} \sum_{j \ne i} M_j$: its mean minus the mean of its siblings. For
$b = 1$ it is $M_1$, by the convention $y / 0 = 0$.

Source: introduced here. -/
noncomputable def siblingCredit (b : ℕ) (bs : List ℕ) (R : List X → ℝ) (τ : Tree X (b :: bs))
    (i : Fin b) : ℝ :=
  treeMean bs (fun w ↦ R ((τ i).1 :: w)) (τ i).2 -
    (∑ j ∈ univ.erase i, treeMean bs (fun w ↦ R ((τ j).1 :: w)) (τ j).2) / (b - 1)

/-- **Branches of a tree.** For branching numbers $b_1, \dots, b_H$, a branch is a choice of one
child at each level: an index $i_1 < b_1$, then $i_2 < b_2$, and so on.

Source: introduced here. -/
def Branch : List ℕ → Type
  | [] => PUnit
  | b :: bs => Fin b × Branch bs

/-- **The text of a branch.** For a tree with branching numbers $b_1, \dots, b_H$ and a branch, the
text of the branch is the sequence of the parts of the nodes along it, from the root to a leaf.

Source: introduced here. -/
def branchText : (bs : List ℕ) → Tree X bs → Branch bs → List X
  | [], _, _ => []
  | _ :: bs, τ, p => (τ p.1).1 :: branchText bs (τ p.1).2 p.2

/-- **The credits along a branch.** For a real reward $R$ of finite sequences of parts, a tree with
branching numbers $b_1, \dots, b_H$ and a branch $w_0 = \emptyset, w_1, \dots, w_H$ from the root to
a leaf, the sum $\sum_{h=1}^{H} (M(w_h) - M(w_{h-1}))$, where $M(w)$ is the mean reward of the texts
below the node $w$.

Source: introduced here. -/
noncomputable def branchCredits : (bs : List ℕ) → (List X → ℝ) → Tree X bs → Branch bs → ℝ
  | [], _, _, _ => 0
  | b :: bs, R, τ, p =>
    (treeMean bs (fun w ↦ R ((τ p.1).1 :: w)) (τ p.1).2 - treeMean (b :: bs) R τ) +
      branchCredits bs (fun w ↦ R ((τ p.1).1 :: w)) (τ p.1).2 p.2

/-! ### The law of the tree -/

omit [Fintype X] in
-- A weight of trees is nonnegative.
private theorem treeWeight_nonneg : (bs : List ℕ) → (q : List X → PMF X) → (τ : Tree X bs) →
    0 ≤ treeWeight bs q τ
  | [], _, _ => zero_le_one
  | _ :: bs, _, τ => prod_nonneg fun i _ ↦
      mul_nonneg ENNReal.toReal_nonneg (treeWeight_nonneg bs _ (τ i).2)

-- The weight of a branch below the root: the probability of its first part times the weight of
-- the subtree below it.
private noncomputable def branchWeight (bs : List ℕ) (q : List X → PMF X) (y : X × Tree X bs) :
    ℝ :=
  (q [] y.1).toReal * treeWeight bs (fun w ↦ q (y.1 :: w)) y.2

-- The weights of trees sum to one.
private theorem sum_treeWeight : (bs : List ℕ) → (q : List X → PMF X) →
    ∑ τ, treeWeight bs q τ = 1
  | [], _ => by simp [treeWeight]
  | b :: bs, q => by
    have hp : ∑ y, branchWeight bs q y = 1 := by
      rw [Fintype.sum_prod_type]
      simp only [branchWeight, ← mul_sum, sum_treeWeight bs, mul_one]
      exact sum_toReal_eq_one (q [])
    exact sum_pi_prod_eq_one hp

omit [Fintype X] in
-- The mean of the tree below a branch.
private noncomputable def branchMean (bs : List ℕ) (R : List X → ℝ) (y : X × Tree X bs) : ℝ :=
  treeMean bs (fun w ↦ R (y.1 :: w)) y.2

-- The weights of the branches below the root sum to one.
private theorem sum_branchWeight (bs : List ℕ) (q : List X → PMF X) :
    ∑ y, branchWeight bs q y = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [branchWeight, ← mul_sum, sum_treeWeight bs, mul_one]
  exact sum_toReal_eq_one (q [])

-- The mean of a tree with positive branching numbers is the expected reward.
private theorem expectation_treeMean : (bs : List ℕ) → (∀ b ∈ bs, 0 < b) →
    (q : List X → PMF X) → (R : List X → ℝ) →
    expectation (treeWeight bs q) (treeMean bs R) = futureValue bs.length q R
  | [], _, q, R => by simp [expectation, treeWeight, treeMean, futureValue]
  | b :: bs, hbs, q, R => by
    have hb : (0 : ℝ) < b := by exact_mod_cast hbs b (by simp)
    have hbs' : ∀ c ∈ bs, 0 < c := fun c hc ↦ hbs c (by simp [hc])
    have hp := sum_branchWeight bs q
    change expectation (fun τ : Fin b → X × Tree X bs ↦ ∏ i, branchWeight bs q (τ i))
      (fun τ ↦ (∑ i, branchMean bs R (τ i)) / b) = _
    have hf : (fun τ : Fin b → X × Tree X bs ↦ (∑ i, branchMean bs R (τ i)) / b) =
        fun τ ↦ (1 / b) * ∑ i, branchMean bs R (τ i) := by
      funext τ; ring
    rw [hf, expectation_const_mul, expectation_sum]
    simp only [expectation_pi_eval hp, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [expectation, Fintype.sum_prod_type]
    simp only [branchWeight, branchMean, mul_assoc, ← mul_sum]
    have h := fun a ↦ expectation_treeMean bs hbs' (fun w ↦ q (a :: w)) (fun w ↦ R (a :: w))
    simp only [expectation] at h
    simp only [h, List.length_cons, futureValue]
    field_simp

-- The mean of the branch mean below the root is the expected reward.
private theorem expectation_branchMean (bs : List ℕ) (hbs : ∀ b ∈ bs, 0 < b)
    (q : List X → PMF X) (R : List X → ℝ) :
    expectation (branchWeight bs q) (branchMean bs R) = futureValue (bs.length + 1) q R := by
  rw [expectation, Fintype.sum_prod_type]
  simp only [branchWeight, branchMean, mul_assoc, ← mul_sum]
  have h := fun a ↦ expectation_treeMean bs hbs (fun w ↦ q (a :: w)) (fun w ↦ R (a :: w))
  simp only [expectation] at h
  simp only [h, futureValue]

/-! ### Variance of a mean of independent draws -/

-- Under the weight of independent draws, the variance of the mean of `b > 0` draws is the
-- variance of one draw divided by `b`.
private theorem variance_pi_mean {Y : Type*} [Fintype Y] {p : Y → ℝ} (hp : ∑ y, p y = 1)
    (g : Y → ℝ) {b : ℕ} (hb : 0 < b) :
    variance (fun τ : Fin b → Y ↦ ∏ i, p (τ i)) (fun τ ↦ (∑ i, g (τ i)) / b) =
      variance p g / b := by
  have hP := sum_pi_prod_eq_one (ι := Fin b) hp
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hf : (fun τ : Fin b → Y ↦ (∑ i, g (τ i)) / b) =
      fun τ ↦ ∑ i ∈ univ, (1 / b) * (fun i (τ : Fin b → Y) ↦ g (τ i)) i τ := by
    funext τ; rw [← mul_sum]; ring
  rw [← covariance_self, hf, covariance_sum_mul_sum]
  have hcov : ∀ i j : Fin b, covariance (fun τ : Fin b → Y ↦ ∏ k, p (τ k))
      (fun τ ↦ g (τ i)) (fun τ ↦ g (τ j)) = if i = j then variance p g else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      rw [covariance_self, variance, expectation_pi_eval hp,
        expectation_pi_eval hp i (fun y ↦ (g y - expectation p g) ^ 2), variance]
    · simp only [hij, ite_false]
      rw [covariance_eq_sub hP, expectation_pi_eval_mul_eval hp hij,
        expectation_pi_eval hp, expectation_pi_eval hp, sub_self]
  simp only [hcov, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

-- With weights of total one, the mean square deviation from a constant is the variance plus the
-- squared distance of the mean from the constant.
private theorem sum_mul_sub_sq {Y : Type*} [Fintype Y] {p : Y → ℝ} (hp : ∑ y, p y = 1)
    (g : Y → ℝ) (c : ℝ) :
    ∑ y, p y * (g y - c) ^ 2 = variance p g + (expectation p g - c) ^ 2 := by
  have h : ∀ y, p y * (g y - c) ^ 2 = p y * (g y - expectation p g) ^ 2 +
      2 * (expectation p g - c) * (p y * g y) - 2 * (expectation p g - c) *
        expectation p g * p y + (expectation p g - c) ^ 2 * p y := by
    intro y; ring
  simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, hp]
  rw [variance, expectation]
  simp only [expectation]
  ring

-- The variance of the branch mean below the root: the mean variance of the subtrees plus the
-- variance of the expected reward after the first part.
private theorem variance_branchMean (bs : List ℕ) (hbs : ∀ b ∈ bs, 0 < b) (q : List X → PMF X)
    (R : List X → ℝ) :
    variance (branchWeight bs q) (branchMean bs R) =
      ∑ a, (q [] a).toReal * variance (treeWeight bs (fun w ↦ q (a :: w)))
        (treeMean bs (fun w ↦ R (a :: w))) + stageVariance (bs.length + 1) 0 q R := by
  rw [variance, expectation_branchMean bs hbs q R, expectation, Fintype.sum_prod_type]
  simp only [branchWeight, branchMean, mul_assoc, ← mul_sum]
  have h : ∀ a, ∑ t, treeWeight bs (fun w ↦ q (a :: w)) t *
      (treeMean bs (fun w ↦ R (a :: w)) t - futureValue (bs.length + 1) q R) ^ 2 =
      variance (treeWeight bs (fun w ↦ q (a :: w))) (treeMean bs (fun w ↦ R (a :: w))) +
        (futureValue bs.length (fun w ↦ q (a :: w)) (fun w ↦ R (a :: w)) -
          futureValue (bs.length + 1) q R) ^ 2 := by
    intro a
    rw [sum_mul_sub_sq (sum_treeWeight bs _),
      expectation_treeMean bs hbs (fun w ↦ q (a :: w)) (fun w ↦ R (a :: w))]
  simp only [h, mul_add, sum_add_distrib, stageVariance]

-- The variance of the mean of a tree with positive branching numbers, as a sum over the stages.
private theorem variance_treeMean : (bs : List ℕ) → (∀ b ∈ bs, 0 < b) →
    (q : List X → PMF X) → (R : List X → ℝ) →
    variance (treeWeight bs q) (treeMean bs R) =
      ∑ h ∈ range bs.length, stageVariance bs.length h q R / ((bs.take (h + 1)).prod : ℝ)
  | [], _, q, R => by
    simp [variance, expectation, treeWeight, treeMean]
  | b :: bs, hbs, q, R => by
    have hb : 0 < b := hbs b (by simp)
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    have hbs' : ∀ c ∈ bs, 0 < c := fun c hc ↦ hbs c (by simp [hc])
    have hp := sum_branchWeight bs q
    change variance (fun τ : Fin b → X × Tree X bs ↦ ∏ i, branchWeight bs q (τ i))
      (fun τ ↦ (∑ i, branchMean bs R (τ i)) / b) = _
    rw [variance_pi_mean hp _ hb, variance_branchMean bs hbs' q R]
    simp only [variance_treeMean bs hbs', mul_sum, List.length_cons]
    rw [sum_comm, sum_range_succ']
    simp only [List.take_succ_cons, List.prod_cons, List.take_zero, List.prod_nil, mul_one,
      Nat.cast_mul, stageVariance]
    rw [add_div, sum_div]
    congr 1
    refine sum_congr rfl fun h _ ↦ ?_
    simp only [mul_div_assoc']
    rw [← sum_div, div_div, mul_comm]

omit [Fintype X] in
-- The part of the variance decided by a stage is nonnegative.
private theorem stageVariance_nonneg [Fintype X] : (n k : ℕ) → (q : List X → PMF X) →
    (R : List X → ℝ) → 0 ≤ stageVariance n k q R
  | 0, _, _, _ => le_rfl
  | _ + 1, 0, _, _ => sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  | n + 1, k + 1, _, _ => sum_nonneg fun _ _ ↦
      mul_nonneg ENNReal.toReal_nonneg (stageVariance_nonneg n k _ _)

-- Cauchy–Schwarz for cost times variance, with its equality case, for positive real numbers of
-- parts.
private theorem cost_mul_sum_ge {H : ℕ} (ℓ s n : Fin H → ℝ) (hℓ : ∀ h, 0 < ℓ h)
    (hs : ∀ h, 0 ≤ s h) (hn : ∀ h, 0 < n h) :
    (∑ h, √(ℓ h) * √(s h)) ^ 2 ≤ (∑ h, ℓ h * n h) * ∑ h, s h / n h ∧
      ((∑ h, ℓ h * n h) * ∑ h, s h / n h = (∑ h, √(ℓ h) * √(s h)) ^ 2 ↔
        ∃ c : ℝ, ∀ h, √(s h) = c * √(ℓ h) * n h) := by
  set a : Fin H → ℝ := fun h ↦ √(ℓ h) * √(s h) with ha
  have ha0 : ∀ h, 0 ≤ a h := fun h ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsq : ∀ h, a h ^ 2 = ℓ h * s h := fun h ↦ by
    rw [ha, mul_pow, Real.sq_sqrt (hℓ h).le, Real.sq_sqrt (hs h)]
  by_cases hS : ∑ h, a h = 0
  · -- every stage decides nothing
    have ha' : ∀ h, a h = 0 := fun h ↦ (sum_eq_zero_iff_of_nonneg fun h _ ↦ ha0 h).1 hS h (by simp)
    have hs0 : ∀ h, s h = 0 := fun h ↦ by
      have h0 : ℓ h * s h = 0 := by rw [← hsq h, ha' h]; ring
      exact (mul_eq_zero.1 h0).resolve_left (hℓ h).ne'
    rw [hS]
    simp only [hs0, zero_div, sum_const_zero, mul_zero, Real.sqrt_zero]
    exact ⟨by norm_num, ⟨fun _ ↦ ⟨0, fun h ↦ by ring⟩, fun _ ↦ by ring⟩⟩
  have hSpos : 0 < ∑ h, a h := lt_of_le_of_ne (sum_nonneg fun h _ ↦ ha0 h) (Ne.symm hS)
  have hne : Nonempty (Fin H) := by
    by_contra hE
    rw [not_nonempty_iff] at hE
    exact hS (by simp)
  set L := ∑ h, ℓ h * n h with hL
  have hLpos : 0 < L := sum_pos (fun h _ ↦ mul_pos (hℓ h) (hn h)) univ_nonempty
  set η : Fin H → ℝ := fun h ↦ ℓ h * n h / L with hη
  have hηpos : ∀ h, η h > 0 := fun h ↦ div_pos (mul_pos (hℓ h) (hn h)) hLpos
  have hηsum : ∑ h, η h = 1 := by rw [hη, ← sum_div, div_self hLpos.ne']
  have habs : ∀ h, |a h| = a h := fun h ↦ abs_of_nonneg (ha0 h)
  have hdiv : ∑ h, a h ^ 2 / η h = L * ∑ h, s h / n h := by
    rw [mul_sum]
    refine sum_congr rfl fun h _ ↦ ?_
    rw [hsq, hη]
    have := (hℓ h).ne'
    have := (hn h).ne'
    field_simp
  obtain ⟨h1, h2⟩ := Finset.sq_sum_abs_le_sum_sq_div_and_eq_iff a η hηpos hηsum.le
    (by simpa only [habs] using hSpos)
  simp only [habs, hdiv] at h1 h2
  refine ⟨h1, ?_⟩
  rw [h2]
  have hl2 : ∀ h, √(ℓ h) * √(ℓ h) = ℓ h := fun h ↦ Real.mul_self_sqrt (hℓ h).le
  constructor
  · intro hh
    refine ⟨(∑ h, a h) / L, fun h ↦ ?_⟩
    have e := hh h
    simp only [hη, ha] at e
    simp only [ha] at hS
    rw [div_eq_div_iff hLpos.ne' hS] at e
    have hsl : √(ℓ h) ≠ 0 := (Real.sqrt_pos.2 (hℓ h)).ne'
    apply mul_left_cancel₀ hsl
    simp only [ha]
    rw [show √(ℓ h) * ((∑ h, √(ℓ h) * √(s h)) / L * √(ℓ h) * n h) =
      (√(ℓ h) * √(ℓ h)) * n h * (∑ h, √(ℓ h) * √(s h)) / L by ring, hl2 h, e]
    field_simp
  · rintro ⟨c, hc⟩ h
    have hS' : ∑ h, a h = c * L := by
      rw [hL, mul_sum]
      refine sum_congr rfl fun h _ ↦ ?_
      simp only [ha]
      rw [hc h, show √(ℓ h) * (c * √(ℓ h) * n h) = c * ((√(ℓ h) * √(ℓ h)) * n h) by ring, hl2 h]
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hS'
      exact hS hS'
    rw [hS']
    simp only [hη, ha]
    rw [hc h, show √(ℓ h) * (c * √(ℓ h) * n h) = c * ((√(ℓ h) * √(ℓ h)) * n h) by ring, hl2 h]
    field_simp

/-! ### Credits -/

-- The probability that a branch begins with the part `a`.
private theorem expectation_branch_ind [DecidableEq X] (bs : List ℕ) (q : List X → PMF X)
    (a : X) :
    expectation (branchWeight bs q) (fun y ↦ if y.1 = a then 1 else 0) = (q [] a).toReal := by
  rw [expectation, Fintype.sum_prod_type]
  simp only [branchWeight, mul_ite, mul_one, mul_zero]
  rw [sum_eq_single a (fun x _ hx ↦ by simp [hx]) (by simp)]
  simp only [ite_true, ← mul_sum, sum_treeWeight bs, mul_one]

-- The branch mean on the event that the branch begins with the part `a`.
private theorem expectation_branch_ind_mul (bs : List ℕ) (hbs : ∀ b ∈ bs, 0 < b) [DecidableEq X]
    (q : List X → PMF X) (R : List X → ℝ) (a : X) :
    expectation (branchWeight bs q) (fun y ↦ (if y.1 = a then 1 else 0) * branchMean bs R y) =
      (q [] a).toReal * futureValue bs.length (fun w ↦ q (a :: w)) (fun w ↦ R (a :: w)) := by
  rw [expectation, Fintype.sum_prod_type]
  simp only [branchWeight, branchMean, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [sum_eq_single a (fun x _ hx ↦ by simp [hx]) (by simp)]
  simp only [ite_true, mul_assoc, ← mul_sum]
  have h := expectation_treeMean bs hbs (fun w ↦ q (a :: w)) (fun w ↦ R (a :: w))
  simp only [expectation] at h
  rw [h]

-- The sibling credit on the event that the child `i` begins with the part `a`.
private theorem expectation_siblingCredit_ind [DecidableEq X] (q : List X → PMF X)
    (R : List X → ℝ) {b : ℕ} (hb : 2 ≤ b) (bs : List ℕ) (hbs : ∀ c ∈ bs, 0 < c) (i : Fin b)
    (a : X) :
    expectation (treeWeight (b :: bs) q)
        (fun τ ↦ if (τ i).1 = a then siblingCredit b bs R τ i else 0) =
      (q [] a).toReal * (futureValue bs.length (fun w ↦ q (a :: w)) (fun w ↦ R (a :: w)) -
        futureValue (bs.length + 1) q R) := by
  have hp := sum_branchWeight bs q
  have hb1 : ((b : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  set ind : X × Tree X bs → ℝ := fun y ↦ if y.1 = a then 1 else 0 with hind
  change expectation (fun τ : Fin b → X × Tree X bs ↦ ∏ k, branchWeight bs q (τ k))
    (fun τ ↦ if (τ i).1 = a then branchMean bs R (τ i) -
      (∑ j ∈ univ.erase i, branchMean bs R (τ j)) / (b - 1) else 0) = _
  have hf : (fun τ : Fin b → X × Tree X bs ↦ if (τ i).1 = a then branchMean bs R (τ i) -
      (∑ j ∈ univ.erase i, branchMean bs R (τ j)) / (b - 1) else 0) =
      fun τ ↦ ind (τ i) * branchMean bs R (τ i) -
        (1 / ((b : ℝ) - 1)) * ∑ j ∈ univ.erase i, ind (τ i) * branchMean bs R (τ j) := by
    funext τ
    simp only [hind]
    split_ifs <;> simp [div_eq_inv_mul]
  rw [hf, expectation_sub, expectation_const_mul, expectation_sum,
    expectation_pi_eval hp i (fun y ↦ ind y * branchMean bs R y),
    sum_congr rfl fun j hj ↦ expectation_pi_eval_mul_eval hp (Ne.symm (ne_of_mem_erase hj))
      ind (branchMean bs R),
    expectation_branch_ind_mul bs hbs q R a, expectation_branch_ind bs q a,
    expectation_branchMean bs hbs q R, sum_const, card_erase_of_mem (mem_univ i), card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
  field_simp

-- The sibling credit has mean zero.
private theorem expectation_siblingCredit (q : List X → PMF X) (R : List X → ℝ) {b : ℕ}
    (hb : 2 ≤ b) (bs : List ℕ) (i : Fin b) :
    expectation (treeWeight (b :: bs) q) (fun τ ↦ siblingCredit b bs R τ i) = 0 := by
  have hp := sum_branchWeight bs q
  have hb1 : ((b : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  change expectation (fun τ : Fin b → X × Tree X bs ↦ ∏ k, branchWeight bs q (τ k))
    (fun τ ↦ branchMean bs R (τ i) - (∑ j ∈ univ.erase i, branchMean bs R (τ j)) / (b - 1)) = 0
  have hf : (fun τ : Fin b → X × Tree X bs ↦ branchMean bs R (τ i) -
      (∑ j ∈ univ.erase i, branchMean bs R (τ j)) / (b - 1)) =
      fun τ ↦ branchMean bs R (τ i) -
        (1 / ((b : ℝ) - 1)) * ∑ j ∈ univ.erase i, branchMean bs R (τ j) := by
    funext τ
    rw [div_eq_inv_mul, one_div]
  rw [hf, expectation_sub, expectation_const_mul, expectation_sum, expectation_pi_eval hp,
    sum_congr rfl fun j _ ↦ expectation_pi_eval hp j (branchMean bs R), sum_const,
    card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
  field_simp
  ring

/-- **For finite sets of parts and branching numbers $b_1, \dots, b_H \ge 1$, the mean reward $M$ of
a tree of rollouts is unbiased and has variance $\sum_h \sigma_h^2 / (b_1 \cdots b_h)$, where the
$\sigma_h^2$, the parts of the variance of the reward decided by the stages, add up to the variance
of the reward.** Let $X$ be a finite set of parts of a text and $H \ge 0$ an integer. A model gives,
after the parts $w = (w_1, \dots, w_t)$ written so far, a probability law $\pi(\cdot \mid w)$ on $X$
for the next part, and $R(x)$ is a real reward for every text $x = (x_1, \dots, x_H)$ of $H$ parts.
Let $Q(w)$ be the expected reward of a text that begins with $w$ and whose other parts are drawn
from the model, each after the parts before it, and let $\sigma_h^2$, for $h = 1, \dots, H$, be the
mean of $(Q(w_h) - Q(w_{h-1}))^2$, where $w_h$ is the beginning of $h$ parts of a text drawn from
the model: the part of the variance of the reward that the $h$-th part decides. For integers
$b_1, \dots, b_H \ge 1$, the tree with these branching numbers is drawn as follows: the root has
$b_1$ children, and every node $w$ of depth $h - 1$ has $b_h$ children $w x$, whose parts $x$ are
drawn independently from $\pi(\cdot \mid w)$ given the tree above $w$; its $b_1 \cdots b_H$ leaves
are texts. $M(w)$ is the mean reward of the texts below a node $w$, and $M = M(\emptyset)$ the mean
reward of all the leaves. Then:

1. the probabilities of the trees are nonnegative and sum to one;
2. $\mathbb{E}\, M = Q(\emptyset)$;
3. $\operatorname{Var} M = \sum_{h=1}^{H} \sigma_h^2 / (b_1 \cdots b_h)$;
4. $\sum_{h=1}^{H} \sigma_h^2 = \operatorname{Var} R$, the variance of the reward of one text drawn
   from the model (the tree with $b_1 = \cdots = b_H = 1$).

Source: derived here, except for the following cases. For $b_2 = \cdots = b_H = 1$ ($b_1$
independent texts), items 3 and 4 give the variance $\operatorname{Var} R / b_1$ of the mean of
$b_1$ independent rewards of texts drawn from the model, the Monte Carlo variance for mutually
independent draws with a common law and a square-integrable integrand: C. P. Robert and G. Casella,
*Monte Carlo Statistical Methods*, 2nd ed., Springer, 2004, §3.2 (not read; unverified). For $H = 2$
and $H = 3$, items 2 and 3 are also the case of infinite populations of the mean and the variance of
two-stage and three-stage sampling with units of equal size: W. G. Cochran, *Sampling Techniques*,
3rd ed., Wiley, 1977, Chapter 10 (not read; unverified). Item 4 also follows, after a change of
variables (not formalized) in which the states are the beginnings, there is one action, and the
reward $R$, moved into $[0, 1]$ by an affine change that scales both sides of item 4 by the same
factor, is paid at an added last stage, from: C. Jin, Z. Allen-Zhu, S. Bubeck and M. I. Jordan, *Is
Q-learning Provably Efficient?*, full version, arXiv:1807.03765v1, Appendix C: the variance operator
in its Notation and the first display of the proof of Lemma C.5, which state, for an episodic Markov
decision process with stage-dependent transitions, a fixed policy and an initial state, and with the
stages numbered $1, \dots, H$, this identity and the bound $H^2$ (not read; unverified); and M. G.
Azar, I. Osband and R. Munos, *Minimax Regret Bounds for Reinforcement Learning*, ICML 2017, PMLR 70
(published version, not read); arXiv:1703.05449v2: Section 5, Step 3'-b, which states the identity
and the bound $H^2$, and Eq. (26) of the appendix, which states the identity from a stage $h$ on;
both are for transitions that do not depend on the stage and refer to other works for the proof (not
read; unverified). For $H = 2$, item 4 also follows from the decomposition of a variance into the
mean variance within strata and the variance between strata, with the first part as the stratum (not
formalized): Art B. Owen, *Monte Carlo Theory, Methods and Examples*, 2013, chapter 8, §8.4,
equations (8.8), (8.9), (8.12)–(8.14), on the variance of the stratified mean, the within/between
decomposition and proportional allocation (not read; unverified). -/
theorem mean_and_variance (q : List X → PMF X) (R : List X → ℝ) (bs : List ℕ)
    (hbs : ∀ b ∈ bs, 0 < b) :
    (∀ τ, 0 ≤ treeWeight bs q τ) ∧ ∑ τ, treeWeight bs q τ = 1 ∧
    expectation (treeWeight bs q) (treeMean bs R) = futureValue bs.length q R ∧
    variance (treeWeight bs q) (treeMean bs R) =
      ∑ h : Fin bs.length, stageVariance bs.length h q R / ((bs.take (h + 1)).prod : ℝ) ∧
    ∑ h : Fin bs.length, stageVariance bs.length h q R =
      variance (treeWeight (List.replicate bs.length 1) q)
        (treeMean (List.replicate bs.length 1) R) := by
  refine ⟨treeWeight_nonneg bs q, sum_treeWeight bs q, expectation_treeMean bs hbs q R, ?_, ?_⟩
  · rw [variance_treeMean bs hbs q R,
      Fin.sum_univ_eq_sum_range (fun h ↦ stageVariance bs.length h q R /
        ((bs.take (h + 1)).prod : ℝ))]
  · have h := variance_treeMean (List.replicate bs.length 1) (by simp) q R
    simp only [List.length_replicate, List.take_replicate, List.prod_replicate, one_pow,
      Nat.cast_one, div_one] at h
    rw [h, Fin.sum_univ_eq_sum_range (fun h ↦ stageVariance bs.length h q R)]

/-- **For finite sets of parts, branching numbers $b_1, \dots, b_H \ge 1$ and costs $\ell_h > 0$ per
part written at stage $h$, cost times variance of the mean reward of a tree is at least
$(\sum_h \sqrt{\ell_h}\, \sigma_h)^2$; for positive real numbers $n_h$ of parts written at stage
$h$, $(\sum_h \ell_h n_h)(\sum_h \sigma_h^2 / n_h)$ reaches this bound exactly when
$\sigma_h / (\sqrt{\ell_h}\, n_h)$ is the same for every $h$.** Let $X$ be a finite set of parts of
a text and $H \ge 0$ an integer. A model gives, after the parts $w = (w_1, \dots, w_t)$ written so
far, a probability law $\pi(\cdot \mid w)$ on $X$ for the next part, and $R(x)$ is a real reward for
every text $x = (x_1, \dots, x_H)$ of $H$ parts. Let $Q(w)$ be the expected reward of a text that
begins with $w$ and whose other parts are drawn from the model, each after the parts before it, and
let $\sigma_h^2$, for $h = 1, \dots, H$, be the mean of $(Q(w_h) - Q(w_{h-1}))^2$, where $w_h$ is
the beginning of $h$ parts of a text drawn from the model: the part of the variance of the reward
that the $h$-th part decides. For integers $b_1, \dots, b_H \ge 1$, the tree with these branching
numbers is drawn as follows: the root has $b_1$ children, and every node $w$ of depth $h - 1$ has
$b_h$ children $w x$, whose parts $x$ are drawn independently from $\pi(\cdot \mid w)$ given the
tree above $w$; its $b_1 \cdots b_H$ leaves are texts. $M(w)$ is the mean reward of the texts below
a node $w$, and $M = M(\emptyset)$ the mean reward of all the leaves. The tree writes
$n_h = b_1 \cdots b_h$ parts at stage $h$, of cost $\sum_h \ell_h n_h$. Then:

1. $(\sum_h \sqrt{\ell_h}\, \sigma_h)^2 \le (\sum_h \ell_h n_h) \operatorname{Var} M$;
2. for all real numbers $n_1, \dots, n_H > 0$,
   $(\sum_h \sqrt{\ell_h}\, \sigma_h)^2 \le (\sum_h \ell_h n_h)(\sum_h \sigma_h^2 / n_h)$, with
   equality if and only if there is a real $c$ with $\sigma_h = c \sqrt{\ell_h}\, n_h$ for every
   $h$.

A tree reaches the bound only if its numbers $n_h = b_1 \cdots b_h$ satisfy this proportionality; if
some $\sigma_h$ is $0$ and another is positive, no choice of positive $n_h$ reaches it.

Source: derived here, except that for $H = 2$ and $\sigma_1 > 0$ the equality case, $n_2 / n_1 =
\sigma_2 \sqrt{\ell_1} / (\sigma_1 \sqrt{\ell_2})$, is the case of infinite populations of the
optimum number of subsamples per primary unit of two-stage sampling under the cost $\ell_1 n_1 +
\ell_2 n_2$: W. G. Cochran, *Sampling Techniques*, 3rd ed., Wiley, 1977, Chapter 10 (not read;
unverified). -/
theorem cost_mul_variance_ge (q : List X → PMF X) (R : List X → ℝ) (bs : List ℕ)
    (hbs : ∀ b ∈ bs, 0 < b) (ℓ : Fin bs.length → ℝ) (hℓ : ∀ h, 0 < ℓ h) :
    (∑ h : Fin bs.length, √(ℓ h) * √(stageVariance bs.length h q R)) ^ 2 ≤
      (∑ h : Fin bs.length, ℓ h * ((bs.take (h + 1)).prod : ℝ)) *
        variance (treeWeight bs q) (treeMean bs R) ∧
    ∀ n : Fin bs.length → ℝ, (∀ h, 0 < n h) →
      (∑ h : Fin bs.length, √(ℓ h) * √(stageVariance bs.length h q R)) ^ 2 ≤
        (∑ h : Fin bs.length, ℓ h * n h) *
          ∑ h : Fin bs.length, stageVariance bs.length h q R / n h ∧
      ((∑ h : Fin bs.length, ℓ h * n h) *
          ∑ h : Fin bs.length, stageVariance bs.length h q R / n h =
          (∑ h : Fin bs.length, √(ℓ h) * √(stageVariance bs.length h q R)) ^ 2 ↔
        ∃ c : ℝ, ∀ h : Fin bs.length, √(stageVariance bs.length h q R) = c * √(ℓ h) * n h) := by
  have hs : ∀ h : Fin bs.length, 0 ≤ stageVariance bs.length h q R :=
    fun h ↦ stageVariance_nonneg _ _ _ _
  refine ⟨?_, fun n hn ↦ cost_mul_sum_ge ℓ _ n hℓ hs hn⟩
  have hn : ∀ h : Fin bs.length, (0 : ℝ) < ((bs.take (h + 1)).prod : ℝ) := by
    intro h
    exact_mod_cast List.prod_pos fun c hc ↦ hbs c (List.mem_of_mem_take hc)
  rw [(mean_and_variance q R bs hbs).2.2.2.1]
  exact (cost_mul_sum_ge ℓ _ _ hℓ hs hn).1

/-- **For finite sets of parts, texts of two parts and costs $\ell_1, \ell_2 > 0$ per part, a tree
of $m \ge 1$ beginnings with $k \ge 2$ continuations each has a smaller cost times variance than
$N \ge 1$ independent texts exactly when $k \sigma_1^2 / \ell_1 < \sigma_2^2 / \ell_2$, and the same
exactly when the two sides are equal.** Let $X$ be a finite set of parts of a text and $H \ge 0$ an
integer. A model gives, after the parts $w = (w_1, \dots, w_t)$ written so far, a probability law
$\pi(\cdot \mid w)$ on $X$ for the next part, and $R(x)$ is a real reward for every text
$x = (x_1, \dots, x_H)$ of $H$ parts. Let $Q(w)$ be the expected reward of a text that begins with
$w$ and whose other parts are drawn from the model, each after the parts before it, and let
$\sigma_h^2$, for $h = 1, \dots, H$, be the mean of $(Q(w_h) - Q(w_{h-1}))^2$, where $w_h$ is the
beginning of $h$ parts of a text drawn from the model: the part of the variance of the reward that
the $h$-th part decides. Here $H = 2$. Let $M_{m,k}$ be the mean reward of the tree with branching
numbers $(m, k)$, which writes $m$ first parts and $m k$ second parts, at the cost
$\ell_1 m + \ell_2 m k$, and $M_{N,1}$ that of $N$ independent texts, at the cost
$(\ell_1 + \ell_2) N$. Then:

1. $(\ell_1 m + \ell_2 m k) \operatorname{Var} M_{m,k}$ equals
   $(\ell_1 + k \ell_2)(\sigma_1^2 + \sigma_2^2 / k)$;
2. $(\ell_1 + \ell_2) N \operatorname{Var} M_{N,1} = (\ell_1 + \ell_2)(\sigma_1^2 + \sigma_2^2)$;
3. the first product is smaller than the second if and only if
   $k \sigma_1^2 / \ell_1 < \sigma_2^2 / \ell_2$;
4. the two products are equal if and only if $k \sigma_1^2 / \ell_1 = \sigma_2^2 / \ell_2$.

Source: derived here, from the variance of two-stage sampling with units of equal size, in the case
of infinite populations: W. G. Cochran, *Sampling Techniques*, 3rd ed., Wiley, 1977, Chapter 10 (not
read; unverified). -/
theorem split_helps_iff (q : List X → PMF X) (R : List X → ℝ) {m k N : ℕ} (hm : 0 < m)
    (hk : 2 ≤ k) (hN : 0 < N) {ℓ₁ ℓ₂ : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) :
    (ℓ₁ * m + ℓ₂ * (m * k)) * variance (treeWeight [m, k] q) (treeMean [m, k] R) =
      (ℓ₁ + k * ℓ₂) * (stageVariance 2 0 q R + stageVariance 2 1 q R / k) ∧
    (ℓ₁ * N + ℓ₂ * N) * variance (treeWeight [N, 1] q) (treeMean [N, 1] R) =
      (ℓ₁ + ℓ₂) * (stageVariance 2 0 q R + stageVariance 2 1 q R) ∧
    ((ℓ₁ * m + ℓ₂ * (m * k)) * variance (treeWeight [m, k] q) (treeMean [m, k] R) <
        (ℓ₁ * N + ℓ₂ * N) * variance (treeWeight [N, 1] q) (treeMean [N, 1] R) ↔
      k * stageVariance 2 0 q R / ℓ₁ < stageVariance 2 1 q R / ℓ₂) ∧
    ((ℓ₁ * m + ℓ₂ * (m * k)) * variance (treeWeight [m, k] q) (treeMean [m, k] R) =
        (ℓ₁ * N + ℓ₂ * N) * variance (treeWeight [N, 1] q) (treeMean [N, 1] R) ↔
      k * stageVariance 2 0 q R / ℓ₁ = stageVariance 2 1 q R / ℓ₂) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set s₀ := stageVariance 2 0 q R
  set s₁ := stageVariance 2 1 q R
  have hv₁ : variance (treeWeight [m, k] q) (treeMean [m, k] R) = s₀ / m + s₁ / (m * k) := by
    rw [variance_treeMean [m, k] (by simp; omega) q R]
    simp [sum_range_succ, s₀, s₁]
  have hv₂ : variance (treeWeight [N, 1] q) (treeMean [N, 1] R) = s₀ / N + s₁ / N := by
    rw [variance_treeMean [N, 1] (by simp; omega) q R]
    simp [sum_range_succ, s₀, s₁]
  have e₁ : (ℓ₁ * m + ℓ₂ * (m * k)) * (s₀ / m + s₁ / (m * k)) =
      (ℓ₁ + k * ℓ₂) * (s₀ + s₁ / k) := by
    field_simp
  have e₂ : (ℓ₁ * N + ℓ₂ * N) * (s₀ / N + s₁ / N) = (ℓ₁ + ℓ₂) * (s₀ + s₁) := by
    field_simp
  have key : (ℓ₁ + k * ℓ₂) * (s₀ + s₁ / k) - (ℓ₁ + ℓ₂) * (s₀ + s₁) =
      ((k - 1) * ℓ₁ * ℓ₂ / k) * (k * s₀ / ℓ₁ - s₁ / ℓ₂) := by
    field_simp
    ring
  have hC : 0 < (k - 1) * ℓ₁ * ℓ₂ / k := by
    apply div_pos _ (by linarith)
    apply mul_pos (mul_pos (by linarith) hℓ₁) hℓ₂
  rw [hv₁, hv₂, e₁, e₂]
  refine ⟨rfl, rfl, ⟨fun h ↦ ?_, fun h ↦ ?_⟩, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · by_contra hc
    push Not at hc
    nlinarith [mul_nonneg hC.le (sub_nonneg.2 hc)]
  · nlinarith [mul_pos hC (sub_pos.2 h)]
  · have h0 : ((k - 1) * ℓ₁ * ℓ₂ / k) * (k * s₀ / ℓ₁ - s₁ / ℓ₂) = 0 := by rw [← key, h, sub_self]
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact absurd h1 hC.ne'
    · linarith
  · have h0 : (ℓ₁ + k * ℓ₂) * (s₀ + s₁ / k) - (ℓ₁ + ℓ₂) * (s₀ + s₁) = 0 := by
      rw [key, h, sub_self, mul_zero]
    linarith

/-- **For finite sets of parts, a root with $b \ge 2$ children and later branching numbers
$b_2, \dots, b_H \ge 1$, the mean of the siblings is an unbiased baseline: the credit of a child has
the conditional mean $Q(x) - Q(\emptyset)$ given that its part is $x$, for every part $x$ of
positive probability; and with a softmax model at the root the averaged credits have the derivative
of $Q(\emptyset)$ in the logits as their mean.** Let $X$ be a finite set of parts of a text and
$H \ge 0$ an integer. A model gives, after the parts $w = (w_1, \dots, w_t)$ written so far, a
probability law $\pi(\cdot \mid w)$ on $X$ for the next part, and $R(x)$ is a real reward for every
text $x = (x_1, \dots, x_H)$ of $H$ parts. Let $Q(w)$ be the expected reward of a text that begins
with $w$ and whose other parts are drawn from the model, each after the parts before it, and let
$\sigma_h^2$, for $h = 1, \dots, H$, be the mean of $(Q(w_h) - Q(w_{h-1}))^2$, where $w_h$ is the
beginning of $h$ parts of a text drawn from the model: the part of the variance of the reward that
the $h$-th part decides. For $b_1 = b \ge 2$ and integers $b_2, \dots, b_H \ge 1$, the tree with
these branching numbers is drawn as follows: the root has $b_1$ children, and every node $w$ of
depth $h - 1$ has $b_h$ children $w x$, whose parts $x$ are drawn independently from
$\pi(\cdot \mid w)$ given the tree above $w$; its $b_1 \cdots b_H$ leaves are texts. $M(w)$ is the
mean reward of the texts below a node $w$, and $M = M(\emptyset)$ the mean reward of all the leaves.
Let $x_1, \dots, x_b$ be the parts of the children of the root, $M_i$ the mean reward of the texts
below the $i$-th child and $C_i = M_i - \frac{1}{b - 1} \sum_{j \ne i} M_j$. Then:

1. for every child $i$ and every part $x$, the mean of $C_i$ on the event $x_i = x$ is
   $\pi(x \mid \emptyset) (Q(x) - Q(\emptyset))$, so that, when $\pi(x \mid \emptyset) > 0$, the
   conditional mean of $C_i$ given $x_i = x$ is $Q(x) - Q(\emptyset)$;
2. if $\pi(\cdot \mid \emptyset)$ is the softmax of real logits $\theta$,
   $\pi(x \mid \emptyset) = e^{\theta(x)} / \sum_y e^{\theta(y)}$, then for every part $a$ the mean
   of $\frac{1}{b} \sum_i C_i (\mathbf{1}\{x_i = a\} - \pi(a \mid \emptyset))$ is
   $\pi(a \mid \emptyset) (Q(a) - Q(\emptyset))$, and the function
   $\theta' \mapsto \sum_x \pi_{\theta'}(x) Q(x)$, the expected reward when the first part is drawn
   from the softmax $\pi_{\theta'}$ of logits $\theta'$ and the later parts from the model, has at
   $\theta$ the derivative $v \mapsto \sum_a v(a)\, \pi(a \mid \emptyset) (Q(a) - Q(\emptyset))$.

Source: derived here, except that the derivative in item 2 also follows from the policy gradient
theorem for softmax policies, applied to a process with one state, the discount $0$ and the rewards
$Q(x)$ (not formalized): A. Agarwal, S. M. Kakade, J. D. Lee and G. Mahajan, *On the Theory of
Policy Gradient Methods: Optimality, Approximation, and Distribution Shift*, arXiv:1908.00261v5,
equation (10) and Lemma C.1 (not read; unverified); JMLR 22(98) (2021), equation (10) and Lemma 40
(not read; unverified); A. Agarwal, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning:
Theory and Algorithms*, https://rltheorybook.github.io/rltheorybook_AJKS_V3.pdf, Lemma 12.2 (not
read; unverified), which give the partial derivative of the value of a softmax policy in a logit as
the discounted state occupancy times the probability of the action times its advantage. -/
theorem sibling_credit_mean [DecidableEq X] (q : List X → PMF X) (R : List X → ℝ) {b : ℕ}
    (hb : 2 ≤ b)
    (bs : List ℕ) (hbs : ∀ c ∈ bs, 0 < c) :
    (∀ (i : Fin b) (a : X),
      expectation (treeWeight (b :: bs) q)
          (fun τ ↦ if (τ i).1 = a then siblingCredit b bs R τ i else 0) =
        (q [] a).toReal * (futureValue bs.length (fun w ↦ q (a :: w)) (fun w ↦ R (a :: w)) -
          futureValue (bs.length + 1) q R)) ∧
    ∀ θ : X → ℝ, (∀ a, (q [] a).toReal = Real.softmax θ a) →
      (∀ a, expectation (treeWeight (b :: bs) q)
          (fun τ ↦ (∑ i, siblingCredit b bs R τ i *
            ((if (τ i).1 = a then 1 else 0) - Real.softmax θ a)) / b) =
        Real.softmax θ a * (futureValue bs.length (fun w ↦ q (a :: w)) (fun w ↦ R (a :: w)) -
          futureValue (bs.length + 1) q R)) ∧
      HasFDerivAt (fun θ' ↦ ∑ x, Real.softmax θ' x *
          futureValue bs.length (fun w ↦ q (x :: w)) (fun w ↦ R (x :: w)))
        (Real.dotL fun a ↦ Real.softmax θ a *
          (futureValue bs.length (fun w ↦ q (a :: w)) (fun w ↦ R (a :: w)) -
            futureValue (bs.length + 1) q R)) θ := by
  refine ⟨fun i a ↦ expectation_siblingCredit_ind q R hb bs hbs i a, fun θ hθ ↦ ⟨fun a ↦ ?_, ?_⟩⟩
  · have hb' : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    have hf : (fun τ : Tree X (b :: bs) ↦ (∑ i, siblingCredit b bs R τ i *
        ((if (τ i).1 = a then 1 else 0) - Real.softmax θ a)) / b) =
        fun τ ↦ (1 / b) * ∑ i ∈ univ, ((fun τ ↦ if (τ i).1 = a then siblingCredit b bs R τ i
          else 0) τ - Real.softmax θ a * siblingCredit b bs R τ i) := by
      funext τ
      rw [div_eq_inv_mul, one_div]
      congr 1
      refine sum_congr rfl fun i _ ↦ ?_
      dsimp only
      split_ifs <;> ring
    rw [hf, expectation_const_mul, expectation_sum]
    simp only [expectation_sub, expectation_const_mul, expectation_siblingCredit_ind q R hb bs hbs,
      expectation_siblingCredit q R hb bs, hθ, mul_zero, sub_zero, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · have : Nonempty X := ⟨(q []).support_nonempty.some⟩
    set r : X → ℝ := fun x ↦ futureValue bs.length (fun w ↦ q (x :: w)) (fun w ↦ R (x :: w))
    have h := Real.hasFDerivAt_dotProduct_softmax r θ
    have e : r ⬝ᵥ Real.softmax θ = futureValue (bs.length + 1) q R := by
      simp only [dotProduct, futureValue, hθ, r]
      exact sum_congr rfl fun x _ ↦ mul_comm _ _
    rw [e] at h
    convert h using 1
    funext θ'
    simp only [dotProduct, r]
    exact sum_congr rfl fun x _ ↦ mul_comm _ _

/-- **For finite sets of parts, a root with $b \ge 2$ children and later branching numbers
$b_2, \dots, b_H \ge 1$, the credit $M(\text{child}) - M(\text{root})$ is $1 - 1/b$ times the
sibling credit, with conditional mean $(1 - 1/b)(Q(x) - Q(\emptyset))$ given the part $x$ of the
child, for every part $x$ of positive probability; along every branch of every tree the credits add
up to the reward of its text minus $M$.** Let $X$ be a finite set of parts of a text and $H \ge 0$
an integer. A model gives, after the parts $w = (w_1, \dots, w_t)$ written so far, a probability law
$\pi(\cdot \mid w)$ on $X$ for the next part, and $R(x)$ is a real reward for every text
$x = (x_1, \dots, x_H)$ of $H$ parts. Let $Q(w)$ be the expected reward of a text that begins with
$w$ and whose other parts are drawn from the model, each after the parts before it, and let
$\sigma_h^2$, for $h = 1, \dots, H$, be the mean of $(Q(w_h) - Q(w_{h-1}))^2$, where $w_h$ is the
beginning of $h$ parts of a text drawn from the model: the part of the variance of the reward that
the $h$-th part decides. For $b_1 = b \ge 2$ and integers $b_2, \dots, b_H \ge 1$, the tree with
these branching numbers is drawn as follows: the root has $b_1$ children, and every node $w$ of
depth $h - 1$ has $b_h$ children $w x$, whose parts $x$ are drawn independently from
$\pi(\cdot \mid w)$ given the tree above $w$; its $b_1 \cdots b_H$ leaves are texts. $M(w)$ is the
mean reward of the texts below a node $w$, and $M = M(\emptyset)$ the mean reward of all the leaves.
Let $x_1, \dots, x_b$ be the parts of the children of the root, $M_i$ the mean reward of the texts
below the $i$-th child and $C_i = M_i - \frac{1}{b - 1} \sum_{j \ne i} M_j$. Then:

1. $M_i - M = (1 - 1/b)\, C_i$ for every tree and every child $i$;
2. for every child $i$ and every part $x$, the mean of $M_i - M$ on the event $x_i = x$ is
   $(1 - 1/b)\, \pi(x \mid \emptyset) (Q(x) - Q(\emptyset))$;
3. for all branching numbers, every real reward $R'$, every tree and every branch
   $w_0 = \emptyset, w_1, \dots, w_H$ from the root to a leaf,
   $\sum_{h=1}^{H} (M(w_h) - M(w_{h-1})) = R'(w_H) - M(\emptyset)$, where $M$ is the mean of $R'$
   over the texts below a node.

Source: derived here. -/
theorem credits_add_up [DecidableEq X] (q : List X → PMF X) (R : List X → ℝ) {b : ℕ} (hb : 2 ≤ b)
    (bs : List ℕ) (hbs : ∀ c ∈ bs, 0 < c) :
    (∀ (τ : Tree X (b :: bs)) (i : Fin b),
      treeMean bs (fun w ↦ R ((τ i).1 :: w)) (τ i).2 - treeMean (b :: bs) R τ =
        (1 - 1 / b) * siblingCredit b bs R τ i) ∧
    (∀ (i : Fin b) (a : X),
      expectation (treeWeight (b :: bs) q) (fun τ ↦ if (τ i).1 = a then
          treeMean bs (fun w ↦ R ((τ i).1 :: w)) (τ i).2 - treeMean (b :: bs) R τ else 0) =
        (1 - 1 / b) * (q [] a).toReal *
          (futureValue bs.length (fun w ↦ q (a :: w)) (fun w ↦ R (a :: w)) -
            futureValue (bs.length + 1) q R)) ∧
    ∀ (cs : List ℕ) (R' : List X → ℝ) (τ : Tree X cs) (p : Branch cs),
      branchCredits cs R' τ p = R' (branchText cs τ p) - treeMean cs R' τ := by
  have hb1 : ((b : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  have hb0 : (b : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  have hid : ∀ (τ : Tree X (b :: bs)) (i : Fin b),
      treeMean bs (fun w ↦ R ((τ i).1 :: w)) (τ i).2 - treeMean (b :: bs) R τ =
        (1 - 1 / b) * siblingCredit b bs R τ i := by
    intro τ i
    simp only [siblingCredit, treeMean]
    rw [← add_sum_erase _ _ (mem_univ i)]
    field_simp
    ring
  refine ⟨hid, fun i a ↦ ?_, ?_⟩
  · have hf : (fun τ : Tree X (b :: bs) ↦ if (τ i).1 = a then
        treeMean bs (fun w ↦ R ((τ i).1 :: w)) (τ i).2 - treeMean (b :: bs) R τ else 0) =
        fun τ ↦ (1 - 1 / b) * (if (τ i).1 = a then siblingCredit b bs R τ i else 0) := by
      funext τ
      split_ifs
      · exact hid τ i
      · ring
    rw [hf, expectation_const_mul, expectation_siblingCredit_ind q R hb bs hbs i a]
    ring
  · intro cs
    induction cs with
    | nil => intro R' τ p; simp [branchCredits, branchText, treeMean]
    | cons c cs ih =>
      intro R' τ p
      simp only [branchCredits, branchText]
      rw [ih]
      ring

end Cslib.MachineLearning.VerifiableRewards.RolloutTree
