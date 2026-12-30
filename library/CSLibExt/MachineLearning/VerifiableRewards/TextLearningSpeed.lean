/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.TokenLevelKL
public import MathlibExt.Analysis.SpecialFunctions.LogSumExp
import MathlibExt.Analysis.SpecialFunctions.SoftmaxEntropy
import MathlibExt.Probability.FiniteProbability
import MathlibExt.InformationTheory.FiniteEntropy

/-!
# How fast a softmax policy over texts can learn from its rewards

A model writes texts of $H$ tokens and gets a reward in $[0, 1]$ for the whole text. If its logits
follow the exact gradient of its expected reward $J$, how fast can $J$ grow, and what do rare
successes, long texts and a small entropy change? Here the policy is a softmax policy with its own
vector of logits $\theta(s, \cdot)$ after every partial text $s$ of fewer than $H$ tokens; $P(s)$ is
the probability that a text begins with $s$, $\pi(a \mid s)$ the probability of the next token $a$,
and $Q(s)$ the mean reward of the texts that begin with $s$.

* `PartialText`: the partial texts, sequences of fewer than $H$ tokens.
* `logitsAfter`: the logits after a sequence of tokens, those of the table for a partial text and
  $0$ beyond.
* `tokenLaw`: the softmax next-token law after a sequence of tokens.
* `textProb`: the probability $P(s)$ that a text begins with $s$, from the autoregressive law of the
  texts.
* `expectedReward`: the expected reward $J = \sum_x P(x) R(x)$.
* `rewardAfter`: the mean reward $Q(s)$ of the texts that begin with $s$.
* `gradient`: the numbers $g(s, a) = P(s)\, \pi(a \mid s)\, (Q(s a) - Q(s))$.
* `gradientNormSq`: the squared Euclidean norm $\sum_s \sum_a g(s, a)^2$.
* `textEntropy`: the entropy of the law of the texts in nats.
* `reward_gradient`: for a softmax policy with its own logits after every partial text, $J$ is
  differentiable in the logits with gradient $g$, and $Q$ starts at $J$, ends at the reward and
  satisfies $Q(s) = \sum_a \pi(a \mid s) Q(s a)$.
* `speed_limit`: for a softmax policy with its own logits after every partial text and rewards in
  $[0, 1]$, $\|g\|^2 \le 2 H J^2 (1 - J)^2$.
* `speed_limit_sharp`: for $H \ge 1$, two tokens, one right text and the probability $0 < q < 1$ of
  the right token after every partial text, $J = q^H$ and $\|g\|^2 = 2 H (1 - q)^2 q^{2H}$; the
  ratio of the two sides of the speed limit is $((1 - q)/(1 - q^H))^2$, so the factor $2H$ cannot be
  lowered; the logits are the same numbers after every partial text but stay independent
  coordinates.
* `gradient_flow_time`: for a softmax policy with its own logits after every partial text, rewards
  in $[0, 1]$ and a curve of logits that follows the exact gradient at every time $\tau \ge 0$, $J$
  is nondecreasing; if $J(0) > 0$, then $1/J(t) \ge 1/J(0) - 2 H t$, and $J$ can reach $1/2$ only at
  a time $t \ge (1/J(0) - 2)/(2H)$.
* `entropy_limit`: for a softmax policy with its own logits after every partial text and rewards in
  $[0, 1]$, $\|g\|^2$ is at most a quarter of the entropy of the law of the texts.

**Reading.** Consider a softmax policy with its own logits after every partial text, rewards in
$[0, 1]$, and logits that follow the exact gradient flow. For $H \ge 1$, if the expected reward
along this exact gradient flow ever reaches $1/2$ from $J(0) = 1/1000$, it does so no earlier than
$499/H$ units of time: $499$ for a single token and $4.99$ for texts of $100$ tokens. This lower
bound on the time decreases in proportion to $1/H$, since every partial text has its own logits; it
does not say that long texts do learn faster. For such a policy and rewards in $[0, 1]$, a law of
the texts with a small entropy forces a small gradient, whatever the rewards: a policy that has
become almost deterministic is slow.

**Not claimed:** a network that shares its parameters between partial texts, discrete steps, sampled
gradients and adaptive optimizers are not covered; the statements are about the exact gradient of a
table of logits, one vector per partial text.

## References

* A. Agarwal, S. M. Kakade, J. D. Lee and G. Mahajan, *On the Theory of Policy Gradient Methods:
  Optimality, Approximation, and Distribution Shift*, arXiv:1908.00261v5, equation (10) and Lemma
  C.1 (not read; unverified); JMLR 22(98) (2021), equation (10) and Lemma 40 (not read; unverified).
* A. Agarwal, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and Algorithms*,
  https://rltheorybook.github.io/rltheorybook_AJKS_V3.pdf, Lemma 12.2 (not read; unverified).
* J. Mei, C. Xiao, C. Szepesvári and D. Schuurmans, *On the Global Convergence Rates of Softmax
  Policy Gradient Methods*, Proceedings of the 37th International Conference on Machine Learning
  (ICML), 2020 (not read; unverified), as background for $H = 1$.
-/

@[expose] public section

open Finset Real

namespace Cslib.MachineLearning.TextLearningSpeed

variable {V : Type*} [Fintype V] [Nonempty V] {H : ℕ}

/-- **Partial texts.** For a set $V$ of tokens and an integer $H \ge 0$, a partial text is a pair of
a length $t < H$ and a sequence $(s_0, \dots, s_{t-1})$ of $t$ tokens. Source: introduced here. -/
abbrev PartialText (V : Type*) (H : ℕ) := Σ t : Fin H, (Fin t → V)

/-- **Logits after a sequence of tokens.** For a set $V$ of tokens, an integer $H \ge 0$, a table
$\theta$ that gives a vector of logits $\theta(s, \cdot) \in \mathbb{R}^V$ to every partial text $s$
of length less than $H$, and a sequence $s$ of $t$ tokens, the logits after $s$ are
$\theta(s, \cdot)$ if $t < H$, and $0$ if $t \ge H$. Source: introduced here. -/
noncomputable def logitsAfter (θ : PartialText V H → V → ℝ) (t : ℕ) (s : Fin t → V) : V → ℝ :=
  if ht : t < H then θ ⟨⟨t, ht⟩, s⟩ else 0

/-- **Next-token law.** For a finite nonempty set $V$ of tokens, an integer $H \ge 0$, a table
$\theta$ of logits for the partial texts of length less than $H$ and a sequence $s$ of $t$ tokens,
the next-token law after $s$ is the probability mass function
$\pi(a \mid s) = e^{z_a} / \sum_{b \in V} e^{z_b}$ on $V$, where $z$ are the logits after $s$; for
$t < H$ it is the softmax of $\theta(s, \cdot)$, for $t \ge H$ the uniform law. Source: introduced
here. -/
noncomputable def tokenLaw (θ : PartialText V H → V → ℝ) (t : ℕ) (s : Fin t → V) : PMF V :=
  PMF.ofFintype (fun a => ENNReal.ofReal (softmax (logitsAfter θ t s) a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => (softmax_pos _ a).le, sum_softmax,
      ENNReal.ofReal_one])

/-- **Probability of a sequence of tokens.** For a finite nonempty set $V$ of tokens, an integer
$H \ge 0$, a table $\theta$ of logits for the partial texts of length less than $H$ and a sequence
$s$ of $t$ tokens, $P(s) = \prod_{i < t} \pi(s_i \mid s_0, \dots, s_{i-1})$ with the next-token laws
$\pi$, as a real number. For $t \le H$ it is the probability that a text of $H$ tokens, written
token by token from the next-token laws, begins with $s$; for $t = H$ it is the probability of the
text $s$. Source: introduced here. -/
noncomputable def textProb (θ : PartialText V H → V → ℝ) (t : ℕ) (s : Fin t → V) : ℝ :=
  (TokenLevelKL.seqLaw (tokenLaw θ) t s).toReal

/-- **Expected reward.** For a finite nonempty set $V$ of tokens, an integer $H \ge 0$, a table
$\theta$ of logits for the partial texts of length less than $H$ and a real reward $R$ of the texts
of $H$ tokens, $J(\theta) = \sum_x P(x) R(x)$, the sum over the texts $x$ of $H$ tokens of their
probabilities times their rewards. Source: introduced here. -/
noncomputable def expectedReward (θ : PartialText V H → V → ℝ) (R : (Fin H → V) → ℝ) : ℝ :=
  ∑ x, textProb θ H x * R x

open scoped Classical in
/-- **Mean reward after a sequence of tokens.** For a finite nonempty set $V$ of tokens, an integer
$H \ge 0$, a table $\theta$ of logits for the partial texts of length less than $H$, a real reward
$R$ of the texts of $H$ tokens and a sequence $s$ of $t \le H$ tokens,
$Q(s) = \sum_{x \text{ begins with } s} P(x) R(x) / P(s)$, the sum over the texts $x$ of $H$ tokens
whose first $t$ tokens are $s$; it is the mean reward of the texts that begin with $s$, since
$P(s) > 0$. For $t > H$ it is $0$, a convention. Source: introduced here. -/
noncomputable def rewardAfter (θ : PartialText V H → V → ℝ) (R : (Fin H → V) → ℝ) (t : ℕ)
    (s : Fin t → V) : ℝ :=
  if ht : t ≤ H then
    (∑ x, if Fin.take t ht x = s then textProb θ H x * R x else 0) / textProb θ t s
  else 0

/-- **Gradient of the expected reward.** For a finite nonempty set $V$ of tokens, an integer
$H \ge 0$, a table $\theta$ of logits for the partial texts of length less than $H$, a real reward
$R$ of the texts of $H$ tokens, a partial text $s$ of length less than $H$ and a token $a$,
$g(s, a) = P(s)\, \pi(a \mid s)\, (Q(s a) - Q(s))$, where $s a$ is $s$ followed by $a$, $P$ is the
probability of a sequence of tokens and $Q$ the mean reward after it. Source: introduced here. -/
noncomputable def gradient (θ : PartialText V H → V → ℝ) (R : (Fin H → V) → ℝ)
    (p : PartialText V H) (a : V) : ℝ :=
  textProb θ p.1 p.2 * softmax (θ p) a *
    (rewardAfter θ R (p.1 + 1) (Fin.snoc (α := fun _ => V) p.2 a) - rewardAfter θ R p.1 p.2)

/-- **Squared norm of the gradient.** For a finite nonempty set $V$ of tokens, an integer $H \ge 0$,
a table $\theta$ of logits for the partial texts of length less than $H$ and a real reward $R$ of
the texts of $H$ tokens, $\|g\|^2 = \sum_s \sum_{a \in V} g(s, a)^2$, the sum over the partial texts
$s$ of length less than $H$, where $g(s, a) = P(s)\, \pi(a \mid s)\, (Q(s a) - Q(s))$; it is the
squared Euclidean norm of the vector $g$. Source: introduced here. -/
noncomputable def gradientNormSq (θ : PartialText V H → V → ℝ) (R : (Fin H → V) → ℝ) : ℝ :=
  ∑ p, ∑ a, gradient θ R p a ^ 2

/-- **Entropy of the texts.** For a finite nonempty set $V$ of tokens, an integer $H \ge 0$ and a
table $\theta$ of logits for the partial texts of length less than $H$,
$\mathcal{H} = -\sum_x P(x) \log P(x)$, the sum over the texts $x$ of $H$ tokens, with $\log$ the
natural logarithm: the Shannon entropy of the law of the texts in nats. Source: introduced here. -/
noncomputable def textEntropy (θ : PartialText V H → V → ℝ) : ℝ :=
  ∑ x : Fin H → V, negMulLog (textProb θ H x)


/-! ### Helpers
-/

-- The next-token law as real numbers: the softmax of the logits.
private lemma tokenLaw_toReal (θ : PartialText V H → V → ℝ) (t : ℕ) (s : Fin t → V) (a : V) :
    (tokenLaw θ t s a).toReal = softmax (logitsAfter θ t s) a := by
  rw [tokenLaw, PMF.ofFintype_apply, ENNReal.toReal_ofReal (softmax_pos _ a).le]

-- The probability of a partial text is the product of its softmax weights.
private lemma textProb_eq_prod (θ : PartialText V H → V → ℝ) (t : ℕ) (s : Fin t → V) :
    textProb θ t s =
      ∏ i : Fin t, softmax (logitsAfter θ i (Fin.take i i.isLt.le s)) (s i) := by
  rw [textProb, TokenLevelKL.seqLaw_apply, ENNReal.toReal_prod]
  exact prod_congr rfl fun i _ => tokenLaw_toReal θ _ _ _

-- Every partial text has positive probability.
private lemma textProb_pos (θ : PartialText V H → V → ℝ) (t : ℕ) (s : Fin t → V) :
    0 < textProb θ t s := by
  rw [textProb_eq_prod]
  exact prod_pos fun i _ => softmax_pos _ _

omit [Fintype V] [Nonempty V] in
-- The logits after a partial text of length less than `H` are its own logits.
private lemma logitsAfter_eq (θ : PartialText V H → V → ℝ) (p : PartialText V H) :
    logitsAfter θ p.1 p.2 = θ p := by
  simp only [logitsAfter, p.1.isLt, ↓reduceDIte]

-- One more token multiplies the probability by its softmax weight.
private lemma textProb_snoc (θ : PartialText V H → V → ℝ) (p : PartialText V H) (a : V) :
    textProb θ (p.1 + 1) (Fin.snoc (α := fun _ => V) p.2 a) =
      textProb θ p.1 p.2 * softmax (θ p) a := by
  rw [textProb, TokenLevelKL.seqLaw_succ_snoc, ENNReal.toReal_mul, tokenLaw_toReal,
    logitsAfter_eq]
  rfl

open scoped Classical in
-- The probabilities of the texts that begin with `s` add up to the probability of `s`.
private lemma sum_take_textProb (θ : PartialText V H → V → ℝ) {t : ℕ} (ht : t ≤ H)
    (s : Fin t → V) :
    ∑ x : Fin H → V, (if Fin.take t ht x = s then textProb θ H x else 0) = textProb θ t s := by
  have h := congrArg (fun p : PMF (Fin t → V) => (p s).toReal)
    (TokenLevelKL.map_take_seqLaw (tokenLaw θ) ht)
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun x _ => by
    split_ifs <;> simp [PMF.apply_ne_top]] at h
  rw [textProb, ← h]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : Fin.take t ht x = s
  · simp [hx, textProb]
  · simp [hx, Ne.symm hx]

-- The probabilities of the partial texts of one length add up to `1`.
private lemma sum_textProb (θ : PartialText V H → V → ℝ) (t : ℕ) :
    ∑ s : Fin t → V, textProb θ t s = 1 :=
  MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one _

open scoped Classical in
-- The sum of `P(x) R(x)` over the texts `x` that begin with `s`.
private noncomputable def rewardMass (θ : PartialText V H → V → ℝ) (R : (Fin H → V) → ℝ)
    {t : ℕ} (ht : t ≤ H) (s : Fin t → V) : ℝ :=
  ∑ x, if Fin.take t ht x = s then textProb θ H x * R x else 0

-- The mean reward after a partial text is its reward mass divided by its probability.
private lemma rewardAfter_eq (θ : PartialText V H → V → ℝ) (R : (Fin H → V) → ℝ) {t : ℕ}
    (ht : t ≤ H) (s : Fin t → V) :
    rewardAfter θ R t s = rewardMass θ R ht s / textProb θ t s := by
  simp only [rewardAfter, ht, ↓reduceDIte, rewardMass]

omit [Fintype V] [Nonempty V] in
open scoped Classical in
-- The texts that begin with `s` and then `a`.
private lemma take_succ_eq_iff {t : ℕ} (ht : t < H) (x : Fin H → V) (s : Fin t → V) (a : V) :
    Fin.take (t + 1) ht x = Fin.snoc (α := fun _ => V) s a ↔
      Fin.take t ht.le x = s ∧ x ⟨t, ht⟩ = a := by
  rw [Fin.take_succ_eq_snoc t ht x, Fin.snoc_inj]

-- The reward mass of a partial text is the sum of those of its extensions by one token.
private lemma rewardMass_eq_sum (θ : PartialText V H → V → ℝ) (R : (Fin H → V) → ℝ) {t : ℕ}
    (ht : t < H) (s : Fin t → V) :
    rewardMass θ R ht.le s = ∑ a, rewardMass θ R (Nat.succ_le_of_lt ht)
      (Fin.snoc (α := fun _ => V) s a) := by
  classical
  simp only [rewardMass]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [take_succ_eq_iff ht, ite_and]
  rw [sum_ite_irrel, sum_ite_eq]
  simp

-- The mass of the texts that begin with `s` and then `a`, as a gradient coordinate.
private lemma gradient_eq (θ : PartialText V H → V → ℝ) (R : (Fin H → V) → ℝ)
    (p : PartialText V H) (a : V) :
    gradient θ R p a = rewardMass θ R (Nat.succ_le_of_lt p.1.isLt)
      (Fin.snoc (α := fun _ => V) p.2 a) - softmax (θ p) a * rewardMass θ R p.1.isLt.le p.2 := by
  rw [gradient, rewardAfter_eq θ R (Nat.succ_le_of_lt p.1.isLt), rewardAfter_eq θ R p.1.isLt.le,
    textProb_snoc]
  have h1 := textProb_pos θ p.1 p.2
  have h2 := softmax_pos (θ p) a
  field_simp


omit [Fintype V] [Nonempty V] in
-- The partial text of length `t` with which the text `x` begins.
private def prefixOf (x : Fin H → V) (t : Fin H) : PartialText V H :=
  ⟨t, Fin.take t t.isLt.le x⟩

-- The probability of a text as a product over its positions.
private lemma textProb_eq_prod_prefixOf (θ : PartialText V H → V → ℝ) (x : Fin H → V) :
    textProb θ H x = ∏ t : Fin H, softmax (θ (prefixOf x t)) (x t) := by
  rw [textProb_eq_prod]
  exact prod_congr rfl fun t _ => by
    rw [← logitsAfter_eq θ (prefixOf x t)]
    rfl

-- The gradient paired with a direction `v`, as a sum over positions and texts.
private lemma sum_gradient_mul (θ : PartialText V H → V → ℝ) (R : (Fin H → V) → ℝ)
    (v : PartialText V H → V → ℝ) :
    ∑ p, ∑ a, gradient θ R p a * v p a =
      ∑ t : Fin H, ∑ x, textProb θ H x * R x *
        (v (prefixOf x t) (x t) - ∑ b, softmax (θ (prefixOf x t)) b * v (prefixOf x t) b) := by
  classical
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun t _ => ?_
  rw [← Finset.sum_fiberwise univ (fun x : Fin H → V => Fin.take t t.isLt.le x)]
  refine sum_congr rfl fun s _ => ?_
  rw [Finset.sum_filter]
  have hfib : ∀ x : Fin H → V, (if Fin.take t t.isLt.le x = s then textProb θ H x * R x *
      (v (prefixOf x t) (x t) - ∑ b, softmax (θ (prefixOf x t)) b * v (prefixOf x t) b)
      else 0) =
      ∑ a, v ⟨t, s⟩ a * (if Fin.take (t + 1) (Nat.succ_le_of_lt t.isLt) x =
        Fin.snoc (α := fun _ => V) s a then textProb θ H x * R x else 0) -
      (∑ b, softmax (θ ⟨t, s⟩) b * v ⟨t, s⟩ b) *
        (if Fin.take t t.isLt.le x = s then textProb θ H x * R x else 0) := by
    intro x
    simp only [take_succ_eq_iff t.isLt, ite_and]
    by_cases hx : Fin.take t t.isLt.le x = s
    · have hp : prefixOf x t = ⟨t, s⟩ := by rw [prefixOf, hx]
      simp only [hx, ↓reduceIte, hp, mul_ite, mul_zero, sum_ite_eq, mem_univ, Fin.eta]
      ring
    · simp [hx]
  rw [sum_congr rfl fun x _ => hfib x, sum_sub_distrib]
  simp only [gradient_eq, rewardMass]
  rw [sum_congr rfl fun a _ => (show ∀ A B C : ℝ, (A - B) * C = A * C - B * C from
    fun A B C => by ring) _ _ _, sum_sub_distrib]
  congr 1
  · simp only [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun a _ => mul_comm _ _
  · rw [← mul_sum, sum_mul]
    exact sum_congr rfl fun a _ => by ring


/-! ### Bounds for one partial text
-/

-- For weights `w ≥ 0` of sum `1`, values `u ∈ [0, 1]` and their mean `q`, the numbers
-- `w (u - q)` have a sum of squares at most `2 (q (1 - q))²`.
private lemma sum_sq_centred_le {ι : Type*} [Fintype ι] {w u : ι → ℝ} (hw : ∀ a, 0 ≤ w a)
    (h1 : ∑ a, w a = 1) (hu : ∀ a, 0 ≤ u a ∧ u a ≤ 1) {q : ℝ} (hq : q = ∑ a, w a * u a) :
    ∑ a, (w a * (u a - q)) ^ 2 ≤ 2 * (q * (1 - q)) ^ 2 := by
  have hq0 : 0 ≤ q := hq ▸ sum_nonneg fun a _ => mul_nonneg (hw a) (hu a).1
  have hq1 : q ≤ 1 :=
    hq ▸ (sum_le_sum fun a _ => mul_le_of_le_one_right (hw a) (hu a).2).trans h1.le
  set x : ι → ℝ := fun a => w a * (u a - q) with hx
  have hsum : ∑ a, x a = 0 := by
    simp only [hx, mul_sub, sum_sub_distrib, ← sum_mul, h1, ← hq]
    ring
  have hsplit : ∀ a, x a = max (x a) 0 - max (-x a) 0 ∧
      x a ^ 2 = max (x a) 0 ^ 2 + max (-x a) 0 ^ 2 := fun a => by
    rcases le_total (x a) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]
      constructor <;> ring
    · rw [max_eq_left h, max_eq_right (by linarith)]
      constructor <;> ring
  have hpn : ∑ a, max (x a) 0 = ∑ a, max (-x a) 0 := by
    have h2 : ∑ a, (max (x a) 0 - max (-x a) 0) = 0 :=
      (sum_congr rfl fun a _ => (hsplit a).1.symm).trans hsum
    rw [sum_sub_distrib] at h2
    linarith
  have hpos : ∑ a, max (x a) 0 ≤ q * (1 - q) := by
    calc ∑ a, max (x a) 0 ≤ ∑ a, w a * u a * (1 - q) := sum_le_sum fun a _ => by
          apply max_le
          · have := mul_nonneg (mul_nonneg (hw a) hq0) (by linarith [(hu a).2] : 0 ≤ 1 - u a)
            simp only [hx]
            nlinarith
          · exact mul_nonneg (mul_nonneg (hw a) (hu a).1) (by linarith)
      _ = q * (1 - q) := by rw [← sum_mul, ← hq]
  have hP0 : 0 ≤ ∑ a, max (x a) 0 := sum_nonneg fun a _ => le_max_right _ _
  calc ∑ a, x a ^ 2 = ∑ a, max (x a) 0 ^ 2 + ∑ a, max (-x a) 0 ^ 2 := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun a _ => (hsplit a).2
    _ ≤ (∑ a, max (x a) 0) ^ 2 + (∑ a, max (-x a) 0) ^ 2 :=
        add_le_add (sum_sq_le_sq_sum_of_nonneg fun a _ => le_max_right _ _)
          (sum_sq_le_sq_sum_of_nonneg fun a _ => le_max_right _ _)
    _ = 2 * (∑ a, max (x a) 0) ^ 2 := by rw [← hpn]; ring
    _ ≤ 2 * (q * (1 - q)) ^ 2 := by gcongr

open scoped Classical in
-- For rewards in `[0, 1]`, the reward mass of a partial text lies between `0` and its
-- probability.
private lemma rewardMass_bounds (θ : PartialText V H → V → ℝ) {R : (Fin H → V) → ℝ}
    (hR : ∀ x, 0 ≤ R x ∧ R x ≤ 1) {t : ℕ} (ht : t ≤ H) (s : Fin t → V) :
    0 ≤ rewardMass θ R ht s ∧ rewardMass θ R ht s ≤ textProb θ t s := by
  refine ⟨sum_nonneg fun x _ => ?_, ?_⟩
  · split_ifs
    · exact mul_nonneg (textProb_pos θ H x).le (hR x).1
    · exact le_rfl
  · rw [← sum_take_textProb θ ht s, rewardMass]
    refine sum_le_sum fun x _ => ?_
    split_ifs
    · exact mul_le_of_le_one_right (textProb_pos θ H x).le (hR x).2
    · exact le_rfl

-- For rewards in `[0, 1]`, the mean reward after a partial text lies in `[0, 1]`.
private lemma rewardAfter_bounds (θ : PartialText V H → V → ℝ) {R : (Fin H → V) → ℝ}
    (hR : ∀ x, 0 ≤ R x ∧ R x ≤ 1) {t : ℕ} (ht : t ≤ H) (s : Fin t → V) :
    0 ≤ rewardAfter θ R t s ∧ rewardAfter θ R t s ≤ 1 := by
  rw [rewardAfter_eq θ R ht]
  have h := rewardMass_bounds θ hR ht s
  have hp := textProb_pos θ t s
  exact ⟨div_nonneg h.1 hp.le, (div_le_one hp).2 h.2⟩

open scoped Classical in
-- The probabilities of the partial texts of one length, weighted by their mean rewards, add
-- up to the expected reward.
private lemma sum_textProb_mul_rewardAfter (θ : PartialText V H → V → ℝ)
    (R : (Fin H → V) → ℝ) {t : ℕ} (ht : t ≤ H) :
    ∑ s : Fin t → V, textProb θ t s * rewardAfter θ R t s = expectedReward θ R := by
  have h : ∀ s : Fin t → V, textProb θ t s * rewardAfter θ R t s = rewardMass θ R ht s :=
    fun s => by
      rw [rewardAfter_eq θ R ht]
      have := textProb_pos θ t s
      field_simp
  rw [sum_congr rfl fun s _ => h s]
  unfold rewardMass
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by rw [sum_ite_eq]; simp

-- For rewards in `[0, 1]`, the weighted values `P(s) Q(s) (1 - Q(s))` of one length add up to
-- at most `J (1 - J)`, and are nonnegative.
private lemma sum_textProb_mul_le (θ : PartialText V H → V → ℝ) {R : (Fin H → V) → ℝ}
    (hR : ∀ x, 0 ≤ R x ∧ R x ≤ 1) {t : ℕ} (ht : t ≤ H) :
    0 ≤ ∑ s : Fin t → V, textProb θ t s * (rewardAfter θ R t s * (1 - rewardAfter θ R t s)) ∧
      ∑ s : Fin t → V, textProb θ t s * (rewardAfter θ R t s * (1 - rewardAfter θ R t s)) ≤
        expectedReward θ R * (1 - expectedReward θ R) := by
  set J := expectedReward θ R
  refine ⟨sum_nonneg fun s _ => mul_nonneg (textProb_pos θ t s).le
    (mul_nonneg (rewardAfter_bounds θ hR ht s).1 (by linarith [(rewardAfter_bounds θ hR ht s).2])),
    ?_⟩
  have hPQ := sum_textProb_mul_rewardAfter θ R ht
  have hP := sum_textProb θ t
  have h0 : 0 ≤ ∑ s : Fin t → V, textProb θ t s * (rewardAfter θ R t s - J) ^ 2 :=
    sum_nonneg fun s _ => mul_nonneg (textProb_pos θ t s).le (sq_nonneg _)
  have e1 : ∀ s : Fin t → V, textProb θ t s * (rewardAfter θ R t s - J) ^ 2 =
      textProb θ t s * rewardAfter θ R t s ^ 2 -
        2 * J * (textProb θ t s * rewardAfter θ R t s) + J ^ 2 * textProb θ t s :=
    fun s => by ring
  have e2 : ∀ s : Fin t → V,
      textProb θ t s * (rewardAfter θ R t s * (1 - rewardAfter θ R t s)) =
        textProb θ t s * rewardAfter θ R t s - textProb θ t s * rewardAfter θ R t s ^ 2 :=
    fun s => by ring
  rw [sum_congr rfl fun s _ => e1 s, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    hPQ, hP] at h0
  rw [sum_congr rfl fun s _ => e2 s, sum_sub_distrib, hPQ]
  nlinarith


-- For weights `w > 0` of sum `1`, values `u ∈ [0, 1]` and their mean `q`, the numbers
-- `w (u - q)` have a sum of squares at most a quarter of the entropy of `w`.
private lemma sum_sq_centred_le_entropy {ι : Type*} [Fintype ι] {w u : ι → ℝ}
    (hw : ∀ a, 0 < w a) (h1 : ∑ a, w a = 1) (hu : ∀ a, 0 ≤ u a ∧ u a ≤ 1) {q : ℝ}
    (hq : q = ∑ a, w a * u a) :
    ∑ a, (w a * (u a - q)) ^ 2 ≤ (∑ a, negMulLog (w a)) / 4 := by
  classical
  set D := ∑ a, w a * (u a - q) ^ 2 with hD
  have hD0 : 0 ≤ D := sum_nonneg fun a _ => mul_nonneg (hw a).le (sq_nonneg _)
  have hD4 : D ≤ 1 / 4 := by
    have e : ∀ a, w a * (u a - q) ^ 2 = w a * u a ^ 2 - 2 * q * (w a * u a) + q ^ 2 * w a :=
      fun a => by ring
    have h2 : ∑ a, w a * u a ^ 2 ≤ q :=
      hq ▸ sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (by nlinarith [hu a]) (hw a).le
    have h3 : D = ∑ a, w a * u a ^ 2 - q ^ 2 := by
      rw [hD, sum_congr rfl fun a _ => e a, sum_add_distrib, sum_sub_distrib, ← mul_sum,
        ← mul_sum, ← hq, h1]
      ring
    nlinarith [sq_nonneg (q - 1 / 2)]
  have h0 : ∑ b, w b * (u b - q) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, h1, ← hq]
    ring
  have hpt : ∀ a, (w a * (u a - q)) ^ 2 ≤ w a * (1 - w a) * D := by
    intro a
    have hs : ∑ b ∈ univ.erase a, w b * (u b - q) = -(w a * (u a - q)) := by
      rw [← add_sum_erase _ _ (mem_univ a)] at h0
      linarith
    have hw1 : ∑ b ∈ univ.erase a, w b = 1 - w a := by
      rw [← h1, ← add_sum_erase _ _ (mem_univ a)]
      ring
    have hD' : ∑ b ∈ univ.erase a, w b * (u b - q) ^ 2 = D - w a * (u a - q) ^ 2 := by
      rw [hD, ← add_sum_erase _ _ (mem_univ a)]
      ring
    have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ.erase a)
      (r := fun b => w b * (u b - q)) (f := w) (g := fun b => w b * (u b - q) ^ 2)
      (fun b _ => (hw b).le) (fun b _ => mul_nonneg (hw b).le (sq_nonneg _))
      (fun b _ => le_of_eq (by ring))
    rw [hs, hw1, hD'] at hcs
    have hwa := hw a
    have h4 : w a * (u a - q) ^ 2 ≤ (1 - w a) * D := by nlinarith
    nlinarith
  have hent : ∀ a, w a * (1 - w a) ≤ negMulLog (w a) := fun a => by
    rw [negMulLog, neg_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos (hw a)]) (hw a).le
  calc ∑ a, (w a * (u a - q)) ^ 2 ≤ ∑ a, w a * (1 - w a) * D := sum_le_sum fun a _ => hpt a
    _ = D * ∑ a, w a * (1 - w a) := by rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
    _ ≤ 1 / 4 * ∑ a, negMulLog (w a) :=
        mul_le_mul hD4 (sum_le_sum fun a _ => hent a)
          (sum_nonneg fun a _ => mul_nonneg (hw a).le (by
            linarith [single_le_sum (fun b _ => (hw b).le) (mem_univ a) (f := w)]))
          (by norm_num)
    _ = (∑ a, negMulLog (w a)) / 4 := by ring

-- The uniform law on the tokens.
private noncomputable def uniformLaw (V : Type*) [Fintype V] [Nonempty V] : PMF V :=
  PMF.ofFintype (fun _ => (Fintype.card V : ENNReal)⁻¹) (by
    rw [sum_const, card_univ, nsmul_eq_mul, ENNReal.mul_inv_cancel (by simp) (by simp)])

-- The chain rule for the entropy of the texts, from the chain rule for the divergence from the
-- uniform law.
private lemma textEntropy_eq_sum (θ : PartialText V H → V → ℝ) :
    textEntropy θ = ∑ t : Fin H, ∑ s : Fin t → V,
      textProb θ t s * ∑ a, negMulLog (softmax (θ ⟨t, s⟩) a) := by
  let _ : MeasurableSpace V := ⊤
  have : MeasurableSingletonClass V := ⟨fun _ => trivial⟩
  set U : (t : ℕ) → (Fin t → V) → PMF V := fun _ _ => uniformLaw V
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have hU : ∀ a, (uniformLaw V a).toReal = (Fintype.card V : ℝ)⁻¹ := fun a => by
    simp [uniformLaw]
  have hU0 : ∀ t (h : Fin t → V) a, U t h a ≠ 0 := fun t h a => by
    simp [U, uniformLaw]
  have habs : ∀ t (h : Fin t → V) v, U t h v = 0 → tokenLaw θ t h v = 0 :=
    fun t h v hv => absurd hv (hU0 t h v)
  have key := TokenLevelKL.klDiv_seqLaw_eq_sum habs H
  have hfin := TokenLevelKL.klDiv_seqLaw_ne_top habs H
  rw [key] at hfin
  have hfin' := ENNReal.sum_ne_top.1 hfin
  apply_fun ENNReal.toReal at key
  rw [InformationTheory.toReal_klDiv_toMeasure (TokenLevelKL.seqLaw_eq_zero_of_eq_zero habs H),
    ENNReal.toReal_sum fun t ht => hfin' t ht] at key
  have hUH : ∀ x : Fin H → V, (TokenLevelKL.seqLaw U H x).toReal =
      ((Fintype.card V : ℝ)⁻¹) ^ H := fun x => by
    rw [TokenLevelKL.seqLaw_apply, ENNReal.toReal_prod]
    simp only [U, hU, prod_const, card_univ, Fintype.card_fin]
  -- the left side
  have hL : ∑ x : Fin H → V, (TokenLevelKL.seqLaw (tokenLaw θ) H x).toReal *
      log ((TokenLevelKL.seqLaw (tokenLaw θ) H x).toReal /
        (TokenLevelKL.seqLaw U H x).toReal) = -textEntropy θ + H * log (Fintype.card V) := by
    have e : ∀ x : Fin H → V, (TokenLevelKL.seqLaw (tokenLaw θ) H x).toReal *
        log ((TokenLevelKL.seqLaw (tokenLaw θ) H x).toReal /
          (TokenLevelKL.seqLaw U H x).toReal) =
        -negMulLog (textProb θ H x) + textProb θ H x * (H * log (Fintype.card V)) := fun x => by
      rw [hUH, ← textProb, log_div (textProb_pos θ H x).ne' (by positivity), log_pow, log_inv,
        negMulLog]
      ring
    rw [sum_congr rfl fun x _ => e x, sum_add_distrib, sum_neg_distrib, ← sum_mul,
      sum_textProb, one_mul, textEntropy]
  -- the right side
  have hR : ∀ t ∈ range H, (∑ h : Fin t → V, TokenLevelKL.seqLaw (tokenLaw θ) t h *
      InformationTheory.klDiv (tokenLaw θ t h).toMeasure (U t h).toMeasure).toReal =
      ∑ h : Fin t → V, textProb θ t h *
        (-∑ a, negMulLog (softmax (logitsAfter θ t h) a) + log (Fintype.card V)) := by
    intro t ht
    rw [ENNReal.toReal_sum fun h _ => ?_]
    · refine sum_congr rfl fun h _ => ?_
      rw [ENNReal.toReal_mul, ← textProb, InformationTheory.toReal_klDiv_toMeasure (habs t h)]
      congr 1
      have e : ∀ a, (tokenLaw θ t h a).toReal * log ((tokenLaw θ t h a).toReal /
          (U t h a).toReal) = -negMulLog (softmax (logitsAfter θ t h) a) +
            softmax (logitsAfter θ t h) a * log (Fintype.card V) := fun a => by
        rw [tokenLaw_toReal, show (U t h a).toReal = (Fintype.card V : ℝ)⁻¹ from hU a,
          div_inv_eq_mul, log_mul (softmax_pos _ a).ne' hcard.ne', negMulLog]
        ring
      rw [sum_congr rfl fun a _ => e a, sum_add_distrib, sum_neg_distrib, ← sum_mul,
        sum_softmax, one_mul]
    · exact (ENNReal.sum_ne_top.1 (hfin' t ht)) h (mem_univ h)
  rw [hL, sum_congr rfl hR, Finset.sum_range] at key
  have e2 : ∀ t : Fin H, ∑ h : Fin t → V, textProb θ t h *
      (-∑ a, negMulLog (softmax (logitsAfter θ t h) a) + log (Fintype.card V)) =
      -∑ s : Fin t → V, textProb θ t s * ∑ a, negMulLog (softmax (θ ⟨t, s⟩) a) +
        log (Fintype.card V) := fun t => by
    have e3 : ∀ s : Fin t → V, softmax (logitsAfter θ t s) = softmax (θ ⟨t, s⟩) :=
      fun s => congrArg softmax (logitsAfter_eq θ ⟨t, s⟩)
    simp only [mul_add, sum_add_distrib, ← sum_mul, sum_textProb, one_mul, mul_neg,
      sum_neg_distrib, e3]
  rw [sum_congr rfl fun t _ => e2 t, sum_add_distrib, sum_neg_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at key
  linarith

/-- **For a softmax policy with its own logits after every partial text, the expected reward of the
texts has the partial derivatives $g(s, a) = P(s)\, \pi(a \mid s)\, (Q(s a) - Q(s))$.** Let $V$ be a
finite nonempty set of tokens, $H \ge 0$ an integer, and $\theta$ a table that gives its own vector
of logits $\theta(s, \cdot) \in \mathbb{R}^V$ to every partial text $s$, a sequence
$s = (s_0, \dots, s_{t-1})$ of $t < H$ tokens. Let
$\pi(a \mid s) = e^{\theta(s, a)} / \sum_{b \in V} e^{\theta(s, b)}$ be the softmax policy,
$P(s) = \prod_{i < t} \pi(s_i \mid s_0, \dots, s_{i-1})$ the probability that a text written token
by token with $\pi$ begins with a sequence $s$ of $t \le H$ tokens, $R$ a real reward of the texts
of $H$ tokens, $J(\theta) = \sum_x P(x) R(x)$ the expected reward, the sum over the texts $x$ of $H$
tokens, $Q(s) = \sum_{x \text{ begins with } s} P(x) R(x) / P(s)$ the mean reward of the texts that
begin with $s$, $s a$ the sequence $s$ followed by the token $a$, and
$g(s, a) = P(s)\, \pi(a \mid s)\, (Q(s a) - Q(s))$ for a partial text $s$ and a token $a$. Then:

1. $J$ is differentiable at $\theta$, with derivative $v \mapsto \sum_s \sum_{a} g(s, a)\, v(s, a)$,
   the sum over the partial texts $s$ and the tokens $a$; so the gradient of $J$ is $g$, with
   squared Euclidean norm $\sum_s P(s)^2 \sum_a \pi(a \mid s)^2 (Q(s a) - Q(s))^2$;
2. $Q$ of the empty sequence is $J(\theta)$;
3. $Q(x) = R(x)$ for every text $x$ of $H$ tokens;
4. $Q(s) = \sum_{a} \pi(a \mid s)\, Q(s a)$ for every partial text $s$;
5. every sequence $s$ of at most $H$ tokens has positive prefix probability $P(s) > 0$; more
   generally, the product of next-token probabilities is positive at every finite length under the
   convention that the next-token law is uniform after $H$ tokens; beyond $H$ this is not a prefix
   probability for a text of $H$ tokens.

Source: derived here, except that, for $H \ge 1$, the formula for the gradient coordinates in item 1
also follows from the policy gradient theorem for softmax policies, applied to the Markov decision
process whose states are the sequences of at most $H$ tokens and whose actions are the tokens, which
moves from $s$ to $s a$ when $s$ has fewer than $H$ tokens, with the reward $R(s a)$ on the last
token, when $s a$ is a text of $H$ tokens, and the reward $0$ on the other tokens, whose texts of
$H$ tokens are absorbing with the reward $0$, a discount $0 < \gamma < 1$ and the initial weight $1$
on the empty sequence, after division of its partial derivatives by $\gamma^{H-1}$ (not formalized):
A. Agarwal, S. M. Kakade, J. D. Lee and G. Mahajan, *On the Theory of Policy Gradient Methods:
Optimality, Approximation, and Distribution Shift*, arXiv:1908.00261v5, equation (10) and Lemma C.1
(not read; unverified); JMLR 22(98) (2021), equation (10) and Lemma 40 (not read; unverified); A.
Agarwal, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and Algorithms*,
https://rltheorybook.github.io/rltheorybook_AJKS_V3.pdf, Lemma 12.2 (not read; unverified). -/
theorem reward_gradient (θ : PartialText V H → V → ℝ) (R : (Fin H → V) → ℝ) :
    HasFDerivAt (fun η => expectedReward η R)
      (∑ p, ∑ a, gradient θ R p a •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) a).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : PartialText V H => V → ℝ) p)) θ ∧
    rewardAfter θ R 0 (fun i => i.elim0) = expectedReward θ R ∧
    (∀ x, rewardAfter θ R H x = R x) ∧
    (∀ p : PartialText V H, rewardAfter θ R p.1 p.2 =
      ∑ a, softmax (θ p) a * rewardAfter θ R (p.1 + 1) (Fin.snoc (α := fun _ => V) p.2 a)) ∧
    ∀ t (s : Fin t → V), 0 < textProb θ t s := by
  classical
  refine ⟨?_, ?_, fun x => ?_, fun p => ?_, fun t s => textProb_pos θ t s⟩
  · have hP : ∀ x : Fin H → V, HasFDerivAt (fun η => textProb η H x)
        (∑ t : Fin H, (∏ j ∈ univ.erase t, softmax (θ (prefixOf x j)) (x j)) •
          ((softmax (θ (prefixOf x t)) (x t) •
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) (x t) -
              dotL (softmax (θ (prefixOf x t))))).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : PartialText V H => V → ℝ)
              (prefixOf x t)))) θ := by
      intro x
      have hf : ∀ t : Fin H, HasFDerivAt
          (fun η : PartialText V H → V → ℝ => softmax (η (prefixOf x t)) (x t))
          ((softmax (θ (prefixOf x t)) (x t) •
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) (x t) -
              dotL (softmax (θ (prefixOf x t))))).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : PartialText V H => V → ℝ)
              (prefixOf x t))) θ := by
        intro t
        have h1 : HasFDerivAt (fun η : PartialText V H → V → ℝ => η (prefixOf x t))
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : PartialText V H => V → ℝ)
              (prefixOf x t)) θ := hasFDerivAt_apply (prefixOf x t) θ
        exact (hasFDerivAt_softmax_apply (θ (prefixOf x t)) (x t)).comp θ h1
      have h := HasFDerivAt.finsetProd (u := univ) (x := θ)
        (g := fun t (η : PartialText V H → V → ℝ) => softmax (η (prefixOf x t)) (x t))
        fun t _ => hf t
      convert h using 1
      funext η
      exact textProb_eq_prod_prefixOf η x
    have hJ := HasFDerivAt.fun_sum (u := univ) fun x _ => (hP x).mul_const (R x)
    refine hJ.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [sum_gradient_mul, sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_comm, sum_mul]
    refine sum_congr rfl fun t _ => ?_
    rw [textProb_eq_prod_prefixOf, ← prod_erase_mul univ _ (mem_univ t)]
    have hap : ∀ (z w : V → ℝ) (b : V), (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : V => ℝ) b - dotL z) w = w b - ∑ c, z c * w c := fun z w b => by
      change w b - dotL z w = _
      rw [dotL_apply, dotProduct]
      exact congrArg _ (sum_congr rfl fun c _ => mul_comm _ _)
    rw [hap]
    ring
  · rw [rewardAfter_eq θ R (Nat.zero_le H), textProb_eq_prod, Fin.prod_univ_zero, div_one,
      rewardMass, expectedReward]
    exact sum_congr rfl fun x _ => by simp
  · rw [rewardAfter_eq θ R le_rfl, rewardMass]
    simp only [Fin.take_eq_self, sum_ite_eq', mem_univ, ↓reduceIte]
    have := textProb_pos θ H x
    field_simp
  · rw [rewardAfter_eq θ R p.1.isLt.le, rewardMass_eq_sum θ R p.1.isLt, sum_div]
    refine sum_congr rfl fun a _ => ?_
    rw [rewardAfter_eq θ R (Nat.succ_le_of_lt p.1.isLt), textProb_snoc]
    have h1 := textProb_pos θ p.1 p.2
    have h2 := softmax_pos (θ p) a
    field_simp

/-- **For a softmax policy with its own logits after every partial text and rewards in $[0, 1]$, the
squared norm of the gradient of the expected reward $J$ is at most $2 H J^2 (1 - J)^2$.** Let $V$ be
a finite nonempty set of tokens, $H \ge 0$ an integer, and $\theta$ a table that gives its own
vector of logits $\theta(s, \cdot) \in \mathbb{R}^V$ to every partial text $s$, a sequence
$s = (s_0, \dots, s_{t-1})$ of $t < H$ tokens. Let
$\pi(a \mid s) = e^{\theta(s, a)} / \sum_{b \in V} e^{\theta(s, b)}$ be the softmax policy,
$P(s) = \prod_{i < t} \pi(s_i \mid s_0, \dots, s_{i-1})$ the probability that a text written token
by token with $\pi$ begins with a sequence $s$ of $t \le H$ tokens, $R$ a real reward of the texts
of $H$ tokens, $J(\theta) = \sum_x P(x) R(x)$ the expected reward, the sum over the texts $x$ of $H$
tokens, $Q(s) = \sum_{x \text{ begins with } s} P(x) R(x) / P(s)$ the mean reward of the texts that
begin with $s$, $s a$ the sequence $s$ followed by the token $a$, and
$g(s, a) = P(s)\, \pi(a \mid s)\, (Q(s a) - Q(s))$ for a partial text $s$ and a token $a$. If
$0 \le R(x) \le 1$ for every text $x$, then
$$\sum_s \sum_a g(s, a)^2 \le 2 H\, J(\theta)^2 (1 - J(\theta))^2.$$

Source: derived here. Background: for $H = 1$, bounds of the gradient and limits of the speed of
softmax policy gradient methods are studied by J. Mei, C. Xiao, C. Szepesvári and D. Schuurmans, *On
the Global Convergence Rates of Softmax Policy Gradient Methods*, Proceedings of the 37th
International Conference on Machine Learning (ICML), 2020 (not read; unverified). -/
theorem speed_limit (θ : PartialText V H → V → ℝ) {R : (Fin H → V) → ℝ}
    (hR : ∀ x, 0 ≤ R x ∧ R x ≤ 1) :
    gradientNormSq θ R ≤
      2 * H * expectedReward θ R ^ 2 * (1 - expectedReward θ R) ^ 2 := by
  obtain ⟨-, -, -, hrec, -⟩ := reward_gradient θ R
  set J := expectedReward θ R
  have hp : ∀ p : PartialText V H, ∑ a, gradient θ R p a ^ 2 ≤
      2 * (textProb θ p.1 p.2 *
        (rewardAfter θ R p.1 p.2 * (1 - rewardAfter θ R p.1 p.2))) ^ 2 := by
    intro p
    have h := sum_sq_centred_le (w := softmax (θ p))
      (u := fun a => rewardAfter θ R (p.1 + 1) (Fin.snoc (α := fun _ => V) p.2 a))
      (fun a => (softmax_pos _ a).le) (sum_softmax _)
      (fun a => rewardAfter_bounds θ hR (Nat.succ_le_of_lt p.1.isLt) _) (hrec p)
    calc ∑ a, gradient θ R p a ^ 2 = textProb θ p.1 p.2 ^ 2 * ∑ a, (softmax (θ p) a *
          (rewardAfter θ R (p.1 + 1) (Fin.snoc (α := fun _ => V) p.2 a) -
            rewardAfter θ R p.1 p.2)) ^ 2 := by
          rw [mul_sum]
          exact sum_congr rfl fun a _ => by rw [gradient]; ring
      _ ≤ textProb θ p.1 p.2 ^ 2 *
          (2 * (rewardAfter θ R p.1 p.2 * (1 - rewardAfter θ R p.1 p.2)) ^ 2) :=
          mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = _ := by ring
  have hlen : ∀ t : Fin H, ∑ s : Fin t → V, 2 * (textProb θ t s *
      (rewardAfter θ R t s * (1 - rewardAfter θ R t s))) ^ 2 ≤ 2 * (J * (1 - J)) ^ 2 := by
    intro t
    obtain ⟨h0, h1⟩ := sum_textProb_mul_le θ hR t.isLt.le
    rw [← mul_sum]
    gcongr
    exact (sum_sq_le_sq_sum_of_nonneg fun s _ => mul_nonneg (textProb_pos θ t s).le
      (mul_nonneg (rewardAfter_bounds θ hR t.isLt.le s).1
        (by linarith [(rewardAfter_bounds θ hR t.isLt.le s).2]))).trans
      (pow_le_pow_left₀ h0 h1 2)
  calc gradientNormSq θ R = ∑ t : Fin H, ∑ s : Fin t → V, ∑ a, gradient θ R ⟨t, s⟩ a ^ 2 :=
        Fintype.sum_sigma _
    _ ≤ ∑ t : Fin H, ∑ s : Fin t → V, 2 * (textProb θ t s *
          (rewardAfter θ R t s * (1 - rewardAfter θ R t s))) ^ 2 :=
        sum_le_sum fun t _ => sum_le_sum fun s _ => hp ⟨t, s⟩
    _ ≤ ∑ _t : Fin H, 2 * (J * (1 - J)) ^ 2 := sum_le_sum fun t _ => hlen t
    _ = 2 * H * J ^ 2 * (1 - J) ^ 2 := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring


/-! ### One right text
-/

-- The softmax of the logits `log q` and `log (1 - q)`.
private lemma softmax_bit {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (b : Bool) :
    softmax (fun b : Bool => if b then log q else log (1 - q)) b = if b then q else 1 - q := by
  have h1 : (0 : ℝ) < 1 - q := by linarith
  simp only [softmax, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, exp_log hq0, exp_log h1,
    add_sub_cancel, div_one]
  cases b <;> simp [exp_log hq0, exp_log h1]

-- The reward mass in the example: `q ^ H` after the partial text of right tokens, `0` otherwise.
private lemma rewardMass_bit {H : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {t : ℕ} (ht : t ≤ H)
    (s : Fin t → Bool) :
    rewardMass (fun _ b => if b then log q else log (1 - q) : PartialText Bool H → Bool → ℝ)
      (fun x => if ∀ i, x i = true then 1 else 0) ht s =
      if s = fun _ => true then q ^ H else 0 := by
  classical
  have hP : textProb (fun _ b => if b then log q else log (1 - q) : PartialText Bool H → Bool → ℝ)
      H (fun _ => true) = q ^ H := by
    rw [textProb_eq_prod]
    have : ∀ i : Fin H, softmax (logitsAfter
        (fun _ b => if b then log q else log (1 - q) : PartialText Bool H → Bool → ℝ) i
        (Fin.take i i.isLt.le fun _ => true)) true = q := fun i => by
      simp only [logitsAfter, i.isLt, ↓reduceDIte]
      rw [softmax_bit hq0 hq1]
      rfl
    simp only [this, prod_const, card_univ, Fintype.card_fin]
  have hR : ∀ x : Fin H → Bool, (if ∀ i, x i = true then (1 : ℝ) else 0) =
      if x = fun _ => true then 1 else 0 := fun x => by
    simp only [funext_iff]
  have htake : Fin.take t ht (fun _ : Fin H => true) = fun _ => true := by
    funext i
    simp [Fin.take_apply]
  unfold rewardMass
  simp only [hR, mul_ite, mul_one, mul_zero]
  have e : ∀ x : Fin H → Bool, (if Fin.take t ht x = s then (if x = fun _ => true then
      textProb (fun _ b => if b then log q else log (1 - q) : PartialText Bool H → Bool → ℝ) H x
      else 0) else 0) = if x = fun _ => true then (if s = fun _ => true then q ^ H else 0)
      else 0 := fun x => by
    by_cases hx : x = fun _ => true
    · subst hx
      rw [htake, hP]
      by_cases hs : s = fun _ => true
      · simp [hs]
      · simp [hs, Ne.symm hs]
    · simp [hx]
  rw [sum_congr rfl fun x _ => e x, sum_ite_eq']
  simp

-- The squared norm of the gradient in the example.
private lemma example_values {H : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    expectedReward (fun _ b => if b then log q else log (1 - q) : PartialText Bool H → Bool → ℝ)
      (fun x => if ∀ i, x i = true then 1 else 0) = q ^ H ∧
    gradientNormSq (fun _ b => if b then log q else log (1 - q) : PartialText Bool H → Bool → ℝ)
      (fun x => if ∀ i, x i = true then 1 else 0) = 2 * H * (1 - q) ^ 2 * q ^ (2 * H) := by
  classical
  refine ⟨?_, ?_⟩
  · have h := (reward_gradient
      (fun _ b => if b then log q else log (1 - q) : PartialText Bool H → Bool → ℝ)
      (fun x => if ∀ i, x i = true then 1 else 0)).2.1
    rw [rewardAfter_eq _ _ (Nat.zero_le H), rewardMass_bit hq0 hq1, textProb_eq_prod,
      Fin.prod_univ_zero, div_one] at h
    rw [← h]
    simp [Subsingleton.elim (fun i : Fin 0 => i.elim0) fun _ => true]
  · have hsnoc : ∀ (t : ℕ) (s : Fin t → Bool) (a : Bool),
        (Fin.snoc (α := fun _ => Bool) s a = fun _ => true) ↔ (s = fun _ => true) ∧ a = true :=
      fun t s a => by
        have : (fun _ : Fin (t + 1) => true) =
            Fin.snoc (α := fun _ => Bool) (fun _ => true) true := by
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
        rw [this, Fin.snoc_inj]
    have hp : ∀ (t : Fin H) (s : Fin t → Bool), ∑ a, gradient
        (fun _ b => if b then log q else log (1 - q) : PartialText Bool H → Bool → ℝ)
        (fun x => if ∀ i, x i = true then 1 else 0) ⟨t, s⟩ a ^ 2 =
        if s = fun _ => true then 2 * (1 - q) ^ 2 * q ^ (2 * H) else 0 := by
      intro t s
      simp only [gradient_eq, rewardMass_bit hq0 hq1, hsnoc, softmax_bit hq0 hq1,
        Fintype.sum_bool]
      by_cases hs : s = fun _ => true
      · simp only [hs, and_true, ↓reduceIte, Bool.false_eq_true, and_false]
        ring
      · simp [hs]
    unfold gradientNormSq
    rw [Fintype.sum_sigma]
    simp only [hp, sum_ite_eq', mem_univ, ↓reduceIte, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring

/-- **For $H \ge 1$, two tokens, the reward $1$ for the text of $H$ right tokens and $0$ for the
other texts, and the softmax policy with its own logits after every partial text that writes the
right token with probability $0 < q < 1$, the expected reward is $J = q^H$ and the squared norm of
the gradient is $2 H (1 - q)^2 q^{2H}$; so for every $c < 2H$ some table of logits and some reward
with values in $[0, 1]$ have a squared gradient norm larger than $c J^2 (1 - J)^2$.** Let $H \ge 1$,
let the tokens be `true` (right) and `false`, let $0 < q < 1$, and give every partial text $s$, a
sequence of $t < H$ tokens, the logits $\theta(s, \mathtt{true}) = \log q$ and
$\theta(s, \mathtt{false}) = \log (1 - q)$, so that the softmax policy writes `true` with
probability $q$ after every partial text. Although the numerical logits are the same after every
prefix, they stay independent coordinates; the parameters are not tied. Let $R(x) = 1$ if every
token of the text $x$ is `true` and $R(x) = 0$ otherwise, $J = \sum_x P(x) R(x)$ the expected
reward, the sum over the texts $x$ of $H$ tokens with their probabilities $P(x)$, and
$\|g\|^2 = \sum_s \sum_a g(s, a)^2$ with $g(s, a) = P(s)\, \pi(a \mid s)\, (Q(s a) - Q(s))$, where
$P(s)$ is the probability that a text begins with $s$ and $Q(s)$ the mean reward of the texts that
begin with $s$. Then:

1. $J = q^H$;
2. $\|g\|^2 = 2 H (1 - q)^2 q^{2H}$;
3. $\|g\|^2 = 2 H \bigl((1 - q)/(1 - q^H)\bigr)^2 J^2 (1 - J)^2$;
4. for every real $c < 2 H$ there are a table of logits for the partial texts and a reward of the
   texts with values in $[0, 1]$ for which $\|g\|^2 > c\, J^2 (1 - J)^2$.

Source: derived here. -/
theorem speed_limit_sharp {H : ℕ} (hH : 1 ≤ H) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    let θ : PartialText Bool H → Bool → ℝ := fun _ b => if b then log q else log (1 - q)
    let R : (Fin H → Bool) → ℝ := fun x => if ∀ i, x i = true then 1 else 0
    expectedReward θ R = q ^ H ∧
    gradientNormSq θ R = 2 * H * (1 - q) ^ 2 * q ^ (2 * H) ∧
    gradientNormSq θ R =
      2 * H * ((1 - q) / (1 - q ^ H)) ^ 2 *
        (expectedReward θ R ^ 2 * (1 - expectedReward θ R) ^ 2) ∧
    ∀ c < 2 * (H : ℝ), ∃ (η : PartialText Bool H → Bool → ℝ) (S : (Fin H → Bool) → ℝ),
      (∀ x, 0 ≤ S x ∧ S x ≤ 1) ∧
      c * expectedReward η S ^ 2 * (1 - expectedReward η S) ^ 2 < gradientNormSq η S := by
  intro θ R
  obtain ⟨hJ, hG⟩ := example_values (H := H) hq0 hq1
  have hqH : q ^ H < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  refine ⟨hJ, hG, ?_, fun c hc => ?_⟩
  · rw [hG, hJ]
    have : (1 : ℝ) - q ^ H ≠ 0 := by linarith
    field_simp
    ring
  · have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
    have hR01 : ∀ x : Fin H → Bool, (0 : ℝ) ≤ (if ∀ i, x i = true then 1 else 0) ∧
        (if ∀ i, x i = true then (1 : ℝ) else 0) ≤ 1 := fun x => by
      split_ifs <;> norm_num
    rcases le_or_gt c 0 with hc0 | hc0
    · refine ⟨fun _ b => if b then log (1 / 2) else log (1 - 1 / 2),
        fun x => if ∀ i, x i = true then 1 else 0, hR01, ?_⟩
      obtain ⟨hJ', hG'⟩ := example_values (H := H) (q := 1 / 2) (by norm_num) (by norm_num)
      rw [hJ', hG']
      have h1 : c * ((1 / 2 : ℝ) ^ H) ^ 2 * (1 - (1 / 2 : ℝ) ^ H) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc0 (sq_nonneg _))
          (sq_nonneg _)
      have h2 : 0 < 2 * (H : ℝ) * (1 - 1 / 2) ^ 2 * (1 / 2) ^ (2 * H) := by positivity
      linarith
    · set r := c / (2 * H) with hr
      have hr0 : 0 < r := div_pos hc0 (by positivity)
      have hr1 : r < 1 := by rw [hr, div_lt_one (by positivity)]; exact hc
      set q' := (1 - r) / 2 with hq'
      have hq'0 : 0 < q' := by rw [hq']; linarith
      have hq'1 : q' < 1 := by rw [hq']; linarith
      refine ⟨fun _ b => if b then log q' else log (1 - q'),
        fun x => if ∀ i, x i = true then 1 else 0, hR01, ?_⟩
      obtain ⟨hJ', hG'⟩ := example_values (H := H) hq'0 hq'1
      rw [hJ', hG']
      have hpow : 0 < q' ^ (2 * H) := pow_pos hq'0 _
      have hqH' : 0 ≤ q' ^ H ∧ q' ^ H ≤ 1 := ⟨pow_nonneg hq'0.le _, pow_le_one₀ hq'0.le hq'1.le⟩
      have hsq : (1 - q' ^ H) ^ 2 ≤ 1 := by nlinarith
      have hc' : c = 2 * H * r := by rw [hr]; field_simp
      have hkey : r < (1 - q') ^ 2 := by rw [hq']; nlinarith
      have e : (q' ^ H) ^ 2 = q' ^ (2 * H) := by rw [← pow_mul, mul_comm]
      rw [e]
      calc c * q' ^ (2 * H) * (1 - q' ^ H) ^ 2 ≤ c * q' ^ (2 * H) :=
            mul_le_of_le_one_right (by positivity) hsq
        _ = 2 * H * r * q' ^ (2 * H) := by rw [hc']
        _ < 2 * H * (1 - q') ^ 2 * q' ^ (2 * H) := by gcongr

/-- **For a softmax policy with its own logits after every partial text and rewards in $[0, 1]$:
along the exact gradient flow, $J$ is nondecreasing and, if $J(0) > 0$, $1/J$ decreases by at most
$2H$ per unit of time.** Let $V$ be a finite nonempty set of tokens, $H \ge 0$ an integer, and
$\theta$ a table that gives its own vector of logits $\theta(s, \cdot) \in \mathbb{R}^V$ to every
partial text $s$, a sequence $s = (s_0, \dots, s_{t-1})$ of $t < H$ tokens. Let
$\pi(a \mid s) = e^{\theta(s, a)} / \sum_{b \in V} e^{\theta(s, b)}$ be the softmax policy,
$P(s) = \prod_{i < t} \pi(s_i \mid s_0, \dots, s_{i-1})$ the probability that a text written token
by token with $\pi$ begins with a sequence $s$ of $t \le H$ tokens, $R$ a real reward of the texts
of $H$ tokens, $J(\theta) = \sum_x P(x) R(x)$ the expected reward, the sum over the texts $x$ of $H$
tokens, $Q(s) = \sum_{x \text{ begins with } s} P(x) R(x) / P(s)$ the mean reward of the texts that
begin with $s$, $s a$ the sequence $s$ followed by the token $a$, and
$g(s, a) = P(s)\, \pi(a \mid s)\, (Q(s a) - Q(s))$ for a partial text $s$ and a token $a$. Let
$0 \le R(x) \le 1$ for every text $x$, and let $\tau \mapsto c(\tau)$ be a curve of tables of
logits, defined for every real $\tau$ and differentiable with $c'(\tau) = g(c(\tau))$ at every
$\tau \ge 0$, where $g(c(\tau))$ is the gradient $g$ for the logits $c(\tau)$; write $J(\tau)$ for
the expected reward with the logits $c(\tau)$. Then:

1. $J'(\tau) = \|g(c(\tau))\|^2$ at every $\tau \ge 0$, the squared Euclidean norm;
2. $J$ is nondecreasing on $[0, \infty)$;
3. if $J(0) > 0$, then $1/J(t) \ge 1/J(0) - 2 H t$ for every $t \ge 0$;
4. if $J(0) > 0$ and $J(t) \ge 1/2$ at a time $t \ge 0$, then $t \ge (1/J(0) - 2)/(2 H)$, where the
   right side is $0$ when $H = 0$.

Source: derived here. Background: for $H = 1$, bounds of the gradient and limits of the speed of
softmax policy gradient methods are studied by J. Mei, C. Xiao, C. Szepesvári and D. Schuurmans, *On
the Global Convergence Rates of Softmax Policy Gradient Methods*, Proceedings of the 37th
International Conference on Machine Learning (ICML), 2020 (not read; unverified). -/
theorem gradient_flow_time {R : (Fin H → V) → ℝ} (hR : ∀ x, 0 ≤ R x ∧ R x ≤ 1)
    {c : ℝ → PartialText V H → V → ℝ}
    (hc : ∀ τ, 0 ≤ τ → HasDerivAt c (gradient (c τ) R) τ) :
    (∀ τ, 0 ≤ τ → HasDerivAt (fun σ => expectedReward (c σ) R) (gradientNormSq (c τ) R) τ) ∧
    MonotoneOn (fun σ => expectedReward (c σ) R) (Set.Ici 0) ∧
    (0 < expectedReward (c 0) R → ∀ t, 0 ≤ t →
      1 / expectedReward (c 0) R - 2 * H * t ≤ 1 / expectedReward (c t) R) ∧
    (0 < expectedReward (c 0) R → ∀ t, 0 ≤ t → 1 / 2 ≤ expectedReward (c t) R →
      (1 / expectedReward (c 0) R - 2) / (2 * H) ≤ t) := by
  set u : ℝ → ℝ := fun σ => expectedReward (c σ) R with hu
  have hderiv : ∀ τ, 0 ≤ τ → HasDerivAt u (gradientNormSq (c τ) R) τ := by
    intro τ hτ
    have h := (reward_gradient (c τ) R).1.comp_hasDerivAt τ (hc τ hτ)
    refine h.congr_deriv ?_
    simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, gradientNormSq, sq]
  have hu01 : ∀ σ, 0 ≤ u σ ∧ u σ ≤ 1 := fun σ => by
    have h := rewardAfter_bounds (c σ) hR (Nat.zero_le H) (fun i => i.elim0)
    rwa [(reward_gradient (c σ) R).2.1] at h
  have hnonneg : ∀ τ, 0 ≤ gradientNormSq (c τ) R := fun τ =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hmono : MonotoneOn u (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (f' := fun τ => gradientNormSq (c τ) R)
      (fun τ hτ => (hderiv τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ => (hderiv τ (interior_subset hτ)).hasDerivWithinAt) fun τ _ => hnonneg τ
  have hbound : 0 < u 0 → ∀ t, 0 ≤ t → 1 / u 0 - 2 * H * t ≤ 1 / u t := by
    intro h0 t ht
    have hpos : ∀ τ, 0 ≤ τ → 0 < u τ := fun τ hτ =>
      lt_of_lt_of_le h0 (hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hτ) hτ)
    have hd : ∀ τ, 0 ≤ τ → HasDerivAt (fun σ => 1 / u σ + 2 * H * σ)
        (-gradientNormSq (c τ) R / u τ ^ 2 + 2 * H) τ := fun τ hτ => by
      have h1 := (hderiv τ hτ).inv (hpos τ hτ).ne'
      have h2 := ((hasDerivAt_id τ).const_mul (2 * (H : ℝ)))
      simp only [one_div]
      exact (h1.add h2).congr_deriv (by ring)
    have hg : MonotoneOn (fun σ => 1 / u σ + 2 * H * σ) (Set.Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (f' := fun τ => -gradientNormSq (c τ) R / u τ ^ 2 + 2 * H)
        (fun τ hτ => (hd τ hτ).continuousAt.continuousWithinAt)
        (fun τ hτ => (hd τ (interior_subset hτ)).hasDerivWithinAt) fun τ hτ => ?_
      have hτ' : 0 ≤ τ := interior_subset hτ
      have hl := speed_limit (c τ) hR
      have hp := hpos τ hτ'
      have h1 := hu01 τ
      have hsq : gradientNormSq (c τ) R ≤ 2 * H * u τ ^ 2 := by
        refine hl.trans ?_
        have : (1 - u τ) ^ 2 ≤ 1 := by nlinarith
        have h2H : (0 : ℝ) ≤ 2 * H * u τ ^ 2 := by positivity
        nlinarith
      have hq : gradientNormSq (c τ) R / u τ ^ 2 ≤ 2 * H := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      rw [neg_div]
      linarith
    have := hg (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
    simp only [mul_zero, add_zero] at this
    linarith
  refine ⟨hderiv, hmono, hbound, fun h0 t ht hhalf => ?_⟩
  have h1 := hbound h0 t ht
  have h2 : 1 / u t ≤ 2 := by
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hhalf)]
    linarith
  rcases Nat.eq_zero_or_pos H with hH | hH
  · simp [hH, ht]
  · rw [div_le_iff₀ (by positivity)]
    linarith

/-- **For a softmax policy with its own logits after every partial text and rewards in $[0, 1]$, the
squared norm of the gradient of the expected reward is at most a quarter of the entropy of the law
of the texts in nats.** Let $V$ be a finite nonempty set of tokens, $H \ge 0$ an integer, and
$\theta$ a table that gives its own vector of logits $\theta(s, \cdot) \in \mathbb{R}^V$ to every
partial text $s$, a sequence $s = (s_0, \dots, s_{t-1})$ of $t < H$ tokens. Let
$\pi(a \mid s) = e^{\theta(s, a)} / \sum_{b \in V} e^{\theta(s, b)}$ be the softmax policy,
$P(s) = \prod_{i < t} \pi(s_i \mid s_0, \dots, s_{i-1})$ the probability that a text written token
by token with $\pi$ begins with a sequence $s$ of $t \le H$ tokens, $R$ a real reward of the texts
of $H$ tokens, $J(\theta) = \sum_x P(x) R(x)$ the expected reward, the sum over the texts $x$ of $H$
tokens, $Q(s) = \sum_{x \text{ begins with } s} P(x) R(x) / P(s)$ the mean reward of the texts that
begin with $s$, $s a$ the sequence $s$ followed by the token $a$, and
$g(s, a) = P(s)\, \pi(a \mid s)\, (Q(s a) - Q(s))$ for a partial text $s$ and a token $a$. Let
$\mathcal{H} = -\sum_x P(x) \log P(x)$ be the entropy of the law of the texts, with $\log$ the
natural logarithm. If $0 \le R(x) \le 1$ for every text $x$, then
$$\sum_s \sum_a g(s, a)^2 \le \mathcal{H} / 4.$$

Source: derived here. -/
theorem entropy_limit (θ : PartialText V H → V → ℝ) {R : (Fin H → V) → ℝ}
    (hR : ∀ x, 0 ≤ R x ∧ R x ≤ 1) :
    gradientNormSq θ R ≤ textEntropy θ / 4 := by
  classical
  obtain ⟨-, -, -, hrec, -⟩ := reward_gradient θ R
  have hp : ∀ p : PartialText V H, ∑ a, gradient θ R p a ^ 2 ≤
      textProb θ p.1 p.2 * (∑ a, negMulLog (softmax (θ p) a)) / 4 := by
    intro p
    have h := sum_sq_centred_le_entropy (w := softmax (θ p))
      (u := fun a => rewardAfter θ R (p.1 + 1) (Fin.snoc (α := fun _ => V) p.2 a))
      (fun a => softmax_pos _ a) (sum_softmax _)
      (fun a => rewardAfter_bounds θ hR (Nat.succ_le_of_lt p.1.isLt) _) (hrec p)
    have hP1 : textProb θ p.1 p.2 ≤ 1 := by
      rw [← sum_textProb θ p.1]
      exact single_le_sum (fun s _ => (textProb_pos θ p.1 s).le) (mem_univ p.2)
    have hP0 := textProb_pos θ p.1 p.2
    have hE : 0 ≤ ∑ a, negMulLog (softmax (θ p) a) := sum_nonneg fun a _ =>
      negMulLog_nonneg (softmax_pos _ a).le (by
        rw [← sum_softmax (θ p)]
        exact single_le_sum (fun b _ => (softmax_pos _ b).le) (mem_univ a))
    calc ∑ a, gradient θ R p a ^ 2 = textProb θ p.1 p.2 ^ 2 * ∑ a, (softmax (θ p) a *
          (rewardAfter θ R (p.1 + 1) (Fin.snoc (α := fun _ => V) p.2 a) -
            rewardAfter θ R p.1 p.2)) ^ 2 := by
          rw [mul_sum]
          exact sum_congr rfl fun a _ => by rw [gradient]; ring
      _ ≤ textProb θ p.1 p.2 ^ 2 * ((∑ a, negMulLog (softmax (θ p) a)) / 4) :=
          mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ ≤ textProb θ p.1 p.2 * ((∑ a, negMulLog (softmax (θ p) a)) / 4) :=
          mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = _ := by ring
  calc gradientNormSq θ R = ∑ t : Fin H, ∑ s : Fin t → V, ∑ a, gradient θ R ⟨t, s⟩ a ^ 2 :=
        Fintype.sum_sigma _
    _ ≤ ∑ t : Fin H, ∑ s : Fin t → V,
          textProb θ t s * (∑ a, negMulLog (softmax (θ ⟨t, s⟩) a)) / 4 :=
        sum_le_sum fun t _ => sum_le_sum fun s _ => hp ⟨t, s⟩
    _ = textEntropy θ / 4 := by
        rw [textEntropy_eq_sum, sum_div]
        exact sum_congr rfl fun t _ => by rw [sum_div]

end Cslib.MachineLearning.TextLearningSpeed
