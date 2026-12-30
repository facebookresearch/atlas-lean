/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.ChernoffInformation
public import MathlibExt.Probability.FiniteProbability

/-!
# Answers per question in group-relative training

Group-relative training draws $G$ answers to a question and compares the reward of each answer with
the mean reward of its group. A group whose answers are all right, or all wrong, has every centred
reward equal to $0$, and then the group-relative estimate of the advantage is $0$ for every answer
(`groupAdvantage_eq_zero_of_sampleVar_eq_zero`). With a budget of $N$ answers, should one draw few
answers to many questions, or many answers to few questions?

Let the answers be of finitely many kinds $a$ (right and wrong, or several reward values), each
answer of the kind $a$ with probability $p_a \ge 0$, independently of the others, where
$\sum_a p_a = 1$. A group of $G \ge 1$ answers is *informative* when its answers are not all of one
kind; this has the probability $S_G = 1 - \sum_a p_a^G$, and for right and wrong answers, right with
probability $p$, $S_G = 1 - p^G - (1 - p)^G$.

* `informativeProb`: the number $S_G = 1 - \sum_a p_a^G$.
* `twoKinds`: the numbers $p$ and $1 - p$ of right and wrong answers, another name for the Bernoulli
  mass vector `bernoulliMass` that the statements use.
* `informative_groups`: for $G \ge 1$, a group is informative with probability $S_G$, and $m$
  independent groups contain on average $m\, S_G$ informative groups.
* `informative_per_answer`: for probabilities $p_a \ge 0$, per answer, groups of two are never worse
  than larger ones, $S_{G+1}/(G + 1) \le S_G/G$ for $G \ge 2$; groups of three are as good exactly
  when at most two kinds have positive probability; and from three on $S_G/G$ decreases strictly
  when some kind has a probability strictly between $0$ and $1$.
* `two_kinds_group_sizes`: for right and wrong answers and $0 \le p \le 1$, groups of two and of
  three give $p(1 - p)$ informative groups per answer, no $G \ge 2$ gives more, and for $0 < p < 1$
  every $G \ge 4$ gives strictly less.
* `squared_signal`: for $G \ge 2$ independent answers, the sum of the squares of the centred rewards
  has mean $(G - 1)\sigma^2$, where $\sigma^2$ is the variance of one reward, $q(1 - q)$ for right
  and wrong answers; per answer $(1 - 1/G)\sigma^2$ increases strictly with $G$ when $\sigma^2 > 0$.

**Reading.** Take the answers to one question independent, with the same law, and look at one
question at a time. To have as many questions as possible with both a right and a wrong answer, take
two or three answers per question: with $N \ge 1$ answers, $N$ divisible by the group size, the
expected number of such questions is $N p (1 - p)$ with groups of two or three, and less with groups
of four or more answers when $0 < p < 1$. With several kinds of rewards, groups of two are never
worse than larger groups. The mean sum of the squares of the centred rewards goes the other way: per
answer it is $(1 - 1/G)\, p (1 - p)$, which increases strictly with $G$ when $0 < p < 1$. Not
claimed: anything on questions of different difficulties beyond what holds for each question, a cost
of a question, dependence between answers, or the speed of learning.

## References

* Z. Shao, P. Wang, Q. Zhu, R. Xu, J. Song, X. Bi, H. Zhang, M. Zhang, Y. K. Li, Y. Wu and D. Guo,
  *DeepSeekMath: Pushing the Limits of Mathematical Reasoning in Open Language Models*, preprint,
  arXiv:2402.03300v3, 2024, Section 4.1.2 (not read; unverified).
* W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. I, 3rd ed., Wiley
  (1968), ch. IX (not read; unverified).
* G. Casella and R. L. Berger, *Statistical Inference*, 2nd ed., Duxbury (2002), Section 5.2 (not
  read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.GroupSize

open Finset MathlibExt.Probability.FiniteProbability
open MathlibExt.InformationTheory (bernoulliMass)

/-- **The probability that a group of answers is informative.** For real numbers $p_a$ indexed by a
finite set of kinds $a$ and a natural number $G$, let $S_G = 1 - \sum_a p_a^G$, with $p^0 = 1$. When
each of $G \ge 1$ independent answers is of the kind $a$ with probability $p_a \ge 0$, where
$\sum_a p_a = 1$, the number $S_G$ is the probability that the $G$ answers are not all of one kind,
that is, that the group is *informative*. For $G = 1$ and $\sum_a p_a = 1$ it is $0$, and for
$G = 0$ it is $1 - K$ for $K$ kinds.

Source: introduced here. -/
noncomputable def informativeProb {α : Type*} [Fintype α] (p : α → ℝ) (G : ℕ) : ℝ :=
  1 - ∑ a, p a ^ G

/-- **Right and wrong answers.** For a real number $p$, the two kinds of answers, right and wrong,
get the numbers $p$ and $1 - p$. For $0 \le p \le 1$ these are the probabilities that an answer is
right and that it is wrong. It is another name for `MathlibExt.InformationTheory.bernoulliMass`.

Source: introduced here. -/
noncomputable abbrev twoKinds (p : ℝ) : Bool → ℝ := bernoulliMass p

-- The groups of `G ≥ 1` answers that are all of one kind are the constant groups, one for each
-- kind.
private theorem filter_constant_eq_image {α : Type*} [Fintype α] [DecidableEq α] {G : ℕ}
    (hG : 1 ≤ G) :
    (univ.filter fun ω : Fin G → α => ¬ ∃ i j, ω i ≠ ω j) = univ.image fun a _ => a := by
  ext ω
  simp only [mem_filter, mem_univ, true_and, mem_image, not_exists, not_not]
  constructor
  · intro h
    exact ⟨ω ⟨0, hG⟩, funext fun i => h ⟨0, hG⟩ i⟩
  · rintro ⟨a, rfl⟩ i j
    rfl

/-- **For a group of $G \ge 1$ independent answers, each of the kind $a$ with probability
$p_a \ge 0$ among finitely many kinds, $\sum_a p_a = 1$, the answers are not all of one kind with
probability $1 - \sum_a p_a^G$, and $m$ independent groups of $G$ answers contain on average
$m\,(1 - \sum_a p_a^G)$ groups whose answers are not all of one kind.** Let the answers to a
question be of finitely many kinds $a$ (for instance right and wrong, or several reward values), and
let each answer be of the kind $a$ with probability $p_a \ge 0$, independently of the others, where
$\sum_a p_a = 1$. Call a group of answers *informative* when its answers are not all of one kind.
Then:

1. a group of $G \ge 1$ answers is informative with probability $1 - \sum_a p_a^G$;
2. for every natural number $m$, the expected number of informative groups among $m$ independent
   groups of $G \ge 1$ answers is $m\,(1 - \sum_a p_a^G)$.

Both identities hold for all real numbers $p_a$ with $\sum_a p_a = 1$, with sums of products of the
$p_a$ in place of probabilities and expectations.

Source: derived here; for two kinds and $G \ge 2$, item 1 is also item 1 of the theorem
`conditionalExpectation_dynamicSampling`. Group-relative training, which compares each answer with
the mean reward of a group of answers to the same question, is the group relative policy
optimization of Z. Shao, P. Wang, Q. Zhu, R. Xu, J. Song, X. Bi, H. Zhang, M. Zhang, Y. K. Li, Y. Wu
and D. Guo, *DeepSeekMath: Pushing the Limits of Mathematical Reasoning in Open Language Models*,
preprint, arXiv:2402.03300v3, 2024, Section 4.1.2 (not read; unverified). -/
theorem informative_groups {α : Type*} [Fintype α] [DecidableEq α] {p : α → ℝ}
    (hp : ∑ a, p a = 1) {G : ℕ} (hG : 1 ≤ G) (m : ℕ) :
    prob (fun ω : Fin G → α => ∏ i, p (ω i)) (univ.filter fun ω => ∃ i j, ω i ≠ ω j) =
      informativeProb p G ∧
    expectation (fun ω : Fin m → Fin G → α => ∏ k, ∏ i, p (ω k i))
      (fun ω => ∑ k, if ∃ i j, ω k i ≠ ω k j then (1 : ℝ) else 0) = m * informativeProb p G := by
  have hprob : prob (fun ω : Fin G → α => ∏ i, p (ω i)) (univ.filter fun ω => ∃ i j, ω i ≠ ω j) =
      informativeProb p G := by
    have h := prob_add_prob_compl (sum_pi_prod_eq_one (ι := Fin G) hp)
      (univ.filter fun ω : Fin G → α => ∃ i j, ω i ≠ ω j)
    have hc : (univ.filter fun ω : Fin G → α => ∃ i j, ω i ≠ ω j)ᶜ =
        univ.filter fun ω : Fin G → α => ¬ ∃ i j, ω i ≠ ω j := by
      ext ω
      simp
    have hinj : Set.InjOn (fun (a : α) (_ : Fin G) => a) (univ : Finset α) :=
      fun a _ b _ hab => congrFun hab ⟨0, hG⟩
    have hconst : prob (fun ω : Fin G → α => ∏ i, p (ω i))
        (univ.filter fun ω : Fin G → α => ¬ ∃ i j, ω i ≠ ω j) = ∑ a, p a ^ G := by
      rw [filter_constant_eq_image hG, prob, sum_image hinj]
      simp
    rw [hc, hconst] at h
    rw [informativeProb]
    linarith
  refine ⟨hprob, ?_⟩
  have hp' : ∑ g : Fin G → α, ∏ i, p (g i) = 1 := sum_pi_prod_eq_one hp
  rw [expectation_sum]
  have hk : ∀ k : Fin m, expectation (fun ω : Fin m → Fin G → α => ∏ k, ∏ i, p (ω k i))
      (fun ω => if ∃ i j, ω k i ≠ ω k j then (1 : ℝ) else 0) = informativeProb p G := by
    intro k
    have h := expectation_pi_eval (ι := Fin m) (p := fun g : Fin G → α => ∏ i, p (g i)) hp' k
      (fun g => if ∃ i j, g i ≠ g j then (1 : ℝ) else 0)
    rw [h, expectation_indicator, hprob]
  rw [Finset.sum_congr rfl fun k _ => hk k]
  simp

-- Three answers are of three different kinds exactly when no two of them are of one kind:
-- inclusion and exclusion for one term of a triple sum.
private theorem distinct_ite {α : Type*} [DecidableEq α] (a b c : α) (x : ℝ) :
    (if a ≠ b ∧ b ≠ c ∧ a ≠ c then x else 0) = x - (if a = b then x else 0) -
      (if b = c then x else 0) - (if a = c then x else 0) +
        2 * (if a = b ∧ b = c then x else 0) := by
  split_ifs <;> grind

-- The probability that three answers are of three different kinds.
private theorem triple_sum_distinct {α : Type*} [Fintype α] [DecidableEq α] {p : α → ℝ}
    (hp : ∑ a, p a = 1) :
    (∑ a, ∑ b, ∑ c, if a ≠ b ∧ b ≠ c ∧ a ≠ c then p a * p b * p c else 0) =
      1 - 3 * ∑ a, p a ^ 2 + 2 * ∑ a, p a ^ 3 := by
  simp only [distinct_ite, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h0 : ∑ a, ∑ b, ∑ c, p a * p b * p c = 1 := by
    have : ∀ a b, ∑ c, p a * p b * p c = p a * p b := fun a b => by
      rw [← Finset.mul_sum, hp, mul_one]
    simp only [this]
    have : ∀ a, ∑ b, p a * p b = p a := fun a => by rw [← Finset.mul_sum, hp, mul_one]
    simp only [this, hp]
  have h1 : ∑ a, ∑ b, ∑ c, (if a = b then p a * p b * p c else 0) = ∑ a, p a ^ 2 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [← Finset.mul_sum, hp]
    ring
  have h2 : ∑ a, ∑ b, ∑ c, (if b = c then p a * p b * p c else 0) = ∑ a, p a ^ 2 := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have : ∀ a, ∑ b, p a * p b * p b = p a * ∑ b, p b ^ 2 := fun a => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    simp only [this, ← Finset.sum_mul, hp, one_mul]
  have h3 : ∑ a, ∑ b, ∑ c, (if a = c then p a * p b * p c else 0) = ∑ a, p a ^ 2 := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have : ∀ a, ∑ b, p a * p b * p a = p a ^ 2 := fun a => by
      rw [show (∑ b, p a * p b * p a) = (p a * p a) * ∑ b, p b by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring, hp]
      ring
    simp only [this]
  have h4 : ∑ a, ∑ b, ∑ c, (if a = b ∧ b = c then p a * p b * p c else 0) = ∑ a, p a ^ 3 := by
    have : ∀ a b, ∑ c, (if a = b ∧ b = c then p a * p b * p c else 0) =
        if a = b then p a * p b * p b else 0 := fun a b => by
      by_cases hab : a = b <;> simp [hab]
    simp only [this, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h2' : ∑ a, ∑ b, ∑ c, 2 * (if a = b ∧ b = c then p a * p b * p c else 0) =
      2 * ∑ a, p a ^ 3 := by
    simp only [← Finset.mul_sum, h4]
  rw [h0, h1, h2, h3, h2']
  ring

-- The drop `D_G = S_{G+1} - S_G` of the probability of an informative group.
private theorem informativeProb_succ {α : Type*} [Fintype α] (p : α → ℝ) (G : ℕ) :
    informativeProb p (G + 1) = informativeProb p G + ∑ a, p a ^ G * (1 - p a) := by
  simp only [informativeProb, pow_succ, mul_sub, mul_one, Finset.sum_sub_distrib]
  ring

-- The drops do not increase: `D_G - D_{G+1} = ∑ p^G (1 - p)^2`.
private theorem drop_sub_drop {α : Type*} [Fintype α] (p : α → ℝ) (G : ℕ) :
    (∑ a, p a ^ G * (1 - p a)) - ∑ a, p a ^ (G + 1) * (1 - p a) =
      ∑ a, p a ^ G * (1 - p a) ^ 2 := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- **For independent answers, each of the kind $a$ with probability $p_a \ge 0$ among finitely many
kinds, $\sum_a p_a = 1$, and $S_G = 1 - \sum_a p_a^G$: per answer, groups of two are never worse
than larger ones, $S_{G+1}/(G + 1) \le S_G/G$ for every $G \ge 2$; groups of three are as good,
$S_3/3 = S_2/2$, exactly when at most two kinds have positive probability; and from three on the
number decreases strictly, $S_{G+1}/(G + 1) < S_G/G$ for every $G \ge 3$, when some kind has a
probability strictly between $0$ and $1$.** Let the answers to a question be of finitely many kinds
$a$, each answer of the kind $a$ with probability $p_a \ge 0$, independently of the others, where
$\sum_a p_a = 1$. A group of $G \ge 1$ answers is informative, that is, its answers are not all of
one kind, with probability $S_G = 1 - \sum_a p_a^G$; for $N$ answers in $N/G$ groups of $G$, with
$N$ divisible by $G$, the expected number of informative groups is $N\, S_G/G$. Then:

1. $3 S_2 - 2 S_3 = \sum p_a\, p_b\, p_c$, the sum over the triples $(a, b, c)$ of pairwise
   different kinds, which is the probability that three answers are of three different kinds;
2. $S_{G+1}/(G + 1) \le S_G/G$ for every $G \ge 2$;
3. $S_3/3 = S_2/2$ exactly when at most two kinds $a$ have $p_a > 0$;
4. if $0 < p_a < 1$ for some kind $a$, then $S_{G+1}/(G + 1) < S_G/G$ for every $G \ge 3$.

Source: derived here. -/
theorem informative_per_answer {α : Type*} [Fintype α] [DecidableEq α] {p : α → ℝ}
    (hp0 : ∀ a, 0 ≤ p a) (hp : ∑ a, p a = 1) :
    3 * informativeProb p 2 - 2 * informativeProb p 3 =
      (∑ a, ∑ b, ∑ c, if a ≠ b ∧ b ≠ c ∧ a ≠ c then p a * p b * p c else 0) ∧
    (∀ G : ℕ, 2 ≤ G →
      informativeProb p (G + 1) / ((G + 1 : ℕ) : ℝ) ≤ informativeProb p G / G) ∧
    (informativeProb p 3 / 3 = informativeProb p 2 / 2 ↔
      (univ.filter fun a => 0 < p a).card ≤ 2) ∧
    ((∃ a, 0 < p a ∧ p a < 1) → ∀ G : ℕ, 3 ≤ G →
      informativeProb p (G + 1) / ((G + 1 : ℕ) : ℝ) < informativeProb p G / G) := by
  set D : ℕ → ℝ := fun G => ∑ a, p a ^ G * (1 - p a) with hD
  set f : ℕ → ℝ := fun G => informativeProb p G - G * D G with hf
  have hT := triple_sum_distinct (p := p) hp
  have hT0 : 0 ≤ ∑ a, ∑ b, ∑ c, (if a ≠ b ∧ b ≠ c ∧ a ≠ c then p a * p b * p c else 0) :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => by
      split_ifs
      · exact mul_nonneg (mul_nonneg (hp0 a) (hp0 b)) (hp0 c)
      · exact le_rfl
  have hS3 : 3 * informativeProb p 2 - 2 * informativeProb p 3 =
      (∑ a, ∑ b, ∑ c, if a ≠ b ∧ b ≠ c ∧ a ≠ c then p a * p b * p c else 0) := by
    rw [hT]
    simp only [informativeProb]
    ring
  have hf2 : f 2 = 3 * informativeProb p 2 - 2 * informativeProb p 3 := by
    have e : ∑ a, p a ^ 2 * (1 - p a) = ∑ a, p a ^ 2 - ∑ a, p a ^ 3 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    simp only [hf, hD, informativeProb]
    rw [e]
    push_cast
    ring
  have hfstep : ∀ G : ℕ, f (G + 1) - f G = (G + 1) * ∑ a, p a ^ G * (1 - p a) ^ 2 := by
    intro G
    simp only [hf, hD]
    rw [informativeProb_succ, ← drop_sub_drop]
    push_cast
    ring
  have hsq : ∀ G : ℕ, 0 ≤ ∑ a, p a ^ G * (1 - p a) ^ 2 := fun G =>
    Finset.sum_nonneg fun a _ => mul_nonneg (pow_nonneg (hp0 a) G) (sq_nonneg _)
  have hmono : ∀ G : ℕ, 2 ≤ G → 0 ≤ f G := by
    intro G hG
    induction G, hG using Nat.le_induction with
    | base => rw [hf2, hS3]; exact hT0
    | succ G hG ih =>
      have h := hfstep G
      have : 0 ≤ ((G : ℝ) + 1) * ∑ a, p a ^ G * (1 - p a) ^ 2 := mul_nonneg (by positivity) (hsq G)
      linarith
  -- `S_{G+1}/(G+1) ≤ S_G/G` is `G D_G ≤ S_G`.
  have hcmp : ∀ G : ℕ, 1 ≤ G → (informativeProb p (G + 1) / ((G + 1 : ℕ) : ℝ) ≤
      informativeProb p G / G ↔ 0 ≤ f G) ∧ (informativeProb p (G + 1) / ((G + 1 : ℕ) : ℝ) <
      informativeProb p G / G ↔ 0 < f G) := by
    intro G hG
    have hG0 : (0 : ℝ) < G := by exact_mod_cast hG
    have hG1 : (0 : ℝ) < ((G + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_div_iff₀ hG1 hG0, div_lt_div_iff₀ hG1 hG0, informativeProb_succ]
    simp only [hf, hD]
    push_cast
    constructor <;> constructor <;> intro h <;> nlinarith
  refine ⟨hS3, fun G hG => (hcmp G (by omega)).1.2 (hmono G hG), ?_, fun ⟨a, ha0, ha1⟩ G hG => ?_⟩
  · -- Equality for groups of two and three.
    have h2 : informativeProb p 3 / 3 = informativeProb p 2 / 2 ↔
        (∑ a, ∑ b, ∑ c, if a ≠ b ∧ b ≠ c ∧ a ≠ c then p a * p b * p c else 0) = 0 := by
      rw [← hS3]
      constructor <;> intro h <;> linarith
    rw [h2]
    have hnn : ∀ a b c, 0 ≤ (if a ≠ b ∧ b ≠ c ∧ a ≠ c then p a * p b * p c else 0) := by
      intro a b c
      split_ifs
      · exact mul_nonneg (mul_nonneg (hp0 a) (hp0 b)) (hp0 c)
      · exact le_rfl
    rw [Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => hnn a b c]
    simp only [mem_univ, true_implies]
    have hiff : ∀ a, (∑ b, ∑ c, (if a ≠ b ∧ b ≠ c ∧ a ≠ c then p a * p b * p c else 0)) = 0 ↔
        ∀ b c, (if a ≠ b ∧ b ≠ c ∧ a ≠ c then p a * p b * p c else 0) = 0 := by
      intro a
      rw [Finset.sum_eq_zero_iff_of_nonneg fun b _ => Finset.sum_nonneg fun c _ => hnn a b c]
      simp only [mem_univ, true_implies]
      exact forall_congr' fun b => by
        rw [Finset.sum_eq_zero_iff_of_nonneg fun c _ => hnn a b c]
        simp only [mem_univ, true_implies]
    simp only [hiff]
    rw [← not_lt, Finset.two_lt_card]
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro h ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩
      have := h a b c
      simp only [ne_eq, hab, hbc, hac, not_false_eq_true, and_self, ↓reduceIte] at this
      exact (mul_pos (mul_pos ha hb) hc).ne' this
    · intro h a b c
      split_ifs with habc
      · obtain ⟨hab, hbc, hac⟩ := habc
        by_contra hne
        apply h
        have hpa : 0 < p a := lt_of_le_of_ne (hp0 a) fun h => hne (by rw [← h]; ring)
        have hpb : 0 < p b := lt_of_le_of_ne (hp0 b) fun h => hne (by rw [← h]; ring)
        have hpc : 0 < p c := lt_of_le_of_ne (hp0 c) fun h => hne (by rw [← h]; ring)
        exact ⟨a, hpa, b, hpb, c, hpc, hab, hac, hbc⟩
      · rfl
  · -- Strict decrease from three on.
    have hpos : ∀ G : ℕ, 0 < ∑ a, p a ^ G * (1 - p a) ^ 2 := fun G =>
      lt_of_lt_of_le (mul_pos (pow_pos ha0 G) (by nlinarith))
        (Finset.single_le_sum (fun b _ => mul_nonneg (pow_nonneg (hp0 b) G) (sq_nonneg _))
          (mem_univ a))
    have hstrict : ∀ G : ℕ, 3 ≤ G → 0 < f G := by
      intro G hG
      induction G, hG using Nat.le_induction with
      | base =>
        have h := hfstep 2
        have h2 := hmono 2 le_rfl
        have : 0 < ((2 : ℕ) + 1 : ℝ) * ∑ a, p a ^ 2 * (1 - p a) ^ 2 :=
          mul_pos (by positivity) (hpos 2)
        push_cast at h this
        linarith
      | succ G hG ih =>
        have h := hfstep G
        have : 0 < ((G : ℝ) + 1) * ∑ a, p a ^ G * (1 - p a) ^ 2 := mul_pos (by positivity) (hpos G)
        linarith
    exact (hcmp G (by omega)).2.2 (hstrict G hG)

/-- **For independent answers, each right with probability $p$ and wrong with probability $1 - p$,
$0 \le p \le 1$, a group of $G \ge 1$ answers has a right and a wrong answer with probability
$a_G = 1 - p^G - (1 - p)^G$; groups of two and of three give $a_G/G = p(1 - p)$ such groups per
answer, no group size $G \ge 2$ gives more, and for $0 < p < 1$ every $G \ge 4$ gives strictly
less.** Let each answer to a question be right with probability $p$ and wrong with probability
$1 - p$, independently of the others, where $0 \le p \le 1$, and let $S_G = 1 - p^G - (1 - p)^G$ be
the number $1 - \sum_a p_a^G$ for the two kinds right and wrong, with $p_a$ equal to $p$ and
$1 - p$. For $G \ge 1$, $S_G$ is the probability $a_G$ that a group of $G$ answers has a right and a
wrong answer. Then:

1. $1 - \sum_a p_a^G = 1 - p^G - (1 - p)^G$ for every natural number $G$;
2. $a_2/2 = p(1 - p)$;
3. $a_3/3 = p(1 - p)$;
4. $a_G/G \le p(1 - p)$ for every $G \ge 2$;
5. if $0 < p < 1$, then $a_G/G < p(1 - p)$ for every $G \ge 4$;
6. $(N/G)\, a_G \le N p (1 - p)$ for every natural number $N$ and every $G \ge 2$.

For $N$ divisible by $G$, the last item says that the expected number of groups with a right and a
wrong answer among $N/G$ groups of $G$ answers is at most $N p (1 - p)$; groups of two reach it for
even $N$ and groups of three for $N$ divisible by $3$.

Source: derived here. -/
theorem two_kinds_group_sizes {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∀ G, informativeProb (bernoulliMass p) G = 1 - p ^ G - (1 - p) ^ G) ∧
    informativeProb (bernoulliMass p) 2 / 2 = p * (1 - p) ∧
    informativeProb (bernoulliMass p) 3 / 3 = p * (1 - p) ∧
    (∀ G : ℕ, 2 ≤ G → informativeProb (bernoulliMass p) G / G ≤ p * (1 - p)) ∧
    (0 < p → p < 1 → ∀ G : ℕ, 4 ≤ G → informativeProb (bernoulliMass p) G / G < p * (1 - p)) ∧
    (∀ N G : ℕ, 2 ≤ G → (N / G : ℝ) * informativeProb (bernoulliMass p) G ≤ N * (p * (1 - p))) := by
  have hform : ∀ G, informativeProb (bernoulliMass p) G = 1 - p ^ G - (1 - p) ^ G := fun G => by
    simp only [informativeProb, bernoulliMass, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    ring
  have h0 : ∀ b, 0 ≤ bernoulliMass p b := fun b => by
    cases b <;> simp [bernoulliMass] <;> linarith
  have h1 : ∑ b, bernoulliMass p b = 1 := by simp [bernoulliMass]
  obtain ⟨-, hmono, -, hstrict⟩ := informative_per_answer h0 h1
  have h2 : informativeProb (bernoulliMass p) 2 / 2 = p * (1 - p) := by rw [hform]; ring
  have h3 : informativeProb (bernoulliMass p) 3 / 3 = p * (1 - p) := by rw [hform]; ring
  -- By induction, `a_G / G ≤ a_2 / 2` for `G ≥ 2`.
  have hle : ∀ G : ℕ, 2 ≤ G → informativeProb (bernoulliMass p) G / G ≤ p * (1 - p) := by
    intro G hG
    induction G, hG using Nat.le_induction with
    | base => rw [← h2]; norm_num
    | succ G hG ih => exact (hmono G hG).trans ih
  refine ⟨hform, h2, h3, hle, fun hp0' hp1' G hG => ?_, fun N G hG => ?_⟩
  · have hex : ∃ b, 0 < bernoulliMass p b ∧ bernoulliMass p b < 1 :=
      ⟨true, by simp [bernoulliMass, hp0', hp1']⟩
    have hlt : ∀ G : ℕ, 4 ≤ G → informativeProb (bernoulliMass p) G / G < p * (1 - p) := by
      intro G hG
      induction G, hG using Nat.le_induction with
      | base =>
        have := hstrict hex 3 le_rfl
        rw [← h3]
        norm_num at this ⊢
        exact this
      | succ G hG ih => exact (hmono G (by omega)).trans_lt ih
    exact hlt G hG
  · have hG0 : (0 : ℝ) < G := by exact_mod_cast (show 0 < G by omega)
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    calc (N / G : ℝ) * informativeProb (bernoulliMass p) G =
          N * (informativeProb (bernoulliMass p) G / G) := by ring
      _ ≤ N * (p * (1 - p)) := mul_le_mul_of_nonneg_left (hle G hG) hN

/-- **For a group of $G \ge 2$ independent answers whose rewards have the variance $\sigma^2$, the
sum of the squares of the centred rewards has mean $(G - 1)\sigma^2$; for a reward $1$ for a right
and $0$ for a wrong answer, right with probability $q$, $\sigma^2 = q(1 - q)$; and per answer,
$(1 - 1/G)\sigma^2$ increases strictly with $G \ge 1$ when $\sigma^2 > 0$.** Let each answer to a
question be of the kind $a$ with probability $p_a \ge 0$ among finitely many kinds, independently of
the others, where $\sum_a p_a = 1$, let $r(a)$ be the reward of an answer of the kind $a$, with mean
$\mu = \sum_a p_a\, r(a)$ and variance $\sigma^2 = \sum_a p_a (r(a) - \mu)^2$, and let
$r_1, \dots, r_G$ be the rewards of a group of $G \ge 2$ answers, with mean
$\bar r = \frac{1}{G} \sum_i r_i$. Then:

1. $E \sum_i (r_i - \bar r)^2 = (G - 1)\, \sigma^2$;
2. for the two kinds right and wrong, with probabilities $q$ and $1 - q$ for $0 \le q \le 1$ and
   rewards $1$ and $0$, $\sigma^2 = q(1 - q)$;
3. if $\sigma^2 > 0$, then $\frac{H - 1}{H}\, \sigma^2 < \frac{H}{H + 1}\, \sigma^2$ for every
   natural number $H \ge 1$.

Items 1 and 2 hold for all real numbers $p_a$ with $\sum_a p_a = 1$ and every real $q$, with sums in
place of means.

Source: item 1 is $G - 1$ times the unbiasedness of the sample variance with divisor $G - 1$
(Bessel's correction), the theorem `expectation_sampleVarUnbiased`, known from G. Casella and R. L.
Berger, *Statistical Inference*, 2nd ed., Duxbury (2002), Section 5.2 (not read; unverified). Item 2
for $0 \le q \le 1$ is the case $n = 1$ of the variance $n q (1 - q)$ of a binomial law: W. Feller,
*An Introduction to Probability Theory and Its Applications*, Vol. I, 3rd ed., Wiley (1968), ch. IX
(not read; unverified); it is also `variance_toMeasure_of_binary`, for a reward with values $0$ and
$1$ under a law. Derived here: item 3, and item 2 for every real $q$, with their proofs. -/
theorem squared_signal {α : Type*} [Fintype α] {p : α → ℝ} (hp : ∑ a, p a = 1)
    {G : ℕ} (hG : 2 ≤ G) (r : α → ℝ) :
    expectation (fun ω : Fin G → α => ∏ i, p (ω i))
        (fun ω => ∑ i, (r (ω i) - sampleMean fun j => r (ω j)) ^ 2) = (G - 1) * variance p r ∧
    (∀ q : ℝ, variance (bernoulliMass q) (fun b => if b then 1 else 0) = q * (1 - q)) ∧
    (0 < variance p r → ∀ H : ℕ, 1 ≤ H →
      ((H : ℝ) - 1) / H * variance p r < (((H + 1 : ℕ) : ℝ) - 1) / ((H + 1 : ℕ) : ℝ) *
        variance p r) := by
  classical
  refine ⟨?_, fun q => ?_, fun hv H hH => ?_⟩
  · have h := expectation_sampleVarUnbiased (ι := Fin G) hp (by simpa using hG) r
    have hG1 : ((Fintype.card (Fin G) : ℝ) - 1) ≠ 0 := by
      have : (2 : ℝ) ≤ Fintype.card (Fin G) := by
        simpa using (show (2 : ℝ) ≤ G by exact_mod_cast hG)
      linarith
    have hsum : (fun ω : Fin G → α => ∑ i, (r (ω i) - sampleMean fun j => r (ω j)) ^ 2) =
        fun ω => ((Fintype.card (Fin G) : ℝ) - 1) * sampleVarUnbiased fun i => r (ω i) := by
      funext ω
      rw [sampleVarUnbiased_eq_sum_div, mul_div_cancel₀ _ hG1]
    rw [hsum, expectation_const_mul, h]
    simp
  · simp only [variance, expectation, bernoulliMass, Fintype.sum_bool, ↓reduceIte,
      Bool.false_eq_true]
    ring
  · have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
    push_cast
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_div_iff₀ hH0 (by positivity)]
    nlinarith

end Cslib.MachineLearning.GroupSize
