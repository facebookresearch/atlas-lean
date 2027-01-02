/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.FiniteProbability
import Mathlib.Tactic

/-!
# Ranking two models with dependent answers

Two models answer the same $n$ questions, independently from question to question, and the one with
more right answers is ranked first, a tie being decided by a fair coin. On each question the first
model is right with probability $a$, the second with probability $b \le a$, and both are right with
probability $t$. Does more agreement, a larger $t$ at the same accuracies, make a wrong ranking less
likely?

With the fair coin it never makes it more likely. The chance that the second model is ranked first
does not increase with $t$; it decreases strictly for $n \ge 2$ and $b < a$, and it is $1/2$ for
every $t$ when $a = b$. It is smallest when the second model is right only where the first one is,
$t = b$, where it is $(1 - a + b)^n/2$. So this number bounds it from below, and for $0 < a - b < 1$
a chance at most $\delta > 0$ needs at least $\log(1/(2\delta))/\log(1/(1 - a + b))$ questions. With
a tie counted for one of the models instead, a larger $t$ can raise the chance of a wrong ranking.

* `lead`, `secondAheadChance`, `jointLaw`: the lead of the first model, the chance that the second
  model is ranked first with a fair coin for ties, and the law of one question with accuracies $a$,
  $b$ and both models right with probability $t$.
* `eq_jointLaw`: every law of the outcomes of one question has this form, with $t$ its weight of the
  outcome in which both models are right.
* `antitoneOn_secondAheadChance`: for $b \le a$ the chance does not increase with $t$ on
  $\max(0, a + b - 1) \le t \le b$, it decreases strictly there for $n \ge 2$ and $b < a$, and it is
  $1/2$ when $a = b$.
* `secondAheadChance_ge`: its value $(1 - a + b)^n/2$ at $t = b$ and for $n \le 1$; for $b \le a$,
  this lower bound on the same interval; and for $0 < a - b < 1$, the number of questions that a
  chance at most $\delta > 0$ requires.
* `tie_rule_examples`: on two questions with accuracies $1/2$ and $2/5$, a tie counted for the first
  model, and with accuracies $1/5$ and $1/10$, a tie counted for the second, raising $t$ from $0$ to
  $1/10$ raises the chance of a wrong ranking.
-/

@[expose] public section

open Finset MathlibExt.Probability.FiniteProbability

namespace MathlibExt.Probability.Statistics.RankingWithDependentAnswers

/-- **Lead of the first model.** For the outcomes $\omega_0, \dots, \omega_{n-1}$ of $n$ questions,
each a pair of truth values that says whether the first and the second model answer the question
right, the number of questions answered right by the first model minus the number answered right by
the second.

Source: introduced here as notation. -/
def lead {n : ℕ} (ω : Fin n → Bool × Bool) : ℤ :=
  ∑ i, (((ω i).1.toNat : ℤ) - (ω i).2.toNat)

/-- **Chance that the second model is ranked first for $n$ independent questions with the law $q$, a
tie decided by a fair coin, and the same weighted sum for real weights $q$.** For real weights $q$
of the outcomes of one question and a number $n$ of questions, the sum over the outcomes $\omega$ of
the $n$ questions of $q(\omega_0) \cdots q(\omega_{n-1})$ times $1$ when the lead of the first model
is negative, $1/2$ when it is $0$ and $0$ when it is positive. When $q$ is a law, this is the
probability that the second model has more right answers than the first, plus half the probability
that both have as many, for $n$ independent questions with the law $q$.

Source: introduced here. -/
noncomputable def secondAheadChance (q : Bool × Bool → ℝ) (n : ℕ) : ℝ :=
  expectation (fun ω : Fin n → Bool × Bool => ∏ i, q (ω i))
    (fun ω => if lead ω < 0 then 1 else if lead ω = 0 then 1 / 2 else 0)

/-- **Law of one question with accuracies $a$ and $b$ and both models right with probability $t$,
and the same four weights for real $a$, $b$ and $t$.** For real $a$, $b$ and $t$, the weights $t$,
$a - t$, $b - t$ and $1 - a - b + t$ of the outcomes in which both models are right, only the first
is right, only the second is right and neither is right; an outcome is the pair of truth values of
the answers of the first and of the second model. For $0 \le b \le a \le 1$ and
$\max(0, a + b - 1) \le t \le b$ they are nonnegative and sum to $1$: the law of one question on
which the first model is right with probability $a$, the second with probability $b$, and both with
probability $t$.

Source: introduced here. -/
def jointLaw (a b t : ℝ) : Bool × Bool → ℝ
  | (true, true) => t
  | (true, false) => a - t
  | (false, true) => b - t
  | (false, false) => 1 - a - b + t

/-! ### Means of functions of the lead -/

-- The lead of the first model on one question.
private def gain (x : Bool × Bool) : ℤ := (x.1.toNat : ℤ) - x.2.toNat

private lemma gain_tt : gain (true, true) = 0 := by decide
private lemma gain_tf : gain (true, false) = 1 := by decide
private lemma gain_ft : gain (false, true) = -1 := by decide
private lemma gain_ff : gain (false, false) = 0 := by decide

private lemma lead_eq {n : ℕ} (ω : Fin n → Bool × Bool) : lead ω = ∑ i, gain (ω i) := rfl

-- The weighted sum of `F (lead ω)` under the product weights.
private noncomputable def meanOf (q : Bool × Bool → ℝ) (n : ℕ) (F : ℤ → ℝ) : ℝ :=
  expectation (fun ω : Fin n → Bool × Bool => ∏ i, q (ω i)) fun ω => F (lead ω)

-- The value counted for the second model: one for a win, one half for a tie.
private noncomputable def tieValue (k : ℤ) : ℝ := if k < 0 then 1 else if k = 0 then 1 / 2 else 0

private lemma secondAheadChance_eq (q : Bool × Bool → ℝ) (n : ℕ) :
    secondAheadChance q n = meanOf q n tieValue := rfl

private lemma meanOf_zero (q : Bool × Bool → ℝ) (F : ℤ → ℝ) : meanOf q 0 F = F 0 := by
  simp [meanOf, expectation, lead]

private lemma meanOf_succ (q : Bool × Bool → ℝ) (n : ℕ) (F : ℤ → ℝ) :
    meanOf q (n + 1) F = ∑ x, q x * meanOf q n (fun k => F (gain x + k)) := by
  simp only [meanOf, expectation]
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool × Bool)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, lead_eq,
    Fin.sum_univ_succ]
  ring

private lemma meanOf_const (q : Bool × Bool → ℝ) (n : ℕ) (c : ℝ) :
    meanOf q n (fun _ => c) = c * (∑ x, q x) ^ n := by
  simp only [meanOf, expectation, ← Finset.sum_mul,
    ← Fintype.prod_sum fun (_ : Fin n) (x : Bool × Bool) => q x, prod_const, card_univ,
    Fintype.card_fin]
  ring

private lemma meanOf_add (q : Bool × Bool → ℝ) (n : ℕ) (F G : ℤ → ℝ) :
    meanOf q n (fun k => F k + G k) = meanOf q n F + meanOf q n G := by
  simp only [meanOf, expectation, mul_add, Finset.sum_add_distrib]

private lemma meanOf_smul (q : Bool × Bool → ℝ) (n : ℕ) (c : ℝ) (F : ℤ → ℝ) :
    meanOf q n (fun k => c * F k) = c * meanOf q n F := by
  simp only [meanOf, expectation, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ => by ring

private lemma meanOf_sum {ι : Type*} (s : Finset ι) (q : Bool × Bool → ℝ) (n : ℕ)
    (F : ι → ℤ → ℝ) : meanOf q n (fun k => ∑ j ∈ s, F j k) = ∑ j ∈ s, meanOf q n (F j) := by
  simp only [meanOf, expectation, Finset.mul_sum]
  exact Finset.sum_comm

-- Exchanging the two models exchanges the weights of the two outcomes with one right answer
-- and changes the sign of the lead.
private lemma meanOf_swap (q : Bool × Bool → ℝ) (n : ℕ) (F : ℤ → ℝ) :
    meanOf q n F = meanOf (fun x => q x.swap) n (fun k => F (-k)) := by
  simp only [meanOf, expectation]
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => Equiv.prodComm Bool Bool) _ _
    fun ω => ?_
  have hl : lead (fun i => (ω i).swap) = -lead ω := by
    simp only [lead, Prod.fst_swap, Prod.snd_swap, ← Finset.sum_neg_distrib, neg_sub]
  change (∏ i, q (ω i)) * F (lead ω) =
    (∏ i, q ((ω i).swap).swap) * F (-lead fun i => (ω i).swap)
  simp only [Prod.swap_swap, hl, neg_neg]

/-! ### The derivative in the probability that both models are right -/

-- The derivative of the weights of the law of one question in the probability `t`.
private def slope : Bool × Bool → ℝ
  | (true, true) => 1
  | (true, false) => -1
  | (false, true) => -1
  | (false, false) => 1

private lemma hasDerivAt_jointLaw (a b t : ℝ) (x : Bool × Bool) :
    HasDerivAt (fun s => jointLaw a b s x) (slope x) t := by
  rcases x with ⟨_ | _, _ | _⟩
  · exact (hasDerivAt_id' t).const_add (1 - a - b)
  · exact (hasDerivAt_id' t).const_sub b
  · exact (hasDerivAt_id' t).const_sub a
  · exact hasDerivAt_id' t

-- The second difference along the steps of one question.
private noncomputable def second (F : ℤ → ℝ) (k : ℤ) : ℝ := ∑ x, slope x * F (gain x + k)

private lemma hasDerivAt_meanOf (a b t : ℝ) (m : ℕ) (F : ℤ → ℝ) :
    HasDerivAt (fun s => meanOf (jointLaw a b s) m F)
      (m * meanOf (jointLaw a b t) (m - 1) (second F)) t := by
  induction m generalizing F with
  | zero =>
    simp only [meanOf_zero, Nat.cast_zero, zero_mul]
    exact hasDerivAt_const t (F 0)
  | succ m ih =>
    have hfun : (fun s => meanOf (jointLaw a b s) (m + 1) F) = fun s =>
        ∑ x, jointLaw a b s x * meanOf (jointLaw a b s) m (fun k => F (gain x + k)) := by
      funext s
      exact meanOf_succ _ _ _
    rw [hfun]
    have h := HasDerivAt.fun_sum (u := univ) fun x _ =>
      (hasDerivAt_jointLaw a b t x).mul (ih fun k => F (gain x + k))
    convert h using 1
    have hA : ∑ x, slope x * meanOf (jointLaw a b t) m (fun k => F (gain x + k)) =
        meanOf (jointLaw a b t) m (second F) := by
      rw [show second F = fun k => ∑ j, slope j * F (gain j + k) from rfl,
        meanOf_sum univ _ _ fun j k => slope j * F (gain j + k)]
      simp only [meanOf_smul]
    have hB : ∀ x, second (fun k => F (gain x + k)) = fun k => second F (gain x + k) := by
      intro x
      funext k
      exact Finset.sum_congr rfl fun y _ => by rw [add_left_comm]
    rw [Finset.sum_add_distrib, hA]
    simp only [hB]
    rcases m with _ | m
    · simp
    · have hC : ∑ x, jointLaw a b t x * (((m + 1 : ℕ) : ℝ) *
          meanOf (jointLaw a b t) (m + 1 - 1) (fun k => second F (gain x + k))) =
          ((m + 1 : ℕ) : ℝ) * meanOf (jointLaw a b t) (m + 1) (second F) := by
        rw [meanOf_succ, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by simp only [Nat.add_sub_cancel]; ring
      rw [hC]
      push_cast
      ring

private lemma second_tieValue :
    second tieValue = fun k => 1 / 2 * ((if k = -1 then 1 else 0) - (if k = 1 then 1 else 0)) := by
  funext k
  simp only [second, Fintype.sum_prod_type, Fintype.sum_bool, slope, gain_tt, gain_tf, gain_ft,
    gain_ff, tieValue]
  split_ifs <;> first | (exfalso; omega) | norm_num

-- The derivative of the chance that the second model is ranked first, for `m + 1`
-- questions.
private lemma hasDerivAt_secondAheadChance (a b t : ℝ) (m : ℕ) :
    HasDerivAt (fun s => secondAheadChance (jointLaw a b s) (m + 1))
      ((m + 1) / 2 * (meanOf (fun x => jointLaw a b t x.swap) m (fun k => if k = 1 then 1 else 0)
        - meanOf (jointLaw a b t) m (fun k => if k = 1 then 1 else 0))) t := by
  have h := hasDerivAt_meanOf a b t (m + 1) tieValue
  simp only [Nat.add_sub_cancel, second_tieValue] at h
  have hf : (fun s => secondAheadChance (jointLaw a b s) (m + 1)) =
      fun s => meanOf (jointLaw a b s) (m + 1) tieValue := rfl
  rw [hf]
  convert h using 1
  have h1 := meanOf_swap (jointLaw a b t) m fun k => if k = -1 then (1 : ℝ) else 0
  simp only [neg_inj] at h1
  rw [meanOf_smul, show (fun k : ℤ => (if k = -1 then (1 : ℝ) else 0) - if k = 1 then 1 else 0)
    = fun k => (if k = -1 then (1 : ℝ) else 0) + (-1) * (if k = 1 then 1 else 0) by
      funext k; ring, meanOf_add, meanOf_smul, h1]
  push_cast
  ring

/-! ### Comparing the two outcomes with one right answer -/

-- For nonnegative weights, the outcome in which only the second model is right having at most the
-- weight of that in which only the first is, the weight of a list of outcomes with nonnegative
-- lead does not grow when the models are exchanged.
private lemma prod_swap_le {n : ℕ} {q : Bool × Bool → ℝ} (htt : 0 ≤ q (true, true))
    (hff : 0 ≤ q (false, false)) (hft : 0 ≤ q (false, true))
    (h : q (false, true) ≤ q (true, false)) (ω : Fin n → Bool × Bool) (hω : 0 ≤ lead ω) :
    ∏ i, q (ω i).swap ≤ ∏ i, q (ω i) := by
  classical
  set c : Bool × Bool → ℕ := fun x => (univ.filter fun i => ω i = x).card with hc
  have hcount : ∀ f : Bool × Bool → ℝ, ∏ i, f (ω i) = ∏ x, f x ^ c x := by
    intro f
    rw [← Finset.prod_fiberwise univ ω fun i => f (ω i)]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2], Finset.prod_const]
  have hlead : lead ω = (c (true, false) : ℤ) - c (false, true) := by
    rw [lead_eq, ← Finset.sum_fiberwise univ ω fun i => gain (ω i)]
    have : ∀ x, ∑ i ∈ univ.filter (fun i => ω i = x), gain (ω i) = c x * gain x := by
      intro x
      rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2], Finset.sum_const,
        nsmul_eq_mul]
    simp only [this, Fintype.sum_prod_type, Fintype.sum_bool, gain_tt, gain_tf, gain_ft, gain_ff]
    ring
  have hij : c (false, true) ≤ c (true, false) := by omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hij
  rw [hcount, hcount fun x => q x.swap]
  simp only [Fintype.prod_prod_type, Fintype.prod_bool, Prod.swap_prod_mk]
  rw [hk]
  set u := q (true, false)
  set v := q (false, true)
  have hu : 0 ≤ u := hft.trans h
  have key : v ^ (c (false, true) + k) * u ^ c (false, true) ≤
      u ^ (c (false, true) + k) * v ^ c (false, true) := by
    have e1 : v ^ (c (false, true) + k) * u ^ c (false, true) =
        (u ^ c (false, true) * v ^ c (false, true)) * v ^ k := by ring
    have e2 : u ^ (c (false, true) + k) * v ^ c (false, true) =
        (u ^ c (false, true) * v ^ c (false, true)) * u ^ k := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hft h k)
      (mul_nonneg (pow_nonneg hu _) (pow_nonneg hft _))
  have hA : 0 ≤ q (true, true) ^ c (true, true) * q (false, false) ^ c (false, false) :=
    mul_nonneg (pow_nonneg htt _) (pow_nonneg hff _)
  nlinarith [mul_le_mul_of_nonneg_left key hA]

private lemma meanOf_swap_le {q : Bool × Bool → ℝ} (htt : 0 ≤ q (true, true))
    (hff : 0 ≤ q (false, false)) (hft : 0 ≤ q (false, true))
    (h : q (false, true) ≤ q (true, false)) (m : ℕ) :
    meanOf (fun x => q x.swap) m (fun k => if k = 1 then 1 else 0) ≤
      meanOf q m (fun k => if k = 1 then 1 else 0) := by
  refine Finset.sum_le_sum fun ω _ => ?_
  dsimp only
  split_ifs with hω
  · simp only [mul_one]
    exact prod_swap_le htt hff hft h ω (by rw [hω]; norm_num)
  · simp

private lemma meanOf_swap_lt {q : Bool × Bool → ℝ} (htt : 0 < q (true, true))
    (hff : 0 ≤ q (false, false)) (hft : 0 ≤ q (false, true))
    (h : q (false, true) < q (true, false)) (m : ℕ) :
    meanOf (fun x => q x.swap) (m + 1) (fun k => if k = 1 then 1 else 0) <
      meanOf q (m + 1) (fun k => if k = 1 then 1 else 0) := by
  refine Finset.sum_lt_sum (fun ω _ => ?_) ⟨Fin.cons (true, false) fun _ => (true, true),
    mem_univ _, ?_⟩
  · dsimp only
    split_ifs with hω
    · simp only [mul_one]
      exact prod_swap_le htt.le hff hft h.le ω (by rw [hω]; norm_num)
    · simp
  · have hl : lead (Fin.cons (true, false) fun _ : Fin m => (true, true) :
        Fin (m + 1) → _) = 1 := by
      simp [lead_eq, Fin.sum_univ_succ, gain_tf, gain_tt]
    dsimp only
    rw [hl]
    simp only [↓reduceIte, mul_one, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Prod.swap_prod_mk]
    exact mul_lt_mul_of_pos_right h (pow_pos htt m)

/-! ### Main facts -/

private lemma sum_jointLaw (a b t : ℝ) : ∑ x, jointLaw a b t x = 1 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, jointLaw]
  ring

private lemma tieValue_add_neg (k : ℤ) : tieValue k + tieValue (-k) = 1 := by
  simp only [tieValue]
  split_ifs <;> first | (exfalso; omega) | norm_num

private lemma deriv_nonpos {a b t : ℝ} (hba : b ≤ a) (ht0 : 0 ≤ t) (htb : t ≤ b)
    (ht1 : a + b - 1 ≤ t) (m : ℕ) :
    (m + 1) / 2 * (meanOf (fun x => jointLaw a b t x.swap) m (fun k => if k = 1 then 1 else 0)
      - meanOf (jointLaw a b t) m (fun k => if k = 1 then 1 else 0)) ≤ 0 := by
  have h := meanOf_swap_le (q := jointLaw a b t) ht0 (by simp only [jointLaw]; linarith)
    (by simp only [jointLaw]; linarith) (by simp only [jointLaw]; linarith) m
  have hm : (0 : ℝ) ≤ (m + 1) / 2 := by positivity
  nlinarith

/-- **Real weights of total $1$ on the outcomes of one question are fixed by the weights with which
each of the two models is right and the weight with which both are right.** Let $q$ be real weights
of the outcomes of one question with total $1$, let $t$ be the weight of the outcome in which both
models are right, $a$ the sum of $t$ and the weight in which only the first model is right, and $b$
the sum of $t$ and the weight in which only the second model is right. Then $q$ has the weights $t$,
$a - t$, $b - t$ and $1 - a - b + t$ of the outcomes in which both models are right, only the first
is right, only the second is right and neither is right. For nonnegative weights $a$ and $b$ are the
accuracies of the models, so the law of one question with given accuracies is fixed by the
probability $t$ that both models are right.

Source: derived here. -/
theorem eq_jointLaw {q : Bool × Bool → ℝ} (hq : ∑ x, q x = 1) :
    q = jointLaw (q (true, true) + q (true, false)) (q (true, true) + q (false, true))
      (q (true, true)) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at hq
  funext x
  rcases x with ⟨_ | _, _ | _⟩ <;> simp only [jointLaw] <;> linarith

/-- **For $n$ independent questions and accuracies $0 \le b \le a \le 1$, the chance that the second
model is ranked first, a tie decided by a fair coin, does not increase with the probability $t$ that
both models are right; it decreases strictly for $n \ge 2$ and $b < a$, and it is $1/2$ for every
$t$ when $a = b$.** Let $n \ge 0$ and let $a$, $b$ be real. For real $t$, give the outcomes of one
question in which both models are right, only the first is right, only the second is right and
neither is right the weights $t$, $a - t$, $b - t$ and $1 - a - b + t$, and let $W(t)$ be the sum,
over the outcomes of $n$ questions, of the product of their weights times $1$, $1/2$ or $0$ when the
second model has more, as many or fewer right answers than the first. When the weights are
nonnegative, $W(t)$ is the chance that the second model is ranked first, a tie decided by a fair
coin, for $n$ independent questions. Let $I$ be the interval $\max(0, a + b - 1) \le t \le b$; when
$b \le a$ the weights are nonnegative for $t$ in $I$. Then

1. if $b \le a$, then $W$ does not increase on $I$;
2. if $n \ge 2$ and $b < a$, then $W$ is strictly decreasing on $I$;
3. if $a = b$, then $W(t) = 1/2$ for every real $t$.

Source: derived here, with its proof. -/
theorem antitoneOn_secondAheadChance (n : ℕ) (a b : ℝ) :
    (b ≤ a → AntitoneOn (fun t => secondAheadChance (jointLaw a b t) n)
      (Set.Icc (max 0 (a + b - 1)) b)) ∧
    (2 ≤ n → b < a → StrictAntiOn (fun t => secondAheadChance (jointLaw a b t) n)
      (Set.Icc (max 0 (a + b - 1)) b)) ∧
    (∀ t, secondAheadChance (jointLaw a a t) n = 1 / 2) := by
  refine ⟨fun hba => ?_, fun hn hba => ?_, fun t => ?_⟩
  · rcases n with _ | m
    · intro x _ y _ _
      simp only [secondAheadChance_eq, meanOf_zero, le_refl]
    · refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun x _ => (hasDerivAt_secondAheadChance a b x m).continuousAt.continuousWithinAt)
        (fun x _ => (hasDerivAt_secondAheadChance a b x m).differentiableAt.differentiableWithinAt)
        fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(hasDerivAt_secondAheadChance a b x m).deriv]
      have h0 := (le_max_left 0 (a + b - 1)).trans hx.1.le
      have h1 := (le_max_right 0 (a + b - 1)).trans hx.1.le
      exact deriv_nonpos hba h0 hx.2.le h1 m
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 := ⟨n - 2, by omega⟩
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun x _ => (hasDerivAt_secondAheadChance a b x (m + 1)).continuousAt.continuousWithinAt)
      fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hasDerivAt_secondAheadChance a b x (m + 1)).deriv]
    have h0 := (le_max_left 0 (a + b - 1)).trans_lt hx.1
    have h1 := (le_max_right 0 (a + b - 1)).trans_lt hx.1
    have h := meanOf_swap_lt (q := jointLaw a b x) h0 (by simp only [jointLaw]; linarith)
      (by simp only [jointLaw]; linarith [hx.2]) (by simp only [jointLaw]; linarith) m
    have hm : (0 : ℝ) < ((m + 1 : ℕ) + 1) / 2 := by positivity
    nlinarith
  · have hsym : (fun x => jointLaw a a t x.swap) = jointLaw a a t := by
      funext x
      rcases x with ⟨_ | _, _ | _⟩ <;> rfl
    have h := meanOf_swap (jointLaw a a t) n tieValue
    rw [hsym] at h
    have h2 := meanOf_add (jointLaw a a t) n tieValue fun k => tieValue (-k)
    simp only [tieValue_add_neg, meanOf_const, sum_jointLaw, one_pow, mul_one] at h2
    rw [secondAheadChance_eq]
    linarith

-- The chance when the second model is never right alone.
private lemma meanOf_jointLaw_self (a b : ℝ) (n : ℕ) :
    meanOf (jointLaw a b b) n tieValue = (1 - a + b) ^ n / 2 := by
  classical
  set g : Bool × Bool → ℝ := fun x => if x = (true, false) then 0 else jointLaw a b b x
  have hg : ∑ x, g x = 1 - a + b := by
    simp only [g, Fintype.sum_prod_type, Fintype.sum_bool, jointLaw]
    norm_num
    ring
  have key : ∀ ω : Fin n → Bool × Bool,
      (∏ i, jointLaw a b b (ω i)) * tieValue (lead ω) = (∏ i, g (ω i)) * (1 / 2) := by
    intro ω
    by_cases h1 : ∃ i, ω i = (false, true)
    · obtain ⟨i, hi⟩ := h1
      rw [Finset.prod_eq_zero (mem_univ i) (by rw [hi]; simp [jointLaw]),
        Finset.prod_eq_zero (mem_univ i) (by rw [hi]; simp [g, jointLaw])]
      ring
    · push Not at h1
      have hnn : ∀ j, 0 ≤ gain (ω j) := by
        intro j
        have := h1 j
        rcases hω : ω j with ⟨_ | _, _ | _⟩ <;> simp_all [gain_tt, gain_tf, gain_ff]
      by_cases h2 : ∃ i, ω i = (true, false)
      · obtain ⟨i, hi⟩ := h2
        have hpos : 0 < lead ω := by
          rw [lead_eq]
          have := Finset.single_le_sum (f := fun j => gain (ω j)) (fun j _ => hnn j) (mem_univ i)
          simp only [hi, gain_tf] at this
          omega
        have hg0 : ∏ j, g (ω j) = 0 := Finset.prod_eq_zero (mem_univ i) (by simp [g, hi])
        have ht0 : tieValue (lead ω) = 0 := by
          unfold tieValue
          split_ifs <;> first | (exfalso; omega) | rfl
        rw [hg0, ht0]
        ring
      · push Not at h2
        have h0 : lead ω = 0 := by
          rw [lead_eq]
          refine Finset.sum_eq_zero fun j _ => ?_
          have := h1 j
          have := h2 j
          rcases hω : ω j with ⟨_ | _, _ | _⟩ <;> simp_all [gain_tt, gain_ff]
        have hprod : ∏ i, g (ω i) = ∏ i, jointLaw a b b (ω i) :=
          Finset.prod_congr rfl fun i _ => by simp [g, h2 i]
        rw [h0, hprod]
        simp [tieValue]
  simp only [meanOf, expectation]
  rw [Finset.sum_congr rfl fun ω _ => key ω]
  have := meanOf_const g n (1 / 2)
  simp only [meanOf, expectation] at this
  rw [this, hg]
  ring

/-- **For $n$ independent questions and accuracies $0 \le b \le a \le 1$, the chance that the second
model is ranked first, a tie decided by a fair coin, is at least $(1 - a + b)^n/2$, with equality
when the second model is never right alone or $n \le 1$, so that for $0 < a - b < 1$ a chance at
most $\delta > 0$ needs at least $\log(1/(2\delta))/\log(1/(1 - a + b))$ questions.** Let $n \ge 0$
and let $a$, $b$ be real. For real $t$, give the outcomes of one question in which both models are
right, only the first is right, only the second is right and neither is right the weights $t$,
$a - t$, $b - t$ and $1 - a - b + t$, and let $W(t)$ be the sum, over the outcomes of $n$ questions,
of the product of their weights times $1$, $1/2$ or $0$ when the second model has more, as many or
fewer right answers than the first. When the weights are nonnegative, $W(t)$ is the chance that the
second model is ranked first, a tie decided by a fair coin, for $n$ independent questions. Let $I$
be the interval $\max(0, a + b - 1) \le t \le b$; when $b \le a$ the weights are nonnegative for $t$
in $I$. Then

1. $W(b) = (1 - a + b)^n/2$;
2. if $n \le 1$, then $W(t) = (1 - a + b)^n/2$ for every real $t$;
3. if $b \le a$, then $(1 - a + b)^n/2 \le W(t)$ for every $t$ in $I$;
4. if $b < a < b + 1$, $t$ lies in $I$, $\delta > 0$ and $W(t) \le \delta$, then
   $n \ge \log(1/(2\delta))/\log(1/(1 - a + b))$.

At $t = b$ the weight of the outcome in which only the second model is right is $0$. Item 4 is a
necessary condition on the number of questions; for $\delta \ge 1/2$ its bound is at most $0$ and
says nothing.

Source: derived here, with its proof. -/
theorem secondAheadChance_ge (n : ℕ) (a b : ℝ) :
    secondAheadChance (jointLaw a b b) n = (1 - a + b) ^ n / 2 ∧
    (∀ t, n ≤ 1 → secondAheadChance (jointLaw a b t) n = (1 - a + b) ^ n / 2) ∧
    (b ≤ a → ∀ t ∈ Set.Icc (max 0 (a + b - 1)) b,
      (1 - a + b) ^ n / 2 ≤ secondAheadChance (jointLaw a b t) n) ∧
    (b < a → a < b + 1 → ∀ t ∈ Set.Icc (max 0 (a + b - 1)) b, ∀ δ, 0 < δ →
      secondAheadChance (jointLaw a b t) n ≤ δ →
      Real.log (1 / (2 * δ)) / Real.log (1 / (1 - a + b)) ≤ n) := by
  have hself := meanOf_jointLaw_self a b n
  have hge : b ≤ a → ∀ t ∈ Set.Icc (max 0 (a + b - 1)) b,
      (1 - a + b) ^ n / 2 ≤ secondAheadChance (jointLaw a b t) n := by
    intro hba t ht
    have hb : b ∈ Set.Icc (max 0 (a + b - 1)) b := ⟨ht.1.trans ht.2, le_rfl⟩
    have := (antitoneOn_secondAheadChance n a b).1 hba ht hb ht.2
    simp only [secondAheadChance_eq] at this ⊢
    rw [hself] at this
    exact this
  refine ⟨hself, fun t hn => ?_, hge, fun hba hab t ht δ hδ hW => ?_⟩
  · interval_cases n
    · simp [secondAheadChance_eq, meanOf_zero, tieValue]
    · simp only [secondAheadChance_eq, meanOf_succ, meanOf_zero, Fintype.sum_prod_type,
        Fintype.sum_bool, jointLaw, gain_tt, gain_tf, gain_ft, gain_ff, tieValue]
      norm_num
      ring
  · have hc0 : 0 < 1 - a + b := by linarith
    have hc1 : 1 - a + b < 1 := by linarith
    have h := (hge hba.le t ht).trans hW
    have hpow : (1 - a + b) ^ n ≤ 2 * δ := by linarith
    have hlog : n * Real.log (1 - a + b) ≤ Real.log (2 * δ) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos hc0 n) hpow
    have hneg : Real.log (1 - a + b) < 0 := Real.log_neg hc0 hc1
    rw [one_div, Real.log_inv, one_div, Real.log_inv, div_le_iff₀ (by linarith)]
    nlinarith

/-- **For two independent questions and accuracies $1/2$ and $2/5$, raising the probability that
both models are right from $0$ to $1/10$ raises the probability that the second model has more right
answers from $6/25$ to $27/100$ and lowers the chance that it is ranked first with a fair coin for
ties from $89/200$ to $87/200$; for accuracies $1/5$ and $1/10$ it raises the probability that the
second model has at least as many right answers from $17/25$ to $81/100$.** For two independent
questions with the weights $t$, $a - t$, $b - t$ and $1 - a - b + t$ of the outcomes in which both
models are right, only the first is right, only the second is right and neither is right:

1. for $a = 1/2$ and $b = 2/5$, the probability that the second model has more right answers is
   $6/25$ at $t = 0$ and $27/100$ at $t = 1/10$;
2. for the same accuracies, the chance that the second model is ranked first, a tie decided by a
   fair coin, is $89/200$ at $t = 0$ and $87/200$ at $t = 1/10$;
3. for $a = 1/5$ and $b = 1/10$, the probability that the second model has at least as many right
   answers as the first is $17/25$ at $t = 0$ and $81/100$ at $t = 1/10$.

Item 1 counts a tie for the first model and item 3 for the second.

Source: derived here. -/
theorem tie_rule_examples :
    prob (fun ω : Fin 2 → Bool × Bool => ∏ i, jointLaw (1 / 2) (2 / 5) 0 (ω i))
        {ω | lead ω < 0} = 6 / 25 ∧
      prob (fun ω : Fin 2 → Bool × Bool => ∏ i, jointLaw (1 / 2) (2 / 5) (1 / 10) (ω i))
        {ω | lead ω < 0} = 27 / 100 ∧
      secondAheadChance (jointLaw (1 / 2) (2 / 5) 0) 2 = 89 / 200 ∧
      secondAheadChance (jointLaw (1 / 2) (2 / 5) (1 / 10)) 2 = 87 / 200 ∧
      prob (fun ω : Fin 2 → Bool × Bool => ∏ i, jointLaw (1 / 5) (1 / 10) 0 (ω i))
        {ω | lead ω ≤ 0} = 17 / 25 ∧
      prob (fun ω : Fin 2 → Bool × Bool => ∏ i, jointLaw (1 / 5) (1 / 10) (1 / 10) (ω i))
        {ω | lead ω ≤ 0} = 81 / 100 := by
  have hlt : ∀ q : Bool × Bool → ℝ, prob (fun ω : Fin 2 → Bool × Bool => ∏ i, q (ω i))
      {ω | lead ω < 0} = meanOf q 2 fun k => if k < 0 then 1 else 0 := by
    intro q
    simp only [prob, meanOf, expectation, Finset.sum_filter, mul_ite, mul_one, mul_zero]
  have hle : ∀ q : Bool × Bool → ℝ, prob (fun ω : Fin 2 → Bool × Bool => ∏ i, q (ω i))
      {ω | lead ω ≤ 0} = meanOf q 2 fun k => if k ≤ 0 then 1 else 0 := by
    intro q
    simp only [prob, meanOf, expectation, Finset.sum_filter, mul_ite, mul_one, mul_zero]
  rw [hlt, hlt, hle, hle, secondAheadChance_eq, secondAheadChance_eq]
  simp only [tieValue, meanOf_succ, meanOf_zero, Fintype.sum_prod_type, Fintype.sum_bool,
    jointLaw, gain_tt, gain_tf, gain_ft, gain_ff]
  norm_num

end MathlibExt.Probability.Statistics.RankingWithDependentAnswers
