/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.LatentVariable.BernoulliMixture
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Exp
import CSLibExt.Bioinformatics.Regulatory.ChromHMM
import MathlibExt.Probability.Concentration.BoundedDifferences
import Mathlib.Tactic

/-!
# A leak of test answers and the ranking of two models

The weaker of two models has seen a share of the test questions with their answers. How large must
the share be before it ranks above the stronger one? And what does a leak seen by both models do to
their gap?

**Setting.** There are $N$ questions. Before leakage, the answers are mutually independent across
questions and models, with success probabilities $p(i) \in [0, 1]$. A leaked question is counted as
right for the model that has seen it. Scores are numbers of right answers. The mean identities
extend to real parameters outside $[0, 1]$ as sums with signed weights, not as probabilities.

* `leakScore`: the number of right answers with the leaked questions counted as right.
* `mean_leakScore`: the mean number of right answers with the leak $L$ is $|L| + \sum_{i \notin L}
  p(i)$.
* `leak_threshold`: for $N \ge 1$ and constant success probabilities $a$ and $b < 1$, the second
  model, alone given the answers on $L$, has the larger mean score exactly when $|L|/N$ exceeds
  $(a - b)/(1 - b)$.
* `shared_leak`: when both models have seen the same leak, the gap of their mean scores is the sum
  of $a(i) - b(i)$ over the questions outside the leak.
* `prob_reversed`: for $N \ge 1$, mutually independent answers with probabilities in $[0, 1]$ and a
  leak $L$ to the second model alone, the probability of a tie or a ranking opposite to the nonzero
  mean gap $m$ in fractions correct is at most $e^{-2N^2 m^2/(2N - |L|)}$.

**Reading.** With $a = 0.7$ and $b = 0.6$ the weaker model ranks first on average exactly when more
than a quarter of the questions leak to it; on $1000$ questions with $500$ of them leaked, it fails
to rank strictly first with probability less than $10^{-5}$. With $900$ of $1000$ questions leaked
to both models, the mean gap of $100$ right answers becomes $10$ (see the tests).

## References

* C. McDiarmid, *On the method of bounded differences*, Surveys in Combinatorics 1989, London
  Mathematical Society Lecture Note Series 141, Cambridge University Press, 1989.
-/

@[expose] public section

open Finset
open Cslib.MachineLearning.LatentVariable.BernoulliMixture (bernPMF)

namespace Cslib.MachineLearning.TestSetLeak

variable {N : ℕ}

-- The weight as a product over the questions.
private theorem bernPMF_eq_prod (p : Fin N → ℝ) (x : Fin N → Bool) :
    bernPMF p x = ∏ i, if x i then p i else 1 - p i := rfl

/-- **Number of right answers, with the leaked questions counted as right.** For a set $L$ of the
$N$ questions and an answer vector $x$, the number of questions $i$ with $i \in L$ or $x_i =
\mathrm{true}$. For $L = \emptyset$ it is the number of right answers.

Source: introduced here as notation. -/
def leakScore (L : Finset (Fin N)) (x : Fin N → Bool) : ℕ :=
  #{i | i ∈ L ∨ x i = true}

/-! ### Means -/

-- The weights of the answer vectors sum to `1`.
private theorem sum_bernPMF (p : Fin N → ℝ) : ∑ x, bernPMF p x = 1 :=
  Bioinformatics.Regulatory.ChromHMM.sum_bernPMF p

-- The total weight of answer vectors right on question `j` is `p j`.
private theorem sum_bernPMF_mul (p : Fin N → ℝ) (j : Fin N) :
    ∑ x, bernPMF p x * (if x j = true then 1 else 0) = p j := by
  have h := (Fintype.prod_sum fun (i : Fin N) (b : Bool) ↦
    (if b then p i else 1 - p i) * (if i = j then (if b then 1 else 0) else 1)).symm
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false] at h
  have hl : ∀ x : Fin N → Bool, bernPMF p x * (if x j = true then 1 else 0) =
      ∏ i, (if x i then p i else 1 - p i) * (if i = j then (if x i then 1 else 0) else 1) := by
    intro x
    rw [prod_mul_distrib, bernPMF_eq_prod]
    congr 1
    rw [prod_ite_eq']
    simp
  simp_rw [hl, h]
  rw [prod_eq_single j (fun i _ hi ↦ by simp [hi]) (by simp)]
  simp

-- The score as a sum of indicators.
private theorem leakScore_eq (L : Finset (Fin N)) (x : Fin N → Bool) :
    (leakScore L x : ℝ) = ∑ i, if i ∈ L ∨ x i = true then 1 else 0 := by
  rw [leakScore, card_filter, Nat.cast_sum]
  exact sum_congr rfl fun i _ ↦ by split_ifs <;> simp

/-- **For independent answers with success probabilities $p$, and the questions of a set $L$ counted
as right, the mean number of right answers is $|L| + \sum_{i \notin L} p(i)$.**

Let $p(0), \dots, p(N - 1)$ be real numbers and $L$ a set of questions. Then $\sum_x W_p(x)\, S_L(x)
= |L| + \sum_{i \notin L} p(i)$, where $W_p(x) = \prod_i p(i)^{[x_i]}(1 - p(i))^{1 - [x_i]}$ and
$S_L(x)$ is the number of questions $i$ with $i \in L$ or $x_i = \mathrm{true}$. For $p$ with values
in $[0, 1]$ the left side is the mean of $S_L$ under independent answers; for other real $p$ it is a
sum with signed weights.

Source: derived here, with its proof. -/
theorem mean_leakScore (p : Fin N → ℝ) (L : Finset (Fin N)) :
    ∑ x, bernPMF p x * leakScore L x = #L + ∑ i ∈ univ \ L, p i := by
  simp_rw [leakScore_eq, mul_sum]
  rw [sum_comm]
  have hi : ∀ i : Fin N, ∑ x, bernPMF p x * (if i ∈ L ∨ x i = true then 1 else 0) =
      if i ∈ L then 1 else p i := by
    intro i
    by_cases hiL : i ∈ L
    · simp [hiL, sum_bernPMF]
    · simp only [hiL, false_or, ↓reduceIte]
      exact sum_bernPMF_mul p i
  simp_rw [hi]
  rw [sum_ite, sum_const, nsmul_eq_mul, mul_one, filter_mem_eq_inter, univ_inter]
  congr 2
  ext i
  simp

/-- **On $N \ge 1$ questions, a model right with probability $a$ on each question has a smaller mean
number of right answers than a model right with probability $b < 1$ on each question that has seen
the answers to a set $L$ of questions exactly when the share $|L|/N$ of leaked questions exceeds
$(a - b)/(1 - b)$.**

Let $a$ and $b < 1$ be real numbers, $N \ge 1$ and $L$ a set of questions. Then $N a < |L| + (N -
|L|) b$ if and only if $(a - b)/(1 - b) < |L|/N$. For $a, b \in [0, 1]$ the two sides of the first
inequality are the mean numbers of right answers of the two models. The equivalence requires no such
interval restriction. For $a<b$ the threshold is negative, so the strict algebraic comparison holds
for every $L$, including $L=\emptyset$.

Source: derived here, with its proof. -/
theorem leak_threshold {a b : ℝ} (hb : b < 1) (hN : 0 < N) (L : Finset (Fin N)) :
    N * a < #L + (N - #L) * b ↔ (a - b) / (1 - b) < #L / N := by
  have h1 : (0 : ℝ) < 1 - b := by linarith
  have h2 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_lt_div_iff₀ h1 h2]
  constructor <;> intro h <;> nlinarith

/-- **When two models have both seen the answers to the same set $L$ of questions, the difference of
their mean numbers of right answers is the sum of $a(i) - b(i)$ over the questions outside $L$.**

Let $a(i)$ and $b(i)$ be real parameters and $L$ a set of questions counted as right for both
models. For parameters in $[0, 1]$ the weighted sums below are mean scores under independent
answers; otherwise they are sums with signed weights. Then $\sum_x W_a(x) S_L(x) - \sum_y W_b(y)
S_L(y) = \sum_{i \notin L} (a(i) - b(i))$, where $W_p(x) = \prod_i p(i)^{[x_i]}(1 - p(i))^{1 -
[x_i]}$ and $S_L(x)$ is the number of questions $i$ with $i \in L$ or $x_i = \mathrm{true}$.

Source: derived here, with its proof. -/
theorem shared_leak (a b : Fin N → ℝ) (L : Finset (Fin N)) :
    ∑ x, bernPMF a x * leakScore L x - ∑ y, bernPMF b y * leakScore L y =
      ∑ i ∈ univ \ L, (a i - b i) := by
  rw [mean_leakScore, mean_leakScore, sum_sub_distrib]
  ring

/-! ### The probability that the leak reverses the ranking -/

-- The weight of one answer.
private noncomputable def bern (p : Fin N → ℝ) (i : Fin N) (v : Bool) : ℝ :=
  if v then p i else 1 - p i

-- Sums over the joint answers of two models, coordinate by coordinate.
private theorem sum_append (a b : Fin N → ℝ) (G : (Fin N → Bool) → (Fin N → Bool) → ℝ) :
    ∑ z : Fin (N + N) → Bool, (∏ k, Fin.append (bern a) (bern b) k (z k)) *
        G (fun i ↦ z (Fin.castAdd N i)) (fun i ↦ z (Fin.natAdd N i)) =
      ∑ x, ∑ y, bernPMF a x * bernPMF b y * G x y := by
  rw [← (Fin.appendEquiv N N).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  simp only [Fin.appendEquiv_apply, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
    bernPMF_eq_prod, bern]

-- Changing one answer changes a score by at most one, and not at all on a leaked question.
private theorem abs_leakScore_sub_le (L : Finset (Fin N)) {x x' : Fin N → Bool} {i : Fin N}
    (h : ∀ j, j ≠ i → x j = x' j) :
    |(leakScore L x : ℝ) - leakScore L x'| ≤ if i ∈ L then 0 else 1 := by
  rw [leakScore_eq, leakScore_eq, ← sum_sub_distrib,
    sum_eq_single i (fun j _ hj ↦ by rw [h j hj, sub_self]) (by simp)]
  by_cases hi : i ∈ L
  · simp [hi]
  · simp only [hi, false_or, ↓reduceIte]
    split_ifs <;> norm_num

/-- **For mutually independent answers of two models on $N \ge 1$ questions, with only the second
model given the answers on $L$, the probability of a tie or a ranking opposite to the nonzero mean
gap $m$ in fractions correct is at most $e^{-2 N^2 m^2/(2N - |L|)}$.**

Let $a(i), b(i) \in [0, 1]$ be the success probabilities of two models on the questions $i < N$,
with all answers independent, the second model counted as right on every question of $L$. Let $m =
(|L| + \sum_{i \notin L} b(i) - \sum_i a(i))/N$ be the mean gap of the shares of right answers of
the second model over the first. Then

1. if $m > 0$, the second model has at most as many right answers as the first with probability at
   most $e^{-2 N^2 m^2/(2N - |L|)}$;
2. if $m < 0$, the first model has at most as many right answers as the second with probability at
   most $e^{-2 N^2 m^2/(2N - |L|)}$.

Source: McDiarmid's bounded-differences inequality, C. McDiarmid, *On the method of bounded
differences*, Surveys in Combinatorics 1989, London Mathematical Society Lecture Note Series 141,
Cambridge University Press, 1989, applied to $2N$ independent answer coordinates with $2N - |L|$
nonzero change bounds. Derived here: this application, with its proof. -/
theorem prob_reversed (a b : Fin N → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1) (L : Finset (Fin N)) (hN : 0 < N) {m : ℝ}
    (hm : m = (#L + ∑ i ∈ univ \ L, b i - ∑ i, a i) / N) :
    (0 < m → ∑ x, ∑ y, bernPMF a x * bernPMF b y *
        (if leakScore L y ≤ leakScore ∅ x then 1 else 0) ≤
          Real.exp (-2 * N ^ 2 * m ^ 2 / (2 * N - #L))) ∧
    (m < 0 → ∑ x, ∑ y, bernPMF a x * bernPMF b y *
        (if leakScore ∅ x ≤ leakScore L y then 1 else 0) ≤
          Real.exp (-2 * N ^ 2 * m ^ 2 / (2 * N - #L))) := by
  classical
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hLN : (#L : ℝ) ≤ N := by exact_mod_cast (card_le_univ L).trans (by simp)
  set p : Fin (N + N) → Bool → ℝ := Fin.append (bern a) (bern b) with hp
  set f : (Fin (N + N) → Bool) → ℝ := fun z ↦
    ((leakScore L (fun i ↦ z (Fin.natAdd N i)) : ℝ) - leakScore ∅ (fun i ↦ z (Fin.castAdd N i))) /
      N with hf
  set c : Fin (N + N) → ℝ := Fin.append (fun _ ↦ (1 : ℝ) / N) (fun i ↦ if i ∈ L then 0 else 1 / N)
    with hc
  have hp0 : ∀ k v, 0 ≤ p k v := by
    intro k v
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
    · simp only [hp, Fin.append_left, bern]
      split_ifs <;> linarith [ha i]
    · simp only [hp, Fin.append_right, bern]
      split_ifs <;> linarith [hb i]
  have hp1 : ∀ k, ∑ v, p k v = 1 := by
    intro k
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k <;>
      simp only [hp, Fin.append_left, Fin.append_right, bern, Fintype.sum_bool,
        Bool.false_eq_true, ↓reduceIte] <;> ring
  -- the mean of the score difference
  have hmean : ∑ z, (∏ k, p k (z k)) * f z = m := by
    have := sum_append a b fun x y ↦ ((leakScore L y : ℝ) - leakScore ∅ x) / N
    rw [show (∑ z, (∏ k, p k (z k)) * f z) = _ from this]
    have e : ∀ x y, bernPMF a x * bernPMF b y * (((leakScore L y : ℝ) -
        leakScore ∅ x) / N) = (bernPMF a x * (bernPMF b y * leakScore L y) -
          bernPMF b y * (bernPMF a x * leakScore ∅ x)) / N := fun x y ↦ by ring
    simp_rw [e, ← sum_div, sum_sub_distrib, ← mul_sum, ← sum_mul, mean_leakScore,
      sum_bernPMF]
    have h0 := mean_leakScore a ∅
    rw [card_empty, Nat.cast_zero, zero_add, sdiff_empty] at h0
    simp only [one_mul, h0, hm]
  -- bounded differences
  have hbd : ∀ (k : Fin (N + N)) (z z' : Fin (N + N) → Bool),
      (∀ j, j ≠ k → z j = z' j) → |f z - f z'| ≤ c k := by
    intro k z z' hzz
    have hdiv : ∀ u v : ℝ, |u / N - v / N| = |u - v| / N := fun u v ↦ by
      rw [← sub_div, abs_div, abs_of_pos hNr]
    refine Fin.addCases (fun i hzz ↦ ?_) (fun i hzz ↦ ?_) k hzz
    · have hy : (fun j ↦ z (Fin.natAdd N j)) = fun j ↦ z' (Fin.natAdd N j) :=
        funext fun j ↦ hzz _ (by simp [Fin.ext_iff]; omega)
      have hx := abs_leakScore_sub_le ∅ (x := fun j ↦ z (Fin.castAdd N j))
        (x' := fun j ↦ z' (Fin.castAdd N j)) (i := i) fun j hj ↦
          hzz _ ((Fin.castAdd_injective _ _).ne hj)
      simp only [hf, hc, Fin.append_left, hy, hdiv]
      simp only [Finset.notMem_empty, ↓reduceIte] at hx
      rw [show ∀ u v w : ℝ, u - v - (u - w) = -(v - w) from fun u v w ↦ by ring, abs_neg]
      exact div_le_div_of_nonneg_right hx hNr.le
    · have hx : (fun j ↦ z (Fin.castAdd N j)) = fun j ↦ z' (Fin.castAdd N j) :=
        funext fun j ↦ hzz _ (by simp [Fin.ext_iff]; omega)
      have hy := abs_leakScore_sub_le L (x := fun j ↦ z (Fin.natAdd N j))
        (x' := fun j ↦ z' (Fin.natAdd N j)) (i := i) fun j hj ↦
          hzz _ ((Fin.natAdd_injective _ _).ne hj)
      simp only [hf, hc, Fin.append_right, hx, hdiv]
      rw [show ∀ u v w : ℝ, u - w - (v - w) = u - v from fun u v w ↦ by ring]
      split_ifs at hy ⊢ with hiL
      · have : |(leakScore L fun j ↦ z (Fin.natAdd N j) : ℝ) -
            leakScore L fun j ↦ z' (Fin.natAdd N j)| = 0 := le_antisymm hy (abs_nonneg _)
        rw [this, zero_div]
      · exact div_le_div_of_nonneg_right hy hNr.le
  -- the sum of the squared differences
  have hsum : ∑ k, c k ^ 2 = (2 * N - #L) / N ^ 2 := by
    rw [Fin.sum_univ_add]
    simp only [hc, Fin.append_left, Fin.append_right, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have e : ∑ i : Fin N, (if i ∈ L then (0 : ℝ) else 1 / N) ^ 2 = (N - #L) / N ^ 2 := by
      simp only [ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_ite,
        sum_const_zero, zero_add, sum_const, nsmul_eq_mul]
      rw [filter_not, card_sdiff_of_subset (filter_subset _ _), filter_mem_eq_inter, univ_inter,
        card_univ, Fintype.card_fin, Nat.cast_sub (card_le_univ L |>.trans (by simp))]
      field_simp
    rw [e]
    field_simp
    ring
  have hsum0 : 0 < ∑ k, c k ^ 2 := by
    rw [hsum]
    apply div_pos _ (by positivity)
    linarith
  have hexp : -2 * m ^ 2 / ∑ k, c k ^ 2 = -2 * N ^ 2 * m ^ 2 / (2 * N - #L) := by
    rw [hsum]
    have : (2 * (N : ℝ) - #L) ≠ 0 := by linarith
    field_simp
  -- from filtered sums to the two answer vectors
  have hfilter : ∀ P : (Fin (N + N) → Bool) → Prop, ∀ [DecidablePred P],
      ∑ z ∈ univ.filter P, ∏ k, p k (z k) =
        ∑ z, (∏ k, p k (z k)) * (if P z then 1 else 0) := fun P _ ↦ by
    rw [sum_filter]
    exact sum_congr rfl fun z _ ↦ by split_ifs <;> simp
  refine ⟨fun hm0 ↦ ?_, fun hm0 ↦ ?_⟩
  · have h := mcdiarmid_product p hp0 hp1 (fun z ↦ -f z) c hsum0 m hm0
      (fun k z z' hzz ↦ by rw [neg_sub_neg, abs_sub_comm]; exact hbd k z z' hzz)
    have hmn : ∑ y, (∏ i, p i (y i)) * -f y = -m := by
      rw [← hmean, ← sum_neg_distrib]
      exact sum_congr rfl fun y _ ↦ by ring
    rw [hmn, hfilter, hexp] at h
    refine le_trans (le_of_eq ?_) h
    rw [← sum_append a b fun x y ↦ if leakScore L y ≤ leakScore ∅ x then 1 else 0]
    refine sum_congr rfl fun z _ ↦ ?_
    congr 1
    have hiff : (leakScore L (fun i ↦ z (Fin.natAdd N i)) ≤
        leakScore ∅ (fun i ↦ z (Fin.castAdd N i))) ↔ m ≤ -f z - -m := by
      simp only [hf]
      rw [show ∀ u : ℝ, m ≤ -u - -m ↔ u ≤ 0 from fun u ↦ by constructor <;> intro <;> linarith,
        div_le_iff₀ hNr, zero_mul, sub_nonpos, Nat.cast_le]
    simp only [hiff]
  · have h := mcdiarmid_product p hp0 hp1 f c hsum0 (-m) (by linarith) hbd
    rw [hmean, hfilter, neg_sq, hexp] at h
    refine le_trans (le_of_eq ?_) h
    rw [← sum_append a b fun x y ↦ if leakScore ∅ x ≤ leakScore L y then 1 else 0]
    refine sum_congr rfl fun z _ ↦ ?_
    congr 1
    have hiff : (leakScore ∅ (fun i ↦ z (Fin.castAdd N i)) ≤
        leakScore L (fun i ↦ z (Fin.natAdd N i))) ↔ -m ≤ f z - m := by
      simp only [hf]
      rw [show ∀ u : ℝ, -m ≤ u - m ↔ 0 ≤ u from fun u ↦ by constructor <;> intro <;> linarith,
        le_div_iff₀ hNr, zero_mul, sub_nonneg, Nat.cast_le]
    simp only [hiff]

end Cslib.MachineLearning.TestSetLeak
