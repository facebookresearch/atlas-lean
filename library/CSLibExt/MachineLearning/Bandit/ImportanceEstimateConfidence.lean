/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.ImplicitExploration
public import CSLibExt.MachineLearning.Bandit.Exp3Feedback
import Mathlib.Analysis.Complex.ExponentialBounds
import MathlibExt.Analysis.SpecialFunctions.Exp.QuadraticUpperBound
import MathlibExt.Analysis.SpecialFunctions.Log.Inequalities
import MathlibExt.Probability.FiniteProbability

/-!
# Upper confidence bounds for importance-weighted reward estimates

Let a policy for $k$ arms play a reward table $x_t(i) \in [0, 1]$, with positive probabilities
$p_t(i)$ at every history, and let $\hat x_t(j) = x_t(j) \mathbf{1}\{A_t = j\} / p_t(j)$ be the
importance-weighted estimate of arm $j$ in round $t$. Its sum underestimates the cumulative reward
$\sum_t x_t(j)$ by more than $\sum_t s / p_t(j)$ plus $c$ only with small probability: for
$0 < s \le 1$, the probability that this happens for some arm is at most $k e^{-sc}$.

* `expect_exp_sum_sub_importanceEstimate_le_one`: the exponential moment bound.
* `toOuterMeasure_exists_le_sum_sub_importanceEstimate`: the tail, for all arms at once.

In one round, with $u_a = s (x_j - \hat x_j(a)) \le 1$, the bound $e^u \le 1 + u + u^2$ gives
$\mathbb{E}[e^{u}] \le 1 + s^2 x_j^2 / p_j \le e^{s^2 / p_j}$, since the estimate is unbiased with
second moment $x_j^2 / p_j$. The rounds are combined by induction on the horizon, as in
`expect_exp_le_one_and_toOuterMeasure_le`, and the tail follows from Markov's inequality
(`toOuterMeasure_le_of_expect_exp`) and a union bound over the arms.

## References

* P. Auer, N. Cesa-Bianchi, Y. Freund and R. E. Schapire, *The Nonstochastic Multiarmed Bandit
  Problem*, SIAM Journal on Computing 32(1) (2002), 48–77, Section 6, Lemma 6.1.
-/

@[expose] public section

open Finset

namespace Cslib.MachineLearning.Bandit.Adversarial

variable {k : ℕ}

-- one round: the exponential moment of `s (x_j - x̂_j) - s² / p_j` over the arm drawn is at
-- most `1`
private theorem expect_exp_round_le_one (p : PMF (Fin k)) (x : Fin k → ℝ) (j : Fin k)
    (hp : 0 < (p j).toReal) (hx0 : 0 ≤ x j) (hx1 : x j ≤ 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    p.expect (fun a ↦ Real.exp (s * (x j - importanceEstimate j x (fun i ↦ (p i).toReal) a) -
      s ^ 2 / (p j).toReal)) ≤ 1 := by
  set P : Fin k → ℝ := fun i ↦ (p i).toReal with hP
  set e : Fin k → ℝ := fun a ↦ importanceEstimate j x P a with he
  have he0 : ∀ a, 0 ≤ e a := fun a ↦ by
    simp only [he, importanceEstimate]
    split_ifs with h
    · subst h; exact div_nonneg hx0 hp.le
    · exact le_rfl
  have hsum1 : ∑ a, P a = 1 := MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one p
  have hm1 : ∑ a, P a * e a = x j := sum_mul_importanceEstimate j hp
  have hm2 : ∑ a, P a * e a ^ 2 = x j ^ 2 / P j := by
    simp only [he, importanceEstimate]
    rw [Finset.sum_eq_single j (fun b _ hb ↦ by rw [ite_eq_right (fun h ↦ hb h.symm)]; ring)
      (fun h ↦ absurd (Finset.mem_univ j) h), ite_eq_left rfl]
    field_simp
  -- the pointwise quadratic bound
  have hpt : ∀ a, Real.exp (s * (x j - e a)) ≤ 1 + s * (x j - e a) + (s * (x j - e a)) ^ 2 := by
    intro a
    have hu : s * (x j - e a) ≤ 1 := by nlinarith [he0 a]
    set u := s * (x j - e a)
    rcases le_or_gt 0 u with h0 | h0
    · have h := Real.exp_le_one_add_add_exp_one_sub_two_mul_sq h0 hu
      have h3 : Real.exp 1 - 2 ≤ 1 := by linarith [Real.exp_one_lt_three]
      nlinarith [sq_nonneg u]
    · have h := Real.exp_neg_le_one_sub_add_sq (-u) (by linarith)
      rw [neg_neg] at h
      nlinarith
  rw [PMF.expect_eq_sum]
  have hfac : ∀ a, Real.exp (s * (x j - e a) - s ^ 2 / P j) =
      Real.exp (s * (x j - e a)) * Real.exp (-(s ^ 2 / P j)) := fun a ↦ by
    rw [sub_eq_add_neg, Real.exp_add]
  change ∑ a, P a * Real.exp (s * (x j - e a) - s ^ 2 / P j) ≤ 1
  simp_rw [hfac]
  have hE : ∑ a, P a * (1 + s * (x j - e a) + (s * (x j - e a)) ^ 2) ≤ 1 + s ^ 2 / P j := by
    have e1 : ∑ a, P a * (1 + s * (x j - e a) + (s * (x j - e a)) ^ 2) =
        ∑ a, P a + s * (x j * ∑ a, P a - ∑ a, P a * e a) +
          s ^ 2 * (x j ^ 2 * ∑ a, P a - 2 * x j * ∑ a, P a * e a + ∑ a, P a * e a ^ 2) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [e1, hsum1, hm1, hm2]
    have : x j ^ 2 / P j ≤ 1 / P j := div_le_div_of_nonneg_right (by nlinarith) hp.le
    have h2 : s ^ 2 * (x j ^ 2 / P j) ≤ s ^ 2 * (1 / P j) :=
      mul_le_mul_of_nonneg_left this (sq_nonneg s)
    have : s ^ 2 * (1 / P j) = s ^ 2 / P j := by ring
    nlinarith
  calc ∑ a, P a * (Real.exp (s * (x j - e a)) * Real.exp (-(s ^ 2 / P j)))
      = (∑ a, P a * Real.exp (s * (x j - e a))) * Real.exp (-(s ^ 2 / P j)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ ↦ by ring
    _ ≤ (1 + s ^ 2 / P j) * Real.exp (-(s ^ 2 / P j)) := by
        refine mul_le_mul_of_nonneg_right ((Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (hpt a) ENNReal.toReal_nonneg).trans hE) (Real.exp_pos _).le
    _ ≤ Real.exp (s ^ 2 / P j) * Real.exp (-(s ^ 2 / P j)) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (s ^ 2 / P j)])
          (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

-- the deviation of `n + 1` rounds is that of the first `n` rounds plus the term of the last round
private theorem sum_succ_eq' (π : Policy k) (j : Fin k) (s : ℝ) {n : ℕ}
    (x : Fin (n + 1) → Fin k → ℝ) (b : Fin (n + 1) → Fin k) :
    ∑ t : Fin (n + 1), (s * (x t j - importanceEstimate j (x t)
        (fun i ↦ (π t (Fin.take t t.isLt.le (history x b)) i).toReal) (b t)) -
      s ^ 2 / (π t (Fin.take t t.isLt.le (history x b)) j).toReal) =
    ∑ t : Fin n, (s * (Fin.init x t j - importanceEstimate j (Fin.init x t)
        (fun i ↦ (π t (Fin.take t t.isLt.le (history (Fin.init x) (Fin.init b))) i).toReal)
          (Fin.init b t)) -
      s ^ 2 / (π t (Fin.take t t.isLt.le (history (Fin.init x) (Fin.init b))) j).toReal) +
    (s * (x (Fin.last n) j - importanceEstimate j (x (Fin.last n))
        (fun i ↦ (π n (history (Fin.init x) (Fin.init b)) i).toReal) (b (Fin.last n))) -
      s ^ 2 / (π n (history (Fin.init x) (Fin.init b)) j).toReal) := by
  rw [Fin.sum_univ_castSucc]
  rfl

/-- **Exponential moment of the importance-weighted estimates. For a policy $\pi$ for $k$ arms whose
probabilities $p_t(i)$ at every history are positive, a reward table $x_t(i) \in [0, 1]$ over $n$
rounds, the arms $A_t$ drawn from the action law of $\pi$ on $x$, and the importance-weighted
estimates $\hat x_t(j) = x_t(j) \mathbf{1}\{A_t = j\} / p_t(j)$, an arm $j$ and $0 \le s \le 1$:
$\mathbb{E}\big[\exp \sum_{t < n} \big(s (x_t(j) - \hat x_t(j)) - s^2 / p_t(j)\big)\big] \le 1$.**

Source: P. Auer, N. Cesa-Bianchi, Y. Freund and R. E. Schapire, *The Nonstochastic Multiarmed Bandit
Problem*, SIAM Journal on Computing 32(1) (2002), 48–77, Section 6, Lemma 6.1 and its proof, in
substance. -/
theorem expect_exp_sum_sub_importanceEstimate_le_one (π : Policy k)
    (hπ : ∀ t h i, 0 < (π t h i).toReal) (j : Fin k) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∀ {n : ℕ} (x : Fin n → Fin k → ℝ), (∀ t i, x t i ∈ Set.Icc (0 : ℝ) 1) →
      (actionLaw π x).expect (fun a ↦ Real.exp (∑ t : Fin n,
        (s * (x t j - importanceEstimate j (x t)
            (fun i ↦ (π t (Fin.take t t.isLt.le (history x a)) i).toReal) (a t)) -
          s ^ 2 / (π t (Fin.take t t.isLt.le (history x a)) j).toReal))) ≤ 1
  | 0, x, _ => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Real.exp_zero]
    exact (PMF.expect_const _ 1).le
  | n + 1, x, hx => by
    rw [expect_actionLaw_succ]
    refine le_trans (PMF.expect_le_expect fun a ↦ ?_)
      (expect_exp_sum_sub_importanceEstimate_le_one π hπ j hs0 hs1 (Fin.init x)
        fun t i ↦ hx _ _)
    simp only [sum_succ_eq', Fin.init_snoc, Fin.snoc_last, Real.exp_add]
    rw [PMF.expect_const_mul]
    refine (mul_le_mul_of_nonneg_left (expect_exp_round_le_one _ _ j (hπ _ _ j)
      (hx _ j).1 (hx _ j).2 hs0 hs1) (Real.exp_pos _).le).trans (mul_one _).le

/-- **Upper confidence bounds for all arms at once. For a policy $\pi$ for $k$ arms whose
probabilities $p_t(i)$ at every history are positive, a reward table $x_t(i) \in [0, 1]$ over $n$
rounds, the arms $A_t$ drawn from the action law of $\pi$ on $x$, and the importance-weighted
estimates $\hat x_t(j) = x_t(j) \mathbf{1}\{A_t = j\} / p_t(j)$, $0 < s \le 1$ and a real number
$c$: the probability that some arm $j$ has
$\sum_{t < n} \big(x_t(j) - \hat x_t(j) - s / p_t(j)\big) \ge c$ is at most $k e^{-s c}$.**

Source: P. Auer, N. Cesa-Bianchi, Y. Freund and R. E. Schapire, *The Nonstochastic Multiarmed Bandit
Problem*, SIAM Journal on Computing 32(1) (2002), 48–77, Section 6, Lemma 6.1, in substance. -/
theorem toOuterMeasure_exists_le_sum_sub_importanceEstimate (π : Policy k)
    (hπ : ∀ t h i, 0 < (π t h i).toReal) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {n : ℕ}
    (x : Fin n → Fin k → ℝ) (hx : ∀ t i, x t i ∈ Set.Icc (0 : ℝ) 1) (c : ℝ) :
    (actionLaw π x).toOuterMeasure {a | ∃ j, c ≤ ∑ t : Fin n,
        (x t j - importanceEstimate j (x t)
            (fun i ↦ (π t (Fin.take t t.isLt.le (history x a)) i).toReal) (a t) -
          s / (π t (Fin.take t t.isLt.le (history x a)) j).toReal)} ≤
      ENNReal.ofReal (k * Real.exp (-(s * c))) := by
  set f : Fin k → (Fin n → Fin k) → ℝ := fun j a ↦ ∑ t : Fin n,
    (s * (x t j - importanceEstimate j (x t)
        (fun i ↦ (π t (Fin.take t t.isLt.le (history x a)) i).toReal) (a t)) -
      s ^ 2 / (π t (Fin.take t t.isLt.le (history x a)) j).toReal) with hf
  have hsub : {a | ∃ j, c ≤ ∑ t : Fin n,
      (x t j - importanceEstimate j (x t)
          (fun i ↦ (π t (Fin.take t t.isLt.le (history x a)) i).toReal) (a t) -
        s / (π t (Fin.take t t.isLt.le (history x a)) j).toReal)} ⊆
      ⋃ j, {a | s * c ≤ f j a} := by
    rintro a ⟨j, h⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨j, ?_⟩
    have e : f j a = s * ∑ t : Fin n,
        (x t j - importanceEstimate j (x t)
            (fun i ↦ (π t (Fin.take t t.isLt.le (history x a)) i).toReal) (a t) -
          s / (π t (Fin.take t t.isLt.le (history x a)) j).toReal) := by
      rw [hf, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h hs0.le
  calc _ ≤ (actionLaw π x).toOuterMeasure (⋃ j, {a | s * c ≤ f j a}) :=
        MeasureTheory.measure_mono hsub
    _ ≤ ∑ j, (actionLaw π x).toOuterMeasure {a | s * c ≤ f j a} :=
        MeasureTheory.measure_iUnion_fintype_le _ _
    _ ≤ ∑ _j : Fin k, ENNReal.ofReal (Real.exp (-(s * c))) := by
        refine Finset.sum_le_sum fun j _ ↦ (toOuterMeasure_le_of_expect_exp _ _ _).trans ?_
        refine ENNReal.ofReal_le_ofReal ?_
        exact mul_le_of_le_one_right (Real.exp_pos _).le
          (expect_exp_sum_sub_importanceEstimate_le_one π hπ j hs0.le hs1 x hx)
    _ = ENNReal.ofReal (k * Real.exp (-(s * c))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]

end Cslib.MachineLearning.Bandit.Adversarial
