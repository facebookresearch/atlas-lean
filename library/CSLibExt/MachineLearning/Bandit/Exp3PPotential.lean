/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.Exp3P
import Mathlib.Analysis.Complex.ExponentialBounds
import MathlibExt.Analysis.SpecialFunctions.Exp.QuadraticUpperBound

/-!
# The potential argument for Exp3.P

Exp3.P keeps for each arm $j$ a score $S_t(j)$, with weight $e^{\gamma S_t(j) / k}$; the initial
score is $\alpha \sqrt{kT} / 3$ and each round adds $(\hat x_j + \alpha / (p_j \sqrt{kT})) / 3$, the
importance-weighted estimate plus a bonus. So $\hat U_j = 3 S_T(j)$ is the estimated return of arm
$j$ plus $\alpha$ times its estimated standard deviation
$\hat\sigma_j = \sqrt{kT} + \sum_t 1 / (p_t(j) \sqrt{kT})$. On every arm sequence, the return of
Exp3.P over the horizon $T$ is at least
$(1 - 5\gamma/3) \max_j \hat U_j - 3 k \ln k / \gamma - 2 \alpha \sqrt{kT} - 2\alpha^2/3$, for
$\alpha \le 2 \sqrt{kT}$.

* `exp3PScore_snoc`, `exp3PScore_zero_eq`: the scores; `exp3PWeight_snoc` and `exp3PWeight_zero` are
  the same facts for the weights.
* `exp3P_step`: one round of the potential argument.
* `exp3P_return_ge`: the bound on every arm sequence.

In one round the exponents $b_j = \frac{\gamma}{3k} (\hat x_j + c_j)$ lie in $[0, 1]$, so
$e^{b} \le 1 + b + b^2$; with $\ln y \le y - 1$ and $(1 - \gamma) w_j / W \le p_j$, the growth of
the potential is bounded by $\sum_j p_j (b_j + b_j^2)$, where $\sum_j p_j \hat x_j = r$,
$\sum_j p_j \hat x_j^2 \le \hat x_a$ and $\sum_j p_j c_j^2 \le k \alpha^2 / (\gamma T)$. Over the
horizon, the potential is at least the weight of the best arm and starts at
$\ln k + \gamma \alpha \sqrt{kT} / (3k)$.

## References

* P. Auer, N. Cesa-Bianchi, Y. Freund and R. E. Schapire, *The Nonstochastic Multiarmed Bandit
  Problem*, SIAM Journal on Computing 32(1) (2002), 48–77, Section 6, Figure 3 and the proof of
  Theorem 6.3.
-/

@[expose] public section

open Finset

namespace Cslib.MachineLearning.Bandit.Adversarial

variable {k : ℕ} (T : ℕ+) (α : Set.Ioi (0 : ℝ)) (γ : Set.Ioc (0 : ℝ) 1)

/-- **One round of the potential argument for Exp3.P. For $k \ge 1$ arms, $T \ge 1$, $\alpha > 0$
with $\alpha \le 2 \sqrt{kT}$, $\gamma \in (0, 1]$, scores $S_j$, the arm $a$ played and its reward
$r \in [0, 1]$: with the probabilities
$p_j = (1 - \gamma) e^{\gamma S_j / k} / \sum_l e^{\gamma S_l / k} + \gamma / k$ of Exp3.P at the
scores, the estimates $\hat x_j = r \mathbf{1}\{j = a\} / p_j$, the bonuses
$c_j = \alpha / (p_j \sqrt{kT})$ and the new scores $S'_j = S_j + (\hat x_j + c_j) / 3$, the factor
$1 - \gamma$ times the growth of $\ln \sum_j e^{\gamma S_j / k}$ is at most
$\frac{\gamma}{3k} (r + k \alpha / \sqrt{kT})$ plus
$2 (\frac{\gamma}{3k})^2 (\sum_j (\hat x_j + c_j) + k \alpha^2 / (\gamma T))$.**

Source: P. Auer, N. Cesa-Bianchi, Y. Freund and R. E. Schapire, *The Nonstochastic Multiarmed Bandit
Problem*, SIAM Journal on Computing 32(1) (2002), 48–77, Section 6, proof of Theorem 6.3, in
substance. -/
theorem exp3P_step [NeZero k] (S : Fin k → ℝ) (a : Fin k) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hα : α.val ≤ 2 * Real.sqrt ((k : ℝ) * (T : ℕ))) :
    (1 - γ.val) * (Real.log (∑ j, Real.exp (γ.val / k * (S j +
        (importanceEstimate j (fun _ ↦ r) (exp3Prob γ S) a +
          α.val / (exp3Prob γ S j * Real.sqrt ((k : ℝ) * (T : ℕ)))) / 3))) -
      Real.log (∑ j, Real.exp (γ.val / k * S j))) ≤
      γ.val / (3 * k) * (r + k * α.val / Real.sqrt ((k : ℝ) * (T : ℕ))) +
        2 * (γ.val / (3 * k)) ^ 2 *
          (∑ j, (importanceEstimate j (fun _ ↦ r) (exp3Prob γ S) a +
            α.val / (exp3Prob γ S j * Real.sqrt ((k : ℝ) * (T : ℕ)))) +
            k * α.val ^ 2 / (γ.val * (T : ℕ))) := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne k))
  have hT : (0 : ℝ) < (T : ℕ) := Nat.cast_pos.2 T.pos
  have hγ0 : (0 : ℝ) < γ.val := γ.2.1
  have hγ1 : γ.val ≤ 1 := γ.2.2
  have hα0 : (0 : ℝ) < α.val := α.2
  set R := Real.sqrt ((k : ℝ) * (T : ℕ)) with hR
  have hR0 : 0 < R := Real.sqrt_pos.2 (mul_pos hk hT)
  have hRR : R ^ 2 = k * (T : ℕ) := Real.sq_sqrt (mul_pos hk hT).le
  set p := exp3Prob γ S with hp
  have hpg : ∀ j, γ.val / k ≤ p j := fun j ↦ exp3Prob_ge hγ1 S j
  have hp0 : ∀ j, 0 < p j := fun j ↦ (div_pos hγ0 hk).trans_le (hpg j)
  set e : Fin k → ℝ := fun j ↦ importanceEstimate j (fun _ ↦ r) p a with he
  set c : Fin k → ℝ := fun j ↦ α.val / (p j * R) with hc
  have he0 : ∀ j, 0 ≤ e j := fun j ↦ by
    simp only [he, importanceEstimate]
    split_ifs
    · exact div_nonneg hr0 (hp0 a).le
    · exact le_rfl
  have hc0 : ∀ j, 0 ≤ c j := fun j ↦ div_nonneg hα0.le (mul_pos (hp0 j) hR0).le
  set η := γ.val / k with hη
  have hη0 : 0 < η := div_pos hγ0 hk
  set b : Fin k → ℝ := fun j ↦ η * ((e j + c j) / 3) with hb
  have hb0 : ∀ j, 0 ≤ b j := fun j ↦ by
    have := he0 j; have := hc0 j
    simp only [hb]; positivity
  -- each exponent is at most `1`
  have hb1 : ∀ j, b j ≤ 1 := by
    intro j
    have h1 : η * e j ≤ 1 := by
      simp only [he, importanceEstimate]
      split_ifs with hja
      · subst hja
        rw [← mul_div_assoc, div_le_one (hp0 j)]
        calc η * r ≤ η * 1 := mul_le_mul_of_nonneg_left hr1 hη0.le
          _ ≤ p j := by linarith [hpg j]
      · simp
    have h2 : η * c j ≤ 2 := by
      simp only [hc]
      rw [← mul_div_assoc, div_le_iff₀ (mul_pos (hp0 j) hR0)]
      have : η * α.val ≤ p j * (2 * R) := by
        calc η * α.val ≤ η * (2 * R) := mul_le_mul_of_nonneg_left hα hη0.le
          _ ≤ p j * (2 * R) := mul_le_mul_of_nonneg_right (hpg j) (by positivity)
      linarith
    simp only [hb]
    linarith
  set W := ∑ j, Real.exp (η * S j) with hW
  have hW0 : 0 < W := Finset.sum_pos (fun j _ ↦ Real.exp_pos _) univ_nonempty
  set q : Fin k → ℝ := fun j ↦ Real.exp (η * S j) / W with hq
  have hq0 : ∀ j, 0 ≤ q j := fun j ↦ div_nonneg (Real.exp_pos _).le hW0.le
  have hpq : ∀ j, (1 - γ.val) * q j ≤ p j := fun j ↦ by
    have : p j = (1 - γ.val) * q j + η := rfl
    linarith
  -- the growth of the total weight
  have hexp : ∀ j, Real.exp (η * (S j + (e j + c j) / 3)) ≤
      Real.exp (η * S j) * (1 + b j + b j ^ 2) := by
    intro j
    rw [mul_add, Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have h := Real.exp_le_one_add_add_exp_one_sub_two_mul_sq (hb0 j) (hb1 j)
    have he2 : Real.exp 1 - 2 ≤ 1 := by linarith [Real.exp_one_lt_three]
    have : (Real.exp 1 - 2) * b j ^ 2 ≤ b j ^ 2 := mul_le_of_le_one_left (sq_nonneg _) he2
    simp only [hb] at h this ⊢
    linarith
  set D := ∑ j, q j * (b j + b j ^ 2) with hD
  have hsum : ∑ j, Real.exp (η * (S j + (e j + c j) / 3)) ≤ W * (1 + D) := by
    refine (Finset.sum_le_sum fun j _ ↦ hexp j).trans (le_of_eq ?_)
    have hWq : ∀ j, W * (q j * (b j + b j ^ 2)) = Real.exp (η * S j) * (b j + b j ^ 2) := by
      intro j
      simp only [hq]
      field_simp
    rw [mul_add, mul_one, hD, Finset.mul_sum, Finset.sum_congr rfl fun j _ ↦ hWq j, hW,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hpos : 0 < ∑ j, Real.exp (η * (S j + (e j + c j) / 3)) :=
    Finset.sum_pos (fun j _ ↦ Real.exp_pos _) univ_nonempty
  have hlog : Real.log (∑ j, Real.exp (η * (S j + (e j + c j) / 3))) - Real.log W ≤ D := by
    rw [← Real.log_div hpos.ne' hW0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hpos hW0)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ hW0]
    linarith
  have hD1 : (1 - γ.val) * D ≤ ∑ j, p j * (b j + b j ^ 2) := by
    rw [hD, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have : 0 ≤ b j + b j ^ 2 := by have := hb0 j; positivity
    calc (1 - γ.val) * (q j * (b j + b j ^ 2)) = ((1 - γ.val) * q j) * (b j + b j ^ 2) := by ring
      _ ≤ p j * (b j + b j ^ 2) := mul_le_mul_of_nonneg_right (hpq j) this
  -- the first-order term
  have hpe : ∑ j, p j * e j = r := by
    simp only [he, importanceEstimate]
    rw [Finset.sum_eq_single a (fun j _ hj ↦ by rw [ite_eq_right hj, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ a) h), ite_eq_left rfl]
    field_simp [(hp0 a).ne']
  have hpc : ∑ j, p j * c j = k * α.val / R := by
    have : ∀ j, p j * c j = α.val / R := fun j ↦ by
      simp only [hc]
      field_simp [(hp0 j).ne']
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hB1 : ∑ j, p j * b j = γ.val / (3 * k) * (r + k * α.val / R) := by
    have : ∑ j, p j * b j = η / 3 * (∑ j, p j * e j + ∑ j, p j * c j) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [hb]; ring
    rw [this, hpe, hpc, hη]
    field_simp
  -- the second-order term
  have hpe2 : ∑ j, p j * e j ^ 2 ≤ ∑ j, (e j + c j) := by
    have h1 : ∑ j, p j * e j ^ 2 = e a * r := by
      simp only [he, importanceEstimate]
      rw [Finset.sum_eq_single a (fun j _ hj ↦ by rw [ite_eq_right hj]; ring)
        (fun h ↦ absurd (Finset.mem_univ a) h), ite_eq_left rfl]
      simp only [ite_true]
      field_simp [(hp0 a).ne']
    have h2 : e a * r ≤ e a := mul_le_of_le_one_right (he0 a) hr1
    have h3 : e a ≤ ∑ j, (e j + c j) :=
      (le_add_of_nonneg_right (hc0 a)).trans (Finset.single_le_sum
        (f := fun j ↦ e j + c j) (fun j _ ↦ add_nonneg (he0 j) (hc0 j)) (Finset.mem_univ a))
    linarith
  have hpc2 : ∑ j, p j * c j ^ 2 ≤ k * α.val ^ 2 / (γ.val * (T : ℕ)) := by
    have : ∀ j, p j * c j ^ 2 ≤ α.val ^ 2 / (γ.val * (T : ℕ)) := by
      intro j
      have e1 : p j * c j ^ 2 = α.val ^ 2 / (p j * (k * (T : ℕ))) := by
        simp only [hc]
        rw [div_pow, mul_pow, hRR]
        field_simp [(hp0 j).ne']
      rw [e1]
      apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      have := hpg j
      rw [div_le_iff₀ hk] at this
      have := mul_le_mul_of_nonneg_right this hT.le
      linarith
    calc ∑ j, p j * c j ^ 2 ≤ ∑ _j : Fin k, α.val ^ 2 / (γ.val * (T : ℕ)) :=
          Finset.sum_le_sum fun j _ ↦ this j
      _ = k * α.val ^ 2 / (γ.val * (T : ℕ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hB2 : ∑ j, p j * b j ^ 2 ≤ 2 * (γ.val / (3 * k)) ^ 2 *
      (∑ j, (e j + c j) + k * α.val ^ 2 / (γ.val * (T : ℕ))) := by
    have hle : ∀ j, p j * b j ^ 2 ≤
        2 * (γ.val / (3 * k)) ^ 2 * (p j * e j ^ 2 + p j * c j ^ 2) := by
      intro j
      have e1 : b j = γ.val / (3 * k) * (e j + c j) := by simp only [hb, hη]; field_simp
      rw [e1]
      have := hp0 j
      have h2 : (e j + c j) ^ 2 ≤ 2 * (e j ^ 2 + c j ^ 2) := by nlinarith [sq_nonneg (e j - c j)]
      have h3 : 0 ≤ (γ.val / (3 * k)) ^ 2 * p j := by positivity
      calc p j * (γ.val / (3 * k) * (e j + c j)) ^ 2 =
            (γ.val / (3 * k)) ^ 2 * p j * (e j + c j) ^ 2 := by ring
        _ ≤ (γ.val / (3 * k)) ^ 2 * p j * (2 * (e j ^ 2 + c j ^ 2)) :=
            mul_le_mul_of_nonneg_left h2 h3
        _ = 2 * (γ.val / (3 * k)) ^ 2 * (p j * e j ^ 2 + p j * c j ^ 2) := by ring
    calc ∑ j, p j * b j ^ 2 ≤ ∑ j, 2 * (γ.val / (3 * k)) ^ 2 * (p j * e j ^ 2 + p j * c j ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ hle j
      _ = 2 * (γ.val / (3 * k)) ^ 2 * (∑ j, p j * e j ^ 2 + ∑ j, p j * c j ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 2 * (γ.val / (3 * k)) ^ 2 *
          (∑ j, (e j + c j) + k * α.val ^ 2 / (γ.val * (T : ℕ))) := by
          have : 0 ≤ 2 * (γ.val / (3 * k)) ^ 2 := by positivity
          exact mul_le_mul_of_nonneg_left (add_le_add hpe2 hpc2) this
  have hsplit : ∑ j, p j * (b j + b j ^ 2) = ∑ j, p j * b j + ∑ j, p j * b j ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  calc (1 - γ.val) * (Real.log (∑ j, Real.exp (η * (S j + (e j + c j) / 3))) - Real.log W)
      ≤ (1 - γ.val) * D := mul_le_mul_of_nonneg_left hlog (by linarith)
    _ ≤ _ := by rw [hsplit, hB1] at hD1; linarith

/-- **For a history followed by the arm $i$ and its reward $r$, the score of Exp3.P adds
$(\hat x_j + \alpha / (p_j \sqrt{kT})) / 3$ to the score of each arm $j$**, where $p$ are the
probabilities of Exp3.P and $\hat x_j = r \mathbf{1}\{j = i\} / p_j$ the estimates at the history.

Source: derived here. -/
theorem exp3PScore_snoc {t : ℕ} (h : Fin t → Fin k × ℝ) (q : Fin k × ℝ) :
    exp3PScore T α γ (t + 1) (Fin.snoc h q) = fun j ↦ exp3PScore T α γ t h j +
      (importanceEstimate j (fun _ ↦ q.2) (exp3Prob γ (exp3PScore T α γ t h)) q.1 +
        α.val / (exp3Prob γ (exp3PScore T α γ t h) j * Real.sqrt ((k : ℝ) * (T : ℕ)))) / 3 := by
  simp only [exp3PScore, Fin.init_snoc, Fin.snoc_last]

-- the potential bound along one arm sequence, from `exp3P_step` round by round
private theorem exp3P_potential [NeZero k] (hα : α.val ≤ 2 * Real.sqrt ((k : ℝ) * (T : ℕ))) :
    ∀ {n : ℕ} (x : Fin n → Fin k → ℝ), (∀ t i, x t i ∈ Set.Icc (0 : ℝ) 1) →
      ∀ a : Fin n → Fin k,
        (1 - γ.val) * (Real.log (∑ j, Real.exp (γ.val / k * exp3PScore T α γ n (history x a) j)) -
          Real.log (∑ j, Real.exp (γ.val / k * exp3PScore (k := k) T α γ 0 Fin.elim0 j))) ≤
        γ.val / (3 * k) * (∑ t, x t (a t) + n * (k * α.val / Real.sqrt ((k : ℝ) * (T : ℕ)))) +
          2 * (γ.val / (3 * k)) ^ 2 *
            (3 * ∑ j, (exp3PScore T α γ n (history x a) j -
                exp3PScore (k := k) T α γ 0 Fin.elim0 j) +
              n * (k * α.val ^ 2 / (γ.val * (T : ℕ))))
  | 0, x, _, a => by
    have : history x a = Fin.elim0 := funext fun i ↦ i.elim0
    simp [this]
  | n + 1, x, hx, a => by
    have IH := exp3P_potential hα (Fin.init x) (fun t i ↦ hx _ _) (Fin.init a)
    set S := exp3PScore T α γ n (history (Fin.init x) (Fin.init a)) with hS
    have step := exp3P_step T α γ S (a (Fin.last n)) (hx (Fin.last n) (a (Fin.last n))).1
      (hx (Fin.last n) (a (Fin.last n))).2 hα
    have hh : history x a = Fin.snoc (history (Fin.init x) (Fin.init a))
        (a (Fin.last n), x (Fin.last n) (a (Fin.last n))) := by
      conv_lhs => rw [← Fin.snoc_init_self a]
      rw [history_snoc]
    have hsc : exp3PScore T α γ (n + 1) (history x a) = fun j ↦ S j +
        (importanceEstimate j (fun _ ↦ x (Fin.last n) (a (Fin.last n))) (exp3Prob γ S)
            (a (Fin.last n)) +
          α.val / (exp3Prob γ S j * Real.sqrt ((k : ℝ) * (T : ℕ)))) / 3 := by
      rw [hh, exp3PScore_snoc]
    have hT : ∑ t : Fin (n + 1), x t (a t) =
        ∑ t : Fin n, Fin.init x t (Fin.init a t) + x (Fin.last n) (a (Fin.last n)) :=
      Fin.sum_univ_castSucc _
    have hD : 3 * ∑ j, ((S j + (importanceEstimate j (fun _ ↦ x (Fin.last n) (a (Fin.last n)))
          (exp3Prob γ S) (a (Fin.last n)) +
          α.val / (exp3Prob γ S j * Real.sqrt ((k : ℝ) * (T : ℕ)))) / 3) -
          exp3PScore (k := k) T α γ 0 Fin.elim0 j) =
        3 * ∑ j, (S j - exp3PScore (k := k) T α γ 0 Fin.elim0 j) +
          ∑ j, (importanceEstimate j (fun _ ↦ x (Fin.last n) (a (Fin.last n))) (exp3Prob γ S)
            (a (Fin.last n)) + α.val / (exp3Prob γ S j * Real.sqrt ((k : ℝ) * (T : ℕ)))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsc, hT, hD]
    push_cast
    linarith

/-- **For $k \ge 1$ arms, the initial score of every arm is $\alpha \sqrt{kT} / 3$.**

Source: derived here. -/
theorem exp3PScore_zero_eq [NeZero k] (h : Fin 0 → Fin k × ℝ) (j : Fin k) :
    exp3PScore T α γ 0 h j = α.val * Real.sqrt ((k : ℝ) * (T : ℕ)) / 3 := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne k))
  have e : (k : ℝ) * Real.sqrt ((T : ℕ) / (k : ℝ)) = Real.sqrt ((k : ℝ) * (T : ℕ)) := by
    rw [show (k : ℝ) * (T : ℕ) = k ^ 2 * ((T : ℕ) / (k : ℝ)) by field_simp, Real.sqrt_mul
      (sq_nonneg _), Real.sqrt_sq hk.le]
  simp only [exp3PScore]
  rw [← e]
  ring

/-- **Return of Exp3.P on every arm sequence. For $k \ge 1$ arms, the horizon $T \ge 1$,
$\alpha > 0$ with $\alpha \le 2 \sqrt{kT}$, $\gamma \in (0, 1]$, a reward table with rewards in
$[0, 1]$ and an arm sequence: with $\hat U_j = 3 S_T(j)$ three times the final score of arm $j$, the
return $G = \sum_t x_t(a_t)$ satisfies
$G \ge (1 - 5\gamma/3) \max_j \hat U_j - 3 k \ln k / \gamma - 2 \alpha \sqrt{kT} - 2\alpha^2/3$:**
$$
G \ge \Big(1 - \frac{5\gamma}{3}\Big) \max_j \hat U_j - \frac{3 k \ln k}{\gamma} -
2 \alpha \sqrt{kT} - \frac{2 \alpha^2}{3}.
$$

Source: P. Auer, N. Cesa-Bianchi, Y. Freund and R. E. Schapire, *The Nonstochastic Multiarmed Bandit
Problem*, SIAM Journal on Computing 32(1) (2002), 48–77, Section 6, proof of Theorem 6.3, in
substance; the constant $2\alpha^2/3$ is derived here. -/
theorem exp3P_return_ge [NeZero k] (hα : α.val ≤ 2 * Real.sqrt ((k : ℝ) * (T : ℕ)))
    (x : Fin (T : ℕ) → Fin k → ℝ) (hx : ∀ t i, x t i ∈ Set.Icc (0 : ℝ) 1)
    (a : Fin (T : ℕ) → Fin k) :
    (1 - 5 * γ.val / 3) * (3 * univ.sup' univ_nonempty (exp3PScore T α γ T (history x a))) -
        3 * k * Real.log k / γ.val - 2 * α.val * Real.sqrt ((k : ℝ) * (T : ℕ)) -
        2 * α.val ^ 2 / 3 ≤ ∑ t, x t (a t) := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne k))
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne k))
  have hT : (0 : ℝ) < (T : ℕ) := Nat.cast_pos.2 T.pos
  have hγ0 : (0 : ℝ) < γ.val := γ.2.1
  have hγ1 : γ.val ≤ 1 := γ.2.2
  have hα0 : (0 : ℝ) < α.val := α.2
  set R := Real.sqrt ((k : ℝ) * (T : ℕ)) with hR
  have hR0 : 0 < R := Real.sqrt_pos.2 (mul_pos hk hT)
  have hRR : R ^ 2 = k * (T : ℕ) := Real.sq_sqrt (mul_pos hk hT).le
  set η := γ.val / k with hη
  have hη0 : 0 < η := div_pos hγ0 hk
  set ST := exp3PScore T α γ T (history x a) with hST
  set M := univ.sup' univ_nonempty ST with hM
  obtain ⟨j₀, -, hj₀⟩ := exists_mem_eq_sup' univ_nonempty ST
  have hS0 : ∀ j, exp3PScore (k := k) T α γ 0 Fin.elim0 j = α.val * R / 3 :=
    fun j ↦ exp3PScore_zero_eq T α γ _ j
  have hpot := exp3P_potential T α γ hα x hx a
  simp only [hS0] at hpot
  -- the two logarithms
  have hΦ0 : Real.log (∑ _j : Fin k, Real.exp (γ.val / k * (α.val * R / 3))) =
      Real.log k + η * (α.val * R / 3) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Real.log_mul hk.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hΦT : η * M ≤ Real.log (∑ j, Real.exp (γ.val / k * ST j)) := by
    rw [← Real.log_exp (η * M), hM, hj₀]
    exact Real.log_le_log (Real.exp_pos _)
      (Finset.single_le_sum (f := fun j ↦ Real.exp (γ.val / k * ST j))
        (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j₀))
  rw [hΦ0] at hpot
  -- the sum of the scores
  have hsumS : ∑ j, (ST j - α.val * R / 3) ≤ k * M := by
    calc ∑ j, (ST j - α.val * R / 3) ≤ ∑ _j : Fin k, M := Finset.sum_le_sum fun j _ ↦ by
          have := le_sup' ST (Finset.mem_univ j)
          have : 0 ≤ α.val * R / 3 := by positivity
          linarith
      _ = k * M := by simp
  have hTk1 : ((T : ℕ) : ℝ) * (k * α.val / R) = α.val * R := by
    field_simp
    linear_combination -hRR
  have hTk2 : ((T : ℕ) : ℝ) * (k * α.val ^ 2 / (γ.val * (T : ℕ))) = k * α.val ^ 2 / γ.val := by
    field_simp
  rw [hTk1, hTk2] at hpot
  have hlogk : 0 ≤ Real.log k := Real.log_nonneg hk1
  -- combine and multiply by `3k / γ`
  have h1 : (1 - γ.val) * (η * M - Real.log k - η * (α.val * R / 3)) ≤
      γ.val / (3 * k) * (∑ t, x t (a t) + α.val * R) +
        2 * (γ.val / (3 * k)) ^ 2 * (3 * (k * M) + k * α.val ^ 2 / γ.val) := by
    have hA : (1 - γ.val) * (η * M - Real.log k - η * (α.val * R / 3)) ≤
        (1 - γ.val) * (Real.log (∑ j, Real.exp (γ.val / k * ST j)) -
          (Real.log k + η * (α.val * R / 3))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hB : 2 * (γ.val / (3 * k)) ^ 2 * (3 * ∑ j, (ST j - α.val * R / 3) + k * α.val ^ 2 / γ.val)
        ≤ 2 * (γ.val / (3 * k)) ^ 2 * (3 * (k * M) + k * α.val ^ 2 / γ.val) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (div_pos (mul_pos (by norm_num : (0 : ℝ) < 3) hk) hγ0).le
  have e1 : 3 * k / γ.val * ((1 - γ.val) * (η * M - Real.log k - η * (α.val * R / 3))) =
      (1 - γ.val) * (3 * M) - (1 - γ.val) * (3 * k * Real.log k / γ.val) -
        (1 - γ.val) * (α.val * R) := by
    rw [hη]; field_simp
  have e2 : 3 * k / γ.val * (γ.val / (3 * k) * (∑ t, x t (a t) + α.val * R) +
      2 * (γ.val / (3 * k)) ^ 2 * (3 * (k * M) + k * α.val ^ 2 / γ.val)) =
      ∑ t, x t (a t) + α.val * R + 2 * γ.val * M + 2 * α.val ^ 2 / 3 := by
    field_simp; ring
  rw [e1, e2] at h2
  have h3 : 0 ≤ 3 * k * Real.log k / γ.val := by positivity
  have h4 : 0 ≤ α.val * R := by positivity
  have h5 : (1 - γ.val) * (3 * k * Real.log k / γ.val) ≤ 3 * k * Real.log k / γ.val :=
    mul_le_of_le_one_left h3 (by linarith)
  have h6 : (1 - γ.val) * (α.val * R) ≤ α.val * R := mul_le_of_le_one_left h4 (by linarith)
  linarith

end Cslib.MachineLearning.Bandit.Adversarial
