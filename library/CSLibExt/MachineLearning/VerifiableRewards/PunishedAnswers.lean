/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.SpecialFunctions.LogSumExp
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Where the probability of a punished answer goes

A policy gives the right answer rarely, one wrong answer often and another wrong answer sometimes.
The sampled answer is wrong and is punished: its logit goes down along the policy gradient. Is that
progress? The probability that is taken away has to go somewhere, and it goes to the answers that
are already likely.

The policy is the softmax $\pi$ of logits $z$ on a finite set of answers. Punishing the sampled
answer $y$ with a step $s > 0$ is the policy-gradient step $z' = z - s(e_y - \pi)$ of size $s$
for the advantage $-1$.

* `punish_step`: the new probabilities are $\pi(k) e^{s(\pi(k) - \mathbf{1}\{k = y\})}$,
  normalized. If there is another answer, the punished answer loses. Of two other answers, the
  likelier gains on the other by the factor $e^{s(\pi(j) - \pi(k))}$. An answer $j \ne y$ with
  $\pi(j) + \pi(y) \le \sum_k \pi(k)^2$ loses for every step $s > 0$, and a likeliest answer among
  those other than $y$ gains.
* `three_answers`: with the probabilities $3/4$ (a wrong favourite), $1/8$ (another wrong answer)
  and $1/8$ (the right answer), punishing the second answer with $s = 8 \log 2$ gives
  $49152$, $1$ and $256$ over $49409$: the right answer falls from $1/8$ to less than $1/193$.
* `punish_forever`: punishing the same answer again and again sends the probability of the
  likeliest of the other answers to $1$, geometrically, if that answer is unique.

**Reading.** A rare right answer can lose when another wrong answer is punished, and punishing
wrong answers only can send it to probability $0$. This is about single steps for given answers. If
the punished answer is drawn from the policy and the right answer is rewarded, with a baseline, the
mean step is the gradient of the success rate, which does not lower it for small steps (not
formalized). Nothing is claimed on networks, where the logits share parameters.

## Implementation notes

The softmax is the one of `MathlibExt/Analysis/SpecialFunctions/LogSumExp`. Steps are written on
the logits; the theorems are about the resulting probabilities.
-/

@[expose] public section

namespace Cslib.MachineLearning.PunishedAnswers

open Finset Filter Topology

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **Punishing an answer.** For logits $z$ on a finite set of answers with softmax policy $\pi$, an
answer $y$ and a real step $s$, the punished logits are

$$z'_i = z_i - s\,(\mathbf{1}\{i = y\} - \pi(i)),$$

a step of size $s$ against $e_y - \pi$, the gradient of $\log \pi(y)$ in the logits, where $e_y$ is
the indicator of $y$: the policy-gradient step for the sampled answer $y$ with advantage $-1$.

Source: introduced here. -/
noncomputable def punish (z : Y → ℝ) (y : Y) (s : ℝ) : Y → ℝ :=
  fun k => z k - s * ((if k = y then 1 else 0) - Real.softmax z k)

/-! ### One step -/

omit [DecidableEq Y] in
-- Adding `w` to the logits multiplies the probabilities by `exp w`, then normalizes.
private lemma softmax_add_eq (z w : Y → ℝ) (y : Y) (i : Y) :
    Real.softmax (fun j => z j + w j) i =
      Real.softmax z i * Real.exp (w i) / ∑ j, Real.softmax z j * Real.exp (w j) := by
  have : Nonempty Y := ⟨y⟩
  have hD := Real.sum_exp_pos z
  simp only [Real.softmax, Real.exp_add]
  rw [show ∑ j, (Real.exp (z j) / ∑ k, Real.exp (z k)) * Real.exp (w j) =
      (∑ j, Real.exp (z j) * Real.exp (w j)) / ∑ k, Real.exp (z k) by
    rw [sum_div]
    exact sum_congr rfl fun j _ => by ring]
  have hN : 0 < ∑ j, Real.exp (z j) * Real.exp (w j) :=
    sum_pos (fun j _ => mul_pos (Real.exp_pos _) (Real.exp_pos _)) univ_nonempty
  field_simp

-- The punished logits are the logits plus `s c`, with `c i = π(i) - 1{i = y}`.
private lemma punish_eq (z : Y → ℝ) (y : Y) (s : ℝ) :
    punish z y s = fun i => z i + s * (Real.softmax z i - if i = y then 1 else 0) := by
  funext i
  simp only [punish]
  ring

-- The probabilities after the step.
private lemma softmax_punish (z : Y → ℝ) (y : Y) (s : ℝ) (i : Y) :
    Real.softmax (punish z y s) i =
      Real.softmax z i * Real.exp (s * (Real.softmax z i - if i = y then 1 else 0)) /
        ∑ j, Real.softmax z j * Real.exp (s * (Real.softmax z j - if j = y then 1 else 0)) := by
  rw [punish_eq]
  exact softmax_add_eq z _ y i

-- The normalizing sum is positive.
private lemma norm_pos (z : Y → ℝ) (y : Y) (s : ℝ) :
    0 < ∑ j, Real.softmax z j * Real.exp (s * (Real.softmax z j - if j = y then 1 else 0)) := by
  have : Nonempty Y := ⟨y⟩
  exact sum_pos (fun j _ => mul_pos (Real.softmax_pos z j) (Real.exp_pos _)) univ_nonempty

-- The ratio of two probabilities after the step.
private lemma ratio_punish (z : Y → ℝ) (y : Y) (s : ℝ) (i j : Y) :
    Real.softmax (punish z y s) j * Real.softmax z i *
        Real.exp (s * (Real.softmax z i - if i = y then 1 else 0)) =
      Real.softmax (punish z y s) i * Real.softmax z j *
        Real.exp (s * (Real.softmax z j - if j = y then 1 else 0)) := by
  rw [softmax_punish, softmax_punish]
  have := norm_pos z y s
  field_simp

/-- **After a punishment of the answer $y$ with step $s$, the probabilities are
$\pi(i) e^{s(\pi(i) - \mathbf{1}\{i = y\})}$ normalized; two other answers $i, j$ change their ratio
by $e^{s(\pi(j) - \pi(i))}$; for $s > 0$ the punished answer loses when there are other answers, an
answer $j \ne y$ with $\pi(j) + \pi(y) \le \sum_i \pi(i)^2$ loses, and a likeliest answer among
those other than $y$ gains.** Let $Y$ be a finite set of answers, $z \in \mathbb{R}^Y$ logits with
softmax policy $\pi(i) = e^{z_i} / \sum_j e^{z_j}$, $y \in Y$ the punished answer and $s$ a real
step, and let $\pi'$ be the softmax policy of the logits
$z'_i = z_i - s(\mathbf{1}\{i = y\} - \pi(i))$. Then:

1. $\pi'(i) = \pi(i) e^{s c_i} / \sum_j \pi(j) e^{s c_j}$ for every $i$, where
   $c_i = \pi(i) - \mathbf{1}\{i = y\}$;
2. for $i \ne y$ and $j \ne y$, $\pi'(j)\,\pi(i) = \pi'(i)\,\pi(j)\,e^{s(\pi(j) - \pi(i))}$;
3. if $s > 0$ and some answer differs from $y$, then $\pi'(y) < \pi(y)$;
4. if $s > 0$, $j \ne y$ and $\pi(j) + \pi(y) \le \sum_i \pi(i)^2$, then $\pi'(j) < \pi(j)$;
5. if $s > 0$, $j \ne y$ and $\pi(i) \le \pi(j)$ for every $i \ne y$, then $\pi(j) < \pi'(j)$.

Source: derived here. -/
theorem punish_step (z : Y → ℝ) (y : Y) (s : ℝ) :
    (∀ k, Real.softmax (punish z y s) k =
      Real.softmax z k * Real.exp (s * (Real.softmax z k - if k = y then 1 else 0)) /
        ∑ j, Real.softmax z j * Real.exp (s * (Real.softmax z j - if j = y then 1 else 0))) ∧
    (∀ k j, k ≠ y → j ≠ y → Real.softmax (punish z y s) j * Real.softmax z k =
      Real.softmax (punish z y s) k * Real.softmax z j *
        Real.exp (s * (Real.softmax z j - Real.softmax z k))) ∧
    (0 < s → (∃ j, j ≠ y) → Real.softmax (punish z y s) y < Real.softmax z y) ∧
    (0 < s → ∀ j, j ≠ y → Real.softmax z j + Real.softmax z y ≤ ∑ k, Real.softmax z k ^ 2 →
      Real.softmax (punish z y s) j < Real.softmax z j) ∧
    (0 < s → ∀ j, j ≠ y → (∀ k, k ≠ y → Real.softmax z k ≤ Real.softmax z j) →
      Real.softmax z j < Real.softmax (punish z y s) j) := by
  have : Nonempty Y := ⟨y⟩
  set π := Real.softmax z with hπ
  -- the exponents `c i = π(i) - 1{i = y}`
  set c : Y → ℝ := fun i => π i - if i = y then 1 else 0 with hc
  set Z := ∑ j, π j * Real.exp (s * c j) with hZ
  have hπpos : ∀ i, 0 < π i := Real.softmax_pos z
  have hπ1 : ∑ i, π i = 1 := Real.sum_softmax z
  have hπle : ∀ i, π i ≤ 1 := fun i => hπ1 ▸ single_le_sum (fun k _ => (hπpos k).le) (mem_univ i)
  have hZpos : 0 < Z := norm_pos z y s
  have hstep : ∀ i, Real.softmax (punish z y s) i = π i * Real.exp (s * c i) / Z :=
    softmax_punish z y s
  have hcy : c y = π y - 1 := by simp [hc]
  have hcj : ∀ j, j ≠ y → c j = π j := fun j hj => by simp [hc, hj]
  -- the punished answer has the smallest exponent, strictly below every other one
  have hcmin : ∀ j, j ≠ y → c y < c j := fun j hj => by
    rw [hcy, hcj j hj]
    linarith [hπpos j, hπle y]
  refine ⟨softmax_punish z y s, fun i j hi hj => ?_, fun hs ⟨j, hj⟩ => ?_, fun hs j hj hle => ?_,
    fun hs j hj hmax => ?_⟩
  · have h := ratio_punish z y s i j
    simp only [hi, hj, ↓reduceIte, sub_zero] at h
    have he : Real.exp (s * (π j - π i)) * Real.exp (s * π i) = Real.exp (s * π j) := by
      rw [← Real.exp_add]
      ring_nf
    apply mul_right_cancel₀ (Real.exp_pos (s * π i)).ne'
    calc _ = Real.softmax (punish z y s) j * π i * Real.exp (s * π i) := rfl
      _ = Real.softmax (punish z y s) i * π j * Real.exp (s * π j) := h
      _ = _ := by rw [← he]; ring
  · -- the punished answer loses
    have hlt : Real.exp (s * c y) < Z := by
      calc Real.exp (s * c y) = ∑ k, π k * Real.exp (s * c y) := by
            rw [← sum_mul, hπ1, one_mul]
        _ < Z := by
          apply sum_lt_sum
          · intro k _
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hπpos k).le
            by_cases hk : k = y
            · rw [hk]
            · exact mul_le_mul_of_nonneg_left (hcmin k hk).le hs.le
          · exact ⟨j, mem_univ j, mul_lt_mul_of_pos_left
              (Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left (hcmin j hj) hs)) (hπpos j)⟩
    rw [hstep, div_lt_iff₀ hZpos]
    exact mul_lt_mul_of_pos_left hlt (hπpos y)
  · -- an answer with `π(j) + π(y) ≤ ∑ π²` loses: `Z > exp (s m)` with `m = ∑ π c`
    set m := ∑ i, π i * c i with hm
    have hmval : m = ∑ i, π i ^ 2 - π y := by
      rw [hm]
      simp only [hc, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, sum_ite_eq',
        mem_univ, ↓reduceIte, sq]
    have hgt : Real.exp (s * m) < Z := by
      have h1 : ∑ i, π i * (1 + s * (c i - m)) = 1 := by
        have e : ∀ i, π i * (1 + s * (c i - m)) = π i + s * (π i * c i) - s * m * π i :=
          fun i => by ring
        simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, hπ1, ← hm]
        ring
      have h2 : 1 < ∑ i, π i * Real.exp (s * (c i - m)) := by
        rw [← h1]
        apply sum_lt_sum
        · intro i _
          refine mul_le_mul_of_nonneg_left ?_ (hπpos i).le
          linarith [Real.add_one_le_exp (s * (c i - m))]
        · -- `c` is not constant, so some `c i` differs from `m`
          have hne : ∃ i, c i ≠ m := by
            by_contra hcon
            push Not at hcon
            exact (hcmin j hj).ne (by rw [hcon y, hcon j])
          obtain ⟨i, hi⟩ := hne
          refine ⟨i, mem_univ i, mul_lt_mul_of_pos_left ?_ (hπpos i)⟩
          have := Real.add_one_lt_exp (x := s * (c i - m))
            (mul_ne_zero hs.ne' (sub_ne_zero.2 hi))
          linarith
      calc Real.exp (s * m) = Real.exp (s * m) * 1 := (mul_one _).symm
        _ < Real.exp (s * m) * ∑ i, π i * Real.exp (s * (c i - m)) :=
          mul_lt_mul_of_pos_left h2 (Real.exp_pos _)
        _ = Z := by
          rw [mul_sum]
          refine sum_congr rfl fun i _ => ?_
          rw [show s * c i = s * m + s * (c i - m) by ring, Real.exp_add]
          ring
    have hjm : π j ≤ m := by rw [hmval]; linarith
    rw [hstep, div_lt_iff₀ hZpos, hcj j hj]
    calc π j * Real.exp (s * π j) ≤ π j * Real.exp (s * m) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hjm hs.le))
            (hπpos j).le
      _ < π j * Z := mul_lt_mul_of_pos_left hgt (hπpos j)
  · -- a likeliest answer among the others gains
    have hlt : Z < Real.exp (s * π j) := by
      calc Z < ∑ k, π k * Real.exp (s * π j) := by
            apply sum_lt_sum
            · intro k _
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hπpos k).le
              refine mul_le_mul_of_nonneg_left ?_ hs.le
              by_cases hk : k = y
              · rw [hk, hcy]
                linarith [hπpos j, hπle y]
              · rw [hcj k hk]
                exact hmax k hk
            · refine ⟨y, mem_univ y, mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) (hπpos y)⟩
              refine mul_lt_mul_of_pos_left ?_ hs
              rw [hcy]
              linarith [hπpos j, hπle y]
        _ = Real.exp (s * π j) := by rw [← sum_mul, hπ1, one_mul]
    rw [hstep, lt_div_iff₀ hZpos, hcj j hj]
    exact mul_lt_mul_of_pos_left hlt (hπpos j)

/-! ### An example -/

-- The softmax of the logarithms of a probability vector is that vector.
private lemma softmax_log_three :
    Real.softmax (fun i => Real.log (![3 / 4, 1 / 8, 1 / 8] i)) = ![3 / 4, 1 / 8, 1 / 8] := by
  funext i
  have hpos : ∀ j : Fin 3, (0 : ℝ) < ![3 / 4, 1 / 8, 1 / 8] j := fun j => by
    fin_cases j <;> norm_num
  simp only [Real.softmax, Real.exp_log (hpos _)]
  rw [show ∑ j : Fin 3, (![3 / 4, 1 / 8, 1 / 8] : Fin 3 → ℝ) j = 1 by
    simp [Fin.sum_univ_three]; norm_num, div_one]

/-- **With three answers of probabilities $3/4$, $1/8$ and $1/8$, punishing the second answer with
the step $8 \log 2$ gives the probabilities $49152/49409$, $1/49409$ and $256/49409$, so the third
answer falls below $1/193$ and the first rises above $99/100$.** Take the logits $z_i = \log \pi(i)$
with $\pi = (3/4, 1/8, 1/8)$, punish the second answer with $s = 8 \log 2$, and let $\pi'$ be the
new softmax policy. Then:

1. $\pi' = (49152/49409, 1/49409, 256/49409)$;
2. $\pi'(3) < 1/193$, where $\pi'(3)$ is the probability of the third answer;
3. $99/100 < \pi'(1)$, where $\pi'(1)$ is the probability of the first answer.

Source: derived here. -/
theorem three_answers :
    Real.softmax (punish (fun k => Real.log (![3 / 4, 1 / 8, 1 / 8] k)) 1 (8 * Real.log 2)) =
      ![49152 / 49409, 1 / 49409, 256 / 49409] ∧
    Real.softmax (punish (fun k => Real.log (![3 / 4, 1 / 8, 1 / 8] k)) 1 (8 * Real.log 2)) 2 <
      1 / 193 ∧
    99 / 100 <
      Real.softmax (punish (fun k => Real.log (![3 / 4, 1 / 8, 1 / 8] k)) 1 (8 * Real.log 2)) 0
    := by
  have h2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have e0 : Real.exp (8 * Real.log 2 * (3 / 4)) = 64 := by
    rw [show 8 * Real.log 2 * (3 / 4) = ((6 : ℕ) : ℝ) * Real.log 2 by push_cast; ring,
      Real.exp_nat_mul, h2]
    norm_num
  have e1 : Real.exp (-(8 * Real.log 2 * (7 / 8))) = 1 / 128 := by
    rw [show -(8 * Real.log 2 * (7 / 8)) = -(((7 : ℕ) : ℝ) * Real.log 2) by push_cast; ring,
      Real.exp_neg, Real.exp_nat_mul, h2]
    norm_num
  have e2 : Real.exp (8 * Real.log 2 * (1 / 8)) = 2 := by
    rw [show 8 * Real.log 2 * (1 / 8) = Real.log 2 by ring, h2]
  have h : Real.softmax (punish (fun i => Real.log (![3 / 4, 1 / 8, 1 / 8] i)) 1
      (8 * Real.log 2)) = ![49152 / 49409, 1 / 49409, 256 / 49409] := by
    have hE : ∀ i : Fin 3, Real.exp (8 * Real.log 2 *
        ((![3 / 4, 1 / 8, 1 / 8] : Fin 3 → ℝ) i - if i = 1 then 1 else 0)) =
          (![64, 1 / 128, 2] : Fin 3 → ℝ) i := by
      intro i
      fin_cases i
      · convert e0 using 2 <;> norm_num
      · convert e1 using 2 <;> norm_num
      · convert e2 using 2 <;> norm_num
    funext i
    rw [softmax_punish, softmax_log_three]
    simp only [hE, Fin.sum_univ_three]
    fin_cases i <;> norm_num
  refine ⟨h, ?_, ?_⟩ <;> rw [h] <;> norm_num

/-! ### Punishing the same answer again and again -/

-- One step multiplies the ratio of two answers `i, j ≠ y` by `exp (s (π(i) - π(j)))`.
private lemma ratio_step (z : Y → ℝ) {y : Y} (s : ℝ) {i j : Y} (hi : i ≠ y) (hj : j ≠ y) :
    Real.softmax (punish z y s) i / Real.softmax (punish z y s) j =
      Real.softmax z i / Real.softmax z j *
        Real.exp (s * (Real.softmax z i - Real.softmax z j)) := by
  have : Nonempty Y := ⟨y⟩
  have h := ratio_punish z y s j i
  simp only [hi, hj, ↓reduceIte, sub_zero] at h
  have h1 := Real.softmax_pos (punish z y s) j
  have h2 := Real.softmax_pos z j
  have he : Real.exp (s * (Real.softmax z i - Real.softmax z j)) =
      Real.exp (s * Real.softmax z i) / Real.exp (s * Real.softmax z j) := by
    rw [← Real.exp_sub]
    ring_nf
  have h3 := Real.exp_pos (s * Real.softmax z j)
  rw [he]
  set P' := Real.softmax (punish z y s)
  set P := Real.softmax z
  calc P' i / P' j = P' i * P j * Real.exp (s * P j) / (P' j * P j * Real.exp (s * P j)) := by
        field_simp
    _ = P' j * P i * Real.exp (s * P i) / (P' j * P j * Real.exp (s * P j)) := by rw [h]
    _ = _ := by field_simp

-- One step multiplies the ratio of `y` to `b ≠ y` by `exp (s (π(y) - 1 - π(b)))`.
private lemma ratio_step_self (z : Y → ℝ) {y b : Y} (s : ℝ) (hb : b ≠ y) :
    Real.softmax (punish z y s) y / Real.softmax (punish z y s) b =
      Real.softmax z y / Real.softmax z b *
        Real.exp (s * (Real.softmax z y - 1 - Real.softmax z b)) := by
  have : Nonempty Y := ⟨y⟩
  have h := ratio_punish z y s b y
  simp only [hb, ↓reduceIte, sub_zero] at h
  have h1 := Real.softmax_pos (punish z y s) b
  have h2 := Real.softmax_pos z b
  have he : Real.exp (s * (Real.softmax z y - 1 - Real.softmax z b)) =
      Real.exp (s * (Real.softmax z y - 1)) / Real.exp (s * Real.softmax z b) := by
    rw [← Real.exp_sub]
    ring_nf
  have h3 := Real.exp_pos (s * Real.softmax z b)
  rw [he]
  set P' := Real.softmax (punish z y s)
  set P := Real.softmax z
  calc P' y / P' b = P' y * P b * Real.exp (s * P b) / (P' b * P b * Real.exp (s * P b)) := by
        field_simp
    _ = P' b * P y * Real.exp (s * (P y - 1)) / (P' b * P b * Real.exp (s * P b)) := by rw [h]
    _ = _ := by field_simp

/-- **Punishing the same answer $y$ again and again with a step $s > 0$, if $b \ne y$ is strictly
likelier than every other answer except $y$, then the ratio of every other answer to $b$ decreases
at least geometrically, so that the probability of $b$ tends to $1$ and every other probability to
$0$.** Let $Y$ be a finite set of answers, $z \in \mathbb{R}^Y$ logits, $y \in Y$ the punished
answer and $s > 0$ a step. Let $z^{(0)} = z$ and let $z^{(t+1)}$ be obtained from $z^{(t)}$ by the
punishment $z^{(t+1)}_i = z^{(t)}_i - s(\mathbf{1}\{i = y\} - \pi_t(i))$, where $\pi_t$ is the
softmax policy of $z^{(t)}$. Let $b \ne y$ with $\pi_0(i) < \pi_0(b)$ for every $i \ne y, b$. Then:

1. for every $t$ and every $i \ne y, b$,
   $\pi_t(i)/\pi_t(b) \le (\pi_0(i)/\pi_0(b))\,e^{-st(\pi_0(b) - \pi_0(i))}$;
2. for every $t$, $\pi_t(y)/\pi_t(b) \le (\pi_0(y)/\pi_0(b))\,e^{-2st\pi_0(b)}$;
3. $\pi_t(b)$ tends to $1$ as $t \to \infty$;
4. $\pi_t(i)$ tends to $0$ as $t \to \infty$ for every $i \ne b$.

Source: derived here. -/
theorem punish_forever (z : Y → ℝ) {y b : Y} (hb : b ≠ y) {s : ℝ} (hs : 0 < s)
    (hmax : ∀ k, k ≠ y → k ≠ b → Real.softmax z k < Real.softmax z b) :
    (∀ (t : ℕ) k, k ≠ y → k ≠ b →
      Real.softmax ((fun w => punish w y s)^[t] z) k /
          Real.softmax ((fun w => punish w y s)^[t] z) b ≤
        Real.softmax z k / Real.softmax z b *
          Real.exp (-(s * t * (Real.softmax z b - Real.softmax z k)))) ∧
    (∀ t : ℕ, Real.softmax ((fun w => punish w y s)^[t] z) y /
          Real.softmax ((fun w => punish w y s)^[t] z) b ≤
        Real.softmax z y / Real.softmax z b * Real.exp (-(2 * s * t * Real.softmax z b))) ∧
    Tendsto (fun t : ℕ => Real.softmax ((fun w => punish w y s)^[t] z) b) atTop (𝓝 1) ∧
    ∀ k, k ≠ b →
      Tendsto (fun t : ℕ => Real.softmax ((fun w => punish w y s)^[t] z) k) atTop (𝓝 0) := by
  have : Nonempty Y := ⟨y⟩
  set Z : ℕ → Y → ℝ := fun t => (fun w => punish w y s)^[t] z with hZ
  have hZsucc : ∀ t, Z (t + 1) = punish (Z t) y s := fun t => by
    simp only [hZ, Function.iterate_succ_apply']
  set π : ℕ → Y → ℝ := fun t => Real.softmax (Z t) with hπ
  have hpos : ∀ t i, 0 < π t i := fun t i => Real.softmax_pos _ i
  have hsum : ∀ t, ∑ i, π t i = 1 := fun t => Real.sum_softmax _
  have hmax' : ∀ i, i ≠ y → i ≠ b → π 0 i < π 0 b := hmax
  -- the invariant, by induction on `t`
  have key : ∀ t : ℕ, π 0 b ≤ π t b ∧
      (∀ i, i ≠ y → i ≠ b → π t i / π t b ≤
        π 0 i / π 0 b * Real.exp (-(s * t * (π 0 b - π 0 i)))) ∧
      π t y / π t b ≤ π 0 y / π 0 b * Real.exp (-(2 * s * t * π 0 b)) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      obtain ⟨hbt, hit, hyt⟩ := ih
      -- every other answer stays below `b`
      have hr : ∀ i, i ≠ y → i ≠ b → π t i / π t b ≤ π 0 i / π 0 b := fun i hi hib =>
        (hit i hi hib).trans (mul_le_of_le_one_right (div_pos (hpos 0 i) (hpos 0 b)).le
          (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (mul_nonneg hs.le (Nat.cast_nonneg t))
            (by linarith [hmax' i hi hib])))))
      have hlt : ∀ i, i ≠ y → i ≠ b → π t i < π t b := fun i hi hib => by
        have h1 := hr i hi hib
        have h2 : π 0 i / π 0 b < 1 := (div_lt_one (hpos 0 b)).2 (hmax' i hi hib)
        have := (div_lt_one (hpos t b)).1 (h1.trans_lt h2)
        exact this
      -- `b` gains
      have hgain : π t b < π (t + 1) b := by
        have h := (punish_step (Z t) y s).2.2.2.2 hs b hb fun i hi => by
          by_cases hib : i = b
          · rw [hib]
          · exact (hlt i hi hib).le
        simp only [hπ, hZsucc]
        exact h
      refine ⟨hbt.trans hgain.le, fun i hi hib => ?_, ?_⟩
      · -- the gap `π t b - π t i` is at least `π 0 b - π 0 i`
        have hgap : π 0 b - π 0 i ≤ π t b - π t i := by
          have e1 : π t b - π t i = π t b * (1 - π t i / π t b) := by
            field_simp [(hpos t b).ne']
          have e0 : π 0 b - π 0 i = π 0 b * (1 - π 0 i / π 0 b) := by
            field_simp [(hpos 0 b).ne']
          rw [e1, e0]
          exact mul_le_mul hbt (by linarith [hr i hi hib])
            (by linarith [(div_lt_one (hpos 0 b)).2 (hmax' i hi hib)]) (hpos t b).le
        have hstep : π (t + 1) i / π (t + 1) b =
            π t i / π t b * Real.exp (s * (π t i - π t b)) := by
          simp only [hπ, hZsucc]
          exact ratio_step (Z t) s hi hb
        rw [hstep]
        calc π t i / π t b * Real.exp (s * (π t i - π t b))
            ≤ π 0 i / π 0 b * Real.exp (-(s * t * (π 0 b - π 0 i))) *
                Real.exp (-(s * (π 0 b - π 0 i))) := by
              refine mul_le_mul (hit i hi hib) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
                (mul_nonneg (div_pos (hpos 0 i) (hpos 0 b)).le (Real.exp_pos _).le)
              nlinarith [mul_le_mul_of_nonneg_left hgap hs.le]
          _ = _ := by
              rw [mul_assoc, ← Real.exp_add]
              push_cast
              ring_nf
      · have hstep : π (t + 1) y / π (t + 1) b =
            π t y / π t b * Real.exp (s * (π t y - 1 - π t b)) := by
          simp only [hπ, hZsucc]
          exact ratio_step_self (Z t) s hb
        have hyb : π t y + π t b ≤ 1 := by
          rw [← hsum t]
          rw [← sum_pair hb.symm]
          exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
            fun i _ _ => (hpos t i).le
        rw [hstep]
        calc π t y / π t b * Real.exp (s * (π t y - 1 - π t b))
            ≤ π 0 y / π 0 b * Real.exp (-(2 * s * t * π 0 b)) *
                Real.exp (-(2 * s * π 0 b)) := by
              refine mul_le_mul hyt (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
                (mul_nonneg (div_pos (hpos 0 y) (hpos 0 b)).le (Real.exp_pos _).le)
              nlinarith [mul_le_mul_of_nonneg_left
                (show π t y - 1 - π t b ≤ -(2 * π 0 b) by linarith) hs.le]
          _ = _ := by
              rw [mul_assoc, ← Real.exp_add]
              push_cast
              ring_nf
  -- the ratios to `b` tend to `0`
  have hexp : ∀ a : ℝ, 0 < a → Tendsto (fun t : ℕ => Real.exp (-(a * t))) atTop (𝓝 0) :=
    fun a ha => Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop ha))
  have hratio : ∀ i, i ≠ b → Tendsto (fun t => π t i / π t b) atTop (𝓝 0) := by
    intro i hib
    have hb0 := hpos 0 b
    by_cases hi : i = y
    · subst hi
      have h := (hexp (2 * s * π 0 b) (by positivity)).const_mul (π 0 i / π 0 b)
      rw [mul_zero] at h
      refine squeeze_zero (fun t => (div_pos (hpos t i) (hpos t b)).le) (fun t => ?_) h
      have := (key t).2.2
      rwa [show 2 * s * (t : ℝ) * π 0 b = 2 * s * π 0 b * t by ring] at this
    · have hg : 0 < s * (π 0 b - π 0 i) := mul_pos hs (by linarith [hmax' i hi hib])
      have h := (hexp _ hg).const_mul (π 0 i / π 0 b)
      rw [mul_zero] at h
      refine squeeze_zero (fun t => (div_pos (hpos t i) (hpos t b)).le) (fun t => ?_) h
      have := (key t).2.1 i hi hib
      rwa [show s * (t : ℝ) * (π 0 b - π 0 i) = s * (π 0 b - π 0 i) * t by ring] at this
  -- so `π t b = 1 / ∑ i, π t i / π t b` tends to `1`
  have hsumr : Tendsto (fun t => ∑ i, π t i / π t b) atTop
      (𝓝 (∑ i, if i = b then (1 : ℝ) else 0)) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    by_cases hib : i = b
    · subst hib
      simp only [↓reduceIte]
      exact tendsto_const_nhds.congr fun t => (div_self (hpos t i).ne').symm
    · simp only [hib, ↓reduceIte]
      exact hratio i hib
  simp only [sum_ite_eq', mem_univ, ↓reduceIte] at hsumr
  have hbt : Tendsto (fun t => π t b) atTop (𝓝 1) := by
    have h := hsumr.inv₀ one_ne_zero
    rw [inv_one] at h
    refine h.congr fun t => ?_
    rw [← sum_div, hsum t, one_div, inv_inv]
  refine ⟨fun t i hi hib => (key t).2.1 i hi hib, fun t => (key t).2.2, hbt, fun i hib => ?_⟩
  have h := (hratio i hib).mul hbt
  rw [zero_mul] at h
  refine h.congr fun t => ?_
  rw [div_mul_cancel₀ _ (hpos t b).ne']

end Cslib.MachineLearning.PunishedAnswers
