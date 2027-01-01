/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.SlidingWindowUCB
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Discounted sums of rewards stay close to their means, for every policy

**Question.** A bandit algorithm that forgets the past geometrically weighs the reward of round $s$
by $\gamma^{t-1-s}$ in round $t$, for a discount $0 \le \gamma \le 1$. How far can the discounted
sum of the rewards of an arm stray from the discounted sum of their means, when the arms are chosen
by any policy from the past?

**Setting.** As in `SlidingWindowUCB`: independent states of the rounds, the state of round $s$
with law $q_s$, rewards $x_s(i)$ in $[0, 1]$ with means $m_s(i)$, and a policy $A$ whose arm $A_s$
in round $s$ depends only on the states of the rounds before $s$.

* `discountedCount`, `discountedDeviation`, `discountedHorizon`: the discounted count
  $N_t(\gamma, i) = \sum_{s < t} \gamma^{t-1-s} \mathbf{1}\{A_s = i\}$, the discounted deviation
  $D_t(\gamma, i)$, the same sum with the weights multiplied by $x_s(i) - m_s(i)$, and
  $n_t(\gamma) = \sum_{s < t} \gamma^s$, the total of the discounted counts over the arms.
* `discountedDeviation_prob_le`: for $\delta \ge 0$ and $\eta > 0$,

$$\Pr\Bigl(N_t(\gamma, i) \ge 1 \text{ and } |D_t(\gamma, i)| \ge \delta \sqrt{N_t(\gamma, i)}\Bigr)
\le 2 \Bigl(\Bigl\lfloor \frac{\log n_t(\gamma)}{\log(1 + \eta)} \Bigr\rfloor + 1\Bigr)
e^{-2\delta^2/(1+\eta)}.$$

**Reading.** The price of normalizing by the random count is the number of slices of a geometric
grid, logarithmic in $n_t(\gamma)$, which is at most $t$ for $0 \le \gamma \le 1$ and at most
$1/(1 - \gamma)$ for $0 \le \gamma < 1$.

## References

* A. Garivier and E. Moulines, *On upper-confidence bound policies for switching bandit problems*,
  Algorithmic Learning Theory (ALT 2011), Lecture Notes in Computer Science 6925, Springer, 2011.
-/

@[expose] public section

namespace Cslib.MachineLearning.Bandit.DiscountedDeviation

open Finset Real Cslib.MachineLearning.Bandit.SlidingWindowUCB

variable {α ι : Type*} {n : ℕ}

-- The probability `∏ t, q t (ω t)` of an outcome `ω` when the states of the rounds are independent
-- and the state of round `t` has law `q t`.
local notation "weight " q:max ω:max => ∏ t, q t (ω t)

/-- **Discounted count of an arm.** For a discount $\gamma$, a sequence of arms $a_0, a_1, \dots$,
a round $t$ and an arm $i$, the sum $N_t(\gamma, i)$ of $\gamma^{t-1-s}$ over the rounds $s < t$ at
which $a_s = i$. The weight $\gamma^0 = 1$ falls on the last round $s = t - 1$, also for
$\gamma = 0$, where $0^0 = 1$; for $\gamma = 1$ it is the ordinary count of plays.

Source: the discounted count of D-UCB, L. Kocsis and Cs. Szepesvári, *Discounted UCB*, 2nd PASCAL
Challenges Workshop (2006), and A. Garivier and E. Moulines, *On upper-confidence bound policies
for switching bandit problems*, ALT 2011; written here for any sequence of arms. -/
def discountedCount [DecidableEq ι] (γ : ℝ) (a : ℕ → ι) (t : ℕ) (i : ι) : ℝ :=
  ∑ s ∈ range t, γ ^ (t - 1 - s) * (if a s = i then 1 else 0)

/-- **Discounted deviation of an arm.** For a discount $\gamma$, laws $q$, rewards $r$, a policy
$A$, an outcome $\omega \in \alpha^n$, a round $t$ and an arm $i$, the sum $D_t(\gamma, i)$ of
$\gamma^{t-1-s} (x_s(i) - m_s(i))$ over the rounds $s < t$ at which $A_s = i$, with the rewards
$x_s(i)$ and means $m_s(i)$ of the sliding-window UCB module (both $0$ for $s \ge n$).

Source: introduced here, after A. Garivier and E. Moulines, *On upper-confidence bound policies
for switching bandit problems*, ALT 2011. -/
noncomputable def discountedDeviation [Fintype α] [DecidableEq ι] (γ : ℝ) (q : Fin n → α → ℝ)
    (r : α → ι → ℝ) (A : ℕ → (Fin n → α) → ι) (ω : Fin n → α) (t : ℕ) (i : ι) : ℝ :=
  ∑ s ∈ range t, γ ^ (t - 1 - s) * (if A s ω = i then reward r ω s i - mean q r s i else 0)

/-- **Discounted horizon.** For a discount $\gamma$ and a round $t$, the sum
$n_t(\gamma) = \sum_{s < t} \gamma^s$, the total of the discounted counts of the arms; for
$\gamma = 1$ it is $t$.

Source: A. Garivier and E. Moulines, *On upper-confidence bound policies for switching bandit
problems*, ALT 2011. -/
def discountedHorizon (γ : ℝ) (t : ℕ) : ℝ :=
  ∑ s ∈ range t, γ ^ s

/-! ### The exponential supermartingale with weights -/

-- For coefficients `c s` fixed in advance, the mean of
-- `exp (∑ (c s (x_s(i) - m_s(i)) - c s ² / 8))` over the rounds `s < u` at which `i` is played is
-- at most `1`.
private theorem sum_weight_exp_le [Fintype α] [DecidableEq ι] {q : Fin n → α → ℝ}
    (hq0 : ∀ t a, 0 ≤ q t a) (hq1 : ∀ t, ∑ a, q t a = 1) {r : α → ι → ℝ}
    (hr : ∀ a i, r a i ∈ Set.Icc (0 : ℝ) 1) {A : ℕ → (Fin n → α) → ι}
    (hA : ∀ t ω ω', (∀ s : Fin n, (s : ℕ) < t → ω s = ω' s) → A t ω = A t ω') (i : ι)
    (c : ℕ → ℝ) : ∀ u, ∑ ω, weight q ω *
      exp (∑ s ∈ (range u).filter (fun s => A s ω = i),
        (c s * (reward r ω s i - mean q r s i) - c s ^ 2 / 8)) ≤ 1 := by
  set G : ℕ → (Fin n → α) → ℝ := fun u ω => exp (∑ s ∈ (range u).filter (fun s => A s ω = i),
    (c s * (reward r ω s i - mean q r s i) - c s ^ 2 / 8)) with hG
  have hGpos : ∀ u ω, 0 ≤ G u ω := fun u ω => (exp_pos _).le
  -- one round multiplies `G` by a factor
  have hstep : ∀ u ω, G (u + 1) ω = G u ω *
      (if A u ω = i then exp (c u * (reward r ω u i - mean q r u i) - c u ^ 2 / 8) else 1) := by
    intro u ω
    simp only [hG]
    rw [Finset.range_add_one, filter_insert]
    split_ifs with hAu
    · rw [sum_insert (by simp), exp_add]; ring
    · rw [mul_one]
  intro u
  induction u with
  | zero => simp [sum_weight hq1]
  | succ u ih =>
    change ∑ ω, weight q ω * G (u + 1) ω ≤ 1
    by_cases hu : u < n
    · -- average over the state of round `u`
      set φ : (Fin n → α) → α → ℝ := fun ω a => G u ω *
        (if A u ω = i then exp (c u * (r a i - mean q r u i) - c u ^ 2 / 8) else 1) with hφ
      have hGφ : ∀ ω, G (u + 1) ω = φ ω (ω ⟨u, hu⟩) := by
        intro ω
        rw [hstep u ω]
        simp only [hφ, reward, hu, ↓reduceDIte]
      have hinv : ∀ ω a b, φ (Function.update ω ⟨u, hu⟩ b) a = φ ω a := by
        intro ω a b
        obtain ⟨hA', hr'⟩ := update_facts (r := r) hA hu ω b
        simp only [hφ, hG, hA' u le_rfl]
        congr 2
        have hF : (range u).filter (fun s => A s (Function.update ω ⟨u, hu⟩ b) = i) =
            (range u).filter (fun s => A s ω = i) :=
          filter_congr fun s hs => by rw [hA' s (mem_range.1 hs).le]
        rw [hF]
        exact sum_congr rfl fun s hs => by
          rw [hr' s (mem_range.1 (mem_filter.1 hs).1) i]
      have havg : ∀ ω, ∑ a, q ⟨u, hu⟩ a * φ ω a ≤ G u ω := by
        intro ω
        simp only [hφ]
        split_ifs with hAu
        · have hm : mean q r u i = ∑ b, q ⟨u, hu⟩ b * r b i := by
            simp only [mean, hu, ↓reduceDIte]
          have hH := sum_mul_exp_le (hq0 ⟨u, hu⟩) (hq1 ⟨u, hu⟩) (fun a => hr a i) (c u)
          rw [← hm] at hH
          have e : ∀ a, q ⟨u, hu⟩ a * (G u ω * exp (c u * (r a i - mean q r u i) - c u ^ 2 / 8)) =
              G u ω * exp (-(c u ^ 2 / 8)) *
                (q ⟨u, hu⟩ a * exp (c u * (r a i - mean q r u i))) := by
            intro a; rw [sub_eq_add_neg, exp_add]; ring
          rw [sum_congr rfl fun a _ => e a, ← mul_sum]
          refine (mul_le_mul_of_nonneg_left hH (mul_nonneg (hGpos u ω) (exp_pos _).le)).trans_eq ?_
          rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
        · rw [← sum_mul, hq1, one_mul, mul_one]
      calc ∑ ω, weight q ω * G (u + 1) ω = ∑ ω, weight q ω * φ ω (ω ⟨u, hu⟩) :=
            sum_congr rfl fun ω _ => by rw [hGφ]
        _ = ∑ ω, weight q ω * ∑ a, q ⟨u, hu⟩ a * φ ω a := sum_weight_mul_avg hq1 _ φ hinv
        _ ≤ ∑ ω, weight q ω * G u ω :=
            sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (havg ω) (weight_nonneg hq0 ω)
        _ ≤ 1 := ih
    · -- beyond the horizon the factor is at most `1`
      have hle : ∀ ω, G (u + 1) ω ≤ G u ω := by
        intro ω
        rw [hstep u ω]
        split_ifs
        · simp only [reward, mean, hu, ↓reduceDIte, sub_self, mul_zero, zero_sub]
          exact mul_le_of_le_one_right (hGpos u ω)
            (exp_le_one_iff.2 (by nlinarith [sq_nonneg (c u)]))
        · rw [mul_one]
      exact (sum_le_sum fun ω _ =>
        mul_le_mul_of_nonneg_left (hle ω) (weight_nonneg hq0 ω)).trans ih

/-! ### One slice of the count -/

-- The discounted count as a sum over the rounds at which the arm is played.
private theorem count_eq_sum_filter [DecidableEq ι] (γ : ℝ) (a : ℕ → ι) (t : ℕ) (i : ι) :
    discountedCount γ a t i = ∑ s ∈ (range t).filter (fun s => a s = i), γ ^ (t - 1 - s) := by
  rw [sum_filter, discountedCount]
  exact sum_congr rfl fun s _ => by split_ifs <;> simp

-- The discounted deviation as a sum over the rounds at which the arm is played.
private theorem deviation_eq_sum_filter [Fintype α] [DecidableEq ι] (γ : ℝ) (q : Fin n → α → ℝ)
    (r : α → ι → ℝ) (A : ℕ → (Fin n → α) → ι) (ω : Fin n → α) (t : ℕ) (i : ι) :
    discountedDeviation γ q r A ω t i = ∑ s ∈ (range t).filter (fun s => A s ω = i),
      γ ^ (t - 1 - s) * (reward r ω s i - mean q r s i) := by
  rw [sum_filter, discountedDeviation]
  exact sum_congr rfl fun s _ => by split_ifs <;> simp

-- The discounted count is at most the discounted horizon.
private theorem count_le_horizon [DecidableEq ι] {γ : ℝ} (hγ0 : 0 ≤ γ) (a : ℕ → ι) (t : ℕ)
    (i : ι) : discountedCount γ a t i ≤ discountedHorizon γ t := by
  rw [discountedHorizon, ← sum_range_reflect, discountedCount]
  exact sum_le_sum fun s _ => by split_ifs <;> simp [pow_nonneg hγ0]

-- On the slice `(1 + η) ^ k ≤ N < (1 + η) ^ (k + 1)`, a deviation of at least `δ √N` in the
-- direction `σ` has probability at most `exp (-2 δ² / (1 + η))`.
private theorem slice_le [Fintype α] [DecidableEq ι] {q : Fin n → α → ℝ}
    (hq0 : ∀ t a, 0 ≤ q t a) (hq1 : ∀ t, ∑ a, q t a = 1) {r : α → ι → ℝ}
    (hr : ∀ a i, r a i ∈ Set.Icc (0 : ℝ) 1) {A : ℕ → (Fin n → α) → ι}
    (hA : ∀ t ω ω', (∀ s : Fin n, (s : ℕ) < t → ω s = ω' s) → A t ω = A t ω')
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (t : ℕ) (i : ι) {δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 < η)
    (k : ℕ) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    ∑ ω, weight q ω * (if (1 + η) ^ k ≤ discountedCount γ (fun s => A s ω) t i ∧
        discountedCount γ (fun s => A s ω) t i < (1 + η) ^ (k + 1) ∧
        δ * √(discountedCount γ (fun s => A s ω) t i) ≤ σ * discountedDeviation γ q r A ω t i
      then 1 else 0) ≤ exp (-(2 * δ ^ 2 / (1 + η))) := by
  set a : ℝ := (1 + η) ^ k with ha
  have ha0 : 0 < a := by positivity
  have hsa : 0 < √a := sqrt_pos.2 ha0
  set b : ℝ := 4 * δ / ((1 + η) * √a) with hb
  have hb0 : 0 ≤ b := by positivity
  set c : ℕ → ℝ := fun s => σ * b * γ ^ (t - 1 - s) with hc
  have hsm := sum_weight_exp_le hq0 hq1 hr hA i c t
  set V : (Fin n → α) → ℝ := fun ω =>
    ∑ s ∈ (range t).filter (fun s => A s ω = i), (γ ^ (t - 1 - s)) ^ 2 with hV
  have hVN : ∀ ω, V ω ≤ discountedCount γ (fun s => A s ω) t i := fun ω => by
    rw [count_eq_sum_filter]
    exact sum_le_sum fun s _ => by
      nlinarith [pow_nonneg hγ0 (t - 1 - s), pow_le_one₀ (n := t - 1 - s) hγ0 hγ1]
  have hsum : ∀ ω, ∑ s ∈ (range t).filter (fun s => A s ω = i),
      (c s * (reward r ω s i - mean q r s i) - c s ^ 2 / 8) =
        b * (σ * discountedDeviation γ q r A ω t i) - b ^ 2 / 8 * V ω := by
    intro ω
    rw [sum_sub_distrib, deviation_eq_sum_filter, mul_sum, mul_sum, mul_sum]
    congr 1
    · exact sum_congr rfl fun s _ => by simp only [hc]; ring
    · exact sum_congr rfl fun s _ => by simp only [hc]; rw [mul_pow, mul_pow, hσ]; ring
  have hpt : ∀ ω, (if (1 + η) ^ k ≤ discountedCount γ (fun s => A s ω) t i ∧
        discountedCount γ (fun s => A s ω) t i < (1 + η) ^ (k + 1) ∧
        δ * √(discountedCount γ (fun s => A s ω) t i) ≤ σ * discountedDeviation γ q r A ω t i
      then (1 : ℝ) else 0) ≤
      exp (∑ s ∈ (range t).filter (fun s => A s ω = i),
        (c s * (reward r ω s i - mean q r s i) - c s ^ 2 / 8)) * exp (-(2 * δ ^ 2 / (1 + η))) := by
    intro ω
    split_ifs with hE
    · obtain ⟨h1, h2, h3⟩ := hE
      set N := discountedCount γ (fun s => A s ω) t i
      rw [← exp_add, one_le_exp_iff, hsum]
      have hsN : √a ≤ √N := sqrt_le_sqrt h1
      have hbδ : b * (δ * √a) = 4 * δ ^ 2 / (1 + η) := by
        rw [hb]; field_simp
      have hb2 : b ^ 2 / 8 * ((1 + η) * a) = 2 * δ ^ 2 / (1 + η) := by
        rw [hb, div_pow, mul_pow, mul_pow, sq_sqrt ha0.le]; field_simp; ring
      have hlow : 4 * δ ^ 2 / (1 + η) ≤ b * (σ * discountedDeviation γ q r A ω t i) := by
        rw [← hbδ]
        exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hsN hδ).trans h3) hb0
      have hup : b ^ 2 / 8 * V ω ≤ 2 * δ ^ 2 / (1 + η) := by
        rw [← hb2]
        refine mul_le_mul_of_nonneg_left ((hVN ω).trans ?_) (by positivity)
        rw [ha, ← pow_succ']
        exact h2.le
      have h42 : 4 * δ ^ 2 / (1 + η) = 2 * (2 * δ ^ 2 / (1 + η)) := by ring
      linarith
    · positivity
  refine (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (weight_nonneg hq0 ω)).trans ?_
  simp only [← mul_assoc, ← sum_mul]
  exact (mul_le_mul_of_nonneg_right hsm (exp_pos _).le).trans_eq (one_mul _)

/-! ### All slices -/

/-- **For every policy whose arm in a round depends only on the earlier rounds, rewards in [0, 1],
0 ≤ γ ≤ 1, δ ≥ 0 and η > 0, the absolute value of the discounted sum of the centred rewards of an
arm is at least δ times the square root of its discounted count N ≥ 1 with probability at most
2(⌊log n_t(γ)/log(1 + η)⌋ + 1) e^(−2δ²/(1+η)).** Let $\alpha$ be a finite set of states, $\iota$ a
set of arms and $r : \alpha \to \iota \to [0, 1]$ the rewards. The states of the rounds are
independent, the state of round $s$ with law $q_s$, and the reward of arm $i$ in round $s$ has mean
$m_s(i)$. Let $A$ be a policy whose arm in round $s$ depends only on the states of the rounds before
$s$, and let $0 \le \gamma \le 1$, $\delta \ge 0$ and $\eta > 0$. For a round $t$ and an arm $i$,
with the discounted count $N_t(\gamma, i)$, the discounted deviation $D_t(\gamma, i)$ and the
discounted horizon $n_t(\gamma)$,

$$\Pr\Bigl(N_t(\gamma, i) \ge 1 \text{ and } |D_t(\gamma, i)| \ge \delta \sqrt{N_t(\gamma, i)}\Bigr)
\le 2 \Bigl(\Bigl\lfloor \frac{\log n_t(\gamma)}{\log(1 + \eta)} \Bigr\rfloor + 1\Bigr)
e^{-2\delta^2/(1+\eta)},$$

with $\log$ the natural logarithm and $\lfloor x \rfloor = 0$ for $x \le 0$. For $t \ge 1$,
$n_t(\gamma) \ge 1$; for $t = 0$, where $n_0(\gamma) = 0 < 1$ and $\log 0 = 0$, the formula gives
one slice, the factor $2$, and the event is empty.

Source: A. Garivier and E. Moulines, *On upper-confidence bound policies for switching bandit
problems*, Algorithmic Learning Theory (ALT 2011), Lecture Notes in Computer Science 6925,
Springer, 2011, in substance; the constants are derived here. Hoeffding's lemma is Mathlib's. -/
theorem discountedDeviation_prob_le [Fintype α] [DecidableEq ι] {q : Fin n → α → ℝ}
    (hq0 : ∀ t a, 0 ≤ q t a) (hq1 : ∀ t, ∑ a, q t a = 1) {r : α → ι → ℝ}
    (hr : ∀ a i, r a i ∈ Set.Icc (0 : ℝ) 1) {A : ℕ → (Fin n → α) → ι}
    (hA : ∀ t ω ω', (∀ s : Fin n, (s : ℕ) < t → ω s = ω' s) → A t ω = A t ω')
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (t : ℕ) (i : ι) {δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 < η) :
    ∑ ω, weight q ω * (if 1 ≤ discountedCount γ (fun s => A s ω) t i ∧
        δ * √(discountedCount γ (fun s => A s ω) t i) ≤ |discountedDeviation γ q r A ω t i|
      then 1 else 0) ≤
      2 * (⌊log (discountedHorizon γ t) / log (1 + η)⌋₊ + 1) * exp (-(2 * δ ^ 2 / (1 + η))) := by
  set K := ⌊log (discountedHorizon γ t) / log (1 + η)⌋₊
  set e := exp (-(2 * δ ^ 2 / (1 + η)))
  have hL : 0 < log (1 + η) := log_pos (by linarith)
  -- the indicator of a slice and a direction
  set E : ℕ → ℝ → (Fin n → α) → ℝ := fun k σ ω =>
    if (1 + η) ^ k ≤ discountedCount γ (fun s => A s ω) t i ∧
        discountedCount γ (fun s => A s ω) t i < (1 + η) ^ (k + 1) ∧
        δ * √(discountedCount γ (fun s => A s ω) t i) ≤ σ * discountedDeviation γ q r A ω t i
      then 1 else 0 with hE
  have hE0 : ∀ k σ ω, 0 ≤ E k σ ω := fun k σ ω => by simp only [hE]; positivity
  have hcover : ∀ ω, (if 1 ≤ discountedCount γ (fun s => A s ω) t i ∧
        δ * √(discountedCount γ (fun s => A s ω) t i) ≤ |discountedDeviation γ q r A ω t i|
      then (1 : ℝ) else 0) ≤ ∑ k ∈ range (K + 1), (E k 1 ω + E k (-1) ω) := by
    intro ω
    split_ifs with hev
    · obtain ⟨h1, h2⟩ := hev
      set N := discountedCount γ (fun s => A s ω) t i
      have hN0 : 0 < N := by linarith
      set k := ⌊log N / log (1 + η)⌋₊
      have hx0 : 0 ≤ log N / log (1 + η) := div_nonneg (log_nonneg h1) hL.le
      have hpowk : (1 + η) ^ k = exp (k * log (1 + η)) := by
        rw [← exp_log (pow_pos (by linarith : (0 : ℝ) < 1 + η) k), log_pow]
      have hk1 : (1 + η) ^ k ≤ N := by
        rw [hpowk, ← exp_log hN0]
        exact exp_le_exp.2 ((le_div_iff₀ hL).1 (Nat.floor_le hx0))
      have hk2 : N < (1 + η) ^ (k + 1) := by
        rw [← exp_log (pow_pos (by linarith : (0 : ℝ) < 1 + η) (k + 1)), log_pow, ← exp_log hN0]
        have := (div_lt_iff₀ hL).1 (Nat.lt_floor_add_one (log N / log (1 + η)))
        exact exp_lt_exp.2 (by push_cast; linarith)
      have hkK : k ∈ range (K + 1) := by
        refine mem_range.2 (Nat.lt_succ_of_le (Nat.floor_mono ?_))
        exact div_le_div_of_nonneg_right
          (log_le_log hN0 (count_le_horizon hγ0 (fun s => A s ω) t i)) hL.le
      refine le_trans ?_ (single_le_sum (f := fun k => E k 1 ω + E k (-1) ω)
        (fun k _ => add_nonneg (hE0 k 1 ω) (hE0 k (-1) ω)) hkK)
      obtain ⟨σ, hσ, hσD⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          δ * √N ≤ σ * discountedDeviation γ q r A ω t i := by
        rcases le_abs.1 h2 with h | h
        exacts [⟨1, Or.inl rfl, by linarith⟩, ⟨-1, Or.inr rfl, by linarith⟩]
      have hEk : E k σ ω = 1 := by
        simp only [hE]; rw [ite_eq_left_iff.2 fun hn => absurd ⟨hk1, hk2, hσD⟩ hn]
      change 1 ≤ E k 1 ω + E k (-1) ω
      rcases hσ with rfl | rfl <;> rw [hEk] <;> linarith [hE0 k 1 ω, hE0 k (-1) ω]
    · exact sum_nonneg fun k _ => add_nonneg (hE0 k 1 ω) (hE0 k (-1) ω)
  refine (sum_le_sum fun ω _ =>
    mul_le_mul_of_nonneg_left (hcover ω) (weight_nonneg hq0 ω)).trans ?_
  calc ∑ ω, weight q ω * ∑ k ∈ range (K + 1), (E k 1 ω + E k (-1) ω)
      = ∑ k ∈ range (K + 1),
          (∑ ω, weight q ω * E k 1 ω + ∑ ω, weight q ω * E k (-1) ω) := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun k _ => by
          rw [← sum_add_distrib]; exact sum_congr rfl fun ω _ => by ring
    _ ≤ ∑ k ∈ range (K + 1), (e + e) :=
        sum_le_sum fun k _ => add_le_add
          (slice_le hq0 hq1 hr hA hγ0 hγ1 t i hδ hη k (by norm_num))
          (slice_le hq0 hq1 hr hA hγ0 hγ1 t i hδ hη k (by norm_num))
    _ = 2 * (K + 1) * e := by
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

end Cslib.MachineLearning.Bandit.DiscountedDeviation
