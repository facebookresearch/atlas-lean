/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Algebra.BigOperators.Field

/-!
# Averaging the KL penalty over the tokens of each answer

For finitely many answers $y$ with lengths $\ell(y) > 0$ (numbers of tokens), real rewards
$r(y)$, a reference law $\pi_0$ and a coefficient $\beta > 0$, the penalty considered here is the
mean over the $\ell(y)$ tokens of $y$ of the log-ratio of the current policy $\pi$ to the
reference at each token. These log-ratios sum to $\log(\pi(y)/\pi_0(y))$, so the penalty of $y$
is $\log(\pi(y)/\pi_0(y))/\ell(y)$, and the objective averaged over the answers of the current
policy is
$$J(\pi) = \sum_y \pi(y) \left( r(y) - \frac{\beta}{\ell(y)} \log \frac{\pi(y)}{\pi_0(y)} \right).$$
GRPO's own estimate of the divergence at a token, $u - \log u - 1$ with $u$ the ratio of the
reference to the policy, is a different one; the statements below are about $J$. Which law
maximizes $J$, and does a large $\beta$ keep it near the reference?

* `lengthAveragedObjective`, `lengthTilt`: for finitely many answers, the objective $J(\pi)$ and
  the tilt $\pi_\kappa(y) = \pi_0(y) \exp(\ell(y)(r(y) - \kappa)/\beta - 1)$ of a real $\kappa$.
* `lengthAveraged_optimum`: for finitely many answers, $\beta > 0$, lengths $\ell(y) > 0$, real
  rewards and a reference law $\pi_0$: exactly one $\kappa$ gives $\sum_y \pi_\kappa(y) = 1$; then
  $\pi_\kappa \ge 0$ vanishes where $\pi_0$ does, and every law $\pi$ that vanishes where $\pi_0$
  does has
  $J(\pi_\kappa) - J(\pi) = \beta \sum_y (\pi(y) \log(\pi(y)/\pi_\kappa(y)) - \pi(y) +
  \pi_\kappa(y))/\ell(y) \ge 0$, with equality exactly when $\pi = \pi_\kappa$. The answer $y$
  sees the temperature $\beta/\ell(y)$.
* `lengthAveraged_equalRewards`: for finitely many answers, lengths $\ell(y) > 0$ and a reference
  law $\pi_0$: exactly one $c$ has $\sum_y \pi_0(y) e^{c \ell(y)} = e$; it is positive; for every
  $\beta > 0$ and every common reward $\rho$, the tilt of $\kappa = \rho - \beta c$ has mass $1$
  and is $\pi_0(y) e^{c \ell(y) - 1}$, the same for every $\beta$; this law is $\pi_0$ exactly
  when $\ell$ is constant on the answers charged by $\pi_0$; and its mean length is at least that
  of $\pi_0$, with equality exactly in that case.
* `tendsto_lengthTilt_atTop`: for finitely many answers, lengths $\ell(y) > 0$, real rewards, a
  nonnegative $\pi_0$, real $\kappa(\beta)$ with $\sum_y \pi_{\kappa(\beta)}(y) = 1$ for every
  $\beta > 0$, and $c$ with $\sum_y \pi_0(y) e^{c \ell(y)} = e$: as $\beta \to \infty$, the tilt
  tends at every answer to $\pi_0(y) e^{c \ell(y) - 1}$.
* `tendsto_lengthTilt_nhdsGT_zero`: for finitely many answers, lengths $\ell(y) > 0$, real
  rewards, a nonnegative $\pi_0$ and real $\kappa(\beta)$ with $\sum_y \pi_{\kappa(\beta)}(y) = 1$
  for every $\beta > 0$: as $\beta \to 0$ from above, the tilt tends to $0$ at every answer whose
  reward is below that of an answer charged by $\pi_0$.

**Reading.** With the penalty averaged over the tokens of each answer, finitely many answers,
lengths $\ell(y) > 0$ and $\beta > 0$, the best law is the reference tilted by
$\exp(\ell(y)(r(y) - \kappa)/\beta - 1)$. With equal rewards it moves toward the longer answers
by a tilt that does not depend on $\beta$, it stays at the reference only when all the answers
charged by the reference have the same length, and as $\beta \to \infty$ the best law tends to
this tilt rather than to the reference. For two answers of $1$ and $2$ tokens with equal rewards
and a uniform reference, the longer one gets $1 - (\sqrt{1 + 8e} - 1)/(4e)$, about $0.653$, for
every $\beta > 0$.

## References

* Z. Shao, P. Wang, Q. Zhu, R. Xu, J. Song, X. Bi, H. Zhang, M. Zhang, Y. K. Li, Y. Wu and
  D. Guo, *DeepSeekMath: Pushing the limits of mathematical reasoning in open language models*,
  arXiv:2402.03300, 2024.
* Z. Liu, C. Chen, W. Li, P. Qi, T. Pang, C. Du, W. S. Lee and M. Lin, *Understanding R1-Zero-like
  training: a critical perspective*, arXiv:2503.20783, 2025.
-/

@[expose] public section

open Finset Filter Topology Real

namespace Cslib.MachineLearning.VerifiableRewards

variable {Y : Type*} [Fintype Y]

/-- **Objective with the penalty averaged over the tokens of each answer.** Let finitely many
answers $y$ have lengths $\ell(y)$ and rewards $r(y)$, let $\pi_0$ be a reference law, $\pi$ a
law and $\beta$ a coefficient. The objective is
$J(\pi) = \sum_y \pi(y) (r(y) - (\beta/\ell(y)) \log(\pi(y)/\pi_0(y)))$, the expected reward
minus $\beta$ times the mean over the tokens of the log-ratio of $\pi$ to $\pi_0$, the log-ratio of
an answer being the sum of those of its tokens. With Lean's conventions $x/0 = 0$ and $\log 0 = 0$,
a term with $\pi(y) = 0$ contributes $0$, a term with $\pi_0(y) = 0 < \pi(y)$ contributes
$\pi(y) r(y)$ with no penalty, where the divergence would be infinite, and a length $\ell(y) = 0$
gives no penalty to its answer; this is why laws are compared among those that vanish where $\pi_0$
does.

Source: the per-token average of the penalty in the objective of Z. Shao, P. Wang, Q. Zhu, R. Xu,
J. Song, X. Bi, H. Zhang, M. Zhang, Y. K. Li, Y. Wu and D. Guo, *DeepSeekMath: Pushing the limits of
mathematical reasoning in open language models*, arXiv:2402.03300, 2024, with the log-ratio in place
of the estimate of the divergence used there; written here for whole answers. -/
noncomputable def lengthAveragedObjective (β : ℝ) (ℓ r π₀ π : Y → ℝ) : ℝ :=
  ∑ y, π y * (r y - β / ℓ y * log (π y / π₀ y))

/-- **Tilt of the reference with a temperature per answer.** Let finitely many answers $y$ have
lengths $\ell(y)$ and rewards $r(y)$, let $\pi_0$ be a reference law, $\beta$ a coefficient and
$\kappa$ a real. The tilt is $\pi_\kappa(y) = \pi_0(y) \exp(\ell(y)(r(y) - \kappa)/\beta - 1)$, the
reference tilted by the reward at the temperature $\beta/\ell(y)$. For $\beta = 0$ the exponent is
$-1$, by the convention $x/0 = 0$.

Source: introduced here, as notation. -/
noncomputable def lengthTilt (β : ℝ) (ℓ r π₀ : Y → ℝ) (κ : ℝ) (y : Y) : ℝ :=
  π₀ y * exp (ℓ y * (r y - κ) / β - 1)

-- One Gibbs term: `x log (x / y) - x + y ≥ 0` for `x ≥ 0 < y`, with equality only at `x = y`.
private lemma gibbs_term {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    0 ≤ x * log (x / y) - x + y ∧ (x * log (x / y) - x + y = 0 ↔ x = y) := by
  rcases hx.lt_or_eq with hx | hx
  · have hlog : log (x / y) = -log (y / x) := by rw [← log_inv, inv_div]
    have h1 := log_le_sub_one_of_pos (div_pos hy hx)
    have key : x * log (x / y) - x + y = x * ((y / x - 1) - log (y / x)) := by
      rw [hlog]; field_simp; ring
    refine ⟨by rw [key]; exact mul_nonneg hx.le (by linarith), fun h => ?_,
      fun h => by rw [h, div_self hy.ne', log_one]; ring⟩
    by_contra hne
    have h2 := log_lt_sub_one_of_pos (div_pos hy hx)
      (by rw [Ne, div_eq_one_iff_eq hx.ne']; exact fun h' => hne h'.symm)
    rw [key] at h
    have : 0 < x * ((y / x - 1) - log (y / x)) := mul_pos hx (by linarith)
    linarith
  · rw [← hx]
    simp only [zero_mul, sub_zero, zero_add]
    exact ⟨hy.le, fun h => by linarith, fun h => by linarith⟩

-- The total mass of the tilt is continuous and strictly decreasing in the normalizer.
private lemma tilt_sum_spec {β : ℝ} (hβ : 0 < β) {ℓ : Y → ℝ} (hℓ : ∀ y, 0 < ℓ y) (r : Y → ℝ)
    {π₀ : Y → ℝ} (hπ₀0 : ∀ y, 0 ≤ π₀ y) (hπ₀1 : ∑ y, π₀ y = 1) :
    Continuous (fun κ => ∑ y, lengthTilt β ℓ r π₀ κ y) ∧
      StrictAnti (fun κ => ∑ y, lengthTilt β ℓ r π₀ κ y) := by
  refine ⟨by unfold lengthTilt; fun_prop, fun κ κ' hκ => ?_⟩
  obtain ⟨y₀, hy₀⟩ : ∃ y, 0 < π₀ y := by
    by_contra h
    push Not at h
    have : ∑ y, π₀ y = 0 := Finset.sum_eq_zero fun y _ => le_antisymm (h y) (hπ₀0 y)
    linarith
  have hexp : ∀ y, exp (ℓ y * (r y - κ') / β - 1) < exp (ℓ y * (r y - κ) / β - 1) := fun y =>
    exp_lt_exp.2 (by
      have := hℓ y
      have : ℓ y * (r y - κ') < ℓ y * (r y - κ) := by nlinarith
      have := div_lt_div_of_pos_right this hβ
      linarith)
  exact Finset.sum_lt_sum (fun y _ => mul_le_mul_of_nonneg_left (hexp y).le (hπ₀0 y))
    ⟨y₀, mem_univ _, mul_lt_mul_of_pos_left (hexp y₀) hy₀⟩

-- A law that charges only what `π₀` charges, read against the tilt.
omit [Fintype Y] in
private lemma objective_term {β : ℝ} (hβ : 0 < β) {ℓ : Y → ℝ} (hℓ : ∀ y, 0 < ℓ y) (r : Y → ℝ)
    {π₀ : Y → ℝ} (hπ₀0 : ∀ y, 0 ≤ π₀ y) (κ : ℝ) {π : Y → ℝ} (hπ0 : ∀ y, 0 ≤ π y)
    (hπs : ∀ y, π₀ y = 0 → π y = 0) (y : Y) :
    π y * (r y - β / ℓ y * log (π y / π₀ y)) =
      π y * (κ + β / ℓ y) - β * (π y * log (π y / lengthTilt β ℓ r π₀ κ y)) / ℓ y := by
  have hl := (hℓ y).ne'
  rcases (hπ0 y).lt_or_eq with hp | hp
  · have h0 : 0 < π₀ y := (hπ₀0 y).lt_of_ne fun h => hp.ne' (hπs y h.symm)
    have hlog : log (π y / π₀ y) =
        log (π y / lengthTilt β ℓ r π₀ κ y) + (ℓ y * (r y - κ) / β - 1) := by
      unfold lengthTilt
      rw [log_div hp.ne' h0.ne', log_div hp.ne' (by positivity), log_mul h0.ne' (exp_pos _).ne',
        log_exp]
      ring
    rw [hlog]
    field_simp
    ring
  · rw [← hp]
    ring

/-- **For finitely many answers of positive lengths, $\beta > 0$ and a reference law, the penalty
averaged over the tokens of each answer has exactly one best law among the laws that vanish where
the reference does: the reference tilted at the temperature $\beta/\ell(y)$.** Let finitely many
answers $y$ have lengths $\ell(y) > 0$ and real rewards $r(y)$, let $\beta > 0$ and let
$\pi_0 \ge 0$ with $\sum_y \pi_0(y) = 1$. Then:
1. exactly one real $\kappa$ has $\sum_y \pi_\kappa(y) = 1$;
2. for such a $\kappa$, $\pi_\kappa \ge 0$ and $\pi_\kappa(y) = 0$ whenever $\pi_0(y) = 0$;
3. for such a $\kappa$ and every law $\pi \ge 0$ with $\sum_y \pi(y) = 1$ and $\pi(y) = 0$ whenever
   $\pi_0(y) = 0$,
   $J(\pi_\kappa) - J(\pi) = \beta \sum_y (\pi(y) \log(\pi(y)/\pi_\kappa(y)) - \pi(y) +
   \pi_\kappa(y))/\ell(y)$, $J(\pi) \le J(\pi_\kappa)$, and $J(\pi) = J(\pi_\kappa)$ exactly when
   $\pi = \pi_\kappa$.

Source: derived here. When every length equals one value $L$, item 3 is the optimum of reward
maximization with the divergence penalty of coefficient $\beta/L$, which also follows (not
formalized) from R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct
Preference Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023, Section 4,
equation (4), and M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and
R. Munos, *A General Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS
2024, Appendix A.1. -/
theorem lengthAveraged_optimum {β : ℝ} (hβ : 0 < β) {ℓ : Y → ℝ} (hℓ : ∀ y, 0 < ℓ y) (r : Y → ℝ)
    {π₀ : Y → ℝ} (hπ₀0 : ∀ y, 0 ≤ π₀ y) (hπ₀1 : ∑ y, π₀ y = 1) :
    (∃! κ, ∑ y, lengthTilt β ℓ r π₀ κ y = 1) ∧
    ∀ κ, ∑ y, lengthTilt β ℓ r π₀ κ y = 1 →
      ((∀ y, 0 ≤ lengthTilt β ℓ r π₀ κ y) ∧ (∀ y, π₀ y = 0 → lengthTilt β ℓ r π₀ κ y = 0)) ∧
      ∀ π : Y → ℝ, (∀ y, 0 ≤ π y) → ∑ y, π y = 1 → (∀ y, π₀ y = 0 → π y = 0) →
        lengthAveragedObjective β ℓ r π₀ (lengthTilt β ℓ r π₀ κ) -
            lengthAveragedObjective β ℓ r π₀ π =
          β * ∑ y, (π y * log (π y / lengthTilt β ℓ r π₀ κ y) - π y +
            lengthTilt β ℓ r π₀ κ y) / ℓ y ∧
        lengthAveragedObjective β ℓ r π₀ π ≤
          lengthAveragedObjective β ℓ r π₀ (lengthTilt β ℓ r π₀ κ) ∧
        (lengthAveragedObjective β ℓ r π₀ π =
          lengthAveragedObjective β ℓ r π₀ (lengthTilt β ℓ r π₀ κ) ↔
            π = lengthTilt β ℓ r π₀ κ) := by
  obtain ⟨hcont, hanti⟩ := tilt_sum_spec hβ hℓ r hπ₀0 hπ₀1
  refine ⟨?_, fun κ hκ => ?_⟩
  · -- a root by the intermediate value theorem
    obtain ⟨y₀, hy₀⟩ : ∃ y, 0 < π₀ y := by
      by_contra h
      push Not at h
      have : ∑ y, π₀ y = 0 := Finset.sum_eq_zero fun y _ => le_antisymm (h y) (hπ₀0 y)
      linarith
    set κ₁ := r y₀ - β * (1 - log (π₀ y₀)) / ℓ y₀
    set κ₂ := ∑ y, |r y|
    have h1 : 1 ≤ ∑ y, lengthTilt β ℓ r π₀ κ₁ y := by
      have hterm : lengthTilt β ℓ r π₀ κ₁ y₀ = 1 := by
        unfold lengthTilt
        have : ℓ y₀ * (r y₀ - κ₁) / β - 1 = -log (π₀ y₀) := by
          simp only [κ₁]
          field_simp [(hℓ y₀).ne', hβ.ne']
          ring
        rw [this, exp_neg, exp_log hy₀, mul_inv_cancel₀ hy₀.ne']
      rw [← hterm]
      exact Finset.single_le_sum (f := fun y => lengthTilt β ℓ r π₀ κ₁ y)
        (fun y _ => mul_nonneg (hπ₀0 y) (exp_pos _).le) (mem_univ y₀)
    have h2 : ∑ y, lengthTilt β ℓ r π₀ κ₂ y ≤ 1 := by
      calc ∑ y, lengthTilt β ℓ r π₀ κ₂ y ≤ ∑ y, π₀ y := Finset.sum_le_sum fun y _ => by
            unfold lengthTilt
            refine mul_le_of_le_one_right (hπ₀0 y) (exp_le_one_iff.2 ?_)
            have hr : r y ≤ κ₂ := (le_abs_self _).trans
              (Finset.single_le_sum (f := fun y => |r y|) (fun _ _ => abs_nonneg _) (mem_univ y))
            have : ℓ y * (r y - κ₂) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hℓ y).le (by linarith)
            have := div_nonpos_of_nonpos_of_nonneg this hβ.le
            linarith
        _ = 1 := hπ₀1
    obtain ⟨κ, -, hκ⟩ := intermediate_value_uIcc (a := κ₁) (b := κ₂) hcont.continuousOn
      (Set.mem_uIcc.2 (Or.inr ⟨h2, h1⟩))
    exact ⟨κ, hκ, fun κ' hκ' => hanti.injective (hκ'.trans hκ.symm)⟩
  -- the optimum
  have hT0 : ∀ y, 0 ≤ lengthTilt β ℓ r π₀ κ y := fun y => mul_nonneg (hπ₀0 y) (exp_pos _).le
  have hTs : ∀ y, π₀ y = 0 → lengthTilt β ℓ r π₀ κ y = 0 := fun y h => by
    unfold lengthTilt; rw [h, zero_mul]
  have hTpos : ∀ y, 0 < π₀ y → 0 < lengthTilt β ℓ r π₀ κ y := fun y h => mul_pos h (exp_pos _)
  refine ⟨⟨hT0, hTs⟩, fun π hπ0 hπ1 hπs => ?_⟩
  -- the objective of a law against the tilt
  have hJ : ∀ π' : Y → ℝ, (∀ y, 0 ≤ π' y) → ∑ y, π' y = 1 → (∀ y, π₀ y = 0 → π' y = 0) →
      lengthAveragedObjective β ℓ r π₀ π' = κ + ∑ y, (β * π' y / ℓ y -
        β * (π' y * log (π' y / lengthTilt β ℓ r π₀ κ y)) / ℓ y) := fun π' h0 h1 hs => by
    unfold lengthAveragedObjective
    rw [Finset.sum_congr rfl fun y _ => objective_term hβ hℓ r hπ₀0 κ h0 hs y]
    have : ∑ y, (π' y * (κ + β / ℓ y) - β * (π' y * log (π' y / lengthTilt β ℓ r π₀ κ y)) / ℓ y)
        = κ * ∑ y, π' y + ∑ y, (β * π' y / ℓ y -
          β * (π' y * log (π' y / lengthTilt β ℓ r π₀ κ y)) / ℓ y) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [this, h1, mul_one]
  have hself : ∀ y, lengthTilt β ℓ r π₀ κ y * log (lengthTilt β ℓ r π₀ κ y /
      lengthTilt β ℓ r π₀ κ y) = 0 := fun y => by
    rcases (hT0 y).lt_or_eq with h | h
    · rw [div_self h.ne', log_one, mul_zero]
    · rw [← h, zero_mul]
  have hTs' : ∀ y, π₀ y = 0 → lengthTilt β ℓ r π₀ κ y = 0 := hTs
  have hdiff : lengthAveragedObjective β ℓ r π₀ (lengthTilt β ℓ r π₀ κ) -
      lengthAveragedObjective β ℓ r π₀ π = β * ∑ y, (π y * log (π y / lengthTilt β ℓ r π₀ κ y) -
        π y + lengthTilt β ℓ r π₀ κ y) / ℓ y := by
    rw [hJ _ hT0 hκ hTs', hJ π hπ0 hπ1 hπs, Finset.mul_sum]
    simp only [hself, mul_zero, zero_div, sub_zero]
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by field_simp [(hℓ y).ne']; ring
  -- each term is nonnegative and vanishes only where the laws agree
  have hterm : ∀ y, 0 ≤ (π y * log (π y / lengthTilt β ℓ r π₀ κ y) - π y +
      lengthTilt β ℓ r π₀ κ y) / ℓ y ∧ ((π y * log (π y / lengthTilt β ℓ r π₀ κ y) - π y +
      lengthTilt β ℓ r π₀ κ y) / ℓ y = 0 ↔ π y = lengthTilt β ℓ r π₀ κ y) := fun y => by
    rcases (hπ₀0 y).lt_or_eq with h | h
    · obtain ⟨g0, g1⟩ := gibbs_term (hπ0 y) (hTpos y h)
      exact ⟨div_nonneg g0 (hℓ y).le, by rw [div_eq_zero_iff, or_iff_left (hℓ y).ne']; exact g1⟩
    · rw [hπs y h.symm, hTs y h.symm]
      simp
  have hsum0 : 0 ≤ ∑ y, (π y * log (π y / lengthTilt β ℓ r π₀ κ y) - π y +
      lengthTilt β ℓ r π₀ κ y) / ℓ y := Finset.sum_nonneg fun y _ => (hterm y).1
  refine ⟨hdiff, by nlinarith, ⟨fun h => ?_, fun h => by rw [h]⟩⟩
  have hz : β * ∑ y, (π y * log (π y / lengthTilt β ℓ r π₀ κ y) - π y +
      lengthTilt β ℓ r π₀ κ y) / ℓ y = 0 := by rw [← hdiff, h, sub_self]
  have hz' := (mul_eq_zero.1 hz).resolve_left hβ.ne'
  rw [Finset.sum_eq_zero_iff_of_nonneg fun y _ => (hterm y).1] at hz'
  exact funext fun y => (hterm y).2.1 (hz' y (mem_univ y))

-- A law on `Y` charges some answer.
private lemma exists_pos_of_sum {π₀ : Y → ℝ} (hπ₀0 : ∀ y, 0 ≤ π₀ y) (hπ₀1 : ∑ y, π₀ y = 1) :
    ∃ y, 0 < π₀ y := by
  by_contra h
  push Not at h
  have : ∑ y, π₀ y = 0 := Finset.sum_eq_zero fun y _ => le_antisymm (h y) (hπ₀0 y)
  linarith

-- `(a - b) (exp (c a) - exp (c b))` is nonnegative for `c > 0`, and zero only at `a = b`.
private lemma mul_exp_sub_nonneg {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    0 ≤ (a - b) * (exp (c * a) - exp (c * b)) ∧
      ((a - b) * (exp (c * a) - exp (c * b)) = 0 ↔ a = b) := by
  rcases lt_trichotomy a b with h | h | h
  · have : exp (c * a) < exp (c * b) := exp_lt_exp.2 (by nlinarith)
    have hp : 0 < (a - b) * (exp (c * a) - exp (c * b)) := mul_pos_of_neg_of_neg (by linarith)
      (by linarith)
    exact ⟨hp.le, fun h' => absurd h' hp.ne', fun h' => absurd h' h.ne⟩
  · subst h; simp
  · have : exp (c * b) < exp (c * a) := exp_lt_exp.2 (by nlinarith)
    have hp : 0 < (a - b) * (exp (c * a) - exp (c * b)) := mul_pos (by linarith) (by linarith)
    exact ⟨hp.le, fun h' => absurd h' hp.ne', fun h' => absurd h' h.ne'⟩

/-- **With equal rewards and positive lengths, the best law for the penalty averaged over tokens is
the same for every $\beta > 0$ and is longer on average than the reference, unless all the answers
charged by the reference have the same length.** Let finitely many answers $y$ have lengths
$\ell(y) > 0$, and let $\pi_0 \ge 0$ with $\sum_y \pi_0(y) = 1$. Then:
1. exactly one real $c$ has $\sum_y \pi_0(y) e^{c \ell(y)} = e$;
2. for such a $c$: $c > 0$; for every $\beta > 0$ and every common reward $\rho$, the tilt of
   $\kappa = \rho - \beta c$ has total mass $1$ and is $\pi_0(y) e^{c \ell(y) - 1}$, the same for
   every $\beta$; this law is $\pi_0$ exactly when $\ell$ takes one value on the answers with
   $\pi_0(y) > 0$; and $\sum_y \pi_0(y) \ell(y) \le \sum_y \pi_0(y) e^{c \ell(y) - 1} \ell(y)$,
   with equality exactly in that case.

Source: derived here. -/
theorem lengthAveraged_equalRewards {ℓ : Y → ℝ} (hℓ : ∀ y, 0 < ℓ y) {π₀ : Y → ℝ}
    (hπ₀0 : ∀ y, 0 ≤ π₀ y) (hπ₀1 : ∑ y, π₀ y = 1) :
    (∃! c, ∑ y, π₀ y * exp (c * ℓ y) = exp 1) ∧
    ∀ c, ∑ y, π₀ y * exp (c * ℓ y) = exp 1 →
      0 < c ∧
      (∀ β, 0 < β → ∀ ρ, ∑ y, lengthTilt β ℓ (fun _ => ρ) π₀ (ρ - β * c) y = 1 ∧
        lengthTilt β ℓ (fun _ => ρ) π₀ (ρ - β * c) = fun y => π₀ y * exp (c * ℓ y - 1)) ∧
      ((fun y => π₀ y * exp (c * ℓ y - 1)) = π₀ ↔ ∃ L, ∀ y, 0 < π₀ y → ℓ y = L) ∧
      ∑ y, π₀ y * ℓ y ≤ ∑ y, π₀ y * exp (c * ℓ y - 1) * ℓ y ∧
      (∑ y, π₀ y * ℓ y = ∑ y, π₀ y * exp (c * ℓ y - 1) * ℓ y ↔
        ∃ L, ∀ y, 0 < π₀ y → ℓ y = L) := by
  obtain ⟨y₀, hy₀⟩ := exists_pos_of_sum hπ₀0 hπ₀1
  set h : ℝ → ℝ := fun c => ∑ y, π₀ y * exp (c * ℓ y) with hh
  have hmono : StrictMono h := fun c c' hcc' => by
    have hexp : ∀ y, exp (c * ℓ y) < exp (c' * ℓ y) := fun y =>
      exp_lt_exp.2 (mul_lt_mul_of_pos_right hcc' (hℓ y))
    exact Finset.sum_lt_sum (fun y _ => mul_le_mul_of_nonneg_left (hexp y).le (hπ₀0 y))
      ⟨y₀, mem_univ _, mul_lt_mul_of_pos_left (hexp y₀) hy₀⟩
  have hcont : Continuous h := by simp only [hh]; fun_prop
  have h0 : h 0 = 1 := by simp [hh, hπ₀1]
  have hpos : ∀ c, h c = exp 1 → 0 < c := fun c hc => by
    by_contra hle
    push Not at hle
    have := hmono.monotone hle
    rw [h0, hc] at this
    linarith [add_one_lt_exp (one_ne_zero (α := ℝ))]
  refine ⟨?_, fun c hc => ?_⟩
  · set c₂ := ∑ y, 1 / ℓ y
    have h2 : exp 1 ≤ h c₂ := by
      calc exp 1 = ∑ y, π₀ y * exp 1 := by rw [← Finset.sum_mul, hπ₀1, one_mul]
        _ ≤ h c₂ := Finset.sum_le_sum fun y _ => by
          refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (hπ₀0 y)
          have : 1 / ℓ y ≤ c₂ := Finset.single_le_sum (f := fun y => 1 / ℓ y)
            (fun y _ => (one_div_pos.2 (hℓ y)).le) (mem_univ y)
          have := mul_le_mul_of_nonneg_right this (hℓ y).le
          rwa [one_div_mul_cancel (hℓ y).ne'] at this
    have h1e : (1 : ℝ) ≤ exp 1 := by linarith [add_one_lt_exp (one_ne_zero (α := ℝ))]
    obtain ⟨c, -, hc⟩ := intermediate_value_uIcc (a := 0) (b := c₂) hcont.continuousOn
      (Set.mem_uIcc.2 (Or.inl ⟨by rw [h0]; exact h1e, h2⟩))
    exact ⟨c, hc, fun c' hc' => hmono.injective (hc'.trans hc.symm)⟩
  have hc0 := hpos c hc
  have hsplit : ∀ y, π₀ y * exp (c * ℓ y - 1) = π₀ y * exp (c * ℓ y) / exp 1 := fun y => by
    rw [exp_sub, mul_div_assoc]
  have hsum1 : ∑ y, π₀ y * exp (c * ℓ y - 1) = 1 := by
    simp only [hsplit, ← Finset.sum_div]
    exact div_eq_one_iff_eq (exp_pos 1).ne' |>.2 hc
  -- the double sum of the covariance
  have hD : ∑ y, ∑ z, π₀ y * π₀ z * ((ℓ y - ℓ z) * (exp (c * ℓ y) - exp (c * ℓ z))) =
      2 * exp 1 * (∑ y, π₀ y * exp (c * ℓ y - 1) * ℓ y - ∑ y, π₀ y * ℓ y) := by
    have e1 : ∀ y z, π₀ y * π₀ z * ((ℓ y - ℓ z) * (exp (c * ℓ y) - exp (c * ℓ z))) =
        π₀ y * ℓ y * exp (c * ℓ y) * π₀ z + π₀ z * ℓ z * exp (c * ℓ z) * π₀ y -
          π₀ y * ℓ y * (π₀ z * exp (c * ℓ z)) - π₀ z * ℓ z * (π₀ y * exp (c * ℓ y)) := by
      intros; ring
    have e2 : ∀ y, π₀ y * exp (c * ℓ y - 1) * ℓ y = π₀ y * ℓ y * exp (c * ℓ y) / exp 1 :=
      fun y => by rw [exp_sub]; ring
    have s1 : ∑ y, ∑ z, π₀ y * ℓ y * exp (c * ℓ y) * π₀ z = ∑ y, π₀ y * ℓ y * exp (c * ℓ y) := by
      simp only [← Finset.mul_sum, hπ₀1, mul_one]
    have s2 : ∑ y, ∑ z, π₀ z * ℓ z * exp (c * ℓ z) * π₀ y = ∑ y, π₀ y * ℓ y * exp (c * ℓ y) := by
      rw [Finset.sum_comm]; exact s1
    have s3 : ∑ y, ∑ z, π₀ y * ℓ y * (π₀ z * exp (c * ℓ z)) = (∑ y, π₀ y * ℓ y) * exp 1 := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul, hc]
    have s4 : ∑ y, ∑ z, π₀ z * ℓ z * (π₀ y * exp (c * ℓ y)) = (∑ y, π₀ y * ℓ y) * exp 1 := by
      rw [Finset.sum_comm]; exact s3
    rw [Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => e1 y z]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [s1, s2, s3, s4, Finset.sum_congr rfl fun y _ => e2 y, ← Finset.sum_div]
    generalize ∑ y, π₀ y * ℓ y * exp (c * ℓ y) = A
    field_simp
    ring
  have hterm : ∀ y z, 0 ≤ π₀ y * π₀ z * ((ℓ y - ℓ z) * (exp (c * ℓ y) - exp (c * ℓ z))) :=
    fun y z => mul_nonneg (mul_nonneg (hπ₀0 y) (hπ₀0 z)) (mul_exp_sub_nonneg hc0 _ _).1
  have hDnn : 0 ≤ ∑ y, ∑ z, π₀ y * π₀ z * ((ℓ y - ℓ z) * (exp (c * ℓ y) - exp (c * ℓ z))) :=
    Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun z _ => hterm y z
  have he : 0 < 2 * exp 1 := by positivity
  refine ⟨hc0, fun β hβ ρ => ?_, ⟨fun hfun => ?_, fun ⟨L, hL⟩ => ?_⟩, ?_, ⟨fun heq => ?_,
    fun ⟨L, hL⟩ => ?_⟩⟩
  · have hfun : lengthTilt β ℓ (fun _ => ρ) π₀ (ρ - β * c) = fun y => π₀ y * exp (c * ℓ y - 1) :=
      funext fun y => by
        unfold lengthTilt
        congr 2
        field_simp
        ring
    exact ⟨by rw [hfun]; exact hsum1, hfun⟩
  · refine ⟨1 / c, fun y hy => ?_⟩
    have h1 := congrFun hfun y
    have h2 : exp (c * ℓ y - 1) = 1 := by
      have := (mul_right_inj' hy.ne').1 (h1.trans (mul_one (π₀ y)).symm)
      exact this
    rw [exp_eq_one_iff] at h2
    field_simp
    linarith
  · -- constant lengths on the support: `c L = 1`
    have hcL : c * L = 1 := by
      have : ∑ y, π₀ y * exp (c * ℓ y) = exp (c * L) := by
        calc ∑ y, π₀ y * exp (c * ℓ y) = ∑ y, π₀ y * exp (c * L) := Finset.sum_congr rfl
              fun y _ => by
                rcases (hπ₀0 y).lt_or_eq with hy | hy
                · rw [hL y hy]
                · rw [← hy, zero_mul, zero_mul]
          _ = exp (c * L) := by rw [← Finset.sum_mul, hπ₀1, one_mul]
      rw [hc] at this
      exact (exp_injective this).symm
    funext y
    rcases (hπ₀0 y).lt_or_eq with hy | hy
    · rw [hL y hy, hcL, sub_self, exp_zero, mul_one]
    · rw [← hy, zero_mul]
  · have := div_nonneg hDnn he.le
    rw [hD, mul_div_cancel_left₀ _ he.ne'] at this
    linarith
  · have hz : ∑ y, ∑ z, π₀ y * π₀ z * ((ℓ y - ℓ z) * (exp (c * ℓ y) - exp (c * ℓ z))) = 0 := by
      rw [hD, ← heq, sub_self, mul_zero]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun y _ => Finset.sum_nonneg fun z _ => hterm y z] at hz
    refine ⟨ℓ y₀, fun y hy => ?_⟩
    have := (Finset.sum_eq_zero_iff_of_nonneg fun z _ => hterm y z).1 (hz y (mem_univ y)) y₀
      (mem_univ y₀)
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 (mul_pos hy hy₀).ne'
    · exact (mul_exp_sub_nonneg hc0 _ _).2.1 h1
  · have hz : ∑ y, ∑ z, π₀ y * π₀ z * ((ℓ y - ℓ z) * (exp (c * ℓ y) - exp (c * ℓ z))) = 0 :=
      Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => by
        rcases (hπ₀0 y).lt_or_eq with hy | hy
        · rcases (hπ₀0 z).lt_or_eq with hz | hz
          · rw [hL y hy, hL z hz, sub_self, zero_mul, mul_zero]
          · rw [← hz, mul_zero, zero_mul]
        · rw [← hy, zero_mul, zero_mul]
    rw [hD] at hz
    have := (mul_eq_zero.1 hz).resolve_left he.ne'
    linarith

/-- **For positive lengths and any real rewards, the best law for the penalty averaged over tokens
tends, as $\beta \to \infty$, to the best law of equal rewards, which is the reference only when the
answers it charges have the same length.** Let finitely many answers $y$ have lengths $\ell(y) > 0$
and real rewards $r(y)$, let $\pi_0 \ge 0$, let reals $\kappa(\beta)$ satisfy
$\sum_y \pi_{\kappa(\beta)}(y) = 1$ for every $\beta > 0$, the tilts taken with the coefficient
$\beta$, and let $\sum_y \pi_0(y) e^{c \ell(y)} = e$. Then, at every answer $y$, the tilt
$\pi_{\kappa(\beta)}(y)$ tends to $\pi_0(y) e^{c \ell(y) - 1}$ as $\beta \to \infty$.

Source: derived here. -/
theorem tendsto_lengthTilt_atTop {ℓ : Y → ℝ} (hℓ : ∀ y, 0 < ℓ y) (r : Y → ℝ) {π₀ : Y → ℝ}
    (hπ₀0 : ∀ y, 0 ≤ π₀ y) {κ : ℝ → ℝ}
    (hκ : ∀ β, 0 < β → ∑ y, lengthTilt β ℓ r π₀ (κ β) y = 1) {c : ℝ}
    (hc : ∑ y, π₀ y * exp (c * ℓ y) = exp 1) (y : Y) :
    Tendsto (fun β => lengthTilt β ℓ r π₀ (κ β) y) atTop (𝓝 (π₀ y * exp (c * ℓ y - 1))) := by
  -- the tilt written with the slope `d β = -κ β / β`
  set d : ℝ → ℝ := fun β => -κ β / β with hd
  set F : ℝ → ℝ → ℝ := fun β a => ∑ y, π₀ y * exp (ℓ y * r y / β + a * ℓ y - 1) with hF
  have hform : ∀ β y, lengthTilt β ℓ r π₀ (κ β) y = π₀ y * exp (ℓ y * r y / β + d β * ℓ y - 1) :=
    fun β y => by unfold lengthTilt; congr 2; simp only [hd]; ring
  have hFd : ∀ β, 0 < β → F β (d β) = 1 := fun β hβ => by
    rw [← hκ β hβ]; exact Finset.sum_congr rfl fun y _ => (hform β y).symm
  have hFmono : ∀ β, Monotone (F β) := fun β a a' haa' =>
    Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (exp_le_exp.2 (by
      have := mul_le_mul_of_nonneg_right haa' (hℓ y).le
      linarith)) (hπ₀0 y)
  set G : ℝ → ℝ := fun a => ∑ y, π₀ y * exp (a * ℓ y - 1) with hG
  have hFG : ∀ a, Tendsto (fun β => F β a) atTop (𝓝 (G a)) := fun a => by
    refine tendsto_finsetSum _ fun y _ => (tendsto_const_nhds (x := π₀ y)).mul ?_
    have h1 : Tendsto (fun β : ℝ => ℓ y * r y / β) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 := (h1.add_const (a * ℓ y)).sub_const 1
    rw [zero_add] at h2
    exact (continuous_exp.tendsto _).comp h2
  have hGeq : ∀ a, G a = (∑ y, π₀ y * exp (a * ℓ y)) / exp 1 := fun a => by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun y _ => by rw [exp_sub]; ring
  have hGc : G c = 1 := by rw [hGeq, hc, div_self (exp_pos 1).ne']
  have hGmono : StrictMono G := fun a a' haa' => by
    rw [hGeq, hGeq]
    refine div_lt_div_of_pos_right ?_ (exp_pos 1)
    obtain ⟨y₀, hy₀⟩ : ∃ y, 0 < π₀ y := by
      by_contra h
      push Not at h
      have h0 : ∀ y, π₀ y = 0 := fun y => le_antisymm (h y) (hπ₀0 y)
      simp only [h0, zero_mul, Finset.sum_const_zero] at hc
      exact (exp_pos 1).ne' hc.symm
    have hexp : ∀ y, exp (a * ℓ y) < exp (a' * ℓ y) := fun y =>
      exp_lt_exp.2 (mul_lt_mul_of_pos_right haa' (hℓ y))
    exact Finset.sum_lt_sum (fun y _ => mul_le_mul_of_nonneg_left (hexp y).le (hπ₀0 y))
      ⟨y₀, mem_univ _, mul_lt_mul_of_pos_left (hexp y₀) hy₀⟩
  have hpos : ∀ᶠ β in atTop, (0 : ℝ) < β := eventually_gt_atTop 0
  -- the slope tends to the root `c`
  have hdc : Tendsto d atTop (𝓝 c) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · have hlt : G a < 1 := hGc ▸ hGmono ha
      filter_upwards [(hFG a).eventually (gt_mem_nhds hlt), hpos] with β hβ hβ0
      by_contra hle
      push Not at hle
      have := hFmono β hle
      rw [hFd β hβ0] at this
      linarith
    · have hgt : 1 < G b := hGc ▸ hGmono hb
      filter_upwards [(hFG b).eventually (lt_mem_nhds hgt), hpos] with β hβ hβ0
      by_contra hle
      push Not at hle
      have := hFmono β hle
      rw [hFd β hβ0] at this
      linarith
  have hlim : Tendsto (fun β => π₀ y * exp (ℓ y * r y / β + d β * ℓ y - 1)) atTop
      (𝓝 (π₀ y * exp (0 + c * ℓ y - 1))) := by
    refine (tendsto_const_nhds (x := π₀ y)).mul ((continuous_exp.tendsto _).comp ?_)
    exact ((tendsto_const_nhds.div_atTop tendsto_id).add (hdc.mul_const (ℓ y))).sub_const 1
  rw [zero_add] at hlim
  exact hlim.congr fun β => (hform β y).symm

/-- **For positive lengths, the best law for the penalty averaged over tokens gives, as
$\beta \to 0$, a probability tending to $0$ to every answer whose reward is below that of an answer
charged by the reference.** Let finitely many answers $y$ have lengths $\ell(y) > 0$ and real
rewards $r(y)$, let $\pi_0 \ge 0$, and let reals $\kappa(\beta)$ satisfy
$\sum_y \pi_{\kappa(\beta)}(y) = 1$ for every $\beta > 0$, the tilts taken with the coefficient
$\beta$. If $\pi_0(z) > 0$ and $r(y) < r(z)$, then $\pi_{\kappa(\beta)}(y) \to 0$ as $\beta \to 0$
from above.

Source: derived here. -/
theorem tendsto_lengthTilt_nhdsGT_zero {ℓ : Y → ℝ} (hℓ : ∀ y, 0 < ℓ y) (r : Y → ℝ)
    {π₀ : Y → ℝ} (hπ₀0 : ∀ y, 0 ≤ π₀ y) {κ : ℝ → ℝ}
    (hκ : ∀ β, 0 < β → ∑ y, lengthTilt β ℓ r π₀ (κ β) y = 1) {y z : Y} (hz : 0 < π₀ z)
    (hyz : r y < r z) :
    Tendsto (fun β => lengthTilt β ℓ r π₀ (κ β) y) (𝓝[>] 0) (𝓝 0) := by
  set C := (1 - log (π₀ z)) / ℓ z with hC
  have hupper : ∀ β, 0 < β → lengthTilt β ℓ r π₀ (κ β) y ≤
      π₀ y * exp (ℓ y * (r y - r z) * β⁻¹ + ℓ y * C - 1) := fun β hβ => by
    -- the normalization bounds the term of `z`, hence `κ β` from below
    have hz1 : lengthTilt β ℓ r π₀ (κ β) z ≤ 1 := by
      rw [← hκ β hβ]
      exact Finset.single_le_sum (f := fun y => lengthTilt β ℓ r π₀ (κ β) y)
        (fun y _ => mul_nonneg (hπ₀0 y) (exp_pos _).le) (mem_univ z)
    have hE : ℓ z * (r z - κ β) / β - 1 ≤ -log (π₀ z) := by
      unfold lengthTilt at hz1
      have h1 : exp (ℓ z * (r z - κ β) / β - 1) ≤ (π₀ z)⁻¹ := by
        calc exp (ℓ z * (r z - κ β) / β - 1)
            = π₀ z * exp (ℓ z * (r z - κ β) / β - 1) / π₀ z := by field_simp
          _ ≤ 1 / π₀ z := div_le_div_of_nonneg_right hz1 hz.le
          _ = (π₀ z)⁻¹ := one_div _
      have := log_le_log (exp_pos _) h1
      rwa [log_exp, log_inv] at this
    have hκz : r z - κ β ≤ β * C := by
      have h1 : ℓ z * (r z - κ β) ≤ β * (1 - log (π₀ z)) := by
        have := (div_le_iff₀ hβ).1 (show ℓ z * (r z - κ β) / β ≤ 1 - log (π₀ z) by linarith)
        linarith
      rw [hC, mul_div_assoc', le_div_iff₀ (hℓ z)]
      linarith
    unfold lengthTilt
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (hπ₀0 y)
    have h2 : ℓ y * (r y - κ β) ≤ ℓ y * (r y - r z + β * C) :=
      mul_le_mul_of_nonneg_left (by linarith) (hℓ y).le
    have h3 : ℓ y * (r y - κ β) / β ≤ ℓ y * (r y - r z + β * C) / β :=
      div_le_div_of_nonneg_right h2 hβ.le
    have h4 : ℓ y * (r y - r z + β * C) / β = ℓ y * (r y - r z) * β⁻¹ + ℓ y * C := by
      field_simp
    linarith
  have hlim : Tendsto (fun β => π₀ y * exp (ℓ y * (r y - r z) * β⁻¹ + ℓ y * C - 1)) (𝓝[>] 0)
      (𝓝 (π₀ y * 0)) := by
    refine (tendsto_const_nhds (x := π₀ y)).mul (tendsto_exp_atBot.comp ?_)
    have hneg : ℓ y * (r y - r z) < 0 := mul_neg_of_pos_of_neg (hℓ y) (by linarith)
    have := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop_of_neg hneg
    exact tendsto_atBot_add_const_right _ (-1) (tendsto_atBot_add_const_right _ (ℓ y * C) this)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards with β
    exact mul_nonneg (hπ₀0 y) (exp_pos _).le
  · filter_upwards [self_mem_nhdsWithin] with β hβ
    exact hupper β hβ

end Cslib.MachineLearning.VerifiableRewards
