/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.BradleyTerryPlackettLuce
public import CSLibExt.MachineLearning.RewardEquivalence

/-!
# Equivalent rewards induce the same preferences

Two rewards are equivalent when they differ by a function of the prompt,
$r'(x, y) = r(x, y) + f(x)$. Can preference data tell them apart?

No. Every factor of a Plackett–Luce probability gains the same factor $e^{f(x)}$ in its numerator
and in its denominator, so equivalent rewards give the same probability to every ranking of every
list of $K \ge 0$ responses at every prompt, and the same Bradley–Terry preference between any two
responses.

* `plackettLuce_eq_of_rewardSetoid`: if $r'(x, y) = r(x, y) + f(x)$ for all $x$ and $y$, the
  Plackett–Luce probabilities of all rankings and the Bradley–Terry preferences of $r'$ and $r$
  agree.

## References

R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference
Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023.
-/

@[expose] public section

open Real Finset

namespace Cslib.MachineLearning

variable {X Y : Type*}

-- At one prompt, rewards whose values at the listed responses differ by one constant give the
-- same Plackett–Luce probabilities.
private theorem plackettLuce_eq_of_forall_eq_add {r r' : X × Y → ℝ} (x : X) {K : ℕ}
    (y : Fin K → Y) (c : ℝ) (h : ∀ k, r' (x, y k) = r (x, y k) + c) (τ : Equiv.Perm (Fin K)) :
    plackettLuce r' x y τ = plackettLuce r x y τ := by
  unfold plackettLuce
  refine prod_congr rfl fun k _ => ?_
  simp only [h, exp_add, ← sum_mul]
  exact mul_div_mul_right _ _ (exp_pos c).ne'

-- At one prompt, rewards whose values at two responses differ by one constant give the same
-- Bradley–Terry preference.
private theorem bradleyTerry_eq_of_eq_add {r r' : X × Y → ℝ} (x : X) (y₁ y₂ : Y) (c : ℝ)
    (h₁ : r' (x, y₁) = r (x, y₁) + c) (h₂ : r' (x, y₂) = r (x, y₂) + c) :
    bradleyTerry r' x y₁ y₂ = bradleyTerry r x y₁ y₂ := by
  rw [bradleyTerry_eq_sigmoid, bradleyTerry_eq_sigmoid, h₁, h₂, add_sub_add_right_eq_sub]

/-- **Two rewards that differ by a function of the prompt give the same Plackett–Luce probabilities,
for every number of responses, and the same Bradley–Terry preferences.** Let $X$ be a type of
prompts, $Y$ a type of responses and $r, r' : X \times Y \to \mathbb{R}$ two rewards with
$r'(x, y) = r(x, y) + f(x)$ for some $f : X \to \mathbb{R}$ and all $x$ and $y$. For a reward $s$, a
prompt $x$, responses $y_0, \dots, y_{K-1}$, not necessarily distinct, and a ranking given by a
permutation $\tau$ of $\{0, \dots, K-1\}$, with $y_{\tau(0)}$ ranked first, write

$$p_s(\tau \mid y, x) =
  \prod_{k=0}^{K-1} \frac{e^{s(x, y_{\tau(k)})}}{\sum_{j=k}^{K-1} e^{s(x, y_{\tau(j)})}}$$

for the Plackett–Luce probability and
$q_s(y_1 \succ y_2 \mid x) = e^{s(x, y_1)}/(e^{s(x, y_1)} + e^{s(x, y_2)})$ for the Bradley–Terry
preference. Then

1. $p_{r'}(\tau \mid y, x) = p_r(\tau \mid y, x)$ for every prompt $x$, every $K \ge 0$, all
   responses $y_0, \dots, y_{K-1}$ and every ranking $\tau$;
2. $q_{r'}(y_1 \succ y_2 \mid x) = q_r(y_1 \succ y_2 \mid x)$ for every prompt $x$ and all responses
   $y_1, y_2$.

For $K = 0$ and $K = 1$ both sides of item 1 are $1$.

Source: R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference
Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023, for every number
$K \ge 1$ of responses and the Bradley–Terry case; the argument, in which the common factor cancels,
is in substance theirs. Derived here: the case $K = 0$ of no response. -/
theorem plackettLuce_eq_of_rewardSetoid {r r' : X × Y → ℝ} (h : rewardSetoid X Y r' r) :
    (∀ (x : X) {K : ℕ} (y : Fin K → Y) (τ : Equiv.Perm (Fin K)),
      plackettLuce r' x y τ = plackettLuce r x y τ) ∧
    ∀ (x : X) (y₁ y₂ : Y), bradleyTerry r' x y₁ y₂ = bradleyTerry r x y₁ y₂ := by
  obtain ⟨f, hf⟩ := rewardSetoid_iff_exists_eq_add.1 h
  exact ⟨fun x _ y τ => plackettLuce_eq_of_forall_eq_add x y (f x) (fun k => hf x (y k)) τ,
    fun x y₁ y₂ => bradleyTerry_eq_of_eq_add x y₁ y₂ (f x) (hf x y₁) (hf x y₂)⟩

end Cslib.MachineLearning
