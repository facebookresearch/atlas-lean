/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.BradleyTerryPlackettLuce

/-!
# Bradley–Terry preferences are strongly stochastically transitive

Let `X` be a type of prompts, `Y` a type of responses and `r : X × Y → ℝ` a reward, and write
`p(a ≻ b)` for the Bradley–Terry preference `bradleyTerry r x a b` of `a` over `b` at a prompt `x`.

* Odds multiply along chains: `p(a ≻ c) / p(c ≻ a) = (p(a ≻ b) / p(b ≻ a)) (p(b ≻ c) / p(c ≻ b))`,
  each odds being `exp (r (x, a) - r (x, b))`.
* Strong stochastic transitivity: if `p(a ≻ b) ≥ 1/2` and `p(b ≻ c) ≥ 1/2`, then
  `p(a ≻ c) ≥ max (p(a ≻ b), p(b ≻ c))`.
* `p(a ≻ b) ≥ 1/2` holds exactly when `r (x, b) ≤ r (x, a)`, so this relation is a total
  preorder on the responses, the order of `r (x, ·)`.

## Main statements

* `bradleyTerry_strong_stochastic_transitivity`: strong stochastic transitivity, the description
  of the relation `p(a ≻ b) ≥ 1/2` by the reward, and its total preorder.
* `bradleyTerry_odds_mul` (undocumented): the odds of the two outer responses of a chain are the
  product of the odds along the chain.

## Implementation notes

The proofs use `bradleyTerry_eq_sigmoid`, `p(a ≻ b) = σ (r (x, a) - r (x, b))`, and that the
logistic function `σ` is strictly increasing with `σ 0 = 1/2`. The reward difference from `a` to
`c` is the sum of the differences from `a` to `b` and from `b` to `c`; when both are nonnegative,
it is at least each of them. A total preorder is stated as Mathlib's `IsPreorder` together with
`Std.Total`.

## References

* R. A. Bradley and M. E. Terry, 1952 (not read; unverified), as background for the model.
-/

@[expose] public section

namespace Cslib.MachineLearning

open Real

variable {X Y : Type*}

/-! ### Odds -/

-- The odds `p(a ≻ b) / p(b ≻ a)` of a Bradley–Terry preference are `exp (r (x, a) - r (x, b))`.
theorem bradleyTerry_div_bradleyTerry (r : X × Y → ℝ) (x : X) (a b : Y) :
    bradleyTerry r x a b / bradleyTerry r x b a = exp (r (x, a) - r (x, b)) := by
  have ha := exp_pos (r (x, a))
  have hb := exp_pos (r (x, b))
  simp only [bradleyTerry]
  rw [exp_sub, add_comm (exp (r (x, b)))]
  field_simp

-- Odds multiply along chains: `odds(a ≻ c) = odds(a ≻ b) * odds(b ≻ c)`.
theorem bradleyTerry_odds_mul (r : X × Y → ℝ) (x : X) (a b c : Y) :
    bradleyTerry r x a c / bradleyTerry r x c a =
      bradleyTerry r x a b / bradleyTerry r x b a *
        (bradleyTerry r x b c / bradleyTerry r x c b) := by
  rw [bradleyTerry_div_bradleyTerry, bradleyTerry_div_bradleyTerry,
    bradleyTerry_div_bradleyTerry, ← exp_add]
  congr 1
  ring

/-! ### Stochastic transitivity -/

-- `p(a ≻ b) ≥ 1/2` exactly when `r (x, b) ≤ r (x, a)`.
theorem half_le_bradleyTerry_iff (r : X × Y → ℝ) (x : X) (a b : Y) :
    1 / 2 ≤ bradleyTerry r x a b ↔ r (x, b) ≤ r (x, a) := by
  rw [bradleyTerry_eq_sigmoid, one_div, ← sigmoid_zero, sigmoid_le_iff, sub_nonneg]

/-- **Bradley–Terry preferences are strongly stochastically transitive.** Let $X$ be a type of
prompts, $Y$ a type of responses and $r : X \times Y \to \mathbb{R}$ a reward. For a prompt $x$
and responses $a, b$, let

$$p(a \succ b) = \frac{e^{r(x,a)}}{e^{r(x,a)} + e^{r(x,b)}}$$

be the Bradley–Terry preference of $a$ over $b$. Then:

1. (strong stochastic transitivity) for all responses $a, b, c$ with $p(a \succ b) \ge 1/2$ and
   $p(b \succ c) \ge 1/2$, $p(a \succ c) \ge \max\bigl(p(a \succ b), p(b \succ c)\bigr)$;
2. for all responses $a, b$, $p(a \succ b) \ge 1/2$ if and only if $r(x, a) \ge r(x, b)$;
3. the relation on $Y$ that holds between $a$ and $b$ when $p(a \succ b) \ge 1/2$ is a total
   preorder: it is reflexive and transitive, and for all $a, b$ it holds between $a$ and $b$ or
   between $b$ and $a$.

Source: derived here. Background: R. A. Bradley and M. E. Terry, 1952 (not read; unverified). -/
theorem bradleyTerry_strong_stochastic_transitivity (r : X × Y → ℝ) (x : X) :
    (∀ a b c : Y, 1 / 2 ≤ bradleyTerry r x a b → 1 / 2 ≤ bradleyTerry r x b c →
      max (bradleyTerry r x a b) (bradleyTerry r x b c) ≤ bradleyTerry r x a c) ∧
    (∀ a b : Y, 1 / 2 ≤ bradleyTerry r x a b ↔ r (x, b) ≤ r (x, a)) ∧
    IsPreorder Y (fun a b => 1 / 2 ≤ bradleyTerry r x a b) ∧
      Std.Total (fun a b : Y => 1 / 2 ≤ bradleyTerry r x a b) := by
  have h := half_le_bradleyTerry_iff r x
  refine ⟨fun a b c hab hbc => ?_, h,
    { refl := fun a => (h a a).2 le_rfl
      trans := fun a b c hab hbc => (h a c).2 (((h b c).1 hbc).trans ((h a b).1 hab)) },
    ⟨fun a b => (le_total (r (x, b)) (r (x, a))).imp (h a b).2 (h b a).2⟩⟩
  have hab' := (h a b).1 hab
  have hbc' := (h b c).1 hbc
  simp only [bradleyTerry_eq_sigmoid]
  exact max_le (sigmoid_le (by linarith)) (sigmoid_le (by linarith))

end Cslib.MachineLearning
