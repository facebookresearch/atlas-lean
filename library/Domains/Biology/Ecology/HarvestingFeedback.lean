/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Bounded feedback for stochastic resource harvesting

The control-dependent part of the Hamiltonian is a strictly concave quadratic.
Its maximizer is the stationary effort projected to the entire admissible interval,
not the unconstrained stationary effort.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, §2.4, Eqs. (7)–(9)
and Proposition 4 (projection onto the bounded effort interval).
-/

@[expose] public section

namespace Domains.Biology.Ecology.StochasticHarvesting

/-- The positive price, catchability, linear and quadratic effort costs, noise,
discount rate and upper effort bound.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, §2 and Proposition 4. -/
structure Params where
  price : ℝ
  catchability : ℝ
  linearCost : ℝ
  quadraticCost : ℝ
  volatility : ℝ
  discount : ℝ
  cap : ℝ
  price_pos : 0 < price
  catchability_pos : 0 < catchability
  linearCost_pos : 0 < linearCost
  quadraticCost_pos : 0 < quadraticCost
  volatility_pos : 0 < volatility
  discount_pos : 0 < discount
  cap_pos : 0 < cap

/-- The admissible interval of fishing effort.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, Proposition 4. -/
def efforts (p : Params) : Set ℝ := Set.Icc 0 p.cap

/-- The controlled drift: renewable growth less the catch `q e x`.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, §2.4, Eq. (7). -/
noncomputable def drift (p : Params) (f : ℝ → ℝ) (x e : ℝ) : ℝ :=
  f x * x - p.catchability * e * x

/-- Multiplicative environmental diffusion coefficient `σ x`.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, §2.4, Eq. (7). -/
noncomputable def diffusion (p : Params) (x : ℝ) : ℝ := p.volatility * x

/-- The instantaneous profit: catch revenue less the linear and quadratic effort costs.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, §2.4, Eq. (7). -/
noncomputable def profit (p : Params) (x e : ℝ) : ℝ :=
  p.price * p.catchability * e * x - p.linearCost * e - p.quadraticCost * e ^ 2

/-- The net marginal revenue before quadratic effort cost, accounting for the
shadow price `vx` of stock removed by harvesting.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, §2.4, Eq. (8). -/
noncomputable def marginal (p : Params) (x vx : ℝ) : ℝ :=
  p.price * p.catchability * x - p.linearCost - p.catchability * x * vx

/-- The portion of the HJB Hamiltonian that depends on effort.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, §2.4 after Eq. (7). -/
noncomputable def effortHamiltonian (p : Params) (a e : ℝ) : ℝ :=
  a * e - p.quadraticCost * e ^ 2

/-- Projection onto `[0,cap]`, with `cap ≥ 0` for an admissible interval.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, Proposition 4. -/
noncomputable def clampEffort (cap y : ℝ) : ℝ := min cap (max 0 y)

/-- The stationary effort projected onto the bounded admissible interval.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, Proposition 4. -/
noncomputable def projected (p : Params) (a : ℝ) : ℝ :=
  clampEffort p.cap (a / (2 * p.quadraticCost))

/-- The bounded state-feedback effort for stock `x` and value derivative `vx`.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, Proposition 4. -/
noncomputable def feedback (p : Params) (x vx : ℝ) : ℝ := projected p (marginal p x vx)

/-- The bounded Hamiltonian evaluated at the projected effort.

Derived here: maximizing on the compact interval is proved below.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, Proposition 4. -/
noncomputable def maxHamiltonian (p : Params) (a : ℝ) : ℝ :=
  effortHamiltonian p a (projected p a)

/-- The feedback stays inside the admissible interval for every marginal value.

Derived here from the two projection bounds.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, Proposition 4. -/
theorem projected_mem (p : Params) (a : ℝ) : projected p a ∈ efforts p :=
  ⟨le_min p.cap_pos.le (le_max_left _ _), min_le_left _ _⟩

private theorem clamp_variation {cap y e : ℝ} (hc : 0 ≤ cap) (he : e ∈ Set.Icc 0 cap) :
    (y - clampEffort cap y) * (e - clampEffort cap y) ≤ 0 := by
  unfold clampEffort
  by_cases h₀ : y ≤ 0
  · rw [max_eq_left h₀, min_eq_right hc]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₀) (sub_nonneg.mpr he.1)
  · have hy : 0 ≤ y := le_of_lt (lt_of_not_ge h₀)
    rw [max_eq_right hy]
    by_cases hcap : cap ≤ y
    · rw [min_eq_left hcap]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hcap) (sub_nonpos.mpr he.2)
    · rw [min_eq_right (le_of_lt (lt_of_not_ge hcap)), sub_self, zero_mul]

/-- The loss from using an admissible effort instead of the optimum is at least
`c₂` times the squared distance from the optimum. This includes both endpoints.

Derived here by completing the square and using the variational inequality for
the interval projection.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, §2.4 and Proposition 4. -/
theorem quadratic_gap (p : Params) (a e : ℝ) (he : e ∈ efforts p) :
    p.quadraticCost * (e - projected p a) ^ 2 ≤ maxHamiltonian p a - effortHamiltonian p a e := by
  have hc : 0 < 2 * p.quadraticCost := by linarith [p.quadraticCost_pos]
  have h := clamp_variation p.cap_pos.le he (y := a / (2 * p.quadraticCost))
  change (a / (2 * p.quadraticCost) - projected p a) * (e - projected p a) ≤ 0 at h
  have ha : 2 * p.quadraticCost * (a / (2 * p.quadraticCost) - projected p a) =
      a - 2 * p.quadraticCost * projected p a := by
    field_simp [p.quadraticCost_pos.ne']
  have hv := mul_nonpos_of_nonneg_of_nonpos hc.le h
  rw [← mul_assoc, ha] at hv
  have heq : maxHamiltonian p a - effortHamiltonian p a e =
      p.quadraticCost * (e - projected p a) ^ 2 -
        (a - 2 * p.quadraticCost * projected p a) * (e - projected p a) := by
    unfold maxHamiltonian effortHamiltonian
    ring
  rw [heq]
  linarith

/-- The projected effort is the unique maximizer of the bounded Hamiltonian.

Derived here from the quadratic gap, so equality at either threshold is included.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, §2.4 and Proposition 4. -/
theorem bounded_argmax (p : Params) (a : ℝ) :
    IsGreatest (effortHamiltonian p a '' efforts p) (maxHamiltonian p a) ∧
    ∀ e ∈ efforts p, effortHamiltonian p a e = maxHamiltonian p a ↔ e = projected p a := by
  constructor
  · refine ⟨⟨projected p a, projected_mem p a, rfl⟩, ?_⟩
    rintro _ ⟨e, he, rfl⟩
    have h := quadratic_gap p a e he
    have h₀ : 0 ≤ p.quadraticCost * (e - projected p a) ^ 2 :=
      mul_nonneg p.quadraticCost_pos.le (sq_nonneg _)
    linarith
  · intro e he
    constructor
    · intro h
      by_contra hne
      have hp : 0 < p.quadraticCost * (e - projected p a) ^ 2 :=
        mul_pos p.quadraticCost_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
      linarith [quadratic_gap p a e he]
    · rintro rfl
      rfl

/-- A nonpositive net marginal value gives zero effort and zero effort profit.

Derived here by evaluating the constrained maximizer at the lower boundary.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, Eq. (9) and Proposition 4. -/
theorem no_harvest (p : Params) {a : ℝ} (ha : a ≤ 0) :
    projected p a = 0 ∧ maxHamiltonian p a = 0 := by
  have hc : 0 ≤ 2 * p.quadraticCost := by linarith [p.quadraticCost_pos]
  have he : projected p a = 0 := by
    rw [projected, clampEffort, max_eq_left (div_nonpos_of_nonpos_of_nonneg ha hc),
      min_eq_right p.cap_pos.le]
  exact ⟨he, by simp [maxHamiltonian, effortHamiltonian, he]⟩

/-- Inside the thresholds, effort is the stationary point and the Hamiltonian is
`a²/(4c₂)`.

Derived here by substituting the interior effort into the quadratic.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, Eqs. (8), (10)
and Proposition 4. -/
theorem interior_harvest (p : Params) {a : ℝ} (ha : 0 < a)
    (hu : a < 2 * p.quadraticCost * p.cap) :
    projected p a = a / (2 * p.quadraticCost) ∧
    maxHamiltonian p a = a ^ 2 / (4 * p.quadraticCost) := by
  have hc : 0 < 2 * p.quadraticCost := by linarith [p.quadraticCost_pos]
  have he : projected p a = a / (2 * p.quadraticCost) := by
    rw [projected, clampEffort, max_eq_right (div_nonneg ha.le hc.le),
      min_eq_right ((div_lt_iff₀ hc).2 (by simpa [mul_comm] using hu)).le]
  refine ⟨he, ?_⟩
  rw [maxHamiltonian, he, effortHamiltonian]
  field_simp [p.quadraticCost_pos.ne']
  ring

/-- Above the upper threshold the effort is at the cap, including equality.

Derived here by evaluating the constrained maximizer at the upper boundary.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, Proposition 4. -/
theorem saturated_harvest (p : Params) {a : ℝ} (ha : 2 * p.quadraticCost * p.cap ≤ a) :
    projected p a = p.cap ∧ maxHamiltonian p a = p.cap * a - p.quadraticCost * p.cap ^ 2 := by
  have hc : 0 < 2 * p.quadraticCost := by linarith [p.quadraticCost_pos]
  have hcap : p.cap ≤ a / (2 * p.quadraticCost) :=
    (le_div_iff₀ hc).2 (by simpa [mul_comm] using ha)
  have he : projected p a = p.cap :=
    min_eq_left (hcap.trans (le_max_right _ _))
  exact ⟨he, by simp [maxHamiltonian, effortHamiltonian, he, mul_comm]⟩

/-- Effort is positive exactly when marginal revenue exceeds linear cost plus
foregone continuation value, and it saturates exactly at the upper threshold.

Derived here using the positivity of the effort cap and quadratic cost.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, Proposition 4. -/
theorem feedback_thresholds (p : Params) (x vx : ℝ) :
    (0 < feedback p x vx ↔ 0 < marginal p x vx) ∧
    (feedback p x vx = p.cap ↔ 2 * p.quadraticCost * p.cap ≤ marginal p x vx) := by
  have hc : 0 < 2 * p.quadraticCost := by linarith [p.quadraticCost_pos]
  unfold feedback projected clampEffort
  constructor
  · rw [lt_min_iff, lt_max_iff]
    simp [p.cap_pos, div_pos_iff_of_pos_right hc]
  · rw [min_eq_left_iff, le_max_iff, le_div_iff₀ hc]
    simp [not_le_of_gt p.cap_pos, mul_comm]

/-- Higher marginal continuation value (the stock derivative `V_X`) cannot raise
effort at a nonnegative stock level.

Derived here: the marginal value decreases and interval projection is monotone.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, discussion of Eq. (9). -/
theorem feedback_antitone_shadow (p : Params) {x u v : ℝ} (hx : 0 ≤ x) (huv : u ≤ v) :
    feedback p x v ≤ feedback p x u := by
  apply min_le_min le_rfl (max_le_max le_rfl ?_)
  apply div_le_div_of_nonneg_right _ (by linarith [p.quadraticCost_pos])
  unfold marginal
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left huv (mul_nonneg p.catchability_pos.le hx)) _

/-- With negative marginal value the unconstrained quadratic value is strictly
above the constrained Hamiltonian. This is a pointwise gap, not a claim of global
strict inequality between the values of two control problems.

Derived here because the unrestricted stationary effort is negative in that case.

Source: Pramanik and Johora, <https://arxiv.org/abs/2606.08428v1>, Eqs. (8)–(10). -/
theorem negative_effort_gap (p : Params) {a : ℝ} (ha : a < 0) :
    maxHamiltonian p a < a ^ 2 / (4 * p.quadraticCost) := by
  rw [(no_harvest p ha.le).2]
  exact div_pos (sq_pos_of_ne_zero ha.ne) (mul_pos (by norm_num) p.quadraticCost_pos)

end Domains.Biology.Ecology.StochasticHarvesting
