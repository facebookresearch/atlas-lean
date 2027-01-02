/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import MathlibExt.Probability.HeldWalkExitPotentials
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Changing holding times of a walk

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and the transition matrix, pp. 35–36. Vadhan inserts self-loops to
regularize graph walks and describes row evolution. The state-specific stationary-mass
correspondence and flow formulas are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.ClockChangedStationaryLaws
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **State-dependent holding.** At the current state, use the original transition with its
clock probability; otherwise wait at that state. Interpreting the clocks as probabilities requires
values in the unit interval. Both the old and the added transitions can contain self-loops.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and the transition matrix, pp. 35–36. Vadhan allows self-loops in graph
walks. The state-dependent kernel is `HeldWalkExitPotentials.held`. -/
noncomputable abbrev hold (P : I → I → ℝ) (a : I → ℝ) : I → I → ℝ :=
  HeldWalkExitPotentials.held (Matrix.of P) a

theorem hold_apply (P : I → I → ℝ) (a : I → ℝ) (i j : I) :
    hold P a i j = a i * P i j + if i = j then 1-a i else 0 := by
  simp only [hold, HeldWalkExitPotentials.held, Matrix.add_apply, Matrix.sub_apply,
    Matrix.one_apply, Matrix.diagonal_apply, Matrix.diagonal_mul, Matrix.of_apply]
  split_ifs <;> ring

/-- **Fixed row mass.** A mass table is stationary when one transition reproduces it. This
predicate only imposes the balance equations; nonnegativity and unit mass are stated where
needed to interpret the table as a probability law.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and the transition matrix, pp. 35–36. The source evolves distributions by
row-matrix multiplication. This homogeneous fixed-vector predicate is local. -/
def Fixed (P : I → I → ℝ) (p : I → ℝ) := ∀ j, (∑ i, p i * P i j) = p j

/-- **Clock correspondence for every stationary mass.** On a finite state space, a mass is
fixed by the holding kernel exactly when its clock-weighted mass is fixed by the original
kernel. This algebraic equivalence even permits zero clock rates; dividing by the clock
would require strict positivity instead.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and the transition matrix, pp. 35–36. The stationarity equivalence for
state-specific holding is derived here from the row convention. -/
theorem correspondence (P : I → I → ℝ) (a q : I → ℝ) :
    Fixed (hold P a) q ↔ Fixed P (fun i ↦ q i * a i) := by
  have e j : (∑ i, q i * hold P a i j) = (∑ i, q i*a i*P i j) + q j*(1-a j) := by
    simp_rw [hold_apply,mul_add,← mul_assoc,mul_ite,mul_zero]; rw [sum_add_distrib]; simp
  constructor <;> intro h j
  · have v := h j; rw [e] at v; linarith
  · rw [e]; have v := h j; dsimp only at v; linarith

/-- **Stationary occupation and directed traffic.** For a finite stochastic chain with a
stationary probability vector $p$ and clocks $a$ in $(0,1]$, put $Z = \sum_i p_i/a_i$. The
inverse-clock occupation $q_i = (p_i/a_i)/Z$ is a stationary probability law of the modified
chain. Every off-diagonal stationary flow is divided by the
same normalizing constant; the total rate of attempting the original transition is its
reciprocal. No reversibility or uniqueness of stationarity is assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and the transition matrix, pp. 35–36. Vadhan describes adding self-loops
in a graph argument. The normalized law, off-diagonal flows and attempted-step rate are proved
here. -/
theorem traffic (P : I → I → ℝ) (hp : ∀ i j, 0 ≤ P i j) (hs : ∀ i, ∑ j, P i j = 1)
    (p a : I → ℝ) (h0 : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (hf : Fixed P p)
    (ha : ∀ i, 0 < a i ∧ a i ≤ 1) :
    let Z := ∑ i, p i/a i; let q := fun i ↦ (p i / a i) / Z
    (∀ i j, 0 ≤ hold P a i j) ∧ (∀ i, ∑ j, hold P a i j = 1) ∧
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i) = 1 ∧ Fixed (hold P a) q ∧
      (∀ i j, i ≠ j → q i * hold P a i j = p i * P i j / Z) ∧ (∑ i, q i*a i) = 1/Z := by
  intro Z q
  have pos : 0 < Z := by
    have b : (∑ i, p i) ≤ Z := sum_le_sum fun i _ ↦ (le_div_iff₀ (ha i).1).mpr
      (mul_le_of_le_one_right (h0 i) (ha i).2)
    linarith
  have qa i : q i*a i = p i/Z := by
    dsimp only [q]; field_simp [(ha i).1.ne']
  refine ⟨fun i j ↦ by
    rw [hold_apply]
    exact add_nonneg (mul_nonneg (ha i).1.le (hp ..)) (by split_ifs <;> grind [ha i]),
    ?_,fun i ↦ div_nonneg (div_nonneg (h0 i) (ha i).1.le) pos.le,?_,?_,?_,?_⟩
  · intro i; simp_rw [hold_apply]; rw [sum_add_distrib,← mul_sum,hs]; simp
  · dsimp only [q]; rw [← sum_div]; exact div_self pos.ne'
  · apply (correspondence ..).mpr; intro j; simp_rw [qa,div_mul_eq_mul_div,← sum_div,hf j]
  · intro i j ne; simp only [hold_apply,ite_eq_right ne,add_zero,← mul_assoc,qa,div_mul_eq_mul_div]
  · simp_rw [qa]; rw [← sum_div,h1]

end MathlibExt.Probability.ClockChangedStationaryLaws
