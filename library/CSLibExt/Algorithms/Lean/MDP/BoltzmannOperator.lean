/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.LogSumExp

/-!
# The Boltzmann softmax operator is not a non-expansion

For an inverse temperature `β` and a vector `x : ι → ℝ` over a finite index type (for instance
the action values in one state), the Boltzmann softmax operator is the softmax-weighted mean
`boltzmannOperator β x = ∑ i, x i * softmax (β • x) i`, that is
`∑ i, x i * exp (β * x i) / ∑ j, exp (β * x j)` when `ι` is nonempty (on an empty type it is the
empty sum `0`). It is used in place of the maximum in
value-based backups. The maximum and the mean are `1`-Lipschitz for the maximum distance on
`ι → ℝ`; the Boltzmann operator is not, for any `β ≠ 0` once there are two coordinates:

* `boltzmannOperator_single`: on the vector `Pi.single i a`, the operator equals
  `a * exp (β * a) / (exp (β * a) + (n - 1))`, where `n` is the number of coordinates;
* `dist_lt_dist_boltzmannOperator_single`: for `β > 0`, `n ≥ 2`, `a < b` and
  `n - 1 ≤ exp (β * a) * (β * a - 1)` (for instance `a = n / β`), the vectors `Pi.single i a`
  and `Pi.single i b`, at distance `b - a`, have images more than `b - a` apart;
* `not_lipschitzWith_one_boltzmannOperator`: for `β ≠ 0` and `n ≥ 2`, the operator is not
  `1`-Lipschitz. Negative `β` reduces to positive `β` through `boltzmannOperator_neg`.

## Implementation notes

With `m = n - 1`, `u = β * a` and `v = β * b`, the operator on `Pi.single i a` minus `a` is
`-m a / (exp u + m)`, so the claim is `(v - u) m < u exp v - v exp u`. It follows from
`exp (v - u) > 1 + (v - u)` and `exp u * (u - 1) ≥ m`. The condition on `a` is sufficient, not
necessary: it is not the exact condition for the derivative along the first coordinate to
exceed `1`, which is not formalized.

## References

* K. Asadi and M. L. Littman, *An Alternative Softmax Operator for Reinforcement Learning*,
  ICML 2017 (not read; unverified), as background.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision

open Real

variable {ι : Type*} [Fintype ι]

/-- **Boltzmann softmax operator.** For an inverse temperature $\beta \in \mathbb{R}$ and a
vector $x \in \mathbb{R}^\iota$ over a nonempty finite index set $\iota$, for instance the action
values in one state, the operator is the mean of the entries of $x$ weighted by the softmax of
$\beta x$:
$$\mathrm{boltz}_\beta(x) = \frac{\sum_i x_i e^{\beta x_i}}{\sum_j e^{\beta x_j}}.$$
At $\beta = 0$ it is the mean of the entries. The definition also accepts an empty index set, on
which the operator is the empty sum, $0$.

Source: introduced here. Background: K. Asadi and M. L. Littman, *An Alternative Softmax
Operator for Reinforcement Learning*, ICML 2017 (not read; unverified). -/
noncomputable def boltzmannOperator (β : ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, x i * softmax (β • x) i

-- Negating the vector and the inverse temperature negates the operator.
theorem boltzmannOperator_neg (β : ℝ) (x : ι → ℝ) :
    boltzmannOperator β (-x) = -boltzmannOperator (-β) x := by
  simp only [boltzmannOperator, smul_neg, ← neg_smul, Pi.neg_apply, neg_mul,
    Finset.sum_neg_distrib]

variable [DecidableEq ι]

-- The partition function of `β • Pi.single i a`: one term `exp (β * a)` and `n - 1` terms `1`.
private theorem sum_exp_smul_single (β a : ℝ) (i : ι) :
    ∑ j, exp ((β • (Pi.single i a : ι → ℝ)) j) = exp (β * a) + ((Fintype.card ι : ℝ) - 1) := by
  have h : ∑ j, (exp ((β • (Pi.single i a : ι → ℝ)) j) - 1) = exp (β * a) - 1 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  rw [Finset.sum_sub_distrib] at h
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  linarith

-- The operator on a vector with one possibly nonzero entry `a`: `a e^{βa} / (e^{βa} + n - 1)`.
theorem boltzmannOperator_single (β a : ℝ) (i : ι) :
    boltzmannOperator β (Pi.single i a) =
      a * exp (β * a) / (exp (β * a) + ((Fintype.card ι : ℝ) - 1)) := by
  unfold boltzmannOperator softmax
  rw [sum_exp_smul_single, Finset.sum_eq_single i]
  · simp [mul_div_assoc]
  · intro j _ hj
    simp [hj]
  · simp

/-- **The Boltzmann softmax operator is not a non-expansion.** Let $\iota$ be a finite set with
$n \ge 2$ elements, let $i \in \iota$ and let $e_i \in \mathbb{R}^\iota$ be the vector with
entry $1$ at $i$ and $0$ elsewhere. Let $\beta > 0$ and
$\mathrm{boltz}_\beta(x) = \sum_j x_j e^{\beta x_j} / \sum_k e^{\beta x_k}$. If $a < b$ are
real numbers with $n - 1 \le e^{\beta a} (\beta a - 1)$, for instance $a = n / \beta$, then
$$\left|\mathrm{boltz}_\beta(a e_i) - \mathrm{boltz}_\beta(b e_i)\right|
  > b - a = \|a e_i - b e_i\|_\infty,$$
where $\|y\|_\infty = \max_j |y_j|$. In particular, for every $\beta > 0$ the operator is not
$1$-Lipschitz for the maximum norm.

Source: derived here. Background: K. Asadi and M. L. Littman, *An Alternative Softmax Operator
for Reinforcement Learning*, ICML 2017 (not read; unverified). -/
theorem dist_lt_dist_boltzmannOperator_single {β a b : ℝ} (hβ : 0 < β)
    (hι : 2 ≤ Fintype.card ι) (i : ι) (hab : a < b)
    (ha : (Fintype.card ι : ℝ) - 1 ≤ exp (β * a) * (β * a - 1)) :
    dist (Pi.single i a : ι → ℝ) (Pi.single i b) <
      dist (boltzmannOperator β (Pi.single i a)) (boltzmannOperator β (Pi.single i b)) := by
  set m : ℝ := (Fintype.card ι : ℝ) - 1
  have hm1 : 1 ≤ m := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hι
    linarith
  have hdist : dist (Pi.single i a : ι → ℝ) (Pi.single i b) = b - a := by
    rw [dist_eq_norm, ← Pi.single_sub, Pi.norm_single, Real.norm_eq_abs,
      abs_of_neg (by linarith)]
    ring
  rw [boltzmannOperator_single, boltzmannOperator_single, hdist, Real.dist_eq, abs_sub_comm]
  -- The key inequality in the scaled variables `u = β a < v = β b`.
  have huv : β * a < β * b := mul_lt_mul_of_pos_left hab hβ
  have hu1 : 1 < β * a := by
    by_contra h
    have : exp (β * a) * (β * a - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith [not_lt.mp h])
    linarith
  have hexp : exp (β * b) = exp (β * a) * exp (β * b - β * a) := by
    rw [← exp_add]
    ring_nf
  have hlt : β * b - β * a + 1 < exp (β * b - β * a) := add_one_lt_exp (by linarith)
  have h1 : (β * b - β * a) * (β * a - 1) < β * a * exp (β * b - β * a) - β * b := by
    nlinarith
  have h2 : exp (β * a) * ((β * b - β * a) * (β * a - 1)) <
      exp (β * a) * (β * a * exp (β * b - β * a) - β * b) :=
    mul_lt_mul_of_pos_left h1 (exp_pos _)
  have h3 : (β * b - β * a) * m ≤ exp (β * a) * ((β * b - β * a) * (β * a - 1)) := by
    have hba : 0 ≤ β * b - β * a := by linarith
    nlinarith [mul_le_mul_of_nonneg_left ha hba]
  have key : β * ((b - a) * m) < β * (a * exp (β * b) - b * exp (β * a)) := by
    rw [hexp]
    nlinarith
  have key' : (b - a) * m < a * exp (β * b) - b * exp (β * a) :=
    lt_of_mul_lt_mul_left key hβ.le
  -- Back to the operator values.
  have hA : 0 < exp (β * a) + m := by linarith [exp_pos (β * a)]
  have hB : 0 < exp (β * b) + m := by linarith [exp_pos (β * b)]
  refine lt_of_lt_of_le ?_ (le_abs_self _)
  rw [div_sub_div _ _ hB.ne' hA.ne', lt_div_iff₀ (mul_pos hB hA)]
  have hpos : 0 < m * (a * exp (β * b) - b * exp (β * a) - (b - a) * m) :=
    mul_pos (by linarith) (by linarith)
  nlinarith [hpos]

-- For `β ≠ 0` and at least two coordinates, the operator is not `1`-Lipschitz for the maximum
-- distance: `β > 0` takes `a = n / β` and `b = a + 1` in
-- `dist_lt_dist_boltzmannOperator_single`, and `β < 0` reduces to `-β` by
-- `boltzmannOperator_neg`.
omit [DecidableEq ι] in
theorem not_lipschitzWith_one_boltzmannOperator {β : ℝ} (hβ : β ≠ 0)
    (hι : 2 ≤ Fintype.card ι) : ¬ LipschitzWith 1 (boltzmannOperator (ι := ι) β) := by
  classical
  intro hL
  obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  -- The positive case, for any inverse temperature `c > 0`.
  have hpos : ∀ c : ℝ, 0 < c → ∃ a : ℝ,
      dist (Pi.single i a : ι → ℝ) (Pi.single i (a + 1)) <
        dist (boltzmannOperator c (Pi.single i a)) (boltzmannOperator c (Pi.single i (a + 1))) := by
    intro c hc
    refine ⟨(Fintype.card ι : ℝ) / c,
      dist_lt_dist_boltzmannOperator_single hc hι i (lt_add_one _) ?_⟩
    rw [mul_div_cancel₀ _ hc.ne']
    have hn : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast (by omega : 1 ≤ Fintype.card ι)
    have he : 1 ≤ exp (Fintype.card ι : ℝ) := one_le_exp (by linarith)
    nlinarith
  rcases lt_or_gt_of_ne hβ with hneg | hβpos
  · obtain ⟨a, ha⟩ := hpos (-β) (neg_pos.mpr hneg)
    have h := hL.dist_le_mul (-(Pi.single i a : ι → ℝ)) (-(Pi.single i (a + 1)))
    rw [boltzmannOperator_neg, boltzmannOperator_neg, dist_neg_neg, dist_neg_neg] at h
    simp only [NNReal.coe_one, one_mul] at h
    linarith
  · obtain ⟨a, ha⟩ := hpos β hβpos
    have h := hL.dist_le_mul (Pi.single i a : ι → ℝ) (Pi.single i (a + 1))
    simp only [NNReal.coe_one, one_mul] at h
    linarith

end Cslib.Algorithms.Lean.MarkovDecision
