/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.VerifiableRewards.LeaveOneOutBaseline

/-!
# The variance of a policy gradient estimated from rare successes

A policy `π` on a finite set `Y` of answers is right with probability `p`, `0 < p < 1`: the reward
`r` is `1` on the right answers and `0` on the wrong ones. With a score `s : Y → E` of mean `0`
(for instance the gradient of the log-probability), the gradient of `p` is `G = E[r s]`, and it is
estimated by `U = (r - b) s` for a baseline `b`. Expectations are finite sums weighted by
`π.weights`, and over `N ≥ 1` independent answers by `∏_i π.weights (y_i)`.

* `variance_rare_success`: `E U = G` for every `b`, and
  `E ‖U - G‖² = ‖G‖² (1 - p - b)² / (p (1 - p))` plus the variance of `U` inside the right answers
  and inside the wrong ones. So, without a baseline, the variance is at least `(1 - p)/p` times
  `‖G‖²`; with the baseline `b = p` the factor is `(1 - 2p)²/(p(1 - p))`; for `G ≠ 0` the lower
  bound vanishes only at `b = 1 - p`.
* `variance_mean_rare_success`: the mean of `N` independent terms has `1/N` times this variance; for
  `G ≠ 0` and `ε > 0`, a mean squared error of at most `ε² ‖G‖²` without a baseline needs
  `N ≥ (1 - p)/(p ε²)`; and with probability `(1 - p)^N` no answer is right, so the estimate without
  a baseline is `0`, which happens with probability more than `δ > 0` as long as
  `N log(1/(1 - p)) < log(1/δ)`.

## Implementation notes

* **Two cells.** The right answers have mass `p` and the wrong ones `1 - p`. Since `E s = 0`,
  the means of `U` over the two cells are `c₁ = (1 - b) G/p` and `c₀ = b G/(1 - p)`. Writing
  `U - G = (U - c) + (c - G)` with `c` the mean of the cell, the cross term vanishes cell by cell,
  and `p ‖c₁ - G‖² + (1 - p) ‖c₀ - G‖² = ‖G‖² (1 - p - b)² / (p (1 - p))`. This is the
  within-plus-between decomposition of `FiniteConditioning`, here for vectors.
* **Averages.** The variance of a mean of `N` independent draws is the variance of one draw divided
  by `N`: the expectation of a function of one draw is `sum_prod_smul_apply` of
  `LeaveOneOutBaseline`, and the expected inner product of the centred values of two different draws
  is `0`.
* **No success.** The indicator that no answer is right is `∏_i (1 - r(y_i))`, whose mean is
  `(1 - p)^N`.

## References

* [Y. Song, L. Chen, F. Tajwar, R. Munos, D. Pathak, J. A. Bagnell, A. Singh and A. Zanette,
  *Expanding the Capabilities of Reinforcement Learning via Text Feedback*, arXiv:2602.02482v2, 2026
  (read: Appendix D)][song2026text]
-/

@[expose] public section

open Finset Convexity InnerProductSpace

namespace Cslib.MachineLearning.VerifiableRewards.RareSuccessGradient

variable {Y E : Type*} [Fintype Y] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open LeaveOneOutBaseline

/-! ### Expectations over independent draws -/

section Tuples

variable {T : Type*} [Fintype T]

-- If a function of the draws depends on the draw `i` only through a factor of mean `0`, its
-- expectation is `0`.
private theorem sum_prod_mul_eq_zero (π : T → ℝ) {n : ℕ} (i : Fin n) (G : T → (Fin n → T) → ℝ)
    (hG : ∀ z, ∑ u, π u * G u z = 0)
    (hind : ∀ u y z, (∀ k, k ≠ i → y k = z k) → G u y = G u z) :
    ∑ y : Fin n → T, (∏ k, π (y k)) * G (y i) y = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  rw [← (Fin.insertNthEquiv (fun _ ↦ T) i).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.insertNthEquiv_apply, Fin.insertNth_apply_same]
  have hprod : ∀ (u : T) (y : Fin m → T),
      ∏ k, π (Fin.insertNth (α := fun _ ↦ T) i u y k) = π u * ∏ k, π (y k) :=
    fun u y ↦ by rw [Fin.prod_univ_succAbove _ i]; simp
  simp only [hprod]
  rcases isEmpty_or_nonempty T with hT | ⟨⟨w⟩⟩
  · simp
  have hrw : ∀ (u : T) (y : Fin m → T), G u (Fin.insertNth (α := fun _ ↦ T) i u y) =
      G u (Fin.insertNth (α := fun _ ↦ T) i w y) :=
    fun u y ↦ hind u _ _ fun k hk ↦ by
      obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hk
      simp
  simp only [hrw]
  rw [sum_comm]
  refine sum_eq_zero fun y _ ↦ ?_
  have := hG (Fin.insertNth (α := fun _ ↦ T) i w y)
  calc ∑ u, π u * (∏ k, π (y k)) * G u (Fin.insertNth (α := fun _ ↦ T) i w y)
      = (∏ k, π (y k)) * ∑ u, π u * G u (Fin.insertNth (α := fun _ ↦ T) i w y) := by
        rw [mul_sum]
        exact sum_congr rfl fun u _ ↦ by ring
    _ = 0 := by rw [this, mul_zero]

-- For two different draws `j ≠ l`, the expectation of `⟪F(y_j), G(y_l)⟫` is the inner product of
-- the expectations.
private theorem sum_prod_mul_inner (π : T → ℝ) (hπ : ∑ z, π z = 1) {n : ℕ} (F G : T → E)
    {j l : Fin n} (hjl : j ≠ l) :
    ∑ y : Fin n → T, (∏ k, π (y k)) * ⟪F (y j), G (y l)⟫_ℝ =
      ⟪∑ z, π z • F z, ∑ z, π z • G z⟫_ℝ := by
  set m := ∑ z, π z • F z
  have h0 : ∑ y : Fin n → T, (∏ k, π (y k)) * ⟪F (y j) - m, G (y l)⟫_ℝ = 0 := by
    refine sum_prod_mul_eq_zero π j (fun u y ↦ ⟪F u - m, G (y l)⟫_ℝ) (fun z ↦ ?_)
      (fun u y z h ↦ by simp only [h l (Ne.symm hjl)])
    simp only [← real_inner_smul_left, ← sum_inner, smul_sub, sum_sub_distrib, ← sum_smul, hπ,
      one_smul, m, sub_self, inner_zero_left]
  have h1 : ∑ y : Fin n → T, (∏ k, π (y k)) * ⟪m, G (y l)⟫_ℝ = ⟪m, ∑ z, π z • G z⟫_ℝ := by
    simp only [← real_inner_smul_right, ← inner_sum]
    rw [sum_prod_smul_apply π hπ G l]
  rw [← h1, ← sub_eq_zero, ← sum_sub_distrib, ← h0]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [inner_sub_left]
  ring

-- For draws with mean-zero values `D`, `E ‖∑_j D(y_j)‖² = n E ‖D‖²`.
private theorem sum_prod_mul_norm_sq_sum (π : T → ℝ) (hπ : ∑ z, π z = 1) {n : ℕ} (D : T → E)
    (hD : ∑ u, π u • D u = 0) :
    ∑ y : Fin n → T, (∏ k, π (y k)) * ‖∑ j, D (y j)‖ ^ 2 = n * ∑ u, π u * ‖D u‖ ^ 2 := by
  have hexp : ∀ y : Fin n → T, ‖∑ j, D (y j)‖ ^ 2 = ∑ j, ∑ k, ⟪D (y j), D (y k)⟫_ℝ := fun y ↦ by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact sum_congr rfl fun j _ ↦ by rw [inner_sum]
  simp only [hexp, mul_sum]
  rw [sum_comm]
  have hdiag : ∀ j : Fin n, ∑ y : Fin n → T, ∑ k, (∏ i, π (y i)) * ⟪D (y j), D (y k)⟫_ℝ =
      ∑ u, π u * ‖D u‖ ^ 2 := by
    intro j
    rw [sum_comm, ← add_sum_erase _ _ (mem_univ j)]
    have hj : ∑ y : Fin n → T, (∏ i, π (y i)) * ⟪D (y j), D (y j)⟫_ℝ = ∑ u, π u * ‖D u‖ ^ 2 := by
      have := sum_prod_smul_apply π hπ (fun u ↦ ‖D u‖ ^ 2) j
      simp only [smul_eq_mul] at this
      simp only [real_inner_self_eq_norm_sq]
      exact this
    have hoff : ∑ k ∈ univ.erase j, ∑ y : Fin n → T, (∏ i, π (y i)) * ⟪D (y j), D (y k)⟫_ℝ = 0 :=
      sum_eq_zero fun k hk ↦ by
        rw [sum_prod_mul_inner π hπ D D (Ne.symm (ne_of_mem_erase hk)), hD, inner_zero_left]
    rw [hj, hoff, add_zero]
  rw [sum_congr rfl fun j _ ↦ hdiag j, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_sum]

-- The variance of the mean of `n` independent draws is the variance of one draw divided by `n`.
private theorem sum_prod_mul_norm_sq_average (π : T → ℝ) (hπ : ∑ z, π z = 1) {n : ℕ}
    (hn : 1 ≤ n) (F : T → E) :
    ∑ y : Fin n → T, (∏ k, π (y k)) * ‖(1 / (n : ℝ)) • ∑ j, F (y j) - ∑ z, π z • F z‖ ^ 2 =
      (∑ u, π u * ‖F u - ∑ z, π z • F z‖ ^ 2) / n := by
  set m := ∑ z, π z • F z
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hD : ∑ u, π u • (F u - m) = 0 := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, hπ, one_smul, m, sub_self]
  have hrw : ∀ y : Fin n → T, (1 / (n : ℝ)) • ∑ j, F (y j) - m =
      (1 / (n : ℝ)) • ∑ j, (F (y j) - m) := fun y ↦ by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, smul_sub,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div, inv_mul_cancel₀ hn0, one_smul]
  have hnorm : ∀ y : Fin n → T, ‖(1 / (n : ℝ)) • ∑ j, (F (y j) - m)‖ ^ 2 =
      (1 / (n : ℝ)) ^ 2 * ‖∑ j, (F (y j) - m)‖ ^ 2 := fun y ↦ by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  simp only [hrw, hnorm]
  have h := sum_prod_mul_norm_sq_sum π hπ (n := n) (fun u ↦ F u - m) hD
  calc ∑ y : Fin n → T, (∏ k, π (y k)) * ((1 / (n : ℝ)) ^ 2 * ‖∑ j, (F (y j) - m)‖ ^ 2)
      = (1 / (n : ℝ)) ^ 2 * ∑ y : Fin n → T, (∏ k, π (y k)) * ‖∑ j, (F (y j) - m)‖ ^ 2 := by
        rw [mul_sum]
        exact sum_congr rfl fun y _ ↦ by ring
    _ = _ := by
        rw [h]
        field_simp

end Tuples

-- The mean of the estimate, and the variance as the bound plus the variance inside the two
-- cells.
private theorem variance_aux (π : StdSimplex ℝ Y) (r : Y → ℝ) (hr : ∀ y, r y = 0 ∨ r y = 1)
    {p : ℝ} (hp : ∑ y, π.weights y * r y = p) (hp0 : 0 < p) (hp1 : p < 1) (s : Y → E)
    (hs : ∑ y, π.weights y • s y = 0) {G : E} (hG : ∑ y, π.weights y • (r y • s y) = G)
    (b : ℝ) :
    ∑ y, π.weights y • ((r y - b) • s y) = G ∧
    ∑ y, π.weights y * ‖(r y - b) • s y - G‖ ^ 2 =
      ‖G‖ ^ 2 * (1 - p - b) ^ 2 / (p * (1 - p)) +
        ∑ y, π.weights y * ‖(r y - b) • s y -
          (if r y = 1 then ((1 - b) / p) • G else (b / (1 - p)) • G)‖ ^ 2 := by
  set w := π.weights with hwdef
  have hw0 : ∀ y, 0 ≤ w y := fun y ↦ π.weights_nonneg y
  have hw1 : ∑ y, w y = 1 := StdSimplex.total_of_fintype π
  have hq0 : 0 < 1 - p := by linarith
  set c₁ : E := ((1 - b) / p) • G
  set c₀ : E := (b / (1 - p)) • G
  set c : Y → E := fun y ↦ if r y = 1 then c₁ else c₀ with hcdef
  set U : Y → E := fun y ↦ (r y - b) • s y with hUdef
  -- the mean
  have hmean : ∑ y, w y • U y = G := by
    simp only [U, sub_smul, smul_sub, sum_sub_distrib, hG, smul_comm _ b, ← smul_sum, hs,
      smul_zero, sub_zero]
  -- the mean of `1 - r`
  have hq : ∑ y, w y * (1 - r y) = 1 - p := by
    simp only [mul_sub, mul_one, sum_sub_distrib, hw1, hp]
  -- the two cells have mean `0` after centring
  have hS₁ : ∑ y, w y • (r y • (U y - c y)) = 0 := by
    have e : ∀ y, r y • (U y - c y) = (1 - b) • (r y • s y) - r y • c₁ := fun y ↦ by
      rcases hr y with h | h <;> simp [U, c, h, sub_smul]
    have h1 : ∑ y, w y • ((1 - b) • (r y • s y)) = (1 - b) • G := by
      rw [← hG, smul_sum]
      exact sum_congr rfl fun y _ ↦ smul_comm _ _ _
    have h2 : ∑ y, w y • (r y • c₁) = p • c₁ := by
      rw [← hp, sum_smul]
      exact sum_congr rfl fun y _ ↦ smul_smul _ _ _
    rw [show ∑ y, w y • (r y • (U y - c y)) =
        ∑ y, (w y • ((1 - b) • (r y • s y)) - w y • (r y • c₁)) from
      sum_congr rfl fun y _ ↦ by rw [e y, smul_sub], sum_sub_distrib, h1, h2]
    simp only [c₁]
    rw [smul_smul, mul_div_cancel₀ _ hp0.ne', sub_self]
  have hS₀ : ∑ y, w y • ((1 - r y) • (U y - c y)) = 0 := by
    have e : ∀ y, (1 - r y) • (U y - c y) = b • (r y • s y) - b • s y - (1 - r y) • c₀ :=
      fun y ↦ by rcases hr y with h | h <;> simp [U, c, h, sub_smul]
    have h1 : ∑ y, w y • (b • (r y • s y)) = b • G := by
      rw [← hG, smul_sum]
      exact sum_congr rfl fun y _ ↦ smul_comm _ _ _
    have h2 : ∑ y, w y • (b • s y) = 0 := by
      rw [show ∑ y, w y • (b • s y) = b • ∑ y, w y • s y by
        rw [smul_sum]; exact sum_congr rfl fun y _ ↦ smul_comm _ _ _, hs, smul_zero]
    have h3 : ∑ y, w y • ((1 - r y) • c₀) = (1 - p) • c₀ := by
      rw [← hq, sum_smul]
      exact sum_congr rfl fun y _ ↦ smul_smul _ _ _
    rw [show ∑ y, w y • ((1 - r y) • (U y - c y)) =
        ∑ y, (w y • (b • (r y • s y)) - w y • (b • s y) - w y • ((1 - r y) • c₀)) from
      sum_congr rfl fun y _ ↦ by rw [e y, smul_sub, smul_sub], sum_sub_distrib, sum_sub_distrib,
      h1, h2, h3]
    simp only [c₀]
    rw [smul_smul, mul_div_cancel₀ _ hq0.ne', sub_zero, sub_self]
  -- the pointwise split
  have hpt : ∀ y, ‖U y - G‖ ^ 2 = ‖U y - c y‖ ^ 2 +
      2 * (r y * ⟪U y - c y, c₁ - G⟫_ℝ + (1 - r y) * ⟪U y - c y, c₀ - G⟫_ℝ) +
      (r y * ‖c₁ - G‖ ^ 2 + (1 - r y) * ‖c₀ - G‖ ^ 2) := fun y ↦ by
    rw [show U y - G = (U y - c y) + (c y - G) by abel, norm_add_sq_real]
    rcases hr y with h | h <;> simp [c, h]
  have hcross₁ : ∑ y, w y * (r y * ⟪U y - c y, c₁ - G⟫_ℝ) = 0 := by
    have : ∑ y, w y * (r y * ⟪U y - c y, c₁ - G⟫_ℝ) =
        ⟪∑ y, w y • (r y • (U y - c y)), c₁ - G⟫_ℝ := by
      rw [sum_inner]
      exact sum_congr rfl fun y _ ↦ by rw [real_inner_smul_left, real_inner_smul_left]
    rw [this, hS₁, inner_zero_left]
  have hcross₀ : ∑ y, w y * ((1 - r y) * ⟪U y - c y, c₀ - G⟫_ℝ) = 0 := by
    have : ∑ y, w y * ((1 - r y) * ⟪U y - c y, c₀ - G⟫_ℝ) =
        ⟪∑ y, w y • ((1 - r y) • (U y - c y)), c₀ - G⟫_ℝ := by
      rw [sum_inner]
      exact sum_congr rfl fun y _ ↦ by rw [real_inner_smul_left, real_inner_smul_left]
    rw [this, hS₀, inner_zero_left]
  have hbetween : ∑ y, w y * (r y * ‖c₁ - G‖ ^ 2 + (1 - r y) * ‖c₀ - G‖ ^ 2) =
      ‖G‖ ^ 2 * (1 - p - b) ^ 2 / (p * (1 - p)) := by
    have e1 : c₁ - G = ((1 - b) / p - 1) • G := by simp only [c₁, sub_smul, one_smul]
    have e0 : c₀ - G = (b / (1 - p) - 1) • G := by simp only [c₀, sub_smul, one_smul]
    have hsplit : ∑ y, w y * (r y * ‖c₁ - G‖ ^ 2 + (1 - r y) * ‖c₀ - G‖ ^ 2) =
        p * ‖c₁ - G‖ ^ 2 + (1 - p) * ‖c₀ - G‖ ^ 2 := by
      rw [← hq, ← hp, sum_mul, sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun y _ ↦ by ring
    rw [hsplit, e1, e0, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]
    field_simp
    ring
  have hident : ∑ y, w y * ‖U y - G‖ ^ 2 =
      ‖G‖ ^ 2 * (1 - p - b) ^ 2 / (p * (1 - p)) + ∑ y, w y * ‖U y - c y‖ ^ 2 := by
    calc ∑ y, w y * ‖U y - G‖ ^ 2
        = ∑ y, w y * ‖U y - c y‖ ^ 2 + 2 * (∑ y, w y * (r y * ⟪U y - c y, c₁ - G⟫_ℝ) +
            ∑ y, w y * ((1 - r y) * ⟪U y - c y, c₀ - G⟫_ℝ)) +
          ∑ y, w y * (r y * ‖c₁ - G‖ ^ 2 + (1 - r y) * ‖c₀ - G‖ ^ 2) := by
          rw [← sum_add_distrib, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
          exact sum_congr rfl fun y _ ↦ by rw [hpt y]; ring
      _ = _ := by
          rw [hcross₁, hcross₀, hbetween]
          ring
  exact ⟨hmean, hident⟩

/-- **The variance of a policy gradient estimated from successes of probability $p$ is at least
$(1 - p - b)^2 / (p (1 - p))$ times the squared norm of the gradient, for every baseline $b$.** Let
$\pi$ be a probability distribution on a finite set $Y$ of answers, $r(y) \in \{0, 1\}$ the reward
($1$ for a right answer), $p = \sum_y \pi(y) r(y)$ the probability of a right answer, with
$0 < p < 1$, and $s(y)$ a vector of a real inner product space with $\sum_y \pi(y)\, s(y) = 0$. Let
$G = \sum_y \pi(y) r(y)\, s(y)$, and for a baseline $b$ let $U(y) = (r(y) - b)\, s(y)$;
expectations are sums weighted by $\pi$. Let $c(y) = \frac{1 - b}{p} G$ for the right answers and
$c(y) = \frac{b}{1 - p} G$ for the wrong ones, the means of $U$ over the right and over the wrong
answers. Then:

1. $\mathbb E\, U = G$;
2. $\mathbb E \lVert U - G \rVert^2 = \lVert G \rVert^2 \frac{(1 - p - b)^2}{p (1 - p)} +
   \mathbb E \lVert U - c \rVert^2$, the second term being the variance of $U$ inside the right and
   inside the wrong answers;
3. $\mathbb E \lVert U - G \rVert^2 \ge \lVert G \rVert^2 \frac{(1 - p - b)^2}{p (1 - p)}$;
4. equality holds in item 3 if and only if $U(y) = c(y)$ for every answer $y$ of positive
   probability;
5. without a baseline, $\mathbb E \lVert r s - G \rVert^2 \ge \frac{1 - p}{p} \lVert G \rVert^2$;
6. with the baseline $b = p$,
   $\mathbb E \lVert (r - p) s - G \rVert^2 \ge \frac{(1 - 2p)^2}{p (1 - p)} \lVert G \rVert^2$;
7. if $G \ne 0$, the lower bound of item 3 is $0$ if and only if $b = 1 - p$.

So without a baseline the variance is at least $(1 - p)/p$ times the squared norm of the gradient;
a baseline equal to the success rate $p$ leaves the factor $(1 - 2p)^2/(p(1 - p))$, of the same
order when $p$ is small; and, for $G \ne 0$, the lower bound vanishes only at $b = 1 - p$.

Source: [Y. Song, L. Chen, F. Tajwar, R. Munos, D. Pathak, J. A. Bagnell, A. Singh and A. Zanette,
*Expanding the Capabilities of Reinforcement Learning via Text Feedback*, arXiv:2602.02482v2, 2026
(read: Appendix D)][song2026text], for the case $b = 0$ in one direction: the ratio of the mean of
$r \langle s, u \rangle$ to its root mean square is at most $\sqrt p$. Derived here: the case of a
baseline and of vectors, and the exact identity. -/
theorem variance_rare_success (π : StdSimplex ℝ Y) (r : Y → ℝ) (hr : ∀ y, r y = 0 ∨ r y = 1)
    {p : ℝ} (hp : ∑ y, π.weights y * r y = p) (hp0 : 0 < p) (hp1 : p < 1) (s : Y → E)
    (hs : ∑ y, π.weights y • s y = 0) {G : E} (hG : ∑ y, π.weights y • (r y • s y) = G)
    (b : ℝ) :
    ∑ y, π.weights y • ((r y - b) • s y) = G ∧
    ∑ y, π.weights y * ‖(r y - b) • s y - G‖ ^ 2 =
      ‖G‖ ^ 2 * (1 - p - b) ^ 2 / (p * (1 - p)) +
        ∑ y, π.weights y * ‖(r y - b) • s y -
          (if r y = 1 then ((1 - b) / p) • G else (b / (1 - p)) • G)‖ ^ 2 ∧
    ‖G‖ ^ 2 * (1 - p - b) ^ 2 / (p * (1 - p)) ≤ ∑ y, π.weights y * ‖(r y - b) • s y - G‖ ^ 2 ∧
    (∑ y, π.weights y * ‖(r y - b) • s y - G‖ ^ 2 = ‖G‖ ^ 2 * (1 - p - b) ^ 2 / (p * (1 - p)) ↔
      ∀ y, 0 < π.weights y →
        (r y - b) • s y = if r y = 1 then ((1 - b) / p) • G else (b / (1 - p)) • G) ∧
    ‖G‖ ^ 2 * ((1 - p) / p) ≤ ∑ y, π.weights y * ‖r y • s y - G‖ ^ 2 ∧
    ‖G‖ ^ 2 * ((1 - 2 * p) ^ 2 / (p * (1 - p))) ≤
      ∑ y, π.weights y * ‖(r y - p) • s y - G‖ ^ 2 ∧
    (G ≠ 0 → (‖G‖ ^ 2 * (1 - p - b) ^ 2 / (p * (1 - p)) = 0 ↔ b = 1 - p)) := by
  have hw0 : ∀ y, 0 ≤ π.weights y := fun y ↦ π.weights_nonneg y
  have hq0 : 0 < 1 - p := by linarith
  have hwithin : ∀ (b : ℝ) (c : Y → E), 0 ≤ ∑ y, π.weights y * ‖(r y - b) • s y - c y‖ ^ 2 :=
    fun b c ↦ sum_nonneg fun y _ ↦ mul_nonneg (hw0 y) (sq_nonneg _)
  have hle : ∀ b : ℝ, ‖G‖ ^ 2 * (1 - p - b) ^ 2 / (p * (1 - p)) ≤
      ∑ y, π.weights y * ‖(r y - b) • s y - G‖ ^ 2 := fun b ↦ by
    rw [(variance_aux π r hr hp hp0 hp1 s hs hG b).2]
    linarith [hwithin b (fun y ↦ if r y = 1 then ((1 - b) / p) • G else (b / (1 - p)) • G)]
  obtain ⟨hmean, hident⟩ := variance_aux π r hr hp hp0 hp1 s hs hG b
  refine ⟨hmean, hident, hle b, ?_, ?_, ?_, fun hG0 ↦ ?_⟩
  · rw [hident, add_eq_left, sum_eq_zero_iff_of_nonneg fun y _ ↦
      mul_nonneg (hw0 y) (sq_nonneg _)]
    refine ⟨fun h y hy ↦ ?_, fun h y _ ↦ ?_⟩
    · have := h y (mem_univ y)
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' hy.ne'
      · exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h'))
    · rcases (hw0 y).lt_or_eq with hy | hy
      · rw [h y hy, sub_self, norm_zero]
        ring
      · rw [← hy, zero_mul]
  · have h := hle 0
    simp only [sub_zero] at h
    convert h using 1
    field_simp
  · have h := hle p
    convert h using 1
    field_simp
    ring
  · have hG2 : 0 < ‖G‖ ^ 2 := by positivity
    constructor
    · intro h
      rcases div_eq_zero_iff.1 h with h | h
      · rcases mul_eq_zero.1 h with h | h
        · exact absurd h hG2.ne'
        · have := pow_eq_zero_iff two_ne_zero |>.1 h
          linarith
      · exact absurd h (by positivity)
    · intro h
      rw [h, sub_self, zero_pow two_ne_zero, mul_zero, zero_div]

/-- **Averages of the estimate from rare successes.** Let $\pi$ be a probability distribution on a
finite set $Y$ of answers, $r(y) \in \{0, 1\}$ the reward, $p = \sum_y \pi(y) r(y)$ with
$0 < p < 1$, $s(y)$ a vector of a real inner product space with $\sum_y \pi(y)\, s(y) = 0$,
$G = \sum_y \pi(y) r(y)\, s(y)$ and $b$ a baseline. Draw $N \ge 1$ answers
$y_1, \dots, y_N$ independently with law $\pi$ (expectations are sums weighted by
$\prod_i \pi(y_i)$), and let $\hat g_b = \frac1N \sum_i (r(y_i) - b)\, s(y_i)$. Then:

1. $\mathbb E \lVert \hat g_b - G \rVert^2$ is $\frac1N$ times the variance of one term
   $(r - b) s$;
2. $\mathbb E \lVert \hat g_b - G \rVert^2 \ge \lVert G \rVert^2 \frac{(1 - p - b)^2}{N p (1 - p)}$;
3. without a baseline, a mean squared error of at most $\varepsilon^2 \lVert G \rVert^2$, for
   $\varepsilon > 0$ and $G \ne 0$, needs $N \ge \frac{1 - p}{p \varepsilon^2}$;
4. the probability that no answer is right is $(1 - p)^N$;
5. when no answer is right, the estimate without a baseline is $0$;
6. for $\delta > 0$, if $N \log\frac{1}{1 - p} < \log\frac1\delta$ then $\delta < (1 - p)^N$: the
   estimate without a baseline is then $0$ with probability more than $\delta$.

Source: [Y. Song, L. Chen, F. Tajwar, R. Munos, D. Pathak, J. A. Bagnell, A. Singh and A. Zanette,
*Expanding the Capabilities of Reinforcement Learning via Text Feedback*, arXiv:2602.02482v2, 2026
(read: Appendix D)][song2026text], for an upper concentration bound with the order $1/p$ for the
number of samples. Derived here: the averages, the lower bound on the number of samples and the
probability of seeing no success. -/
theorem variance_mean_rare_success {N : ℕ} (hN : 1 ≤ N) (π : StdSimplex ℝ Y) (r : Y → ℝ)
    (hr : ∀ y, r y = 0 ∨ r y = 1) {p : ℝ} (hp : ∑ y, π.weights y * r y = p) (hp0 : 0 < p)
    (hp1 : p < 1) (s : Y → E) (hs : ∑ y, π.weights y • s y = 0) {G : E}
    (hG : ∑ y, π.weights y • (r y • s y) = G) (b : ℝ) :
    ∑ y : Fin N → Y, (∏ i, π.weights (y i)) *
        ‖(1 / (N : ℝ)) • ∑ i, (r (y i) - b) • s (y i) - G‖ ^ 2 =
      (∑ y, π.weights y * ‖(r y - b) • s y - G‖ ^ 2) / N ∧
    ‖G‖ ^ 2 * (1 - p - b) ^ 2 / (N * p * (1 - p)) ≤ ∑ y : Fin N → Y, (∏ i, π.weights (y i)) *
        ‖(1 / (N : ℝ)) • ∑ i, (r (y i) - b) • s (y i) - G‖ ^ 2 ∧
    (∀ ε : ℝ, 0 < ε → G ≠ 0 → ∑ y : Fin N → Y, (∏ i, π.weights (y i)) *
        ‖(1 / (N : ℝ)) • ∑ i, r (y i) • s (y i) - G‖ ^ 2 ≤ ε ^ 2 * ‖G‖ ^ 2 →
      (1 - p) / (p * ε ^ 2) ≤ N) ∧
    ∑ y : Fin N → Y, (∏ i, π.weights (y i)) * (if ∀ i, r (y i) = 0 then 1 else 0) =
      (1 - p) ^ N ∧
    (∀ y : Fin N → Y, (∀ i, r (y i) = 0) → (1 / (N : ℝ)) • ∑ i, r (y i) • s (y i) = 0) ∧
    (∀ δ : ℝ, 0 < δ → N * Real.log (1 / (1 - p)) < Real.log (1 / δ) → δ < (1 - p) ^ N) := by
  have hw0 : ∀ y, 0 ≤ π.weights y := fun y ↦ π.weights_nonneg y
  have hw1 : ∑ y, π.weights y = 1 := StdSimplex.total_of_fintype π
  have hq0 : 0 < 1 - p := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  -- the variance of the mean, for every baseline
  have hvar : ∀ b : ℝ, ∑ y : Fin N → Y, (∏ i, π.weights (y i)) *
      ‖(1 / (N : ℝ)) • ∑ i, (r (y i) - b) • s (y i) - G‖ ^ 2 =
        (∑ y, π.weights y * ‖(r y - b) • s y - G‖ ^ 2) / N := fun b ↦ by
    have h := sum_prod_mul_norm_sq_average π.weights hw1 hN (fun y ↦ (r y - b) • s y)
    rw [(variance_aux π r hr hp hp0 hp1 s hs hG b).1] at h
    exact h
  have hlow : ∀ b : ℝ, ‖G‖ ^ 2 * (1 - p - b) ^ 2 / (N * p * (1 - p)) ≤
      ∑ y : Fin N → Y, (∏ i, π.weights (y i)) *
        ‖(1 / (N : ℝ)) • ∑ i, (r (y i) - b) • s (y i) - G‖ ^ 2 := fun b ↦ by
    rw [hvar b, show N * p * (1 - p) = p * (1 - p) * N by ring, ← div_div]
    exact div_le_div_of_nonneg_right (variance_rare_success π r hr hp hp0 hp1 s hs hG b).2.2.1
      hN0.le
  refine ⟨hvar b, hlow b, fun ε hε hG0 h ↦ ?_, ?_, fun y hy ↦ ?_, fun δ hδ h ↦ ?_⟩
  · have h0 := hlow 0
    simp only [sub_zero] at h0
    have hG2 : 0 < ‖G‖ ^ 2 := by positivity
    have h1 := h0.trans h
    rw [show ‖G‖ ^ 2 * (1 - p) ^ 2 / (N * p * (1 - p)) = ‖G‖ ^ 2 * ((1 - p) / (N * p)) by
      field_simp] at h1
    have h2 : (1 - p) / (N * p) ≤ ε ^ 2 := le_of_mul_le_mul_left (by linarith) hG2
    rw [div_le_iff₀ (by positivity)] at h2
    rw [div_le_iff₀ (by positivity)]
    linarith
  · have hind : ∀ y : Fin N → Y, (if ∀ i, r (y i) = 0 then (1 : ℝ) else 0) =
        ∏ i, (1 - r (y i)) := fun y ↦ by
      by_cases h : ∀ i, r (y i) = 0
      · simp [h]
      · push Not at h
        obtain ⟨i, hi⟩ := h
        have hi1 : r (y i) = 1 := (hr (y i)).resolve_left hi
        have hnot : ¬∀ j, r (y j) = 0 := fun h' ↦ hi (h' i)
        simp only [hnot, ↓reduceIte]
        rw [prod_eq_zero (mem_univ i) (by rw [hi1]; ring)]
    simp only [hind, ← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun _ u ↦ π.weights u * (1 - r u))]
    simp only [mul_sub, mul_one, sum_sub_distrib, hw1, hp, prod_const, card_univ,
      Fintype.card_fin]
  · refine (smul_eq_zero_of_right _ (sum_eq_zero fun i _ ↦ ?_))
    rw [hy i, zero_smul]
  · have hpos : 0 < (1 - p) ^ N := pow_pos hq0 N
    rw [one_div, Real.log_inv, one_div, Real.log_inv] at h
    rw [← Real.log_lt_log_iff hδ hpos, Real.log_pow]
    linarith

end Cslib.MachineLearning.VerifiableRewards.RareSuccessGradient
