/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.VerifiableRewards.LeaveOneOutBaseline
public import Mathlib.Data.Matrix.Mul

/-!
# Baselines for corrected answers

For one question, a model gives a first answer, receives feedback and answers again; the second
answers are distilled into a policy `π` that answers without feedback. The first turn (answer and
feedback) is an outcome `z` of a finite set `Z` with law `q` and first reward `r⁰(z)`; given `z`,
the second answer `y` has the law `μ(· | z)` and the reward `r(y)`. With `N` independent pairs
`(z_i, y_i)`, the importance weights `w_i = π(y_i)/μ(y_i | z_i)` and a vector `s(y)` of mean `0`
under `π` (the score), the estimate with baselines `β_i` is
`ĝ = (1/N) ∑_i w_i (r(y_i) - β_i) s(y_i)` (`estimate`), and its target is
`G = ∑_y π(y) r(y) s(y)`. As in `LeaveOneOutBaseline`, expectations are sums over the samples
`Fin N → Z × Y` weighted by `∏_k q(z_k) μ(y_k | z_k)` (`pairWeight`).

* `sum_prod_smul_estimate`: for `N ≥ 1` and `π(y) = 0` wherever `μ(y | z) = 0`, every baseline `β_i`
  that does not use `y_i` (a function of `z_i` and of the other pairs) gives `E ĝ = G`; this covers
  the mean of the first rewards and the leave-one-out mean of the second rewards, while the mean of
  all second rewards gives `(1 - 1/N) G`.
* `sum_prod_mul_advantage_sq`: the advantages `A⁰ = r(y_i) - (1/N) ∑_j r⁰(z_j)` and
  `A^Δ = r(y_i) - r⁰(z_i)` have the same mean and the exact variances `V₁ + V₀/N - 2C/N` and
  `V₁ + V₀ - 2C`, so `Var A^Δ - Var A⁰ = (1 - 1/N)(V₀ - 2C)`.

## Proof outline

* **Independent draws.** The sum over `Fin N → Z × Y` is split at one coordinate
  (`Fin.insertNthEquiv`): a term that depends on the pair `i` only through a factor whose mean
  over the pair is `0` has expectation `0`. A baseline `β_i` that does not use `y_i` is a function
  `B(z_i, other pairs)`, and the mean over `y_i` given `z_i` of `w_i s(y_i)` is
  `∑_y π(y) s(y) = 0`; the importance weight cancels `μ` because `π(y) = 0` wherever
  `μ(y | z) = 0`.
* **The mean of all second rewards** splits into `r(y_i)/N`, which gives `G/N`, and
  `(1/N) ∑_{j ≠ i} r(y_j)`, which does not use `y_i`.
* **Variances.** With `D = r(y) - E r` and `e = r⁰(z) - E r⁰`, the centred `A⁰` is
  `∑_j F_j(z_j, y_j)` with `F_i = D - e/N` and `F_j = -e/N` otherwise, all of mean `0`, so its
  variance is `∑_j E F_j²` (`sum_prod_smul_apply` and `sum_prod_smul_smul_apply` of
  `LeaveOneOutBaseline`).

## References

* Y. Song, L. Chen, F. Tajwar, R. Munos, D. Pathak, J. A. Bagnell, A. Singh and A. Zanette,
  *Expanding the Capabilities of Reinforcement Learning via Text Feedback*, arXiv:2602.02482v2,
  2026: the estimates for corrected answers with three baselines (Section 3.1 and Appendix B,
  Propositions B.1 and B.2; not read; unverified), and the two advantages, with the exact variance
  of the improvement and an approximate comparison of the variances (Appendix B.3, equations (11) to
  (15); not read; unverified).
* R. J. Williams, *Simple statistical gradient-following algorithms for connectionist reinforcement
  learning*, Machine Learning 8, 229–256, 1992 (not read; unverified): baselines that do not depend
  on the sampled action.
* [W. Kool, H. van Hoof and M. Welling, *Buy 4 REINFORCE Samples, Get a Baseline for
  Free!*][kool2019buy] (not read; unverified): the leave-one-out baseline.
-/

@[expose] public section

open Finset InnerProductSpace

namespace Cslib.MachineLearning.VerifiableRewards.CorrectedAnswerBaselines

open LeaveOneOutBaseline

variable {Z Y E : Type*} [Fintype Z] [Fintype Y] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Definitions -/

/-- **Weight of a first outcome followed by a second answer.** Let $Z$ and $Y$ be finite sets,
$q(z)$ real weights on $Z$ and, for each $z$, real weights $\mu(y \mid z)$ on $Y$; when they are
probability weights, $z$ is the outcome of the first turn (a first answer and its feedback) and $y$
the second answer. The weight of the pair $(z, y)$ is $q(z)\, \mu(y \mid z)$, the probability of the
pair when the weights are probabilities.

Source: introduced here as notation. -/
def pairWeight (q : Z → ℝ) (μ : Z → Y → ℝ) (t : Z × Y) : ℝ := q t.1 * μ t.1 t.2

/-- **Importance-weighted gradient estimate with baselines for corrected answers.** Let $Z$ and $Y$
be finite sets, $q(z)$ real weights on $Z$ and, for each $z$, real weights $\mu(y \mid z)$ on $Y$;
when they are probability weights, $z$ is the outcome of the first turn (a first answer and its
feedback) and $y$ the second answer. Let $\pi(y)$ and $r(y)$ be real numbers, $s(y)$ a vector of a
real inner product space, $N$ a natural number and $b_1, \dots, b_N$ real functions of $N$ pairs.
For pairs $(z_1, y_1), \dots, (z_N, y_N)$ the estimate is $$\hat g = \frac1N \sum_{i=1}^{N}
\frac{\pi(y_i)}{\mu(y_i \mid z_i)} \bigl(r(y_i) - b_i\bigr)\, s(y_i),$$ where $x / 0$ is read as
$0$, so that $\hat g = 0$ when $N = 0$.

Source: Y. Song, L. Chen, F. Tajwar, R. Munos, D. Pathak, J. A. Bagnell, A. Singh and A. Zanette,
*Expanding the Capabilities of Reinforcement Learning via Text Feedback*, arXiv:2602.02482v2, 2026,
Section 3.1 and Appendix B, Proposition B.1 with its Remark and Proposition B.2 (not read;
unverified), for the estimate with three baselines; adapted: here with any baselines $b_i$. -/
noncomputable def estimate {N : ℕ} (π : Y → ℝ) (μ : Z → Y → ℝ) (r : Y → ℝ) (s : Y → E)
    (β : Fin N → (Fin N → Z × Y) → ℝ) (ω : Fin N → Z × Y) : E :=
  (1 / (N : ℝ)) • ∑ i, (π (ω i).2 / μ (ω i).1 (ω i).2 * (r (ω i).2 - β i ω)) • s (ω i).2

/-- **Mean of the first reward.** For a finite set $Z$, real weights $q(z)$ and a reward $r^0(z)$,
$m_0 = \sum_z q(z)\, r^0(z)$, the mean of the first reward when $q$ is a probability law.

Source: notation for the dot product `dotProduct`. -/
abbrev meanFirst (q : Z → ℝ) (r₀ : Z → ℝ) : ℝ := dotProduct q r₀

/-- **Mean of the second reward.** Let $Z$ and $Y$ be finite sets, $q(z)$ real weights on $Z$ and,
for each $z$, real weights $\mu(y \mid z)$ on $Y$; when they are probability weights, $z$ is the
outcome of the first turn (a first answer and its feedback) and $y$ the second answer. For a reward
$r(y)$, $m_1 = \sum_z q(z) \sum_y \mu(y \mid z)\, r(y)$, the mean of the second reward when the
weights are probabilities.

Source: introduced here as notation. -/
def meanSecond (q : Z → ℝ) (μ : Z → Y → ℝ) (r : Y → ℝ) : ℝ := ∑ z, q z * ∑ y, μ z y * r y

/-- **Variance of the first reward.** For a finite set $Z$, real weights $q(z)$, a reward $r^0(z)$
and $m_0 = \sum_z q(z)\, r^0(z)$, $V_0 = \sum_z q(z) \bigl(r^0(z) - m_0\bigr)^2$, the variance of
the first reward when $q$ is a probability law.

Source: introduced here as notation. -/
def varFirst (q : Z → ℝ) (r₀ : Z → ℝ) : ℝ := ∑ z, q z * (r₀ z - meanFirst q r₀) ^ 2

/-- **Variance of the second reward.** Let $Z$ and $Y$ be finite sets, $q(z)$ real weights on $Z$
and, for each $z$, real weights $\mu(y \mid z)$ on $Y$; when they are probability weights, $z$ is
the outcome of the first turn (a first answer and its feedback) and $y$ the second answer. For a
reward $r(y)$ and $m_1 = \sum_z q(z) \sum_y \mu(y \mid z)\, r(y)$, $V_1 = \sum_z q(z) \sum_y \mu(y
\mid z) \bigl(r(y) - m_1\bigr)^2$, the variance of the second reward when the weights are
probabilities.

Source: introduced here as notation. -/
def varSecond (q : Z → ℝ) (μ : Z → Y → ℝ) (r : Y → ℝ) : ℝ :=
  ∑ z, q z * ∑ y, μ z y * (r y - meanSecond q μ r) ^ 2

/-- **Covariance of the first and the second reward.** Let $Z$ and $Y$ be finite sets, $q(z)$ real
weights on $Z$ and, for each $z$, real weights $\mu(y \mid z)$ on $Y$; when they are probability
weights, $z$ is the outcome of the first turn (a first answer and its feedback) and $y$ the second
answer. For rewards $r^0(z)$ and $r(y)$ with the means $m_0 = \sum_z q(z)\, r^0(z)$ and $m_1 =
\sum_z q(z) \sum_y \mu(y \mid z)\, r(y)$, $C = \sum_z q(z) \sum_y \mu(y \mid z) \bigl(r^0(z) -
m_0\bigr) \bigl(r(y) - m_1\bigr)$, their covariance when the weights are probabilities.

Source: introduced here as notation. -/
def covRewards (q : Z → ℝ) (μ : Z → Y → ℝ) (r₀ : Z → ℝ) (r : Y → ℝ) : ℝ :=
  ∑ z, q z * ∑ y, μ z y * ((r₀ z - meanFirst q r₀) * (r y - meanSecond q μ r))

/-! ### Expectations over independent draws -/

section Tuples

variable {T : Type*} [Fintype T]

-- If a function of the draws depends on the draw `i` only through a factor of mean `0`, its
-- expectation is `0`.
private theorem sum_prod_smul_eq_zero (π : T → ℝ) {n : ℕ} (i : Fin n) (G : T → (Fin n → T) → E)
    (hG : ∀ z, ∑ u, π u • G u z = 0)
    (hind : ∀ u y z, (∀ k, k ≠ i → y k = z k) → G u y = G u z) :
    ∑ y : Fin n → T, (∏ k, π (y k)) • G (y i) y = 0 := by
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
  calc ∑ u, (π u * ∏ k, π (y k)) • G u (Fin.insertNth (α := fun _ ↦ T) i w y)
      = (∏ k, π (y k)) • ∑ u, π u • G u (Fin.insertNth (α := fun _ ↦ T) i w y) := by
        rw [smul_sum]
        exact sum_congr rfl fun u _ ↦ by rw [smul_smul, mul_comm]
    _ = 0 := by rw [this, smul_zero]

-- For real functions `F_j` of mean `0`, `E (∑_j F_j(y_j))² = ∑_j E F_j²`.
private theorem sum_prod_mul_sq_sum (π : T → ℝ) (hπ : ∑ z, π z = 1) {n : ℕ} (F : Fin n → T → ℝ)
    (hF : ∀ j, ∑ u, π u * F j u = 0) :
    ∑ y : Fin n → T, (∏ k, π (y k)) * (∑ j, F j (y j)) ^ 2 = ∑ j, ∑ u, π u * F j u ^ 2 := by
  have hexp : ∀ y : Fin n → T, (∑ j, F j (y j)) ^ 2 = ∑ j, ∑ k, F j (y j) * F k (y k) :=
    fun y ↦ by rw [sq, sum_mul_sum]
  simp only [hexp, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_comm, ← add_sum_erase _ _ (mem_univ j)]
  have hj : ∑ y : Fin n → T, (∏ i, π (y i)) * (F j (y j) * F j (y j)) = ∑ u, π u * F j u ^ 2 := by
    have := sum_prod_smul_apply π hπ (fun u ↦ F j u ^ 2) j
    simp only [smul_eq_mul] at this
    rw [← this]
    exact sum_congr rfl fun y _ ↦ by ring
  have hoff : ∑ k ∈ univ.erase j, ∑ y : Fin n → T, (∏ i, π (y i)) * (F j (y j) * F k (y k)) = 0 :=
    sum_eq_zero fun k hk ↦ by
      have := sum_prod_smul_smul_apply π hπ (F j) (F k) (ne_of_mem_erase hk).symm
      simp only [smul_eq_mul] at this
      rw [show ∑ y : Fin n → T, (∏ i, π (y i)) * (F j (y j) * F k (y k)) =
        ∑ y : Fin n → T, (∏ i, π (y i)) * (F j (y j) * F k (y k)) from rfl, this, hF j, zero_mul]
  rw [hj, hoff, add_zero]

end Tuples

/-! ### The estimate -/

section Estimate

variable {N : ℕ} {q : Z → ℝ} {μ : Z → Y → ℝ} {π : Y → ℝ} {r : Y → ℝ} {s : Y → E}

-- The probabilities of a pair add up to `1`.
private theorem sum_pairWeight (hq : ∑ z, q z = 1) (hμ : ∀ z, ∑ y, μ z y = 1) :
    ∑ t, pairWeight q μ t = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [pairWeight, ← mul_sum, hμ, mul_one, hq]

omit [Fintype Z] [Fintype Y] in
-- The importance weight undoes the law of the second answer.
private theorem mul_div_eq (hsupp : ∀ z y, μ z y = 0 → π y = 0) (z : Z) (y : Y) :
    μ z y * (π y / μ z y) = π y := by
  by_cases h : μ z y = 0
  · rw [h, hsupp z y h, zero_mul]
  · exact mul_div_cancel₀ _ h

-- The weighted mean over a pair of `c(z) f(y) s(y)`, with the importance weight, is
-- `∑_z q(z) c(z) ∑_y π(y) f(y) s(y)`.
private theorem sum_pairWeight_smul (hsupp : ∀ z y, μ z y = 0 → π y = 0)
    (c : Z → ℝ) (f : Y → ℝ) :
    ∑ t : Z × Y, pairWeight q μ t • ((π t.2 / μ t.1 t.2 * (c t.1 * f t.2)) • s t.2) =
      ∑ z, q z • (c z • ∑ y, π y • (f y • s y)) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ ↦ ?_
  simp only [pairWeight, smul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [smul_smul, smul_smul, smul_smul, smul_smul, ← mul_assoc, show q z * μ z y * (π y / μ z y) =
    q z * (μ z y * (π y / μ z y)) by ring, mul_div_eq hsupp]
  congr 1
  ring

-- The expectation of the estimate, for any baselines.
private theorem sum_prod_smul_estimate_eq (hN : 1 ≤ N) (hq : ∑ z, q z = 1)
    (hμ : ∀ z, ∑ y, μ z y = 1) (hsupp : ∀ z y, μ z y = 0 → π y = 0)
    (β : Fin N → (Fin N → Z × Y) → ℝ) :
    ∑ ω : Fin N → Z × Y, (∏ k, pairWeight q μ (ω k)) • estimate π μ r s β ω =
      ∑ y, π y • (r y • s y) - (1 / (N : ℝ)) • ∑ i, ∑ ω : Fin N → Z × Y,
        (∏ k, pairWeight q μ (ω k)) • ((π (ω i).2 / μ (ω i).1 (ω i).2 * β i ω) • s (ω i).2) := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hρ := sum_pairWeight hq hμ
  have hfirst : ∀ i : Fin N, ∑ ω : Fin N → Z × Y, (∏ k, pairWeight q μ (ω k)) •
      ((π (ω i).2 / μ (ω i).1 (ω i).2 * r (ω i).2) • s (ω i).2) = ∑ y, π y • (r y • s y) := by
    intro i
    have h := sum_prod_smul_apply (pairWeight q μ) hρ
      (fun t ↦ (π t.2 / μ t.1 t.2 * (1 * r t.2)) • s t.2) i
    simp only [one_mul] at h
    rw [h]
    have h2 := sum_pairWeight_smul (q := q) (s := s) hsupp (fun _ ↦ 1) r
    simp only [one_mul, one_smul] at h2
    rw [h2, ← sum_smul, hq, one_smul]
  have e : ∀ ω : Fin N → Z × Y, (∏ k, pairWeight q μ (ω k)) • estimate π μ r s β ω =
      (1 / (N : ℝ)) • ∑ i, ((∏ k, pairWeight q μ (ω k)) •
        ((π (ω i).2 / μ (ω i).1 (ω i).2 * r (ω i).2) • s (ω i).2) -
      (∏ k, pairWeight q μ (ω k)) • ((π (ω i).2 / μ (ω i).1 (ω i).2 * β i ω) • s (ω i).2)) := by
    intro ω
    rw [estimate, smul_comm, smul_sum]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← smul_sub, ← sub_smul, mul_sub]
  rw [sum_congr rfl fun ω _ ↦ e ω, ← smul_sum, sum_comm]
  simp only [sum_sub_distrib, hfirst, sum_const, card_univ, Fintype.card_fin, smul_sub]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div, inv_mul_cancel₀ hN0, one_smul]

-- A baseline that does not use the second answer `y_i` does not change the mean.
private theorem sum_prod_smul_baseline_eq_zero (hsupp : ∀ z y, μ z y = 0 → π y = 0)
    (hs : ∑ y, π y • s y = 0) (β : Fin N → (Fin N → Z × Y) → ℝ)
    (hβ : ∀ i ω ω', (∀ k, k ≠ i → ω k = ω' k) → (ω i).1 = (ω' i).1 → β i ω = β i ω')
    (i : Fin N) [Nonempty Y] :
    ∑ ω : Fin N → Z × Y, (∏ k, pairWeight q μ (ω k)) •
      ((π (ω i).2 / μ (ω i).1 (ω i).2 * β i ω) • s (ω i).2) = 0 := by
  classical
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  set B : Z → (Fin N → Z × Y) → ℝ := fun z ω ↦ β i (Function.update ω i (z, y₀))
  have hB : ∀ ω, β i ω = B (ω i).1 ω := fun ω ↦
    hβ i ω _ (fun k hk ↦ by simp [Function.update_of_ne hk]) (by simp)
  have e : ∀ ω : Fin N → Z × Y, (∏ k, pairWeight q μ (ω k)) •
      ((π (ω i).2 / μ (ω i).1 (ω i).2 * β i ω) • s (ω i).2) =
        (∏ k, pairWeight q μ (ω k)) •
          (fun t ω ↦ (π t.2 / μ t.1 t.2 * (B t.1 ω * 1)) • s t.2) (ω i) ω := fun ω ↦ by
    simp only [hB ω, mul_one]
  rw [sum_congr rfl fun ω _ ↦ e ω]
  refine sum_prod_smul_eq_zero (pairWeight q μ) i
    (fun t ω ↦ (π t.2 / μ t.1 t.2 * (B t.1 ω * 1)) • s t.2) (fun ω ↦ ?_) (fun u ω ω' h ↦ ?_)
  · rw [sum_pairWeight_smul hsupp (fun z ↦ B z ω) (fun _ ↦ 1)]
    simp [hs]
  · have : Function.update ω i (u.1, y₀) = Function.update ω' i (u.1, y₀) := by
      funext k
      by_cases hk : k = i
      · subst hk; simp
      · simp [Function.update_of_ne hk, h k hk]
    simp only [B, this]

end Estimate

/-- **A baseline that does not use the corrected answer keeps the estimate unbiased.** For one
question, let $Z$ be a finite set of first-turn outcomes (a first answer and its feedback) with
weights $q(z)$ of sum $1$, and given $z$ let the second answer $y$ of a finite set $Y$ have weights
$\mu(y \mid z)$ of sum $1$. Let $\pi(y)$ be real numbers, the policy that answers without feedback,
with $\pi(y) = 0$ whenever $\mu(y \mid z) = 0$; let $r^0(z)$ be the reward of the first answer,
$r(y)$ the reward of the second one, and $s(y)$ a vector of a real inner product space with
$\sum_y \pi(y)\, s(y) = 0$. Draw $N \ge 1$ independent pairs $(z_i, y_i)$ with law
$q(z)\, \mu(y \mid z)$; an expectation is the sum over the $N$ pairs weighted by their probability.
For baselines $b_1, \dots, b_N$, functions of the $N$ pairs, let
$$\hat g = \frac1N \sum_{i=1}^{N} \frac{\pi(y_i)}{\mu(y_i \mid z_i)}
  \bigl(r(y_i) - b_i\bigr)\, s(y_i), \qquad G = \sum_y \pi(y)\, r(y)\, s(y).$$
Then:

1. if each $b_i$ does not depend on $y_i$, that is, it is a function of $z_i$ and of the other
   pairs, then $\mathbb E\, \hat g = G$;
2. with the mean $b_i = \frac1N \sum_j r^0(z_j)$ of the first rewards, $\mathbb E\, \hat g = G$;
3. with the mean $b_i = \frac{1}{N-1} \sum_{j \ne i} r(y_j)$ of the other second rewards,
   $\mathbb E\, \hat g = G$, where an empty sum is $0$;
4. with the mean $b_i = \frac1N \sum_j r(y_j)$ of all second rewards,
   $\mathbb E\, \hat g = (1 - 1/N)\, G$.

Source: Y. Song, L. Chen, F. Tajwar, R. Munos, D. Pathak, J. A. Bagnell, A. Singh and A. Zanette,
*Expanding the Capabilities of Reinforcement Learning via Text Feedback*, arXiv:2602.02482v2, 2026,
Section 3.1 and Appendix B, Proposition B.1 with its Remark and Proposition B.2 (not read;
unverified), for the estimates and their means with the three baselines of items 2 to 4. With one
first outcome and $\pi = \mu$, one turn without feedback, item 1 contains the fact that a baseline
that does not depend on the sampled answer keeps a score-function estimate unbiased, known from R.
J. Williams, *Simple statistical gradient-following algorithms for connectionist reinforcement
learning*, Machine Learning 8, 229–256, 1992 (not read; unverified), and item 3 is the unbiasedness
of the leave-one-out baseline of [W. Kool, H. van Hoof and M. Welling, *Buy 4 REINFORCE Samples, Get
a Baseline for Free!*][kool2019buy] (not read; unverified). Derived here: item 1 with importance
weights and any baseline that does not use $y_i$, with its proof. -/
theorem sum_prod_smul_estimate {N : ℕ} (hN : 1 ≤ N) (q : Z → ℝ) (hq : ∑ z, q z = 1)
    (μ : Z → Y → ℝ) (hμ : ∀ z, ∑ y, μ z y = 1) (π : Y → ℝ) (hsupp : ∀ z y, μ z y = 0 → π y = 0)
    (r₀ : Z → ℝ) (r : Y → ℝ) (s : Y → E) (hs : ∑ y, π y • s y = 0) :
    (∀ β : Fin N → (Fin N → Z × Y) → ℝ,
      (∀ i ω ω', (∀ k, k ≠ i → ω k = ω' k) → (ω i).1 = (ω' i).1 → β i ω = β i ω') →
      ∑ ω : Fin N → Z × Y, (∏ k, pairWeight q μ (ω k)) • estimate π μ r s β ω =
        ∑ y, π y • (r y • s y)) ∧
    ∑ ω : Fin N → Z × Y, (∏ k, pairWeight q μ (ω k)) •
        estimate π μ r s (fun _ ω ↦ (1 / (N : ℝ)) * ∑ j, r₀ (ω j).1) ω =
      ∑ y, π y • (r y • s y) ∧
    ∑ ω : Fin N → Z × Y, (∏ k, pairWeight q μ (ω k)) •
        estimate π μ r s (fun i ω ↦ 1 / ((N : ℝ) - 1) * ∑ j ∈ univ.erase i, r (ω j).2) ω =
      ∑ y, π y • (r y • s y) ∧
    ∑ ω : Fin N → Z × Y, (∏ k, pairWeight q μ (ω k)) •
        estimate π μ r s (fun _ ω ↦ (1 / (N : ℝ)) * ∑ j, r (ω j).2) ω =
      (1 - 1 / (N : ℝ)) • ∑ y, π y • (r y • s y) := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  obtain ⟨z₀⟩ : Nonempty Z := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hq
  have : Nonempty Y := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hμ z₀
    simp at this
  have hgen := fun β ↦ sum_prod_smul_estimate_eq (r := r) (s := s) hN hq hμ hsupp β
  have h1 : ∀ β : Fin N → (Fin N → Z × Y) → ℝ,
      (∀ i ω ω', (∀ k, k ≠ i → ω k = ω' k) → (ω i).1 = (ω' i).1 → β i ω = β i ω') →
      ∑ ω : Fin N → Z × Y, (∏ k, pairWeight q μ (ω k)) • estimate π μ r s β ω =
        ∑ y, π y • (r y • s y) := fun β hβ ↦ by
    rw [hgen, sum_eq_zero fun i _ ↦ sum_prod_smul_baseline_eq_zero hsupp hs β hβ i, smul_zero,
      sub_zero]
  refine ⟨h1, h1 _ fun i ω ω' h hi ↦ ?_, h1 _ fun i ω ω' h hi ↦ ?_, ?_⟩
  · refine congrArg _ (sum_congr rfl fun j _ ↦ ?_)
    by_cases hj : j = i
    · rw [hj, hi]
    · rw [h j hj]
  · exact congrArg _ (sum_congr rfl fun j hj ↦ by rw [h j (ne_of_mem_erase hj)])
  -- the mean of all second rewards
  have hρ := sum_pairWeight hq hμ
  have hsplit : ∀ (i : Fin N) (ω : Fin N → Z × Y), (∏ k, pairWeight q μ (ω k)) •
      ((π (ω i).2 / μ (ω i).1 (ω i).2 * ((1 / (N : ℝ)) * ∑ j, r (ω j).2)) • s (ω i).2) =
        (∏ k, pairWeight q μ (ω k)) •
          ((π (ω i).2 / μ (ω i).1 (ω i).2 * ((1 / (N : ℝ)) * r (ω i).2)) • s (ω i).2) +
        (∏ k, pairWeight q μ (ω k)) • ((π (ω i).2 / μ (ω i).1 (ω i).2 *
          ((1 / (N : ℝ)) * ∑ j ∈ univ.erase i, r (ω j).2)) • s (ω i).2) := fun i ω ↦ by
    rw [← smul_add, ← add_smul, ← mul_add, ← mul_add,
      add_sum_erase univ (fun j ↦ r (ω j).2) (mem_univ i)]
  have hown : ∀ i : Fin N, ∑ ω : Fin N → Z × Y, (∏ k, pairWeight q μ (ω k)) •
      ((π (ω i).2 / μ (ω i).1 (ω i).2 * ((1 / (N : ℝ)) * r (ω i).2)) • s (ω i).2) =
        (1 / (N : ℝ)) • ∑ y, π y • (r y • s y) := fun i ↦ by
    rw [sum_prod_smul_apply (pairWeight q μ) hρ
      (fun t ↦ (π t.2 / μ t.1 t.2 * ((1 / (N : ℝ)) * r t.2)) • s t.2) i]
    rw [sum_pairWeight_smul hsupp (fun _ ↦ 1 / (N : ℝ)) r, ← sum_smul, hq, one_smul]
  have hother : ∀ i : Fin N, ∑ ω : Fin N → Z × Y, (∏ k, pairWeight q μ (ω k)) •
      ((π (ω i).2 / μ (ω i).1 (ω i).2 * ((1 / (N : ℝ)) * ∑ j ∈ univ.erase i, r (ω j).2)) •
        s (ω i).2) = 0 := fun i ↦
    sum_prod_smul_baseline_eq_zero hsupp hs
      (fun i ω ↦ (1 / (N : ℝ)) * ∑ j ∈ univ.erase i, r (ω j).2)
      (fun i ω ω' h _ ↦ congrArg _ (sum_congr rfl fun j hj ↦ by rw [h j (ne_of_mem_erase hj)])) i
  rw [hgen]
  simp only [hsplit, sum_add_distrib, hown, hother, add_zero, sum_const, card_univ,
    Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, sub_smul, one_smul]
  congr 2
  field_simp

/-- **Exact variances of the advantages with the two baselines for corrected answers.** For one
question, let $Z$ be a finite set of first-turn outcomes with weights $q(z)$ of sum $1$, and given
$z$ let the second answer $y$ of a finite set $Y$ have weights $\mu(y \mid z)$ of sum $1$; let
$r^0(z)$ be the reward of the first answer and $r(y)$ that of the second one. Draw $N$ independent
pairs $(z_j, y_j)$ with law $q(z)\, \mu(y \mid z)$, and fix one of them, $i$. The advantage of the
second answer $y_i$ with the mean of the first rewards as baseline, and its improvement over the
first answer, are
$$A^0 = r(y_i) - \frac1N \sum_{j=1}^{N} r^0(z_j), \qquad A^\Delta = r(y_i) - r^0(z_i).$$
Under one pair, let $m_0$ and $m_1$ be the means of $r^0(z)$ and $r(y)$, $V_0$ and $V_1$ their
variances and $C$ their covariance. The comparison is between the variances of the advantages,
not of the gradient estimates. Then:

1. $\mathbb E\, A^\Delta = m_1 - m_0$;
2. $\mathbb E\, A^0 = m_1 - m_0$;
3. $\operatorname{Var} A^\Delta = V_1 + V_0 - 2C$;
4. $\operatorname{Var} A^0 = V_1 + V_0/N - 2C/N$;
5. $\operatorname{Var} A^\Delta - \operatorname{Var} A^0 = (1 - 1/N)(V_0 - 2C)$;
6. for $N \ge 2$, $\operatorname{Var} A^0 < \operatorname{Var} A^\Delta$ if and only if $2C < V_0$.

So the improvement of the answer has the smaller variance only when the two rewards have a
covariance above half the variance of the first reward.

Source: Y. Song, L. Chen, F. Tajwar, R. Munos, D. Pathak, J. A. Bagnell, A. Singh and A. Zanette,
*Expanding the Capabilities of Reinforcement Learning via Text Feedback*, arXiv:2602.02482v2, 2026,
Appendix B.3, equations (11) to (15) (not read; unverified), for the two advantages: its equation
(13) states item 3 exactly, and its equations (12), (14) and (15) give approximate forms of items 4,
5 and 6 (not read; unverified). Derived here: the exact variance of $A^0$, the exact difference and
the exact threshold, with their proofs. -/
theorem sum_prod_mul_advantage_sq {N : ℕ} (i : Fin N) (q : Z → ℝ) (hq : ∑ z, q z = 1)
    (μ : Z → Y → ℝ) (hμ : ∀ z, ∑ y, μ z y = 1) (r₀ : Z → ℝ) (r : Y → ℝ) :
    ∑ ω : Fin N → Z × Y, (∏ k, pairWeight q μ (ω k)) * (r (ω i).2 - r₀ (ω i).1) =
      meanSecond q μ r - meanFirst q r₀ ∧
    ∑ ω : Fin N → Z × Y, (∏ k, pairWeight q μ (ω k)) *
        (r (ω i).2 - (1 / (N : ℝ)) * ∑ j, r₀ (ω j).1) = meanSecond q μ r - meanFirst q r₀ ∧
    ∑ ω : Fin N → Z × Y, (∏ k, pairWeight q μ (ω k)) *
        (r (ω i).2 - r₀ (ω i).1 - (meanSecond q μ r - meanFirst q r₀)) ^ 2 =
      varSecond q μ r + varFirst q r₀ - 2 * covRewards q μ r₀ r ∧
    ∑ ω : Fin N → Z × Y, (∏ k, pairWeight q μ (ω k)) *
        (r (ω i).2 - (1 / (N : ℝ)) * ∑ j, r₀ (ω j).1 - (meanSecond q μ r - meanFirst q r₀)) ^ 2 =
      varSecond q μ r + varFirst q r₀ / N - 2 * covRewards q μ r₀ r / N ∧
    (varSecond q μ r + varFirst q r₀ - 2 * covRewards q μ r₀ r) -
        (varSecond q μ r + varFirst q r₀ / N - 2 * covRewards q μ r₀ r / N) =
      (1 - 1 / (N : ℝ)) * (varFirst q r₀ - 2 * covRewards q μ r₀ r) ∧
    (2 ≤ N → (varSecond q μ r + varFirst q r₀ / N - 2 * covRewards q μ r₀ r / N <
        varSecond q μ r + varFirst q r₀ - 2 * covRewards q μ r₀ r ↔
      2 * covRewards q μ r₀ r < varFirst q r₀)) := by
  have hN : 1 ≤ N := by have := i.isLt; omega
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hρ := sum_pairWeight hq hμ
  set m₀ := meanFirst q r₀
  set m₁ := meanSecond q μ r
  set ρ := pairWeight q μ
  -- sums over one pair
  have hpair : ∀ f : Z → Y → ℝ, ∑ t : Z × Y, ρ t * f t.1 t.2 = ∑ z, q z * ∑ y, μ z y * f z y :=
    fun f ↦ by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun z _ ↦ ?_
      rw [mul_sum]
      exact sum_congr rfl fun y _ ↦ by simp only [ρ, pairWeight]; ring
  have hfirst : ∀ f : Z → ℝ, ∑ t : Z × Y, ρ t * f t.1 = ∑ z, q z * f z := fun f ↦ by
    rw [hpair (fun z _ ↦ f z)]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [← sum_mul, hμ, one_mul]
  have hS1 : ∑ t : Z × Y, ρ t * r t.2 = m₁ := hpair fun _ y ↦ r y
  have hS0 : ∑ t : Z × Y, ρ t * r₀ t.1 = m₀ := hfirst r₀
  set D : Z × Y → ℝ := fun t ↦ r t.2 - m₁
  set e : Z × Y → ℝ := fun t ↦ r₀ t.1 - m₀
  have hD0 : ∑ t, ρ t * D t = 0 := by
    simp only [D, mul_sub, sum_sub_distrib, hS1, ← sum_mul, hρ, one_mul, sub_self]
  have he0 : ∑ t, ρ t * e t = 0 := by
    simp only [e, mul_sub, sum_sub_distrib, hS0, ← sum_mul, hρ, one_mul, sub_self]
  have hDD : ∑ t, ρ t * D t ^ 2 = varSecond q μ r := hpair fun _ y ↦ (r y - m₁) ^ 2
  have hee : ∑ t, ρ t * e t ^ 2 = varFirst q r₀ := hfirst fun z ↦ (r₀ z - m₀) ^ 2
  have hDe : ∑ t, ρ t * (D t * e t) = covRewards q μ r₀ r := by
    rw [show (fun t ↦ ρ t * (D t * e t)) = fun t : Z × Y ↦
      ρ t * ((r₀ t.1 - m₀) * (r t.2 - m₁)) from funext fun t ↦ by simp only [D, e]; ring]
    exact hpair fun z y ↦ (r₀ z - m₀) * (r y - m₁)
  -- expectations of one draw
  have hone : ∀ (j : Fin N) (f : Z × Y → ℝ), ∑ ω : Fin N → Z × Y, (∏ k, ρ (ω k)) * f (ω j) =
      ∑ t, ρ t * f t := fun j f ↦ by
    have := sum_prod_smul_apply ρ hρ f j
    simp only [smul_eq_mul] at this
    exact this
  have hmean : ∑ ω : Fin N → Z × Y, (∏ k, ρ (ω k)) * ((1 / (N : ℝ)) * ∑ j, r₀ (ω j).1) = m₀ := by
    have e1 : ∀ ω : Fin N → Z × Y, (∏ k, ρ (ω k)) * ((1 / (N : ℝ)) * ∑ j, r₀ (ω j).1) =
        (1 / (N : ℝ)) * ∑ j, (∏ k, ρ (ω k)) * r₀ (ω j).1 := fun ω ↦ by
      rw [mul_left_comm, mul_sum]
    rw [sum_congr rfl fun ω _ ↦ e1 ω, ← mul_sum, sum_comm,
      sum_congr rfl fun j _ ↦ hone j (fun t ↦ r₀ t.1), hS0, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  -- the variance of the mean-based advantage
  have hA0 : ∑ ω : Fin N → Z × Y, (∏ k, ρ (ω k)) *
      (r (ω i).2 - (1 / (N : ℝ)) * ∑ j, r₀ (ω j).1 - (m₁ - m₀)) ^ 2 =
        varSecond q μ r + varFirst q r₀ / N - 2 * covRewards q μ r₀ r / N := by
    set F : Fin N → Z × Y → ℝ := fun j t ↦ (if j = i then D t else 0) - e t / N
    have hpt : ∀ ω : Fin N → Z × Y,
        r (ω i).2 - (1 / (N : ℝ)) * ∑ j, r₀ (ω j).1 - (m₁ - m₀) = ∑ j, F j (ω j) := fun ω ↦ by
      simp only [F, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, D, e, ← sum_div, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
    have hF : ∀ j, ∑ u, ρ u * F j u = 0 := fun j ↦ by
      simp only [F, mul_sub, sum_sub_distrib, mul_div_assoc', ← sum_div, he0, zero_div, sub_zero]
      split_ifs
      · exact hD0
      · simp
    simp only [hpt]
    rw [sum_prod_mul_sq_sum ρ hρ F hF, ← add_sum_erase _ _ (mem_univ i)]
    have hi : ∑ u, ρ u * F i u ^ 2 = varSecond q μ r - 2 / N * covRewards q μ r₀ r +
        1 / (N : ℝ) ^ 2 * varFirst q r₀ := by
      rw [← hDD, ← hDe, ← hee, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun u _ ↦ ?_
      simp only [F, ite_true]
      ring
    have hj : ∀ j ∈ univ.erase i, ∑ u, ρ u * F j u ^ 2 = 1 / (N : ℝ) ^ 2 * varFirst q r₀ :=
      fun j hj ↦ by
        rw [← hee, mul_sum]
        refine sum_congr rfl fun u _ ↦ ?_
        simp only [F, ne_of_mem_erase hj, ite_false]
        field_simp
        ring
    rw [hi, sum_congr rfl hj, sum_const, card_erase_of_mem (mem_univ i), card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one]
    field_simp
    ring
  have hdiff : (varSecond q μ r + varFirst q r₀ - 2 * covRewards q μ r₀ r) -
      (varSecond q μ r + varFirst q r₀ / N - 2 * covRewards q μ r₀ r / N) =
        (1 - 1 / (N : ℝ)) * (varFirst q r₀ - 2 * covRewards q μ r₀ r) := by
    field_simp
    ring
  refine ⟨?_, ?_, ?_, hA0, hdiff, fun hN2 ↦ ?_⟩
  · rw [hone i (fun t ↦ r t.2 - r₀ t.1)]
    simp only [mul_sub, sum_sub_distrib, hS1, hS0]
  · simp only [mul_sub, sum_sub_distrib, hmean]
    rw [hone i (fun t ↦ r t.2), hS1]
  · rw [hone i (fun t ↦ (r t.2 - r₀ t.1 - (m₁ - m₀)) ^ 2), ← hDD, ← hee, ← hDe, mul_sum,
      ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun t _ ↦ ?_
    simp only [D, e]
    ring
  · have hpos : 0 < 1 - 1 / (N : ℝ) := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
      rw [sub_pos, div_lt_one (by linarith)]
      linarith
    rw [← sub_pos, hdiff, mul_pos_iff_of_pos_left hpos, sub_pos]

end Cslib.MachineLearning.VerifiableRewards.CorrectedAnswerBaselines
