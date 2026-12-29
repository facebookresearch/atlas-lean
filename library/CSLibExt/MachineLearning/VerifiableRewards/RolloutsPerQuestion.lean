/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.VerifiableRewards.LeaveOneOutBaseline

/-!
# Rollouts per question

A gradient of a mean reward over questions is estimated from `M ≥ 1` independent groups. Each group
draws a question `x_i` with law `q` on a finite set `X`, then `N ≥ 1` independent rollouts `y_{i,1},
…, y_{i,N}` with law `p(x_i, ·)` on a finite set `Y`. As in `LeaveOneOutBaseline`, an expectation is
the sum over all samples, weighted by their probability `∏_i q(x_i) ∏_j p(x_i, y_{i,j})`
(`sampleWeight`). Two estimates are compared, with exact variances.

* `sum_sampleWeight_mul_norm_sq_sub`: for the plain average of `g(x_i, y_{i,j})`, the variance is
  `(V_b + V_w/N)/M`, where `V_b` (`betweenVar`) is the variance of the conditional mean `m(x) = ∑_a
  p(x, a) g(x, a)` between questions and `V_w` (`withinVar`) the mean variance within a question. At
  a fixed budget `M N`, one rollout per question is best; when a question costs `c` and a rollout
  `1`, the variance times the cost, `(V_b + V_w/n)(c + n)`, is smallest at `n = √(c V_w / V_b)` if
  `c`, `V_b` and `V_w` are positive.
* `sum_sampleWeight_mul_norm_sq_baselineEstimate_sub`: for `N ≥ 2` and `∑_a p(x, a) s(x, a) = 0` for
  every question `x`, the estimate with the leave-one-out baseline (`baselineEstimate`, which is
  `LeaveOneOutBaseline.leaveOneOutDirection` when `s` is the score) is unbiased for `C(x) = ∑_a p(x,
  a) R(x, a) s(x, a)` and has variance `A(x)/N + B(x)/(N(N - 1))` (`coefA`, `coefB`). Here `V'` is
  the variance of `C(x)` over questions, and `Ā` and `B̄` are the means of `A(x)` and `B(x)`. Over
  `M` questions the variance is `(V' + Ā/N + B̄/(N(N - 1)))/M = (N V' + Ā + B̄/(N - 1))/(M N)`, and
  at a fixed budget the best real number of rollouts per question is `1 + √(B̄/V')` if `V'` and `B̄`
  are positive.

## Proof outline

* **Independent draws.** For independent draws `y_1, …, y_n` with law `π`, a term that depends on
  the draw `y_i` only through a factor of mean `0` has expectation `0`: the sum over `Y^n` is split
  at the coordinate `i` (`Fin.insertNthEquiv`). With the expectations of one and of two different
  draws of `LeaveOneOutBaseline` (`sum_prod_smul_apply`, `sum_prod_smul_smul_apply`), this gives
  `E ‖∑_j D(y_j)‖² = n E ‖D‖²` for `D` of mean `0`, and the variance of a mean of `n` draws.
* **Two stages.** A question with its `N` rollouts is one draw of a law on `X × Y^N`, so the
  variance over `M` questions is the variance of one question divided by `M`, and that variance is
  `∑_x q(x) ‖m(x) - μ‖²` plus the mean conditional variance.
* **The baseline.** With `a = R - ∑ π R`, the estimate minus `C` is
  `(1/N) ∑_j (a(y_j) s(y_j) - C) - (1/(N(N - 1))) ∑_{j ≠ l} a(y_l) s(y_j)`. The square of the first
  sum has mean `N A`; the cross term has mean `0`; in the square of the second sum, a term
  `⟪a(y_l) s(y_j), a(y_m) s(y_k)⟫` has mean `0` unless `(k, m) = (j, l)`, with mean
  `Var(R) E ‖s‖²`, or `(k, m) = (l, j)`, with mean `‖C‖²`, so that square has mean `N (N - 1) B`.
* **Budgets.** The inequalities are those between arithmetic and geometric means, with equality
  when the two terms are equal.
-/

@[expose] public section

open Finset InnerProductSpace

namespace Cslib.MachineLearning.VerifiableRewards.RolloutsPerQuestion

open LeaveOneOutBaseline

variable {X Y E : Type*} [Fintype X] [Fintype Y] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Definitions -/

/-- **Weight of a sample of questions with their rollouts.** Let $X$ be a finite set of questions
with real weights $q(x)$ and, for each question $x$, let $p(x, \cdot)$ be real weights on a finite
set $Y$ of rollouts. For natural numbers $M$ and $N$ and a sample of $M$ questions $x_1, \dots,
x_M$, each with $N$ rollouts $y_{i,1}, \dots, y_{i,N}$, the weight is $\prod_{i=1}^M q(x_i)
\prod_{j=1}^N p(x_i, y_{i,j})$; it is $1$ when $M = 0$. When the weights are probabilities, it is
the probability of the sample.

Source: introduced here as notation. -/
def sampleWeight {M N : ℕ} (q : X → ℝ) (p : X → Y → ℝ) (b : Fin M → X × (Fin N → Y)) : ℝ :=
  ∏ i, (q (b i).1 * ∏ j, p (b i).1 ((b i).2 j))

/-- **Conditional mean of a question.** Let $X$ be a finite set of questions with real weights
$q(x)$ and, for each question $x$, let $p(x, \cdot)$ be real weights on a finite set $Y$ of
rollouts. For vectors $g(x, a)$ of a real vector space, $m(x) = \sum_{a \in Y} p(x, a)\, g(x, a)$.

Source: introduced here as notation. -/
def condMean (p : X → Y → ℝ) (g : X → Y → E) (x : X) : E := ∑ a, p x a • g x a

/-- **Overall mean over questions and rollouts.** Let $X$ be a finite set of questions with real
weights $q(x)$ and, for each question $x$, let $p(x, \cdot)$ be real weights on a finite set $Y$ of
rollouts. For vectors $g(x, a)$ of a real vector space, $\mu = \sum_x q(x)\, m(x)$ with $m(x) =
\sum_a p(x, a)\, g(x, a)$.

Source: introduced here as notation. -/
def totalMean (q : X → ℝ) (p : X → Y → ℝ) (g : X → Y → E) : E := ∑ x, q x • condMean p g x

/-- **Variance between questions.** Let $X$ be a finite set of questions with real weights $q(x)$
and, for each question $x$, let $p(x, \cdot)$ be real weights on a finite set $Y$ of rollouts. For
vectors $g(x, a)$ of a real inner product space, with $m(x) = \sum_a p(x, a)\, g(x, a)$ and $\mu =
\sum_x q(x)\, m(x)$, $V_b = \sum_x q(x) \lVert m(x) - \mu \rVert^2$.

Source: the variance between the units of a two-stage sample, classical in sampling theory; see W.
G. Cochran, *Sampling Techniques*, Wiley (not read; unverified). -/
def betweenVar (q : X → ℝ) (p : X → Y → ℝ) (g : X → Y → E) : ℝ :=
  ∑ x, q x * ‖condMean p g x - totalMean q p g‖ ^ 2

/-- **Variance within a question.** Let $X$ be a finite set of questions with real weights $q(x)$
and, for each question $x$, let $p(x, \cdot)$ be real weights on a finite set $Y$ of rollouts. For
vectors $g(x, a)$ of a real inner product space, with $m(x) = \sum_a p(x, a)\, g(x, a)$, $V_w =
\sum_x q(x) \sum_a p(x, a) \lVert g(x, a) - m(x) \rVert^2$.

Source: the variance within the units of a two-stage sample, classical in sampling theory; see W. G.
Cochran, *Sampling Techniques*, Wiley (not read; unverified). -/
def withinVar (q : X → ℝ) (p : X → Y → ℝ) (g : X → Y → E) : ℝ :=
  ∑ x, q x * ∑ a, p x a * ‖g x a - condMean p g x‖ ^ 2

/-- **Estimate with the leave-one-out baseline for the rollouts of one question.** For a finite set
$Y$, real rewards $R(a)$, vectors $s(a)$ of a real vector space and rollouts $y_1, \dots, y_N \in
Y$, the estimate is $\frac1N \sum_{j=1}^N \bigl(R(y_j) - \frac{1}{N - 1} \sum_{l \ne j} R(y_l)\bigr)
s(y_j)$, where $1/0$ is read as $0$: it is $0$ for $N = 0$, and $R(y_1)\, s(y_1)$ for $N = 1$.

Source: the leave-one-out baseline of [W. Kool, H. van Hoof and M. Welling, *Buy 4 REINFORCE
Samples, Get a Baseline for Free!*][kool2019buy] (not read; unverified). -/
noncomputable def baselineEstimate {N : ℕ} (R : Y → ℝ) (s : Y → E) (y : Fin N → Y) : E :=
  (1 / (N : ℝ)) • ∑ j, (R (y j) - 1 / ((N : ℝ) - 1) * ∑ l ∈ univ.erase j, R (y l)) • s (y j)

/-- **Variance of a reward under weights.** For a finite set $Y$, real weights $p(a)$ and real
rewards $R(a)$, $\sum_a p(a) \bigl(R(a) - \sum_b p(b) R(b)\bigr)^2$.

Source: introduced here as notation. -/
def rewardVar (p : Y → ℝ) (R : Y → ℝ) : ℝ := ∑ a, p a * (R a - ∑ b, p b * R b) ^ 2

/-- **First coefficient of the variance with the leave-one-out baseline.** For a finite set $Y$,
real weights $p(a)$, real rewards $R(a)$ and vectors $s(a)$ of a real inner product space, with
$\bar r = \sum_b p(b) R(b)$ and $C = \sum_b p(b) R(b)\, s(b)$, $A = \sum_a p(a) \lVert (R(a) - \bar
r)\, s(a) - C \rVert^2$.

Source: introduced here as notation. -/
def coefA (p : Y → ℝ) (R : Y → ℝ) (s : Y → E) : ℝ :=
  ∑ a, p a * ‖(R a - ∑ b, p b * R b) • s a - ∑ b, p b • (R b • s b)‖ ^ 2

/-- **Second coefficient of the variance with the leave-one-out baseline.** For a finite set $Y$,
real weights $p(a)$, real rewards $R(a)$ and vectors $s(a)$ of a real inner product space, with
$\bar r = \sum_b p(b) R(b)$ and $C = \sum_b p(b) R(b)\, s(b)$, $B = \sum_a p(a) (R(a) - \bar r)^2
\sum_a p(a) \lVert s(a) \rVert^2 + \lVert C \rVert^2$.

Source: introduced here as notation. -/
def coefB (p : Y → ℝ) (R : Y → ℝ) (s : Y → E) : ℝ :=
  rewardVar p R * ∑ a, p a * ‖s a‖ ^ 2 + ‖∑ b, p b • (R b • s b)‖ ^ 2

/-- **Mean over questions of the first coefficient.** Let $X$ be a finite set of questions with real
weights $q(x)$ and, for each question $x$, let $p(x, \cdot)$ be real weights on a finite set $Y$ of
rollouts. With real rewards $R(x, a)$, vectors $s(x, a)$ of a real inner product space and the first
coefficient $A(x) = \sum_a p(x, a) \lVert (R(x, a) - \bar r(x))\, s(x, a) - C(x) \rVert^2$, where
$\bar r(x) = \sum_b p(x, b) R(x, b)$ and $C(x) = \sum_b p(x, b) R(x, b)\, s(x, b)$, the mean is
$\bar A = \sum_x q(x) A(x)$.

Source: introduced here as notation. -/
def meanCoefA (q : X → ℝ) (p : X → Y → ℝ) (R : X → Y → ℝ) (s : X → Y → E) : ℝ :=
  ∑ x, q x * coefA (p x) (R x) (s x)

/-- **Mean over questions of the second coefficient.** Let $X$ be a finite set of questions with
real weights $q(x)$ and, for each question $x$, let $p(x, \cdot)$ be real weights on a finite set
$Y$ of rollouts. With real rewards $R(x, a)$, vectors $s(x, a)$ of a real inner product space and
the second coefficient $B(x) = \sum_a p(x, a) (R(x, a) - \bar r(x))^2 \sum_a p(x, a) \lVert s(x, a)
\rVert^2 + \lVert C(x) \rVert^2$, where $\bar r(x) = \sum_b p(x, b) R(x, b)$ and $C(x) = \sum_b p(x,
b) R(x, b)\, s(x, b)$, the mean is $\bar B = \sum_x q(x) B(x)$.

Source: introduced here as notation. -/
def meanCoefB (q : X → ℝ) (p : X → Y → ℝ) (R : X → Y → ℝ) (s : X → Y → E) : ℝ :=
  ∑ x, q x * coefB (p x) (R x) (s x)


/-! ### Expectations over independent draws -/

section Tuples

variable {T : Type*} [Fintype T]

-- The weights of independent draws add up to `1`.
private theorem sum_prod_eq_one (π : T → ℝ) (hπ : ∑ z, π z = 1) {n : ℕ} :
    ∑ y : Fin n → T, ∏ k, π (y k) = 1 := by
  rw [← Fintype.prod_sum (fun _ ↦ π)]
  simp [hπ]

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

-- The mean of `n` independent draws has the mean of one draw.
private theorem sum_prod_smul_average (π : T → ℝ) (hπ : ∑ z, π z = 1) {n : ℕ} (hn : 1 ≤ n)
    (F : T → E) :
    ∑ y : Fin n → T, (∏ k, π (y k)) • ((1 / (n : ℝ)) • ∑ j, F (y j)) = ∑ z, π z • F z := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have e : ∀ y : Fin n → T, (∏ k, π (y k)) • ((1 / (n : ℝ)) • ∑ j, F (y j)) =
      (1 / (n : ℝ)) • ∑ j, (∏ k, π (y k)) • F (y j) := fun y ↦ by
    rw [smul_comm, smul_sum]
  rw [sum_congr rfl fun y _ ↦ e y, ← smul_sum, sum_comm]
  rw [sum_congr rfl fun j _ ↦ sum_prod_smul_apply π hπ F j, sum_const, card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div, inv_mul_cancel₀ hn0,
    one_smul]

-- **Bias and variance.** `E ‖F - μ‖² = E ‖F - E F‖² + ‖E F - μ‖²`.
private theorem sum_mul_norm_sq_sub_eq (π : T → ℝ) (hπ : ∑ z, π z = 1) (F : T → E) (μ : E) :
    ∑ u, π u * ‖F u - μ‖ ^ 2 =
      ∑ u, π u * ‖F u - ∑ z, π z • F z‖ ^ 2 + ‖∑ z, π z • F z - μ‖ ^ 2 := by
  set m := ∑ z, π z • F z
  have hpt : ∀ u, ‖F u - μ‖ ^ 2 = ‖F u - m‖ ^ 2 + 2 * ⟪F u - m, m - μ⟫_ℝ + ‖m - μ‖ ^ 2 :=
    fun u ↦ by
      rw [show F u - μ = (F u - m) + (m - μ) by abel]
      exact norm_add_sq_real _ _
  have hzero : ∑ u, π u * ⟪F u - m, m - μ⟫_ℝ = 0 := by
    simp only [← real_inner_smul_left, ← sum_inner, smul_sub, sum_sub_distrib, ← sum_smul, hπ,
      one_smul, m, sub_self, inner_zero_left]
  simp only [hpt, mul_add, sum_add_distrib, ← sum_mul, hπ, one_mul]
  have : ∑ u, π u * (2 * ⟪F u - m, m - μ⟫_ℝ) = 2 * ∑ u, π u * ⟪F u - m, m - μ⟫_ℝ := by
    rw [mul_sum]
    exact sum_congr rfl fun u _ ↦ by ring
  rw [this, hzero]
  ring

-- The expectation of a finite sum is the sum of the expectations.
private theorem sum_mul_sum_comm {ι : Type*} {n : ℕ} (s : Finset ι) (w : (Fin n → T) → ℝ)
    (f : ι → (Fin n → T) → ℝ) :
    ∑ y : Fin n → T, w y * ∑ i ∈ s, f i y = ∑ i ∈ s, ∑ y : Fin n → T, w y * f i y := by
  simp only [mul_sum]
  exact sum_comm

section Baseline

variable (π : T → ℝ) (R : T → ℝ) (s : T → E)

-- The centred reward `R - ∑ π R`.
private noncomputable def cR (u : T) : ℝ := R u - ∑ z, π z * R z

-- The centred reward has mean `0`.
private theorem sum_mul_cR (hπ : ∑ z, π z = 1) : ∑ u, π u * cR π R u = 0 := by
  simp only [cR, mul_sub, sum_sub_distrib, ← sum_mul, hπ, one_mul, sub_self]

-- When `s` has mean `0`, centring the reward does not change `∑ π R s`.
private theorem sum_smul_cR_smul (hs : ∑ u, π u • s u = 0) :
    ∑ u, π u • (cR π R u • s u) = ∑ u, π u • (R u • s u) := by
  simp only [cR, sub_smul, smul_sub, sum_sub_distrib, smul_comm _ (∑ z, π z * R z), ← smul_sum,
    hs, smul_zero, sub_zero]

-- The estimate minus its mean `C`, split into a sum of independent terms of mean `0` and a sum over
-- pairs of different rollouts.
private theorem baselineEstimate_sub {n : ℕ} (hn : 2 ≤ n) (y : Fin n → T) :
    baselineEstimate R s y - ∑ u, π u • (R u • s u) =
      (1 / (n : ℝ)) • ∑ j, (cR π R (y j) • s (y j) - ∑ u, π u • (R u • s u)) -
        (1 / ((n : ℝ) * (n - 1))) • ∑ j, ∑ l ∈ univ.erase j, cR π R (y l) • s (y j) := by
  set C := ∑ u, π u • (R u • s u)
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hcoef : ∀ j : Fin n, R (y j) - 1 / ((n : ℝ) - 1) * ∑ l ∈ univ.erase j, R (y l) =
      cR π R (y j) - 1 / ((n : ℝ) - 1) * ∑ l ∈ univ.erase j, cR π R (y l) := by
    intro j
    have hc : ((univ.erase j).card : ℝ) = n - 1 := by
      rw [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin, Nat.cast_sub (by omega),
        Nat.cast_one]
    simp only [cR, sum_sub_distrib, sum_const, nsmul_eq_mul, hc]
    field_simp
    ring
  unfold baselineEstimate
  simp only [hcoef, sub_smul, sum_sub_distrib, smul_sub]
  have hC : (1 / (n : ℝ)) • ∑ _j : Fin n, C = C := by
    rw [sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div,
      inv_mul_cancel₀ hn0, one_smul]
  have hW : (1 / (n : ℝ)) • ∑ j, (1 / ((n : ℝ) - 1) * ∑ l ∈ univ.erase j, cR π R (y l)) • s (y j) =
      (1 / ((n : ℝ) * (n - 1))) • ∑ j, ∑ l ∈ univ.erase j, cR π R (y l) • s (y j) := by
    simp only [mul_smul, sum_smul]
    rw [← smul_sum, smul_smul, one_div_mul_one_div]
  rw [hC, hW]
  abel

-- A factor `s(y_c)` of mean `0` makes an expectation vanish.
private theorem sum_mul_inner_smul_eq_zero (hs : ∑ u, π u • s u = 0) (X : E) (c : ℝ) :
    ∑ v, π v * ⟪X, c • s v⟫_ℝ = 0 := by
  have : ∑ v, π v * ⟪X, c • s v⟫_ℝ = c * ⟪X, ∑ v, π v • s v⟫_ℝ := by
    simp only [real_inner_smul_right, inner_sum, mul_sum]
    exact sum_congr rfl fun v _ ↦ by ring
  rw [this, hs, inner_zero_right, mul_zero]

-- A factor `R(y_c) - ∑ π R` makes an expectation vanish.
private theorem sum_mul_cR_mul_eq_zero (hπ : ∑ z, π z = 1) (Z : ℝ) :
    ∑ v, π v * (cR π R v * Z) = 0 := by
  have : ∑ v, π v * (cR π R v * Z) = (∑ v, π v * cR π R v) * Z := by
    rw [sum_mul]
    exact sum_congr rfl fun v _ ↦ by ring
  rw [this, sum_mul_cR π R hπ, zero_mul]

-- The variance of the estimate with the leave-one-out baseline for one question.
private theorem sum_prod_mul_norm_sq_baselineEstimate_sub {n : ℕ} (hn : 2 ≤ n)
    (hπ : ∑ z, π z = 1) (hs : ∑ u, π u • s u = 0) :
    ∑ y : Fin n → T, (∏ k, π (y k)) * ‖baselineEstimate R s y - ∑ u, π u • (R u • s u)‖ ^ 2 =
      coefA π R s / n + coefB π R s / (n * (n - 1)) := by
  set C := ∑ u, π u • (R u • s u) with hCdef
  have hC' := sum_smul_cR_smul π R s hs
  rw [← hCdef] at hC'
  set U : (Fin n → T) → E := fun y ↦ ∑ j, (cR π R (y j) • s (y j) - C)
  set W : (Fin n → T) → E := fun y ↦ ∑ j, ∑ l ∈ univ.erase j, cR π R (y l) • s (y j)
  set α : ℝ := 1 / (n : ℝ)
  set β : ℝ := 1 / ((n : ℝ) * (n - 1))
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  -- the first part
  have hU : ∑ y : Fin n → T, (∏ k, π (y k)) * ‖U y‖ ^ 2 = n * coefA π R s := by
    have hu0 : ∑ u, π u • (cR π R u • s u - C) = 0 := by
      simp only [smul_sub, sum_sub_distrib, ← sum_smul, hπ, one_smul, hC', sub_self]
    exact sum_prod_mul_norm_sq_sum π hπ (fun u ↦ cR π R u • s u - C) hu0
  -- the cross term
  have hUW : ∑ y : Fin n → T, (∏ k, π (y k)) * ⟪U y, W y⟫_ℝ = 0 := by
    simp only [U, W, sum_inner, inner_sum, sum_mul_sum_comm]
    refine sum_eq_zero fun j _ ↦ sum_eq_zero fun l hl ↦ sum_eq_zero fun i _ ↦ ?_
    have hlj : l ≠ j := ne_of_mem_erase hl
    by_cases hil : i = l
    · subst hil
      exact sum_prod_mul_eq_zero π j
        (fun v y ↦ ⟪cR π R (y i) • s (y i) - C, cR π R (y i) • s v⟫_ℝ)
        (fun z ↦ sum_mul_inner_smul_eq_zero π s hs _ _)
        (fun u y z h ↦ by simp only [h i hlj])
    · have e : ∀ y : Fin n → T, ⟪cR π R (y i) • s (y i) - C, cR π R (y l) • s (y j)⟫_ℝ =
          cR π R (y l) * ⟪cR π R (y i) • s (y i) - C, s (y j)⟫_ℝ := fun y ↦
        real_inner_smul_right _ _ _
      simp only [e]
      exact sum_prod_mul_eq_zero π l
        (fun v y ↦ cR π R v * ⟪cR π R (y i) • s (y i) - C, s (y j)⟫_ℝ)
        (fun z ↦ sum_mul_cR_mul_eq_zero π R hπ _)
        (fun u y z h ↦ by simp only [h i hil, h j (Ne.symm hlj)])
  -- the pairs
  have hpair : ∀ j l : Fin n, l ≠ j → ∑ k, ∑ m ∈ univ.erase k, ∑ y : Fin n → T,
      (∏ i, π (y i)) * ⟪cR π R (y l) • s (y j), cR π R (y m) • s (y k)⟫_ℝ = coefB π R s := by
    intro j l hlj
    rw [sum_eq_add j l (Ne.symm hlj) (fun c _ hc ↦ sum_eq_zero fun m hm ↦
      sum_prod_mul_eq_zero π c
        (fun v y ↦ ⟪cR π R (y l) • s (y j), cR π R (y m) • s v⟫_ℝ)
        (fun z ↦ sum_mul_inner_smul_eq_zero π s hs _ _)
        (fun u y z h ↦ by
          simp only [h l (Ne.symm hc.2), h j (Ne.symm hc.1), h m (ne_of_mem_erase hm)]))
      (by simp) (by simp)]
    have e1 : ∀ (k m : Fin n) (y : Fin n → T),
        ⟪cR π R (y l) • s (y j), cR π R (y m) • s (y k)⟫_ℝ =
          cR π R (y m) * ⟪cR π R (y l) • s (y j), s (y k)⟫_ℝ := fun k m y ↦
      real_inner_smul_right _ _ _
    rw [sum_eq_single_of_mem l (mem_erase.2 ⟨hlj, mem_univ l⟩) (fun m hm hml ↦ by
      simp only [e1]
      exact sum_prod_mul_eq_zero π m
        (fun v y ↦ cR π R v * ⟪cR π R (y l) • s (y j), s (y j)⟫_ℝ)
        (fun z ↦ sum_mul_cR_mul_eq_zero π R hπ _)
        (fun u y z h ↦ by
          simp only [h l (Ne.symm hml), h j (Ne.symm (ne_of_mem_erase hm))]))]
    rw [sum_eq_single_of_mem j (mem_erase.2 ⟨Ne.symm hlj, mem_univ j⟩) (fun m hm hmj ↦ by
      simp only [e1]
      exact sum_prod_mul_eq_zero π m
        (fun v y ↦ cR π R v * ⟪cR π R (y l) • s (y j), s (y l)⟫_ℝ)
        (fun z ↦ sum_mul_cR_mul_eq_zero π R hπ _)
        (fun u y z h ↦ by
          simp only [h l (Ne.symm (ne_of_mem_erase hm)), h j (Ne.symm hmj)]))]
    have h1 : ∑ y : Fin n → T, (∏ i, π (y i)) *
        ⟪cR π R (y l) • s (y j), cR π R (y l) • s (y j)⟫_ℝ =
          rewardVar π R * ∑ a, π a * ‖s a‖ ^ 2 := by
      have := sum_prod_smul_smul_apply π hπ (fun v ↦ cR π R v ^ 2) (fun v ↦ ‖s v‖ ^ 2) hlj
      simp only [smul_eq_mul] at this
      rw [show rewardVar π R = ∑ u, π u * cR π R u ^ 2 from rfl, ← this]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have h2 : ∑ y : Fin n → T, (∏ i, π (y i)) *
        ⟪cR π R (y l) • s (y j), cR π R (y j) • s (y l)⟫_ℝ = ‖C‖ ^ 2 := by
      have := sum_prod_mul_inner π hπ (fun v ↦ cR π R v • s v) (fun v ↦ cR π R v • s v)
        (Ne.symm hlj)
      rw [hC', real_inner_self_eq_norm_sq] at this
      rw [← this]
      refine sum_congr rfl fun y _ ↦ ?_
      simp only [real_inner_smul_left, real_inner_smul_right]
      ring
    rw [h1, h2]
    rfl
  have hWW : ∑ y : Fin n → T, (∏ k, π (y k)) * ‖W y‖ ^ 2 = n * (n - 1) * coefB π R s := by
    have hexp : ∀ y : Fin n → T, ‖W y‖ ^ 2 = ∑ j, ∑ l ∈ univ.erase j, ∑ k, ∑ m ∈ univ.erase k,
        ⟪cR π R (y l) • s (y j), cR π R (y m) • s (y k)⟫_ℝ := fun y ↦ by
      rw [← real_inner_self_eq_norm_sq]
      simp only [W, sum_inner]
      simp only [inner_sum]
    simp only [hexp, sum_mul_sum_comm]
    rw [sum_congr rfl fun j _ ↦ sum_congr rfl fun l hl ↦ hpair j l (ne_of_mem_erase hl)]
    simp only [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    ring
  -- the estimate
  calc ∑ y : Fin n → T, (∏ k, π (y k)) * ‖baselineEstimate R s y - C‖ ^ 2
      = ∑ y : Fin n → T, (α ^ 2 * ((∏ k, π (y k)) * ‖U y‖ ^ 2) -
          2 * α * β * ((∏ k, π (y k)) * ⟪U y, W y⟫_ℝ) +
            β ^ 2 * ((∏ k, π (y k)) * ‖W y‖ ^ 2)) := by
        refine sum_congr rfl fun y _ ↦ ?_
        rw [hCdef, baselineEstimate_sub π R s hn y, ← hCdef, norm_sub_sq_real, norm_smul,
          norm_smul, real_inner_smul_left, real_inner_smul_right, Real.norm_eq_abs,
          Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
        ring
    _ = α ^ 2 * (n * coefA π R s) - 2 * α * β * 0 + β ^ 2 * (n * (n - 1) * coefB π R s) := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hU, hUW, hWW]
    _ = coefA π R s / n + coefB π R s / (n * (n - 1)) := by
        simp only [α, β]
        field_simp
        ring

-- The estimate with the leave-one-out baseline is unbiased.
private theorem sum_prod_smul_baselineEstimate {n : ℕ} (hn : 2 ≤ n) (hπ : ∑ z, π z = 1)
    (hs : ∑ u, π u • s u = 0) :
    ∑ y : Fin n → T, (∏ k, π (y k)) • baselineEstimate R s y = ∑ u, π u • (R u • s u) := by
  set C := ∑ u, π u • (R u • s u) with hCdef
  have hC' := sum_smul_cR_smul π R s hs
  rw [← hCdef] at hC'
  have hu0 : ∑ u, π u • (cR π R u • s u - C) = 0 := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, hπ, one_smul, hC', sub_self]
  have hsplit : ∀ y : Fin n → T, baselineEstimate R s y =
      C + ((1 / (n : ℝ)) • ∑ j, (cR π R (y j) • s (y j) - C) -
        (1 / ((n : ℝ) * (n - 1))) • ∑ j, ∑ l ∈ univ.erase j, cR π R (y l) • s (y j)) := fun y ↦ by
    rw [hCdef, ← baselineEstimate_sub π R s hn y]
    abel
  have h1 : ∑ y : Fin n → T, (∏ k, π (y k)) • ((1 / (n : ℝ)) • ∑ j, (cR π R (y j) • s (y j) - C)) =
      0 := by
    have e : ∀ y : Fin n → T, (∏ k, π (y k)) • ((1 / (n : ℝ)) • ∑ j, (cR π R (y j) • s (y j) - C)) =
        (1 / (n : ℝ)) • ∑ j, (∏ k, π (y k)) • (cR π R (y j) • s (y j) - C) := fun y ↦ by
      rw [smul_comm, smul_sum]
    rw [sum_congr rfl fun y _ ↦ e y, ← smul_sum, sum_comm]
    rw [sum_congr rfl fun j _ ↦ sum_prod_smul_apply π hπ (fun u ↦ cR π R u • s u - C) j]
    simp only [hu0, sum_const_zero, smul_zero]
  have h2 : ∑ y : Fin n → T, (∏ k, π (y k)) • ((1 / ((n : ℝ) * (n - 1))) •
      ∑ j, ∑ l ∈ univ.erase j, cR π R (y l) • s (y j)) = 0 := by
    have e : ∀ y : Fin n → T, (∏ k, π (y k)) • ((1 / ((n : ℝ) * (n - 1))) •
        ∑ j, ∑ l ∈ univ.erase j, cR π R (y l) • s (y j)) =
          (1 / ((n : ℝ) * (n - 1))) • ∑ j, ∑ l ∈ univ.erase j,
            (∏ k, π (y k)) • (cR π R (y l) • s (y j)) := fun y ↦ by
      rw [smul_comm, smul_sum]
      simp only [smul_sum]
    rw [sum_congr rfl fun y _ ↦ e y, ← smul_sum, sum_comm]
    refine smul_eq_zero_of_right _ (sum_eq_zero fun j _ ↦ ?_)
    rw [sum_comm]
    refine sum_eq_zero fun l hl ↦ ?_
    rw [sum_prod_smul_smul_apply π hπ (cR π R) s (ne_of_mem_erase hl), hs, smul_zero]
  have e : ∀ y : Fin n → T, (∏ k, π (y k)) • baselineEstimate R s y =
      (∏ k, π (y k)) • C + ((∏ k, π (y k)) • ((1 / (n : ℝ)) • ∑ j, (cR π R (y j) • s (y j) - C)) -
        (∏ k, π (y k)) • ((1 / ((n : ℝ) * (n - 1))) •
          ∑ j, ∑ l ∈ univ.erase j, cR π R (y l) • s (y j))) := fun y ↦ by
    rw [hsplit y, smul_add, smul_sub]
  rw [sum_congr rfl fun y _ ↦ e y, sum_add_distrib, sum_sub_distrib, ← sum_smul,
    sum_prod_eq_one π hπ, one_smul, h1, h2, sub_zero, add_zero]

end Baseline

end Tuples

/-! ### Questions and rollouts -/

-- The weights of a question with its `N` rollouts add up to `1`.
private theorem sum_blockWeight {N : ℕ} (q : X → ℝ) (hq : ∑ x, q x = 1) (p : X → Y → ℝ)
    (hp : ∀ x, ∑ a, p x a = 1) :
    ∑ t : X × (Fin N → Y), q t.1 * ∏ j, p t.1 (t.2 j) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum, sum_prod_eq_one _ (hp _), mul_one, hq]

-- **Two stages.** For an estimate `f x y` computed from a question `x` and its rollouts `y`, the
-- mean over `M` questions has variance `(between + within) / M`, where `between` is the variance
-- over the questions of the conditional mean and `within` the mean conditional variance.
private theorem sum_sampleWeight_mul_norm_sq_two_stage {M N : ℕ} (hM : 1 ≤ M) (q : X → ℝ)
    (hq : ∑ x, q x = 1) (p : X → Y → ℝ) (hp : ∀ x, ∑ a, p x a = 1) (f : X → (Fin N → Y) → E)
    (m : X → E) (hm : ∀ x, ∑ y : Fin N → Y, (∏ j, p x (y j)) • f x y = m x) :
    ∑ b : Fin M → X × (Fin N → Y), sampleWeight q p b *
        ‖(1 / (M : ℝ)) • ∑ i, f (b i).1 (b i).2 - ∑ x, q x • m x‖ ^ 2 =
      (∑ x, q x * ‖m x - ∑ x', q x' • m x'‖ ^ 2 +
        ∑ x, q x * ∑ y : Fin N → Y, (∏ j, p x (y j)) * ‖f x y - m x‖ ^ 2) / M := by
  set w : X × (Fin N → Y) → ℝ := fun t ↦ q t.1 * ∏ j, p t.1 (t.2 j)
  have hw := sum_blockWeight (N := N) q hq p hp
  have hmean : ∑ t, w t • f t.1 t.2 = ∑ x, q x • m x := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ ↦ ?_
    simp only [w, mul_smul, ← smul_sum, hm]
  have h := sum_prod_mul_norm_sq_average w hw hM (fun t ↦ f t.1 t.2)
  rw [hmean] at h
  have hsw : ∀ b : Fin M → X × (Fin N → Y), sampleWeight q p b = ∏ k, w (b k) := fun _ ↦ rfl
  simp only [hsw]
  rw [h]
  congr 1
  rw [Fintype.sum_prod_type]
  simp only [w, mul_assoc, ← mul_sum]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  have hb := sum_mul_norm_sq_sub_eq (fun y : Fin N → Y ↦ ∏ j, p x (y j))
    (sum_prod_eq_one _ (hp x)) (f x) (∑ x', q x' • m x')
  rw [hm] at hb
  rw [hb]
  ring

/-! ### Inequalities between reals -/

-- With `N ≥ 1` rollouts per question and a fixed budget `M N`, `(V_b + V_w/N)/M` exceeds the value
-- `(V_b + V_w)/(M N)` of one rollout per question by `(N - 1) V_b / (M N)`.
private theorem sub_budget {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (Vb Vw : ℝ) :
    (Vb + Vw / N) / M - (Vb + Vw) / (M * N) = ((N : ℝ) - 1) * Vb / (M * N) := by
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  field_simp
  ring

-- The cost inequality `(√(c V_b) + √V_w)² ≤ (V_b + V_w/n)(c + n)` for `n > 0`.
private theorem sq_add_sqrt_le {Vb Vw c n : ℝ} (hVb : 0 ≤ Vb) (hVw : 0 ≤ Vw) (hc : 0 ≤ c)
    (hn : 0 < n) : (√(c * Vb) + √Vw) ^ 2 ≤ (Vb + Vw / n) * (c + n) := by
  obtain ⟨a, ha, rfl⟩ : ∃ a, 0 ≤ a ∧ c = a ^ 2 := ⟨√c, Real.sqrt_nonneg c, (Real.sq_sqrt hc).symm⟩
  obtain ⟨u, hu, rfl⟩ : ∃ u, 0 ≤ u ∧ Vb = u ^ 2 :=
    ⟨√Vb, Real.sqrt_nonneg Vb, (Real.sq_sqrt hVb).symm⟩
  obtain ⟨v, hv, rfl⟩ : ∃ v, 0 ≤ v ∧ Vw = v ^ 2 :=
    ⟨√Vw, Real.sqrt_nonneg Vw, (Real.sq_sqrt hVw).symm⟩
  rw [show a ^ 2 * u ^ 2 = (a * u) ^ 2 by ring, Real.sqrt_sq (mul_nonneg ha hu), Real.sqrt_sq hv,
    show (u ^ 2 + v ^ 2 / n) * (a ^ 2 + n) = (u ^ 2 * n + v ^ 2) * (a ^ 2 + n) / n by
      field_simp, le_div_iff₀ hn]
  nlinarith [sq_nonneg (u * n - a * v)]

-- Equality in the cost inequality at `n = √(c V_w / V_b)`.
private theorem sq_add_sqrt_eq {Vb Vw c : ℝ} (hc : 0 < c) (hVb : 0 < Vb) (hVw : 0 < Vw) :
    0 < √(c * Vw / Vb) ∧
      (Vb + Vw / √(c * Vw / Vb)) * (c + √(c * Vw / Vb)) = (√(c * Vb) + √Vw) ^ 2 := by
  obtain ⟨a, ha, rfl⟩ : ∃ a, 0 < a ∧ c = a ^ 2 :=
    ⟨√c, Real.sqrt_pos.2 hc, (Real.sq_sqrt hc.le).symm⟩
  obtain ⟨u, hu, rfl⟩ : ∃ u, 0 < u ∧ Vb = u ^ 2 :=
    ⟨√Vb, Real.sqrt_pos.2 hVb, (Real.sq_sqrt hVb.le).symm⟩
  obtain ⟨v, hv, rfl⟩ : ∃ v, 0 < v ∧ Vw = v ^ 2 :=
    ⟨√Vw, Real.sqrt_pos.2 hVw, (Real.sq_sqrt hVw.le).symm⟩
  have h1 : √(a ^ 2 * v ^ 2 / u ^ 2) = a * v / u := by
    rw [show a ^ 2 * v ^ 2 / u ^ 2 = (a * v / u) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have h2 : √(a ^ 2 * u ^ 2) = a * u := by
    rw [show a ^ 2 * u ^ 2 = (a * u) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  rw [h1, h2, Real.sqrt_sq hv.le]
  refine ⟨by positivity, ?_⟩
  field_simp

-- The baseline inequality `V + 2 √(B V) ≤ n V + B/(n - 1)` for `n > 1`.
private theorem add_two_sqrt_le {V B n : ℝ} (hV : 0 ≤ V) (hB : 0 ≤ B) (hn : 1 < n) :
    V + 2 * √(B * V) ≤ n * V + B / (n - 1) := by
  have ht : 0 < n - 1 := by linarith
  obtain ⟨v, hv, rfl⟩ : ∃ v, 0 ≤ v ∧ V = v ^ 2 := ⟨√V, Real.sqrt_nonneg V, (Real.sq_sqrt hV).symm⟩
  obtain ⟨β, hβ, rfl⟩ : ∃ β, 0 ≤ β ∧ B = β ^ 2 :=
    ⟨√B, Real.sqrt_nonneg B, (Real.sq_sqrt hB).symm⟩
  rw [show β ^ 2 * v ^ 2 = (β * v) ^ 2 by ring, Real.sqrt_sq (mul_nonneg hβ hv),
    show n * v ^ 2 + β ^ 2 / (n - 1) = (n * v ^ 2 * (n - 1) + β ^ 2) / (n - 1) by
      field_simp, le_div_iff₀ ht]
  nlinarith [sq_nonneg (v * (n - 1) - β)]

-- Equality in the baseline inequality at `n = 1 + √(B / V)`.
private theorem add_two_sqrt_eq {V B : ℝ} (hV : 0 < V) (hB : 0 < B) :
    1 < 1 + √(B / V) ∧ (1 + √(B / V)) * V + B / √(B / V) = V + 2 * √(B * V) := by
  obtain ⟨v, hv, rfl⟩ : ∃ v, 0 < v ∧ V = v ^ 2 :=
    ⟨√V, Real.sqrt_pos.2 hV, (Real.sq_sqrt hV.le).symm⟩
  obtain ⟨β, hβ, rfl⟩ : ∃ β, 0 < β ∧ B = β ^ 2 :=
    ⟨√B, Real.sqrt_pos.2 hB, (Real.sq_sqrt hB.le).symm⟩
  have h1 : √(β ^ 2 / v ^ 2) = β / v := by
    rw [← div_pow]
    exact Real.sqrt_sq (by positivity)
  have h2 : √(β ^ 2 * v ^ 2) = β * v := by
    rw [← mul_pow]
    exact Real.sqrt_sq (by positivity)
  rw [h1, h2]
  refine ⟨by have : 0 < β / v := by positivity
             linarith, ?_⟩
  field_simp
  ring

/-- **Variance of the plain average for $M \ge 1$ independent questions with $N \ge 1$ conditionally
independent rollouts each under common sampling laws; with free questions, one rollout per question
minimizes variance at fixed rollout budget.** Let $X$ be a finite set of questions with weights
$q(x)$ of sum $1$, and for each question $x$ let $p(x, \cdot)$ be weights of sum $1$ on a finite set
$Y$ of rollouts; let $g(x, a)$ be a vector of a real inner product space, the gradient estimate
given by the rollout $a$ of the question $x$. For $M \ge 1$ and $N \ge 1$, give each sample of
questions $x_i$ and rollouts $y_{i,j}$ weight $\prod_i \bigl(q(x_i) \prod_j p(x_i, y_{i,j})\bigr)$.
Expectations and variances denote weighted sums even for signed weights. For nonnegative weights
this samples independent groups, each drawing a question with law $q$ and then independent rollouts
with law $p(x_i, \cdot)$. Let $$\hat g = \frac{1}{MN} \sum_{i=1}^{M} \sum_{j=1}^{N} g(x_i, y_{i,j}),
\qquad m(x) = \sum_a p(x, a)\, g(x, a), \qquad \mu = \sum_x q(x)\, m(x),$$ and let $V_b = \sum_x
q(x) \lVert m(x) - \mu \rVert^2$ be the variance between questions and $V_w = \sum_x q(x) \sum_a
p(x, a) \lVert g(x, a) - m(x) \rVert^2$ the variance within a question. Then:

1. $\mathbb E \lVert \hat g - \mu \rVert^2 = (V_b + V_w/N)/M$;
2. if the weights $q$ are nonnegative, $(V_b + V_w)/(MN) \le (V_b + V_w/N)/M$: at the budget of
   $MN$ rollouts, $MN$ questions with one rollout each give a variance at most that of $M$
   questions with $N$ rollouts each;
3. if $V_b > 0$ and $N \ge 2$, this inequality is strict;
4. if all weights are nonnegative, then for every $c \ge 0$ and every real $n > 0$,
   $$\bigl(\sqrt{c V_b} + \sqrt{V_w}\bigr)^2 \le (V_b + V_w/n)(c + n);$$
   for $n = N$ the right side is the variance of item 1 times the cost $M(c + N)$ of the sample
   when a question costs $c$ and a rollout costs $1$;
5. if $c > 0$, $V_b > 0$ and $V_w > 0$, then $n = \sqrt{c V_w / V_b}$ is positive and gives equality
   in item 4.

Source: items 1, 4 and 5 are known: the variance of the mean of a two-stage sample, with $M$ units
drawn first and $N$ subunits drawn in each, and the number of subunits that minimizes the variance
times a linear cost, are classical in sampling theory; see W. G. Cochran, *Sampling Techniques*,
Wiley (not read; unverified). Derived here: items 2 and 3 and the statement for vectors of an inner
product space, with their proofs. -/
theorem sum_sampleWeight_mul_norm_sq_sub {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (q : X → ℝ)
    (hq : ∑ x, q x = 1) (p : X → Y → ℝ) (hp : ∀ x, ∑ a, p x a = 1) (g : X → Y → E) :
    ∑ b : Fin M → X × (Fin N → Y), sampleWeight q p b *
        ‖(1 / ((M : ℝ) * N)) • ∑ i, ∑ j, g (b i).1 ((b i).2 j) - totalMean q p g‖ ^ 2 =
      (betweenVar q p g + withinVar q p g / N) / M ∧
    ((∀ x, 0 ≤ q x) → (betweenVar q p g + withinVar q p g) / (M * N) ≤
      (betweenVar q p g + withinVar q p g / N) / M) ∧
    (0 < betweenVar q p g → 2 ≤ N → (betweenVar q p g + withinVar q p g) / (M * N) <
      (betweenVar q p g + withinVar q p g / N) / M) ∧
    ((∀ x, 0 ≤ q x) → (∀ x a, 0 ≤ p x a) → ∀ c n : ℝ, 0 ≤ c → 0 < n →
      (√(c * betweenVar q p g) + √(withinVar q p g)) ^ 2 ≤
        (betweenVar q p g + withinVar q p g / n) * (c + n)) ∧
    (∀ c : ℝ, 0 < c → 0 < betweenVar q p g → 0 < withinVar q p g →
      0 < √(c * withinVar q p g / betweenVar q p g) ∧
      (betweenVar q p g + withinVar q p g / √(c * withinVar q p g / betweenVar q p g)) *
          (c + √(c * withinVar q p g / betweenVar q p g)) =
        (√(c * betweenVar q p g) + √(withinVar q p g)) ^ 2) := by
  have hVb0 : (∀ x, 0 ≤ q x) → 0 ≤ betweenVar q p g := fun hq0 ↦
    sum_nonneg fun x _ ↦ mul_nonneg (hq0 x) (sq_nonneg _)
  have hVw0 : (∀ x, 0 ≤ q x) → (∀ x a, 0 ≤ p x a) → 0 ≤ withinVar q p g := fun hq0 hp0 ↦
    sum_nonneg fun x _ ↦ mul_nonneg (hq0 x) (sum_nonneg fun a _ ↦ mul_nonneg (hp0 x a)
      (sq_nonneg _))
  have hMN : (0 : ℝ) < M * N := by
    have : (0 : ℝ) < M := by exact_mod_cast hM
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  refine ⟨?_, fun hq0 ↦ ?_, fun hVb hN2 ↦ ?_, fun hq0 hp0 c n hc hn ↦
    sq_add_sqrt_le (hVb0 hq0) (hVw0 hq0 hp0) hc hn, fun c hc hVb hVw ↦ sq_add_sqrt_eq hc hVb hVw⟩
  · have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    have hm : ∀ x, ∑ y : Fin N → Y, (∏ j, p x (y j)) • ((1 / (N : ℝ)) • ∑ j, g x (y j)) =
        condMean p g x := fun x ↦ sum_prod_smul_average (p x) (hp x) hN (g x)
    have h := sum_sampleWeight_mul_norm_sq_two_stage hM q hq p hp
      (fun x y ↦ (1 / (N : ℝ)) • ∑ j, g x (y j)) (condMean p g) hm
    have hrw : ∀ b : Fin M → X × (Fin N → Y),
        (1 / ((M : ℝ) * N)) • ∑ i, ∑ j, g (b i).1 ((b i).2 j) =
          (1 / (M : ℝ)) • ∑ i, (1 / (N : ℝ)) • ∑ j, g (b i).1 ((b i).2 j) := fun b ↦ by
      rw [← smul_sum, smul_smul, one_div_mul_one_div]
    have hw : ∀ x, ∑ y : Fin N → Y, (∏ j, p x (y j)) *
        ‖(1 / (N : ℝ)) • ∑ j, g x (y j) - condMean p g x‖ ^ 2 =
          (∑ a, p x a * ‖g x a - condMean p g x‖ ^ 2) / N := fun x ↦
      sum_prod_mul_norm_sq_average (p x) (hp x) hN (g x)
    simp only [hw] at h
    simp only [hrw, totalMean, betweenVar, withinVar]
    rw [h, sum_div]
    congr 2
    exact sum_congr rfl fun x _ ↦ by ring
  · have h := sub_budget hM hN (betweenVar q p g) (withinVar q p g)
    have : 0 ≤ ((N : ℝ) - 1) * betweenVar q p g / (M * N) := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      exact div_nonneg (mul_nonneg (by linarith) (hVb0 hq0)) hMN.le
    linarith
  · have h := sub_budget hM hN (betweenVar q p g) (withinVar q p g)
    have : 0 < ((N : ℝ) - 1) * betweenVar q p g / (M * N) := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
      exact div_pos (mul_pos (by linarith) hVb) hMN
    linarith

/-- **Variance with a leave-one-out baseline for $M \ge 1$ independent questions, $N \ge 2$
conditionally independent rollouts each and conditionally mean-zero vectors under common sampling
laws.** Let $X$ be a finite set of questions with weights $q(x)$ of sum $1$, and for each question
$x$ let $p(x, \cdot)$ be weights of sum $1$ on a finite set $Y$ of rollouts, with a reward $R(x, a)$
and a vector $s(x, a)$ of a real inner product space, of mean $\sum_a p(x, a)\, s(x, a) = 0$. For $N
\ge 2$ rollouts $y_1, \dots, y_N$ of a question $x$, the estimate with the leave-one-out baseline is
$$\hat g_x = \frac{1}{N} \sum_{j=1}^{N} \Bigl(R(x, y_j) - \frac{1}{N-1} \sum_{l \ne j} R(x,
y_l)\Bigr) s(x, y_j).$$ Let $\bar r(x) = \sum_a p(x, a) R(x, a)$, $C(x) = \sum_a p(x, a) R(x, a)\,
s(x, a)$, $\operatorname{Var}(x) = \sum_a p(x, a) (R(x, a) - \bar r(x))^2$, $$A(x) = \sum_a p(x, a)
\bigl\lVert (R(x, a) - \bar r(x))\, s(x, a) - C(x) \bigr\rVert^2, \qquad B(x) =
\operatorname{Var}(x) \sum_a p(x, a) \lVert s(x, a) \rVert^2 + \lVert C(x) \rVert^2.$$ Over the
questions, let $\hat C = \sum_x q(x) C(x)$, let $V' = \sum_x q(x) \lVert C(x) - \hat C \rVert^2$ be
the variance between questions, and let $\bar A = \sum_x q(x) A(x)$ and $\bar B = \sum_x q(x) B(x)$
be the mean coefficients within a question. For $M \ge 1$, expectations and variances denote
weighted sums, even for signed weights. The sample weight is $\prod_i \bigl(q(x_i) \prod_j
p(x_i,y_{i,j})\bigr)$ for questions $x_i$ and rollouts $y_{i,j}$. For nonnegative weights this
samples independent groups, each drawing a question with law $q$ and then independent rollouts with
law $p(x_i, \cdot)$. Then:

1. for each question $x$, under the product weights $\prod_j p(x,y_j)$, $\mathbb E\, \hat g_x =
   C(x)$;
2. $\mathbb E \lVert \hat g_x - C(x) \rVert^2 = A(x)/N + B(x)/(N(N-1))$;
3. for $M$ questions, the mean $\frac1M \sum_i \hat g_{x_i}$ of their estimates satisfies
   $$\mathbb E \Bigl\lVert \frac1M \sum_i \hat g_{x_i} - \hat C \Bigr\rVert^2
     = \frac{V' + \bar A/N + \bar B/(N(N-1))}{M} = \frac{N V' + \bar A + \bar B/(N - 1)}{MN},$$
   whose numerator at the budget $MN$ depends on $N$ through $N V' + \bar B/(N - 1)$;
4. if all weights are nonnegative, then for every real $n > 1$,
   $V' + 2\sqrt{\bar B V'} \le n V' + \bar B/(n - 1)$;
5. if $V' > 0$ and $\bar B > 0$, then $n = 1 + \sqrt{\bar B / V'}$ is larger than $1$ and gives
   equality in item 4.

Source: the leave-one-out baseline is that of [W. Kool, H. van Hoof and M. Welling, *Buy 4 REINFORCE
Samples, Get a Baseline for Free!*][kool2019buy] (not read; unverified), who also show that the
estimate is unbiased when $s$ is the gradient of the log-probability. Derived here: item 1 for every
vector $s$ of mean $0$ and items 2 to 5, with their proofs. -/
theorem sum_sampleWeight_mul_norm_sq_baselineEstimate_sub {M N : ℕ} (hM : 1 ≤ M) (hN : 2 ≤ N)
    (q : X → ℝ) (hq : ∑ x, q x = 1) (p : X → Y → ℝ) (hp : ∀ x, ∑ a, p x a = 1)
    (R : X → Y → ℝ) (s : X → Y → E) (hs : ∀ x, ∑ a, p x a • s x a = 0) :
    (∀ x, ∑ y : Fin N → Y, (∏ j, p x (y j)) • baselineEstimate (R x) (s x) y =
      condMean p (fun x a ↦ R x a • s x a) x) ∧
    (∀ x, ∑ y : Fin N → Y, (∏ j, p x (y j)) *
        ‖baselineEstimate (R x) (s x) y - condMean p (fun x a ↦ R x a • s x a) x‖ ^ 2 =
      coefA (p x) (R x) (s x) / N + coefB (p x) (R x) (s x) / (N * (N - 1))) ∧
    (∑ b : Fin M → X × (Fin N → Y), sampleWeight q p b *
        ‖(1 / (M : ℝ)) • ∑ i, baselineEstimate (R (b i).1) (s (b i).1) (b i).2 -
          totalMean q p (fun x a ↦ R x a • s x a)‖ ^ 2 =
      (betweenVar q p (fun x a ↦ R x a • s x a) + meanCoefA q p R s / N +
        meanCoefB q p R s / (N * (N - 1))) / M ∧
    (betweenVar q p (fun x a ↦ R x a • s x a) + meanCoefA q p R s / N +
        meanCoefB q p R s / (N * (N - 1))) / M =
      (N * betweenVar q p (fun x a ↦ R x a • s x a) + meanCoefA q p R s +
        meanCoefB q p R s / (N - 1)) / (M * N)) ∧
    ((∀ x, 0 ≤ q x) → (∀ x a, 0 ≤ p x a) → ∀ n : ℝ, 1 < n →
      betweenVar q p (fun x a ↦ R x a • s x a) +
          2 * √(meanCoefB q p R s * betweenVar q p (fun x a ↦ R x a • s x a)) ≤
        n * betweenVar q p (fun x a ↦ R x a • s x a) + meanCoefB q p R s / (n - 1)) ∧
    (0 < betweenVar q p (fun x a ↦ R x a • s x a) → 0 < meanCoefB q p R s →
      1 < 1 + √(meanCoefB q p R s / betweenVar q p (fun x a ↦ R x a • s x a)) ∧
      (1 + √(meanCoefB q p R s / betweenVar q p (fun x a ↦ R x a • s x a))) *
          betweenVar q p (fun x a ↦ R x a • s x a) +
        meanCoefB q p R s / √(meanCoefB q p R s / betweenVar q p (fun x a ↦ R x a • s x a)) =
      betweenVar q p (fun x a ↦ R x a • s x a) +
        2 * √(meanCoefB q p R s * betweenVar q p (fun x a ↦ R x a • s x a))) := by
  have hmean : ∀ x, ∑ y : Fin N → Y, (∏ j, p x (y j)) • baselineEstimate (R x) (s x) y =
      condMean p (fun x a ↦ R x a • s x a) x := fun x ↦
    sum_prod_smul_baselineEstimate (p x) (R x) (s x) hN (hp x) (hs x)
  have hvar : ∀ x, ∑ y : Fin N → Y, (∏ j, p x (y j)) *
      ‖baselineEstimate (R x) (s x) y - condMean p (fun x a ↦ R x a • s x a) x‖ ^ 2 =
        coefA (p x) (R x) (s x) / N + coefB (p x) (R x) (s x) / (N * (N - 1)) := fun x ↦
    sum_prod_mul_norm_sq_baselineEstimate_sub (p x) (R x) (s x) hN (hp x) (hs x)
  have hVb0 : (∀ x, 0 ≤ q x) → 0 ≤ betweenVar q p (fun x a ↦ R x a • s x a) := fun hq0 ↦
    sum_nonneg fun x _ ↦ mul_nonneg (hq0 x) (sq_nonneg _)
  have hB0 : (∀ x, 0 ≤ q x) → (∀ x a, 0 ≤ p x a) → 0 ≤ meanCoefB q p R s := fun hq0 hp0 ↦
    sum_nonneg fun x _ ↦ mul_nonneg (hq0 x) (add_nonneg (mul_nonneg
      (sum_nonneg fun a _ ↦ mul_nonneg (hp0 x a) (sq_nonneg _))
      (sum_nonneg fun a _ ↦ mul_nonneg (hp0 x a) (sq_nonneg _))) (sq_nonneg _))
  refine ⟨hmean, hvar, ⟨?_, ?_⟩, fun hq0 hp0 n hn ↦ add_two_sqrt_le (hVb0 hq0) (hB0 hq0 hp0) hn,
    fun hV hB ↦ add_two_sqrt_eq hV hB⟩
  · have h := sum_sampleWeight_mul_norm_sq_two_stage hM q hq p hp
      (fun x y ↦ baselineEstimate (R x) (s x) y) (condMean p (fun x a ↦ R x a • s x a)) hmean
    simp only [hvar] at h
    simp only [totalMean, betweenVar, meanCoefA, meanCoefB]
    rw [h]
    congr 1
    simp only [mul_add, sum_add_distrib, sum_div, add_assoc]
    congr 2
    · exact sum_congr rfl fun x _ ↦ by ring
    · exact sum_congr rfl fun x _ ↦ by ring
  · have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have hN1 : (N : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    field_simp

end Cslib.MachineLearning.VerifiableRewards.RolloutsPerQuestion
