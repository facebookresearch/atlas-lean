/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.LinearBandit.EllipticalPotential
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef

/-!
# Stochastic linear bandits and the LinUCB policy

This module defines the stochastic linear bandit of Lattimore and Szepesvári, *Bandit Algorithms*,
Section 19.2, with the conditionally 1-sub-Gaussian noise of their Eq. (20.4), and the LinUCB
policy of their Section 19.2, and proves their Theorem 19.2 on the event that the parameter lies in
every confidence set.

## Main definitions

* `IsStochasticLinearBandit`: actions and rewards on a probability space form a stochastic linear
  bandit.
* `IsLinUCB`: actions and rewards follow LinUCB with given confidence sets.
* `LinUCB.gram`, `LinUCB.estimate`, `LinUCB.ellipsoid`, `LinUCB.ucb`: the Gram matrix, the vector
  `θ̂_t = V_t⁻¹ ∑_{s=1}^t x_s a_s` (the regularized least-squares estimate when `λ ≥ 0` and `V_t` is
  invertible), the confidence ellipsoid and the upper confidence bound of LinUCB.

## Main statements

* `IsLinUCB.regret_le`: the regret of LinUCB when the confidence sets contain the parameter.

## Implementation notes

The proof of `IsLinUCB.regret_le` bounds each round with the Cauchy–Schwarz inequality for the
inner product that a positive definite matrix induces (`Matrix.toInnerProductSpace`), sums the
rounds with the Cauchy–Schwarz inequality for sums (`sq_sum_le_card_mul_sum_sq`), and concludes with
the elliptical potential lemma (`elliptical_potential_lemma`).

## Conventions

Vectors of `ℝ^d` are functions `Fin d → ℝ`, with the inner product `⬝ᵥ`. Rounds are numbered from
`1`, as in the source: a sequence `a : ℕ → Fin d → ℝ` of actions uses `a 1, …, a n`, and its value
at `0` is never read. The Gram matrix of the actions is `ellipticalGram` from
`CSLibExt.MachineLearning.LinearBandit.EllipticalPotential`, applied to the actions renumbered
from `0`.

## References

* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (author
  copy), Section 19.2 (pp. 240–242), Section 19.3 (pp. 243–245) and Section 20.1 (p. 256).
  <https://tor-lattimore.com/downloads/book/book.pdf>
-/

@[expose] public section

open MeasureTheory Finset
open scoped Matrix

namespace Cslib.MachineLearning.LinearBandit

variable {d : ℕ}

/-- **Stochastic linear bandit.** Let $d$ and $n$ be natural numbers, let
$\theta^* \in \mathbb{R}^d$, and let $\mathcal{A}_1, \dots, \mathcal{A}_n \subseteq \mathbb{R}^d$.
A *stochastic linear bandit* with parameter $\theta^*$, horizon $n$ and action sets
$\mathcal{A}_1, \dots, \mathcal{A}_n$ consists of a probability measure $\mathbb{P}$ on a set
$\Omega$ with a σ-algebra and, for each round $t = 1, \dots, n$, an action
$A_t \colon \Omega \to \mathbb{R}^d$ and a reward $X_t \colon \Omega \to \mathbb{R}$, both
measurable for the Borel σ-algebras, such that for every $t \le n$:

1. $A_t(\omega) \in \mathcal{A}_t$ for every $\omega \in \Omega$;
2. the noise $\eta_t = X_t - \langle \theta^*, A_t \rangle$ is conditionally $1$-sub-Gaussian given
   the earlier actions and rewards and the action of round $t$: for every $\alpha \in \mathbb{R}$,
   the function $e^{\alpha \eta_t}$ is integrable for $\mathbb{P}$ and
   $\int_B e^{\alpha \eta_t} \, d\mathbb{P} \le e^{\alpha^2 / 2} \, \mathbb{P}(B)$ for every event
   $B = \{(A_1, X_1, \dots, A_{t-1}, X_{t-1}, A_t) \in S\}$ with $S$ a Borel subset of
   $(\mathbb{R}^d \times \mathbb{R})^{t-1} \times \mathbb{R}^d$.

Here $\langle \cdot, \cdot \rangle$ is the standard inner product of $\mathbb{R}^d$, the integral
is the Bochner integral and $e^x$ is the exponential.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020
(author copy), Section 19.2 (p. 240), the model $X_t = \langle \theta^*, A_t \rangle + \eta_t$, and
Section 20.1 (p. 256), the conditionally 1-subgaussian noise of Eq. (20.4).
<https://tor-lattimore.com/downloads/book/book.pdf> -/
structure IsStochasticLinearBandit {Ω : Type*} [MeasurableSpace Ω] (n : ℕ) (θ : Fin d → ℝ)
    (𝒜 : ℕ → Set (Fin d → ℝ)) (P : Measure Ω) (A : ℕ → Ω → Fin d → ℝ) (X : ℕ → Ω → ℝ) :
    Prop where
  isProbabilityMeasure : IsProbabilityMeasure P
  measurable_action : ∀ t ∈ Finset.Icc 1 n, Measurable (A t)
  measurable_reward : ∀ t ∈ Finset.Icc 1 n, Measurable (X t)
  mem_action : ∀ t ∈ Finset.Icc 1 n, ∀ ω, A t ω ∈ 𝒜 t
  integrable_exp : ∀ t ∈ Finset.Icc 1 n, ∀ α : ℝ,
    Integrable (fun ω ↦ Real.exp (α * (X t ω - θ ⬝ᵥ A t ω))) P
  setIntegral_exp_le : ∀ t ∈ Finset.Icc 1 n, ∀ α : ℝ,
    ∀ S : Set ((Fin (t - 1) → (Fin d → ℝ) × ℝ) × (Fin d → ℝ)), MeasurableSet S →
      ∫ ω in (fun ω ↦ ((fun i : Fin (t - 1) ↦ (A (i + 1) ω, X (i + 1) ω)), A t ω)) ⁻¹' S,
          Real.exp (α * (X t ω - θ ⬝ᵥ A t ω)) ∂P ≤
        Real.exp (α ^ 2 / 2) *
          P.real ((fun ω ↦ ((fun i : Fin (t - 1) ↦ (A (i + 1) ω, X (i + 1) ω)), A t ω)) ⁻¹' S)

namespace LinUCB

/- The Gram matrix `V_t = λ I + ∑_{s=1}^t a_s a_sᵀ` of the actions `a_1, …, a_t`, for a real
number `λ`: the Gram matrix `ellipticalGram` from `λ I` of the actions renumbered from `0`. -/
noncomputable def gram (lam : ℝ) (a : ℕ → Fin d → ℝ) (t : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  ellipticalGram (lam • 1) (fun k ↦ a (k + 1)) t

/- The vector `θ̂_t = V_t⁻¹ ∑_{s=1}^t x_s a_s` for a real number `λ`, actions `a` and rewards `x`,
where `V_t⁻¹` is the inverse of the Gram matrix `V_t`, taken to be `0` when `V_t` is singular. For
`λ ≥ 0` and `V_t` invertible, it is the regularized least-squares estimate of the source's
Eq. (19.4), as its Eq. (19.5) states. -/
noncomputable def estimate (lam : ℝ) (a : ℕ → Fin d → ℝ) (x : ℕ → ℝ) (t : ℕ) : Fin d → ℝ :=
  (gram lam a t)⁻¹ *ᵥ ∑ s ∈ Finset.Icc 1 t, x s • a s

/- The confidence ellipsoid
`E_t = {θ : (θ - θ̂_{t-1})ᵀ V_{t-1} (θ - θ̂_{t-1}) ≤ β_t}` of round `t`, for a real number `λ`,
real numbers `β`, actions `a` and rewards `x`. -/
def ellipsoid (lam : ℝ) (β : ℕ → ℝ) (a : ℕ → Fin d → ℝ) (x : ℕ → ℝ) (t : ℕ) :
    Set (Fin d → ℝ) :=
  {θ | (θ - estimate lam a x (t - 1)) ⬝ᵥ (gram lam a (t - 1) *ᵥ (θ - estimate lam a x (t - 1))) ≤
    β t}

/- The upper confidence bound `UCB(b) = sup_{θ ∈ C} ⟨θ, b⟩` of a vector `b` for a set `C`, the
supremum of these values in `ℝ`, taken to be `0` when they are unbounded above or `C` is empty. -/
noncomputable def ucb (C : Set (Fin d → ℝ)) (b : Fin d → ℝ) : ℝ :=
  sSup ((fun θ ↦ θ ⬝ᵥ b) '' C)

end LinUCB

/-- **The LinUCB policy.** Let $d$ and $n$ be natural numbers, let $\lambda$ and
$\beta_1, \dots, \beta_n$ be real numbers, and let
$\mathcal{A}_1, \dots, \mathcal{A}_n \subseteq \mathbb{R}^d$. For actions
$a_1, \dots, a_n \in \mathbb{R}^d$ and rewards $x_1, \dots, x_n \in \mathbb{R}$, let, for
$0 \le t \le n$,

$$V_t = \lambda I + \sum_{s=1}^t a_s a_s^{\mathsf T}, \qquad
\hat\theta_t = V_t^{-1} \sum_{s=1}^t x_s a_s,$$

the Gram matrix of the first $t$ actions, from $V_0 = \lambda I$, and a vector $\hat\theta_t$,
where $V_t^{-1}$ is the inverse of $V_t$, taken to be $0$ when $V_t$ is singular, and, for
$1 \le t \le n$,

$$E_t = \big\{\theta \in \mathbb{R}^d : (\theta - \hat\theta_{t-1})^{\mathsf T} V_{t-1}
(\theta - \hat\theta_{t-1}) \le \beta_t\big\}.$$

For sets $C_1, \dots, C_n \subseteq \mathbb{R}^d$, the actions *follow LinUCB with the confidence
sets* $C_1, \dots, C_n$ when, for every $t \le n$, the set $C_t$ is a nonempty subset of $E_t$,
$a_t \in \mathcal{A}_t$, and

$$\mathrm{UCB}_t(a) \le \mathrm{UCB}_t(a_t) \quad \text{for every } a \in \mathcal{A}_t, \qquad
\text{where } \mathrm{UCB}_t(a) = \sup_{\theta \in C_t} \langle \theta, a \rangle,$$

the supremum in $\mathbb{R}$, taken to be $0$ when these values are unbounded above.

This definition extends the rule of the source's Section 19.2, which takes $\lambda \ge 0$ with the
Gram matrices $V_0, \dots, V_{n-1}$ invertible, real numbers $1 \le \beta_1 \le \dots \le \beta_n$,
and closed confidence sets built from the earlier actions and rewards, so that each
$\mathrm{UCB}_t(a)$ is a maximum. Here $\lambda$, the $\beta_t$ and the sets $C_t$ are arbitrary,
and the two conventions make the definition total; for $\lambda > 0$,
$1 \le \beta_1 \le \dots \le \beta_n$ and such confidence sets, it is the source's rule. For
$\lambda \ge 0$ and $V_t$ invertible, $\hat\theta_t$ is the source's regularized least-squares
estimate, the minimizer in its Eq. (19.4), which its Eq. (19.5) gives as $V_t^{-1} \sum_{s=1}^t
x_s a_s$.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020
(author copy), Section 19.2, Eqs. (19.2) and (19.3) (p. 241) and Eqs. (19.4)–(19.7) (p. 242).
<https://tor-lattimore.com/downloads/book/book.pdf> -/
def IsLinUCB (lam : ℝ) (β : ℕ → ℝ) (𝒜 C : ℕ → Set (Fin d → ℝ)) (n : ℕ) (a : ℕ → Fin d → ℝ)
    (x : ℕ → ℝ) : Prop :=
  ∀ t ∈ Finset.Icc 1 n, (C t).Nonempty ∧ C t ⊆ LinUCB.ellipsoid lam β a x t ∧ a t ∈ 𝒜 t ∧
    ∀ b ∈ 𝒜 t, LinUCB.ucb (C t) b ≤ LinUCB.ucb (C t) (a t)

/- The Cauchy–Schwarz inequality for the inner product `(x, y) ↦ xᵀ M y` of a positive
semidefinite matrix `M`: `(xᵀ M y)² ≤ (xᵀ M x) (yᵀ M y)`. -/
private theorem sq_dotProduct_mulVec_le {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef)
    (x y : Fin d → ℝ) :
    (x ⬝ᵥ (M *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ (M *ᵥ x)) * (y ⬝ᵥ (M *ᵥ y)) := by
  let _ := M.toSeminormedAddCommGroup hM
  let _ := M.toInnerProductSpace hM
  have h := real_inner_mul_inner_self_le x y
  change ((M *ᵥ y) ⬝ᵥ star x) * ((M *ᵥ y) ⬝ᵥ star x) ≤
    ((M *ᵥ x) ⬝ᵥ star x) * ((M *ᵥ y) ⬝ᵥ star y) at h
  simp only [star_trivial, dotProduct_comm (M *ᵥ _) _] at h
  nlinarith

/- For a positive definite matrix `V`, `⟨u, b⟩ ≤ (uᵀ V u)^{1/2} (bᵀ V⁻¹ b)^{1/2}`. -/
private theorem dotProduct_le_sqrt_mul_sqrt {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef)
    (u b : Fin d → ℝ) :
    u ⬝ᵥ b ≤ √(u ⬝ᵥ (V *ᵥ u)) * √(b ⬝ᵥ (V⁻¹ *ᵥ b)) := by
  have hunit : IsUnit V.det := isUnit_iff_ne_zero.mpr hV.det_pos.ne'
  have hVw : V *ᵥ (V⁻¹ *ᵥ b) = b := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have h := sq_dotProduct_mulVec_le hV.posSemidef u (V⁻¹ *ᵥ b)
  rw [hVw, dotProduct_comm (V⁻¹ *ᵥ b) b] at h
  have hA : 0 ≤ u ⬝ᵥ (V *ᵥ u) := by simpa using hV.posSemidef.dotProduct_mulVec_nonneg u
  rw [← Real.sqrt_mul hA]
  exact (le_abs_self _).trans (Real.abs_le_sqrt h)

/- For `λ > 0`, the Gram matrix `V_t = λ I + ∑_{s=1}^t a_s a_sᵀ` is positive definite. -/
private theorem posDef_gram {lam : ℝ} (hlam : 0 < lam) (a : ℕ → Fin d → ℝ) (t : ℕ) :
    (LinUCB.gram lam a t).PosDef :=
  ellipticalGram_posDef (Matrix.PosDef.one.smul hlam) _ _

/- For `λ > 0` and two points `θ, θ'` of the ellipsoid `E_t`, every vector `b` satisfies
`⟨θ - θ', b⟩ ≤ 2 β_t^{1/2} (bᵀ V_{t-1}⁻¹ b)^{1/2}`. -/
private theorem sub_dotProduct_le_of_mem_ellipsoid {lam : ℝ} (hlam : 0 < lam) {β : ℕ → ℝ}
    {a : ℕ → Fin d → ℝ} {x : ℕ → ℝ} {t : ℕ} {θ θ' : Fin d → ℝ}
    (hθ : θ ∈ LinUCB.ellipsoid lam β a x t) (hθ' : θ' ∈ LinUCB.ellipsoid lam β a x t)
    (b : Fin d → ℝ) :
    (θ - θ') ⬝ᵥ b ≤ 2 * (√(β t) * √(b ⬝ᵥ ((LinUCB.gram lam a (t - 1))⁻¹ *ᵥ b))) := by
  have hV := posDef_gram hlam a (t - 1)
  set c := LinUCB.estimate lam a x (t - 1)
  have h1 := dotProduct_le_sqrt_mul_sqrt hV (θ - c) b
  have h2 := dotProduct_le_sqrt_mul_sqrt hV (-(θ' - c)) b
  have e1 : √((θ - c) ⬝ᵥ (LinUCB.gram lam a (t - 1) *ᵥ (θ - c))) ≤ √(β t) :=
    Real.sqrt_le_sqrt hθ
  have e2 : √((-(θ' - c)) ⬝ᵥ (LinUCB.gram lam a (t - 1) *ᵥ (-(θ' - c)))) ≤ √(β t) := by
    rw [Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
    exact Real.sqrt_le_sqrt hθ'
  have hq := Real.sqrt_nonneg (b ⬝ᵥ ((LinUCB.gram lam a (t - 1))⁻¹ *ᵥ b))
  have hsplit : (θ - θ') ⬝ᵥ b = (θ - c) ⬝ᵥ b + (-(θ' - c)) ⬝ᵥ b := by
    rw [← add_dotProduct]
    congr 1
    abel
  nlinarith [mul_le_mul_of_nonneg_right e1 hq, mul_le_mul_of_nonneg_right e2 hq]

/-- **Regret of LinUCB when the confidence sets contain the parameter.** Let $d \ge 1$ and
$n \ge 1$ be integers, let $\lambda > 0$, $L \ge 0$ and $\theta^* \in \mathbb{R}^d$, and let
$\mathcal{A}_1, \dots, \mathcal{A}_n \subseteq \mathbb{R}^d$ be sets such that
$\langle \theta^*, a - b \rangle \le 1$ and $\lVert a \rVert_2 \le L$ for all
$a, b \in \mathcal{A}_t$ and $t \le n$. Let $1 \le \beta_1 \le \beta_2 \le \dots \le \beta_n$. Let
actions $a_1, \dots, a_n \in \mathbb{R}^d$ and rewards $x_1, \dots, x_n \in \mathbb{R}$ follow
LinUCB, with the regularization $\lambda$, the numbers $\beta_t$, the action sets $\mathcal{A}_t$
and confidence sets $C_1, \dots, C_n$, and suppose that $\theta^* \in C_t$ for every $t \le n$.
Then, with $V_t = \lambda I + \sum_{s \le t} a_s a_s^{\mathsf T}$ the Gram matrix of the actions,

$$\sum_{t=1}^n \Big(\sup_{a \in \mathcal{A}_t} \langle \theta^*, a \rangle -
\langle \theta^*, a_t \rangle\Big) \le \sqrt{8 n \beta_n \log \frac{\det V_n}{\det V_0}}
\le \sqrt{8 d n \beta_n \log \frac{d \lambda + n L^2}{d \lambda}},$$

where $\log$ is the real logarithm and $\sqrt{\cdot}$ the real square root.

This extends Theorem 19.2 of the source, which also takes $L \ge 0$, the confidence sets closed and
built from the earlier actions and rewards (Eq. (19.7)), and the maximum of
$\langle \theta^*, \cdot \rangle$ on each $\mathcal{A}_t$ attained, at the optimal actions $A_t^*$
of its proof: here none of these is needed (dropping $L \ge 0$ is derived here), as the action
bound is $\lVert b \rVert_2^2 \le L^2$ and the proof uses suprema, and the sum uses the supremum
over $\mathcal{A}_t$, which is the source's maximum when it is attained.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020
(author copy), Section 19.3: Assumption 19.1 and Theorem 19.2 (p. 243), and the proof of
Theorem 19.2 (pp. 244–245). <https://tor-lattimore.com/downloads/book/book.pdf> -/
theorem IsLinUCB.regret_le (hd : 1 ≤ d) {n : ℕ} (hn : 1 ≤ n) {lam L : ℝ} (hlam : 0 < lam)
    {θ : Fin d → ℝ} {𝒜 : ℕ → Set (Fin d → ℝ)}
    (hgap : ∀ t ∈ Icc 1 n, ∀ b ∈ 𝒜 t, ∀ b' ∈ 𝒜 t, θ ⬝ᵥ (b - b') ≤ 1)
    (hnorm : ∀ t ∈ Icc 1 n, ∀ b ∈ 𝒜 t, b ⬝ᵥ b ≤ L ^ 2)
    {β : ℕ → ℝ} (hβ1 : 1 ≤ β 1) (hβ : ∀ s ∈ Icc 1 n, ∀ t ∈ Icc 1 n, s ≤ t → β s ≤ β t)
    {C : ℕ → Set (Fin d → ℝ)} {a : ℕ → Fin d → ℝ} {x : ℕ → ℝ}
    (h : IsLinUCB lam β 𝒜 C n a x) (hθ : ∀ t ∈ Icc 1 n, θ ∈ C t) :
    ∑ t ∈ Icc 1 n, (sSup ((fun b ↦ θ ⬝ᵥ b) '' 𝒜 t) - θ ⬝ᵥ a t) ≤
        √(8 * n * β n * Real.log ((LinUCB.gram lam a n).det / (LinUCB.gram lam a 0).det)) ∧
      √(8 * n * β n * Real.log ((LinUCB.gram lam a n).det / (LinUCB.gram lam a 0).det)) ≤
        √(8 * d * n * β n * Real.log ((d * lam + n * L ^ 2) / (d * lam))) := by
  set V0 : Matrix (Fin d) (Fin d) ℝ := lam • 1 with hV0def
  have hV0 : V0.PosDef := Matrix.PosDef.one.smul hlam
  set a' : ℕ → Fin d → ℝ := fun k ↦ a (k + 1) with ha'
  set q : ℕ → ℝ := fun t ↦ a t ⬝ᵥ ((LinUCB.gram lam a (t - 1))⁻¹ *ᵥ a t) with hq
  set r : ℕ → ℝ := fun t ↦ sSup ((fun b ↦ θ ⬝ᵥ b) '' 𝒜 t) - θ ⬝ᵥ a t with hr
  have hn1 : 1 ∈ Icc 1 n := by simp [hn]
  have hnn : n ∈ Icc 1 n := by simp [hn]
  have hround : ∀ t ∈ Icc 1 n, 0 ≤ r t ∧ r t ^ 2 ≤ 4 * β n * min 1 (q t) := by
    intro t ht
    obtain ⟨hne, hsub, hmem, hmax⟩ := h t ht
    have hθC := hθ t ht
    have hw : ∀ b, ∀ φ ∈ C t, φ ⬝ᵥ b ≤
        θ ⬝ᵥ b + 2 * (√(β t) * √(b ⬝ᵥ ((LinUCB.gram lam a (t - 1))⁻¹ *ᵥ b))) := by
      intro b φ hφ
      have := sub_dotProduct_le_of_mem_ellipsoid hlam (hsub hφ) (hsub hθC) b
      rw [sub_dotProduct] at this
      linarith
    have hbdd : ∀ b, BddAbove ((fun φ ↦ φ ⬝ᵥ b) '' C t) := fun b ↦
      ⟨_, by rintro _ ⟨φ, hφ, rfl⟩; exact hw b φ hφ⟩
    have hucb_ge : ∀ b, θ ⬝ᵥ b ≤ LinUCB.ucb (C t) b := fun b ↦ le_csSup (hbdd b) ⟨θ, hθC, rfl⟩
    have hucb_le : LinUCB.ucb (C t) (a t) ≤ θ ⬝ᵥ a t + 2 * (√(β t) * √(q t)) :=
      csSup_le (hne.image _) (by rintro _ ⟨φ, hφ, rfl⟩; exact hw _ φ hφ)
    have hgap' : ∀ b ∈ 𝒜 t, θ ⬝ᵥ b ≤ θ ⬝ᵥ a t + 1 := by
      intro b hb
      have := hgap t ht b hb (a t) hmem
      rw [dotProduct_sub] at this
      linarith
    have hA_bdd : BddAbove ((fun b ↦ θ ⬝ᵥ b) '' 𝒜 t) :=
      ⟨θ ⬝ᵥ a t + 1, by rintro _ ⟨b, hb, rfl⟩; exact hgap' b hb⟩
    have hsup_ucb : sSup ((fun b ↦ θ ⬝ᵥ b) '' 𝒜 t) ≤ LinUCB.ucb (C t) (a t) :=
      csSup_le ⟨_, a t, hmem, rfl⟩ (by
        rintro _ ⟨b, hb, rfl⟩
        exact (hucb_ge b).trans (hmax b hb))
    have hsup_one : sSup ((fun b ↦ θ ⬝ᵥ b) '' 𝒜 t) ≤ θ ⬝ᵥ a t + 1 :=
      csSup_le ⟨_, a t, hmem, rfl⟩ (by rintro _ ⟨b, hb, rfl⟩; exact hgap' b hb)
    have hsup_ge : θ ⬝ᵥ a t ≤ sSup ((fun b ↦ θ ⬝ᵥ b) '' 𝒜 t) := le_csSup hA_bdd ⟨a t, hmem, rfl⟩
    have hr0 : 0 ≤ r t := by simp only [hr]; linarith
    have hr1 : r t ≤ 1 := by simp only [hr]; linarith
    have hr2 : r t ≤ 2 * (√(β t) * √(q t)) := by simp only [hr]; linarith
    have hq0 : 0 ≤ q t := by
      simpa [hq] using (posDef_gram hlam a (t - 1)).inv.posSemidef.dotProduct_mulVec_nonneg (a t)
    have hβt1 : 1 ≤ β t := hβ1.trans (hβ 1 hn1 t ht (by simp at ht; omega))
    have hβtn : β t ≤ β n := hβ t ht n hnn (by simp at ht; omega)
    refine ⟨hr0, ?_⟩
    rcases le_total 1 (q t) with hq1 | hq1
    · rw [min_eq_left hq1]
      nlinarith
    · rw [min_eq_right hq1]
      have h2 : r t ^ 2 ≤ 4 * β t * q t := by
        calc r t ^ 2 ≤ (2 * (√(β t) * √(q t))) ^ 2 := pow_le_pow_left₀ hr0 hr2 2
          _ = 4 * β t * q t := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hq0]
            ring
      nlinarith
  have hpot : ∑ t ∈ Icc 1 n, min 1 (q t) = ∑ k ∈ range n, ellipticalPotential V0 a' k := by
    have hre : ∀ (f : ℕ → ℝ) (m : ℕ), ∑ t ∈ Icc 1 m, f t = ∑ k ∈ range m, f (k + 1) := by
      intro f m
      induction m with
      | zero => simp
      | succ m ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]
    rw [hre]
    refine sum_congr rfl fun k _ ↦ ?_
    simp [hq, ellipticalPotential, ellipticalQuadratic, ha', LinUCB.gram, hV0def]
  have hnorm' : ∀ k < n, a' k ⬝ᵥ a' k ≤ L ^ 2 := by
    intro k hk
    have hk' : k + 1 ∈ Icc 1 n := by simp; omega
    exact hnorm (k + 1) hk' _ (h (k + 1) hk').2.2.1
  have hcard : 0 < Fintype.card (Fin d) := by rw [Fintype.card_fin]; omega
  obtain ⟨hlem1, hlem2⟩ := elliptical_potential_lemma hV0 a' n hnorm' hcard
  have hgram0 : LinUCB.gram lam a 0 = V0 := ellipticalGram_zero _ _
  have hgramn : LinUCB.gram lam a n = ellipticalGram V0 a' n := rfl
  have hβn0 : 0 ≤ β n := le_trans zero_le_one (hβ1.trans (hβ 1 hn1 n hnn hn))
  have hsum0 : 0 ≤ ∑ t ∈ Icc 1 n, r t := sum_nonneg fun t ht ↦ (hround t ht).1
  have hCS : (∑ t ∈ Icc 1 n, r t) ^ 2 ≤ n * ∑ t ∈ Icc 1 n, r t ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Icc 1 n) (f := r)
  constructor
  · change ∑ t ∈ Icc 1 n, r t ≤ _
    rw [← Real.sqrt_sq hsum0, hgram0, hgramn]
    refine Real.sqrt_le_sqrt ?_
    calc (∑ t ∈ Icc 1 n, r t) ^ 2 ≤ n * ∑ t ∈ Icc 1 n, r t ^ 2 := hCS
      _ ≤ n * ∑ t ∈ Icc 1 n, 4 * β n * min 1 (q t) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun t ht ↦ (hround t ht).2) (Nat.cast_nonneg n)
      _ = 4 * n * β n * ∑ t ∈ Icc 1 n, min 1 (q t) := by rw [← mul_sum]; ring
      _ ≤ 4 * n * β n * (2 * Real.log ((ellipticalGram V0 a' n).det / V0.det)) := by
          rw [hpot]
          exact mul_le_mul_of_nonneg_left hlem1 (by positivity)
      _ = 8 * n * β n * Real.log ((ellipticalGram V0 a' n).det / V0.det) := by ring
  · rw [hgram0, hgramn]
    refine Real.sqrt_le_sqrt ?_
    have htr : V0.trace = d * lam := by simp [hV0def, Matrix.trace_smul, mul_comm]
    have hdet : V0.det = lam ^ d := by simp [hV0def]
    have hroot : (lam ^ d) ^ ((d : ℝ)⁻¹) = lam := Real.pow_rpow_inv_natCast hlam.le (by omega)
    simp only [Fintype.card_fin, htr, hdet, hroot] at hlem2
    rw [hdet]
    have hlog : Real.log ((ellipticalGram V0 a' n).det / lam ^ d) ≤
        d * Real.log ((d * lam + n * L ^ 2) / (d * lam)) := by linarith
    calc 8 * n * β n * Real.log ((ellipticalGram V0 a' n).det / lam ^ d)
        ≤ 8 * n * β n * (d * Real.log ((d * lam + n * L ^ 2) / (d * lam))) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 8 * d * n * β n * Real.log ((d * lam + n * L ^ 2) / (d * lam)) := by ring

end Cslib.MachineLearning.LinearBandit
