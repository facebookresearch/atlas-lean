/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.LinearBandit.SelfNormalized
import MathlibExt.LinearAlgebra.Matrix.PosDef.DiagonalComparison

/-!
# Confidence bound of least squares with a matrix regularizer

From features $x_1, \dots, x_n \in \mathbb{R}^N$ and rewards $r_1, \dots, r_n$, least squares
regularized by a positive definite matrix $\Lambda$ estimates the parameter of a linear reward model
by

$$
\hat\alpha = V^{-1} \sum_{s=1}^n r_s x_s, \qquad V = \Lambda + \sum_{s=1}^n x_s x_s^{\mathsf T}.
$$

How far can this estimate be from the true parameter in a given direction, when the features are
chosen adaptively and the noise is conditionally sub-Gaussian?

* `regularizedEstimate`: the estimate $\hat\alpha$.
* `regularizedEstimate_le`: $\hat\alpha$ alone minimizes
  $\sum_{s=1}^n (\langle x_s, \alpha \rangle - r_s)^2 + \alpha^{\mathsf T} \Lambda \alpha$.
* `abs_dotProduct_regularizedEstimate_sub_le`: if $\alpha^{*\mathsf T} \Lambda \alpha^* \le C^2$,
  then with probability at least $1 - \delta$, for every round $t \ge 1$ and every direction $x$,
  the error $|x^{\mathsf T}(\hat\alpha_t - \alpha^*)|$ is at most $\lVert x \rVert_{V_t^{-1}}$ times
  $R \sqrt{2 \log(\det(V_t)^{1/2} / (\delta \det(\Lambda)^{1/2}))} + C$, where $\hat\alpha_t$ and
  $V_t$ are built from the first $t - 1$ rounds.

**Reading.** The width in a direction $x$ is $\lVert x \rVert_{V_t^{-1}}$ times a radius that grows
with the logarithm of $\det V_t / \det \Lambda$. A large regularizer in a direction makes
$\lVert x \rVert_{V_t^{-1}}$ small there from the start, and costs only through the bound $C$ on
$\lVert \alpha^* \rVert_\Lambda$.

## Implementation notes

The probabilistic part is the self-normalized bound `self_normalized_bound` with $V = \Lambda$,
applied to the noise $\varepsilon_t = r_t - \langle x_t, \alpha^* \rangle$. The deterministic part
writes $\hat\alpha_t - \alpha^* = V_t^{-1}(S_t - \Lambda \alpha^*)$ with
$S_t = \sum_{s<t} \varepsilon_s x_s$, applies the Cauchy–Schwarz inequality for the form of
$V_t^{-1}$ (`Matrix.PosSemidef.dotProduct_mulVec_sq_le`) to $S_t$ and to $\Lambda \alpha^*$, and
bounds $(\Lambda \alpha^*)^{\mathsf T} V_t^{-1} (\Lambda \alpha^*)$ by
$\alpha^{*\mathsf T} \Lambda \alpha^*$, as $V_t - \Lambda$ is positive semidefinite.

## Conventions

Vectors of $\mathbb{R}^N$ are functions `Fin N → ℝ`. Rounds are numbered from $1$: the values of
the features and rewards at $0$ are never read. The Gram matrix of the first $n$ rounds is
`ellipticalGram Λ (fun k ↦ x (k + 1)) n`, from
`CSLibExt.MachineLearning.LinearBandit.EllipticalPotential`.

## References

* M. Valko, R. Munos, B. Kveton and T. Kocák, *Spectral Bandits for Smooth Graph Functions*,
  ICML 2014.
-/

@[expose] public section

namespace Cslib.MachineLearning.LinearBandit

open MeasureTheory ProbabilityTheory Finset
open scoped Matrix

variable {N : ℕ}

/-- **Least-squares estimate with a matrix regularizer.** Let $N$ and $n$ be natural numbers,
$\Lambda$ a real $N \times N$ matrix, and $x_1, \dots, x_n \in \mathbb{R}^N$ and
$r_1, \dots, r_n \in \mathbb{R}$ features and rewards. With
$V = \Lambda + \sum_{s=1}^n x_s x_s^{\mathsf T}$, the estimate is

$$
\hat\alpha = V^{-1} \sum_{s=1}^n r_s x_s,
$$

where $V^{-1}$ is the inverse of $V$, taken to be $0$ when $V$ is singular.

Source: M. Valko, R. Munos, B. Kveton and T. Kocák, *Spectral Bandits for Smooth Graph Functions*,
ICML 2014, in substance. -/
noncomputable def regularizedEstimate (Λ : Matrix (Fin N) (Fin N) ℝ) (x : ℕ → Fin N → ℝ)
    (r : ℕ → ℝ) (n : ℕ) : Fin N → ℝ :=
  (ellipticalGram Λ (fun k ↦ x (k + 1)) n)⁻¹ *ᵥ ∑ s ∈ Icc 1 n, r s • x s

-- `∑_{s=1}^t f s = ∑_{k<t} f (k + 1)`.
private theorem sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (t : ℕ) :
    ∑ s ∈ Icc 1 t, f s = ∑ k ∈ range t, f (k + 1) := by
  induction t with
  | zero => simp
  | succ t ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

-- The Gram matrix applied to `θ`: `V θ = Λ θ + ∑_{s=1}^t ⟨x_s, θ⟩ x_s`.
private theorem gram_mulVec (Λ : Matrix (Fin N) (Fin N) ℝ) (x : ℕ → Fin N → ℝ) (t : ℕ)
    (θ : Fin N → ℝ) :
    ellipticalGram Λ (fun k ↦ x (k + 1)) t *ᵥ θ = Λ *ᵥ θ + ∑ s ∈ Icc 1 t, (x s ⬝ᵥ θ) • x s := by
  rw [sum_Icc_one_eq_sum_range (fun s ↦ (x s ⬝ᵥ θ) • x s)]
  simp only [ellipticalGram, Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.vecMulVec_mulVec,
    op_smul_eq_smul]

-- A positive semidefinite matrix is its own transpose, so its form is symmetric.
private theorem dotProduct_mulVec_comm {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosSemidef)
    (u v : Fin N → ℝ) : u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
  have hT : Mᵀ = M := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, dotProduct_comm]

-- The Cauchy–Schwarz inequality for a positive semidefinite form, with square roots.
private theorem abs_dotProduct_mulVec_le {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosSemidef)
    (u v : Fin N → ℝ) : |u ⬝ᵥ (M *ᵥ v)| ≤ √(u ⬝ᵥ (M *ᵥ u)) * √(v ⬝ᵥ (M *ᵥ v)) := by
  have hu : 0 ≤ u ⬝ᵥ (M *ᵥ u) := by simpa using hM.dotProduct_mulVec_nonneg u
  rw [← Real.sqrt_mul hu]
  exact Real.abs_le_sqrt (hM.dotProduct_mulVec_sq_le u v)

-- The regularized squared error as a quadratic form:
-- `∑ (⟨x_s, α⟩ - r_s)² + αᵀ Λ α = αᵀ V α - 2 αᵀ b + ∑ r_s²`, with `b = ∑ r_s x_s`.
private theorem sum_sq_add_eq (Λ : Matrix (Fin N) (Fin N) ℝ) (x : ℕ → Fin N → ℝ) (r : ℕ → ℝ)
    (n : ℕ) (α : Fin N → ℝ) :
    ∑ s ∈ Icc 1 n, (x s ⬝ᵥ α - r s) ^ 2 + α ⬝ᵥ (Λ *ᵥ α) =
      α ⬝ᵥ (ellipticalGram Λ (fun k ↦ x (k + 1)) n *ᵥ α) -
        2 * (α ⬝ᵥ ∑ s ∈ Icc 1 n, r s • x s) + ∑ s ∈ Icc 1 n, r s ^ 2 := by
  have h1 : α ⬝ᵥ (ellipticalGram Λ (fun k ↦ x (k + 1)) n *ᵥ α) =
      α ⬝ᵥ (Λ *ᵥ α) + ∑ s ∈ Icc 1 n, (x s ⬝ᵥ α) ^ 2 := by
    rw [gram_mulVec, dotProduct_add, dotProduct_sum]
    congr 1
    refine sum_congr rfl fun s _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm α]
    ring
  have h2 : α ⬝ᵥ ∑ s ∈ Icc 1 n, r s • x s = ∑ s ∈ Icc 1 n, r s * (x s ⬝ᵥ α) := by
    rw [dotProduct_sum]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]
  calc ∑ s ∈ Icc 1 n, (x s ⬝ᵥ α - r s) ^ 2 + α ⬝ᵥ (Λ *ᵥ α)
      = α ⬝ᵥ (Λ *ᵥ α) + ∑ s ∈ Icc 1 n, ((x s ⬝ᵥ α) ^ 2 - 2 * (r s * (x s ⬝ᵥ α)) + r s ^ 2) := by
        rw [add_comm]
        congr 1
        exact sum_congr rfl fun s _ ↦ by ring
    _ = _ := by
        rw [h1, h2, sum_add_distrib, sum_sub_distrib, mul_sum]
        ring

-- The regularized squared error at `α` exceeds that of the estimate `a` by `(α - a)ᵀ V (α - a)`.
private theorem sum_sq_add_eq_estimate {Λ : Matrix (Fin N) (Fin N) ℝ} (hΛ : Λ.PosDef)
    (x : ℕ → Fin N → ℝ) (r : ℕ → ℝ) (n : ℕ) (α : Fin N → ℝ) :
    ∑ s ∈ Icc 1 n, (x s ⬝ᵥ α - r s) ^ 2 + α ⬝ᵥ (Λ *ᵥ α) =
      (∑ s ∈ Icc 1 n, (x s ⬝ᵥ regularizedEstimate Λ x r n - r s) ^ 2 +
        regularizedEstimate Λ x r n ⬝ᵥ (Λ *ᵥ regularizedEstimate Λ x r n)) +
      (α - regularizedEstimate Λ x r n) ⬝ᵥ
        (ellipticalGram Λ (fun k ↦ x (k + 1)) n *ᵥ (α - regularizedEstimate Λ x r n)) := by
  set G := ellipticalGram Λ (fun k ↦ x (k + 1)) n with hG
  set b := ∑ s ∈ Icc 1 n, r s • x s with hb
  set a := regularizedEstimate Λ x r n with ha
  have hGpos : G.PosDef := ellipticalGram_posDef hΛ _ _
  have hunit : IsUnit G.det := isUnit_iff_ne_zero.mpr hGpos.det_pos.ne'
  have hGa : G *ᵥ a = b := by
    rw [ha, regularizedEstimate, ← hG, ← hb, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit,
      Matrix.one_mulVec]
  rw [sum_sq_add_eq, sum_sq_add_eq, ← hG, ← hb]
  have hsym := dotProduct_mulVec_comm hGpos.posSemidef a α
  have hexp : (α - a) ⬝ᵥ (G *ᵥ (α - a)) =
      α ⬝ᵥ (G *ᵥ α) - 2 * (α ⬝ᵥ (G *ᵥ a)) + a ⬝ᵥ (G *ᵥ a) := by
    simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
    rw [hsym]
    ring
  rw [hexp, ← hGa]
  ring

/-- **The least-squares estimate with a positive definite regularizer is the only minimizer of the
regularized squared error.** Let $N$ and $n$ be natural numbers, $\Lambda$ a positive definite real
$N \times N$ matrix, and $x_1, \dots, x_n \in \mathbb{R}^N$ and $r_1, \dots, r_n \in \mathbb{R}$
features and rewards. Let $\hat\alpha = V^{-1} \sum_{s=1}^n r_s x_s$ with
$V = \Lambda + \sum_{s=1}^n x_s x_s^{\mathsf T}$, and write
$E(\alpha) = \sum_{s=1}^n (\langle x_s, \alpha \rangle - r_s)^2 + \alpha^{\mathsf T} \Lambda \alpha$.
Then $E(\hat\alpha) \le E(\alpha)$ for every $\alpha \in \mathbb{R}^N$, with equality only for
$\alpha = \hat\alpha$.

Source: M. Valko, R. Munos, B. Kveton and T. Kocák, *Spectral Bandits for Smooth Graph Functions*,
ICML 2014, in substance. -/
theorem regularizedEstimate_le {Λ : Matrix (Fin N) (Fin N) ℝ} (hΛ : Λ.PosDef)
    (x : ℕ → Fin N → ℝ) (r : ℕ → ℝ) (n : ℕ) (α : Fin N → ℝ) :
    ∑ s ∈ Icc 1 n, (x s ⬝ᵥ regularizedEstimate Λ x r n - r s) ^ 2 +
        regularizedEstimate Λ x r n ⬝ᵥ (Λ *ᵥ regularizedEstimate Λ x r n) ≤
      ∑ s ∈ Icc 1 n, (x s ⬝ᵥ α - r s) ^ 2 + α ⬝ᵥ (Λ *ᵥ α) ∧
    (∑ s ∈ Icc 1 n, (x s ⬝ᵥ regularizedEstimate Λ x r n - r s) ^ 2 +
        regularizedEstimate Λ x r n ⬝ᵥ (Λ *ᵥ regularizedEstimate Λ x r n) =
      ∑ s ∈ Icc 1 n, (x s ⬝ᵥ α - r s) ^ 2 + α ⬝ᵥ (Λ *ᵥ α) →
      α = regularizedEstimate Λ x r n) := by
  have hG : (ellipticalGram Λ (fun k ↦ x (k + 1)) n).PosDef := ellipticalGram_posDef hΛ _ _
  have h := sum_sq_add_eq_estimate hΛ x r n α
  have hnn : 0 ≤ (α - regularizedEstimate Λ x r n) ⬝ᵥ
      (ellipticalGram Λ (fun k ↦ x (k + 1)) n *ᵥ (α - regularizedEstimate Λ x r n)) := by
    simpa using hG.posSemidef.dotProduct_mulVec_nonneg (α - regularizedEstimate Λ x r n)
  refine ⟨by linarith, fun heq ↦ ?_⟩
  by_contra hne
  have hpos : 0 < (α - regularizedEstimate Λ x r n) ⬝ᵥ
      (ellipticalGram Λ (fun k ↦ x (k + 1)) n *ᵥ (α - regularizedEstimate Λ x r n)) := by
    simpa using hG.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  linarith

-- `(Λ α)ᵀ V⁻¹ (Λ α) ≤ αᵀ Λ α` for the Gram matrix `V = Λ + ∑ x_s x_sᵀ` of a positive definite `Λ`.
private theorem inv_quad_le {Λ : Matrix (Fin N) (Fin N) ℝ} (hΛ : Λ.PosDef) (x : ℕ → Fin N → ℝ)
    (t : ℕ) (α : Fin N → ℝ) :
    (Λ *ᵥ α) ⬝ᵥ ((ellipticalGram Λ (fun k ↦ x (k + 1)) t)⁻¹ *ᵥ (Λ *ᵥ α)) ≤ α ⬝ᵥ (Λ *ᵥ α) := by
  set G := ellipticalGram Λ (fun k ↦ x (k + 1)) t with hG
  have hGpos : G.PosDef := ellipticalGram_posDef hΛ _ _
  have hunit : IsUnit G.det := isUnit_iff_ne_zero.mpr hGpos.det_pos.ne'
  set u := G⁻¹ *ᵥ (Λ *ᵥ α) with hu
  have hGu : G *ᵥ u = Λ *ᵥ α := by
    rw [hu, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  set q := (Λ *ᵥ α) ⬝ᵥ u with hq
  -- `q = uᵀ V u ≥ uᵀ Λ u`.
  have hlow : u ⬝ᵥ (Λ *ᵥ u) ≤ q := by
    have hqG : q = u ⬝ᵥ (G *ᵥ u) := by rw [hGu, hq, dotProduct_comm]
    rw [hqG, hG, gram_mulVec, dotProduct_add]
    have : 0 ≤ u ⬝ᵥ ∑ s ∈ Icc 1 t, (x s ⬝ᵥ u) • x s := by
      rw [dotProduct_sum]
      refine sum_nonneg fun s _ ↦ ?_
      rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]
      exact mul_self_nonneg _
    linarith
  -- `q = αᵀ Λ u ≤ (αᵀ Λ α)^{1/2} (uᵀ Λ u)^{1/2} ≤ (αᵀ Λ α)^{1/2} q^{1/2}`.
  have hΛα : 0 ≤ α ⬝ᵥ (Λ *ᵥ α) := by simpa using hΛ.posSemidef.dotProduct_mulVec_nonneg α
  have hΛu : 0 ≤ u ⬝ᵥ (Λ *ᵥ u) := by simpa using hΛ.posSemidef.dotProduct_mulVec_nonneg u
  have hq0 : 0 ≤ q := hΛu.trans hlow
  have hcs : q ≤ √(α ⬝ᵥ (Λ *ᵥ α)) * √q := by
    have h1 : q = α ⬝ᵥ (Λ *ᵥ u) := by
      rw [hq, dotProduct_comm, dotProduct_mulVec_comm hΛ.posSemidef]
    calc q ≤ |α ⬝ᵥ (Λ *ᵥ u)| := h1.le.trans (le_abs_self _)
      _ ≤ √(α ⬝ᵥ (Λ *ᵥ α)) * √(u ⬝ᵥ (Λ *ᵥ u)) := abs_dotProduct_mulVec_le hΛ.posSemidef α u
      _ ≤ √(α ⬝ᵥ (Λ *ᵥ α)) * √q :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlow) (Real.sqrt_nonneg _)
  rcases hq0.eq_or_lt with h0 | hpos
  · rw [← h0]; exact hΛα
  · have hs : 0 < √q := Real.sqrt_pos.2 hpos
    have h2 : √q ≤ √(α ⬝ᵥ (Λ *ᵥ α)) := by
      refine le_of_mul_le_mul_right ?_ hs
      calc √q * √q = q := Real.mul_self_sqrt hq0
        _ ≤ √(α ⬝ᵥ (Λ *ᵥ α)) * √q := hcs
    calc q = √q ^ 2 := (Real.sq_sqrt hq0).symm
      _ ≤ √(α ⬝ᵥ (Λ *ᵥ α)) ^ 2 := pow_le_pow_left₀ hs.le h2 2
      _ = α ⬝ᵥ (Λ *ᵥ α) := Real.sq_sqrt hΛα

-- The deterministic bound: with `S = ∑_{s=1}^n (r_s - ⟨x_s, α⟩) x_s`,
-- `|yᵀ (α̂ - α)| ≤ ‖y‖_{V⁻¹} ((Sᵀ V⁻¹ S)^{1/2} + (αᵀ Λ α)^{1/2})`.
private theorem abs_dotProduct_sub_le {Λ : Matrix (Fin N) (Fin N) ℝ} (hΛ : Λ.PosDef)
    (x : ℕ → Fin N → ℝ) (r : ℕ → ℝ) (n : ℕ) (α y : Fin N → ℝ) :
    |y ⬝ᵥ (regularizedEstimate Λ x r n - α)| ≤
      √(y ⬝ᵥ ((ellipticalGram Λ (fun k ↦ x (k + 1)) n)⁻¹ *ᵥ y)) *
        (√((∑ s ∈ Icc 1 n, (r s - x s ⬝ᵥ α) • x s) ⬝ᵥ
            ((ellipticalGram Λ (fun k ↦ x (k + 1)) n)⁻¹ *ᵥ
              ∑ s ∈ Icc 1 n, (r s - x s ⬝ᵥ α) • x s)) + √(α ⬝ᵥ (Λ *ᵥ α))) := by
  set G := ellipticalGram Λ (fun k ↦ x (k + 1)) n with hG
  set S := ∑ s ∈ Icc 1 n, (r s - x s ⬝ᵥ α) • x s with hS
  have hGpos : G.PosDef := ellipticalGram_posDef hΛ _ _
  have hunit : IsUnit G.det := isUnit_iff_ne_zero.mpr hGpos.det_pos.ne'
  have hpsd : (G⁻¹).PosSemidef := hGpos.inv.posSemidef
  -- `α̂ - α = V⁻¹ (S - Λ α)`.
  have hsum : ∑ s ∈ Icc 1 n, r s • x s = S + (G *ᵥ α - Λ *ᵥ α) := by
    rw [hG, gram_mulVec, add_sub_cancel_left, hS, ← sum_add_distrib]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [← add_smul]
    ring_nf
  have herr : regularizedEstimate Λ x r n - α = G⁻¹ *ᵥ S - G⁻¹ *ᵥ (Λ *ᵥ α) := by
    have hGG : G⁻¹ *ᵥ (G *ᵥ α) = α := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
    rw [regularizedEstimate, ← hG, hsum, Matrix.mulVec_add, Matrix.mulVec_sub, hGG]
    abel
  rw [herr, dotProduct_sub, mul_add]
  refine (abs_sub _ _).trans (add_le_add (abs_dotProduct_mulVec_le hpsd y S) ?_)
  refine (abs_dotProduct_mulVec_le hpsd y _).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (inv_quad_le hΛ x n α)) (Real.sqrt_nonneg _))

/-- **Confidence bound of least squares with a positive definite regularizer, for predictable
features and conditionally sub-Gaussian noise.** Let $N$ be a natural number, $\Lambda$ a positive
definite real $N \times N$ matrix, $R \ge 0$ and $C$ real numbers, and $\alpha^* \in \mathbb{R}^N$
with $\lVert \alpha^* \rVert_\Lambda \le C$, where $\lVert u \rVert_M = (u^{\mathsf T} M u)^{1/2}$.
On a probability space with a filtration $(\mathcal{F}_t)_{t \ge 0}$, let $x_1, x_2, \dots$ be
random vectors of $\mathbb{R}^N$ and $r_1, r_2, \dots$ random rewards, with $x_t$ measurable for
$\mathcal{F}_{t-1}$ and $r_t$ for $\mathcal{F}_t$, such that the noise
$\varepsilon_t = r_t - \langle x_t, \alpha^* \rangle$ is conditionally $R$-sub-Gaussian: for every
$t \ge 1$ and $s \in \mathbb{R}$, the function $e^{s \varepsilon_t}$ is integrable and, almost
surely,

$$
\mathbb{E}\big[e^{s \varepsilon_t} \mid \mathcal{F}_{t-1}\big] \le e^{s^2 R^2 / 2}.
$$

For $t \ge 1$ let $V_t = \Lambda + \sum_{s=1}^{t-1} x_s x_s^{\mathsf T}$ and
$\hat\alpha_t = V_t^{-1} \sum_{s=1}^{t-1} r_s x_s$, the minimizer of
$\sum_{s=1}^{t-1} (\langle x_s, \alpha \rangle - r_s)^2 + \lVert \alpha \rVert_\Lambda^2$. Then for
every $\delta > 0$, with probability at least $1 - \delta$, for every $t \ge 1$ and every
$x \in \mathbb{R}^N$,

$$
\big| x^{\mathsf T} (\hat\alpha_t - \alpha^*) \big| \le \lVert x \rVert_{V_t^{-1}}
\left( R \sqrt{2 \log \frac{(\det V_t)^{1/2}}{\delta\, (\det \Lambda)^{1/2}}} + C \right),
$$

where $\log$ is the real logarithm. The probability is that of the set of outcomes at which the
inequality holds for every $t \ge 1$ and every $x$.

Source's version: the source takes $\Lambda = \operatorname{diag}(\lambda_1, \dots, \lambda_N)$ with
$\lambda_i > 0$, $C \ge 0$, $N \ge 1$, $\delta \in (0, 1)$, and states the noise condition through
the conditional expectation alone; here $\Lambda$ is any positive definite matrix and the
integrability of $e^{s \varepsilon_t}$ is part of the hypothesis.

Source: M. Valko, R. Munos, B. Kveton and T. Kocák, *Spectral Bandits for Smooth Graph Functions*,
ICML 2014, in substance. -/
theorem abs_dotProduct_regularizedEstimate_sub_le {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (𝓕 : Filtration ℕ m0)
    {Λ : Matrix (Fin N) (Fin N) ℝ} (hΛ : Λ.PosDef) {R C : ℝ} (hR : 0 ≤ R) {α : Fin N → ℝ}
    (hα : √(α ⬝ᵥ (Λ *ᵥ α)) ≤ C) {x : ℕ → Ω → Fin N → ℝ} {r : ℕ → Ω → ℝ}
    (hx : ∀ t, Measurable[𝓕 t] (x (t + 1))) (hr : ∀ t, Measurable[𝓕 (t + 1)] (r (t + 1)))
    (hsg : ∀ t, ∀ s : ℝ,
      Integrable (fun ω ↦ Real.exp (s * (r (t + 1) ω - x (t + 1) ω ⬝ᵥ α))) μ ∧
        μ[fun ω ↦ Real.exp (s * (r (t + 1) ω - x (t + 1) ω ⬝ᵥ α)) | 𝓕 t] ≤ᵐ[μ]
          fun _ ↦ Real.exp (s ^ 2 * R ^ 2 / 2))
    {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ μ.real {ω | ∀ t, 1 ≤ t → ∀ y : Fin N → ℝ,
      |y ⬝ᵥ (regularizedEstimate Λ (fun s ↦ x s ω) (fun s ↦ r s ω) (t - 1) - α)| ≤
        √(y ⬝ᵥ ((ellipticalGram Λ (fun k ↦ x (k + 1) ω) (t - 1))⁻¹ *ᵥ y)) *
          (R * √(2 * Real.log (√(ellipticalGram Λ (fun k ↦ x (k + 1) ω) (t - 1)).det /
            (δ * √Λ.det))) + C)} := by
  set η : ℕ → Ω → ℝ := fun s ω ↦ r s ω - x s ω ⬝ᵥ α with hη_def
  have hη : ∀ t, Measurable[𝓕 (t + 1)] (η (t + 1)) := by
    intro t
    have hxt : Measurable[𝓕 (t + 1)] (x (t + 1)) := (hx t).mono (𝓕.mono (by omega)) le_rfl
    exact (hr t).sub ((continuous_id.dotProduct continuous_const).measurable.comp hxt)
  have hsn := self_normalized_bound 𝓕 hR hΛ hη hx hsg hδ
  refine hsn.trans (measureReal_mono fun ω hω t ht y ↦ ?_)
  set n := t - 1
  refine (abs_dotProduct_sub_le hΛ (fun s ↦ x s ω) (fun s ↦ r s ω) n α y).trans
    (mul_le_mul_of_nonneg_left (add_le_add ?_ hα) (Real.sqrt_nonneg _))
  have hdetΛ : 0 < √Λ.det := Real.sqrt_pos.2 hΛ.det_pos
  have hlog : √(ellipticalGram Λ (fun k ↦ x (k + 1) ω) n).det * (√Λ.det)⁻¹ / δ =
      √(ellipticalGram Λ (fun k ↦ x (k + 1) ω) n).det / (δ * √Λ.det) := by
    field_simp
  have h := hω n
  rw [hlog] at h
  calc √((∑ s ∈ Icc 1 n, (r s ω - x s ω ⬝ᵥ α) • x s ω) ⬝ᵥ
          ((ellipticalGram Λ (fun k ↦ x (k + 1) ω) n)⁻¹ *ᵥ
            ∑ s ∈ Icc 1 n, (r s ω - x s ω ⬝ᵥ α) • x s ω))
      ≤ √(2 * R ^ 2 * Real.log (√(ellipticalGram Λ (fun k ↦ x (k + 1) ω) n).det /
          (δ * √Λ.det))) := Real.sqrt_le_sqrt h
    _ = R * √(2 * Real.log (√(ellipticalGram Λ (fun k ↦ x (k + 1) ω) n).det /
          (δ * √Λ.det))) := by
        rw [show 2 * R ^ 2 * Real.log (√(ellipticalGram Λ (fun k ↦ x (k + 1) ω) n).det /
            (δ * √Λ.det)) = R ^ 2 * (2 * Real.log (√(ellipticalGram Λ (fun k ↦ x (k + 1) ω)
              n).det / (δ * √Λ.det))) by ring, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR]

end Cslib.MachineLearning.LinearBandit
