/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.RiccatiRecursionConvergence
public import Mathlib.Probability.Moments.Covariance

/-!
# The linear quadratic regulator with additive noise: certainty equivalence

For the noisy linear dynamics `x' = A x + B u + w`, where the noise `w` has mean zero,
square-integrable coordinates and covariance matrix `W`, the expected one-step cost against a
quadratic cost-to-go `M` is the noiseless one plus the constant `tr(M W)`
(`integral_noisy_bellmanCost`). By the completion of squares of `LinearQuadraticRegulator`, the
noiseless gain `u = -K x` therefore stays the unique optimal control (certainty equivalence), and
the functions `xᵀ M_k x + ∑_{j<k} tr(M_j W)`, with the matrices `M_j` of the noiseless Riccati
recursion, satisfy the dynamic programming recursion of the noisy problem
(`certainty_equivalence`).

## Implementation notes

The noise is a map `w : Ω → σ → ℝ` on a probability space, with `MemLp (fun ω => w ω i) 2 μ` and
`∫ ω, w ω i ∂μ = 0` for every coordinate `i`, and `W i j = cov[w i, w j; μ]` (Mathlib's
covariance). The only expectation needed is `E[(z + w)ᵀ M (z + w)] = zᵀ M z + tr(M W)`.
-/

@[expose] public section

set_option autoImplicit false

open Matrix MeasureTheory ProbabilityTheory CSLibExt.MachineLearning.LinearQuadraticRegulator

namespace CSLibExt.MachineLearning.StochasticLQR

variable {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

-- `E[(z + w)ᵀ M (z + w)] = zᵀ M z + tr(M W)` for a centred noise `w` with square-integrable
-- coordinates and covariance matrix `W`; the integrand is integrable.
private theorem integral_quad_add {w : Ω → σ → ℝ} (hw : ∀ i, MemLp (fun ω => w ω i) 2 μ)
    (hmean : ∀ i, ∫ ω, w ω i ∂μ = 0) {W : Matrix σ σ ℝ}
    (hW : ∀ i j, W i j = cov[fun ω => w ω i, fun ω => w ω j; μ]) (M : Matrix σ σ ℝ)
    (z : σ → ℝ) :
    Integrable (fun ω => (z + w ω) ⬝ᵥ (M *ᵥ (z + w ω))) μ ∧
      ∫ ω, (z + w ω) ⬝ᵥ (M *ᵥ (z + w ω)) ∂μ = z ⬝ᵥ (M *ᵥ z) + trace (M * W) := by
  have hint : ∀ i, Integrable (fun ω => w ω i) μ := fun i => (hw i).integrable one_le_two
  have hmul : ∀ i j, Integrable (fun ω => w ω i * w ω j) μ := fun i j =>
    (hw i).integrable_mul (hw j)
  have hsec : ∀ i j, ∫ ω, w ω i * w ω j ∂μ = W i j := by
    intro i j
    rw [hW, covariance_eq_sub (hw i) (hw j), hmean, hmean, mul_zero, sub_zero]
    rfl
  have hsymm : ∀ i j, W j i = W i j := fun i j => by rw [hW, hW, covariance_comm]
  have hexp : (fun ω => (z + w ω) ⬝ᵥ (M *ᵥ (z + w ω))) = fun ω => ∑ i, ∑ j,
      M i j * (z i * z j + z i * w ω j + w ω i * z j + w ω i * w ω j) := by
    funext ω
    simp only [dotProduct, mulVec, Pi.add_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hfi : ∀ i j, Integrable
      (fun ω => M i j * (z i * z j + z i * w ω j + w ω i * z j + w ω i * w ω j)) μ :=
    fun i j => ((((integrable_const _).add ((hint j).const_mul _)).add
      ((hint i).mul_const _)).add (hmul i j)).const_mul _
  have hfint : ∀ i j,
      ∫ ω, M i j * (z i * z j + z i * w ω j + w ω i * z j + w ω i * w ω j) ∂μ =
        M i j * (z i * z j + W i j) := by
    intro i j
    have h1 : Integrable (fun ω => z i * z j + z i * w ω j) μ :=
      (integrable_const _).add ((hint j).const_mul _)
    have h2 : Integrable (fun ω => z i * z j + z i * w ω j + w ω i * z j) μ :=
      h1.add ((hint i).mul_const _)
    rw [integral_const_mul, integral_add h2 (hmul i j), integral_add h1 ((hint i).mul_const _),
      integral_add (integrable_const _) ((hint j).const_mul _), integral_const,
      integral_const_mul, integral_mul_const, hmean, hmean, hsec]
    simp
  refine ⟨?_, ?_⟩
  · rw [hexp]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hfi i j
  · rw [hexp, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hfi i j]
    simp only [integral_finsetSum _ fun j _ => hfi _ j, hfint]
    simp only [dotProduct, mulVec, trace, diag, Matrix.mul_apply, hsymm, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

/-- **The expected one-step cost under additive noise.** Let $A$, $B$, $Q$, $R$ and $M$ be real
matrices with $M$ and $R$ symmetric and $S = R + B^\top M B$ invertible, and let
$K = S^{-1} B^\top M A$ be the Riccati gain and $\mathcal R(M)$ the Riccati update. Let $w$ be a
random vector with square-integrable coordinates, mean zero and covariance matrix $W$. Then for
every state $x$ and control $u$,
$$\mathbb E\bigl[x^\top Q x + u^\top R u + (Ax + Bu + w)^\top M (Ax + Bu + w)\bigr]
= x^\top \mathcal R(M)\, x + (u + Kx)^\top S\, (u + Kx) + \operatorname{tr}(M W).$$

Source: derived here, except that with $W = 0$ it is the completion of squares of the noiseless
problem: B. Recht, *A tour of reinforcement learning: the view from continuous control*,
arXiv:1806.09460, Section 4 (not read; unverified). -/
theorem integral_noisy_bellmanCost {A : Matrix σ σ ℝ} {B : Matrix σ ι ℝ} {Q : Matrix σ σ ℝ}
    {R : Matrix ι ι ℝ} {M : Matrix σ σ ℝ} (hM : Mᵀ = M) (hR : Rᵀ = R)
    (hS : IsUnit (R + Bᵀ * M * B).det) {w : Ω → σ → ℝ}
    (hw : ∀ i, MemLp (fun ω => w ω i) 2 μ) (hmean : ∀ i, ∫ ω, w ω i ∂μ = 0)
    {W : Matrix σ σ ℝ} (hW : ∀ i j, W i j = cov[fun ω => w ω i, fun ω => w ω j; μ])
    (x : σ → ℝ) (u : ι → ℝ) :
    ∫ ω, (x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) +
        (A *ᵥ x + B *ᵥ u + w ω) ⬝ᵥ (M *ᵥ (A *ᵥ x + B *ᵥ u + w ω))) ∂μ =
      x ⬝ᵥ (riccatiMap A B Q R M *ᵥ x) +
        (u + riccatiGain A B R M *ᵥ x) ⬝ᵥ
          ((R + Bᵀ * M * B) *ᵥ (u + riccatiGain A B R M *ᵥ x)) + trace (M * W) := by
  obtain ⟨hi, hv⟩ := integral_quad_add hw hmean hW M (A *ᵥ x + B *ᵥ u)
  have hc : Integrable (fun _ : Ω => x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u)) μ := integrable_const _
  rw [integral_add hc hi, integral_const, hv, probReal_univ, one_smul]
  have h := bellmanCost_eq_add (A := A) (B := B) (Q := Q) hM hR hS x u
  rw [bellmanCost_neg_gain hM hR hS] at h
  simp only [bellmanCost] at h
  linarith

/-- **Certainty equivalence for the noisy finite-horizon problem.** Let $Q$ and $Q_f$ be
positive semidefinite and $R$ positive definite, let $M_0 = Q_f$ and $M_{j+1} = \mathcal R(M_j)$
be the matrices of the noiseless Riccati recursion, with gains $K_j = (R + B^\top M_j B)^{-1}
B^\top M_j A$, and let $w$ be a random vector with square-integrable coordinates, mean zero and
covariance matrix $W$. Put $V_k(x) = x^\top M_k x + \sum_{j<k} \operatorname{tr}(M_j W)$. Then
for every $k$, every state $x$ and every control $u$,
$$V_{k+1}(x) \le \mathbb E\bigl[x^\top Q x + u^\top R u + V_k(Ax + Bu + w)\bigr],$$
with equality if and only if $u = -K_k x$.

Source: derived here, except that with $W = 0$ it is the minimization of the noiseless one-step
cost by the linear control, which is B. Recht, *A tour of reinforcement learning: the view from
continuous control*, arXiv:1806.09460, Section 4 (not read; unverified). -/
theorem certainty_equivalence {A : Matrix σ σ ℝ} {B : Matrix σ ι ℝ} {Q : Matrix σ σ ℝ}
    {R : Matrix ι ι ℝ} {Qf : Matrix σ σ ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hQf : Qf.PosSemidef) {w : Ω → σ → ℝ} (hw : ∀ i, MemLp (fun ω => w ω i) 2 μ)
    (hmean : ∀ i, ∫ ω, w ω i ∂μ = 0) {W : Matrix σ σ ℝ}
    (hW : ∀ i j, W i j = cov[fun ω => w ω i, fun ω => w ω j; μ]) (k : ℕ) (x : σ → ℝ)
    (u : ι → ℝ) :
    x ⬝ᵥ (riccatiCostToGo A B Q R Qf (k + 1) *ᵥ x) +
        ∑ j ∈ Finset.range (k + 1), trace (riccatiCostToGo A B Q R Qf j * W) ≤
      ∫ ω, (x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) +
        ((A *ᵥ x + B *ᵥ u + w ω) ⬝ᵥ
            (riccatiCostToGo A B Q R Qf k *ᵥ (A *ᵥ x + B *ᵥ u + w ω)) +
          ∑ j ∈ Finset.range k, trace (riccatiCostToGo A B Q R Qf j * W))) ∂μ ∧
    (∫ ω, (x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) +
        ((A *ᵥ x + B *ᵥ u + w ω) ⬝ᵥ
            (riccatiCostToGo A B Q R Qf k *ᵥ (A *ᵥ x + B *ᵥ u + w ω)) +
          ∑ j ∈ Finset.range k, trace (riccatiCostToGo A B Q R Qf j * W))) ∂μ =
      x ⬝ᵥ (riccatiCostToGo A B Q R Qf (k + 1) *ᵥ x) +
        ∑ j ∈ Finset.range (k + 1), trace (riccatiCostToGo A B Q R Qf j * W) ↔
      u = -(riccatiGain A B R (riccatiCostToGo A B Q R Qf k) *ᵥ x)) := by
  set Mk := riccatiCostToGo A B Q R Qf k with hMk
  set c := ∑ j ∈ Finset.range k, trace (riccatiCostToGo A B Q R Qf j * W)
  have hMpsd : Mk.PosSemidef := riccatiCostToGo_posSemidef hQ hR hQf k
  have hMT : Mkᵀ = Mk := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hMpsd.isHermitian
  have hRT : Rᵀ = R := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hR.isHermitian
  have hSpd : (R + Bᵀ * Mk * B).PosDef := by
    have h := hMpsd.conjTranspose_mul_mul_same B
    rw [conjTranspose_eq_transpose_of_trivial] at h
    exact hR.add_posSemidef h
  have hS : IsUnit (R + Bᵀ * Mk * B).det := (isUnit_iff_isUnit_det _).mp hSpd.isUnit
  obtain ⟨hi, -⟩ := integral_quad_add hw hmean hW Mk (A *ᵥ x + B *ᵥ u)
  have hE : ∫ ω, (x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) +
      ((A *ᵥ x + B *ᵥ u + w ω) ⬝ᵥ (Mk *ᵥ (A *ᵥ x + B *ᵥ u + w ω)) + c)) ∂μ =
      x ⬝ᵥ (riccatiCostToGo A B Q R Qf (k + 1) *ᵥ x) +
        ∑ j ∈ Finset.range (k + 1), trace (riccatiCostToGo A B Q R Qf j * W) +
        (u + riccatiGain A B R Mk *ᵥ x) ⬝ᵥ
          ((R + Bᵀ * Mk * B) *ᵥ (u + riccatiGain A B R Mk *ᵥ x)) := by
    have hfun : (fun ω => x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) +
        ((A *ᵥ x + B *ᵥ u + w ω) ⬝ᵥ (Mk *ᵥ (A *ᵥ x + B *ᵥ u + w ω)) + c)) =
        fun ω => (x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) +
          (A *ᵥ x + B *ᵥ u + w ω) ⬝ᵥ (Mk *ᵥ (A *ᵥ x + B *ᵥ u + w ω))) + c := by
      funext ω
      ring
    have h1 : Integrable (fun ω => x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) +
        (A *ᵥ x + B *ᵥ u + w ω) ⬝ᵥ (Mk *ᵥ (A *ᵥ x + B *ᵥ u + w ω))) μ :=
      (integrable_const _).add hi
    rw [hfun, integral_add h1 (integrable_const _), integral_const, probReal_univ, one_smul,
      integral_noisy_bellmanCost hMT hRT hS hw hmean hW x u, Finset.sum_range_succ]
    change _ = x ⬝ᵥ (riccatiMap A B Q R Mk *ᵥ x) + _ + _
    ring
  have hq := hSpd.posSemidef.dotProduct_mulVec_nonneg (u + riccatiGain A B R Mk *ᵥ x)
  simp only [star_trivial] at hq
  refine ⟨by rw [hE]; linarith, ?_⟩
  rw [hE, add_eq_left]
  constructor
  · intro h0
    by_contra hne
    have hne' : u + riccatiGain A B R Mk *ᵥ x ≠ 0 := fun h => hne (eq_neg_of_add_eq_zero_left h)
    have hpos := hSpd.dotProduct_mulVec_pos hne'
    simp only [star_trivial] at hpos
    linarith
  · intro h
    rw [h, neg_add_cancel, zero_dotProduct]

end CSLibExt.MachineLearning.StochasticLQR
