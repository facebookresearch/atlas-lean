/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The first gradient step of low-rank adaptation from B = 0

For a frozen weight matrix $W_0$, a loss $L$ differentiable at $W_0$ with gradient matrix $G$, and
the weight $W_0 + BA$ with the low-rank update $BA$, started at $B = 0$, one step of gradient
descent on $(B, A)$ with the same step size $\eta$ for both leaves $A$ in place and gives the weight
$W_0 - \eta\, G A^\top A$. When $A A^\top = I$, the matrix $A^\top A$ is the orthogonal projection
onto the row space of $A$, so the first step is the full fine-tuning step $-\eta G$ with each of its
rows projected onto that space, and it is never larger in Frobenius norm.

Matrices carry the Frobenius norm; $\langle X, Y \rangle = \sum_{i, j} X_{ij} Y_{ij}$ pairs two
matrices of the same size, and the gradient of a function at a matrix is the matrix $G$ with
derivative $H \mapsto \langle G, H \rangle$.

* `fderiv_lowRank`: when $L$ is differentiable at $W_0 + BA$, the gradient of
  $(B, A) \mapsto L(W_0 + BA)$ in $B$ is $G A^\top$ and in $A$ is $B^\top G$, with $G$ the gradient
  of $L$ at $W_0 + BA$.
* `first_step`: when $L$ is differentiable at $W_0$, from $B = 0$ the gradient in $A$ is $0$, the
  gradient in $B$ is $G A^\top$, and one step of size $\eta$ gives the weight
  $W_0 - \eta\, G A^\top A$.
* `projection`: when $A A^\top = I$, $P = A^\top A$ is the orthogonal projection onto the row
  space of $A$, and for every matrix $G$ the squared Frobenius norm of $G P$ is at most that of
  $G$, with equality exactly when $G P = G$.

## References

* E. J. Hu, Y. Shen, P. Wallis, Z. Allen-Zhu, Y. Li, S. Wang, L. Wang and W. Chen, *LoRA:
  Low-rank adaptation of large language models*, International Conference on Learning
  Representations, 2022.
* S. Wang, L. Yu and J. Li, *LoRA-GA: Low-rank adaptation with gradient approximation*, Advances in
  Neural Information Processing Systems 37, 2024.
-/

@[expose] public section

namespace Cslib.MachineLearning.LowRankAdaptation

open Matrix Finset
open scoped Matrix.Norms.Frobenius

variable {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]

-- Matrix multiplication as a continuous bilinear map.
private noncomputable def mulCLM : Matrix m r ℝ →L[ℝ] Matrix r n ℝ →L[ℝ] Matrix m n ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap :
      (Matrix r n ℝ →ₗ[ℝ] Matrix m n ℝ) ≃ₗ[ℝ] (Matrix r n ℝ →L[ℝ] Matrix m n ℝ)).toLinearMap ∘ₗ
      mulLinearMap ℝ)

-- The continuous bilinear map multiplies.
private theorem mulCLM_apply (X : Matrix m r ℝ) (Y : Matrix r n ℝ) : mulCLM X Y = X * Y := rfl

-- The pairing of `G` with `X * Y`, moved onto `X`.
private theorem sum_mul_mul_left (G : Matrix m n ℝ) (X : Matrix m r ℝ) (Y : Matrix r n ℝ) :
    ∑ k, ∑ j, G k j * (X * Y) k j = ∑ k, ∑ a, (G * Yᵀ) k a * X k a := by
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun j _ => by ring

-- The pairing of `G` with `X * Y`, moved onto `Y`.
private theorem sum_mul_mul_right (G : Matrix m n ℝ) (X : Matrix m r ℝ) (Y : Matrix r n ℝ) :
    ∑ k, ∑ j, G k j * (X * Y) k j = ∑ a, ∑ j, (Xᵀ * G) a j * Y a j := by
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  refine (sum_congr rfl fun k _ => Finset.sum_comm).trans ?_
  refine Finset.sum_comm.trans ?_
  refine sum_congr rfl fun a _ => ?_
  refine Finset.sum_comm.trans ?_
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

-- The sum against a matrix with one entry `1` picks that entry.
private theorem sum_mul_single {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p]
    [DecidableEq q] (M : Matrix p q ℝ) (u : p) (v : q) :
    ∑ k, ∑ a, M k a * Matrix.single u v (1 : ℝ) k a = M u v := by
  simp only [Matrix.single_apply, mul_ite, mul_one, mul_zero, ite_and]
  rw [Finset.sum_eq_single u (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
  simp

/-- **When $L$ is differentiable at $W_0 + BA$ with gradient $G$ for the Frobenius inner product,
the gradient of $(B, A) \mapsto L(W_0 + BA)$ is $GA^\top$ in $B$ and $B^\top G$ in $A$.** Let $W_0$
be a real $m \times n$ matrix, $B$ a real $m \times r$ matrix and $A$ a real $r \times n$ matrix,
with the Frobenius norm on matrices. Let $L$ be a real function of $m \times n$ matrices,
differentiable at $W_0 + BA$ with the derivative $H \mapsto \langle G, H \rangle$, where
$\langle X, Y \rangle = \sum_{i, j} X_{ij} Y_{ij}$. Then $(B', A') \mapsto L(W_0 + B'A')$ is
differentiable at $(B, A)$, with the derivative sending $(\delta B, \delta A)$ to

$$\langle G A^\top, \delta B \rangle + \langle B^\top G, \delta A \rangle.$$

Source: the chain rule for the weight $W_0 + BA$ of E. J. Hu et al., *LoRA: Low-rank adaptation of
large language models*, ICLR 2022, in substance; derived here: this statement. -/
theorem fderiv_lowRank {L : Matrix m n ℝ → ℝ} (W₀ : Matrix m n ℝ) (B : Matrix m r ℝ)
    (A : Matrix r n ℝ) (G : Matrix m n ℝ) (hL : DifferentiableAt ℝ L (W₀ + B * A))
    (hG : ∀ H, fderiv ℝ L (W₀ + B * A) H = ∑ k, ∑ j, G k j * H k j) :
    DifferentiableAt ℝ (fun p : Matrix m r ℝ × Matrix r n ℝ => L (W₀ + p.1 * p.2)) (B, A) ∧
      ∀ (dB : Matrix m r ℝ) (dA : Matrix r n ℝ),
        fderiv ℝ (fun p : Matrix m r ℝ × Matrix r n ℝ => L (W₀ + p.1 * p.2)) (B, A) (dB, dA) =
          ∑ k, ∑ a, (G * Aᵀ) k a * dB k a + ∑ a, ∑ j, (Bᵀ * G) a j * dA a j := by
  have h₁ := (mulCLM (m := m) (n := n) (r := r)).hasFDerivAt_of_bilinear
    (hasFDerivAt_fst (p := (B, A))) (hasFDerivAt_snd (p := (B, A)))
  have h₂ := HasFDerivAt.comp (B, A) hL.hasFDerivAt (h₁.const_add W₀)
  refine ⟨h₂.differentiableAt, fun dB dA => ?_⟩
  refine (congrArg (fun T => T (dB, dA)) h₂.fderiv).trans ?_
  change fderiv ℝ L (W₀ + B * A) (B * dA + dB * A) = _
  rw [hG]
  simp only [Matrix.add_apply, mul_add, sum_add_distrib]
  rw [sum_mul_mul_right G B dA, sum_mul_mul_left G dB A]
  ring

/-- **When $L$ is differentiable at $W_0$ with gradient $G$ for the Frobenius inner product, the
gradients at $B = 0$ are $GA^\top$ in $B$ and $0$ in $A$; one step of size $\eta$ leaves $A$
unchanged and gives the weight $W_0 - \eta GA^\top A$.** Let $W_0$ be a real $m \times n$ matrix,
$A$ a real $r \times n$ matrix, with the Frobenius norm on matrices, and $L$ a real function of
$m \times n$ matrices, differentiable at $W_0$ with the derivative $H \mapsto \langle G, H \rangle$,
where $\langle X, Y \rangle = \sum_{i, j} X_{ij} Y_{ij}$. Let $F'$ be the derivative of
$(B, A') \mapsto L(W_0 + BA')$ at $(0, A)$, and let the matrices $\Gamma_B$ and $\Gamma_A$ satisfy
$F'(\delta B, \delta A) = \langle \Gamma_B, \delta B \rangle + \langle \Gamma_A, \delta A \rangle$
for all $\delta B$ and $\delta A$: the gradients in $B$ and in $A$. Then $\Gamma_B = G A^\top$ and
$\Gamma_A = 0$, and for every real $\eta$ the step
$(B_1, A_1) = (0 - \eta \Gamma_B, A - \eta \Gamma_A)$ has $A_1 = A$ and
$W_0 + B_1 A_1 = W_0 - \eta\, G A^\top A$.

Source: in substance, S. Wang, L. Yu and J. Li, *LoRA-GA: Low-rank adaptation with gradient
approximation*, NeurIPS 2024, for the start $B = 0$ of E. J. Hu et al., *LoRA: Low-rank adaptation
of large language models*, ICLR 2022; derived here: this statement. -/
theorem first_step {L : Matrix m n ℝ → ℝ} (W₀ : Matrix m n ℝ) (A : Matrix r n ℝ)
    (G : Matrix m n ℝ) (hL : DifferentiableAt ℝ L W₀)
    (hG : ∀ H, fderiv ℝ L W₀ H = ∑ k, ∑ j, G k j * H k j)
    {ΓB : Matrix m r ℝ} {ΓA : Matrix r n ℝ}
    (hΓ : ∀ (dB : Matrix m r ℝ) (dA : Matrix r n ℝ),
      fderiv ℝ (fun p : Matrix m r ℝ × Matrix r n ℝ => L (W₀ + p.1 * p.2)) (0, A) (dB, dA) =
        ∑ k, ∑ a, ΓB k a * dB k a + ∑ a, ∑ j, ΓA a j * dA a j)
    (η : ℝ) :
    ΓB = G * Aᵀ ∧ ΓA = 0 ∧ A - η • ΓA = A ∧
      W₀ + (0 - η • ΓB) * (A - η • ΓA) = W₀ - η • (G * Aᵀ * A) := by
  classical
  have hF₀ := (fderiv_lowRank W₀ (0 : Matrix m r ℝ) A G (by simpa using hL)
    (by simpa using hG)).2
  have key : ∀ (dB : Matrix m r ℝ) (dA : Matrix r n ℝ),
      ∑ k, ∑ a, ΓB k a * dB k a + ∑ a, ∑ j, ΓA a j * dA a j =
        ∑ k, ∑ a, (G * Aᵀ) k a * dB k a := fun dB dA => by
    rw [← hΓ, hF₀]
    simp
  have hB : ΓB = G * Aᵀ := by
    ext k a
    have := key (Matrix.single k a 1) 0
    simpa [sum_mul_single] using this
  have hA : ΓA = 0 := by
    ext a j
    have := key 0 (Matrix.single a j 1)
    simpa [sum_mul_single] using this
  subst hB hA
  refine ⟨rfl, rfl, by simp, ?_⟩
  rw [smul_zero, sub_zero, zero_sub, Matrix.neg_mul, Matrix.smul_mul, sub_eq_add_neg]

/-- **When $A A^\top = I$, the matrix $P = A^\top A$ is the orthogonal projection onto
the row space of $A$, and for every matrix $G$ the squared Frobenius norm of $G$ is that of $GP$
plus that of $G - GP$.** Let $A$ be a real $r \times n$ matrix with $A A^\top = I$, and
$P = A^\top A$. Then:

1. $P P = P$ and $P^\top = P$;
2. for every vector $x \in \mathbb{R}^n$, $P x = A^\top(A x)$ is a combination of the rows of
   $A$, and $x - P x$ is orthogonal to every row of $A$: $A(x - P x) = 0$;
3. for every real $m \times n$ matrix $G$,
   $\sum_{i, j} G_{ij}^2 = \sum_{i, j} (G P)_{ij}^2 + \sum_{i, j} (G - G P)_{ij}^2$, so
   $\sum_{i, j} (G P)_{ij}^2 \le \sum_{i, j} G_{ij}^2$, with equality exactly when $G P = G$, when
   every row of $G$ lies in the row space of $A$.

Source: in substance, S. Wang, L. Yu and J. Li, *LoRA-GA: Low-rank adaptation with gradient
approximation*, NeurIPS 2024; derived here: this statement. -/
theorem projection [DecidableEq r] {A : Matrix r n ℝ} (hA : A * Aᵀ = 1) :
    (Aᵀ * A) * (Aᵀ * A) = Aᵀ * A ∧ (Aᵀ * A)ᵀ = Aᵀ * A ∧
      (∀ x : n → ℝ, (Aᵀ * A) *ᵥ x = Aᵀ *ᵥ (A *ᵥ x) ∧ A *ᵥ (x - (Aᵀ * A) *ᵥ x) = 0) ∧
      ∀ G : Matrix m n ℝ,
        ∑ k, ∑ j, G k j ^ 2 =
            ∑ k, ∑ j, (G * (Aᵀ * A)) k j ^ 2 + ∑ k, ∑ j, (G - G * (Aᵀ * A)) k j ^ 2 ∧
          (∑ k, ∑ j, (G * (Aᵀ * A)) k j ^ 2 ≤ ∑ k, ∑ j, G k j ^ 2) ∧
          (∑ k, ∑ j, (G * (Aᵀ * A)) k j ^ 2 = ∑ k, ∑ j, G k j ^ 2 ↔ G * (Aᵀ * A) = G) := by
  have hPP : (Aᵀ * A) * (Aᵀ * A) = Aᵀ * A := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, hA, Matrix.one_mul]
  have hPT : (Aᵀ * A)ᵀ = Aᵀ * A := by rw [transpose_mul, transpose_transpose]
  -- the cross term of the two parts of `G` vanishes
  have cross : ∀ G : Matrix m n ℝ,
      ∑ k, ∑ j, (G - G * (Aᵀ * A)) k j * (G * (Aᵀ * A)) k j = 0 := by
    intro G
    have hz : (G - G * (Aᵀ * A)) * (Aᵀ * A)ᵀ = 0 := by
      rw [hPT, Matrix.sub_mul, Matrix.mul_assoc, hPP, sub_self]
    rw [sum_mul_mul_left (G - G * (Aᵀ * A)) G (Aᵀ * A), hz]
    simp
  have pyth : ∀ G : Matrix m n ℝ, ∑ k, ∑ j, G k j ^ 2 =
      ∑ k, ∑ j, (G * (Aᵀ * A)) k j ^ 2 + ∑ k, ∑ j, (G - G * (Aᵀ * A)) k j ^ 2 := by
    intro G
    have hpt : ∀ k j, G k j ^ 2 = (G * (Aᵀ * A)) k j ^ 2 + (G - G * (Aᵀ * A)) k j ^ 2 +
        2 * ((G - G * (Aᵀ * A)) k j * (G * (Aᵀ * A)) k j) := fun k j => by
      rw [Matrix.sub_apply]
      ring
    simp_rw [hpt, sum_add_distrib, ← mul_sum]
    rw [cross G, mul_zero, add_zero]
  refine ⟨hPP, hPT, fun x => ⟨by rw [Matrix.mulVec_mulVec], ?_⟩, fun G => ⟨pyth G, ?_, ?_⟩⟩
  · rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hA, Matrix.one_mul,
      sub_self]
  · rw [pyth G]
    exact le_add_of_nonneg_right (sum_nonneg fun k _ => sum_nonneg fun j _ => sq_nonneg _)
  · rw [pyth G, left_eq_add]
    constructor
    · intro h
      have h' := (sum_eq_zero_iff_of_nonneg fun k _ => sum_nonneg fun j _ => sq_nonneg _).1 h
      ext k j
      have := (sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 (h' k (mem_univ k)) j
        (mem_univ j)
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
      rw [Matrix.sub_apply, sub_eq_zero] at this
      exact this.symm
    · intro h
      simp [h]

end Cslib.MachineLearning.LowRankAdaptation
