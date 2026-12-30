/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# The bonus of spectral features and the number of visits

In a tabular Markov chain, let $d(s)$ be the frequency of the state $s$ in the data, $P$ the
transition matrix, $P_s$ the row of $s$, and $A = DP$, with $D$ the diagonal matrix of $d$, the
matrix of the frequencies of the transitions. The features of a state are its coordinates in an
orthonormal basis $u_i$ of eigenvectors of $A A^{\mathsf T}$, with the eigenvalues $\sigma_i^2$, and
the bonus of the state $s$ with the indices $K$ is $b_K(s) = \sum_{i \in K} u_i(s)^2 / \sigma_i^2$.
This file shows that with all the features the bonus is $\alpha_s / d(s)^2$, where
$\alpha_s = ((P P^{\mathsf T})^{-1})_{ss}$ is the inverse of the squared distance from $P_s$ to the
span of the other rows; for a stochastic $P$ it is at least $1 / d(s)^2$. With fewer features the
bonus increases with the set of indices and lies between $\|f_K(s)\|^4 / (d(s)^2 \|P_s\|^2)$ and
$\alpha_s / d(s)^2$, where $\|f_K(s)\|^2 = \sum_{i \in K} u_i(s)^2$.

A state visited more often can have the larger bonus. With the rows $(1, 0, 0)$, $(1/2, 1/2, 0)$ and
$(0, 0, 1)$ and the frequencies $(3/10, 2/5, 3/10)$, the second state is visited more often than the
third, yet its bonus with all the features is $25$, against $100/9$: its row is close to that of the
first state.

## Main results

* `spectral_feature_bonus`: the bonus with all the features, the weight of a state, and the bounds
  with any set of indices.

## Implementation notes

The rows of $P$ are vectors of the Euclidean space (`row`), and `otherRows` is the span of the rows
of the other states. The bonus is `bonus`; no order of the eigenvalues is used.

* For the matrix $M = A A^{\mathsf T}$ and the basis $u$,
  $M = \sum_i \sigma_i^2 u_i u_i^{\mathsf T}$, since the rows of the matrix of an orthonormal basis
  are orthonormal. As $M = D (P P^{\mathsf T}) D$ is invertible, $M^{-1} u_i = \sigma_i^{-2} u_i$,
  so $M^{-1} = \sum_i \sigma_i^{-2} u_i u_i^{\mathsf T}$, and
  $M^{-1} = D^{-1} (P P^{\mathsf T})^{-1} D^{-1}$. The eigenvalues are positive, since
  $\sigma_i^2 = \|A^{\mathsf T} u_i\|^2$ and $M$ is invertible.
* Let $x$ be the column $s$ of $(P P^{\mathsf T})^{-1}$ and $y = P^{\mathsf T} x$. Then
  $\langle P_t, y \rangle$ is $1$ for $t = s$ and $0$ otherwise, so $y$ is orthogonal to $V_s$, and
  $\|y\|^2 = x_s = \alpha_s$. With the residual $q = P_s - \Pi_s P_s$, the vector $y - x_s q$ is
  both in $V_s$ and orthogonal to it, so $y = x_s q$ and $1 = \langle P_s, y \rangle = x_s \|q\|^2$.
  Since $\|q\| \le \|P_s\|$, and $\|P_s\|^2 = \sum_t P(s, t)^2 \le \sum_t P(s, t) = 1$ for a
  stochastic $P$, the lower bounds follow.
* The terms of the bonus are nonnegative, so the bonus increases with the set of indices and is at
  most the bonus with all the features. By the Cauchy–Schwarz inequality,
  $(\sum_{i \in K} u_i(s)^2)^2 \le (\sum_{i \in K} u_i(s)^2 \sigma_i^2) \, b_K(s)$, and
  $\sum_{i \in K} u_i(s)^2 \sigma_i^2 \le M_{ss} = d(s)^2 \|P_s\|^2$.

## References

* [Y. Chandak, S. Thakoor, Z. D. Guo, Y. Tang, R. Munos, W. Dabney and D. Borsa, *Representations
  and Exploration for Deep Reinforcement Learning using Singular Value Decomposition*, ICML 2023
  (read: Section 3 and Appendix B)][chandak2023representations]
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.SpectralFeatureBonus

open Finset Matrix
open scoped InnerProductSpace

variable {S ι : Type*} [Fintype S] [Fintype ι]

/-! ### Definitions -/

-- The row of `s` of `P`, as a vector of the Euclidean space.
@[nolint docBlame]
def row (P : Matrix S S ℝ) (s : S) : EuclideanSpace ℝ S :=
  WithLp.toLp 2 (P s)

-- The span of the rows of the other states.
@[nolint docBlame]
noncomputable def otherRows (P : Matrix S S ℝ) (s : S) : Submodule ℝ (EuclideanSpace ℝ S) :=
  Submodule.span ℝ (Set.range fun t : {t // t ≠ s} => row P t)

-- The bonus of `s` with the features of the indices `K`: `∑_{i ∈ K} u_i(s)² / c_i`.
@[nolint docBlame]
noncomputable def bonus (u : OrthonormalBasis ι ℝ (EuclideanSpace ℝ S)) (c : ι → ℝ)
    (K : Finset ι) (s : S) : ℝ :=
  ∑ i ∈ K, u i s ^ 2 / c i

/-! ### A matrix in an eigenbasis -/

section Eigenbasis

variable (u : OrthonormalBasis ι ℝ (EuclideanSpace ℝ S))

-- The rows of the matrix of an orthonormal basis are orthonormal too.
private theorem sum_mul_eq [DecidableEq S] (a b : S) :
    ∑ i, u i a * u i b = if a = b then 1 else 0 := by
  have h := u.sum_inner_mul_inner (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)
  simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
    map_one, one_mul, conj_trivial] at h
  rw [h]
  by_cases hab : a = b
  · subst hab
    simp
  · simp [hab, Ne.symm hab]

-- A matrix with the eigenbasis `u` and the eigenvalues `e` is `∑ᵢ eᵢ uᵢ uᵢᵀ`.
private theorem entry_eq (N : Matrix S S ℝ) (e : ι → ℝ)
    (hN : ∀ i, N *ᵥ ⇑(u i) = e i • ⇑(u i)) (a b : S) :
    N a b = ∑ i, e i * u i a * u i b := by
  classical
  have h1 : N a b = ∑ t, N a t * ∑ i, u i t * u i b := by
    simp_rw [sum_mul_eq, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  rw [h1]
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have h2 := congrFun (hN i) a
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h2
  rw [← sum_mul, h2]

end Eigenbasis

/-! ### The bonus with all features -/

section Bonus

variable [DecidableEq S] {P : Matrix S S ℝ} {d : S → ℝ}

private theorem isUnit_det_gram (hP : IsUnit P) : IsUnit (P * Pᵀ).det := by
  rw [det_mul, det_transpose]
  have h := (isUnit_iff_isUnit_det P).mp hP
  exact h.mul h

-- `A Aᵀ = D (P Pᵀ) D`, with `A = D P` and `D` the diagonal matrix of `d`.
private theorem aat_eq :
    diagonal d * P * (diagonal d * P)ᵀ = diagonal d * (P * Pᵀ) * diagonal d := by
  rw [transpose_mul, diagonal_transpose]
  simp only [Matrix.mul_assoc]

private theorem isUnit_det_aat (hP : IsUnit P) (hd : ∀ s, d s ≠ 0) :
    IsUnit (diagonal d * P * (diagonal d * P)ᵀ).det := by
  rw [aat_eq, det_mul, det_mul, det_diagonal]
  have hprod : IsUnit (∏ s, d s) := isUnit_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun s _ => hd s)
  exact (hprod.mul (isUnit_det_gram hP)).mul hprod

-- `(A Aᵀ)⁻¹ = D⁻¹ (P Pᵀ)⁻¹ D⁻¹`.
private theorem aat_inv (hP : IsUnit P) (hd : ∀ s, d s ≠ 0) :
    (diagonal d * P * (diagonal d * P)ᵀ)⁻¹ =
      diagonal (fun s => (d s)⁻¹) * (P * Pᵀ)⁻¹ * diagonal (fun s => (d s)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  have hD : diagonal d * diagonal (fun s => (d s)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun s => mul_inv_cancel₀ (hd s))
  rw [aat_eq]
  calc diagonal d * (P * Pᵀ) * diagonal d *
        (diagonal (fun s => (d s)⁻¹) * (P * Pᵀ)⁻¹ * diagonal (fun s => (d s)⁻¹))
      = diagonal d * (P * Pᵀ) * (diagonal d * diagonal (fun s => (d s)⁻¹)) * (P * Pᵀ)⁻¹ *
          diagonal (fun s => (d s)⁻¹) := by simp only [Matrix.mul_assoc]
    _ = diagonal d * ((P * Pᵀ) * (P * Pᵀ)⁻¹) * diagonal (fun s => (d s)⁻¹) := by
          rw [hD, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [mul_nonsing_inv _ (isUnit_det_gram hP), Matrix.mul_one, hD]

private theorem aat_inv_apply (hP : IsUnit P) (hd : ∀ s, d s ≠ 0) (s : S) :
    (diagonal d * P * (diagonal d * P)ᵀ)⁻¹ s s = (P * Pᵀ)⁻¹ s s / d s ^ 2 := by
  rw [aat_inv hP hd, mul_diagonal, diagonal_mul]
  field_simp

variable (u : OrthonormalBasis ι ℝ (EuclideanSpace ℝ S)) (c : ι → ℝ)

omit [DecidableEq S] in
private theorem ne_zero_of_orthonormal (i : ι) : ⇑(u i) ≠ 0 := by
  intro h0
  have h1 := u.orthonormal.1 i
  have : u i = 0 := by
    ext s
    exact congrFun h0 s
  rw [this, norm_zero] at h1
  exact zero_ne_one h1

-- The inverse has the same eigenvectors, with the inverse eigenvalues.
private theorem inv_mulVec (hP : IsUnit P) (hd : ∀ s, d s ≠ 0)
    (hu : ∀ i, (diagonal d * P * (diagonal d * P)ᵀ) *ᵥ ⇑(u i) = c i • ⇑(u i)) (i : ι) :
    c i ≠ 0 ∧ (diagonal d * P * (diagonal d * P)ᵀ)⁻¹ *ᵥ ⇑(u i) = (c i)⁻¹ • ⇑(u i) := by
  set M := diagonal d * P * (diagonal d * P)ᵀ
  have h1 : ⇑(u i) = c i • (M⁻¹ *ᵥ ⇑(u i)) := by
    rw [← mulVec_smul, ← hu i, mulVec_mulVec, nonsing_inv_mul _ (isUnit_det_aat hP hd),
      one_mulVec]
  have hc : c i ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at h1
    exact ne_zero_of_orthonormal u i h1
  refine ⟨hc, ?_⟩
  conv_rhs => rw [h1]
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul]

-- The eigenvalues of `A Aᵀ` are positive.
private theorem eigenvalue_pos (hP : IsUnit P) (hd : ∀ s, d s ≠ 0)
    (hu : ∀ i, (diagonal d * P * (diagonal d * P)ᵀ) *ᵥ ⇑(u i) = c i • ⇑(u i)) (i : ι) :
    0 < c i := by
  have hc := (inv_mulVec u c hP hd hu i).1
  have hnorm : ⇑(u i) ⬝ᵥ ⇑(u i) = 1 := by
    have h := u.orthonormal.1 i
    have h2 : ‖u i‖ ^ 2 = 1 := by rw [h, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h2
    simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using h2
  have hq : c i = ((diagonal d * P)ᵀ *ᵥ ⇑(u i)) ⬝ᵥ ((diagonal d * P)ᵀ *ᵥ ⇑(u i)) := by
    have h := congrArg (fun v => ⇑(u i) ⬝ᵥ v) (hu i)
    simp only [dotProduct_smul, hnorm, smul_eq_mul, mul_one] at h
    rw [← h, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  have hnn : 0 ≤ c i := by
    rw [hq]
    exact sum_nonneg fun t _ => mul_self_nonneg _
  exact lt_of_le_of_ne hnn (Ne.symm hc)

-- Item 1: with all the features, the bonus is the diagonal entry of `(A Aᵀ)⁻¹`.
private theorem bonus_univ (hP : IsUnit P) (hd : ∀ s, d s ≠ 0)
    (hu : ∀ i, (diagonal d * P * (diagonal d * P)ᵀ) *ᵥ ⇑(u i) = c i • ⇑(u i)) (s : S) :
    bonus u c univ s = (diagonal d * P * (diagonal d * P)ᵀ)⁻¹ s s := by
  rw [entry_eq u _ (fun i => (c i)⁻¹) (fun i => (inv_mulVec u c hP hd hu i).2), bonus]
  refine sum_congr rfl fun i _ => ?_
  ring

-- The diagonal entry of `A Aᵀ` in the eigenbasis.
private theorem aat_apply (hu : ∀ i, (diagonal d * P * (diagonal d * P)ᵀ) *ᵥ ⇑(u i) = c i • ⇑(u i))
    (s : S) : ∑ i, u i s ^ 2 * c i = d s ^ 2 * ‖row P s‖ ^ 2 := by
  have h := entry_eq u _ c hu s s
  rw [EuclideanSpace.norm_sq_eq]
  have h2 : (diagonal d * P * (diagonal d * P)ᵀ) s s = d s ^ 2 * ∑ t, P s t ^ 2 := by
    rw [Matrix.mul_apply, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [transpose_apply, diagonal_mul]
    ring
  rw [h2] at h
  simp only [row, Real.norm_eq_abs, sq_abs, WithLp.ofLp_toLp]
  rw [h]
  refine sum_congr rfl fun i _ => by ring

end Bonus

/-! ### The weight of a state -/

section Weight

variable [DecidableEq S] {P : Matrix S S ℝ}

-- `(P Pᵀ)⁻¹_{ss} ‖q_s‖² = 1`, with `q_s` the residual of the projection of the row of `s` on the
-- span of the other rows.
private theorem gram_inv_mul (hP : IsUnit P) (s : S) :
    (P * Pᵀ)⁻¹ s s * ‖row P s - (otherRows P s).starProjection (row P s)‖ ^ 2 = 1 := by
  set G := P * Pᵀ with hGdef
  have hG : IsUnit G.det := isUnit_det_gram hP
  set x : S → ℝ := fun t => G⁻¹ t s with hx
  set y : EuclideanSpace ℝ S := WithLp.toLp 2 (Pᵀ *ᵥ x) with hydef
  set K := otherRows P s
  set q := row P s - K.starProjection (row P s) with hqdef
  have hGx : G *ᵥ x = Pi.single s 1 := by
    have h : x = G⁻¹ *ᵥ Pi.single s 1 := by
      ext t
      simp [hx, mulVec, dotProduct, Pi.single_apply]
    rw [h, mulVec_mulVec, mul_nonsing_inv _ hG, one_mulVec]
  have hinner : ∀ t, ⟪row P t, y⟫_ℝ = (Pi.single s (1 : ℝ) : S → ℝ) t := by
    intro t
    rw [← congrFun hGx t, hGdef, ← mulVec_mulVec]
    simp [row, hydef, PiLp.inner_apply, mulVec, dotProduct, mul_comm]
  have hysum : y = ∑ t, x t • row P t := by
    ext v
    simp [hydef, row, mulVec, dotProduct, transpose_apply, mul_comm]
  have hyK : y ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨⟨t, ht⟩, rfl⟩ := hv
      rw [hinner t]
      simp [ht]
    | zero => exact inner_zero_left _
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul r a _ ha => rw [real_inner_smul_left, ha, mul_zero]
  have hqK : q ∈ Kᗮ := K.sub_starProjection_mem_orthogonal _
  have hz : y - x s • q ∈ K := by
    have h : y - x s • q = ∑ t ∈ univ.erase s, x t • row P t +
        x s • K.starProjection (row P s) := by
      rw [hysum, ← add_sum_erase _ _ (mem_univ s), hqdef, smul_sub]
      abel
    rw [h]
    refine K.add_mem (K.sum_mem fun t ht => K.smul_mem _ (Submodule.subset_span
      ⟨⟨t, (mem_erase.mp ht).1⟩, rfl⟩)) (K.smul_mem _ (K.starProjection_apply_mem _))
  have hz' : y - x s • q ∈ Kᗮ := Kᗮ.sub_mem hyK (Kᗮ.smul_mem _ hqK)
  have hyq : y = x s • q := by
    have h := Submodule.inner_right_of_mem_orthogonal hz hz'
    rw [inner_self_eq_zero, sub_eq_zero] at h
    exact h
  have h1 : ⟪row P s, y⟫_ℝ = 1 := by
    rw [hinner]
    simp
  have h0 : ⟪K.starProjection (row P s), q⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (K.starProjection_apply_mem _) hqK
  have hrq : ⟪row P s, q⟫_ℝ = ‖q‖ ^ 2 := by
    have hsplit : row P s = K.starProjection (row P s) + q := by
      rw [hqdef]
      abel
    calc ⟪row P s, q⟫_ℝ = ⟪K.starProjection (row P s) + q, q⟫_ℝ := by rw [← hsplit]
      _ = ‖q‖ ^ 2 := by rw [inner_add_left, h0, zero_add, real_inner_self_eq_norm_sq]
  rw [hyq, real_inner_smul_right, hrq] at h1
  exact h1

-- The residual is at most the row.
omit [DecidableEq S] in
private theorem norm_residual_le (s : S) :
    ‖row P s - (otherRows P s).starProjection (row P s)‖ ^ 2 ≤ ‖row P s‖ ^ 2 := by
  set K := otherRows P s
  set q := row P s - K.starProjection (row P s) with hqdef
  have h0 : ⟪K.starProjection (row P s), q⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (K.starProjection_apply_mem _)
      (K.sub_starProjection_mem_orthogonal _)
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0
  have hs : K.starProjection (row P s) + q = row P s := by rw [hqdef]; abel
  rw [hs] at h
  nlinarith [sq_nonneg ‖K.starProjection (row P s)‖]

-- A row of a stochastic matrix has norm at most `1`.
private theorem norm_row_sq_le_one (hP : P ∈ rowStochastic ℝ S) (s : S) : ‖row P s‖ ^ 2 ≤ 1 := by
  rw [EuclideanSpace.norm_sq_eq, ← sum_row_of_mem_rowStochastic hP s]
  refine sum_le_sum fun t _ => ?_
  have h0 : 0 ≤ P s t := nonneg_of_mem_rowStochastic hP
  have h1 : P s t ≤ 1 := by
    rw [← sum_row_of_mem_rowStochastic hP s]
    exact single_le_sum (f := fun j => P s j) (fun j _ => nonneg_of_mem_rowStochastic hP)
      (mem_univ t)
  simp only [row, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
  nlinarith

end Weight

/-! ### The theorem -/

/-- **With all its features, the spectral bonus of a state is the inverse square of its frequency
times the distance of its transitions to the span of those of the other states.** Let $S$ be a
finite set of states, $P$ an invertible real $S \times S$ matrix (the transitions), $d(s) \ne 0$
the frequency of the state $s$ in the data, and $A = DP$, where $D$ is the diagonal matrix of $d$:
$A(s, t) = d(s) P(s, t)$ is the frequency of the transition from $s$ to $t$. Let $u_i$, for $i$ in
a finite set $I$, be an orthonormal basis of eigenvectors of $A A^{\mathsf T}$, with the
eigenvalues $\sigma_i^2$. The feature of $s$ is $(u_i(s))_{i \in I}$, and for a set $K \subseteq I$
of indices, the bonus of $s$ is
$$b_K(s) = \sum_{i \in K} \frac{u_i(s)^2}{\sigma_i^2};$$
the usual choice of $K$ is the indices of the $k$ largest eigenvalues. Let $P_s$ be the row of $s$,
$V_s$ the span of the rows of the other states, $\Pi_s$ the orthogonal projection onto $V_s$, and
$\alpha_s = ((P P^{\mathsf T})^{-1})_{ss}$; norms are Euclidean. Then:

1. $b_I(s) = ((A A^{\mathsf T})^{-1})_{ss} = \alpha_s / d(s)^2$;
2. $\alpha_s = 1 / \|P_s - \Pi_s P_s\|^2$, the inverse of the squared distance from $P_s$ to $V_s$,
   and $\alpha_s \ge 1 / \|P_s\|^2$; if $P$ is stochastic, then $\alpha_s \ge 1$ and
   $b_I(s) \ge 1 / d(s)^2$;
3. if $K \subseteq K'$, then $b_K(s) \le b_{K'}(s)$; for every $K$, with
   $\|f_K(s)\|^2 = \sum_{i \in K} u_i(s)^2$,
   $$\frac{\|f_K(s)\|^4}{d(s)^2 \|P_s\|^2} \le b_K(s) \le \frac{\alpha_s}{d(s)^2},$$
   and if $P$ is stochastic, then $b_K(s) \ge \|f_K(s)\|^4 / d(s)^2$.

So, with all the features, $b_I(s) = 1 / (d(s)\, \delta_s)^2$, where
$\delta_s = \|P_s - \Pi_s P_s\|$ is the distance from the transitions of $s$ to the span of those
of the other states: this bonus is large exactly when the product $|d(s)|\, \delta_s$ is small.

Source: [Y. Chandak, S. Thakoor, Z. D. Guo, Y. Tang, R. Munos, W. Dabney and D. Borsa,
*Representations and Exploration for Deep Reinforcement Learning using Singular Value
Decomposition*, ICML 2023 (read: Section 3 and Appendix B)][chandak2023representations], for the
first item. Derived here: items 2 and 3. -/
theorem spectral_feature_bonus [DecidableEq S] {P : Matrix S S ℝ} {d : S → ℝ} (hP : IsUnit P)
    (hd : ∀ s, d s ≠ 0) (u : OrthonormalBasis ι ℝ (EuclideanSpace ℝ S)) (c : ι → ℝ)
    (hu : ∀ i, (diagonal d * P * (diagonal d * P)ᵀ) *ᵥ ⇑(u i) = c i • ⇑(u i)) (s : S) :
    (bonus u c univ s = (diagonal d * P * (diagonal d * P)ᵀ)⁻¹ s s ∧
      bonus u c univ s = (P * Pᵀ)⁻¹ s s / d s ^ 2) ∧
    ((P * Pᵀ)⁻¹ s s = 1 / ‖row P s - (otherRows P s).starProjection (row P s)‖ ^ 2 ∧
      1 / ‖row P s‖ ^ 2 ≤ (P * Pᵀ)⁻¹ s s ∧
      (P ∈ rowStochastic ℝ S → 1 ≤ (P * Pᵀ)⁻¹ s s ∧ 1 / d s ^ 2 ≤ bonus u c univ s)) ∧
    (∀ K K' : Finset ι, K ⊆ K' → bonus u c K s ≤ bonus u c K' s) ∧
    ∀ K : Finset ι,
      (∑ i ∈ K, u i s ^ 2) ^ 2 / (d s ^ 2 * ‖row P s‖ ^ 2) ≤ bonus u c K s ∧
      bonus u c K s ≤ (P * Pᵀ)⁻¹ s s / d s ^ 2 ∧
      (P ∈ rowStochastic ℝ S → (∑ i ∈ K, u i s ^ 2) ^ 2 / d s ^ 2 ≤ bonus u c K s) := by
  have hc := eigenvalue_pos u c hP hd hu
  have h1 := bonus_univ u c hP hd hu s
  have h1' : bonus u c univ s = (P * Pᵀ)⁻¹ s s / d s ^ 2 := h1.trans (aat_inv_apply hP hd s)
  -- the weight of the state
  have hmul := gram_inv_mul hP s
  have hqr : ‖row P s - (otherRows P s).starProjection (row P s)‖ ^ 2 ≤ ‖row P s‖ ^ 2 :=
    norm_residual_le s
  set q2 := ‖row P s - (otherRows P s).starProjection (row P s)‖ ^ 2
  set r2 := ‖row P s‖ ^ 2
  have hq2 : q2 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hmul; exact zero_ne_one hmul
  have hq2pos : 0 < q2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hq2)
  have hr2pos : 0 < r2 := lt_of_lt_of_le hq2pos hqr
  have hα : (P * Pᵀ)⁻¹ s s = 1 / q2 := (eq_div_iff hq2).mpr hmul
  have hαr : 1 / r2 ≤ (P * Pᵀ)⁻¹ s s := by
    rw [hα]
    exact one_div_le_one_div_of_le hq2pos hqr
  have hd2 : 0 < d s ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (hd s)))
  -- monotonicity in the set of indices
  have hmono : ∀ K K' : Finset ι, K ⊆ K' → bonus u c K s ≤ bonus u c K' s := fun K K' h =>
    sum_le_sum_of_subset_of_nonneg h fun i _ _ => div_nonneg (sq_nonneg _) (hc i).le
  refine ⟨⟨h1, h1'⟩, ⟨hα, hαr, fun hS => ?_⟩, hmono, fun K => ?_⟩
  · have hr1 := norm_row_sq_le_one hS s
    have h1α : 1 ≤ (P * Pᵀ)⁻¹ s s := le_trans ((one_le_one_div hr2pos hr1)) hαr
    refine ⟨h1α, ?_⟩
    rw [h1']
    exact div_le_div_of_nonneg_right h1α hd2.le
  -- Cauchy–Schwarz
  have hcs : (∑ i ∈ K, u i s ^ 2) ^ 2 ≤ (∑ i ∈ K, u i s ^ 2 * c i) * bonus u c K s := by
    have h := sum_mul_sq_le_sq_mul_sq K (fun i => u i s * Real.sqrt (c i))
      (fun i => u i s / Real.sqrt (c i))
    have hsq : ∀ i, Real.sqrt (c i) ^ 2 = c i := fun i => Real.sq_sqrt (hc i).le
    have hne : ∀ i, Real.sqrt (c i) ≠ 0 := fun i => (Real.sqrt_pos.mpr (hc i)).ne'
    have e1 : ∀ i, u i s * Real.sqrt (c i) * (u i s / Real.sqrt (c i)) = u i s ^ 2 := by
      intro i
      field_simp [hne i]
    have e2 : ∀ i, (u i s * Real.sqrt (c i)) ^ 2 = u i s ^ 2 * c i := by
      intro i
      rw [mul_pow, hsq]
    have e3 : ∀ i, (u i s / Real.sqrt (c i)) ^ 2 = u i s ^ 2 / c i := by
      intro i
      rw [div_pow, hsq]
    simp only [e1, e2, e3] at h
    exact h
  have hsub : ∑ i ∈ K, u i s ^ 2 * c i ≤ d s ^ 2 * r2 := by
    rw [← aat_apply u c hu s]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ K) fun i _ _ =>
      mul_nonneg (sq_nonneg _) (hc i).le
  have hbnn : 0 ≤ bonus u c K s := sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hc i).le
  have hlow : (∑ i ∈ K, u i s ^ 2) ^ 2 / (d s ^ 2 * r2) ≤ bonus u c K s := by
    rw [div_le_iff₀ (mul_pos hd2 hr2pos)]
    calc (∑ i ∈ K, u i s ^ 2) ^ 2 ≤ (∑ i ∈ K, u i s ^ 2 * c i) * bonus u c K s := hcs
      _ ≤ d s ^ 2 * r2 * bonus u c K s := mul_le_mul_of_nonneg_right hsub hbnn
      _ = bonus u c K s * (d s ^ 2 * r2) := by ring
  refine ⟨hlow, ?_, fun hS => ?_⟩
  · rw [← h1']
    exact hmono K univ (subset_univ K)
  · have hr1 := norm_row_sq_le_one hS s
    refine le_trans ?_ hlow
    refine div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hd2 hr2pos) ?_
    nlinarith

end Cslib.Algorithms.Lean.MarkovDecision.SpectralFeatureBonus
