/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Graph.LaplacianScore
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Positivity

/-!
# Fitting functional connectivity in structural Laplacian modes

At a fixed time, project the normalized functional Laplacian onto the diagonal matrices
in a chosen structural eigenbasis. Undoing the normalization uses the *original* functional
strengths, not the row sums of the fit. The error is measured before undoing normalization.

The model follows the ATLAS page *Laplacian eigenmode approximation of a functional network*,
sections **Structural eigenmodes**, **Functional network** and **Eigenmode approximation**.
The least-squares and exactness results are derived here.
-/

@[expose] public section

namespace Connectome

open Matrix WeightedGraphSignal
open scoped Matrix.Norms.Frobenius

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For a finite functional network $W$ at a fixed time and a matrix $Z$ of structural
modes, set $K$ to the diagonal matrix of row sums of $W$ and $Q=K^{-1/2}(K-W)K^{-1/2}$.
Keep just the diagonal $P$ of $Z^\top QZ$ in mode coordinates. The reconstructed network
is $K-K^{1/2}ZPZ^\top K^{1/2}$. The formula uses real square roots (zero for negative
arguments) and $0^{-1}=0$; its network interpretation uses positive strengths and an
orthogonal mode matrix. -/
noncomputable def functionalEigenmodeApproximation (W Z : Matrix V V ℝ) : Matrix V V ℝ :=
  let S := diagonal fun i => √(degree W i)
  let p := (Zᵀ * normalized W * Z).diag
  diagonal (degree W) - S * (Z * diagonal p * Zᵀ) * S

private theorem mode_energy (A Z : Matrix V V ℝ) (hA : A.IsSymm) (ha : ∀ i j, 0 ≤ A i j)
    (hd : ∀ i, 0 < degree A i) (hZ : Zᵀ * Z = 1) (i : V) :
    (Zᵀ * normalized A * Z) i i = edgeEnergy A (fun v => Z v i / √(degree A v)) ∧
    (Zᵀ * normalized A * Z) i i ∈ Set.Icc (0 : ℝ) 2 := by
  have he : (Zᵀ * normalized A * Z) i i = edgeEnergy A (fun v => Z v i / √(degree A v)) := by
    rw [Matrix.mul_assoc]
    exact normalized_quadratic A hA (Z.col i)
  have hu : (∑ v, degree A v * (Z v i / √(degree A v)) ^ 2) = 1 := by
    calc
      _ = (Zᵀ * Z) i i := by
        rw [Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro v _
        rw [div_pow, Real.sq_sqrt (hd v).le, mul_div_cancel₀ _ (hd v).ne', sq, transpose_apply]
      _ = 1 := by rw [hZ, Matrix.one_apply_eq]
  refine ⟨he, ?_⟩
  rw [he]
  simpa only [Set.mem_Icc, hu, mul_one] using
    edgeEnergy_bounds A hA ha (fun v => Z v i / √(degree A v))

/-- On a finite nonempty network with symmetric nonnegative structural weights $A$ and
positive row sums $d_v$, let $Q$ be its symmetrically normalized Laplacian. For any
orthogonal diagonalization $Q=Z\operatorname{diag}(\mu)Z^\top$, the vector with entries
$\sqrt{d_v}/\sqrt{\sum_u d_u}$ is a unit zero mode. Each $\mu_i$ lies in $[0,2]$ and
equals half the sum over ordered pairs $u,v$ of
$A_{uv}(Z_{ui}/\sqrt{d_u}-Z_{vi}/\sqrt{d_v})^2$. -/
theorem structuralModeEnergy [Nonempty V] (A Z : Matrix V V ℝ) (μ : V → ℝ)
    (hA : A.IsSymm) (ha : ∀ i j, 0 ≤ A i j) (hd : ∀ i, 0 < degree A i)
    (hZ : Zᵀ * Z = 1) (hμ : normalized A = Z * diagonal μ * Zᵀ) :
    let z₀ := fun v => √(degree A v) / √(∑ u, degree A u)
    z₀ ⬝ᵥ z₀ = 1 ∧ normalized A *ᵥ z₀ = 0 ∧
      ∀ i, μ i = edgeEnergy A (fun v => Z v i / √(degree A v)) ∧ μ i ∈ Set.Icc (0 : ℝ) 2 := by
  intro z₀
  have hv : 0 < ∑ u, degree A u := Finset.sum_pos (fun i _ => hd i) Finset.univ_nonempty
  refine ⟨?_, ?_, fun i => ?_⟩
  · simp only [z₀, dotProduct, ← sq, div_pow, Real.sq_sqrt (hd _).le, Real.sq_sqrt hv.le,
      ← Finset.sum_div, div_self hv.ne']
  · have hz : z₀ = (√(∑ u, degree A u))⁻¹ • ⇑(scaled A 1) := by
      funext v
      simp [z₀, scaled, div_eq_inv_mul]
    rw [hz, Matrix.mulVec_smul, normalized_mulVec_scaled_one A hA hd, smul_zero]
  · have he := mode_energy A Z hA ha hd hZ i
    rw [hμ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hZ, one_mul, Matrix.mul_assoc, hZ,
      mul_one, diagonal_apply_eq] at he
    exact he

private theorem frobenius_sq (M : Matrix V V ℝ) : ‖M‖ ^ 2 = (M * Mᵀ).trace := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, trace, diag, Matrix.mul_apply,
    transpose_apply, ← sq]

private theorem rotate_error (M Z : Matrix V V ℝ) (hZ : Zᵀ * Z = 1) (p : V → ℝ) :
    ‖M - Z * diagonal p * Zᵀ‖ ^ 2 = ‖Zᵀ * M * Z - diagonal p‖ ^ 2 := by
  have hz : Z * Zᵀ = 1 := mul_eq_one_comm.mp hZ
  have hrot (X : Matrix V V ℝ) : ‖Zᵀ * X * Z‖ ^ 2 = ‖X‖ ^ 2 := by
    rw [frobenius_sq, frobenius_sq, transpose_mul, transpose_mul, transpose_transpose,
      ← Matrix.mul_assoc, Matrix.mul_assoc (Zᵀ * X), hz, mul_one, ← Matrix.mul_assoc,
      trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hz, one_mul]
  rw [← hrot (M - _), Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc Zᵀ,
    ← Matrix.mul_assoc Zᵀ, hZ, one_mul, Matrix.mul_assoc (diagonal p), hZ, mul_one]

private theorem diagonal_fit (B : Matrix V V ℝ) (q : V → ℝ) :
    ‖B - diagonal q‖ ^ 2 = ‖B - diagonal B.diag‖ ^ 2 + ∑ i, (B i i - q i) ^ 2 := by
  rw [frobenius_sq, frobenius_sq, trace, trace, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [diag, Matrix.mul_apply, transpose_apply, Matrix.sub_apply]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun j => (B i j - diagonal B.diag i j) *
      (B i j - diagonal B.diag i j)) (Finset.mem_univ i)]
  simp only [diagonal_apply_eq, diag, sub_self, zero_mul, add_zero, sq]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [diagonal_apply_ne _ (Finset.mem_erase.mp hj).1.symm,
    diagonal_apply_ne _ (Finset.mem_erase.mp hj).1.symm]

private theorem minimizer_iff (M Z : Matrix V V ℝ) (hZ : Zᵀ * Z = 1) (q : V → ℝ) :
    (∀ r, ‖M - Z * diagonal q * Zᵀ‖ ≤ ‖M - Z * diagonal r * Zᵀ‖) ↔
      q = (Zᵀ * M * Z).diag := by
  let B := Zᵀ * M * Z
  have h (r : V → ℝ) : ‖M - Z * diagonal r * Zᵀ‖ ^ 2 =
      ‖B - diagonal B.diag‖ ^ 2 + ∑ i, (B i i - r i) ^ 2 :=
    (rotate_error M Z hZ r).trans (diagonal_fit B r)
  constructor
  · intro hq
    have hl := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hq B.diag)
    rw [h q, rotate_error M Z hZ B.diag] at hl
    have hs : (∑ i, (B i i - q i) ^ 2) = 0 := by
      apply le_antisymm _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      exact le_of_add_le_add_left (hl.trans_eq (add_zero _).symm)
    funext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (B i i - q i))).mp
      hs i (Finset.mem_univ i)
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hi)).symm
  · rintro rfl r
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [rotate_error M Z hZ, h r]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem reconstruction_iff (W Z : Matrix V V ℝ) (hd : ∀ i, 0 < degree W i)
    (hZ : Zᵀ * Z = 1) : functionalEigenmodeApproximation W Z = W ↔
      (Zᵀ * normalized W * Z).IsDiag := by
  let S := diagonal fun i => √(degree W i)
  have hinv : S * invSqrtDegree W = 1 := by
    unfold S invSqrtDegree
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hd i)).ne'
  have cancel (X Y M N : Matrix V V ℝ) (h : X * Y = 1) : X * M * X = N ↔ M = Y * N * Y := by
    have aux (U T P : Matrix V V ℝ) (hu : U * T = 1) : U * (T * P * T) * U = P := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, one_mul, Matrix.mul_assoc,
        mul_eq_one_comm.mp hu, mul_one]
    constructor
    · rintro rfl; exact (aux Y X M (mul_eq_one_comm.mp h)).symm
    · rintro rfl; exact aux X Y N h
  have hz : Z * Zᵀ = 1 := mul_eq_one_comm.mp hZ
  unfold functionalEigenmodeApproximation
  dsimp only
  rw [sub_eq_iff_eq_add, add_comm W, ← sub_eq_iff_eq_add, eq_comm,
    cancel S _ _ _ hinv, ← laplacian, ← normalized,
    isDiag_iff_diagonal_diag]
  constructor
  · intro he
    conv_rhs => rw [← he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hZ, one_mul,
      Matrix.mul_assoc, hZ, mul_one]
  · intro he
    rw [he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hz, one_mul, Matrix.mul_assoc, hz, mul_one]

/-- At any fixed time, let $A,W$ be symmetric nonnegative structural and functional matrices
on a finite vertex set with positive row sums, and let $Q_A,Q_W$ be their symmetrically
normalized Laplacians. Given any orthogonal diagonalization $Q_A=Z\operatorname{diag}(\mu)Z^\top$,
the unique minimizer of $\|Q_W-Z\operatorname{diag}(q)Z^\top\|_F$ over real weights is
$p_i=z_i^\top Q_W z_i$ for the columns $z_i$ of $Z$. Writing $s_v$ for the row sums
of $W$, each $p_i$ lies in $[0,2]$ and equals half the sum over ordered pairs $u,v$ of
$W_{uv}(Z_{ui}/\sqrt{s_u}-Z_{vi}/\sqrt{s_v})^2$. The reconstruction
$K-K^{1/2}Z\operatorname{diag}(p)Z^\top K^{1/2}$, with $K=\operatorname{diag}(s)$,
gives $W$ exactly iff $Z^\top Q_W Z$ is diagonal;
when the structural eigenvalues are distinct, equivalently iff $Q_A Q_W=Q_W Q_A$.
The structural weight assumptions specify the network model; once its diagonalization
is given, the fit uses only that identity and orthogonality. The result also holds for
empty matrices, with the empty weight vector. -/
theorem laplacianEigenmodeApproximation (A W Z : Matrix V V ℝ) (μ : V → ℝ)
    (_hA : A.IsSymm) (_ha : ∀ i j, 0 ≤ A i j) (_hdA : ∀ i, 0 < degree A i)
    (hW : W.IsSymm) (hw : ∀ i j, 0 ≤ W i j) (hdW : ∀ i, 0 < degree W i)
    (hZ : Zᵀ * Z = 1) (hμ : normalized A = Z * diagonal μ * Zᵀ) :
    let p := fun i => Z.col i ⬝ᵥ (normalized W *ᵥ Z.col i)
    let err := fun q => ‖normalized W - Z * diagonal q * Zᵀ‖
    (∀ q, (∀ r, err q ≤ err r) ↔ q = p) ∧
    (∀ i, p i = edgeEnergy W (fun v => Z v i / √(degree W v)) ∧ p i ∈ Set.Icc (0 : ℝ) 2) ∧
    (functionalEigenmodeApproximation W Z = W ↔ (Zᵀ * normalized W * Z).IsDiag) ∧
    (Function.Injective μ → (functionalEigenmodeApproximation W Z = W ↔
      Commute (normalized A) (normalized W))) := by
  intro p err
  have hp : (Zᵀ * normalized W * Z).diag = p := by rw [Matrix.mul_assoc]; rfl
  have hex := reconstruction_iff W Z hdW hZ
  refine ⟨fun q => (minimizer_iff (normalized W) Z hZ q).trans (by rw [hp]), ?_, hex, ?_⟩
  · intro i
    rw [← hp]
    exact mode_energy W Z hW hw hdW hZ i
  · intro hinj
    rw [hex, hμ]
    let B := Zᵀ * normalized W * Z
    have hz : Z * Zᵀ = 1 := mul_eq_one_comm.mp hZ
    have restore : Z * B * Zᵀ = normalized W := by
      unfold B
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hz, one_mul, Matrix.mul_assoc, hz, mul_one]
    have prod (X Y : Matrix V V ℝ) :
        Z * X * Zᵀ * (Z * Y * Zᵀ) = Z * (X * Y) * Zᵀ := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (Z * X), hZ, mul_one,
        Matrix.mul_assoc Z X]
    constructor
    · intro hb
      change B.IsDiag at hb
      change _ * normalized W = normalized W * _
      rw [← restore, prod, prod, ← hb.diagonal_diag, (Matrix.commute_diagonal μ B.diag).eq]
    · intro hc
      have he := hc.eq
      rw [← restore, prod, prod] at he
      have hconj (X : Matrix V V ℝ) : Zᵀ * (Z * X * Zᵀ) * Z = X := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hZ, one_mul, Matrix.mul_assoc, hZ, mul_one]
      have he' := congrArg (fun X => Zᵀ * X * Z) he
      rw [hconj, hconj] at he'
      intro i j hij
      have hij' := congrArg (fun X : Matrix V V ℝ => X i j) he'
      rw [diagonal_mul, mul_diagonal, mul_comm (B i j)] at hij'
      exact (mul_eq_zero.mp ((sub_mul (μ i) (μ j) (B i j)).trans
        (sub_eq_zero.mpr hij'))).resolve_left (sub_ne_zero.mpr (hinj.ne hij))

end Connectome
