/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# A feasibility test for two-sided diagonal preconditioning

Bounds on the squared singular values give scalar bounds on the Gram matrix of the scaled
rectangular matrix. Removing the right diagonal congruence yields two matrix inequalities linear
in the diagonal certificates at a fixed threshold. A common rescaling makes every entry of
the left certificate at least one without changing either inequality.
-/

open Finset
open scoped MatrixOrder

namespace Matrix
namespace TwoSidedFeasibility

private abbrev R (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

private lemma diagonal_le {n : ℕ} (x y : Fin n → ℝ) :
    diagonal x ≤ diagonal y ↔ ∀ i, x i ≤ y i := by
  rw [Matrix.le_iff, diagonal_sub, posSemidef_diagonal_iff]; simp [sub_nonneg]

-- Diagonalize the Gram operator in its orthonormal eigenbasis. Its first and last ordered
-- eigenvalues are exactly the squares of the extreme singular values of the rectangular map.
private lemma gram_interval {m n : ℕ} (F : R m (n + 1)) (a b : ℝ) :
    (a • (1 : R (n + 1) (n + 1)) ≤ Fᵀ * F ∧ Fᵀ * F ≤ b • (1 : R (n + 1) (n + 1))) ↔
    a ≤ F.toEuclideanLin.singularValues n ^ 2 ∧ F.toEuclideanLin.singularValues 0 ^ 2 ≤ b := by
  let T := F.toEuclideanLin
  have dim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 := by simp
  let h := T.isSymmetric_adjoint_comp_self
  let v := h.eigenvectorBasis dim
  let e := (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin (n + 1)) (n := Fin (n + 1))).trans
    (LinearMap.toMatrix v.toBasis v.toBasis)
  have order (C D : R (n + 1) (n + 1)) : C ≤ D ↔ e C ≤ e D := by
    rw [Matrix.le_iff, Matrix.le_iff, ← map_sub]
    exact Matrix.isPositive_toEuclideanLin_iff.symm.trans (LinearMap.posSemidef_toMatrix_iff v).symm
  have scalar (c : ℝ) : e (c • 1) = diagonal fun _ => c := by
    rw [map_smul]; change c • (LinearMap.toMatrix v.toBasis v.toBasis ((toLpLin 2 2) 1)) = _
    rw [toLpLin_one, LinearMap.toMatrix_id]; ext i j; by_cases hij : i = j <;> simp [hij]
  have gram : e (Fᵀ * F) = diagonal (fun i : Fin (n + 1) => T.singularValues i.val ^ 2) := by
    have ht : (Fᵀ * F).toEuclideanLin = T.adjoint ∘ₗ T := by
      rw [toLpLin_mul_same]; congr 1; exact F.toEuclideanLin_conjTranspose_eq_adjoint
    change LinearMap.toMatrix v.toBasis v.toBasis (Fᵀ * F).toEuclideanLin = _
    rw [ht, h.toMatrix_eigenvectorBasis dim]; apply congrArg diagonal; funext i
    exact (T.sq_singularValues_fin dim i).symm
  rw [order, order (Fᵀ * F), scalar, scalar, gram, diagonal_le, diagonal_le]
  constructor
  · rintro ⟨lo, hi⟩; exact ⟨lo (Fin.last n), hi 0⟩
  · rintro ⟨lo, hi⟩; constructor
    · intro i; apply lo.trans
      exact pow_le_pow_left₀ (T.singularValues_nonneg n)
        (T.singularValues_antitone (by omega : i.val ≤ n)) 2
    · intro i; exact (pow_le_pow_left₀ (T.singularValues_nonneg _)
        (T.singularValues_antitone (Nat.zero_le i.val)) 2).trans hi

private lemma diag_unit {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) : IsUnit (diagonal p) :=
  isUnit_diagonal.mpr <| Pi.isUnit_iff.mpr fun i => isUnit_iff_ne_zero.mpr (hp i).ne'

private lemma scale_le {n : ℕ} {c : ℝ} (hc : 0 ≤ c) {M N : R n n} (h : M ≤ N) : c • M ≤ c • N := by
  rw [Matrix.le_iff, ← smul_sub]; exact (Matrix.le_iff.mp h).smul hc

private lemma congr_le {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 < r i) (P Q : R n n) :
    P ≤ Q ↔ diagonal r * P * diagonal r ≤ diagonal r * Q * diagonal r := by
  rw [Matrix.le_iff, Matrix.le_iff, ← sub_mul, ← mul_sub]
  have h := (Matrix.IsUnit.posSemidef_star_left_conjugate_iff (x := Q - P) (diag_unit hr)).symm
  simpa [star_eq_conjTranspose] using h

private lemma scaled_gram {m n : ℕ} (A : R m n) (l : Fin m → ℝ) (r : Fin n → ℝ) :
    let F := diagonal l * A * diagonal r
    Fᵀ * F = diagonal r * (Aᵀ * diagonal (fun i => l i ^ 2) * A) * diagonal r := by
  intro F
  have hl : diagonal (fun i => l i ^ 2) = diagonal l * diagonal l := by
    rw [diagonal_mul_diagonal]; exact congrArg diagonal (funext fun _ => sq _)
  simp only [hl, F, transpose_mul, diagonal_transpose, Matrix.mul_assoc]

-- Removing the right diagonal congruence converts the scalar endpoints to a diagonal sandwich.
private lemma weighted_interval {m n : ℕ} (A : R m (n + 1)) (l : Fin m → ℝ) (r y : Fin (n + 1) → ℝ)
    (hr : ∀ j, 0 < r j) (a g : ℝ) (hry : ∀ j, r j * y j * r j = a) :
    let F := diagonal l * A * diagonal r
    let M := Aᵀ * diagonal (fun i => l i ^ 2) * A
    (diagonal y ≤ M ∧ M ≤ g ^ 2 • diagonal y) ↔ a ≤ F.toEuclideanLin.singularValues n ^ 2 ∧
      F.toEuclideanLin.singularValues 0 ^ 2 ≤ g ^ 2 * a := by
  intro F M
  have da : diagonal r * diagonal y * diagonal r = a • 1 := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
    · subst j; simp [hry]
    · simp [hij]
  rw [congr_le hr (diagonal y), congr_le hr M, da, Matrix.mul_smul, Matrix.smul_mul, da, smul_smul]
  rw [← scaled_gram A l r, ← gram_interval F a (g ^ 2 * a)]

private lemma scaled_injective {m n : ℕ} (A : R m n) (hA : Function.Injective A.mulVec)
    (l : Fin m → ℝ) (r : Fin n → ℝ) (hl : ∀ i, 0 < l i) (hr : ∀ j, 0 < r j) :
    Function.Injective (diagonal l * A * diagonal r).toEuclideanLin := by
  intro x y he; apply (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).injective
  have h := congrArg WithLp.ofLp he
  change ((diagonal l * A * diagonal r) *ᵥ x.ofLp) = ((diagonal l * A * diagonal r) *ᵥ y.ofLp) at h
  simp only [← Matrix.mulVec_mulVec] at h
  exact mulVec_injective_of_isUnit (diag_unit hr) (hA (mulVec_injective_of_isUnit (diag_unit hl) h))

end TwoSidedFeasibility

open TwoSidedFeasibility in
/-- **Feasibility of two-sided diagonal preconditioning.** Let $A$ be a real matrix with full
column rank and at least one column. For $\gamma\ge1$, there exist positive diagonal matrices
$L,R$ with $\kappa_2(LAR)\le\gamma$ if and only if there exist diagonal matrices $X\succeq I$ and
$Y\succ0$ with $Y\preceq A^{\mathsf T}XA\preceq\gamma^2Y$. The condition number is the largest
singular value divided by the smallest column singular value. The inequalities between symmetric
matrices are in the positive semidefinite order.

Source: Z. Qu, W. Gao, O. Hinder, Y. Ye and Z. Zhou, *Optimal Diagonal Preconditioning*,
Operations Research 73 (2025), no. 3, 1479–1495 (https://doi.org/10.1287/opre.2022.0592).
Its arXiv version, read in arXiv:2209.00809v2, §2.1, p. 7, (5)
(https://arxiv.org/pdf/2209.00809v2#page=7), gives the normalized two-sided reformulation and
notes that the column-side diagonal is forced to be positive. Here the bound is stated at a
fixed achievable threshold, with $\gamma^2$ as the Gram condition threshold; no attainment of
a minimum is asserted. -/
public theorem two_sided_diagonal_scaling_feasible_iff {m n : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) ℝ)
    (hA : Function.Injective A.mulVec) (γ : ℝ) (hγ : 1 ≤ γ) :
    (∃ (l : Fin m → ℝ) (r : Fin (n + 1) → ℝ), (∀ i, 0 < l i) ∧ (∀ j, 0 < r j) ∧
      let σ := (diagonal l * A * diagonal r).toEuclideanLin.singularValues
      σ 0 / σ n ≤ γ) ↔
    ∃ (x : Fin m → ℝ) (y : Fin (n + 1) → ℝ), (∀ i, 1 ≤ x i) ∧ (∀ j, 0 < y j) ∧
      diagonal y ≤ Aᵀ * diagonal x * A ∧ Aᵀ * diagonal x * A ≤ γ ^ 2 • diagonal y := by
  constructor
  · rintro ⟨l, r, hl, hr, hcond⟩
    let F := diagonal l * A * diagonal r
    let σ := F.toEuclideanLin.singularValues
    change σ 0 / σ n ≤ γ at hcond
    have hn : 0 < σ n := F.toEuclideanLin.injective_iff_forall_lt_finrank_singularValues_pos.mp
      (scaled_injective A hA l r hl hr) n (by simp)
    let y j := σ n ^ 2 / (r j) ^ 2
    have hy (j) : 0 < y j := div_pos (sq_pos_of_pos hn) (sq_pos_of_pos (hr j))
    have hry (j) : r j * y j * r j = σ n ^ 2 := by dsimp [y]; field_simp [(hr j).ne']
    obtain ⟨lo, hi⟩ := (weighted_interval A l r y hr (σ n ^ 2) γ hry).mpr
      ⟨le_rfl, (pow_le_pow_left₀ (F.toEuclideanLin.singularValues_nonneg 0)
        ((div_le_iff₀ hn).mp hcond) 2).trans_eq (mul_pow ..)⟩
    -- Multiply both certificates by the same c to arrange X ≥ I, even on a zero row of A.
    let c : ℝ := 1 + ∑ i, (l i ^ 2)⁻¹
    have hc : 0 < c := by dsimp [c]; positivity
    have dm {k : ℕ} (p : Fin k → ℝ) : diagonal (fun i => c * p i) = c • diagonal p :=
      diagonal_smul c p
    have mg : Aᵀ * diagonal (fun i => c * l i ^ 2) * A =
        c • (Aᵀ * diagonal (fun i => l i ^ 2) * A) := by
      rw [dm (fun i => l i ^ 2), Matrix.mul_smul, Matrix.smul_mul]
    refine ⟨fun i => c * l i ^ 2, fun j => c * y j, ?_, fun j => mul_pos hc (hy j), ?_, ?_⟩
    · intro i
      have hle : (l i ^ 2)⁻¹ ≤ ∑ k, (l k ^ 2)⁻¹ := single_le_sum (f := fun k => (l k ^ 2)⁻¹)
        (fun k _ => inv_nonneg.mpr (sq_nonneg _)) (mem_univ i)
      have h' : (l i ^ 2)⁻¹ ≤ c := by dsimp [c]; linarith
      exact (inv_le_iff_one_le_mul₀ (sq_pos_of_pos (hl i))).mp h'
    · rw [mg, dm]; exact scale_le hc.le lo
    · rw [mg, dm, smul_comm (γ ^ 2) c]; exact scale_le hc.le hi
  · rintro ⟨x, y, hx, hy, lo, hi⟩
    let l i := Real.sqrt (x i)
    let r j := (Real.sqrt (y j))⁻¹
    have hl (i) : 0 < l i := Real.sqrt_pos.mpr (zero_lt_one.trans_le (hx i))
    have hr (j) : 0 < r j := inv_pos.mpr (Real.sqrt_pos.mpr (hy j))
    have hry (j) : r j * y j * r j = 1 := by
      dsimp [r]; field_simp [(Real.sqrt_pos.mpr (hy j)).ne']; nlinarith [Real.sq_sqrt (hy j).le]
    have he : (fun i => l i ^ 2) = x := funext fun i => Real.sq_sqrt (zero_le_one.trans (hx i))
    have hb := (weighted_interval A l r y hr 1 γ hry).mp (by simpa only [he] using And.intro lo hi)
    let σ := (diagonal l * A * diagonal r).toEuclideanLin.singularValues
    change 1 ≤ σ n ^ 2 ∧ σ 0 ^ 2 ≤ γ ^ 2 * 1 at hb
    have hn : 1 ≤ σ n := by
      nlinarith [hb.1, (diagonal l * A * diagonal r).toEuclideanLin.singularValues_nonneg n]
    have h0 : σ 0 ≤ γ := le_of_sq_le_sq (by simpa using hb.2) (zero_le_one.trans hγ)
    exact ⟨l, r, hl, hr, (div_le_iff₀ (zero_lt_one.trans_le hn)).mpr
      (h0.trans (le_mul_of_one_le_right (zero_le_one.trans hγ) hn))⟩

end Matrix
