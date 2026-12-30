/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MoorePenrose
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Least-norm lifts of a matrix product and a rank-one tie

A fixed attainable output of the map $X\mapsto BXC$ has a unique least-Frobenius-norm lift.
The fitted output of a rank-constrained approximation need not be unique. Even if each optimal
output is lifted separately with minimum norm, the resulting parameter norms can differ.
In a real two-dimensional target, they can fill a whole interval.
-/

open Matrix Finset
open scoped Matrix.Norms.Frobenius

namespace Matrix.LeastNormLift

private abbrev M2 := Matrix (Fin 2) (Fin 2) ℝ
private abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ
private abbrev V2 := Fin 2 → ℝ
private abbrev V3 := Fin 3 → ℝ
private noncomputable def lift {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (B : Matrix m p ℝ) (C : Matrix q n ℝ) (Y : Matrix m n ℝ) : Matrix p q ℝ :=
  B.moorePenrose * Y * C.moorePenrose

section

variable {m n : Type*} [Fintype m] [Fintype n]

private theorem frobenius_sq (A : Matrix m n ℝ) : ‖A‖ ^ 2 = (A * Aᵀ).trace := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Real.norm_eq_abs, sq]

/- Symmetry of the factors makes the two-sided map self-adjoint for the trace pairing. -/
private theorem project_adjoint (X Y : Matrix m n ℝ) (P : Matrix m m ℝ) (Q : Matrix n n ℝ)
    (hPs : Pᵀ = P) (hQs : Qᵀ = Q) :
    (P * X * Q * Yᵀ).trace = (X * (P * Y * Q)ᵀ).trace := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hPs, hQs]
  calc
    _ = (P * (X * (Q * Yᵀ))).trace := by simp only [Matrix.mul_assoc]
    _ = (X * (Q * Yᵀ) * P).trace := Matrix.trace_mul_comm ..
    _ = _ := by simp only [Matrix.mul_assoc]

/- The projection `P * X * Q` and its residual split the squared Frobenius norm of `X`. -/
private theorem pythag (X : Matrix m n ℝ) (P : Matrix m m ℝ) (Q : Matrix n n ℝ)
    (hPs : Pᵀ = P) (hPi : P * P = P) (hQs : Qᵀ = Q) (hQi : Q * Q = Q) :
    ‖X‖ ^ 2 = ‖P * X * Q‖ ^ 2 + ‖X - P * X * Q‖ ^ 2 := by
  let Y := P * X * Q
  let R := X - Y
  have hfix : P * Y * Q = Y := calc
    _ = (P * P) * X * (Q * Q) := by simp only [Y, Matrix.mul_assoc]
    _ = Y := by rw [hPi, hQi]
  have hkill : P * R * Q = 0 := by
    rw [show R = X - Y from rfl, Matrix.mul_sub, Matrix.sub_mul, hfix]
    exact sub_self Y
  have horth : (Y * Rᵀ).trace = 0 := by
    change (P * X * Q * Rᵀ).trace = 0
    rw [project_adjoint X R P Q hPs hQs, hkill]
    simp
  have horth' : (R * Yᵀ).trace = 0 := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose, horth]
  have hsum : Y + R = X := by dsimp only [R]; abel
  change ‖X‖ ^ 2 = ‖Y‖ ^ 2 + ‖R‖ ^ 2
  calc
    _ = ((Y + R) * (Y + R)ᵀ).trace := by rw [hsum, frobenius_sq]
    _ = _ := by
      simp only [frobenius_sq, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add,
        Matrix.trace_add, horth, horth', add_zero, zero_add]

end

private theorem fiber_properties {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (B : Matrix m p ℝ) (C : Matrix q n ℝ) (Y : Matrix m n ℝ)
    (hY : ∃ W, B * W * C = Y) :
    B * lift B C Y * C = Y ∧ ∀ X, B * X * C = Y →
      ‖X‖ ^ 2 = ‖lift B C Y‖ ^ 2 + ‖X - lift B C Y‖ ^ 2 ∧
      ‖lift B C Y‖ ≤ ‖X‖ ∧ (‖X‖ = ‖lift B C Y‖ ↔ X = lift B C Y) := by
  have hB := isMoorePenroseInverse_moorePenrose B
  have hC := isMoorePenroseInverse_moorePenrose C
  constructor
  · obtain ⟨W, rfl⟩ := hY
    calc
      _ = (B * B.moorePenrose * B) * W * (C * C.moorePenrose * C) := by
        simp only [lift, Matrix.mul_assoc]
      _ = _ := by rw [hB.1, hC.1]
  · intro X hx
    have hp : (B.moorePenrose * B) * (B.moorePenrose * B) = B.moorePenrose * B := by
      rw [← Matrix.mul_assoc, hB.2.1]
    have hq : (C * C.moorePenrose) * (C * C.moorePenrose) = C * C.moorePenrose := by
      rw [← Matrix.mul_assoc, hC.1]
    have hform : (B.moorePenrose * B) * X * (C * C.moorePenrose) = lift B C Y := by
      simp only [← hx, lift, Matrix.mul_assoc]
    have he := pythag X _ _ hB.2.2.2 hp hC.2.2.1 hq
    rw [hform] at he
    refine ⟨he, ?_, ⟨fun h ↦ ?_, fun h ↦ congrArg norm h⟩⟩
    · nlinarith [norm_nonneg X, norm_nonneg (lift B C Y), sq_nonneg ‖X - lift B C Y‖]
    · apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      rw [h] at he
      nlinarith

/-- **Unique least-Frobenius-norm solution for a fixed attainable matrix product.**

Given a real matrix $Y$ in the image of $X\mapsto BXC$, put $X_0=B^\dagger Y C^\dagger$.
Then $BX_0C=Y$. For every other lift $X$, the squared Frobenius norms satisfy
$\|X\|_F^2=\|X_0\|_F^2+\|X-X_0\|_F^2$. Equality of the two lift norms forces $X=X_0$.
Neither $B$ nor $C$ needs full rank.

Source: G. Carere and H. C. Lie, *Generalised Rank-Constrained Approximations of Hilbert–Schmidt
Operators on Separable Hilbert Spaces and Applications*, Numer. Funct. Anal. Optim. 47 (2026),
nos. 7–10, 121–163, [DOI](https://doi.org/10.1080/01630563.2025.2598467), read in
[arXiv:2408.05104v4](https://arxiv.org/pdf/2408.05104v4),
Example 2.1 and (2.5)–(2.6), pp. 4–5, distinguish minimality at fixed output from minimality
across outputs and describe two-sided compression. The stated real matrix identity and its
uniqueness conclusion for every attainable output are proved here. -/
public theorem unique_least_lift {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (B : Matrix m p ℝ) (C : Matrix q n ℝ) (Y : Matrix m n ℝ) (hY : ∃ X, B * X * C = Y) :
    let X₀ := B.moorePenrose * Y * C.moorePenrose
    B * X₀ * C = Y ∧ ∀ X, B * X * C = Y →
      ‖X‖ ^ 2 = ‖X₀‖ ^ 2 + ‖X - X₀‖ ^ 2 ∧ ‖X₀‖ ≤ ‖X‖ ∧ (‖X‖ = ‖X₀‖ ↔ X = X₀) := by
  exact fiber_properties B C Y hY

namespace CarereLie

/-- **Observation matrix for the rank-one lift example.**

The matrix takes $(u,v,w)$ to $(u,v/2)$. With $C=B^T$ and target $I_2$, a $3\times3$
parameter matrix $X$ produces the fitted matrix $BXB^T$.

Source: G. Carere and H. C. Lie, *Generalised Rank-Constrained Approximations of Hilbert–Schmidt
Operators on Separable Hilbert Spaces and Applications*, Numer. Funct. Anal. Optim. 47 (2026),
nos. 7–10, 121–163, [DOI](https://doi.org/10.1080/01630563.2025.2598467), read in
[arXiv:2408.05104v4, Example 2.1, (2.4), p. 4](https://arxiv.org/pdf/2408.05104v4#page=4).
This is the real case of their matrix. -/
@[expose] public noncomputable def observation : Matrix (Fin 2) (Fin 3) ℝ :=
  !![1, 0, 0; 0, 1 / 2, 0]

/-- **Optimal parameters in the rank-one approximation of the identity.**

A parameter $X$ must have rank at most one and attain the smallest Frobenius distance
from $I_2$ to $BXB^T$ among all such parameters.

Source: G. Carere and H. C. Lie, *Generalised Rank-Constrained Approximations of Hilbert–Schmidt
Operators on Separable Hilbert Spaces and Applications*, Numer. Funct. Anal. Optim. 47 (2026),
nos. 7–10, 121–163, [DOI](https://doi.org/10.1080/01630563.2025.2598467), read in
[arXiv:2408.05104v4, (2.2) and Example 2.1, p. 4](https://arxiv.org/pdf/2408.05104v4#page=4).
This is their minimization problem for the displayed data restricted to real matrices. -/
@[expose] public def IsOptimal (X : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  X.rank ≤ 1 ∧ ∀ T : Matrix (Fin 3) (Fin 3) ℝ, T.rank ≤ 1 →
    ‖1 - observation * X * observationᵀ‖ ≤ ‖1 - observation * T * observationᵀ‖

private noncomputable def B : Matrix (Fin 2) (Fin 3) ℝ := observation
private noncomputable def out (X : M3) : M2 := B * X * Bᵀ
private noncomputable def proj (z : V2) : M2 := vecMulVec z z
private noncomputable def stretch (z : V2) : V3 := ![z 0, 2 * z 1, 0]
private noncomputable def L (z : V2) : M3 := vecMulVec (stretch z) (stretch z)
private def UnitV (z : V2) : Prop := (z 0)^2 + (z 1)^2 = 1
private abbrev Best := IsOptimal

private lemma frobenius_sq_two (A : M2) :
    ‖A‖ ^ 2 = (A 0 0 ^ 2 + A 0 1 ^ 2) + (A 1 0 ^ 2 + A 1 1 ^ 2) := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Fin.sum_univ_two, Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma error_sq_sub_one (Z : M2) (hr : Z.rank ≤ 1) :
    ‖(1 : M2) - Z‖ ^ 2 - 1 = (Z.trace - 1) ^ 2 + (Z 0 1 - Z 1 0) ^ 2 := by
  have hd : Z.det = 0 := by
    by_contra h
    simp [Matrix.rank_of_det_ne_zero h] at hr
  rw [Matrix.det_fin_two] at hd
  rw [frobenius_sq_two, Matrix.trace_fin_two]
  simp [Matrix.sub_apply]
  linear_combination -2 * hd

/- Every real two-by-two matrix of rank at most one has Frobenius distance at least one
from the identity. -/
private theorem one_le_error (Z : M2) (hr : Z.rank ≤ 1) : 1 ≤ ‖(1 : M2) - Z‖ := by
  apply (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp
  linarith [error_sq_sub_one Z hr, sq_nonneg (Z.trace - 1), sq_nonneg (Z 0 1 - Z 1 0)]

/- A real two-by-two matrix of rank at most one has Frobenius distance one from the
identity exactly when it is symmetric and has trace one. -/
private theorem error_eq_iff (Z : M2) (hr : Z.rank ≤ 1) :
    ‖(1 : M2) - Z‖ = 1 ↔ Z.trace = 1 ∧ Z.IsSymm := by
  have hs : Z.IsSymm ↔ Z 0 1 = Z 1 0 := by
    refine ⟨fun h ↦ h.apply 1 0, fun h ↦ Matrix.IsSymm.ext fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> first | rfl | exact h | exact h.symm
  rw [hs, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← sub_eq_zero,
    error_sq_sub_one Z hr, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
  simp [sub_eq_zero]

/- Every symmetric matrix of rank at most one and trace one is the outer product of a
unit vector with itself. -/
private theorem exists_proj (Z : M2) (hr : Z.rank ≤ 1) (ht : Z.trace = 1) (hs : Z.IsSymm) :
    ∃ z : V2, UnitV z ∧ Z = proj z := by
  rw [trace_fin_two] at ht
  have hdet : Z.det = 0 := by
    by_contra hn
    simp [rank_of_det_ne_zero hn] at hr
  rw [det_fin_two, hs.apply 0 1] at hdet
  have hprod : Z 0 0 * Z 1 1 = (Z 0 1) ^ 2 := by linarith only [hdet]
  obtain ⟨x, y, hx, hxy, hy⟩ : ∃ x y : ℝ,
      x ^ 2 = Z 0 0 ∧ x * y = Z 0 1 ∧ y ^ 2 = Z 1 1 := by
    by_cases ha : Z 0 0 = 0
    · have hc : Z 0 1 = 0 := by simpa [ha] using hprod.symm
      exact ⟨0, 1, by simp [ha], by simp [hc], by linarith⟩
    · have hd : Z 1 1 = 1 - Z 0 0 := by linarith
      have ha_pos : 0 < Z 0 0 := by
        rw [hd] at hprod
        apply lt_of_le_of_ne _ (Ne.symm ha)
        nlinarith only [hprod, sq_nonneg (Z 0 0), sq_nonneg (Z 0 1)]
      have hsqrt := Real.sq_sqrt ha_pos.le
      have hn := (Real.sqrt_pos.2 ha_pos).ne'
      refine ⟨√(Z 0 0), Z 0 1 / √(Z 0 0), hsqrt, ?_, ?_⟩
      · field_simp
      · rw [div_pow, hsqrt, div_eq_iff ha, mul_comm, hprod]
  refine ⟨![x, y], ?_, ?_⟩
  · change x ^ 2 + y ^ 2 = 1
    rwa [hx, hy]
  · ext i j
    fin_cases i <;> fin_cases j
    · exact (pow_two x ▸ hx).symm
    · exact hxy.symm
    · change Z 1 0 = y * x
      rw [hs.apply 0 1, mul_comm, hxy]
    · exact (pow_two y ▸ hy).symm

/- The outer product of any unit vector with itself has rank at most one, trace one,
and is symmetric. -/
private theorem proj_props {z : V2} (h : UnitV z) :
    (proj z).rank ≤ 1 ∧ (proj z).trace = 1 ∧ (proj z).IsSymm := by
  refine ⟨rank_vecMulVec_le z z, ?_, IsSymm.ext fun i j => mul_comm (z j) (z i)⟩
  simpa only [trace_fin_two, proj, vecMulVec_apply, UnitV, pow_two] using h

private def bInv : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 2; 0, 0]

private theorem B_mul_bInv : B * bInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [B, observation, bInv, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

private theorem penrose_B : IsMoorePenroseInverse B bInv := by
  refine ⟨by rw [B_mul_bInv, Matrix.one_mul], by rw [Matrix.mul_assoc, B_mul_bInv, Matrix.mul_one],
    by rw [B_mul_bInv, Matrix.transpose_one], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [B, observation, bInv, Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_succ]

/- The pseudoinverse reverses the scaling on the two coordinates retained by `B`. -/
private theorem moorePenrose_B : B.moorePenrose = !![1, 0; 0, 2; 0, 0] :=
  penrose_B.eq_moorePenrose.symm

/- Transposing the four Penrose equations identifies the pseudoinverse of `Bᵀ`. -/
private theorem moorePenrose_transpose_B : (Bᵀ).moorePenrose = B.moorePenroseᵀ := by
  rw [moorePenrose_B]
  change (Bᵀ).moorePenrose = bInvᵀ
  apply Eq.symm
  apply IsMoorePenroseInverse.eq_moorePenrose
  obtain ⟨h₁, h₂, h₃, h₄⟩ := penrose_B
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Matrix.transpose_mul, Matrix.mul_assoc] using congrArg Matrix.transpose h₁
  · simpa only [Matrix.transpose_mul, Matrix.mul_assoc] using congrArg Matrix.transpose h₂
  · simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using h₄.symm
  · simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using h₃.symm

private theorem bInv_mulVec (z : V2) : bInv *ᵥ z = stretch z := by
  funext i
  fin_cases i <;> simp [bInv, stretch, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/- Applying `out` to the stretched outer product recovers the original outer product. -/
private theorem out_lift (z : V2) : out (L z) = proj z := by
  have h : B *ᵥ stretch z = z := by
    rw [← bInv_mulVec, Matrix.mulVec_mulVec, B_mul_bInv, Matrix.one_mulVec]
  rw [out, L, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose, h, proj]

/- The outer product defining `L` has rank at most one, even when `z` vanishes. -/
private theorem rank_L (z : V2) : (L z).rank ≤ 1 :=
  Matrix.rank_vecMulVec_le (stretch z) (stretch z)

/- The Moore–Penrose lift of the outer product is the concrete matrix `L z`. -/
private theorem canonical_proj (z : V2) : lift B Bᵀ (proj z) = L z := by
  rw [lift, moorePenrose_transpose_B, ← penrose_B.eq_moorePenrose, proj, L,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose, bInv_mulVec]

/- For a unit vector, the stretch adds three times its squared second coordinate
 to the Frobenius norm of its outer product. -/
private theorem L_norm {z : V2} (h : UnitV z) : ‖L z‖ = 1 + 3 * (z 1) ^ 2 := by
  calc
    ‖L z‖ = Real.sqrt ((∑ i, (stretch z i) ^ 2) ^ 2) := by
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
      congr 1
      rw [sq (∑ i, (stretch z i) ^ 2), Finset.sum_mul_sum]
      simp only [L, Matrix.vecMulVec_apply, Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_pow]
    _ = ∑ i, (stretch z i) ^ 2 := Real.sqrt_sq (by positivity)
    _ = 1 + 3 * (z 1) ^ 2 := by
      rw [Fin.sum_univ_three]
      change (z 0) ^ 2 + (2 * z 1) ^ 2 + (0 : ℝ) ^ 2 = _
      nlinarith only [show (z 0) ^ 2 + (z 1) ^ 2 = 1 from h]

/- The lifted outer products of unit vectors attain every Frobenius norm in `[1, 4]`
 and no norm outside it. -/
private theorem norm_range : {t : ℝ | ∃ z : V2, UnitV z ∧ ‖L z‖ = t} = Set.Icc 1 4 := by
  ext t
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [L_norm hz]
    have hsum : (z 0) ^ 2 + (z 1) ^ 2 = 1 := hz
    exact ⟨by linarith [sq_nonneg (z 1)], by linarith [sq_nonneg (z 0)]⟩
  · rintro ⟨hlo, hhi⟩
    let z : V2 := ![Real.sqrt ((4 - t) / 3), Real.sqrt ((t - 1) / 3)]
    have hx : (z 0) ^ 2 = (4 - t) / 3 := Real.sq_sqrt (by linarith)
    have hy : (z 1) ^ 2 = (t - 1) / 3 := Real.sq_sqrt (by linarith)
    have hz : UnitV z := by
      unfold UnitV
      rw [hx, hy]
      ring
    exact ⟨z, hz, by rw [L_norm hz, hy]; ring⟩

private theorem image_rank (X : M3) (hx : X.rank ≤ 1) : (out X).rank ≤ 1 :=
  ((Matrix.rank_mul_le_left (B * X) Bᵀ).trans (Matrix.rank_mul_le_right B X)).trans hx

private theorem best_iff_error
    (hlow : ∀ Z : M2, Z.rank ≤ 1 → 1 ≤ ‖(1 : M2) - Z‖)
    (hunit : ∃ T : M3, T.rank ≤ 1 ∧ ‖(1 : M2) - out T‖ = 1) (X : M3) :
    Best X ↔ X.rank ≤ 1 ∧ ‖(1 : M2) - out X‖ = 1 := by
  obtain ⟨T, hT, ht⟩ := hunit
  constructor
  · intro hx
    refine ⟨hx.1, le_antisymm ((hx.2 T hT).trans_eq ht) (hlow _ (image_rank _ hx.1))⟩
  · rintro ⟨hr, he⟩
    refine ⟨hr, fun Y hy ↦ ?_⟩
    exact he.trans_le (hlow _ (image_rank _ hy))

private theorem realized_best {z : V2} (hz : UnitV z) : Best (L z) := by
  obtain ⟨hr, ht, hs⟩ := proj_props hz
  have he : ‖(1 : M2) - out (L z)‖ = 1 := by rw [out_lift]; exact (error_eq_iff _ hr).mpr ⟨ht, hs⟩
  exact ⟨rank_L _, fun T hT ↦ he.trans_le (one_le_error _ (image_rank _ hT))⟩

private theorem error_characterization (X : M3) :
    Best X ↔ X.rank ≤ 1 ∧ ‖(1 : M2) - out X‖ = 1 := by
  let e : V2 := ![1, 0]
  have hu : UnitV e := by norm_num [UnitV, e]
  obtain ⟨hr, ht, hs⟩ := proj_props hu
  apply best_iff_error one_le_error _ X
  exact ⟨L e, rank_L _, by rw [out_lift]; exact (error_eq_iff _ hr).mpr ⟨ht, hs⟩⟩

private theorem characterize_outputs (Y : M2) :
    (∃ X : M3, Best X ∧ out X = Y) ↔ ∃ z : V2, UnitV z ∧ Y = proj z := by
  constructor
  · rintro ⟨X, hX, rfl⟩
    have h := (error_characterization X).mp hX
    have hr := image_rank _ h.1
    obtain ⟨ht, hs⟩ := (error_eq_iff _ hr).mp h.2
    exact exists_proj _ hr ht hs
  · rintro ⟨z, hz, rfl⟩
    exact ⟨L z, realized_best hz, out_lift z⟩

/-- **All optimal outputs are unit-vector projectors in the real rank-one example.**

The optimal error is one. The optimal outputs are exactly $zz^T$ as $z$ ranges over the
unit circle, not just the two coordinate projectors. Every such output is attained by a
rank-one parameter: with $z=(u,v)$, take $y=(u,2v,0)$ and $X=yy^T$.

Source: G. Carere and H. C. Lie, *Generalised Rank-Constrained Approximations of Hilbert–Schmidt
Operators on Separable Hilbert Spaces and Applications*, Numer. Funct. Anal. Optim. 47 (2026),
nos. 7–10, 121–163, [DOI](https://doi.org/10.1080/01630563.2025.2598467), read in
[arXiv:2408.05104v4, Example 2.1, pp. 4–5](https://arxiv.org/pdf/2408.05104v4#page=4).
They exhibit the two coordinate outputs and their lifts. The characterization of all real
optimal outputs and the explicit witness for every unit direction are proved here. -/
public theorem optimal_outputs :
    (∀ X : Matrix (Fin 3) (Fin 3) ℝ, IsOptimal X ↔ X.rank ≤ 1 ∧
      ‖1 - observation * X * observationᵀ‖ = 1) ∧
    (∀ Y : Matrix (Fin 2) (Fin 2) ℝ,
      (∃ X, IsOptimal X ∧ observation * X * observationᵀ = Y) ↔
        ∃ z : Fin 2 → ℝ, z 0 ^ 2 + z 1 ^ 2 = 1 ∧ Y = vecMulVec z z) ∧
    ∀ z : Fin 2 → ℝ, z 0 ^ 2 + z 1 ^ 2 = 1 →
      let y : Fin 3 → ℝ := ![z 0, 2 * z 1, 0]
      IsOptimal (vecMulVec y y) ∧ observation * vecMulVec y y * observationᵀ = vecMulVec z z := by
  exact ⟨error_characterization, characterize_outputs, fun z hz ↦ ⟨realized_best hz, out_lift z⟩⟩

/-- **The minimum lift norms of optimal outputs fill the closed interval from one to four.**

For $Z=zz^T$, with $z=(u,v)$ on the real unit circle, its canonical lift is $yy^T$ with
$y=(u,2v,0)$. Its Frobenius norm is $1+3v^2$. As the output varies over all best rank-one
fits, the norms of the unique least-norm lifts attain every value in $[1,4]$ and no others.
This interval concerns the minimum within each output, not the norms of arbitrary lifts.

Source: G. Carere and H. C. Lie, *Generalised Rank-Constrained Approximations of Hilbert–Schmidt
Operators on Separable Hilbert Spaces and Applications*, Numer. Funct. Anal. Optim. 47 (2026),
nos. 7–10, 121–163, [DOI](https://doi.org/10.1080/01630563.2025.2598467), read in
[arXiv:2408.05104v4, Example 2.1, pp. 4–5](https://arxiv.org/pdf/2408.05104v4#page=4).
Their coordinate examples have norms one and four, and (2.5)–(2.6) distinguish output-wise
minimality. The formula for every unit direction and the full interval are proved here. -/
public theorem least_lift_norms :
    let B := observation
    (∀ z : Fin 2 → ℝ, z 0 ^ 2 + z 1 ^ 2 = 1 →
      let y : Fin 3 → ℝ := ![z 0, 2 * z 1, 0]
      B.moorePenrose * vecMulVec z z * Bᵀ.moorePenrose = vecMulVec y y ∧
        ‖B.moorePenrose * vecMulVec z z * Bᵀ.moorePenrose‖ = 1 + 3 * z 1 ^ 2) ∧
    {t : ℝ | ∃ X : Matrix (Fin 3) (Fin 3) ℝ, IsOptimal X ∧
      ‖B.moorePenrose * (B * X * Bᵀ) * Bᵀ.moorePenrose‖ = t} = Set.Icc 1 4 := by
  constructor
  · intro z hz
    exact ⟨canonical_proj z, (congrArg norm (canonical_proj z)).trans (L_norm hz)⟩
  · rw [← norm_range]
    ext t
    constructor
    · rintro ⟨X, hX, ht⟩
      obtain ⟨z, hz, he⟩ := (characterize_outputs (out X)).mp ⟨X, hX, rfl⟩
      change ‖lift B Bᵀ (out X)‖ = t at ht
      rw [he, canonical_proj] at ht
      exact ⟨z, hz, ht⟩
    · rintro ⟨z, hz, ht⟩
      refine ⟨L z, realized_best hz, ?_⟩
      change ‖lift B Bᵀ (out (L z))‖ = t
      rwa [out_lift, canonical_proj]

end CarereLie

end Matrix.LeastNormLift
