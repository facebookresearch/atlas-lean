/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.Compound
public import MathlibExt.LinearAlgebra.Matrix.MoorePenrose
public import Mathlib.LinearAlgebra.Matrix.Rank
import MathlibExt.LinearAlgebra.Matrix.DeterminantLemma
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Full-data squared loss of size-$d$ volume sampling

The fitted residual is perpendicular to the columns of the design. Perturbing the design along
this residual and expanding mixed Gram determinants evaluates the sum of squared adjugate
corrections. For nonsingular subsystems these are the squared errors of interpolating fits,
after weighting. Singular subsystems have zero sampling weight but can have a nonzero
adjugate correction. Discarding these nonnegative terms explains the one-sided bound.
-/

public section

open Set.powersetCard

namespace Matrix
namespace SamplingLoss

variable {n d : ℕ}

private abbrev Sets (n d : ℕ) := Set.powersetCard (Fin n) d
private noncomputable abbrev rows (s : Sets n d) : Fin d ↪o Fin n := ofFinEmbEquiv.symm s
private noncomputable abbrev block (A : Matrix (Fin n) (Fin d) ℝ) (s : Sets n d) :=
  A.submatrix (rows s) id

private lemma mixed (A B : Matrix (Fin n) (Fin d) ℝ) :
    (Aᵀ * B).det = ∑ s, (block A s).det * (block B s).det := by
  rw [det_mul_eq_sum_minors]; apply Finset.sum_congr rfl; intro s _
  rw [← det_transpose (block A s)]; rfl

-- The sum is over every row set, including singular ones. No division by a minor occurs.
private lemma adjugate_moment (A : Matrix (Fin n) (Fin d) ℝ) (r : Fin n → ℝ)
    (orth : Aᵀ *ᵥ r = 0) (v : Fin d → ℝ) :
    ∑ s, (v ⬝ᵥ (block A s).adjugate *ᵥ (r ∘ rows s)) ^ 2 =
      (r ⬝ᵥ r) * (v ⬝ᵥ (Aᵀ * A).adjugate *ᵥ v) := by
  let B := A + vecMulVec r v
  let a := fun s ↦ (block A s).det
  let c := fun s ↦ v ⬝ᵥ (block A s).adjugate *ᵥ (r ∘ rows s)
  have expand (s) : (block B s).det = a s + c s := det_add_vecMulVec _ _ _
  have ab : Aᵀ * B = Aᵀ * A := by
    rw [show B = _ from rfl, Matrix.mul_add, mul_vecMulVec, orth, zero_vecMulVec, add_zero]
  have bb : Bᵀ * B = Aᵀ * A + vecMulVec v ((r ⬝ᵥ r) • v) := by
    have orthr : r ᵥ* A = 0 := by rwa [← mulVec_transpose]
    change (A + vecMulVec r v)ᵀ * B = _
    rw [transpose_add, transpose_vecMulVec, Matrix.add_mul, ab,
      show B = _ from rfl, Matrix.mul_add, vecMulVec_mul, orthr, vecMulVec_zero, zero_add,
      vecMulVec_mul_vecMulVec]
  have base := mixed A A
  have cross := mixed A B
  have both := mixed B B
  simp only [expand, ab] at cross
  simp only [expand, bb, det_add_vecMulVec, smul_dotProduct, smul_eq_mul] at both
  change (Aᵀ * A).det = ∑ s, a s * a s at base
  change (Aᵀ * A).det = ∑ s, a s * (a s + c s) at cross
  simp only [mul_add, Finset.sum_add_distrib] at cross
  have z : ∑ s, a s * c s = 0 := by linarith
  have pol (s) : (a s + c s) * (a s + c s) = a s * a s + 2 * (a s * c s) + (c s)^2 := by ring
  simp only [pol, Finset.sum_add_distrib, ← Finset.mul_sum, z, mul_zero, add_zero, ← base] at both
  change ∑ s, (c s)^2 = _; linarith

private lemma total_moment (A : Matrix (Fin n) (Fin d) ℝ) (r : Fin n → ℝ) (orth : Aᵀ *ᵥ r = 0) :
    ∑ s, ∑ i, (A i ⬝ᵥ (block A s).adjugate *ᵥ (r ∘ rows s)) ^ 2 =
      (r ⬝ᵥ r) * (d * (Aᵀ * A).det) := by
  rw [Finset.sum_comm]; simp_rw [adjugate_moment A r orth]; rw [← Finset.mul_sum]
  congr 1
  have diag (i) : A i ⬝ᵥ (Aᵀ * A).adjugate *ᵥ A i = (A * (Aᵀ * A).adjugate * Aᵀ) i i :=
    by rw [mul_mul_apply, transpose_transpose]
  simp_rw [diag]; change (A * (Aᵀ * A).adjugate * Aᵀ).trace = _
  rw [trace_mul_cycle, mul_adjugate, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, mul_comm]

private lemma orth_sub (r v : Fin n → ℝ) (h : r ⬝ᵥ v = 0) :
    (r - v) ⬝ᵥ (r - v) = r ⬝ᵥ r + v ⬝ᵥ v := by
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm v r, h]; ring

end SamplingLoss

open SamplingLoss in
/-- **Expected full-data loss bound for size-$d$ volume-sampled interpolation**
Let $A$ have $d$ linearly independent columns, let $L(x)=\|b-Ax\|_2^2$, and let
$w=A^\dagger b$. Weight each $d$-row subset $S$ by $D_S=\det(A_S)^2$, and set
$Z=\sum_S D_S$. The normalized sum of $D_S L(A_S^{-1}b_S)$ is at most $(d+1)L(w)$; for a
singular $A_S$ the inverse is taken to be zero, and that term has zero weight. If every $A_S$ is
nonsingular, equality holds. The converse is not asserted.

Source: M. Dereziński and M. K. Warmuth, *Unbiased estimates for linear regression via volume
sampling*, Advances in Neural Information Processing Systems 30 (2017), 3084–3093, §4,
Theorem 5, PDF pp. 6–7; §3.2, PDF p. 4 identifies general position with full support at size $d$
(https://papers.nips.cc/paper/2017/file/54e36c5ff5f6a1802925ca009f3ebb68-Paper.pdf). -/
theorem volume_sampling_loss_le {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    (hA : A.rank = d) (b : Fin n → ℝ) :
    let e := fun s : Set.powersetCard (Fin n) d ↦ ofFinEmbEquiv.symm s
    let M := fun s ↦ A.submatrix (e s) id
    let D := fun s ↦ (M s).det ^ 2
    let Z := ∑ s, D s
    let loss := fun x : Fin d → ℝ ↦ ∑ i, (b i - (A *ᵥ x) i) ^ 2
    let mean := (∑ s, D s * loss ((M s)⁻¹ *ᵥ (b ∘ e s))) / Z
    0 < Z ∧ mean ≤ (d + 1 : ℝ) * loss (A.moorePenrose *ᵥ b) ∧
      ((∀ s, (M s).det ≠ 0) → mean = (d + 1 : ℝ) * loss (A.moorePenrose *ᵥ b)) := by
  intro e M D Z loss mean
  let w := A.moorePenrose *ᵥ b
  let r := b - A *ᵥ w
  let L := r ⬝ᵥ r
  have lval : loss w = L := by simp only [loss, L, dotProduct, r, Pi.sub_apply, pow_two]
  let G := Aᵀ * A
  have wz : G.det = Z := by simpa only [D, Z, ← pow_two] using mixed A A
  have full : LinearMap.range G.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Matrix.finrank_range_mulVecLin, show G = Aᵀ * A from rfl, rank_transpose_mul_self, hA,
      Module.finrank_pi, Fintype.card_fin]
  have unit : IsUnit G := mulVec_surjective_iff_isUnit.mp (LinearMap.range_eq_top.mp full)
  have pos : 0 < Z := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by
    rw [← wz]; exact (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp unit)).symm)
  have orth : Aᵀ *ᵥ r = 0 := by
    have pen := isMoorePenroseInverse_moorePenrose A
    have eq := congrArg transpose pen.1
    rw [transpose_mul, pen.2.2.1, ← Matrix.mul_assoc] at eq
    change Aᵀ *ᵥ (b - A *ᵥ (A.moorePenrose *ᵥ b)) = 0
    rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, eq, sub_self]
  have pyth (x : Fin d → ℝ) : loss x = L + ∑ i, (A i ⬝ᵥ (x - w)) ^ 2 := by
    let v := A *ᵥ (x - w)
    have dot : r ⬝ᵥ v = 0 := by
      dsimp only [v]; rw [dotProduct_mulVec, ← mulVec_transpose, orth, zero_dotProduct]
    have vec : b - A *ᵥ x = r - v := by dsimp only [r, v]; rw [mulVec_sub]; abel
    calc
      loss x = (b - A *ᵥ x) ⬝ᵥ (b - A *ᵥ x) := by
        simp only [loss, dotProduct, Pi.sub_apply, pow_two]
      _ = r ⬝ᵥ r + v ⬝ᵥ v := by
        rw [vec]; exact orth_sub r v dot
      _ = _ := by change L + (∑ i, v i * v i) = L + ∑ i, (v i)^2; simp only [pow_two]
  let x := fun s ↦ (M s)⁻¹ *ᵥ (b ∘ e s)
  let corr := fun s ↦ ∑ i, (A i ⬝ᵥ (M s).adjugate *ᵥ (r ∘ e s)) ^ 2
  have interpolate (s) (nz : (M s).det ≠ 0) : D s * loss (x s) = D s * L + corr s := by
    have hd := isUnit_iff_ne_zero.mpr nz
    have res : r ∘ e s = b ∘ e s - M s *ᵥ w := rfl
    have shift : (M s).det • (x s - w) = (M s).adjugate *ᵥ (r ∘ e s) := by
      rw [res, mulVec_sub, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, smul_sub]
      rw [← cramer_eq_adjugate_mulVec, ← det_smul_inv_mulVec_eq_cramer _ _ hd]
    rw [pyth, mul_add, Finset.mul_sum]; congr 1; apply Finset.sum_congr rfl; intro i _
    rw [← shift, dotProduct_smul, smul_eq_mul, mul_pow]
  have point (s) : D s * loss (x s) ≤ D s * L + corr s := by
    by_cases hz : (M s).det = 0
    · simp only [D, hz, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_add]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    · exact (interpolate s hz).le
  have tot : ∑ s, (D s * L + corr s) = (d + 1 : ℝ) * L * Z := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    have moment := total_moment A r orth
    change ∑ s, corr s = L * (d * G.det) at moment
    rw [moment, wz]; change Z * L + L * (d * Z) = _; ring
  refine ⟨pos, (div_le_iff₀ pos).mpr ?_, fun h ↦ (div_eq_iff pos.ne').mpr ?_⟩
  · rw [lval]; exact (Finset.sum_le_sum fun s _ ↦ point s).trans_eq tot
  · rw [lval]; exact (Finset.sum_congr rfl fun s _ ↦ interpolate s (h s)).trans tot

end Matrix
