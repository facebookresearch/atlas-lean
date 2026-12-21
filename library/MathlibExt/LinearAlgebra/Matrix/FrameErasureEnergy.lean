/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.FiniteFrame
public import MathlibExt.LinearAlgebra.Matrix.HermitianTraceExp
import Mathlib.Analysis.Matrix.Order

/-!
# Sharp relative coefficient energy after erasing frame elements

Compare the squared coefficients that survive erasure with the squared coefficients of the same
signal in the original frame. The largest eigenvalue of the erased canonical-dual Gram block is
the largest fraction that can be lost. This compares two coefficient energies, not the surviving
energy with the squared norm of the signal. The quantitative formula and its attainment are
derived here.

## Main results

* `Matrix.isLeast_surviving_frame_energy_ratio`: the least surviving fraction and its attainment.
-/

public section

open MathlibExt.Analysis.InnerProductSpace.FiniteFrame WithLp
open scoped InnerProductSpace ComplexOrder MatrixOrder

namespace Matrix

variable {K E ι : Type*} [RCLike K] [NormedAddCommGroup E] [InnerProductSpace K E]

private theorem dot_self_re {n : Type*} [Fintype n] (c : n → K) :
    RCLike.re (star c ⬝ᵥ c) = ∑ i, ‖c i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow,
    map_sum, RCLike.ofReal_re]

private theorem gram_rayleigh_cap {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {G : Matrix n n K} (hG : G.IsHermitian) (c : n → K) :
    RCLike.re (star c ⬝ᵥ G *ᵥ c) ≤ hG.lambdaMax * ∑ i, ‖c i‖ ^ 2 := by
  have hle : G ≤ algebraMap ℝ _ hG.lambdaMax :=
    le_algebraMap_of_spectrum_le hG.isGreatest_spectrum_lambdaMax.2 hG.isSelfAdjoint
  have h := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg c
  rw [sub_mulVec, dotProduct_sub, sub_nonneg, Algebra.algebraMap_eq_smul_one,
    smul_mulVec, one_mulVec, dotProduct_smul] at h
  simpa only [RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul, dot_self_re] using
    RCLike.re_le_re h

/-- **Least surviving fraction of frame coefficient energy.** For a finite frame in a nonzero
real or complex Hilbert space, erase a nonempty set $J$ of labels. Let $G_J$ have entries
$\langle f_i,S^{-1}f_j\rangle$ for $i,j\in J$, where $S$ is the original frame operator. This
matrix is Hermitian. The minimum, over nonzero signals, of surviving squared coefficient energy
divided by original squared coefficient energy is $1-\lambda_{\max}(G_J)$. -/
theorem isLeast_surviving_frame_energy_ratio [CompleteSpace E] [Nontrivial E]
    [Fintype ι] [DecidableEq ι] {f : ι → E} {A B : ℝ} (hf : IsFrame (𝕜 := K) f A B)
    (J : Finset ι) [Nonempty J] :
    let G : Matrix J J K := of fun i j ↦ inner K (f i) (dualFrame hf j)
    ∃ hG : G.IsHermitian, IsLeast {r : ℝ | ∃ x : E, x ≠ 0 ∧
      r = (∑ i ∈ Jᶜ, ‖inner K (f i) x‖ ^ 2) / (∑ i, ‖inner K (f i) x‖ ^ 2)}
      (1 - hG.lambdaMax) := by
  classical
  let G : Matrix J J K := of fun i j ↦ inner K (f i) (dualFrame hf j)
  have hD := (isSelfAdjoint_frameOperatorInv hf).star_eq
  rw [ContinuousLinearMap.star_eq_adjoint] at hD
  have hG : G.IsHermitian := by
    ext i j
    change star (inner K (f j) (frameOperatorInv hf (f i))) =
      inner K (f i) (frameOperatorInv hf (f j))
    rw [RCLike.star_def, inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_left, hD]
  refine ⟨hG, ?_⟩
  let en (x : E) := ∑ i, ‖inner K (f i) x‖ ^ 2
  let a (x : E) (i : J) := inner K (f i) x
  let loss (x : E) := ∑ i : J, ‖a x i‖ ^ 2
  -- D synthesizes erased coefficients using the canonical dual. Its original energy is the
  -- quadratic form of G, and its erased coefficients are exactly G times the input coefficients.
  let D (c : J → K) := frameOperatorInv hf (∑ i, c i • f i)
  have hSD (c) : frameOperator (𝕜 := K) f (D c) = ∑ i, c i • f i :=
    DFunLike.congr_fun (frameOperator_comp_frameOperatorInv hf) _
  have ha (c) : a (D c) = G *ᵥ c := by
    funext i
    simp [a, D, G, dualFrame, mulVec, dotProduct, map_sum, inner_sum, inner_smul_right, mul_comm]
  have hpair (c : J → K) (x) : inner K (frameOperator (𝕜 := K) f (D c)) x = star c ⬝ᵥ a x := by
    simp [hSD, dotProduct, a, sum_inner, inner_smul_left, RCLike.star_def]
  have hquad (c) : en (D c) = RCLike.re (star c ⬝ᵥ G *ᵥ c) := by
    rw [← ha, ← hpair]; exact (re_inner_frameOperator_apply_self f _).symm
  have hen {x} (hx : x ≠ 0) : 0 < en x :=
    (mul_pos hf.pos_left (sq_pos_of_pos (norm_pos_iff.mpr hx))).trans_le (hf.lower x)
  have hsplit (x) : (∑ i ∈ Jᶜ, ‖inner K (f i) x‖ ^ 2) = en x - loss x := by
    apply eq_sub_of_add_eq
    rw [add_comm]
    have herr : loss x = ∑ i ∈ J, ‖inner K (f i) x‖ ^ 2 :=
      Finset.sum_coe_sort J (fun i ↦ ‖inner K (f i) x‖ ^ 2)
    rw [herr]
    exact J.sum_add_sum_compl _
  obtain ⟨j, hj⟩ := hG.exists_eigenvalues_eq_lambdaMax
  let y := (hG.eigenvectorBasis j).ofLp
  have hy : G *ᵥ y = hG.lambdaMax • y := hj ▸ hG.mulVec_eigenvectorBasis j
  have hy1 : ∑ i, ‖y i‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq (hG.eigenvectorBasis j), hG.eigenvectorBasis.norm_eq_one,
      one_pow]
  have htop : en (D y) = hG.lambdaMax := by
    rw [hquad, hy, dotProduct_smul, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul, dot_self_re,
      hy1, mul_one]
  have hpos : 0 ≤ hG.lambdaMax := htop ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  -- Cauchy–Schwarz for the full coefficient vectors of D(a x) and x bounds the erased loss.
  have hbound (x : E) : loss x ≤ hG.lambdaMax * en x := by
    have hcs := sq_norm_inner_frameOperator_apply_le (𝕜 := K) f (D (a x)) x
    change ‖inner K (frameOperator (𝕜 := K) f (D (a x))) x‖ ^ 2 ≤ en (D (a x)) * en x at hcs
    rw [hpair] at hcs
    have hself : ‖star (a x) ⬝ᵥ a x‖ = loss x := by
      have hs : star (a x) ⬝ᵥ a x = (loss x : K) := by
        simp only [loss, dotProduct, Pi.star_apply, RCLike.star_def, RCLike.conj_mul,
          RCLike.ofReal_sum, RCLike.ofReal_pow]
      rw [hs, RCLike.norm_ofReal, abs_of_nonneg (show 0 ≤ loss x from
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    rw [hself, hquad] at hcs
    have hcap := mul_le_mul_of_nonneg_right (gram_rayleigh_cap hG (a x))
      (show 0 ≤ en x from Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    change _ ≤ (hG.lambdaMax * loss x) * en x at hcap
    by_cases hzero : loss x = 0
    · rw [hzero]; exact mul_nonneg hpos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    · have hp : 0 < loss x := lt_of_le_of_ne
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hzero)
      exact le_of_mul_le_mul_left (by nlinarith [hcs.trans hcap] : loss x * loss x ≤ loss x * _) hp
  constructor
  · by_cases hzero : hG.lambdaMax = 0
    · obtain ⟨x, hx⟩ := exists_ne (0 : E)
      refine ⟨x, hx, ?_⟩
      have h := hbound x
      rw [hzero, zero_mul] at h
      have hz : loss x = 0 := h.antisymm (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      rw [hzero, hsplit, hz, sub_zero, sub_zero, div_self (hen hx).ne']
    · have hn : D y ≠ 0 := by
        intro h; apply hzero; rw [← htop, h]; simp [en]
      have hl : loss (D y) = hG.lambdaMax ^ 2 := by
        change (∑ i, ‖a (D y) i‖ ^ 2) = _
        rw [ha, hy]
        simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hpos, mul_pow, ← Finset.mul_sum,
          hy1, mul_one]
      refine ⟨D y, hn, ?_⟩
      change 1 - hG.lambdaMax = _ / en (D y)
      rw [hsplit, hl, htop, eq_div_iff hzero]; ring
  · rintro _ ⟨x, hx, rfl⟩
    rw [hsplit, le_div_iff₀ (hen hx)]
    linarith [hbound x]

end Matrix
