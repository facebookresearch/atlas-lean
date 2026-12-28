/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import MathlibExt.LinearAlgebra.Matrix.PolarPolynomialIterationTendstoPolarNewtonSchulzIterateOfCompactSvd
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NormNum

/-!
# Frobenius normalization for the cubic Newton–Schulz iteration
-/

namespace Matrix

open Filter Function Set
open scoped Topology Matrix.Norms.Frobenius

variable {m n r : ℕ}

/-- Dividing a nonzero real matrix with a compact SVD by its Frobenius norm puts every positive
singular value in $(0,1]$ and preserves its canonical polar factor. The cubic Newton–Schulz
iteration started from this normalized matrix converges to the original canonical factor.
The compact SVD has the form $G = U \operatorname{diag}(s) V^T$, where $U$ and $V$ have
orthonormal columns and all $s_i$ are strictly positive.

Source: As credited on the ATLAS roadmap, the singular-value reduction is a claim of
[N. Amsel, D. Persson, C. Musco and R. M. Gower, *The Polar Express*
(arXiv:2505.16932v5, §2) (not read; unverified)][amsel2025polarexpressv5].
The Frobenius bound and normalized result are proved here. -/
public theorem polarNewtonSchulz_normalized (G : Matrix (Fin m) (Fin n) ℝ) (hG₀ : G ≠ 0)
    (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ) (s : Fin r → ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hG : G = U * diagonal s * Vᵀ)
    (hs : ∀ i, 0 < s i) :
    let X : Matrix (Fin m) (Fin n) ℝ := ‖G‖⁻¹ • G
    (∀ i, s i / ‖G‖ ∈ Ioc 0 1) ∧ X.polarFactor = G.polarFactor ∧
      Tendsto (fun k : ℕ => (polarNewtonSchulz^[k]) X) atTop (𝓝 G.polarFactor) := by
  have hnorm : ‖G‖ = Real.sqrt (∑ i, s i ^ 2) := by
    calc
      ‖G‖ = Real.sqrt (trace (Gᵀ * G)) := by
        rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Finset.sum_comm]
        simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, trace, diag_apply,
          Matrix.mul_apply, transpose_apply, ← pow_two]
      _ = _ := by
        rw [hG, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose]
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul]
        rw [trace_mul_comm V, Matrix.mul_assoc, Matrix.mul_assoc, hV, Matrix.mul_one,
          diagonal_mul_diagonal, trace_diagonal]
        simp only [pow_two]
  have hpos : 0 < ‖G‖ := norm_pos_iff.mpr hG₀
  have hbound (i : Fin r) : s i / ‖G‖ ∈ Ioc 0 1 := by
    refine ⟨div_pos (hs i) hpos, (div_le_one hpos).mpr ?_⟩
    rw [hnorm]
    exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (fun j _ => sq_nonneg (s j))
      (Finset.mem_univ i))
  let t := ‖G‖⁻¹ • s
  have ht (i : Fin r) : t i ∈ Ioc 0 1 := by
    simpa only [t, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul] using hbound i
  have hX : ‖G‖⁻¹ • G = U * diagonal t * Vᵀ := by
    simp only [t, diagonal_smul, Matrix.mul_smul, Matrix.smul_mul, ← hG]
  have hpolar : (‖G‖⁻¹ • G).polarFactor = G.polarFactor := by
    rw [hX, polarFactor_compact_svd U V t hU hV (fun i => (ht i).1), hG,
      polarFactor_compact_svd U V s hU hV hs]
  refine ⟨hbound, hpolar, ?_⟩
  rw [← hpolar]
  have hone : (1 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  exact tendsto_polarNewtonSchulz_iterate_of_compact_svd _ U V t hU hV hX
    (fun i => ⟨(ht i).1, (ht i).2.trans_lt hone⟩)

end Matrix
