/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# The growth rate of the row sums of the powers of a nonnegative matrix

For a real matrix `C` with nonnegative entries, indexed by a finite nonempty type, let `R_H` be the
largest row sum of `C ^ H`. Then `R_H ^ (1 / H)` tends to the spectral radius `ρ(C)` of `C`, the
largest modulus of a complex eigenvalue of `C`, and `ρ(C) ^ H ≤ R_H` for every `H`; every row sum
of `C ^ H` lies between the `H`-th powers of the least and the largest row sums of `C`
(`tendsto_maxRowSum_pow_spectralRadius`).

## Implementation notes

In the `ℓ^∞` operator norm (`Matrix.linftyOpNormedAlgebra`) the norm of a power of a nonnegative
matrix is its largest row sum, so the limit is Gelfand's formula
`spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius` for the complexified matrix, and the
bound is `spectrum.spectralRadius_pow_le'` with `spectralRadius_le_nnNorm`. The spectral radius is
taken in `[0, ∞]`, as in `MathlibExt.LinearAlgebra.Matrix.SpectralRadiusBounds`.
-/

@[expose] public section

namespace Matrix

open Finset Filter Topology
open scoped ENNReal NNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- The row sums of `C ^ (H + 1)` from those of `C ^ H`.
private theorem rowSum_pow_succ (C : Matrix ι ι ℝ) (H : ℕ) (i : ι) :
    ∑ j, (C ^ (H + 1)) i j = ∑ k, C i k * ∑ j, (C ^ H) k j := by
  simp only [pow_succ', Matrix.mul_apply, mul_sum]
  exact sum_comm

-- The row sums of the powers lie between the powers of the least and largest row sums.
private theorem rowSum_pow_mem [Nonempty ι] {C : Matrix ι ι ℝ} (hC : ∀ i j, 0 ≤ C i j) :
    ∀ (H : ℕ) (i : ι), (univ.inf' univ_nonempty fun i => ∑ j, C i j) ^ H ≤ ∑ j, (C ^ H) i j ∧
      ∑ j, (C ^ H) i j ≤ (univ.sup' univ_nonempty fun i => ∑ j, C i j) ^ H
  | 0, i => by simp [Matrix.one_apply]
  | H + 1, i => by
    rw [rowSum_pow_succ]
    have hm : 0 ≤ univ.inf' univ_nonempty fun i => ∑ j, C i j :=
      le_inf' _ _ fun i _ => sum_nonneg fun j _ => hC i j
    have ih := rowSum_pow_mem hC H
    have hlo : (univ.inf' univ_nonempty fun i => ∑ j, C i j) ≤ ∑ j, C i j :=
      inf'_le (fun i => ∑ j, C i j) (mem_univ i)
    have hhi : ∑ j, C i j ≤ univ.sup' univ_nonempty fun i => ∑ j, C i j :=
      le_sup' (fun i => ∑ j, C i j) (mem_univ i)
    constructor
    · calc (univ.inf' univ_nonempty fun i => ∑ j, C i j) ^ (H + 1)
          ≤ (∑ k, C i k) * (univ.inf' univ_nonempty fun i => ∑ j, C i j) ^ H := by
            rw [pow_succ']
            exact mul_le_mul_of_nonneg_right hlo (pow_nonneg hm H)
        _ ≤ ∑ k, C i k * ∑ j, (C ^ H) k j := by
            rw [sum_mul]
            exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (ih k).1 (hC i k)
    · calc ∑ k, C i k * ∑ j, (C ^ H) k j
          ≤ (∑ k, C i k) * (univ.sup' univ_nonempty fun i => ∑ j, C i j) ^ H := by
            rw [sum_mul]
            exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (ih k).2 (hC i k)
        _ ≤ (univ.sup' univ_nonempty fun i => ∑ j, C i j) ^ (H + 1) := by
            rw [pow_succ']
            exact mul_le_mul_of_nonneg_right hhi (pow_nonneg (hm.trans (hlo.trans hhi)) H)

open scoped Matrix.Norms.Operator in
-- In the `ℓ^∞` operator norm, a power of a nonnegative matrix has its largest row sum as norm.
private theorem norm_map_pow [Nonempty ι] {C : Matrix ι ι ℝ} (hC : ∀ i j, 0 ≤ C i j) (H : ℕ) :
    ‖(C.map (algebraMap ℝ ℂ)) ^ H‖ = univ.sup' univ_nonempty fun i => ∑ j, (C ^ H) i j := by
  rw [← Matrix.map_pow, linfty_opNorm_def, ← sup'_eq_sup univ_nonempty,
    apply_sup'_eq_sup'_comp univ_nonempty (fun x : ℝ≥0 => (x : ℝ)) fun x y => NNReal.coe_max x y]
  refine sup'_congr _ rfl fun i _ => ?_
  simp only [Function.comp_apply, NNReal.coe_sum, coe_nnNorm, map_apply, Complex.coe_algebraMap,
    Complex.norm_real, Real.norm_eq_abs]
  exact sum_congr rfl fun j _ => abs_of_nonneg (pow_apply_nonneg hC H i j)

open scoped Matrix.Norms.Operator in
/-- **The row sums of the powers of a nonnegative matrix grow at the rate of its spectral
radius.** Let $C$ be a real square matrix with nonnegative entries, indexed by a finite nonempty
set $I$, let $\rho(C) \in [0, \infty]$ be its spectral radius, the largest modulus of a complex
eigenvalue of $C$, and for $H \ge 0$ let $R_H = \max_i \sum_j (C^H)_{ij}$ be the largest row sum
of $C^H$. Then:

1. $R_H^{1/H} \to \rho(C)$ as $H \to \infty$;
2. $\rho(C)^H \le R_H$ for every $H$;
3. $(\min_k \sum_j C_{kj})^H \le \sum_j (C^H)_{ij} \le (\max_k \sum_j C_{kj})^H$ for every $H$ and
   every $i \in I$.

Source: items 1 and 2 follow from Gelfand's formula for the spectral radius and the bound of the
spectral radius by a norm, for the operator norm of $\ell^\infty$, in which the norm of $C^H$ is
$R_H$ since $C^H$ has nonnegative entries: I. M. Gelfand, *Normierte Ringe*, Rec. Math. [Mat.
Sbornik] N.S. 9(51) (1941), 3–24. Derived here: item 3, with its proof. -/
theorem tendsto_maxRowSum_pow_spectralRadius [Nonempty ι] {C : Matrix ι ι ℝ}
    (hC : ∀ i j, 0 ≤ C i j) :
    Tendsto (fun H : ℕ => ENNReal.ofReal
      ((univ.sup' univ_nonempty fun i => ∑ j, (C ^ H) i j) ^ (1 / H : ℝ))) atTop
      (𝓝 (spectralRadius ℂ (C.map (algebraMap ℝ ℂ)))) ∧
    (∀ H : ℕ, spectralRadius ℂ (C.map (algebraMap ℝ ℂ)) ^ H ≤
      ENNReal.ofReal (univ.sup' univ_nonempty fun i => ∑ j, (C ^ H) i j)) ∧
    ∀ (H : ℕ) (i : ι), (univ.inf' univ_nonempty fun i => ∑ j, C i j) ^ H ≤ ∑ j, (C ^ H) i j ∧
      ∑ j, (C ^ H) i j ≤ (univ.sup' univ_nonempty fun i => ∑ j, C i j) ^ H := by
  refine ⟨?_, fun H => ?_, rowSum_pow_mem hC⟩
  · have h := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius (C.map (algebraMap ℝ ℂ))
    simpa only [norm_map_pow hC] using h
  · rw [← norm_map_pow hC, ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
    exact (spectrum.spectralRadius_pow_le' _ H).trans (spectralRadius_le_nnNorm _)

end Matrix
