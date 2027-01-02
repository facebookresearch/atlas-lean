/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Tactic.Linarith

/-!
# A semidefinite relaxation of normalized quadratic equations

Pairing a dual matrix identity with a feasible lifted matrix bounds the dual value by zero.
The bound uses entrywise nonnegativity for products of linear inequalities, not the
positive semidefinite order. The number of equations is independent of the lift dimension.
-/

@[expose] public section

namespace Matrix

/-- If `Z` and `X` are positive semidefinite real square matrices on the same finite index
set, then `tr(ZX) ≥ 0`. The matrices need not commute.

Sources: L. Vandenberghe and S. Boyd, *Semidefinite Programming*, SIAM Review 38 (1996),
§3.1, duality gap (32), https://doi.org/10.1137/1038003. -/
theorem PosSemidef.trace_mul_nonneg {ι : Type*} [Fintype ι] {Z X : Matrix ι ι ℝ}
    (hZ : Z.PosSemidef) (hX : X.PosSemidef) : 0 ≤ (Z * X).trace := by
  obtain ⟨m, v, rfl⟩ := posSemidef_iff_eq_sum_vecMulVec.mp hX
  rw [Matrix.mul_sum, trace_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [mul_vecMulVec, trace_vecMulVec, star_trivial, dotProduct_comm]
  simpa only [star_trivial] using hZ.dotProduct_mulVec_nonneg (v i)

/-- For real quadratic equation matrices `Qᵢ`, a matrix of inequalities `B`, a normalization
vector `e` and a real square matrix `X`, the lifted constraints are: `X` is positive
semidefinite, `tr(QᵢX) = 0` for each equation, `eᵀXe = 1`, and both `BXe` and `BXBᵀ` are
entrywise nonnegative. Only the coordinate index set must be finite.

Sources: S. Waldherr, R. Findeisen and F. Allgöwer, *Global Sensitivity Analysis of Biochemical
Reaction Networks via Semidefinite Programming*, §3.1, (8), https://arxiv.org/abs/0904.4592.
Here the normalization vector need not be the first basis vector. -/
def QuadraticLiftFeasible {ι ρ σ : Type*} [Fintype ι]
    (Q : σ → Matrix ι ι ℝ) (B : Matrix ρ ι ℝ) (e : ι → ℝ)
    (X : Matrix ι ι ℝ) : Prop :=
  X.PosSemidef ∧ (∀ i, (Q i * X).trace = 0) ∧ e ⬝ᵥ (X *ᵥ e) = 1 ∧
    (∀ j, 0 ≤ (B *ᵥ (X *ᵥ e)) j) ∧ ∀ j k, 0 ≤ (B * X * Bᵀ) j k

/-- For real data `Qᵢ, B, e` with finite equation and row index sets, the dual at value `c`
requires entrywise nonnegative `r` and `T`, symmetric `T`, positive semidefinite `Z`, and the
matrix identity `BᵀTB + e(Bᵀr)ᵀ + (Bᵀr)eᵀ + Z + ∑ᵢ aᵢQᵢ + c eeᵀ = 0`. The equality
multipliers `aᵢ` and `c` are unrestricted; no diagonal-zero condition is imposed on `T`.

Sources: S. Waldherr, R. Findeisen and F. Allgöwer, *Global Sensitivity Analysis of Biochemical
Reaction Networks via Semidefinite Programming*, §3.2, (9), https://arxiv.org/abs/0904.4592.
Here the normalization vector need not be the first basis vector. -/
def QuadraticLiftDualFeasible {ι ρ σ : Type*} [Fintype ρ] [Fintype σ]
    (Q : σ → Matrix ι ι ℝ) (B : Matrix ρ ι ℝ)
    (e : ι → ℝ) (r : ρ → ℝ) (T : Matrix ρ ρ ℝ) (Z : Matrix ι ι ℝ) (a : σ → ℝ) (c : ℝ) :
    Prop :=
  (∀ j, 0 ≤ r j) ∧ T.IsSymm ∧ (∀ j k, 0 ≤ T j k) ∧ Z.PosSemidef ∧
    Bᵀ * T * B + vecMulVec e (Bᵀ *ᵥ r) + vecMulVec (Bᵀ *ᵥ r) e + Z +
      (∑ i, a i • Q i) + c • vecMulVec e e = 0

/-- A real vector `z` on a finite coordinate set with `eᵀz = 1`, all `zᵀQᵢz = 0`, and
`Bz` entrywise nonnegative gives the feasible matrix `zzᵀ`: it is PSD,
its equation traces vanish, `eᵀzzᵀe = 1`, and `Bzzᵀe` and `BzzᵀBᵀ` are entrywise nonnegative.

Sources: S. Waldherr, R. Findeisen and F. Allgöwer, *Global Sensitivity Analysis of Biochemical
Reaction Networks via Semidefinite Programming*, §3.1, (7)–(8), https://arxiv.org/abs/0904.4592.
The stated version allows any normalization vector. -/
theorem QuadraticLiftFeasible.of_vecMulVec {ι ρ σ : Type*} [Fintype ι]
    {Q : σ → Matrix ι ι ℝ} {B : Matrix ρ ι ℝ}
    {e z : ι → ℝ} (he : e ⬝ᵥ z = 1) (hq : ∀ i, z ⬝ᵥ (Q i *ᵥ z) = 0)
    (hb : ∀ j, 0 ≤ (B *ᵥ z) j) : QuadraticLiftFeasible Q B e (vecMulVec z z) := by
  have hze : z ⬝ᵥ e = 1 := (dotProduct_comm z e).trans he
  have hcol : vecMulVec z z *ᵥ e = z := by simp [vecMulVec_mulVec, hze]
  refine ⟨by simpa only [star_trivial] using posSemidef_vecMulVec_self_star z,
    fun i => ?_, by rwa [hcol], by rwa [hcol], fun j k => ?_⟩
  · rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm, hq]
  · rw [mul_vecMulVec, vecMulVec_mul, vecMul_transpose, vecMulVec_apply]
    exact mul_nonneg (hb j) (hb k)

/-- For finite real matrix data, suppose `X` is PSD, `tr(QᵢX) = 0`, `eᵀXe = 1`, and `BXe` and
`BXBᵀ` are entrywise nonnegative. Suppose `r` and the symmetric matrix `T` are entrywise
nonnegative, `Z` is PSD, and `BᵀTB + e(Bᵀr)ᵀ + (Bᵀr)eᵀ + Z + ∑ᵢ aᵢQᵢ + c eeᵀ = 0`.
Then the dual value `c` is nonpositive. No strict feasibility or attainment is needed.

Sources: S. Waldherr, R. Findeisen and F. Allgöwer, *Global Sensitivity Analysis of Biochemical
Reaction Networks via Semidefinite Programming*, §3.2, (9) and Theorem 1,
https://arxiv.org/abs/0904.4592. The arbitrary-normalization trace bound is derived here. -/
theorem QuadraticLiftFeasible.dualValue_nonpos {ι ρ σ : Type*} [Fintype ι] [Fintype ρ] [Fintype σ]
    {Q : σ → Matrix ι ι ℝ}
    {B : Matrix ρ ι ℝ} {e : ι → ℝ} {X Z : Matrix ι ι ℝ} {r : ρ → ℝ}
    {T : Matrix ρ ρ ℝ} {a : σ → ℝ} {c : ℝ} (hX : QuadraticLiftFeasible Q B e X)
    (hD : QuadraticLiftDualFeasible Q B e r T Z a c) : c ≤ 0 := by
  classical
  obtain ⟨hpsd, hq, he, hb, hbb⟩ := hX
  obtain ⟨hr, -, hT, hZ, hcert⟩ := hD
  have pair (u v : ι → ℝ) : (vecMulVec u v * X).trace = v ⬝ᵥ (X *ᵥ u) := by
    rw [trace_mul_comm, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  have hcross : e ⬝ᵥ (X *ᵥ (Bᵀ *ᵥ r)) = (Bᵀ *ᵥ r) ⬝ᵥ (X *ᵥ e) := by
    simpa only [hpsd.isHermitian.isSymm.eq] using dotProduct_transpose_mulVec X e (Bᵀ *ᵥ r)
  have hlinear : 0 ≤ (Bᵀ *ᵥ r) ⬝ᵥ (X *ᵥ e) := by
    rw [dotProduct_comm, dotProduct_transpose_mulVec]
    exact dotProduct_nonneg_of_nonneg hr hb
  have hprod : 0 ≤ (Bᵀ * T * B * X).trace := by
    have hcycle : (Bᵀ * T * B * X).trace = (T * (B * X * Bᵀ)).trace := by
      rw [Matrix.mul_assoc (Bᵀ * T) B X, Matrix.mul_assoc Bᵀ T (B * X), trace_mul_comm Bᵀ,
        Matrix.mul_assoc T (B * X) Bᵀ]
    rw [hcycle]
    exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => mul_nonneg (hT j k) (hbb k j)
  have hcone := hZ.trace_mul_nonneg hpsd
  have ht := congrArg (fun M : Matrix ι ι ℝ => (M * X).trace) hcert
  simp only [add_mul, trace_add, Finset.sum_mul, trace_sum, smul_mul, trace_smul, smul_eq_mul,
    hq, mul_zero, Finset.sum_const_zero, add_zero, pair, hcross, he, mul_one, zero_mul,
    trace_zero] at ht
  linarith only [ht, hlinear, hprod, hcone]

end Matrix
