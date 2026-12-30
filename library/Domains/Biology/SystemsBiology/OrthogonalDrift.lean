/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import MathlibExt.Analysis.Convex.QuadraticLiftCertificate
import MathlibExt.LinearAlgebra.Matrix.SylvesterEquation
import MathlibExt.LinearAlgebra.Matrix.SylvesterIntegral

/-!
# Orthogonal drift from a trace-maximal quadratic potential

The quadratic constraint only bounds a quadratic form. It does not require the matrix
representing that form to be symmetric.
-/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped RealInnerProductSpace

namespace Biology.OrthogonalDrift

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem gramian {A : Matrix ι ι ℝ} (hA : A.IsHurwitz) :
    ∃ K : Matrix ι ι ℝ, K.PosDef ∧ A * K + K * Aᵀ = -(1 + 1) := by
  obtain ⟨hbij, hint⟩ := sylvester_integral_of_isHurwitz hA (isHurwitz_transpose_iff.mpr hA)
  obtain ⟨K, hK⟩ := hbij.surjective (-(1 + 1))
  change A * K + K * Aᵀ = -(1 + 1) at hK
  have hs : Kᵀ = K := by
    apply hbij.injective
    change A * Kᵀ + Kᵀ * Aᵀ = A * K + K * Aᵀ
    rw [hK, add_comm]
    simpa only [transpose_add, transpose_mul, transpose_transpose, transpose_neg,
      transpose_one] using congrArg transpose hK
  let B (t : ℝ) := NormedSpace.exp (t • A) * (1 + 1) * NormedSpace.exp (t • Aᵀ)
  obtain ⟨hi, heq⟩ := hint (1 + 1)
  have hk (i j : ι) : K i j = ∫ t in Ioi (0 : ℝ), B t i j := by
    have h := (heq (-K)).mp (by rw [mul_neg, neg_mul, ← neg_add, hK, neg_neg])
    exact neg_inj.mp (congrArg (fun M => M i j) h)
  have hp : K.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hs) ?_
    intro v
    rw [star_trivial]
    have he (t : ℝ) : (B t).PosSemidef := by
      have h := posSemidef_self_mul_conjTranspose (NormedSpace.exp (t • A))
      rw [conjTranspose_eq_transpose_of_trivial] at h
      unfold B
      rw [← transpose_smul, exp_transpose, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul]
      exact h.add h
    have hq (i j : ι) : IntegrableOn (fun t => v i * B t i j * v j) (Ioi (0 : ℝ)) :=
      ((hi i j).const_mul (v i)).mul_const (v j)
    have hv : 0 ≤ ∫ t in Ioi (0 : ℝ), v ⬝ᵥ (B t *ᵥ v) := by
      apply integral_nonneg
      intro t
      simpa only [star_trivial, Pi.zero_apply] using (he t).dotProduct_mulVec_nonneg v
    simp_rw [dot_mulVec_eq_sum_sum] at hv ⊢
    rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun i _ => hq i j)] at hv
    simp_rw [integral_finsetSum _ (fun i _ => hq i _), integral_mul_const,
      integral_const_mul] at hv
    simpa only [hk] using hv
  refine ⟨K, PosDef.of_dotProduct_mulVec_pos hp.isHermitian ?_, hK⟩
  intro x hx
  refine lt_of_le_of_ne (hp.dotProduct_mulVec_nonneg x) fun h => hx ?_
  have hxK := hp.dotProduct_mulVec_zero_iff.mp h.symm
  have eq := congrArg (fun M => x ⬝ᵥ (M *ᵥ x)) hK
  simp only [add_mulVec, dotProduct_add, ← mulVec_mulVec, hxK, mulVec_zero,
    dotProduct_zero, dotProduct_mulVec x K, ← mulVec_transpose, hs, zero_dotProduct,
    neg_mulVec, dotProduct_neg, one_mulVec] at eq
  exact dotProduct_self_eq_zero.mp (by linarith)

private theorem residual_apply {P : Matrix ι ι ℝ} (A : Matrix ι ι ℝ) (hs : Pᵀ = P)
    (x : ι → ℝ) : x ⬝ᵥ ((P * A + Aᵀ * P + 2 * P ^ 2) *ᵥ x) =
      2 * (x ⬝ᵥ ((P * (A + P)) *ᵥ x)) := by
  have e : P * A + Aᵀ * P + 2 * P ^ 2 = (A + P)ᵀ * P + P * (A + P) := by
    rw [transpose_add, hs, Matrix.add_mul, Matrix.mul_add, two_mul, pow_two]
    abel
  rw [e, dotProduct_transpose_mul_add_mul_mulVec hs, ← mulVec_mulVec,
    dotProduct_mulVec x P, ← mulVec_transpose, hs]

private theorem trace_bound {A K P : Matrix ι ι ℝ} (hK : K.PosDef)
    (he : A * K + K * Aᵀ = -(1 + 1)) (hs : Pᵀ = P)
    (hf : ∀ x : ι → ℝ, x ⬝ᵥ ((P * (A + P)) *ᵥ x) ≤ 0) :
    (P * K * P).trace ≤ P.trace := by
  have h : (-(P * A + Aᵀ * P + 2 * P ^ 2)).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr ?_) ?_
    · change (-(P * A + Aᵀ * P + 2 * P ^ 2))ᵀ = _
      rw [transpose_neg, two_mul, pow_two, transpose_add, transpose_add, transpose_add,
        transpose_mul, transpose_mul, transpose_mul, hs, transpose_transpose, add_comm (Aᵀ * P)]
    · intro x
      rw [star_trivial, neg_mulVec, dotProduct_neg, residual_apply A hs]
      linarith [hf x]
  have ht := h.trace_mul_nonneg hK.posSemidef
  rw [neg_mul, trace_neg, two_mul, pow_two, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul,
    trace_add, trace_add, trace_add, ← trace_mul_cycle P K Aᵀ, ← trace_mul_cycle P K P] at ht
  have eq := congrArg (fun M => (P * M).trace) he
  simp only [Matrix.mul_add, ← Matrix.mul_assoc, mul_neg, Matrix.mul_one, trace_add,
    trace_neg] at eq
  linarith

private theorem trace_maximizer {A P : Matrix ι ι ℝ} (hA : A.IsHurwitz) (hs : Pᵀ = P)
    (hf : ∀ x : ι → ℝ, x ⬝ᵥ ((P * (A + P)) *ᵥ x) ≤ 0)
    (hm : ∀ Q : Matrix ι ι ℝ, Qᵀ = Q →
      (∀ x : ι → ℝ, x ⬝ᵥ ((Q * (A + Q)) *ᵥ x) ≤ 0) → Q.trace ≤ P.trace) :
    P * A + Aᵀ * P + 2 * P ^ 2 = 0 := by
  obtain ⟨K, hK, he⟩ := gramian hA
  let Z := K⁻¹
  have hsZ : Zᵀ = Z := (isHermitian_iff_isSymm.mp hK.inv.isHermitian).eq
  have hu := (isUnit_iff_isUnit_det _).mp hK.isUnit
  have hKZ : K * Z = 1 := mul_nonsing_inv _ hu
  have hZK : Z * K = 1 := nonsing_inv_mul _ hu
  have hZ : Z * A + Aᵀ * Z + 2 * Z ^ 2 = 0 := by
    have eq := congrArg (fun M => Z * M * Z) he
    simp only [Matrix.mul_add, Matrix.add_mul, mul_neg, neg_mul, Matrix.mul_one] at eq
    rw [← Matrix.mul_assoc Z A K, Matrix.mul_assoc (Z * A) K Z, hKZ, Matrix.mul_one,
      ← Matrix.mul_assoc Z K Aᵀ, hZK, Matrix.one_mul] at eq
    rw [eq, two_mul, pow_two, neg_add_cancel]
  have hmax : Z.trace ≤ P.trace := by
    refine hm Z hsZ fun x => ?_
    have eq := residual_apply A hsZ x
    rw [hZ, zero_mulVec, dotProduct_zero] at eq
    linarith
  -- The squared distance from the feasible inverse, weighted by K, has nonpositive trace.
  have hD := hK.posSemidef.conjTranspose_mul_mul_same (P - Z)
  rw [conjTranspose_eq_transpose_of_trivial, transpose_sub, hs, hsZ] at hD
  have hzero : (P - Z) * K * (P - Z) = 0 := by
    apply hD.trace_eq_zero_iff.mp
    refine le_antisymm ?_ hD.trace_nonneg
    rw [Matrix.sub_mul, hZK, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_assoc P K Z, hKZ, Matrix.mul_one, trace_sub, trace_sub, trace_sub]
    linarith [trace_bound hK he hs hf]
  have hP : P = Z := by
    apply sub_eq_zero.mp
    apply Matrix.mulVec_injective
    funext x
    rw [zero_mulVec]
    by_contra hx
    have eq := congrArg (fun M => x ⬝ᵥ (M *ᵥ x)) hzero
    simp only [← mulVec_mulVec, dotProduct_mulVec x (P - Z), ← mulVec_transpose,
      transpose_sub, hs, hsZ, zero_mulVec, dotProduct_zero] at eq
    have hv := hK.dotProduct_mulVec_pos hx
    rw [star_trivial, eq] at hv
    exact lt_irrefl _ hv
  rw [hP, hZ]

/-- A drift $f$ splits orthogonally into the negative gradient of a differentiable real
potential $U$ and a remainder $r$ if $f=-\nabla U+r$ and $\langle\nabla U,r\rangle=0$
at every point of the real Hilbert space. The definition extends the finite-dimensional
convention to real Hilbert spaces.

Source: R. D. Brackston, A. Wynn and M. P. H. Stumpf, *Construction of quasipotentials for
stochastic dynamical systems: An optimization approach*, Physical Review E 98 (2018), 022136,
preprint arXiv:1805.07273, Section II (not read; unverified) -/
def IsOrthogonalSplit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → E) (U : E → ℝ) (r : E → E) : Prop :=
  Differentiable ℝ U ∧ ∀ x, f x = -gradient U x + r x ∧ ⟪gradient U x, r x⟫ = 0

private theorem quadratic_gradient {P : Matrix ι ι ℝ} (hs : Pᵀ = P)
    (x : EuclideanSpace ℝ ι) :
    HasGradientAt (fun v => ⟪v, P.toEuclideanLin v⟫ * (1 / 2)) (P.toEuclideanLin x) x := by
  have h := isSymmetric_toEuclideanLin_iff.mpr (isHermitian_iff_isSymm.mpr hs)
  let L := P.toEuclideanLin.toContinuousLinearMap
  have hd := ((hasFDerivAt_id x).inner ℝ L.hasFDerivAt).mul_const (1 / 2 : ℝ)
  apply hasGradientAt_iff_hasFDerivAt.mpr
  refine hd.congr_fderiv ?_
  ext y
  simp only [smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_id', id,
    InnerProductSpace.toDual_apply_apply, L, LinearMap.coe_toContinuousLinearMap', smul_eq_mul]
  rw [← h x y, real_inner_comm y (P.toEuclideanLin x)]
  ring

/-- Let $A$ be a real square matrix whose complex eigenvalues have strictly negative real
parts, so $A$ has full rank. Let $P$ maximize the trace among all real symmetric matrices
satisfying $x^\top P(A+P)x\le 0$ for every real vector $x$. Then
$PA + A^\top P + 2P^2 = 0$. The quadratic potential $U(x)=x^\top Px/2$ has gradient $Px$,
and the drift $Ax$ splits orthogonally into $-\nabla U(x)$ and $(A+P)x$.

The proof uses `Matrix.sylvester_integral_of_isHurwitz` and `Matrix.PosSemidef.trace_mul_nonneg`.

Source: R. D. Brackston, A. Wynn and M. P. H. Stumpf, *Construction of quasipotentials for
stochastic dynamical systems: An optimization approach*, Physical Review E 98 (2018), 022136,
preprint arXiv:1805.07273, Sections II and III, Lemma 1 (Appendix A) (not read; unverified) -/
theorem trace_maximal_quadratic_potential_is_orthogonal {A P : Matrix ι ι ℝ}
    (hA : A.IsHurwitz) (hs : Pᵀ = P)
    (hf : ∀ x : ι → ℝ, x ⬝ᵥ ((P * (A + P)) *ᵥ x) ≤ 0)
    (hm : ∀ Q : Matrix ι ι ℝ, Qᵀ = Q →
      (∀ x : ι → ℝ, x ⬝ᵥ ((Q * (A + Q)) *ᵥ x) ≤ 0) → Q.trace ≤ P.trace) :
    let U := fun x : EuclideanSpace ℝ ι => ⟪x, P.toEuclideanLin x⟫ * (1 / 2)
    P * A + Aᵀ * P + 2 * P ^ 2 = 0 ∧
      (∀ x, HasGradientAt U (P.toEuclideanLin x) x) ∧
      IsOrthogonalSplit A.toEuclideanLin U (A + P).toEuclideanLin := by
  intro U
  have h := trace_maximizer hA hs hf hm
  refine ⟨h, quadratic_gradient hs, fun x => (quadratic_gradient hs x).differentiableAt, ?_⟩
  intro x
  rw [show gradient U x = _ from (quadratic_gradient hs x).gradient]
  constructor
  · rw [map_add, LinearMap.add_apply]
    abel
  · rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    change (P *ᵥ x.ofLp) ⬝ᵥ ((A + P) *ᵥ x.ofLp) = 0
    have he := residual_apply A hs x.ofLp
    rw [h, zero_mulVec, dotProduct_zero, ← mulVec_mulVec, dotProduct_mulVec x.ofLp P,
      ← mulVec_transpose, hs] at he
    linarith

end Biology.OrthogonalDrift
