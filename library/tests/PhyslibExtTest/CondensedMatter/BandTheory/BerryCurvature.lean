/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.Topology.ChernNumber
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

open CondensedMatter.BandTheory CondensedMatter.Topology
open scoped Matrix ContDiff

namespace PhyslibExtTest.CondensedMatter.BandTheory.BerryCurvature

local notation "BrillouinPlane" => EuclideanSpace ℝ (Fin 2)

/-! ### The hypotheses are jointly satisfiable -/

/-- The standard basis of the Brillouin plane. -/
noncomputable def stdBasis : Module.Basis (Fin 2) ℝ BrillouinPlane :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

/-- The constant Bloch Hamiltonian `diag (0, 1)`. -/
def Hconst : BrillouinPlane → Matrix (Fin 2) (Fin 2) ℂ := fun _ => !![0, 0; 0, 1]

/-- The constant projection `diag (1, 0)` onto the lower band of `Hconst`. -/
def Pconst : BrillouinPlane → Matrix (Fin 2) (Fin 2) ℂ := fun _ => !![1, 0; 0, 0]

example : IsBlochHamiltonian stdBasis Hconst where
  isHermitian _ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Hconst, Matrix.conjTranspose_apply]
  smooth _ _ := contDiff_const
  periodic _ _ := rfl

/-- The lower band of `diag (0, 1)` is an isolated simple band, with gap `1`. -/
example : IsIsolatedSimpleBand Hconst (fun _ => 0) Pconst where
  smooth _ _ := contDiff_const
  isHermitian _ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Pconst, Matrix.conjTranspose_apply]
  idempotent _ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Pconst, Matrix.mul_apply, Fin.sum_univ_two]
  trace_eq_one _ := by simp [Pconst, Matrix.trace, Fin.sum_univ_two]
  eigen _ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Hconst, Pconst, Matrix.mul_apply, Fin.sum_univ_two]
  simple _ v hv := by
    have h1 : v 1 = 0 := by
      have := congrFun hv 1
      simpa [Hconst, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    funext i
    fin_cases i <;> simp [Pconst, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h1]
  gap := by
    refine ⟨1, one_pos, fun _ μ v hv hμ => ?_⟩
    have h0 := congrFun hμ 0
    have h1 := congrFun hμ 1
    simp [Hconst, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    by_cases hv0 : v 0 = 0
    · right
      have hv1 : v 1 ≠ 0 := by
        intro h
        exact hv (funext fun i => by fin_cases i <;> simp [hv0, h])
      have : μ = 1 :=
        mul_right_cancel₀ hv1 (by rw [one_mul]; exact h1.symm)
      simp [this]
    · left
      exact h0.resolve_right hv0

/-! ### A rank-one band with nonzero curvature

For the unit section `u (k) = (cos k₀, e^{i k₁} sin k₀)`, the connection is `A_x = 0`,
`A_y = -sin² k₀`, so that `∂ₓ A_y - ∂_y Aₓ = -sin (2 k₀)`, and the projector formula gives the
same curvature. -/

/-- The unit section `(cos k₀, e^{i k₁} sin k₀)`. -/
noncomputable def u0 : BrillouinPlane → Fin 2 → ℂ := fun k =>
  ![(Real.cos (k 0) : ℂ), Complex.exp ((k 1 : ℂ) * Complex.I) * (Real.sin (k 0) : ℂ)]

private lemma c00 (k : BrillouinPlane) (t : ℝ) :
    (k + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = k 0 + t := by simp

private lemma c01 (k : BrillouinPlane) (t : ℝ) :
    (k + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = k 1 := by simp

private lemma c10 (k : BrillouinPlane) (t : ℝ) :
    (k + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = k 0 := by simp

private lemma c11 (k : BrillouinPlane) (t : ℝ) :
    (k + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = k 1 + t := by simp

lemma kPartial0_u0 (k : BrillouinPlane) :
    kPartial 0 u0 k =
      ![-(Real.sin (k 0) : ℂ), Complex.exp ((k 1 : ℂ) * Complex.I) * Real.cos (k 0)] := by
  unfold kPartial lineDeriv
  refine HasDerivAt.deriv ?_
  have hx : HasDerivAt (fun t : ℝ => k 0 + t) 1 0 := (hasDerivAt_id' (0:ℝ)).const_add (k 0)
  refine hasDerivAt_pi.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · simp only [u0, c00, c01, Matrix.cons_val_zero]
    have h := hx.cos.ofReal_comp
    simpa using h
  · simp only [u0, c00, c01, Matrix.cons_val_one]
    have h := (hasDerivAt_const (0:ℝ) (Complex.exp ((k 1 : ℂ) * Complex.I))).mul hx.sin.ofReal_comp
    simp only [zero_mul, zero_add, add_zero, mul_one] at h
    exact h

lemma kPartial1_u0 (k : BrillouinPlane) :
    kPartial 1 u0 k = ![0, Complex.I * Complex.exp ((k 1 : ℂ) * Complex.I) * Real.sin (k 0)] := by
  unfold kPartial lineDeriv
  refine HasDerivAt.deriv ?_
  have hy : HasDerivAt (fun t : ℝ => k 1 + t) 1 0 := (hasDerivAt_id' (0:ℝ)).const_add (k 1)
  refine hasDerivAt_pi.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · simp only [u0, c10, c11, Matrix.cons_val_zero]
    exact hasDerivAt_const _ _
  · simp only [u0, c10, c11, Matrix.cons_val_one]
    have h := (((hy.ofReal_comp).mul_const Complex.I).cexp).mul_const (Real.sin (k 0) : ℂ)
    simpa [mul_comm, mul_left_comm, mul_assoc] using h

private lemma hc (x : ℝ) :
    star (Complex.exp ((x : ℂ) * Complex.I)) * Complex.exp ((x : ℂ) * Complex.I) = 1 := by
  have hn : ‖Complex.exp ((x : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have h2 := Complex.mul_conj (Complex.exp ((x : ℂ) * Complex.I))
  rw [Complex.normSq_eq_norm_sq, hn] at h2
  rw [Complex.star_def, mul_comm]
  simpa using h2

lemma u0_unit (q : BrillouinPlane) : star (u0 q) ⬝ᵥ u0 q = 1 := by
  have h := hc (q 1)
  simp only [dotProduct, Fin.sum_univ_two, u0, Pi.star_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, star_mul']
  have e : ((Real.cos (q 0) : ℂ)) ^ 2 + (Real.sin (q 0) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (q 0)
  simp only [Complex.star_def, Complex.conj_ofReal] at h ⊢
  linear_combination e + (Real.sin (q 0) : ℂ) ^ 2 * h

lemma u0_diff (k : BrillouinPlane) : ContDiffAt ℝ 2 u0 k := by
  have hx0 : ContDiff ℝ 2 (fun x : BrillouinPlane => x 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : BrillouinPlane →L[ℝ] ℝ).contDiff
  have hx1 : ContDiff ℝ 2 (fun x : BrillouinPlane => x 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : BrillouinPlane →L[ℝ] ℝ).contDiff
  refine ContDiff.contDiffAt ?_
  refine contDiff_pi.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · simp only [u0, Matrix.cons_val_zero]
    exact Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp hx0)
  · simp only [u0, Matrix.cons_val_one]
    exact (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp hx1).mul contDiff_const)).mul
      (Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp hx0))

theorem curvature_u0 (k : BrillouinPlane) :
    berryCurvature (fun q => Matrix.vecMulVec (u0 q) (star (u0 q))) k = -Real.sin (2 * k 0) := by
  rw [berryCurvature_vecMulVec u0 k ((u0_diff k).differentiableAt (by norm_num))
    (Filter.Eventually.of_forall u0_unit), kPartial0_u0, kPartial1_u0]
  have h := hc (k 1)
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h ⊢
  have e : star (Complex.exp ((k 1 : ℂ) * Complex.I) * (Real.cos (k 0) : ℂ)) *
      (Complex.I * Complex.exp ((k 1 : ℂ) * Complex.I) * (Real.sin (k 0) : ℂ)) =
      Complex.I * ((Real.cos (k 0) * Real.sin (k 0) : ℝ) : ℂ) := by
    rw [star_mul']
    have hr : star (Real.cos (k 0) : ℂ) = (Real.cos (k 0) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    rw [hr, Complex.ofReal_mul]
    linear_combination (Complex.I * (Real.cos (k 0) : ℂ) * (Real.sin (k 0) : ℂ)) * h
  rw [e, mul_zero, zero_add]
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  rw [Real.sin_two_mul]
  ring

lemma conn0 (k : BrillouinPlane) : berryConnection u0 0 k = 0 := by
  have h := hc (k 1)
  rw [berryConnection, kPartial0_u0]
  have e : star (u0 k) ⬝ᵥ ![-(Real.sin (k 0) : ℂ),
      Complex.exp ((k 1 : ℂ) * Complex.I) * Real.cos (k 0)] = 0 := by
    simp only [dotProduct, Fin.sum_univ_two, u0, Pi.star_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, star_mul']
    have hr : ∀ x : ℝ, star (x : ℂ) = (x : ℂ) := fun x => by
      rw [Complex.star_def, Complex.conj_ofReal]
    rw [hr, hr]
    linear_combination ((Real.sin (k 0) : ℂ) * (Real.cos (k 0) : ℂ)) * h
  rw [e]
  simp

lemma conn1 (k : BrillouinPlane) : berryConnection u0 1 k = -Real.sin (k 0) ^ 2 := by
  have h := hc (k 1)
  rw [berryConnection, kPartial1_u0]
  have e : star (u0 k) ⬝ᵥ ![0, Complex.I * Complex.exp ((k 1 : ℂ) * Complex.I) *
      Real.sin (k 0)] = Complex.I * ((Real.sin (k 0) ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Fin.sum_univ_two, u0, Pi.star_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, star_mul']
    have hr : ∀ x : ℝ, star (x : ℂ) = (x : ℂ) := fun x => by
      rw [Complex.star_def, Complex.conj_ofReal]
    simp only [hr, Complex.ofReal_pow]
    linear_combination (Complex.I * (Real.sin (k 0) : ℂ) ^ 2) * h
  rw [e, ← mul_assoc, Complex.I_mul_I, neg_mul, one_mul, Complex.neg_re, Complex.ofReal_re]

/-- The curvature of a constant projection vanishes. -/
example (N : ℕ) (P : Matrix (Fin N) (Fin N) ℂ) (k : BrillouinPlane) :
    berryCurvature (fun _ => P) k = 0 := by
  simp [berryCurvature, berryCurvatureComplex, kPartialMatrix, kPartial, lineDeriv, deriv_const']

end PhyslibExtTest.CondensedMatter.BandTheory.BerryCurvature
