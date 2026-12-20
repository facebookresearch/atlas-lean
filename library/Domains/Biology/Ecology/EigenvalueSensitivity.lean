/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import MathlibExt.Analysis.Matrix.DeterminantDerivative
import MathlibExt.LinearAlgebra.Matrix.GrinbergPrincipalMinor

/-!
# Eigenvalue sensitivity in matrix population models

We apply the implicit function theorem to the characteristic polynomial in the matrix entries
and the spectral parameter. Jacobi's formula computes its differential even at a singular
matrix. The adjugate identity for the left and right kernels converts the cofactors into the
entrywise sensitivity formula without normalising either eigenvector.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.EigenvalueSensitivityWanted

open Matrix Polynomial Filter Topology

variable {n : ℕ}

/-- `lam` is a **simple eigenvalue** of the matrix with entries `a`: a root of multiplicity
exactly one of its characteristic polynomial. -/
def IsSimpleEigenvalue (a : Fin n → Fin n → ℝ) (lam : ℝ) : Prop :=
  (Matrix.of a).charpoly.rootMultiplicity lam = 1

local notation "Entries" => (Fin n → Fin n → ℝ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

open scoped Matrix.Norms.Elementwise in
-- The matrix argument carries the entrywise sup norm. Factor the characteristic polynomial
-- through the linear map (a, λ) ↦ λI - a, then identify the derivative on lines by Jacobi.
private lemma charpolyDifferential (a : Entries) (lam : ℝ) :
    ∃ D : Entries × ℝ →L[ℝ] ℝ,
      HasStrictFDerivAt (fun p : Entries × ℝ => (Matrix.of p.1).charpoly.eval p.2) D (a, lam) ∧
      ∀ (b : Entries) (t : ℝ), D (b, t) =
        ((scalar (Fin n) lam - Matrix.of a).adjugate * (t • (1 : Mat) - Matrix.of b)).trace := by
  let d : ContinuousMultilinearMap ℝ (fun _ : Fin n => Fin n → ℝ) ℝ :=
    { toMultilinearMap := (Matrix.detRowAlternating : (Fin n → ℝ) [⋀^Fin n]→ₗ[ℝ] ℝ).toMultilinearMap
      cont := (continuous_id : Continuous (fun B : Mat => B)).matrix_det }
  let L : Entries × ℝ →L[ℝ] Entries :=
    (ContinuousLinearMap.snd ℝ Entries ℝ).smulRight ((1 : Mat).row) -
      ContinuousLinearMap.fst ℝ Entries ℝ
  have heq : (fun p : Entries × ℝ => (Matrix.of p.1).charpoly.eval p.2) = d ∘ L := by
    funext p
    rw [eval_charpoly, scalar_apply, ← smul_one_eq_diagonal]
    rfl
  rw [heq]
  refine ⟨_, (d.hasStrictFDerivAt (L (a, lam))).comp (a, lam) L.hasStrictFDerivAt, ?_⟩
  intro b t
  rw [scalar_apply, ← smul_one_eq_diagonal]
  let B : Mat := lam • (1 : Mat) - Matrix.of a
  let H : Mat := t • (1 : Mat) - Matrix.of b
  let c : ℝ → Mat := fun s => B + s • H
  have hc : HasDerivAt c H 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0 : ℝ)).smul_const H).const_add B)
  have hdet : HasDerivAt (fun s => (c s).det) (d.linearDeriv (c 0) H) 0 :=
    (d.hasFDerivAt (c 0)).comp_hasDerivAt 0 hc
  have h := hdet.deriv.symm.trans (Matrix.deriv_det_eq_trace_adjugate_mul c 0 hc.differentiableAt)
  erw [hc.deriv, show c 0 = B by simp [c]] at h
  exact h

/-- **Caswell's sensitivity formula** (Caswell 1978; Magnus 1985, Theorem 2, eq. (17)). Let
`lam` be a simple real eigenvalue of `A = (a_ij)` with nonzero right eigenvector `w`
(`A w = lam w`) and nonzero left eigenvector `v` (`vᵀ A = lam vᵀ`). Then `⟨v, w⟩ ≠ 0`, and
there is a function `Λ` of the entries, with `Λ(A) = lam`, that is differentiable at `A`, whose
value at every matrix near `A` is a root of that matrix's characteristic polynomial, and whose
partial derivative in the entry `a_ij` is `v_i w_j / ⟨v, w⟩`.

Sources: H. Caswell, "A general formula for the sensitivity of population growth rate to changes
in life history parameters", Theor. Popul. Biol. 14 (1978) 215–230,
doi:10.1016/0040-5809(78)90025-4 (restated in H. de Kroon, J. van Groenendael and J. Ehrlén,
"Elasticities: a review of methods and model limitations", Ecology 81 (2000) 607–618);
J. R. Magnus, "On differentiating eigenvalues and eigenvectors", Econometric Theory 1 (1985)
179–191, Theorem 2, eq. (17). -/
theorem eigenvalue_sensitivity (a : Fin n → Fin n → ℝ) (lam : ℝ)
    (hsimple : IsSimpleEigenvalue a lam) (w v : Fin n → ℝ) (hw : w ≠ 0) (hv : v ≠ 0)
    (hAw : Matrix.of a *ᵥ w = lam • w) (hvA : v ᵥ* Matrix.of a = lam • v) :
    v ⬝ᵥ w ≠ 0 ∧
      ∃ Λ : (Fin n → Fin n → ℝ) → ℝ, Λ a = lam ∧ DifferentiableAt ℝ Λ a ∧
        (∀ᶠ b in 𝓝 a, (Matrix.of b).charpoly.eval (Λ b) = 0) ∧
        ∀ i j, fderiv ℝ Λ a (Pi.single i (Pi.single j (1 : ℝ))) = v i * w j / (v ⬝ᵥ w) := by
  let B := scalar (Fin n) lam - Matrix.of a
  change (Matrix.of a).charpoly.rootMultiplicity lam = 1 at hsimple
  obtain ⟨hp, hr⟩ := rootMultiplicity_pos'.mp (show 0 < (Matrix.of a).charpoly.rootMultiplicity lam
    by rw [hsimple]; exact zero_lt_one)
  have ht : B.adjugate.trace ≠ 0 := by
    rw [show B.adjugate.trace = (Matrix.of a).charpoly.derivative.eval lam from
      (eval_derivative_charpoly _ _).symm]
    intro h
    exact (lt_irrefl 1) (((one_lt_rootMultiplicity_iff_isRoot hp).mpr ⟨hr, h⟩).trans_eq hsimple)
  have hwB : B *ᵥ w = 0 := by
    simp [B, sub_mulVec, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec, hAw]
  have hvB : v ᵥ* B = 0 := by
    simp [B, vecMul_sub, scalar_apply, ← smul_one_eq_diagonal, vecMul_smul, hvA]
  have hcross := trace_adjugate_kernel B w v hwB hvB
  have hpair : v ⬝ᵥ w ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
    intro h
    have he := hcross j i
    rw [h, zero_mul] at he
    exact mul_ne_zero (mul_ne_zero hj hi) ht he
  obtain ⟨D, hD, hdir⟩ := charpolyDifferential a lam
  have hvert (t : ℝ) : D (0, t) = t * B.adjugate.trace := by
    rw [hdir]
    change (B.adjugate * (t • (1 : Mat) - 0)).trace = _
    rw [sub_zero, Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul]
  have hinv : (D ∘L .inr ℝ (Entries) ℝ).IsInvertible := by
    apply ContinuousLinearMap.IsInvertible.of_inverse
      (g := B.adjugate.trace⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    · refine ContinuousLinearMap.ext fun t => ?_
      change D (0, B.adjugate.trace⁻¹ * t) = t
      rw [hvert, mul_comm _ t, mul_assoc, inv_mul_cancel₀ ht, mul_one]
    · refine ContinuousLinearMap.ext fun t => ?_
      change B.adjugate.trace⁻¹ * D (0, t) = t
      rw [hvert, mul_left_comm, inv_mul_cancel₀ ht, mul_one]
  let Λ := hD.implicitFunctionOfProdDomain hinv
  have hΛ : Λ a = lam :=
    (hD.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv).self_of_nhds.mp rfl
  have hd : DifferentiableAt ℝ Λ a :=
    (hD.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv).differentiableAt
  have hroot : ∀ᶠ b in 𝓝 a, (Matrix.of b).charpoly.eval (Λ b) = 0 := by
    filter_upwards [hD.eventually_apply_implicitFunctionOfProdDomain hinv] with b hb
    exact hb.trans hr
  refine ⟨hpair, Λ, hΛ, hd, hroot, ?_⟩
  -- Differentiate the local root identity along the graph of Λ.
  have hcomp := hD.hasFDerivAt
  rw [← hΛ] at hcomp
  have hz := (hcomp.comp a ((hasFDerivAt_id (𝕜 := ℝ) a).prodMk
    hd.hasFDerivAt)).congr_of_eventuallyEq
    (f₁ := fun _ => 0) (hroot.mono fun _ hb => hb.symm)
  intro i j
  let e : Entries := Pi.single i (Pi.single j (1 : ℝ))
  have he : D (e, fderiv ℝ Λ a e) = 0 :=
    DFunLike.congr_fun (hz.unique (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) a)) e
  rw [hdir, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_smul,
    smul_eq_mul, ← single_eq_of_single_single, trace_mul_single, MulOpposite.op_one, one_smul,
    sub_eq_zero] at he
  apply (eq_div_iff hpair).mpr
  apply mul_right_cancel₀ ht
  rw [mul_right_comm, he, mul_comm (v i), hcross, mul_comm]

end WantedExt.Biology.Ecology.EigenvalueSensitivityWanted
