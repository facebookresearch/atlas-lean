/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The hyperbolic-plane shift for real Clifford algebras

Use the positive-square convention: the square of an embedded vector is the value of its form.
Adding a positive and a negative square gives a two-by-two matrix algebra over the old algebra.
-/

@[expose] public section

open scoped Matrix
open Matrix Module

namespace CliffordAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V)

private abbrev shiftedForm :=
  Q.prod ((QuadraticMap.sq (R := ℝ)).prod (-QuadraticMap.sq (R := ℝ)))

private abbrev Mat := Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q)
private abbrev sc := algebraMap ℝ (CliffordAlgebra Q)

private noncomputable def gen : V × (ℝ × ℝ) →ₗ[ℝ] Mat Q where
  toFun x := !![ι Q x.1, sc Q (x.2.1 + x.2.2); sc Q (x.2.1 - x.2.2), -ι Q x.1]
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp [sc] <;> abel
  map_smul' r x := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sc, Matrix.smul_apply, Algebra.smul_def, mul_add, mul_sub]

private theorem gen_sq (x : V × (ℝ × ℝ)) :
    gen Q x * gen Q x = algebraMap ℝ _ (shiftedForm Q x) := by
  rcases x with ⟨v, a, b⟩
  have h₁ := Algebra.commutes (A := CliffordAlgebra Q) (a + b) (ι Q v)
  have h₂ := Algebra.commutes (A := CliffordAlgebra Q) (a - b) (ι Q v)
  have hd₁ : sc Q (Q v) + sc Q (a + b) * sc Q (a - b) = sc Q (Q v + (a * a + -(b * b))) := by
    rw [← map_mul, ← map_add]; congr 1; ring
  have hd₂ : sc Q (a - b) * sc Q (a + b) + sc Q (Q v) = sc Q (Q v + (a * a + -(b * b))) := by
    rw [← map_mul, ← map_add]; congr 1; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gen, sc, Matrix.mul_apply, Fin.sum_univ_two, shiftedForm, QuadraticMap.prod_apply,
      QuadraticMap.sq_apply, ι_sq_scalar, Matrix.algebraMap_eq_diagonal, -map_add, -map_sub,
      -map_neg, -map_mul, h₁, h₂, hd₁, hd₂]

private noncomputable def matrixHom := lift (shiftedForm Q) ⟨gen Q, gen_sq Q⟩

private theorem gen_mem (x : V × (ℝ × ℝ)) : gen Q x ∈ (matrixHom Q).range :=
  ⟨ι _ x, lift_ι_apply _ _ _⟩

private theorem matrixHom_surjective : Function.Surjective (matrixHom Q) := by
  let R := (matrixHom Q).range
  -- The two null directions in the added plane give the off-diagonal matrix units.
  have hu : single 0 1 (1 : CliffordAlgebra Q) ∈ R := by
    have h := gen_mem Q (0, 1 / 2, 1 / 2)
    convert h using 1
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [gen, sc, Matrix.single, -map_add, -map_sub,
      -map_neg]
  have hl : single 1 0 (1 : CliffordAlgebra Q) ∈ R := by
    have h := gen_mem Q (0, 1 / 2, -(1 / 2))
    convert h using 1
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [gen, sc, Matrix.single, -map_add, -map_sub,
      -map_neg]
  have he (i j : Fin 2) : single i j (1 : CliffordAlgebra Q) ∈ R := by
    fin_cases i <;> fin_cases j
    · simpa using R.mul_mem hu hl
    · exact hu
    · exact hl
    · simpa using R.mul_mem hl hu
  -- Once all matrix units are available, it suffices to fill the top-left entry.
  have hcorner (x : CliffordAlgebra Q) : single 0 0 x ∈ R := by
    induction x using CliffordAlgebra.induction with
    | algebraMap r =>
      simpa only [Matrix.smul_single, Algebra.smul_def r (1 : CliffordAlgebra Q), mul_one] using
        R.smul_mem (he 0 0) r
    | ι v =>
      simpa [gen, sc] using R.mul_mem (R.mul_mem (he 0 0) (gen_mem Q (v, 0, 0))) (he 0 0)
    | add x y hx hy => simpa [single_add] using R.add_mem hx hy
    | mul x y hx hy => simpa using R.mul_mem hx hy
  intro M
  change M ∈ R
  rw [M.matrix_eq_sum_single]
  apply R.sum_mem; intro i _; apply R.sum_mem; intro j _
  simpa using R.mul_mem (R.mul_mem (he i 0) (hcorner (M i j))) (he 0 j)

private noncomputable def exteriorBasis [FiniteDimensional ℝ V] :
    Basis (Finset (Fin (finrank ℝ V))) ℝ (CliffordAlgebra Q) := by
  letI := invertibleOfNonzero (two_ne_zero : (2 : ℝ) ≠ 0)
  exact (Module.finBasis ℝ V).ExteriorAlgebra.map (equivExterior Q).symm

private theorem cliffordDimension [FiniteDimensional ℝ V] :
    finrank ℝ (CliffordAlgebra Q) = 2 ^ finrank ℝ V := by
  simpa using Module.finrank_eq_card_basis (exteriorBasis Q)

/-- **Adding a hyperbolic plane to a real Clifford algebra.** Let $Q$ be a quadratic form on a
finite-dimensional real vector space $V$. The Clifford algebra of $(v,a,b)\mapsto Q(v)+a^2-b^2$
is isomorphic, as a real algebra, to the two-by-two matrices over the Clifford algebra of $Q$.
Writing $u$ for the Clifford image of $v$, the generator $(v,a,b)$ maps to the matrix with
rows $(u,a+b)$ and $(a-b,-u)$; the off-diagonal real scalars act by the unit of the algebra.

Source: J. Gallier, *Clifford Algebras, Clifford Groups, and a Generalization of the Quaternions:
The Pin and Spin Groups*, arXiv:0805.0311v3, §1.6, Lemma 1.15, pp. 34–35
(https://arxiv.org/pdf/0805.0311v3#page=34), for the shift from signature $(p,q)$ to
$(p+1,q+1)$ and the identification of the plane algebra with real two-by-two matrices.
The specified matrix coordinates and the extension to degenerate forms are derived here. -/
theorem exists_equiv_matrix_of_hyperbolic_plane [FiniteDimensional ℝ V] :
    ∃ e : CliffordAlgebra (Q.prod ((QuadraticMap.sq (R := ℝ)).prod (-QuadraticMap.sq (R := ℝ))))
        ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) (CliffordAlgebra Q),
      ∀ (v : V) (a b : ℝ), e (ι _ (v, a, b)) =
        !![ι Q v, algebraMap ℝ _ (a + b); algebraMap ℝ _ (a - b), -ι Q v] := by
  let := Module.Finite.of_basis (exteriorBasis Q)
  let := Module.Finite.of_basis (exteriorBasis (shiftedForm Q))
  have hd : finrank ℝ (CliffordAlgebra (shiftedForm Q)) = finrank ℝ (Mat Q) := by
    rw [Module.finrank_matrix, cliffordDimension, cliffordDimension, Module.finrank_prod,
      Module.finrank_prod]
    simp [pow_add]; ring
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (matrixHom Q).toLinearMap) hd).mpr (matrixHom_surjective Q)
  refine ⟨AlgEquiv.ofBijective (matrixHom Q) ⟨hinj, matrixHom_surjective Q⟩, fun v a b => ?_⟩
  exact lift_ι_apply (gen Q) (gen_sq Q) (v, a, b)

end CliffordAlgebra
