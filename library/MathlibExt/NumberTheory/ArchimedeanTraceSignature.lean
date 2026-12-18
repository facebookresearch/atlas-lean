/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.Trace.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Complex
import Mathlib.Tactic

/-!
# The real normal form of the number-field trace pairing

The mixed embedding identifies the real scalar extension with a product of real and
complex fields. Each real coordinate contributes one positive square, and each complex
coordinate contributes one positive and one negative square.

## References

* Brian Conrad, Math 248A, *Sign of discriminant*, Lemma 0.2, p. 1,
  <https://math.stanford.edu/~conrad/248APage/handouts/signdisc.pdf>.
-/

namespace MathlibExt.NumberTheory

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Module
open scoped TensorProduct

private noncomputable def arch (K : Type*) [Field K] [NumberField K] :
    (ℝ ⊗[ℚ] K) ≃ₐ[ℝ] mixedSpace K := by
  classical
  let f := AlgHom.liftEquiv ℚ ℝ K (mixedSpace K) (mixedEmbedding K).toRatAlgHom
  let B := (integralBasis K).baseChange ℝ
  let E := B.equiv (latticeBasis K) (Equiv.refl _)
  have h : f.toLinearMap=E.toLinearMap := by
    apply B.ext; intro i; change f (B i) = E (B i); rw [Basis.equiv_apply]
    simp [B,AlgHom.liftEquiv_tmul,Basis.baseChange_apply,latticeBasis_apply,f]
  exact AlgEquiv.ofBijective f (by
    change Function.Bijective f.toLinearMap; rw [h]; exact E.bijective)

private lemma piTrace {L ι : Type*} [Field L] [Fintype ι] (x : ι → L) :
    Algebra.trace L (ι → L) x=∑ i, x i := by
  classical
  rw [Algebra.trace_eq_matrix_trace (Pi.basisFun L ι),Matrix.trace]
  apply Finset.sum_congr rfl; intro i _; rw [Matrix.diag_apply,Algebra.leftMulMatrix_eq_repr_mul]
  simp [Pi.basisFun_apply]

private abbrev realCoords (K : Type*) [Field K] :=
  ({w : InfinitePlace K // w.IsReal} → ℝ) ×
    (({w : InfinitePlace K // w.IsComplex} → ℝ) × ({w : InfinitePlace K // w.IsComplex} → ℝ))
private noncomputable def diagonalize (K : Type*) [Field K] : mixedSpace K ≃ₗ[ℝ] realCoords K where
  toFun z := (z.1,(fun j ↦ Real.sqrt 2*(z.2 j).re,fun j ↦ Real.sqrt 2*(z.2 j).im))
  invFun x := (x.1, fun j ↦ ⟨x.2.1 j/Real.sqrt 2,x.2.2 j/Real.sqrt 2⟩)
  left_inv z := by
    refine Prod.ext ?_ ?_
    · rfl
    · funext j; apply Complex.ext <;> dsimp <;> field_simp
  right_inv x := by
    refine Prod.ext ?_ ?_
    · rfl
    · apply Prod.ext <;> funext j <;> dsimp <;> field_simp
  map_add' x y := by ext <;> simp [realCoords,mul_add]
  map_smul' c z := by ext <;> simp [realCoords,Complex.real_smul] <;> ring

open scoped Classical in
/-- **The real trace-square form has one negative square per complex place.**
Write $r_1$ and $r_2$ for the numbers of real places and conjugate pairs of nonreal
embeddings. On $\mathbb R\otimes_{\mathbb Q}K$, the form $z\mapsto\mathrm{Tr}(z^2)$ is
linearly equivalent to a diagonal form with $r_1+r_2$ positive and $r_2$ negative squares.

Source: Brian Conrad, Math 248A, *Sign of discriminant*, Lemma 0.2, p. 1,
<https://math.stanford.edu/~conrad/248APage/handouts/signdisc.pdf>. -/
public theorem archimedean_trace_signature (K : Type*) [Field K] [NumberField K] :
    ∃ e : (ℝ ⊗[ℚ] K) ≃ₗ[ℝ] (({w : InfinitePlace K // w.IsReal} → ℝ) ×
      (({w : InfinitePlace K // w.IsComplex} → ℝ) × ({w : InfinitePlace K // w.IsComplex} → ℝ))),
      ∀ z, Algebra.trace ℝ (ℝ ⊗[ℚ] K) (z ^ 2) =
        (∑ i, ((e z).1 i)^2) + (∑ j, ((e z).2.1 j)^2) - (∑ j, ((e z).2.2 j)^2) := by
  classical
  refine ⟨(arch K).toLinearEquiv.trans (diagonalize K),fun z ↦ ?_⟩
  rw [← Algebra.trace_eq_of_algEquiv (arch K),map_pow]
  let x := arch K z
  change Algebra.trace ℝ (mixedSpace K) (x^2) = _
  rw [Algebra.trace_prod_apply,piTrace,← Algebra.trace_trace (R := ℝ) (S := ℂ),piTrace,
    Algebra.trace_complex_apply,Complex.re_sum,Finset.mul_sum]
  change (∑ i, x.1 i^2) + (∑ j, 2*((x.2 j)^2).re) =
    (∑ i, x.1 i^2) + (∑ j, (Real.sqrt 2*(x.2 j).re)^2) - (∑ j, (Real.sqrt 2*(x.2 j).im)^2)
  rw [add_sub_assoc,← Finset.sum_sub_distrib]; congr 1; apply Finset.sum_congr rfl; intro j _
  simp [sq,Complex.mul_re]; nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]

end MathlibExt.NumberTheory
