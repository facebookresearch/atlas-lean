/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.RelationTensorChartCompatibility
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Original finite matrix relations and actual tensor coefficient presentation rows

An original finite matrix A gives its native finite free relation map
R^m→R^n and coefficient quotient R^n/range(A). Native finite-presentation
transport proves this original quotient is finitely presented, without a
Noetherian hypothesis. Tensoring gives the actual right-exact presentation
row M tensor R^m→M tensor R^n→M tensor the coefficient quotient.

Every original matrix relation is retained. No injectivity of the tensor
relation map or flatness of M is assumed; the nonflat clients use precisely
that possible failure while retaining the actual cokernel presentation.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe uR vM

namespace MathlibExt.FiniteRelationCoefficient

variable {R : Type uR} [CommRing R]
variable {M : Type vM} [AddCommGroup M] [Module R M]
variable {n m : ℕ}

/-- **The original finite matrix gives the native relation map.**
For \(A\in\operatorname{Mat}_{n\times m}(R)\), the map
\(A_\ell:R^m\to R^n\) is native \(\operatorname{Matrix.toLin'}(A)\).

**Context.** The finite matrix entries and original finite free
generator/relation modules are retained, including zero ranks.

Source: derived here. -/
abbrev matrixRelation (A : Matrix (Fin n) (Fin m) R) : (Fin m → R) →ₗ[R] (Fin n → R) :=
  A.toLin'

/-- **The original finite relation image is finitely generated.**
One has \(\operatorname{FG}(\operatorname{range}(A_\ell))\).

**Context.** The original finite free relation module is finite;
its native top submodule is finitely generated and its actual image remains so.

Source: derived here. -/
theorem matrixRelation_range_fg (A : Matrix (Fin n) (Fin m) R) :
    (LinearMap.range (matrixRelation A)).FG := by
  rw [LinearMap.range_eq_map]
  exact Module.Finite.fg_top.map (matrixRelation A)

/-- **The original finite relation coefficient quotient is genuinely finitely presented.**
The module \(C_A=R^n/\operatorname{range}(A_\ell)\) is finitely presented over \(R\).

**Context.** Native finite free presentation of \(R^n\), surjectivity
of its original quotient map and the proved finite generation of the actual relation image
supply the native finite-presentation theorem; no Noetherian premise is used.

Source: derived here. -/
instance matrixRelation_quotient_finitePresentation (A : Matrix (Fin n) (Fin m) R) :
    Module.FinitePresentation R ((Fin n → R) ⧸ LinearMap.range (matrixRelation A)) := by
  apply Module.finitePresentation_of_surjective (LinearMap.range (matrixRelation A)).mkQ
    (LinearMap.range (matrixRelation A)).mkQ_surjective
  rw [Submodule.ker_mkQ]
  exact matrixRelation_range_fg A

/-- **The original finite coefficient projection has exactly the actual relation image as kernel.**
One has \(\ker(\pi_A)=\operatorname{range}(A_\ell)\).

**Context.** The projection is the native quotient map of the original
matrix relation image; no chosen presentation or expected kernel is an input.

Source: derived here. -/
theorem matrixRelation_projection_kernel (A : Matrix (Fin n) (Fin m) R) :
    LinearMap.ker (LinearMap.range (matrixRelation A)).mkQ =
      LinearMap.range (matrixRelation A) := Submodule.ker_mkQ _

/-- **The actual finite tensor presentation row is a native short complex.**
The row is \(M\otimes R^m\xrightarrow{1\otimes A_\ell}M\otimes R^n
\xrightarrow{1\otimes\pi_A}M\otimes C_A\).

**Context.** Native tensor right exactness retains the original finite
matrix and actual quotient; the carrier is \(\max(v_M,u_R)\), because both finite free modules
have carrier universe \(u_R\). No tensor relation-map injectivity is assumed.

Source: derived here. -/
def matrixTensorPresentationRow (M : Type vM) [AddCommGroup M] [Module R M]
    (A : Matrix (Fin n) (Fin m) R) : ShortComplex (ModuleCat.{max vM uR} R) :=
  ShortComplex.mk (ModuleCat.ofHom ((matrixRelation A).lTensor M))
    (ModuleCat.ofHom ((LinearMap.range (matrixRelation A)).mkQ.lTensor M)) (by
      apply ModuleCat.hom_ext
      apply TensorProduct.ext
      apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro r
      change x ⊗ₜ[R] Submodule.Quotient.mk (matrixRelation A r) = 0
      have hr : (Submodule.Quotient.mk (matrixRelation A r) :
          (Fin n → R) ⧸ LinearMap.range (matrixRelation A)) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨r,rfl⟩
      rw [hr, TensorProduct.tmul_zero])

/-- **The original finite tensor presentation row is actually right exact.**
One has \(\operatorname{range}(1\otimes A_\ell)=\ker(1\otimes\pi_A)\).

**Context.** The original pair \(A_\ell,\pi_A\) is exact and \(\pi_A\) is surjective.
Native tensor right exactness proves this actual middle exactness without any flatness premise.

Source: derived here. -/
theorem matrixTensorPresentationRow_exact (A : Matrix (Fin n) (Fin m) R) :
    (matrixTensorPresentationRow M A).Exact := by
  apply ModuleCat.shortComplex_exact
  have h : Function.Exact (matrixRelation A) (LinearMap.range (matrixRelation A)).mkQ := by
    rw [LinearMap.exact_iff, Submodule.ker_mkQ]
  exact TensorProduct.lTensor_exact M h (LinearMap.range (matrixRelation A)).mkQ_surjective

/-- **The actual finite tensor coefficient projection is an epimorphism.**
The original map \(1_M\otimes\pi_A\) is surjective and hence epi.

**Context.** The actual coefficient projection is surjective and native
tensoring preserves that surjectivity; the first relation arrow may still fail monicity.

Source: derived here. -/
instance matrixTensorPresentationRow_epi_g (A : Matrix (Fin n) (Fin m) R) :
    Epi (matrixTensorPresentationRow M A).g :=
  (ModuleCat.epi_iff_surjective _).mpr
    (LinearMap.lTensor_surjective M (LinearMap.range (matrixRelation A)).mkQ_surjective)

end MathlibExt.FiniteRelationCoefficient
