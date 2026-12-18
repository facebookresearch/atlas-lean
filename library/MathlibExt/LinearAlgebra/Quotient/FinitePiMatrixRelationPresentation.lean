/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Quotient.PiRelationQuotientChart
public import MathlibExt.LinearAlgebra.Quotient.FiniteMatrixRelationTensorPresentation

/-!
# Actual finite indexed matrix relation presentations

The original finite family of rectangular matrices gives a finite relation image and native finite presentation of its actual quotient, including zero-rank and empty-index cases.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uI

namespace MathlibExt.PiRelationCoefficient

open FiniteRelationCoefficient

variable {R : Type uR} [CommRing R] {I : Type uI} [Finite I]
variable {n m : I → ℕ}

/-- **The original finite indexed matrix relation image is finitely generated.**

Let R be commutative, I finite, n_i,m_i∈ℕ and A_i an n_i-by-m_i matrix over R. Put
a_i=matrixRelation A_i:R^{m_i}→_R R^{n_i} and a_Π=LinearMap.piMap a. Zero dimensions and an empty
index type are allowed.

range a_Π is finitely generated, since its actual domain Π_i R^{m_i} is finite over R.

Source: derived here.
-/
theorem finitePiMatrixRelation_range_fg
    (A : ∀ i, Matrix (Fin (n i)) (Fin (m i)) R) :
    (LinearMap.range (LinearMap.piMap (fun i => matrixRelation (A i)))).FG := by
  have h : (⊤ : Submodule R (∀ i, Fin (m i) → R)).FG := Module.Finite.fg_top
  simpa only [Submodule.map_top] using h.map (LinearMap.piMap (fun i => matrixRelation (A i)))

/-- **The original finite indexed matrix quotient is genuinely finitely presented.**

Let R be commutative, I finite, n_i,m_i∈ℕ and A_i an n_i-by-m_i matrix over R. Put
a_i=matrixRelation A_i:R^{m_i}→_R R^{n_i} and a_Π=LinearMap.piMap a. Zero dimensions and an empty
index type are allowed.

(Π_i R^{n_i})/range a_Π is finitely presented over R. The native finite-presentation theorem
consumes the actual surjective quotient map and its earned finite kernel.

No Noetherian-ring hypothesis or coefficient flatness is used.

Source: derived here.
-/
theorem finitePiMatrixRelation_finitePresentation
    (A : ∀ i, Matrix (Fin (n i)) (Fin (m i)) R) :
    Module.FinitePresentation R
      ((∀ i, Fin (n i) → R) ⧸ LinearMap.range (LinearMap.piMap (fun i => matrixRelation (A i)))) := by
  let K := LinearMap.range (LinearMap.piMap (fun i => matrixRelation (A i)))
  apply Module.finitePresentation_of_surjective K.mkQ K.mkQ_surjective
  simpa only [K, Submodule.ker_mkQ] using finitePiMatrixRelation_range_fg A

end MathlibExt.PiRelationCoefficient
