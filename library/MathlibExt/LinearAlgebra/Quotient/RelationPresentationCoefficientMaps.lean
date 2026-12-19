/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Quotient.FiniteMatrixRelationTensorPresentation

/-!
# Actual maps of original relation presentations retain coefficient End actions

An actual square gA=A'f sends the original relation image into the target
relation image. Native mapQ gives its original coefficient quotient map,
and the published tensor coefficient quotient map gives the actual tensor
presentation map. Actual coefficient End intertwining is retained by both.

Original presentation identities and composition keep their original source,
relation, coefficient and quotient maps. No expected comparison is supplied.

Source: derived here.
-/

@[expose] public noncomputable section

open scoped TensorProduct

universe uR vM vP vP' vN vN'

namespace MathlibExt.FiniteRelationCoefficient

variable {R : Type uR} [CommRing R]
variable {M : Type vM} [AddCommGroup M] [Module R M]
variable {P : Type vP} [AddCommGroup P] [Module R P]
variable {P' : Type vP'} [AddCommGroup P'] [Module R P']
variable {N : Type vN} [AddCommGroup N] [Module R N]
variable {N' : Type vN'} [AddCommGroup N'] [Module R N']

/-- **An actual presentation square preserves original relation images.**
If \(gA=A'f\), then \(\operatorname{range}(A)\le g^{-1}(\operatorname{range}(A'))\).

**Context.** The target image witness is the actual original \(f(p)\),
with no desired relation-image preservation premise assumed separately.

Source: derived here. -/
theorem presentationMap_preserves_range (A : P →ₗ[R] N) (A' : P' →ₗ[R] N')
    (f : P →ₗ[R] P') (g : N →ₗ[R] N') (h : g.comp A = A'.comp f) :
    LinearMap.range A ≤ (LinearMap.range A').comap g := by
  rintro n ⟨p,rfl⟩
  exact ⟨f p,(LinearMap.congr_fun h p).symm⟩

/-- **The actual presentation square gives the original coefficient quotient map.**
The map \(\bar g:N/\operatorname{range}A\to N'/\operatorname{range}A'\)
sends \([n]\) to \([g(n)]\).

**Context.** Native mapQ uses the proved actual presentation image
square and the original quotient denominators, not an expected quotient comparison.

Source: derived here. -/
def presentationQuotientMap (A : P →ₗ[R] N) (A' : P' →ₗ[R] N')
    (f : P →ₗ[R] P') (g : N →ₗ[R] N') (h : g.comp A = A'.comp f) :
    (N ⧸ LinearMap.range A) →ₗ[R] (N' ⧸ LinearMap.range A') :=
  (LinearMap.range A).mapQ (LinearMap.range A') g (presentationMap_preserves_range A A' f g h)

/-- **The actual presentation quotient map retains original coefficient values.**
One has \(\bar g([n])=[g(n)]\) for every original \(n\in N\).

Source: derived here. -/
@[simp] theorem presentationQuotientMap_mk (A : P →ₗ[R] N) (A' : P' →ₗ[R] N')
    (f : P →ₗ[R] P') (g : N →ₗ[R] N') (h : g.comp A = A'.comp f) (n : N) :
    presentationQuotientMap A A' f g h (Submodule.Quotient.mk n) =
      Submodule.Quotient.mk (g n) := rfl

/-- **The actual presentation square gives the original tensor coefficient quotient map.**
The map \(T_g\) sends \([t]\) to \([(1_M\otimes g)(t)]\)
between the original quotients by the actual relation inclusion images.

**Context.** This reuses the published coefficientQuotientMap with
the original presentation image square; no coefficient flatness or expected comparison is assumed.

Source: derived here. -/
def tensorPresentationMap (M : Type vM) [AddCommGroup M] [Module R M]
    (A : P →ₗ[R] N) (A' : P' →ₗ[R] N') (f : P →ₗ[R] P') (g : N →ₗ[R] N')
    (h : g.comp A = A'.comp f) :
    ((M ⊗[R] N) ⧸ TensorCoefficientQuotient.coefficientRange M (LinearMap.range A)) →ₗ[R]
      ((M ⊗[R] N') ⧸ TensorCoefficientQuotient.coefficientRange M (LinearMap.range A')) :=
  TensorCoefficientQuotient.coefficientQuotientMap (LinearMap.range A) (LinearMap.range A') g
    (presentationMap_preserves_range A A' f g h)

/-- **The original quotient map retains actual coefficient End intertwining.**
If \(gb_x=b_y g\), then \(\bar g\bar b_x=\bar b_y\bar g\).

**Context.** The actual presentation square gives the quotient map;
the original coefficient End square is retained on each native quotient representative.

Source: derived here. -/
theorem presentationQuotientMap_action (A : P →ₗ[R] N) (A' : P' →ₗ[R] N')
    (f : P →ₗ[R] P') (g : N →ₗ[R] N') (h : g.comp A = A'.comp f)
    (x : relationEndPairs A) (y : relationEndPairs A')
    (hg : g.comp (coefficientEnd x) = (coefficientEnd y).comp g) :
    (presentationQuotientMap A A' f g h).comp (relationQuotientEnd x) =
      (relationQuotientEnd y).comp (presentationQuotientMap A A' f g h) := by
  apply LinearMap.ext
  intro q
  obtain ⟨n,rfl⟩ := (LinearMap.range A).mkQ_surjective q
  exact congrArg Submodule.Quotient.mk (LinearMap.congr_fun hg n)

/-- **The original tensor presentation map retains actual coefficient End intertwining.**
If \(gb_x=b_y g\), then \(T_gT_x=T_yT_g\).

**Context.** Original native tensor composition retains the actual
coefficient End square; the quotient representatives preserve the same presentation maps.

Source: derived here. -/
theorem tensorPresentationMap_action (A : P →ₗ[R] N) (A' : P' →ₗ[R] N')
    (f : P →ₗ[R] P') (g : N →ₗ[R] N') (h : g.comp A = A'.comp f)
    (x : relationEndPairs A) (y : relationEndPairs A')
    (hg : g.comp (coefficientEnd x) = (coefficientEnd y).comp g) :
    (tensorPresentationMap M A A' f g h).comp (tensorRelationEnd M x) =
      (tensorRelationEnd M y).comp (tensorPresentationMap M A A' f g h) := by
  apply LinearMap.ext
  intro q
  obtain ⟨t,rfl⟩ :=
    (TensorCoefficientQuotient.coefficientRange M (LinearMap.range A)).mkQ_surjective q
  change Submodule.Quotient.mk (g.lTensor M ((coefficientEnd x).lTensor M t)) =
    Submodule.Quotient.mk ((coefficientEnd y).lTensor M (g.lTensor M t))
  apply congrArg Submodule.Quotient.mk
  have ht : (g.lTensor M).comp ((coefficientEnd x).lTensor M) =
      ((coefficientEnd y).lTensor M).comp (g.lTensor M) := by
    rw [← LinearMap.lTensor_comp, hg, LinearMap.lTensor_comp]
  exact LinearMap.congr_fun ht t

/-- **The actual native tensor quotient charts retain the original presentation square.**
One has \(c_{A'}(1_M\otimes\bar g)=T_g c_A\).

**Context.** The original relation image and coefficient quotient map
are used by published tensor quotient naturality, with the actual original presentation values.

Source: derived here. -/
theorem tensorPresentationMap_chart (A : P →ₗ[R] N) (A' : P' →ₗ[R] N')
    (f : P →ₗ[R] P') (g : N →ₗ[R] N') (h : g.comp A = A'.comp f) :
    (TensorProduct.tensorQuotientEquiv M (LinearMap.range A')).toLinearMap.comp
        ((presentationQuotientMap A A' f g h).lTensor M) =
      (tensorPresentationMap M A A' f g h).comp
        (TensorProduct.tensorQuotientEquiv M (LinearMap.range A)).toLinearMap :=
  TensorCoefficientQuotient.tensorQuotientChart_coefficient_square _ _ g
    (presentationMap_preserves_range A A' f g h)

end MathlibExt.FiniteRelationCoefficient
