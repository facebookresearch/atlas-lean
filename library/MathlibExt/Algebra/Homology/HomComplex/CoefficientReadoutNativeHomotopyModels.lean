/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientReadoutAdditiveQuotientTransport

/-!
# Actual homotopy-model transport of coefficient kernel quotients

An actual native homotopy equivalence supplies two original maps and their two
homotopies. The additive quotient functor laws turn these actual data into left
and right inverse equations. The native homology isomorphism of the mapped
homotopy equivalence reads the inverse operation, without an exact coefficient
or a supplied output/model isomorphism.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (Φ Ψ : C ⥤ D) [Φ.Additive] [Ψ.Additive] (τ : Φ ⟶ Ψ)
  (P : C) {K L : CochainComplex C ℤ} (h : _root_.HomotopyEquiv K L) (n : ℤ)

/-- **The actual backward homotopy-model quotient map is a left inverse.**
Fix abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, native
$\tau:\Phi\to\Psi$, arbitrary original $P$, integer complexes $K,L$,
and actual native $h:K\simeq_h L$ with its specified $h_{\mathrm{hom}}$,
$h_{\mathrm{inv}}$ and original homotopies. For $n\in\mathbb Z$, the
backward native kernel-quotient map after the forward map is the identity.
The actual composition and $h_{\mathrm{hom}};h_{\mathrm{inv}}\simeq\mathrm{id}_K$
prove the result without exactness or projectivity.

Source: derived here. -/
lemma coefficientReadout_native_model_quotient_left_inverse :
    Function.LeftInverse
      (coefficientReadout_additive_source_complex_quotient Φ Ψ τ (𝟙 P) h.inv n)
      (coefficientReadout_additive_source_complex_quotient Φ Ψ τ (𝟙 P) h.hom n) := by
  intro z
  have hc := DFunLike.congr_fun
    (coefficientReadout_additive_quotient_comp Φ Ψ τ (𝟙 P) (𝟙 P) h.hom h.inv n) z
  calc
    coefficientReadout_additive_source_complex_quotient Φ Ψ τ (𝟙 P) h.inv n
        (coefficientReadout_additive_source_complex_quotient Φ Ψ τ (𝟙 P) h.hom n z) =
        coefficientReadout_additive_source_complex_quotient Φ Ψ τ (𝟙 P) (h.hom ≫ h.inv) n z := by
      simpa only [AddMonoidHom.comp_apply, Category.id_comp] using hc
    _ = coefficientReadout_additive_source_complex_quotient Φ Ψ τ (𝟙 P) (𝟙 K) n z :=
      DFunLike.congr_fun
        (coefficientReadout_additive_quotient_homotopy Φ Ψ τ (𝟙 P) h.homotopyHomInvId n) z
    _ = z := DFunLike.congr_fun (coefficientReadout_additive_quotient_id Φ Ψ τ P K n) z

/-- **The actual backward homotopy-model quotient map is a right inverse.**
For abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, native $\tau$,
arbitrary original $P$, integer complexes $K,L$, actual native $h:K\simeq_h L$
and $n\in\mathbb Z$, the forward quotient map after the backward map is
the identity on the native $L$-readout kernel quotient. The original homotopy
$h_{\mathrm{inv}};h_{\mathrm{hom}}\simeq\mathrm{id}_L$ gives the second inverse.

Source: derived here. -/
lemma coefficientReadout_native_model_quotient_right_inverse :
    Function.RightInverse
      (coefficientReadout_additive_source_complex_quotient Φ Ψ τ (𝟙 P) h.inv n)
      (coefficientReadout_additive_source_complex_quotient Φ Ψ τ (𝟙 P) h.hom n) :=
  coefficientReadout_native_model_quotient_left_inverse Φ Ψ τ P h.symm n

/-- **The actual homotopy-model quotient operation is bijective.**
Fix abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, native $\tau$,
arbitrary original $P$, integer complexes $K,L$, actual native $h:K\simeq_h L$
and $n\in\mathbb Z$. The specified original kernel-quotient map for
$h_{\mathrm{hom}}$ is bijective by the preceding two actual inverse equations.
This is a property of the original map, without a second group-isomorphism factory
or a projectivity/exactness premise.

Source: derived here. -/
lemma coefficientReadout_native_model_quotient_bijective :
    Function.Bijective
      (coefficientReadout_additive_source_complex_quotient Φ Ψ τ (𝟙 P) h.hom n) :=
  ⟨(coefficientReadout_native_model_quotient_left_inverse Φ Ψ τ P h n).injective,
    (coefficientReadout_native_model_quotient_right_inverse Φ Ψ τ P h n).surjective⟩

/-- **The actual inverse quotient operation reads the native mapped homology inverse.**
For abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, native $\tau$,
arbitrary original $P$, integer complexes $K,L$, actual native $h:K\simeq_h L$,
$n\in\mathbb Z$ and original $x\in H^n\operatorname{Hom}(P[0],L)$,
the native $K$ kernel lift after the actual inverse quotient map equals
$r_{P,L}(x);H^n(\Psi h)^{-1}$.
Here the inverse is the existing native homology isomorphism of
$\Psi.\operatorname{mapHomotopyEquiv}(h)$, whose inverse is the actual mapped
$h_{\mathrm{inv}}$. No mapped-model isomorphism is assumed.

Source: derived here. -/
lemma coefficientReadout_native_model_inverse_readout
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) L n) :
    QuotientAddGroup.kerLift (coefficientHomologyReadout Φ Ψ τ P K n)
        (coefficientReadout_additive_source_complex_quotient Φ Ψ τ (𝟙 P) h.inv n
          (QuotientAddGroup.mk x)) =
      coefficientHomologyReadout Φ Ψ τ P L n x ≫
        ((Ψ.mapHomotopyEquiv h).toHomologyIso n).inv := by
  change QuotientAddGroup.kerLift (coefficientHomologyReadout Φ Ψ τ P K n)
    (coefficientReadout_additive_source_complex_quotient Φ Ψ τ (𝟙 P) h.inv n
      (QuotientAddGroup.mk x)) = _ ≫
    HomologicalComplex.homologyMap ((Ψ.mapHomologicalComplex (.up ℤ)).map h.inv) n
  rw [coefficientReadout_additive_quotient_readout_mk, Φ.map_id, Category.id_comp]

end CochainComplex.HomComplex
