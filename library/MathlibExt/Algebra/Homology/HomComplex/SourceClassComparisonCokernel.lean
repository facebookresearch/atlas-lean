/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplex.SourceClassComparisonKernel
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Actual quotients of an original all-integer class comparison

The original class split charts identify the actual full comparison range
with the product of the smaller and kernel-block class comparison ranges.
Native quotient maps and the first isomorphism theorem give the actual
product of the two original class cokernels.

The coefficient ring is the original opposite ring. Every class, source
retract, integer degree and original comparison map is retained.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Limits.WeightedKernel

namespace CochainComplex.HomComplex

universe uC vC uA uB

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  (K P L K' P' : CochainComplex C ℤ) (n : ℤ)
  {u : (HomotopyCategory.quotient C (.up ℤ)).obj K ⟶
    (HomotopyCategory.quotient C (.up ℤ)).obj K'}
  {v : (HomotopyCategory.quotient C (.up ℤ)).obj P ⟶
    (HomotopyCategory.quotient C (.up ℤ)).obj P'}
  (h : RetractArrow u v)
  {A : Type uA} [Ring A] {B : Type uB} [Ring B]
  (ρ : A →+* Subring.centralizer ({retractEndProjector h.left} :
    Set (End ((HomotopyCategory.quotient C (.up ℤ)).obj P))))
  (σ : B →+* Subring.centralizer ({retractEndProjector h.right} :
    Set (End ((HomotopyCategory.quotient C (.up ℤ)).obj P'))))
  (χ : A →+* B)
  (hv : ∀ a : A, (ρ a).val.asHom ≫ v = v ≫ (σ (χ a)).val.asHom)

/-- **The original class split chart sends the actual full range to the two block ranges.**
The forward inclusion is the existing comparison square. The reverse inclusion
uses the original inverse source class chart on the two actual block preimages.

Let \(C\) be preadditive with independent object and morphism universes, and let
\(K,P,K',P',L\) be original integer cochain complexes. Fix \(n \in \mathbb Z\) and the native
homotopy quotient \(Q\). Let \(r:QK \hookrightarrow QP\), \(r':QK' \hookrightarrow QP'\),
\(h=(u,v):r \to r'\), rings \(A,B\), and \( \rho, \sigma, \chi\) satisfy \(v \rho(a)= \sigma(
\chi(a))v\) in the actual projector centralizers.

Write \(H_P^n= \operatorname{CohomologyClass}(P,L,n)\), and similarly for \(K,P',K'\). The
original additive charts \( \theta_T:H_T^n \cong \operatorname{Hom}(QT,Q(L[n]))\) define the
actual class restrictions \(R_n,R'_n\), extensions \(E_n,E'_n\), parts \(N_n=1-E_nR_n\), and
split charts \( \delta_n=(R_n,N_n)\). Put \(D_n= \ker R_n\); let \(V_n:H_{P'}^n \to H_P^n\),
\(U_n:H_{K'}^n \to H_K^n\) be the original source comparisons and \( \kappa_n=V_n|_{D'_n}\).
All displayed maps use the original \(A^{ \mathrm{op}}\)-action, with right coefficients
restricted through \( \sigma \chi\).

For the original retract maps \(r=(i,e)\), \(r'=(i',e')\), put \(p=i \circ e\), \(p'=i' \circ
e'\). The maps are \( \rho:A \to \operatorname{Cent}(p)\), \( \sigma:B \to
\operatorname{Cent}(p')\), and \( \chi:A \to B\). The actual restriction and extension are
\(R_n \xi= \theta_K^{-1}( \theta_P \xi \circ i)\) and \(E_na= \theta_P^{-1}( \theta_Ka \circ
e)\); primes give the corresponding original right-hand maps.

The exact range equality is \( \delta_n( \operatorname{im}V_n)= \operatorname{im}U_n \times
\operatorname{im} \kappa_n \subseteq H_K^n \times D_n\).

Source: derived here.
-/
theorem classComparison_range_split :
    letI := smallerClassCoefficients K P L n h.left ρ
    letI := largerClassCoefficients K P L n h.left ρ
    letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
    letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
    (largerClassComparison K P K' P' L n h ρ σ χ hv).range.map
        (sourceClassSplitEquiv K P L n h.left ρ).toLinearMap =
      (smallerClassComparison K P K' P' L n h ρ σ χ hv).range.prod
        (classKernelComparison K P L n K' P' h ρ σ χ hv).range := by
  letI := smallerClassCoefficients K P L n h.left ρ
  letI := largerClassCoefficients K P L n h.left ρ
  letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
  letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
  let V := largerClassComparison K P K' P' L n h ρ σ χ hv
  let U := smallerClassComparison K P K' P' L n h ρ σ χ hv
  let κ := classKernelComparison K P L n K' P' h ρ σ χ hv
  let D := sourceClassSplitEquiv K' P' L n h.right (σ.comp χ)
  apply Submodule.ext
  intro x
  constructor
  · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
    rw [sourceClassSplitEquiv_comparison (K := K) (P := P) (L := L)
      (n := n) (K' := K') (P' := P') (h := h) (ρ' := ρ)
      (σ := σ) (χ := χ) (hv := hv)]
    exact ⟨⟨(D z).1, rfl⟩, ⟨(D z).2, rfl⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨k, hk⟩⟩
    refine ⟨V (D.symm (a, k)), ⟨D.symm (a, k), rfl⟩, ?_⟩
    have e := sourceClassSplitEquiv_comparison (K := K) (P := P) (L := L)
      (n := n) (K' := K') (P' := P') (h := h) (ρ' := ρ)
      (σ := σ) (χ := χ) (hv := hv) (D.symm (a, k))
    rw [LinearEquiv.apply_symm_apply] at e
    rw [ha, hk] at e
    exact e

/-- **The actual original class cokernel is the product of its two block cokernels.**
Descend the original class split chart through the actual full comparison
range. The two original quotient maps are surjective; their native first
isomorphism theorem gives the actual block quotient product.

Let \(C\) be preadditive with independent object and morphism universes, and let
\(K,P,K',P',L\) be original integer cochain complexes. Fix \(n \in \mathbb Z\) and the native
homotopy quotient \(Q\). Let \(r:QK \hookrightarrow QP\), \(r':QK' \hookrightarrow QP'\),
\(h=(u,v):r \to r'\), rings \(A,B\), and \( \rho, \sigma, \chi\) satisfy \(v \rho(a)= \sigma(
\chi(a))v\) in the actual projector centralizers.

Write \(H_P^n= \operatorname{CohomologyClass}(P,L,n)\), and similarly for \(K,P',K'\). The
original additive charts \( \theta_T:H_T^n \cong \operatorname{Hom}(QT,Q(L[n]))\) define the
actual class restrictions \(R_n,R'_n\), extensions \(E_n,E'_n\), parts \(N_n=1-E_nR_n\), and
split charts \( \delta_n=(R_n,N_n)\). Put \(D_n= \ker R_n\); let \(V_n:H_{P'}^n \to H_P^n\),
\(U_n:H_{K'}^n \to H_K^n\) be the original source comparisons and \( \kappa_n=V_n|_{D'_n}\).
All displayed maps use the original \(A^{ \mathrm{op}}\)-action, with right coefficients
restricted through \( \sigma \chi\).

For the original retract maps \(r=(i,e)\), \(r'=(i',e')\), put \(p=i \circ e\), \(p'=i' \circ
e'\). The maps are \( \rho:A \to \operatorname{Cent}(p)\), \( \sigma:B \to
\operatorname{Cent}(p')\), and \( \chi:A \to B\). The actual restriction and extension are
\(R_n \xi= \theta_K^{-1}( \theta_P \xi \circ i)\) and \(E_na= \theta_P^{-1}( \theta_Ka \circ
e)\); primes give the corresponding original right-hand maps.

The constructed equivalence is \( \mathcal C_n:H_P^n/ \operatorname{im}V_n \cong_{A^{
\mathrm{op}}}(H_K^n/ \operatorname{im}U_n) \times(D_n/ \operatorname{im} \kappa_n)\).

Source: derived here.
-/
def classComparisonCokernelEquiv :
    letI := smallerClassCoefficients K P L n h.left ρ
    letI := largerClassCoefficients K P L n h.left ρ
    letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
    letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
    (CohomologyClass P L n ⧸
        (largerClassComparison K P K' P' L n h ρ σ χ hv).range) ≃ₗ[Aᵐᵒᵖ]
      ((CohomologyClass K L n ⧸
          (smallerClassComparison K P K' P' L n h ρ σ χ hv).range) ×
        ((restrictClassCoefficients K P L n h.left ρ).ker ⧸
          (classKernelComparison K P L n K' P' h ρ σ χ hv).range)) := by
  letI := smallerClassCoefficients K P L n h.left ρ
  letI := largerClassCoefficients K P L n h.left ρ
  letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
  letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
  let V := largerClassComparison K P K' P' L n h ρ σ χ hv
  let U := smallerClassComparison K P K' P' L n h ρ σ χ hv
  let κ := classKernelComparison K P L n K' P' h ρ σ χ hv
  let q := U.range.mkQ.prodMap κ.range.mkQ
  have hs : Function.Surjective q := by
    intro x
    obtain ⟨a, ha⟩ := U.range.mkQ_surjective x.1
    obtain ⟨k, hk⟩ := κ.range.mkQ_surjective x.2
    exact ⟨(a, k), Prod.ext ha hk⟩
  have he : U.range.prod κ.range = q.ker := by
    dsimp only [q]
    rw [LinearMap.ker_prodMap, Submodule.ker_mkQ, Submodule.ker_mkQ]
  exact (Submodule.Quotient.equiv V.range (U.range.prod κ.range)
      (sourceClassSplitEquiv K P L n h.left ρ)
      (classComparison_range_split K P L K' P' n h ρ σ χ hv)).trans
    ((Submodule.quotEquivOfEq he).trans (q.quotKerEquivOfSurjective hs))

/-- **The actual class quotient chart retains both original representatives.**
For an original larger class, the two quotient coordinates are the classes
of its original smaller restriction and its complementary source kernel part.

Let \(C\) be preadditive with independent object and morphism universes, and let
\(K,P,K',P',L\) be original integer cochain complexes. Fix \(n \in \mathbb Z\) and the native
homotopy quotient \(Q\). Let \(r:QK \hookrightarrow QP\), \(r':QK' \hookrightarrow QP'\),
\(h=(u,v):r \to r'\), rings \(A,B\), and \( \rho, \sigma, \chi\) satisfy \(v \rho(a)= \sigma(
\chi(a))v\) in the actual projector centralizers.

Write \(H_P^n= \operatorname{CohomologyClass}(P,L,n)\), and similarly for \(K,P',K'\). The
original additive charts \( \theta_T:H_T^n \cong \operatorname{Hom}(QT,Q(L[n]))\) define the
actual class restrictions \(R_n,R'_n\), extensions \(E_n,E'_n\), parts \(N_n=1-E_nR_n\), and
split charts \( \delta_n=(R_n,N_n)\). Put \(D_n= \ker R_n\); let \(V_n:H_{P'}^n \to H_P^n\),
\(U_n:H_{K'}^n \to H_K^n\) be the original source comparisons and \( \kappa_n=V_n|_{D'_n}\).
All displayed maps use the original \(A^{ \mathrm{op}}\)-action, with right coefficients
restricted through \( \sigma \chi\).

For the original retract maps \(r=(i,e)\), \(r'=(i',e')\), put \(p=i \circ e\), \(p'=i' \circ
e'\). The maps are \( \rho:A \to \operatorname{Cent}(p)\), \( \sigma:B \to
\operatorname{Cent}(p')\), and \( \chi:A \to B\). The actual restriction and extension are
\(R_n \xi= \theta_K^{-1}( \theta_P \xi \circ i)\) and \(E_na= \theta_P^{-1}( \theta_Ka \circ
e)\); primes give the corresponding original right-hand maps.

For \( \xi \in H_P^n\), the exact quotient reader is \( \mathcal C_n[ \xi]=([R_n \xi],[N_n
\xi])\), with classes in \(H_K^n/ \operatorname{im}U_n\) and \(D_n/ \operatorname{im}
\kappa_n\).

Source: derived here.
-/
theorem classComparisonCokernelEquiv_mk :
    letI := smallerClassCoefficients K P L n h.left ρ
    letI := largerClassCoefficients K P L n h.left ρ
    letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
    letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
    ∀ x : CohomologyClass P L n,
      classComparisonCokernelEquiv K P L K' P' n h ρ σ χ hv (Submodule.Quotient.mk x) =
        (Submodule.Quotient.mk (restrictClassCoefficients K P L n h.left ρ x),
          Submodule.Quotient.mk (classKernelPart K P L n h.left ρ x)) := by
  letI := smallerClassCoefficients K P L n h.left ρ
  letI := largerClassCoefficients K P L n h.left ρ
  letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
  letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
  intro x
  rfl

end CochainComplex.HomComplex
