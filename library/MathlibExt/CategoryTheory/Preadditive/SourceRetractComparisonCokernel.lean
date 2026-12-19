/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Preadditive.SourceRetractComparisonKernel
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Actual quotient coordinates of an original source comparison

The original source split charts identify the range of the full comparison
\(V\) with the product of the actual ranges of \(U\) and \(K\).
The native quotient equivalence and first isomorphism theorem therefore give
\(\operatorname{coker}V\cong\operatorname{coker}U\times\operatorname{coker}K\).

All quotients are native module quotients by actual comparison ranges.
The coefficient ring is the original opposite ring, without commutativity.
The construction uses the two actual quotient maps and the native
surjective first isomorphism theorem.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.WeightedKernel

universe uC vC uA uB

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {X Y X' Y' : C} {u : X ⟶ X'} {v : Y ⟶ Y'} (h : RetractArrow u v)
  {A : Type uA} [Ring A] {B : Type uB} [Ring B]
  (ρ : A →+* Subring.centralizer ({retractEndProjector h.left} : Set (End Y)))
  (σ : B →+* Subring.centralizer ({retractEndProjector h.right} : Set (End Y')))
  (χ : A →+* B)
  (hv : ∀ a : A, (ρ a).val.asHom ≫ v = v ≫ (σ (χ a)).val.asHom)
  (Z : C)

/-- **The original target split chart maps the full range onto the two block ranges.**
For the actual maps \(V,U,K\), the original target split chart sends
\(\operatorname{im}V\) exactly onto
\(\operatorname{im}U\times\operatorname{im}K\). The reverse inclusion uses
the original inverse source split chart and the actual comparison square.

Let \(C\) be preadditive with independent object and morphism universes. Fix native retracts
\(r=(i,e):X \hookrightarrow Y\), \(r'=(i',e'):X' \hookrightarrow Y'\) and their original
retract arrow \(h=(u,v)\). Let \(A,B\) be rings, \( \rho:A \to \operatorname{Cent}(i \circ
e)\), \( \sigma:B \to \operatorname{Cent}(i' \circ e')\), and \( \chi:A \to B\), with \(v
\rho(a)= \sigma( \chi(a))v\).

For a target \(T\), write \(H_T= \operatorname{Hom}(Y,T)\), \(M_T= \operatorname{Hom}(X,T)\),
\(R_T(f)=f \circ i\), \(E_T(a)=a \circ e\), \(D_T= \ker R_T\), and \(N_T(f)=f-E_T(R_Tf)\);
primes denote the same data for \(r'\). Let \(V_T=v^*:H'_T \to H_T\), \(U_T=u^*:M'_T \to
M_T\), \( \kappa_T=V_T|_{D'_T}:D'_T \to D_T\), and \( \delta_T(f)=(R_Tf,N_Tf)\). These are the
original \(A^{ \mathrm{op}}\)-linear maps; right coefficients are restricted through \( \sigma
\chi\).

The exact range equality is \( \delta_Z( \operatorname{im}V_Z)= \operatorname{im}U_Z \times
\operatorname{im} \kappa_Z \subseteq M_Z \times D_Z\).

Source: derived here.
-/
theorem sourceComparison_range_split :
    letI := largerSourceCoefficients h.left Z ρ
    letI := smallerSourceCoefficients h.left Z ρ
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    (largerSourceComparison h ρ σ χ hv Z).range.map
        (sourceHomSplitEquiv h.left Z ρ).toLinearMap =
      (smallerSourceComparison h ρ σ χ hv Z).range.prod
        (sourceKernelComparison Z h ρ σ χ hv).range := by
  letI := largerSourceCoefficients h.left Z ρ
  letI := smallerSourceCoefficients h.left Z ρ
  letI := largerSourceCoefficients h.right Z (σ.comp χ)
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  let V := largerSourceComparison h ρ σ χ hv Z
  let U := smallerSourceComparison h ρ σ χ hv Z
  let K := sourceKernelComparison Z h ρ σ χ hv
  let D := sourceHomSplitEquiv h.right Z (σ.comp χ)
  apply Submodule.ext
  intro x
  constructor
  · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
    rw [sourceHomSplitEquiv_comparison (Z := Z) (h := h)
      (ρ' := ρ) (σ := σ) (χ := χ) (hv := hv)]
    exact ⟨⟨(D z).1, rfl⟩, ⟨(D z).2, rfl⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨k, hk⟩⟩
    refine ⟨V (D.symm (a, k)), ⟨D.symm (a, k), rfl⟩, ?_⟩
    have e := sourceHomSplitEquiv_comparison (Z := Z) (h := h)
      (ρ' := ρ) (σ := σ) (χ := χ) (hv := hv) (D.symm (a, k))
    rw [LinearEquiv.apply_symm_apply] at e
    rw [ha, hk] at e
    exact e

/-- **The actual full comparison cokernel has original smaller and kernel-block quotients.**
First descend the original target split chart through the actual full
comparison range. Then use the product of the actual smaller and kernel
quotient maps and the native surjective first isomorphism theorem.
All maps and inverse classes retain the original opposite coefficient ring.

Let \(C\) be preadditive with independent object and morphism universes. Fix native retracts
\(r=(i,e):X \hookrightarrow Y\), \(r'=(i',e'):X' \hookrightarrow Y'\) and their original
retract arrow \(h=(u,v)\). Let \(A,B\) be rings, \( \rho:A \to \operatorname{Cent}(i \circ
e)\), \( \sigma:B \to \operatorname{Cent}(i' \circ e')\), and \( \chi:A \to B\), with \(v
\rho(a)= \sigma( \chi(a))v\).

For a target \(T\), write \(H_T= \operatorname{Hom}(Y,T)\), \(M_T= \operatorname{Hom}(X,T)\),
\(R_T(f)=f \circ i\), \(E_T(a)=a \circ e\), \(D_T= \ker R_T\), and \(N_T(f)=f-E_T(R_Tf)\);
primes denote the same data for \(r'\). Let \(V_T=v^*:H'_T \to H_T\), \(U_T=u^*:M'_T \to
M_T\), \( \kappa_T=V_T|_{D'_T}:D'_T \to D_T\), and \( \delta_T(f)=(R_Tf,N_Tf)\). These are the
original \(A^{ \mathrm{op}}\)-linear maps; right coefficients are restricted through \( \sigma
\chi\).

The constructed quotient equivalence is \( \mathcal C_Z:H_Z/ \operatorname{im}V_Z \cong_{A^{
\mathrm{op}}}(M_Z/ \operatorname{im}U_Z) \times(D_Z/ \operatorname{im} \kappa_Z)\).

Source: derived here.
-/
def sourceComparisonCokernelEquiv :
    letI := largerSourceCoefficients h.left Z ρ
    letI := smallerSourceCoefficients h.left Z ρ
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    ((Y ⟶ Z) ⧸ (largerSourceComparison h ρ σ χ hv Z).range) ≃ₗ[Aᵐᵒᵖ]
      (((X ⟶ Z) ⧸ (smallerSourceComparison h ρ σ χ hv Z).range) ×
        ((restrictSourceCoefficients h.left Z ρ).ker ⧸
          (sourceKernelComparison Z h ρ σ χ hv).range)) := by
  letI := largerSourceCoefficients h.left Z ρ
  letI := smallerSourceCoefficients h.left Z ρ
  letI := largerSourceCoefficients h.right Z (σ.comp χ)
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  let V := largerSourceComparison h ρ σ χ hv Z
  let U := smallerSourceComparison h ρ σ χ hv Z
  let K := sourceKernelComparison Z h ρ σ χ hv
  let q := U.range.mkQ.prodMap K.range.mkQ
  have hs : Function.Surjective q := by
    intro x
    obtain ⟨a, ha⟩ := U.range.mkQ_surjective x.1
    obtain ⟨k, hk⟩ := K.range.mkQ_surjective x.2
    exact ⟨(a, k), Prod.ext ha hk⟩
  have he : U.range.prod K.range = q.ker := by
    dsimp only [q]
    rw [LinearMap.ker_prodMap, Submodule.ker_mkQ, Submodule.ker_mkQ]
  exact (Submodule.Quotient.equiv V.range (U.range.prod K.range)
      (sourceHomSplitEquiv h.left Z ρ) (sourceComparison_range_split h ρ σ χ hv Z)).trans
    ((Submodule.quotEquivOfEq he).trans (q.quotKerEquivOfSurjective hs))

/-- **The actual cokernel chart reads the original two quotient representatives.**
For original \(f:Y\to Z\), its full comparison cokernel class maps to the
class of its smaller restriction and the class of its actual kernel part.

Let \(C\) be preadditive with independent object and morphism universes. Fix native retracts
\(r=(i,e):X \hookrightarrow Y\), \(r'=(i',e'):X' \hookrightarrow Y'\) and their original
retract arrow \(h=(u,v)\). Let \(A,B\) be rings, \( \rho:A \to \operatorname{Cent}(i \circ
e)\), \( \sigma:B \to \operatorname{Cent}(i' \circ e')\), and \( \chi:A \to B\), with \(v
\rho(a)= \sigma( \chi(a))v\).

For a target \(T\), write \(H_T= \operatorname{Hom}(Y,T)\), \(M_T= \operatorname{Hom}(X,T)\),
\(R_T(f)=f \circ i\), \(E_T(a)=a \circ e\), \(D_T= \ker R_T\), and \(N_T(f)=f-E_T(R_Tf)\);
primes denote the same data for \(r'\). Let \(V_T=v^*:H'_T \to H_T\), \(U_T=u^*:M'_T \to
M_T\), \( \kappa_T=V_T|_{D'_T}:D'_T \to D_T\), and \( \delta_T(f)=(R_Tf,N_Tf)\). These are the
original \(A^{ \mathrm{op}}\)-linear maps; right coefficients are restricted through \( \sigma
\chi\).

For \(f \in H_Z\), the exact quotient reader is \( \mathcal C_Z[f]=([R_Zf],[N_Zf])\), with the
two classes in \(M_Z/ \operatorname{im}U_Z\) and \(D_Z/ \operatorname{im} \kappa_Z\).

Source: derived here.
-/
theorem sourceComparisonCokernelEquiv_mk :
    letI := largerSourceCoefficients h.left Z ρ
    letI := smallerSourceCoefficients h.left Z ρ
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    ∀ f : Y ⟶ Z,
      sourceComparisonCokernelEquiv h ρ σ χ hv Z (Submodule.Quotient.mk f) =
        (Submodule.Quotient.mk (restrictSourceCoefficients h.left Z ρ f),
          Submodule.Quotient.mk (sourceKernelPart h.left Z ρ f)) := by
  letI := largerSourceCoefficients h.left Z ρ
  letI := smallerSourceCoefficients h.left Z ρ
  letI := largerSourceCoefficients h.right Z (σ.comp χ)
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  intro f
  rfl

end CategoryTheory.Limits.WeightedKernel
