/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Preadditive.SourceRetractBlockFaithfulness

/-!
# Actual kernel coordinates of an original source comparison

For an original retract arrow, write \(V=v^*\) for the larger Hom comparison,
\(U=u^*\) for the smaller comparison and \(K\) for the actual restriction
kernel comparison. The original source split charts commute with these maps.

Restricting those actual charts gives
\(\ker V\cong\ker U\times\ker K\), with the original opposite coefficient
module structures. The inverse recombines the two original kernel elements
through the same source split chart, preserving both original kernel representatives.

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

/-- **The actual full comparison kernel has smaller and kernel-block coordinates.**
For \(x\in\ker V\), take its original smaller restriction and complementary
source kernel part. The existing comparison square proves that these lie
in \(\ker U\) and \(\ker K\), with the original opposite coefficient action.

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

The resulting map is \( \Phi_Z: \ker V_Z \to_{A^{ \mathrm{op}}} \ker U_Z \times \ker
\kappa_Z\), \(x \mapsto(R'_Z \underline x,N'_Z \underline x)\).

Source: derived here.
-/
def sourceComparisonKernelCoordinates :
    letI := largerSourceCoefficients h.left Z ρ
    letI := smallerSourceCoefficients h.left Z ρ
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    (largerSourceComparison h ρ σ χ hv Z).ker →ₗ[Aᵐᵒᵖ]
      ((smallerSourceComparison h ρ σ χ hv Z).ker ×
        (sourceKernelComparison Z h ρ σ χ hv).ker) := by
  letI := largerSourceCoefficients h.left Z ρ
  letI := smallerSourceCoefficients h.left Z ρ
  letI := largerSourceCoefficients h.right Z (σ.comp χ)
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  let V := largerSourceComparison h ρ σ χ hv Z
  let U := smallerSourceComparison h ρ σ χ hv Z
  let K := sourceKernelComparison Z h ρ σ χ hv
  let small := ((restrictSourceCoefficients h.right Z (σ.comp χ)).comp V.ker.subtype).
    codRestrict U.ker (fun x => by
      change U (restrictSourceCoefficients h.right Z (σ.comp χ) x.val) = 0
      have e := sourceHomSplitEquiv_comparison (Z := Z) (h := h)
        (ρ' := ρ) (σ := σ) (χ := χ) (hv := hv) x.val
      rw [LinearMap.mem_ker.mp x.property, map_zero] at e
      exact congrArg Prod.fst e.symm)
  let block := ((sourceKernelPart h.right Z (σ.comp χ)).comp V.ker.subtype).
    codRestrict K.ker (fun x => by
      change K (sourceKernelPart h.right Z (σ.comp χ) x.val) = 0
      have e := sourceHomSplitEquiv_comparison (Z := Z) (h := h)
        (ρ' := ρ) (σ := σ) (χ := χ) (hv := hv) x.val
      rw [LinearMap.mem_ker.mp x.property, map_zero] at e
      exact congrArg Prod.snd e.symm)
  exact small.prod block

/-- **The original kernel coordinates retain both exact underlying values.**
The first coordinate is the original smaller restriction; the second is
its actual complementary kernel component.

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

For \(x \in \ker V_Z\), its underlying coordinates satisfy \( \underline{( \Phi_Zx)_1}=R'_Z
\underline x\) and \( \underline{( \Phi_Zx)_2}=N'_Z \underline x\). The second equality is in
\(D'_Z\).

Source: derived here.
-/
theorem sourceComparisonKernelCoordinates_values :
    letI := largerSourceCoefficients h.left Z ρ
    letI := smallerSourceCoefficients h.left Z ρ
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    ∀ x : (largerSourceComparison h ρ σ χ hv Z).ker,
      (sourceComparisonKernelCoordinates h ρ σ χ hv Z x).1.val =
          restrictSourceCoefficients h.right Z (σ.comp χ) x.val ∧
        (sourceComparisonKernelCoordinates h ρ σ χ hv Z x).2.val =
          sourceKernelPart h.right Z (σ.comp χ) x.val := by
  letI := largerSourceCoefficients h.left Z ρ
  letI := smallerSourceCoefficients h.left Z ρ
  letI := largerSourceCoefficients h.right Z (σ.comp χ)
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  intro x
  exact ⟨rfl, rfl⟩

/-- **The original inverse recombines the two actual comparison kernels.**
For \(a\in\ker U\) and \(k\in\ker K\), apply the original inverse source
split chart to \((a,k)\). Its full comparison is zero by the existing
block comparison square and injectivity of the original target split chart.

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

The resulting map is \( \Psi_Z: \ker U_Z \times \ker \kappa_Z \to_{A^{ \mathrm{op}}} \ker
V_Z\), with \( \underline{ \Psi_Z(a,k)}=( \delta'_Z)^{-1}( \underline a, \underline k)\).

Source: derived here.
-/
def sourceComparisonKernelRecombine :
    letI := largerSourceCoefficients h.left Z ρ
    letI := smallerSourceCoefficients h.left Z ρ
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    ((smallerSourceComparison h ρ σ χ hv Z).ker ×
      (sourceKernelComparison Z h ρ σ χ hv).ker) →ₗ[Aᵐᵒᵖ]
        (largerSourceComparison h ρ σ χ hv Z).ker := by
  letI := largerSourceCoefficients h.left Z ρ
  letI := smallerSourceCoefficients h.left Z ρ
  letI := largerSourceCoefficients h.right Z (σ.comp χ)
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  let V := largerSourceComparison h ρ σ χ hv Z
  let U := smallerSourceComparison h ρ σ χ hv Z
  let K := sourceKernelComparison Z h ρ σ χ hv
  let D := sourceHomSplitEquiv h.right Z (σ.comp χ)
  let i := U.ker.subtype.prodMap K.ker.subtype
  exact (D.symm.toLinearMap.comp i).codRestrict V.ker (fun x => by
    change V (D.symm (x.1.val, x.2.val)) = 0
    apply (sourceHomSplitEquiv h.left Z ρ).injective
    rw [map_zero]
    have e := sourceHomSplitEquiv_comparison (Z := Z) (h := h)
      (ρ' := ρ) (σ := σ) (χ := χ) (hv := hv) (D.symm (x.1.val, x.2.val))
    rw [LinearEquiv.apply_symm_apply] at e
    rw [LinearMap.mem_ker.mp x.1.property, LinearMap.mem_ker.mp x.2.property] at e
    exact e)

/-- **The original inverse retains its literal larger Hom representative.**
It is the inverse source split chart of the original two kernel values.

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

For \((a,k) \in \ker U_Z \times \ker \kappa_Z\), the underlying original morphism is exactly
\( \underline{ \Psi_Z(a,k)}=( \delta'_Z)^{-1}( \underline a, \underline k) \in H'_Z\).

Source: derived here.
-/
theorem sourceComparisonKernelRecombine_value :
    letI := largerSourceCoefficients h.left Z ρ
    letI := smallerSourceCoefficients h.left Z ρ
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    ∀ x : (smallerSourceComparison h ρ σ χ hv Z).ker ×
        (sourceKernelComparison Z h ρ σ χ hv).ker,
      (sourceComparisonKernelRecombine h ρ σ χ hv Z x).val =
        (sourceHomSplitEquiv h.right Z (σ.comp χ)).symm (x.1.val, x.2.val) := by
  letI := largerSourceCoefficients h.left Z ρ
  letI := smallerSourceCoefficients h.left Z ρ
  letI := largerSourceCoefficients h.right Z (σ.comp χ)
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  intro x
  rfl

/-- **The full comparison kernel is the actual product of its two block kernels.**
The preceding original coordinate and recombination maps are inverse by
both roundtrips of the original source split chart. Their native linear
equivalence retains the same opposite coefficient ring and original maps.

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

The constructed equivalence is \( \Phi_Z: \ker V_Z \cong_{A^{ \mathrm{op}}} \ker U_Z \times
\ker \kappa_Z\), with forward coordinates \((R'_Z,N'_Z)\) and inverse \( \Psi_Z\).

Source: derived here.
-/
def sourceComparisonKernelEquiv :
    letI := largerSourceCoefficients h.left Z ρ
    letI := smallerSourceCoefficients h.left Z ρ
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    (largerSourceComparison h ρ σ χ hv Z).ker ≃ₗ[Aᵐᵒᵖ]
      ((smallerSourceComparison h ρ σ χ hv Z).ker ×
        (sourceKernelComparison Z h ρ σ χ hv).ker) := by
  letI := largerSourceCoefficients h.left Z ρ
  letI := smallerSourceCoefficients h.left Z ρ
  letI := largerSourceCoefficients h.right Z (σ.comp χ)
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  let f := sourceComparisonKernelCoordinates h ρ σ χ hv Z
  let g := sourceComparisonKernelRecombine h ρ σ χ hv Z
  let D := sourceHomSplitEquiv h.right Z (σ.comp χ)
  exact LinearEquiv.ofLinearMap f g
    (by
      apply LinearMap.ext
      intro x
      apply Prod.ext
      · apply Subtype.ext
        change (D (D.symm (x.1.val, x.2.val))).1 = x.1.val
        exact congrArg Prod.fst (D.apply_symm_apply (x.1.val, x.2.val))
      · apply Subtype.ext
        change (D (D.symm (x.1.val, x.2.val))).2 = x.2.val
        exact congrArg Prod.snd (D.apply_symm_apply (x.1.val, x.2.val)))
    (by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      apply D.injective
      change D (D.symm ((D x.val).1, (D x.val).2)) = D x.val
      exact D.apply_symm_apply (D x.val))

end CategoryTheory.Limits.WeightedKernel
