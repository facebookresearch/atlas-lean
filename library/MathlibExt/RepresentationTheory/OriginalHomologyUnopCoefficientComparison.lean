/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.Opposite

/-!
# Actual coefficient maps commute with native opposite homology charts

The native homology-op naturality square gives the inverse-chart square by
canceling the actual isomorphism. Taking unop retains the correct reversal of
coefficient source and target. These compare the original mapped complexes.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uV vV uI

namespace MathlibExt.OriginalFiniteCyclicCoefficients

open CategoryTheory CategoryTheory.Limits Opposite

variable {V : Type uV} [Category.{vV} V] [HasZeroMorphisms V]
variable {ι : Type uI} {c : ComplexShape ι}

/-- **The native homology-op inverse chart retains the actual coefficient map.**
Fix original complexes \(K,L\), their actual coefficient map \(a:K\to L\), and
degree \(i\), with native homology. Let \(E_K:H(K^{op})\simeq H(K)^{op}\) and
\(E_L:H(L^{op})\simeq H(L)^{op}\) be the native charts. Then
\[E_L^{-1}H(a^{op})=H(a)^{op}E_K^{-1}.\]
The source reversal comes from the actual opposite coefficient map.

Source: derived here.
-/
theorem originalHomologyOp_inverse_coefficient_square
    {K L : HomologicalComplex V c} (a : K ⟶ L) (i : ι)
    [K.HasHomology i] [L.HasHomology i] :
    (L.homologyOp i).inv ≫
        HomologicalComplex.homologyMap ((HomologicalComplex.opFunctor _ _).map a.op) i =
      (HomologicalComplex.homologyMap a i).op ≫ (K.homologyOp i).inv := by
  apply (cancel_mono (K.homologyOp i).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [HomologicalComplex.homologyOp_hom_naturality a i]
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- **The actual unop coefficient map commutes with native unop homology charts.**
Fix original opposite-category complexes \(K,L\), an actual map \(a:K\to L\),
and degree \(i\). Its unop map goes from \(L^{unop}\) to \(K^{unop}\). Write
\(U_K:H(K^{unop})\simeq H(K)^{unop}\) and similarly \(U_L\). Then
\[H(a^{unop})U_K=U_LH(a)^{unop}.\]
This is the original native map, with no assumed unop or coefficient naturality.

Source: derived here.
-/
theorem originalHomologyUnop_coefficient_square
    {K L : HomologicalComplex Vᵒᵖ c} (a : K ⟶ L) (i : ι)
    [K.HasHomology i] [L.HasHomology i] :
    HomologicalComplex.homologyMap
        ((HomologicalComplex.unopFunctor _ _).map a.op) i ≫ (K.homologyUnop i).hom =
      (L.homologyUnop i).hom ≫ (HomologicalComplex.homologyMap a i).unop := by
  have h := HomologicalComplex.homologyOp_hom_naturality
    ((HomologicalComplex.unopFunctor _ _).map a.op) i
  have hu := congrArg Quiver.Hom.unop h
  simpa only [HomologicalComplex.homologyUnop, Iso.unop_hom, CategoryTheory.unop_comp]
    using hu.symm

end MathlibExt.OriginalFiniteCyclicCoefficients
