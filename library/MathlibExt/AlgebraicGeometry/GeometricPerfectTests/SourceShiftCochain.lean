/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.ModuleShift

/-! # Translating the source degrees of cochains without a scalar factor -/

@[expose] public noncomputable section

open CategoryTheory MathlibExt.CategoryTheory.DGModelContracts CochainComplex.HomComplex

namespace MathlibExt.CategoryTheory.DGModuleShifts

universe u
variable {k : Type u} [CommRing k] {K L : Cochains k}

/-- Source translation with coordinates given by the same linear map at the translated index.
The scalar removes the constant sign of `Cochain.leftShift` in a fixed degree. -/
def sourceReindex (d s p : ℤ) (h : d + s = p) : Cochain K L d ≃ Cochain (K⟦s⟧) L p :=
  (Cochain.leftShiftAddEquiv K L d s p h).toEquiv.trans
    (MulAction.toPerm ((s * p + s * (s - 1) / 2).negOnePow))

/-- The translated cochain agrees degreewise with the original cochain. -/
theorem sourceReindex_v {d s p : ℤ} (h : d + s = p) (a : Cochain K L d)
    (i j : ℤ) (hij : i + p = j) :
    (sourceReindex d s p h a).v i j hij = a.v (i + s) j (by omega) := by
  change ((s * p + s * (s - 1) / 2).negOnePow • a.leftShift s p h).v i j hij = _
  rw [Cochain.units_smul_v, Cochain.leftShift_v _ s p h i j hij (i + s) (by omega),
    smul_smul, Int.units_mul_self, one_smul]
  simp [CochainComplex.shiftFunctorObjXIso]

/-- Source translation commutes with the cochain differential after translating its degree. -/
theorem delta_sourceReindex {d s p : ℤ} (h : d + s = p) (a : Cochain K L d) :
    δ p (p + 1) (sourceReindex d s p h a) =
      sourceReindex (d + 1) s (p + 1) (by omega) (δ d (d + 1) a) := by
  change δ p (p + 1) ((s * p + s * (s - 1) / 2).negOnePow • a.leftShift s p h) = _
  rw [δ_units_smul, Cochain.δ_leftShift _ s p (p + 1) h (d + 1) (by omega), smul_smul]
  change _ = (s * (p + 1) + s * (s - 1) / 2).negOnePow •
    (δ d (d + 1) a).leftShift s (p + 1) (by omega)
  rw [← Int.negOnePow_add]
  congr 2
  ring

end MathlibExt.CategoryTheory.DGModuleShifts
