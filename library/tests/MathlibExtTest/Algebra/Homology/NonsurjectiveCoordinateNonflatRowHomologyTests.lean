/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.RowFamilyQuasiIsoIndexRetractCoverage
public import MathlibExtTest.CategoryTheory.FunctorCategory.CoordinateIndexNonflatCoefficientTests

/-!
# Nonzero nonflat row homology at a genuinely missed index object

The original coordinate module family carries zero-differential rows.
Multiplication by two acts as the same natural row map at each index.
Extension to ZMod2 kills that entire row map, while native cycles and
homology retain the nonzero tensor-unit point at false. The singleton
index misses false but its actual retract coverage still detects the
zero mapped homology family, demonstrating meaningful nonflat loss.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

namespace MathlibExtTest.IndexCoordinateNonflatRowHomology

open MathlibExtTest.IndexCoordinateRetractCoverage
open MathlibExtTest.IndexCoordinateNonflatCoefficient

/-- **The original row family retains the two distinct actual module carriers.**
For the induced index J and V:J→ModuleCatℤ, each row has V(j) in
all three positions and both original differentials zero. Every original
index module map acts on all three positions, so this is an actual
short-complex-valued family without an expected homology model.

Source: derived here.
-/
def originalRows : J ⥤ ShortComplex (ModuleCat.{0} ℤ) where
  obj j := ShortComplex.mk (0 : V.obj j ⟶ V.obj j) (0 : V.obj j ⟶ V.obj j)
    (by simp)
  map f :=
    { τ₁ := V.map f
      τ₂ := V.map f
      τ₃ := V.map f }
  map_id j := by
    apply ShortComplex.hom_ext <;> exact V.map_id j
  map_comp f g := by
    apply ShortComplex.hom_ext <;> exact V.map_comp f g

/-- **The original scalar-two natural map acts on all three actual row positions.**
For originalRows and originalTwo, naturality at each index arrow follows
from the original module-family transformation. The zero differentials
give both native short-complex squares, with no altered row endpoints.

Source: derived here.
-/
def originalRowTwo : originalRows ⟶ originalRows where
  app j :=
    { τ₁ := originalTwo.app j
      τ₂ := originalTwo.app j
      τ₃ := originalTwo.app j }
  naturality f := by
    apply ShortComplex.hom_ext <;> exact originalTwo.naturality f

/-- **The actual coefficient-mapped row family keeps the same nonsurjective original index.**
Map each original row through E=extendScalars(ℤ→ZMod2). Its middle
objects are the actual tensor modules W(j), and its two differentials
are the images of the original zeros.

Source: derived here.
-/
abbrev mappedRows := originalRows ⋙ E.mapShortComplex

/-- **The nonflat coefficient kills the actual original scalar-two row transformation.**
Every component in all three positions is E(originalTwo_j)=0 by the
concrete characteristic-two calculation. Thus native short-complex and
natural-transformation extensionality give the zero mapped row map.

Source: derived here.
-/
theorem mapped_originalRowTwo_zero :
    whiskerRight originalRowTwo E.mapShortComplex = 0 := by
  apply NatTrans.ext
  funext j
  apply ShortComplex.hom_ext <;> exact mapped_originalTwo_component_zero j

/-- **Native covered evaluations detect the actual zero mapped row-homology family.**
For mappedRows, the original singleton L still has actual coordinate
retract coverage. The selected scalar-two row homology map is zero,
so the same structural coverage detects zero of the full mapped natural
homology map, including the original object false missed by L.obj.

Source: derived here.
-/
theorem mapped_rowHomology_zero :
    whiskerRight (whiskerRight originalRowTwo E.mapShortComplex)
      (ShortComplex.homologyFunctor (ModuleCat.{0} (ZMod 2))) = 0 := by
  apply (ShortComplex.rowFamilyHomology_zero_iff_index_retract_covered
    L actual_retract_cover (whiskerRight originalRowTwo E.mapShortComplex)).mpr
  intro k
  have hk := congrArg (fun a => a.app (L.obj k)) mapped_originalRowTwo_zero
  change ShortComplex.homologyMap
    ((whiskerRight originalRowTwo E.mapShortComplex).app (L.obj k)) = 0
  rw [hk, ShortComplex.homologyMap_zero]

/-- **The original missed-object mapped row has zero first differential.**
At false, map the actual zero first differential of originalRows
through E. This earns the native homology projection's invertibility.

Source: derived here.
-/
theorem missed_mapped_row_f_zero : (mappedRows.obj (false : J)).f = 0 := by
  change E.map (0 : V.obj (false : J) ⟶ V.obj (false : J)) = 0
  exact E.map_zero _ _

/-- **The original missed-object mapped row has zero second differential.**
At false, E maps the same actual zero second differential to zero,
which supplies the native liftCycles condition for the tensor-unit point.

Source: derived here.
-/
theorem missed_mapped_row_g_zero : (mappedRows.obj (false : J)).g = 0 := by
  change E.map (0 : V.obj (false : J) ⟶ V.obj (false : J)) = 0
  exact E.map_zero _ _

/-- **The actual tensor-unit point gives a native cycle at the original missed index.**
The module arrow x↦x•missedUnitPoint from ZMod2 to W(false) is
lifted through the native cycle inclusion of mappedRows(false), using
its earned zero second differential. No cycle chart is assumed.

Source: derived here.
-/
def missedTensorCycle : ModuleCat.of (ZMod 2) (ZMod 2) ⟶
    (mappedRows.obj (false : J)).cycles :=
  (mappedRows.obj (false : J)).liftCycles
    (ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) _ missedUnitPoint))
    (by rw [missed_mapped_row_g_zero, Limits.comp_zero])

/-- **The actual missed-object tensor cycle defines its native homology point.**
Compose missedTensorCycle with the original native homology projection
of the mapped zero row. Its value has not been identified with a model
quotient or assumed nonzero homology object.

Source: derived here.
-/
def missedTensorHomologyPoint : ModuleCat.of (ZMod 2) (ZMod 2) ⟶
    (mappedRows.obj (false : J)).homology :=
  missedTensorCycle ≫ (mappedRows.obj (false : J)).homologyπ

/-- **The original missed-object mapped row has a genuine nonzero native homology point.**
The earned zero first differential makes native homologyπ invertible.
If missedTensorHomologyPoint were zero, its cycle would be zero, and
native liftCycles_i would force the span arrow to vanish. Its value at
one is the already-proved nonzero tensor-unit point, a contradiction.

Source: derived here.
-/
theorem missedTensorHomologyPoint_ne_zero : missedTensorHomologyPoint ≠ 0 := by
  intro h
  letI := (mappedRows.obj (false : J)).isIso_homologyπ missed_mapped_row_f_zero
  have hc : missedTensorCycle = 0 := by
    apply (cancel_mono (mappedRows.obj (false : J)).homologyπ).mp
    simpa only [missedTensorHomologyPoint, Limits.zero_comp] using h
  have hs : ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) _ missedUnitPoint) = 0 := by
    rw [← (mappedRows.obj (false : J)).liftCycles_i
      (ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) _ missedUnitPoint))
      (by rw [missed_mapped_row_g_zero, Limits.comp_zero])]
    change missedTensorCycle ≫ (mappedRows.obj (false : J)).iCycles = 0
    rw [hc, Limits.zero_comp]
  have hv := congrArg (fun f => f (1 : ZMod 2)) hs
  apply missedUnitPoint_ne_zero
  change (1 : ZMod 2) • missedUnitPoint = 0 at hv
  simpa only [one_smul] using hv

/-- **The actual scalar-two mapped row map kills the nonzero missed-object homology point.**
At false, the original nonzero point maps to zero under the native
homology map of E(originalRowTwo_false). This retains a concrete
nonflat homology loss control together with nonsurjective index coverage.

Source: derived here.
-/
theorem missedTensorHomologyPoint_mapped_zero :
    missedTensorHomologyPoint ≫ ShortComplex.homologyMap
      ((whiskerRight originalRowTwo E.mapShortComplex).app (false : J)) = 0 := by
  have hf := congrArg (fun a => a.app (false : J)) mapped_originalRowTwo_zero
  rw [hf, ShortComplex.homologyMap_zero, Limits.comp_zero]

end MathlibExtTest.IndexCoordinateNonflatRowHomology
