/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.Models.WeakHomotopyModelHomologyMapTests
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Quasi-isomorphism tests through actual weak homotopy-model squares

Two supplied original homotopy equivalences identify source and target image
homology after an arbitrary additive coefficient. A supplied original chain
homotopy makes the model square commute in image homology. The original image
map is invertible precisely when the actual model image map is invertible.

The native QuasiIsoAt and QuasiIso definitions then give degreewise and all-degree
tests. Native homotopy-model Isos do all cancellation; no new model, comparison
Iso, coefficient-exactness or preservation of original homology is assumed.
-/

@[expose] public noncomputable section
set_option autoImplicit false

universe uι uC vC uD vD

namespace HomologicalComplex.NativeHomotopyModels

open CategoryTheory CategoryTheory.Category

variable {ι : Type uι} {c : ComplexShape ι}
  {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  (F : C ⥤ D) [F.Additive]
  {K L K' L' : HomologicalComplex C c}
  (e : HomotopyEquiv K L) (e' : HomotopyEquiv K' L')

section Degree

variable (i : ι)
  [((F.mapHomologicalComplex c).obj K).HasHomology i]
  [((F.mapHomologicalComplex c).obj L).HasHomology i]
  [((F.mapHomologicalComplex c).obj K').HasHomology i]
  [((F.mapHomologicalComplex c).obj L').HasHomology i]

/-- A weak original source square detects invertibility of the actual image
homology map on its retained-model map. Both endpoint model Isos are native
images of the supplied homotopy equivalences; the original chain homotopy
earns the square instead of assuming its homology commutation or an ExpectedIso. -/
theorem weak_source_homology_isIso_iff (a : K ⟶ K') (b : L ⟶ L')
    (h : Homotopy (e.hom ≫ b) (a ≫ e'.hom)) :
    IsIso (homologyMap ((F.mapHomologicalComplex c).map a) i) ↔
      IsIso (homologyMap ((F.mapHomologicalComplex c).map b) i) := by
  constructor
  · intro hu
    letI := hu
    rw [weak_source_homology_target_factor F e e' i a b h]
    infer_instance
  · intro hv
    letI := hv
    rw [weak_source_homology_source_factor F e e' i a b h]
    infer_instance

/-- Native degreewise quasi-isomorphism of the original coefficient image is
detected on the actual retained-model image map. The weak square is an original
chain homotopy, and native endpoint homotopy-model Isos supply its cancellation;
no exact or faithful coefficient hypothesis is required. -/
theorem weak_source_quasiIsoAt_iff (a : K ⟶ K') (b : L ⟶ L')
    (h : Homotopy (e.hom ≫ b) (a ≫ e'.hom)) :
    QuasiIsoAt ((F.mapHomologicalComplex c).map a) i ↔
      QuasiIsoAt ((F.mapHomologicalComplex c).map b) i := by
  simp only [quasiIsoAt_iff_isIso_homologyMap]
  exact weak_source_homology_isIso_iff F e e' i a b h

end Degree

section AllDegrees

variable [∀ i, ((F.mapHomologicalComplex c).obj K).HasHomology i]
  [∀ i, ((F.mapHomologicalComplex c).obj L).HasHomology i]
  [∀ i, ((F.mapHomologicalComplex c).obj K').HasHomology i]
  [∀ i, ((F.mapHomologicalComplex c).obj L').HasHomology i]

/-- The same actual original model square detects native quasi-isomorphism
in every degree. The complex shape is arbitrary and no bound is imposed; only
the four coefficient-image homology families are supplied, with no assumption
that the coefficient preserves the original complexes' homology. -/
theorem weak_source_quasiIso_iff (a : K ⟶ K') (b : L ⟶ L')
    (h : Homotopy (e.hom ≫ b) (a ≫ e'.hom)) :
    QuasiIso ((F.mapHomologicalComplex c).map a) ↔
      QuasiIso ((F.mapHomologicalComplex c).map b) := by
  simp only [quasiIso_iff]
  constructor
  · intro ha i
    exact (weak_source_quasiIsoAt_iff F e e' i a b h).1 (ha i)
  · intro hb i
    exact (weak_source_quasiIsoAt_iff F e e' i a b h).2 (hb i)

/-- A strict original model square supplies the native chain homotopy needed
for the all-degree quasi-isomorphism test. This uses the actual source maps and
native mapped model equivalences, rather than asking for a desired homology
square or constructing an additional comparison Iso. -/
theorem strict_source_quasiIso_iff (a : K ⟶ K') (b : L ⟶ L')
    (h : e.hom ≫ b = a ≫ e'.hom) :
    QuasiIso ((F.mapHomologicalComplex c).map a) ↔
      QuasiIso ((F.mapHomologicalComplex c).map b) :=
  weak_source_quasiIso_iff F e e' a b (Homotopy.ofEq h)

end AllDegrees

end HomologicalComplex.NativeHomotopyModels
