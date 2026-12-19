/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.Models.HomotopyEquivCoefficientSquares

/-!
# Testing coefficient homology maps on an actual homotopy model

A supplied homotopy equivalence identifies image homology under an arbitrary
additive coefficient functor. Its native forward and inverse model maps detect
zero, monomorphism, epimorphism and invertibility of an original image-homology
map. The tests use that actual model map, rather than a proposed outcome Iso.

A chain null-homotopy after the original model projection gives the zero test
without assuming the resulting homology vanishes. All shapes and index types
are allowed, and only the homology objects needed for the three image complexes
are supplied. Coefficients need not preserve original homology or be exact.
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
  {X K L : HomologicalComplex C c} (e : HomotopyEquiv K L) (i : ι)
  [((F.mapHomologicalComplex c).obj X).HasHomology i]
  [((F.mapHomologicalComplex c).obj K).HasHomology i]
  [((F.mapHomologicalComplex c).obj L).HasHomology i]

/-- The image homology of a map into the original model is zero precisely when
its composition with the actual forward homotopy-model map is zero in image
homology. The cancellation Iso is the native Iso of `F.mapHomotopyEquiv e`,
so no original-homology preservation or supplied reader-Iso premise is used. -/
theorem homologyMap_into_zero_iff (f : X ⟶ K) :
    homologyMap ((F.mapHomologicalComplex c).map f) i = 0 ↔
      homologyMap ((F.mapHomologicalComplex c).map (f ≫ e.hom)) i = 0 := by
  let E := (F.mapHomotopyEquiv e).toHomologyIso i
  rw [(F.mapHomologicalComplex c).map_comp, homologyMap_comp]
  change homologyMap ((F.mapHomologicalComplex c).map f) i = 0 ↔
    homologyMap ((F.mapHomologicalComplex c).map f) i ≫ E.hom = 0
  constructor
  · intro h
    rw [h, Limits.zero_comp]
  · intro h
    apply (cancel_mono E.hom).1
    simpa only [Limits.zero_comp] using h

/-- A supplied null-homotopy of the original map followed by the actual model
projection forces the original coefficient homology map to vanish. Additivity
maps that chain homotopy, and the native model Iso cancels its projection;
the desired homology-zero conclusion is earned rather than supplied. -/
theorem homologyMap_into_zero_of_nullHomotopy (f : X ⟶ K)
    (h : Homotopy (f ≫ e.hom) 0) :
    homologyMap ((F.mapHomologicalComplex c).map f) i = 0 := by
  apply (homologyMap_into_zero_iff F e i f).2
  have hh := (F.mapHomotopy h).homologyMap_eq i
  simpa only [Functor.map_zero, homologyMap_zero] using hh

/-- Monomorphism of an original coefficient homology map is detected after
the actual model projection. The projection is invertible in image homology
because its original chain map belongs to the supplied homotopy equivalence;
no coefficient exactness or mapped projectivity is required. -/
theorem homologyMap_into_mono_iff (f : X ⟶ K) :
    Mono (homologyMap ((F.mapHomologicalComplex c).map f) i) ↔
      Mono (homologyMap ((F.mapHomologicalComplex c).map (f ≫ e.hom)) i) := by
  let E := (F.mapHomotopyEquiv e).toHomologyIso i
  rw [(F.mapHomologicalComplex c).map_comp, homologyMap_comp]
  change Mono (homologyMap ((F.mapHomologicalComplex c).map f) i) ↔
    Mono (homologyMap ((F.mapHomologicalComplex c).map f) i ≫ E.hom)
  constructor
  · intro h
    letI := h
    infer_instance
  · intro h
    letI := h
    have hh : Mono ((homologyMap ((F.mapHomologicalComplex c).map f) i ≫ E.hom) ≫ E.inv) :=
      by infer_instance
    simpa only [assoc, Iso.hom_inv_id, comp_id] using hh

/-- Epimorphism is detected by the same actual model projection on coefficient
homology. This uses cancellation of the native model Iso, without reflecting
epimorphisms through the coefficient functor or assuming its right exactness. -/
theorem homologyMap_into_epi_iff (f : X ⟶ K) :
    Epi (homologyMap ((F.mapHomologicalComplex c).map f) i) ↔
      Epi (homologyMap ((F.mapHomologicalComplex c).map (f ≫ e.hom)) i) := by
  let E := (F.mapHomotopyEquiv e).toHomologyIso i
  rw [(F.mapHomologicalComplex c).map_comp, homologyMap_comp]
  change Epi (homologyMap ((F.mapHomologicalComplex c).map f) i) ↔
    Epi (homologyMap ((F.mapHomologicalComplex c).map f) i ≫ E.hom)
  constructor
  · intro h
    letI := h
    infer_instance
  · intro h
    letI := h
    have hh : Epi ((homologyMap ((F.mapHomologicalComplex c).map f) i ≫ E.hom) ≫ E.inv) :=
      by infer_instance
    simpa only [assoc, Iso.hom_inv_id, comp_id] using hh

/-- Invertibility of a coefficient homology map is tested after the actual
homotopy-model projection. The model comparison is native and already earned;
the statement supplies neither an ExpectedIso nor a Flat/exactness premise. -/
theorem homologyMap_into_isIso_iff (f : X ⟶ K) :
    IsIso (homologyMap ((F.mapHomologicalComplex c).map f) i) ↔
      IsIso (homologyMap ((F.mapHomologicalComplex c).map (f ≫ e.hom)) i) := by
  let E := (F.mapHomotopyEquiv e).toHomologyIso i
  rw [(F.mapHomologicalComplex c).map_comp, homologyMap_comp]
  change IsIso (homologyMap ((F.mapHomologicalComplex c).map f) i) ↔
    IsIso (homologyMap ((F.mapHomologicalComplex c).map f) i ≫ E.hom)
  constructor
  · intro h
    letI := h
    infer_instance
  · intro h
    letI := h
    have hh : IsIso ((homologyMap ((F.mapHomologicalComplex c).map f) i ≫ E.hom) ≫ E.inv) :=
      by infer_instance
    simpa only [assoc, Iso.hom_inv_id, comp_id] using hh

end HomologicalComplex.NativeHomotopyModels
