/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Homology comparison from preservation of its cokernel

An additive functor maps a cycle to a cycle. If it preserves the actual
cokernel from boundaries in cycles to homology, that cycle map descends to
`F(H(S)) → H(F(S))`. Preservation of the kernel defining cycles is not needed.
The defining projection equation determines the comparison uniquely.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex

open CategoryTheory Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (S : ShortComplex C) (F : C ⥤ D) [F.Additive]

/-- The image of the native cycle inclusion lifts to cycles of the image complex. -/
def homologyCyclesComparison : F.obj S.cycles ⟶ (S.map F).cycles :=
  (S.map F).liftCycles (F.map S.iCycles) (by
    change F.map S.iCycles ≫ F.map S.g = 0
    rw [← Functor.map_comp, S.iCycles_g, Functor.map_zero])

/-- The cycle comparison retains the original mapped cycle inclusion. -/
@[reassoc (attr := simp)]
theorem homologyCyclesComparison_i :
    homologyCyclesComparison S F ≫ (S.map F).iCycles = F.map S.iCycles :=
  (S.map F).liftCycles_i _ _

/-- Mapped boundaries factor through the same cycle comparison. -/
@[reassoc (attr := simp)]
theorem map_toCycles_homologyCyclesComparison :
    F.map S.toCycles ≫ homologyCyclesComparison S F = (S.map F).toCycles := by
  apply (S.map F).cycles_ext
  rw [Category.assoc, homologyCyclesComparison_i, ← Functor.map_comp,
    S.toCycles_i, (S.map F).toCycles_i]
  all_goals rfl

/-- The cycle comparison followed by homology kills the mapped boundary morphism. -/
@[reassoc (attr := simp)]
theorem map_toCycles_homologyCyclesComparison_homologyπ :
    F.map S.toCycles ≫ homologyCyclesComparison S F ≫ (S.map F).homologyπ = 0 := by
  rw [← Category.assoc, map_toCycles_homologyCyclesComparison,
    (S.map F).toCycles_comp_homologyπ]

section Cokernel

variable [PreservesColimit (parallelPair S.toCycles 0) F]

/-- Preservation of the actual homology cokernel makes the mapped projection colimiting. -/
def mappedHomologyIsCokernel :
    IsColimit (CokernelCofork.ofπ (F.map S.homologyπ)
      (by rw [← Functor.map_comp, S.toCycles_comp_homologyπ, Functor.map_zero]) :
        Cofork (F.map S.toCycles) 0) :=
  isColimitCoforkMapOfIsColimit' F S.toCycles_comp_homologyπ S.homologyIsCokernel

/-- The comparison from the image of homology to homology of the image complex. -/
def homologyCokernelComparison : F.obj S.homology ⟶ (S.map F).homology :=
  (mappedHomologyIsCokernel S F).desc
    (CokernelCofork.ofπ
      (homologyCyclesComparison S F ≫ (S.map F).homologyπ)
      (map_toCycles_homologyCyclesComparison_homologyπ S F))

/-- The homology comparison is characterized by its value on the mapped cycle projection. -/
@[reassoc (attr := simp)]
theorem map_homologyπ_homologyCokernelComparison :
    F.map S.homologyπ ≫ homologyCokernelComparison S F =
      homologyCyclesComparison S F ≫ (S.map F).homologyπ :=
  (mappedHomologyIsCokernel S F).fac _ WalkingParallelPair.one

/-- The mapped homology projection is epimorphic under its local preservation hypothesis. -/
theorem map_homologyπ_epi : Epi (F.map S.homologyπ) :=
  Limits.epi_of_isColimit_cofork (mappedHomologyIsCokernel S F)

/-- A morphism with the canonical cycle-projection value is the comparison. -/
theorem homologyCokernelComparison_unique
    (q : F.obj S.homology ⟶ (S.map F).homology)
    (hq : F.map S.homologyπ ≫ q =
      homologyCyclesComparison S F ≫ (S.map F).homologyπ) :
    q = homologyCokernelComparison S F := by
  letI := map_homologyπ_epi S F
  apply (cancel_epi (F.map S.homologyπ)).mp
  rw [map_homologyπ_homologyCokernelComparison]
  exact hq

/-- The projection characteristic is equivalent to equality with the canonical comparison. -/
theorem homologyCokernelComparison_eq_iff
    (q : F.obj S.homology ⟶ (S.map F).homology) :
    q = homologyCokernelComparison S F ↔
      F.map S.homologyπ ≫ q =
        homologyCyclesComparison S F ≫ (S.map F).homologyπ := by
  constructor
  · rintro rfl
    exact map_homologyπ_homologyCokernelComparison S F
  · exact homologyCokernelComparison_unique S F q

/-- The comparison is zero precisely when the mapped cycles vanish in image homology. -/
theorem homologyCokernelComparison_eq_zero_iff :
    homologyCokernelComparison S F = 0 ↔
      homologyCyclesComparison S F ≫ (S.map F).homologyπ = 0 := by
  letI := map_homologyπ_epi S F
  rw [← cancel_epi (F.map S.homologyπ),
    map_homologyπ_homologyCokernelComparison, comp_zero]

/-- An epimorphic cycle comparison makes the homology comparison epimorphic. -/
theorem homologyCokernelComparison_epi_of_cycles
    [Epi (homologyCyclesComparison S F)] : Epi (homologyCokernelComparison S F) :=
  epi_of_epi_fac (map_homologyπ_homologyCokernelComparison S F)

/-- Surjectivity of the comparison is controlled by the actual cycles-to-homology composite. -/
theorem homologyCokernelComparison_epi_iff :
    Epi (homologyCokernelComparison S F) ↔
      Epi (homologyCyclesComparison S F ≫ (S.map F).homologyπ) := by
  constructor
  · intro h
    letI := h
    letI := map_homologyπ_epi S F
    rw [← map_homologyπ_homologyCokernelComparison]
    infer_instance
  · intro h
    letI := h
    exact epi_of_epi_fac (map_homologyπ_homologyCokernelComparison S F)

end Cokernel

section ComplexNaturality

variable {S} {T : ShortComplex C} (φ : S ⟶ T)

/-- The cycle comparison is natural for an arbitrary morphism of short complexes. -/
@[reassoc]
theorem homologyCyclesComparison_naturality :
    F.map (cyclesMap φ) ≫ homologyCyclesComparison T F =
      homologyCyclesComparison S F ≫ cyclesMap (F.mapShortComplex.map φ) := by
  apply (T.map F).cycles_ext
  simp only [Category.assoc, cyclesMap_i, homologyCyclesComparison_i_assoc,
    homologyCyclesComparison_i]
  rw [← Functor.map_comp, cyclesMap_i, Functor.map_comp]
  all_goals rfl

variable [PreservesColimit (parallelPair S.toCycles 0) F]
  [PreservesColimit (parallelPair T.toCycles 0) F]

/-- The locally defined homology comparisons commute with maps of short complexes. -/
@[reassoc]
theorem homologyCokernelComparison_naturality :
    F.map (homologyMap φ) ≫ homologyCokernelComparison T F =
      homologyCokernelComparison S F ≫ homologyMap (F.mapShortComplex.map φ) := by
  letI := map_homologyπ_epi S F
  apply (cancel_epi (F.map S.homologyπ)).mp
  calc
    _ = F.map (cyclesMap φ) ≫
        (homologyCyclesComparison T F ≫ (T.map F).homologyπ) := by
      rw [← Category.assoc, ← Functor.map_comp, homologyπ_naturality,
        Functor.map_comp, Category.assoc, map_homologyπ_homologyCokernelComparison]
    _ = homologyCyclesComparison S F ≫
        cyclesMap (F.mapShortComplex.map φ) ≫ (T.map F).homologyπ := by
      rw [← Category.assoc, homologyCyclesComparison_naturality, Category.assoc]
    _ = homologyCyclesComparison S F ≫
        (S.map F).homologyπ ≫ homologyMap (F.mapShortComplex.map φ) := by
      rw [← homologyπ_naturality]
    _ = _ := by
      rw [← Category.assoc, ← map_homologyπ_homologyCokernelComparison, Category.assoc]

end ComplexNaturality

end CategoryTheory.ShortComplex
