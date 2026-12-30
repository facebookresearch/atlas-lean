/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Generator.Basic

/-!
# Testing a homology map by boundary lifts

A separating family detects whether a chain map is zero on homology.
It suffices to lift the image of each tested cycle to the predecessor
term in the target complex. For projective objects in an abelian
category, zero on homology also gives these lifts.
-/

public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

namespace HomologicalComplex

universe u v w

variable {C : Type u} [Category.{v} C] {ι : Type w} {c : ComplexShape ι}
variable {P : ObjectProperty C}

/-- If a separating family tests cycles as boundaries after applying the
central component, the induced map on homology is zero. The boundary
lifts may use any fixed incoming index. -/
theorem homologyMap_eq_zero_of_isSeparating_boundary_lifts [HasZeroMorphisms C]
    (hP : P.IsSeparating) {K L : HomologicalComplex C c} (f : K ⟶ L) (i j : ι)
    [K.HasHomology j] [L.HasHomology j]
    (h : ∀ (T : C), P T → ∀ (x : T ⟶ K.cycles j), ∃ (b : T ⟶ L.X i),
      x ≫ K.iCycles j ≫ f.f j = b ≫ L.d i j) :
    homologyMap f j = 0 := by
  let g : K.cycles j ⟶ L.homology j := K.homologyπ j ≫ homologyMap f j
  have hg : g = 0 := by
    apply hP
    intro T hT x
    obtain ⟨b, hb⟩ := h T hT x
    have hcycles : x ≫ cyclesMap f j = b ≫ L.toCycles i j := by
      apply (cancel_mono (L.iCycles j)).mp
      simpa only [Category.assoc, cyclesMap_i, toCycles_i] using hb
    change x ≫ (K.homologyπ j ≫ homologyMap f j) = x ≫ 0
    rw [homologyπ_naturality, ← Category.assoc, hcycles, Category.assoc,
      toCycles_comp_homologyπ]
    simp only [comp_zero]
  apply (cancel_epi (K.homologyπ j)).mp
  simpa only [g, comp_zero] using hg

/-- In an abelian category, the map on homology is zero precisely when the
image of each cycle tested by a separating family of projectives lifts
through the incoming differential. -/
theorem homologyMap_eq_zero_iff_isSeparating_projective_boundary_lifts [Abelian C]
    (hP : P.IsSeparating) (hprojective : ∀ (T : C), P T → Projective T)
    {K L : HomologicalComplex C c} (f : K ⟶ L) (j : ι) :
    homologyMap f j = 0 ↔ ∀ (T : C), P T → ∀ (x : T ⟶ K.cycles j),
      ∃ (b : T ⟶ L.X (c.prev j)), x ≫ K.iCycles j ≫ f.f j = b ≫ L.d (c.prev j) j := by
  refine ⟨?_, homologyMap_eq_zero_of_isSeparating_boundary_lifts hP f (c.prev j) j⟩
  intro hz T hT x
  let _ : Projective T := hprojective T hT
  let i := c.prev j
  let S : ShortComplex C := ShortComplex.mk (L.toCycles i j) (L.homologyπ j)
    (L.toCycles_comp_homologyπ i j)
  have hC : IsColimit (CokernelCofork.ofπ S.g S.zero) :=
    L.homologyIsCokernel (i := i) (j := j) rfl
  have hS : S.Exact := ShortComplex.exact_of_g_is_cokernel S hC
  let z : T ⟶ L.cycles j := x ≫ cyclesMap f j
  have hZ : z ≫ S.g = 0 := by
    change (x ≫ cyclesMap f j) ≫ L.homologyπ j = 0
    rw [Category.assoc, ← homologyπ_naturality, hz]
    simp only [comp_zero]
  let b : T ⟶ L.X i := hS.liftFromProjective z hZ
  have hb : b ≫ L.toCycles i j = z := hS.liftFromProjective_comp z hZ
  refine ⟨b, ?_⟩
  have h := congrArg (fun a : T ⟶ L.cycles j => a ≫ L.iCycles j) hb.symm
  simpa only [z, Category.assoc, cyclesMap_i, toCycles_i] using h

end HomologicalComplex
