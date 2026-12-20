/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredRangeSourceRefinementFunctoriality
public import Mathlib.CategoryTheory.Category.Preorder

/-!
# Increasing diagrams of native source-refinement exact rows

Two increasing source filtrations inside an increasing target filtration
give a diagram of the existing relative quotient rows and a diagram of their
native range-cokernel counterparts. Identity original squares give the
transition maps. The constructed row charts are a natural isomorphism, and
every object is the original short exact source-refinement sequence.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uR uM uI

namespace LinearMap

variable {R : Type uR} [Ring R]
  {M N : Type uM} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
  (f : M →ₗ[R] N) {I : Type uI} [Preorder I]
  (F₀ F₁ : I → Submodule R M) (G : I → Submodule R N)
  (m₀ : Monotone F₀) (m₁ : Monotone F₁) (mG : Monotone G)
  (hF : ∀ i, F₀ i ≤ F₁ i) (h₁ : ∀ i, F₁ i ≤ (G i).comap f)

/-- The existing quotient source-refinement rows form the original increasing diagram. -/
def filteredRangeSourceRefinementRowDiagram : I ⥤ ShortComplex (ModuleCat.{uM} R) where
  obj i := f.filteredRangeSourceRefinementRow (F₀ i) (F₁ i) (G i) (hF i) (h₁ i)
  map {i j} a := f.filteredRangeSourceRefinementRowMap f
    (F₀ i) (F₁ i) (G i) (F₀ j) (F₁ j) (G j) (hF i) (h₁ i) (hF j) (h₁ j)
    LinearMap.id LinearMap.id (by rw [LinearMap.comp_id, LinearMap.id_comp])
    (m₀ a.le) (m₁ a.le) (mG a.le)
  map_id i := f.filteredRangeSourceRefinementRowMap_id (F₀ i) (F₁ i) (G i) (hF i) (h₁ i)
  map_comp {i j k} a b := by
    have he := f.filteredRangeSourceRefinementRowMap_comp
      (F₀ i) (F₁ i) (G i) (hF i) (h₁ i)
      f f (F₀ j) (F₁ j) (G j) (F₀ k) (F₁ k) (G k)
      (hF j) (h₁ j) (hF k) (h₁ k)
      LinearMap.id LinearMap.id (by rw [LinearMap.comp_id, LinearMap.id_comp])
      (m₀ a.le) (m₁ a.le) (mG a.le)
      LinearMap.id LinearMap.id (by rw [LinearMap.comp_id, LinearMap.id_comp])
      (m₀ b.le) (m₁ b.le) (mG b.le)
    exact he

/-- The original native source-refinement rows form the corresponding increasing diagram. -/
def filteredRangeSourceRefinementNativeRowDiagram : I ⥤ ShortComplex (ModuleCat.{uM} R) where
  obj i := f.filteredRangeSourceRefinementNativeRow (F₀ i) (F₁ i) (G i) (hF i) (h₁ i)
  map {i j} a := f.filteredRangeSourceRefinementNativeRowMap f
    (F₀ i) (F₁ i) (G i) (F₀ j) (F₁ j) (G j) (hF i) (h₁ i) (hF j) (h₁ j)
    LinearMap.id LinearMap.id (by rw [LinearMap.comp_id, LinearMap.id_comp])
    (m₀ a.le) (m₁ a.le) (mG a.le)
  map_id i := f.filteredRangeSourceRefinementNativeRowMap_id
    (F₀ i) (F₁ i) (G i) (hF i) (h₁ i)
  map_comp {i j k} a b := by
    have he := f.filteredRangeSourceRefinementNativeRowMap_comp
      (F₀ i) (F₁ i) (G i) (hF i) (h₁ i)
      f f (F₀ j) (F₁ j) (G j) (F₀ k) (F₁ k) (G k)
      (hF j) (h₁ j) (hF k) (h₁ k)
      LinearMap.id LinearMap.id (by rw [LinearMap.comp_id, LinearMap.id_comp])
      (m₀ a.le) (m₁ a.le) (mG a.le)
      LinearMap.id LinearMap.id (by rw [LinearMap.comp_id, LinearMap.id_comp])
      (m₀ b.le) (m₁ b.le) (mG b.le)
    exact he

/-- The original row charts form a natural isomorphism of the two increasing diagrams. -/
def filteredRangeSourceRefinementRowDiagramIso :
    f.filteredRangeSourceRefinementRowDiagram F₀ F₁ G m₀ m₁ mG hF h₁ ≅
      f.filteredRangeSourceRefinementNativeRowDiagram F₀ F₁ G m₀ m₁ mG hF h₁ :=
  NatIso.ofComponents
    (fun i => f.filteredRangeSourceRefinementNativeRowIso (F₀ i) (F₁ i) (G i) (hF i) (h₁ i))
    (by
      intro i j a
      simp only [filteredRangeSourceRefinementRowDiagram,
        filteredRangeSourceRefinementNativeRowDiagram,
        filteredRangeSourceRefinementNativeRowMap, Category.assoc, Iso.hom_inv_id_assoc])

/-- Every object of the original quotient-row diagram is short exact. -/
theorem filteredRangeSourceRefinementRowDiagram_shortExact (i : I) :
    ((f.filteredRangeSourceRefinementRowDiagram F₀ F₁ G m₀ m₁ mG hF h₁).obj i).ShortExact :=
  f.filteredRangeSourceRefinementRow_shortExact (F₀ i) (F₁ i) (G i) (hF i) (h₁ i)

/-- Every object of the actual native range-cokernel diagram is short exact. -/
theorem filteredRangeSourceRefinementNativeRowDiagram_shortExact (i : I) :
    ((f.filteredRangeSourceRefinementNativeRowDiagram F₀ F₁ G m₀ m₁ mG hF h₁).obj i).
      ShortExact :=
  f.filteredRangeSourceRefinementNativeRow_shortExact (F₀ i) (F₁ i) (G i) (hF i) (h₁ i)

end LinearMap
