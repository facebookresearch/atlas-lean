/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ManifoldDifferentialFormsExteriorTheory
import MathlibExt.AlgebraicGeometry.ManifoldDifferentialFormsIntegrationTheory
import MathlibExt.AlgebraicGeometry.ManifoldDifferentialFormsWedgeTheory

/-!
# Tests of the wedge product of smooth forms

The wedge product of two one-forms is the usual alternating expression, and the unit is neutral on
one-forms. On a complex curve, `d(f β)` has integral zero with no hypothesis on the calculus of
forms.
-/

namespace MathlibExtTest.AlgebraicGeometry.ManifoldDifferentialFormsWedgeTheory

open MathlibExt.AlgebraicGeometry
open ManifoldDifferentialForms KahlerClassGeometry CoordinateFormIntegrals
open WantedExt.AlgebraicGeometry.ManifoldDifferentialFormsWanted
open scoped Manifold ContDiff

section

variable (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] (α β : Forms n M 1) (x : M)

example (v : Fin 2 → Coordinates n) :
    (WedgeTheory.wedge 1 1 α β).1 ⟨x, trivial⟩ v =
      α.1 ⟨x, trivial⟩ (fun _ ↦ v 0) * β.1 ⟨x, trivial⟩ (fun _ ↦ v 1) -
        α.1 ⟨x, trivial⟩ (fun _ ↦ v 1) * β.1 ⟨x, trivial⟩ (fun _ ↦ v 0) := by
  have h : (Finset.univ : Finset (Equiv.Perm (Fin (1 + 1)))) = {1, Equiv.swap 0 1} := by decide
  rw [WedgeTheory.value, h, Finset.sum_pair (by decide)]
  simp [Fin.natAdd, Fin.castAdd, Fin.eq_zero, sub_eq_add_neg]

example (v : Fin 1 → Coordinates n) :
    (WedgeTheory.wedge 0 1 WedgeTheory.unit β).1 ⟨x, trivial⟩ v = β.1 ⟨x, trivial⟩ v := by
  have h (w : Fin 0 → Coordinates n) :
      (WedgeTheory.unit (n := n) (M := M)).1 ⟨x, trivial⟩ w = 1 := by
    rw [Subsingleton.elim w fun i ↦ Fin.elim0 i]
    exact WedgeTheory.unit_value x
  rw [WedgeTheory.value]
  simp [h]

end

example (M : Type) [TopologicalSpace M] [ChartedSpace (Coordinates 1) M]
    [IsManifold 𝓘(ℝ, Coordinates 1) ∞ M] [IsManifold 𝓘(ℂ, Coordinates 1) ∞ M]
    (C : RealCoordinateMap 1) (A : IntegrationAtlas 1 M) (f : Forms 1 M 0) (β : Forms 1 M 1) :
    integral 1 M C A (d ℝ (Coordinates 1) M 1 (WedgeTheory.wedge 0 1 f β)) = 0 :=
  (integrationTheory 1 M C A).stokes 1 rfl _

end MathlibExtTest.AlgebraicGeometry.ManifoldDifferentialFormsWedgeTheory
