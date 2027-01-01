/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DGCyclicHodgeModels
import MathlibExt.Algebra.Homology.DGPolynomialCyclicComplex
import MathlibExt.Algebra.Homology.HomogeneousSubcomplex

/-!
# The polynomial Hodge filtration of a DG cyclic complex

Given a DG algebra over a commutative ring, a mixed Hochschild model, and a polynomial cyclic
model for it, `dg_cyclic_hodge_filtration` constructs the increasing Hodge filtration on the
cyclic complex. Step `j` consists of the polynomials supported in inverse-power indices `i ≤ j`;
its decreasing filtration coordinate is `p = -j`.

## References

* [D. Kaledin, *Non-commutative Hodge-to-de Rham degeneration via the method of Deligne-Illusie*
  (Definition 1.11 and equation (1.17), p. 21)][kaledin2007hodge]
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.DGCyclicHodgeModelsWanted

open CategoryTheory Opposite
open MathlibExt.Algebra.Homology.DGCyclicBarModels
open MathlibExt.Algebra.Homology.DGCyclicMixedModels
open MathlibExt.Algebra.Homology.DGCyclicHodgeModels

universe u

variable {k : Type u} [CommRing k] {A : DGAlgebra k} {M : HochschildMixedModel A}

private theorem hodge_le_iff {r j : ℤ} {P : Submodule k (CyclicValues M r)} :
    hodgeSubmodule M r j ≤ P ↔
      ∀ (i : ℕ), (i : ℤ) ≤ j → LinearMap.range (includeCoefficient M r i) ≤ P := by
  rw [hodgeSubmodule]
  split_ifs with hj
  · simp [show ∀ i : ℕ, ¬ (i : ℤ) ≤ j by omega]
  · rw [iSup_le_iff]
    constructor
    · exact fun h i hi ↦ h ⟨i, by omega⟩
    · exact fun h i ↦ h i.val (by omega)

private theorem coefficient_le_hodge (r : ℤ) {j : ℤ} (i : ℕ) (hi : (i : ℤ) ≤ j) :
    LinearMap.range (includeCoefficient M r i) ≤ hodgeSubmodule M r j :=
  (hodge_le_iff.mp le_rfl) i hi

private theorem differential_preserves_hodge (r j : ℤ) :
    hodgeSubmodule M r j ≤ (hodgeSubmodule M (r + 1) j).comap (cyclicDifferential M r) := by
  apply hodge_le_iff.mpr
  rintro i hi _ ⟨x, rfl⟩
  change cyclicDifferential M r (includeCoefficient M r i x) ∈ hodgeSubmodule M (r + 1) j
  rw [MathlibExt.Algebra.Homology.DGPolynomialCyclicComplex.cyclicDifferential_includeCoefficient]
  apply Submodule.add_mem
  · exact coefficient_le_hodge (r + 1) i hi ⟨_, rfl⟩
  · cases i with
    | zero => exact Submodule.zero_mem _
    | succ i => exact coefficient_le_hodge (r + 1) i (by omega) ⟨_, rfl⟩

private def hodgeStep (C : PolynomialCyclicModel M) (j : ℤ) :
    CochainComplex.HomogeneousSubcomplex C.complex where
  piece r := (hodgeSubmodule M r j).comap (C.termIso r).hom.hom
  d_mem r x hx := by
    change ((C.complex.d r (r + 1)) ≫ (C.termIso (r + 1)).hom).hom x ∈ hodgeSubmodule M (r + 1) j
    rw [C.differential_eq]
    exact differential_preserves_hodge r j hx

private def stepMap (C : PolynomialCyclicModel M) {j j' : ℤ} (h : j ≤ j') :
    MonoOver.mk (hodgeStep C j).inclusion ⟶ MonoOver.mk (hodgeStep C j').inclusion := by
  have inc (r : ℤ) : (hodgeStep C j).piece r ≤ (hodgeStep C j').piece r :=
    Submodule.comap_mono (hodge_le_iff.mpr fun i hi ↦
      coefficient_le_hodge r i (hi.trans h))
  let f : (hodgeStep C j).complex ⟶ (hodgeStep C j').complex :=
    CochainComplex.ofHom (fun r ↦ ModuleCat.ofHom (Submodule.inclusion (inc r))) (fun r ↦ by
      simp only [CochainComplex.HomogeneousSubcomplex.complex, CochainComplex.of_d]
      rfl)
  exact MonoOver.homMk f (by rfl)

public section

/-- Assemble the actual increasing polynomial Hodge filtration on that complex. -/
def dg_cyclic_hodge_filtration (k : Type u) [CommRing k]
    (A : DGAlgebra k) (M : HochschildMixedModel A) (C : PolynomialCyclicModel M) :
  HodgeFiltrationModel C where
  filtered.X := C.complex
  filtered.filtration.toMonoOver :=
    { obj := fun p ↦ MonoOver.mk (hodgeStep C (-p.unop)).inclusion
      map := fun f ↦ stepMap C (neg_le_neg (leOfHom f.unop))
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  baseIso := Iso.refl _
  stepIso p r := ((C.termIso r).toLinearEquiv.ofSubmodule' (hodgeSubmodule M r (-p))).toModuleIso
  inclusion_eq _ _ := rfl

-- The wanted declaration fixes the public name, including its underscores.
attribute [nolint defsWithUnderscore] dg_cyclic_hodge_filtration

end

end WantedExt.AlgebraicGeometry.DGCyclicHodgeModelsWanted
