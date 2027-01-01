/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.DGCyclicHodgeFiltration

/-!
# Coefficient tests for the polynomial Hodge filtration

For a DG algebra over a commutative ring, a mixed Hochschild model, and its polynomial cyclic
model, the tests identify the image of each filtration step in coefficient coordinates.
Negative steps are zero, step zero is exactly the constant coefficient, and step `j` excludes
a nonzero coefficient at `j + 1`. The filtration is exhaustive: every polynomial lies in some step.
-/

open CategoryTheory Opposite
open MathlibExt.Algebra.Homology.DGCyclicBarModels
open MathlibExt.Algebra.Homology.DGCyclicMixedModels
open MathlibExt.Algebra.Homology.DGCyclicHodgeModels
open WantedExt.AlgebraicGeometry.DGCyclicHodgeModelsWanted

universe u

variable {k : Type u} [CommRing k] {A : DGAlgebra k} {M : HochschildMixedModel A}
  (C : PolynomialCyclicModel M)

private noncomputable abbrev coefficientImage (p r : ℤ) : Submodule k (CyclicValues M r) :=
  let H := dg_cyclic_hodge_filtration k A M C
  LinearMap.range (((H.filtered.filtration.ι.app (op p) ≫ H.baseIso.hom).f r) ≫
    (C.termIso r).hom).hom

private theorem coefficientImage_eq (p r : ℤ) :
    coefficientImage C p r = hodgeSubmodule M r (-p) := by
  let H := dg_cyclic_hodge_filtration k A M C
  rw [coefficientImage, H.inclusion_eq]
  exact (LinearMap.range_comp_of_range_eq_top _ (H.stepIso p r).toLinearEquiv.range).trans
    (Submodule.range_subtype _)

-- Below increasing level zero no coefficient survives.
example (p r : ℤ) (hp : 0 < p) : coefficientImage C p r = ⊥ := by
  simp [coefficientImage_eq, hodgeSubmodule, hp]

-- The cutoff is inclusive: the constant term is already present at level zero.
example (r : ℤ) : coefficientImage C 0 r = LinearMap.range (includeCoefficient M r 0) := by
  simp [coefficientImage_eq, hodgeSubmodule]

-- The next inverse power is excluded unless its coefficient vanishes.
example (r : ℤ) (j : ℕ) (x : CyclicSummand M r (j + 1)) (hx : x ≠ 0) :
    includeCoefficient M r (j + 1) x ∉ coefficientImage C (-(j : ℤ)) r := by
  rw [coefficientImage_eq, neg_neg, hodgeSubmodule, ite_eq_right (by omega)]
  let π := DirectSum.component k ℕ (CyclicSummand M r) (j + 1)
  have hker : (⨆ s : Fin (j + 1), LinearMap.range (includeCoefficient M r s.val)) ≤
      LinearMap.ker π := by
    refine iSup_le fun s ↦ ?_
    rintro _ ⟨y, rfl⟩
    simp [LinearMap.mem_ker, π, includeCoefficient, DirectSum.component.of, Nat.ne_of_lt s.isLt]
  intro h
  exact hx (by simpa [LinearMap.mem_ker, π, includeCoefficient] using hker h)

-- The largest inverse power occurring in a polynomial bounds a step containing it.
example (r : ℤ) (x : CyclicValues M r) : ∃ j : ℕ, x ∈ coefficientImage C (-(j : ℤ)) r := by
  classical
  let j := x.support.sup id
  have hsum := DirectSum.sum_support_of x
  refine ⟨j, ?_⟩
  rw [coefficientImage_eq, neg_neg, hodgeSubmodule, ite_eq_right (by omega)]
  change x ∈ ⨆ s : Fin (j + 1), LinearMap.range (includeCoefficient M r s.val)
  rw [← hsum]
  apply Submodule.sum_mem
  intro i hi
  have hij : i ≤ j := Finset.le_sup (f := id) hi
  let s : Fin (j + 1) := ⟨i, by omega⟩
  have hs := le_iSup (fun t : Fin (j + 1) ↦ LinearMap.range (includeCoefficient M r t.val)) s
  exact hs (show includeCoefficient M r s.val (x i) ∈ LinearMap.range _ from ⟨_, rfl⟩)
