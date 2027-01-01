/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.CellLifting
public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.FiberColimits

/-! # The first stage of a free resolution of a right DG module -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels

namespace MathlibExt.CategoryTheory.DGModuleCells

universe u
variable {k : Type u} [CommRing k] {C : DGCat k} (M : RightModule k C)

private abbrev cycleIndices := Σ (x : C) (n : ℤ),
  {v : (M.toEnrichedFunctor.obj (op x)).X n // (M.toEnrichedFunctor.obj (op x)).d n (n + 1) v = 0}
private abbrev termIndices := Σ (x : C) (n : ℤ), (M.toEnrichedFunctor.obj (op x)).X n
private abbrev indices := Sum (cycleIndices M) (termIndices M)

private def summand : indices M → RightModule k C
  | .inl ⟨x, n, _⟩ => sphere x n
  | .inr ⟨x, n, _⟩ => disk x n

private def summandMap : ∀ i : indices M, summand M i ⟶ M
  | .inl ⟨x, n, ⟨z, hz⟩⟩ => sphereMap x n M z hz
  | .inr ⟨x, n, v⟩ => diskMap x n M v

/-- A sphere for each homogeneous cycle and a disk for each homogeneous element. -/
def first : RightModule k C := ∐ summand M

/-- The first-stage augmentation takes each generator to the element indexing its summand. -/
def firstAugmentation : first M ⟶ M := Sigma.desc (summandMap M)

/-- The first stage is cofibrant: the individual spheres and disks lift independently. -/
theorem first_cofibrant : IsCofibrantModule (first M) := by
  intro A B q hq f
  have hh (i : indices M) : IsCofibrantModule (summand M i) := by
    rcases i with ⟨x, n, z⟩ | ⟨x, n, v⟩
    · exact sphere_cofibrant x n
    · exact disk_cofibrant x n
  choose g hg using fun i ↦ hh i A B q hq (Sigma.ι (summand M) i ≫ f)
  refine ⟨Sigma.desc g, ?_⟩
  apply Sigma.hom_ext
  intro i
  exact (Sigma.ι_comp_desc_assoc g i q).trans (hg i)

/-- All elements of a coefficient module already lift at stage zero. -/
theorem first_surjective (x : Cᵒᵖ) (n : ℤ) :
    Function.Surjective ((moduleComponent (firstAugmentation M) x).f n) := by
  intro v
  let i : indices M := .inr ⟨x.unop, n, v⟩
  let j := Sigma.ι (summand M) i
  refine ⟨(moduleComponent j x).f n (diskGenerator x.unop n), ?_⟩
  have e : j ≫ firstAugmentation M = diskMap x.unop n M v := Sigma.ι_comp_desc _ _
  exact (comp_eval j (firstAugmentation M) x _ _).symm.trans
    ((congrArg (fun f ↦ (moduleComponent f x).f n (diskGenerator x.unop n)) e).trans
      (diskMap_generator x.unop n M v))

/-- Every coefficient cycle lifts to a cycle at stage zero. -/
theorem first_lifts_cycle (x : Cᵒᵖ) (n : ℤ) (z : (M.toEnrichedFunctor.obj x).X n)
    (hz : (M.toEnrichedFunctor.obj x).d n (n + 1) z = 0) :
    ∃ a : ((first M).toEnrichedFunctor.obj x).X n,
      ((first M).toEnrichedFunctor.obj x).d n (n + 1) a = 0 ∧
      (moduleComponent (firstAugmentation M) x).f n a = z := by
  let i : indices M := .inl ⟨x.unop, n, z, hz⟩
  let j : sphere x.unop n ⟶ first M := Sigma.ι (summand M) i
  refine ⟨(moduleComponent j x).f n (generator x.unop n), image_closed j, ?_⟩
  have e : j ≫ firstAugmentation M = sphereMap x.unop n M z hz := Sigma.ι_comp_desc _ _
  exact (comp_eval j (firstAugmentation M) x _ _).symm.trans
    ((congrArg (fun f ↦ (moduleComponent f x).f n (generator x.unop n)) e).trans
      (sphereMap_generator x.unop n M z hz))

end MathlibExt.CategoryTheory.DGModuleCells
