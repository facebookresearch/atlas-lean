/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RootStackArtin.BaseFrames
public import MathlibExt.AlgebraicGeometry.RootStackArtin.DisjointRootPoints
public import MathlibExt.AlgebraicGeometry.RootStackArtin.FramedChart

/-!
# A root over the coproduct of the affine charts

For a supplied root stack, the coproduct of the framed charts over a trivializing affine open
cover carries a stack point whose restriction to each summand is isomorphic to its universal root.
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.RootStackArtin
namespace RootChartUnion
open CategoryTheory CategoryTheory.Limits Opposite _root_.AlgebraicGeometry TopologicalSpace
open MathlibExt.AlgebraicGeometry.RootStacks MathlibExt.AlgebraicGeometry.LineBundleTaskContracts
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries RootScalars
universe u
variable {X : Scheme.{u}} {L : X.Modules} (s : Section L) (n : ℕ) (B : Over X)
variable (b : structureModule B.left ≅ (Scheme.Modules.pullback B.hom).obj L)

/-- The framed chart regarded as a scheme over the trivializing base. -/
abbrev chartB := FramedChart.chart (pullbackSection B.hom s) n b
/-- The same chart with its composite map to the original scheme. -/
abbrev chartX : Over X := (Over.map B.hom).obj (chartB s n B b)
/-- The map from the chart to its trivializing base over the original scheme. -/
abbrev toBase : chartX s n B b ⟶ B := Over.homMk (chartB s n B b).hom rfl

/-- The universal object of the chart as a root of the pair on the original base. -/
def root : RootsOver L s n (chartX s n B b) := by
  let M := FramedChart.universalRoot (pullbackSection B.hom s) n b
  let a := toBase s n B b
  let c := BaseFrames.pbOver a L
  exact { module := M.module
          line := M.line
          rootSection := M.rootSection
          powerIso := M.powerIso ≪≫ c
          section_eq := (Category.assoc _ _ c.hom).symm.trans
            ((M.section_eq =≫ c.hom).trans (BaseFrames.section_over a s)) }

/-- Actual point over the chart in the specified stack, not the construction of a stack. -/
def point (R : RootStack L s n) : R.toRelativeStack.Fibre (chartX s n B b) :=
    (R.fibre _).inverse.obj (root s n B b)

/-- Simultaneously refine a trivializing open to an affine open and pull back its basis. -/
lemma exists_affine_frame (hL : IsLineBundle L) (x : X) : ∃ U : X.Opens, x ∈ U ∧ IsAffineOpen U ∧
    Nonempty (structureModule U ≅ (Scheme.Modules.pullback U.ι).obj L) := by
  obtain ⟨V, hx, ⟨v⟩⟩ := hL x
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx V.isOpen
  let k := X.homOfLE (show U ≤ V from hUV)
  exact ⟨U, hxU, hU, ⟨basis k ≪≫ (Scheme.Modules.pullback k).mapIso v.symm ≪≫
    (Scheme.Modules.pullbackComp k V.ι).app L ≪≫ (Scheme.Modules.pullbackCongr
      (X.homOfLE_ι hUV)).app L⟩⟩

/-- One object on the coproduct of all chosen charts, with its restriction isomorphism on each
chart. -/
theorem exists_chart_point (R : RootStack L s n) : ∃ (U : X → X.Opens) (_ : ∀ i, i ∈ U i)
    (_ : ∀ i, IsAffineOpen (U i))
    (b : ∀ i, structureModule (U i) ≅ (Scheme.Modules.pullback (U i).ι).obj L),
    let A (i : X) := chartX s n (Over.mk (U i).ι) (b i)
    ∃ w : R.toRelativeStack.Fibre (DisjointRootPoints.total A), ∀ i,
      Nonempty (((R.pseudofunctor.map (DisjointRootPoints.incl A i).op.toLoc).toFunctor.obj w) ≅
        point s n (Over.mk (U i).ι) (b i) R) := by
  choose U hu hA hb using exists_affine_frame R.line
  exact ⟨U, hu, hA, fun i ↦ (hb i).some,
    DisjointRootPoints.assemble R _ (fun i ↦ point s n (Over.mk (U i).ι) (hb i).some R)⟩

end RootChartUnion
end AlgebraicGeometry.RootStackArtin
