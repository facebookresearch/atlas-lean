/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SimplicialHomotopyLimits
public import MathlibExt.AlgebraicTopology.SimplicialSet.FreePathFibration
import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.Cylinder
import MathlibExt.Topology.Homotopy.HomotopyGroupBasedHomotopy
import MathlibExt.Topology.Homotopy.WeakHomotopyEquivalence

/-!
# A path model for Kan complexes

For a Kan complex `Y`, the diagonal factors as `Y → Y^{Δ[1]} → Y × Y`.
The first map includes the constant paths and is a weak equivalence. The second map evaluates
at vertices `0` and `1`, in that order, and is a Kan fibration: it is restriction to `∂Δ[1]`
followed by the isomorphism `Y^{∂Δ[1]} ≅ Y × Y`.

## References

* [P. Goerss and J. Jardine, *Simplicial Homotopy Theory*
  (Chapter I)][goerssJardine1999] (not read; unverified).
-/

@[expose] public noncomputable section

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
open MathlibExt.AlgebraicGeometry.SimplicialHomotopyLimits
open scoped unitInterval

universe u

namespace SSet.Realization

/-- A simplicial strong deformation retract induces a weak equivalence on realizations. -/
theorem weakEquivalence_of_deformation {X Y : SSet.{u}} (c : X ⟶ Y) (r : Y ⟶ X)
    (h : Y ⊗ Δ[1] ⟶ Y) (hr : c ≫ r = 𝟙 _) (h₀ : ι₀ ≫ h = r ≫ c) (h₁ : ι₁ ≫ h = 𝟙 _)
    (hfix : c ▷ Δ[1] ≫ h = fst _ _ ≫ c) : WeakEquivalence c := by
  let f := toTop.map c
  let g := toTop.map r
  have hgf : g.hom.comp f.hom = ContinuousMap.id _ := by
    have eq : f ≫ g = 𝟙 _ := by rw [← toTop.map_comp, hr, toTop.map_id]
    exact congrArg TopCat.Hom.hom eq
  have retract (x : |X|) : g (f x) = x := DFunLike.congr_fun hgf x
  let H : (f.hom.comp g.hom).Homotopy (ContinuousMap.id _) :=
    { toFun := fun z => toTop.map h (cylinder Y (z.2, z.1))
      continuous_toFun := (toTop.map h).hom.continuous.comp ((cylinder Y).continuous.comp
        (continuous_snd.prodMk continuous_fst))
      map_zero_left := fun p => by
        rw [cylinder_zero, ← ConcreteCategory.comp_apply, ← toTop.map_comp, h₀, toTop.map_comp]
        rfl
      map_one_left := fun p => by
        rw [cylinder_one, ← ConcreteCategory.comp_apply, ← toTop.map_comp, h₁, toTop.map_id]
        rfl }
  have fixed (x : |X|) (t : I) : H (t, f x) = f x := by
    change toTop.map h (cylinder Y (toTop.map c x, t)) = _
    rw [cylinder_naturality, ← ConcreteCategory.comp_apply, ← toTop.map_comp, hfix,
      toTop.map_comp, ConcreteCategory.comp_apply, cylinder_fst]
  change IsWeakHomotopyEquivalence f
  obtain hX | hX := isEmpty_or_nonempty |X|
  · exact (isWeakHomotopyEquivalence_iff_isEmpty f).mpr (Function.isEmpty g)
  rw [isWeakHomotopyEquivalence_iff_forall_pi]
  intro x n
  apply HomotopyGroup.mapOfEq_bijective_of_homotopicRel rfl (retract x)
  · rw [hgf]
    exact ContinuousMap.HomotopicRel.refl _
  · refine ⟨⟨H, ?_⟩⟩
    rintro t _ rfl
    exact (fixed x t).trans (congrArg f (retract x)).symm

end SSet.Realization

open SSet.FreePath in
/-- Choose a path model of the actual Kan space. -/
@[nolint defsWithUnderscore]
def simplicial_kan_path_model (Y : SSet.{u}) [SSet.KanComplex Y] : KanPathModel Y where
  P := (ihom Δ[1]).obj Y
  p₀ := evaluate Y (SSet.stdSimplex.obj₀Equiv.symm 0)
  p₁ := evaluate Y (SSet.stdSimplex.obj₀Equiv.symm 1)
  ι := constantPath Y
  ι_p₀ := constantPath_evaluate Y 0
  ι_p₁ := constantPath_evaluate Y 1
  kan := inferInstance
  diagonal_weak := SSet.Realization.weakEquivalence_of_deformation _ _ (shrink Y)
    (constantPath_evaluate Y 0) (shrink_zero Y) (shrink_one Y) (shrink_constant Y)
  endpoints_fibration := endpoints_fibration Y
