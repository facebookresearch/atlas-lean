/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitDegree
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# The diagonal defect of a lifted homology contraction

A contraction on split row homology can be lifted diagonally to three
neighboring rows. The difference between the middle homology projector and
the two induced composites lands in cycles, takes cycles into boundaries
and annihilates boundaries. Its cube is therefore zero.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace HomologicalComplex
namespace Splitting

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {ι : Type w} {c : ComplexShape ι} {K L U : HomologicalComplex C c}

/-- The row homology projection on cycles reads the homology map. -/
@[reassoc]
theorem iCycles_comp_rowMap_homologyProjection (s : Splitting L) (f : K ⟶ L) (i : ι) :
    K.iCycles i ≫ f.f i ≫ s.homologyProjection.f i =
      K.homologyπ i ≫ homologyMap f i := by
  rw [← cyclesMap_i_assoc, s.iCycles_homologyProjection_f, homologyπ_naturality] <;> rfl

/-- A chain map followed by the original homology quotient agrees with the
homology map on the cycles included by the chosen splitting. -/
@[reassoc]
theorem homologyCyclesInclusion_comp_cyclesMap_homologyπ (s : Splitting K) (f : K ⟶ L) (i : ι) :
    s.homologyCycleSection i ≫ cyclesMap f i ≫ L.homologyπ i = homologyMap f i := by
  rw [← homologyπ_naturality, ← Category.assoc, s.homologyCycleSection_homologyπ, Category.id_comp]

variable (s : Splitting K) (sL : Splitting L) (sU : Splitting U)
variable (f : K ⟶ L) (g : U ⟶ K) (i : ι)
variable (hL : L.homology i ⟶ K.homology i) (hU : K.homology i ⟶ U.homology i)

/-- The middle projector minus the two composites of the lifted contraction
with the neighboring row maps. -/
def homologyColumnDefect : K.X i ⟶ K.X i :=
  s.homologyProjection.f i ≫ s.homologyInclusion.f i -
    (f.f i ≫ sL.homologyProjection.f i ≫ hL ≫ s.homologyInclusion.f i +
      s.homologyProjection.f i ≫ hU ≫ sU.homologyInclusion.f i ≫ g.f i)

private def defectToCycles : K.X i ⟶ K.cycles i :=
  s.homologyProjection.f i ≫ s.homologyCycleSection i -
    (f.f i ≫ sL.homologyProjection.f i ≫ hL ≫ s.homologyCycleSection i +
      s.homologyProjection.f i ≫ hU ≫ sU.homologyCycleSection i ≫ cyclesMap g i)

private theorem defectToCycles_iCycles :
    defectToCycles s sL sU f g i hL hU ≫ K.iCycles i =
      homologyColumnDefect s sL sU f g i hL hU := by
  let z : K.cycles i ⟶ K.X i := K.iCycles i
  let j : K.homology i ⟶ K.cycles i := s.homologyCycleSection i
  let jU : U.homology i ⟶ U.cycles i := sU.homologyCycleSection i
  let p : K.X i ⟶ K.homology i := s.homologyProjection.f i
  let pL : L.X i ⟶ L.homology i := sL.homologyProjection.f i
  let cG : U.cycles i ⟶ K.cycles i := cyclesMap g i
  let g₀ : U.X i ⟶ K.X i := g.f i
  have hj : j ≫ z = s.homologyInclusion.f i := s.homologyCycleSection_iCycles i
  have hG : cG ≫ z = U.iCycles i ≫ g₀ := cyclesMap_i g i
  have hjU : jU ≫ cG ≫ z = sU.homologyInclusion.f i ≫ g₀ := by
    have h₁ := congrArg (fun k : U.cycles i ⟶ K.X i => jU ≫ k) hG
    have h₂ := (Category.assoc jU (U.iCycles i) g₀).symm
    have h₃ := congrArg (fun k : U.homology i ⟶ U.X i => k ≫ g₀)
      (sU.homologyCycleSection_iCycles i)
    exact Eq.trans h₁ (Eq.trans h₂ h₃)
  have hp : (p ≫ j) ≫ z = p ≫ s.homologyInclusion.f i :=
    (Category.assoc p j z).trans (congrArg (fun k : K.homology i ⟶ K.X i => p ≫ k) hj)
  have hl : (hL ≫ j) ≫ z = hL ≫ s.homologyInclusion.f i :=
    (Category.assoc hL j z).trans (congrArg (fun k : K.homology i ⟶ K.X i => hL ≫ k) hj)
  have hl' : (pL ≫ hL ≫ j) ≫ z = pL ≫ hL ≫ s.homologyInclusion.f i :=
    (Category.assoc pL (hL ≫ j) z).trans (congrArg (fun k : L.homology i ⟶ K.X i => pL ≫ k) hl)
  have hLower : (f.f i ≫ pL ≫ hL ≫ j) ≫ z = f.f i ≫ pL ≫ hL ≫ s.homologyInclusion.f i :=
    (Category.assoc (f.f i) (pL ≫ hL ≫ j) z).trans
      (congrArg (fun k : L.X i ⟶ K.X i => f.f i ≫ k) hl')
  have hu : (jU ≫ cG) ≫ z = sU.homologyInclusion.f i ≫ g₀ :=
    (Category.assoc jU cG z).trans hjU
  have hu' : (hU ≫ jU ≫ cG) ≫ z = hU ≫ sU.homologyInclusion.f i ≫ g₀ :=
    (Category.assoc hU (jU ≫ cG) z).trans (congrArg (fun k : U.homology i ⟶ K.X i => hU ≫ k) hu)
  have hUpper : (p ≫ hU ≫ jU ≫ cG) ≫ z = p ≫ hU ≫ sU.homologyInclusion.f i ≫ g₀ :=
    (Category.assoc p (hU ≫ jU ≫ cG) z).trans
      (congrArg (fun k : K.homology i ⟶ K.X i => p ≫ k) hu')
  change (p ≫ j - (f.f i ≫ pL ≫ hL ≫ j + p ≫ hU ≫ jU ≫ cG)) ≫ z =
    p ≫ s.homologyInclusion.f i -
      (f.f i ≫ pL ≫ hL ≫ s.homologyInclusion.f i + p ≫ hU ≫ sU.homologyInclusion.f i ≫ g₀)
  rw [Preadditive.sub_comp, Preadditive.add_comp, hp, hLower, hUpper]

/-- The diagonal defect is cube-zero when the supplied homology maps give an
actual contraction in the middle resolution degree. -/
theorem homologyColumnDefect_cube_zero
    (h : homologyMap f i ≫ hL + hU ≫ homologyMap g i = 𝟙 (K.homology i)) :
    let a := homologyColumnDefect s sL sU f g i hL hU
    a ≫ a ≫ a = 0 := by
  let r : K.X i ⟶ K.cycles i := defectToCycles s sL sU f g i hL hU
  let y : K.homology i ⟶ K.cycles i :=
    s.homologyCycleSection i -
      (homologyMap f i ≫ hL ≫ s.homologyCycleSection i +
        hU ≫ sU.homologyCycleSection i ≫ cyclesMap g i)
  have hr : r ≫ K.iCycles i = homologyColumnDefect s sL sU f g i hL hU :=
    defectToCycles_iCycles s sL sU f g i hL hU
  have hfactor : K.iCycles i ≫ r = K.homologyπ i ≫ y := by
    let z : K.cycles i ⟶ K.X i := K.iCycles i
    let p : K.X i ⟶ K.homology i := s.homologyProjection.f i
    let π : K.cycles i ⟶ K.homology i := K.homologyπ i
    let j : K.homology i ⟶ K.cycles i := s.homologyCycleSection i
    let cG : U.homology i ⟶ K.cycles i := sU.homologyCycleSection i ≫ cyclesMap g i
    let d : K.homology i ⟶ L.homology i := homologyMap f i
    let pL : L.X i ⟶ L.homology i := sL.homologyProjection.f i
    have hproj (v : K.homology i ⟶ K.cycles i) : z ≫ p ≫ v = π ≫ v :=
      (Category.assoc z p v).symm.trans
        (congrArg (fun k : K.cycles i ⟶ K.homology i => k ≫ v) (s.iCycles_homologyProjection_f i))
    have hl : z ≫ f.f i ≫ pL ≫ hL ≫ j = π ≫ d ≫ hL ≫ j :=
      (iCycles_comp_rowMap_homologyProjection_assoc sL f i (hL ≫ j)).trans
        (Category.assoc π d (hL ≫ j))
    change z ≫ (p ≫ j - (f.f i ≫ pL ≫ hL ≫ j + p ≫ hU ≫ cG)) =
      π ≫ (j - (d ≫ hL ≫ j + hU ≫ cG))
    simp only [Preadditive.comp_sub, Preadditive.comp_add]
    exact congrArg₂ (fun x y : K.cycles i ⟶ K.cycles i => x - y) (hproj j)
      (congrArg₂ (fun x y : K.cycles i ⟶ K.cycles i => x + y) hl (hproj (hU ≫ cG)))
  have hy : y ≫ K.homologyπ i = 0 := by
    simp only [y, Preadditive.sub_comp, Preadditive.add_comp, Category.assoc,
      homologyCycleSection_homologyπ, homologyCyclesInclusion_comp_cyclesMap_homologyπ,
      Category.comp_id, h, sub_self]
  have hc : (K.iCycles i ≫ r) ≫ K.homologyπ i = 0 := by
    rw [hfactor, Category.assoc, hy, comp_zero]
  have hb : kernel.ι (K.homologyπ i) ≫ K.iCycles i ≫ r = 0 := by
    rw [hfactor, ← Category.assoc, kernel.condition, zero_comp]
  let z : K.cycles i ⟶ kernel (K.homologyπ i) :=
    kernel.lift (K.homologyπ i) (K.iCycles i ≫ r) hc
  have hz : z ≫ kernel.ι (K.homologyπ i) = K.iCycles i ≫ r :=
    kernel.lift_ι (K.homologyπ i) (K.iCycles i ≫ r) hc
  dsimp only
  rw [← hr]
  calc
    _ = r ≫ (K.iCycles i ≫ r) ≫ K.iCycles i ≫ r ≫ K.iCycles i := by
      simp only [Category.assoc]
    _ = r ≫ (z ≫ kernel.ι (K.homologyπ i)) ≫ K.iCycles i ≫ r ≫ K.iCycles i := by
      rw [hz]
    _ = r ≫ z ≫ (kernel.ι (K.homologyπ i) ≫ K.iCycles i ≫ r) ≫ K.iCycles i := by
      simp only [Category.assoc]
    _ = 0 := by
      rw [hb]
      simp only [zero_comp, comp_zero]

end Splitting
end HomologicalComplex
