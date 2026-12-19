/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.ConcreteCycleClass
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.LinearAlgebra.Prod

/-!
# Boundaries and surviving concrete cycle classes

In the degree-two/one/zero complex Q -> Q³ -> Q, the incoming map includes into coordinate
one and the outgoing map projects coordinate three. The first coordinate is a nonzero
boundary and has zero class. The second coordinate is a cycle detected as one by an actual
map out of the native homology cokernel, so its class survives. Coordinate three is not a cycle.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace MathlibExtTest.ConcreteCycleClass

private abbrev MC := ModuleCat.{0} ℚ
private abbrev Z := ModuleCat.of ℚ ℚ
private abbrev V := ModuleCat.of ℚ (ℚ × (ℚ × ℚ))
private abbrev c := ComplexShape.down ℕ

private def incoming : Z ⟶ V := ModuleCat.ofHom (LinearMap.inl ℚ ℚ (ℚ × ℚ))
private def outgoing : V ⟶ Z := ModuleCat.ofHom
  ((LinearMap.snd ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ (ℚ × ℚ)))

private def X : ℕ → MC
  | 1 => V
  | _ => Z

private def differential : ∀ n, X (n + 1) ⟶ X n
  | 0 => outgoing
  | 1 => incoming
  | _ + 2 => 0

private def K : ChainComplex MC ℕ := ChainComplex.of X differential (by
  intro n
  cases n with
  | zero =>
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  | succ n => cases n <;> exact CategoryTheory.Limits.zero_comp)

private theorem d10 : K.d 1 0 = outgoing := ChainComplex.of_d X differential 0
private theorem d21 : K.d 2 1 = incoming := ChainComplex.of_d X differential 1

private def middle : K.X 1 ⟶ Z := ModuleCat.ofHom
  ((LinearMap.fst ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ (ℚ × ℚ)))

private def boundaryPoint : K.X 1 := (1, (0, 0))
private def middlePoint : K.X 1 := (0, (1, 0))
private def noncyclePoint : K.X 1 := (0, (0, 1))

private theorem boundary_cycle : (K.sc 1).g boundaryPoint = 0 := by
  change (K.d 1 ((ComplexShape.down ℕ).next 1)).hom boundaryPoint = 0
  rw [show (ComplexShape.down ℕ).next 1 = 0 from ChainComplex.next_nat_succ 0, d10]
  rfl

private theorem middle_cycle : (K.sc 1).g middlePoint = 0 := by
  change (K.d 1 ((ComplexShape.down ℕ).next 1)).hom middlePoint = 0
  rw [show (ComplexShape.down ℕ).next 1 = 0 from ChainComplex.next_nat_succ 0, d10]
  rfl

private def boundaryClass := moduleCatCycleClass K 1 boundaryPoint boundary_cycle
private def middleClass := moduleCatCycleClass K 1 middlePoint middle_cycle

private theorem boundaryClass_zero : boundaryClass = 0 := by
  let z := (K.sc 1).cyclesMk boundaryPoint boundary_cycle
  have hz : z = (K.toCycles 2 1).hom (1 : ℚ) := by
    apply (ModuleCat.mono_iff_injective (K.iCycles 1)).mp inferInstance
    have h := ConcreteCategory.congr_hom (K.toCycles_i 2 1) (1 : ℚ)
    rw [d21] at h
    exact (moduleCat_iCycles_cyclesMk K 1 boundaryPoint boundary_cycle).trans h.symm
  change (K.homologyπ 1).hom z = 0
  rw [hz]
  exact ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ 2 1) (1 : ℚ)

private theorem detector_boundary : K.toCycles 2 1 ≫ (K.iCycles 1 ≫ middle) = 0 := by
  rw [← Category.assoc, K.toCycles_i, d21]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

private def detector : K.homology 1 ⟶ Z :=
  (K.homologyIsCokernel (i := 2) (j := 1) (ChainComplex.prev ℕ 1)).desc
    (CokernelCofork.ofπ (K.iCycles 1 ≫ middle) detector_boundary)

private theorem detector_projection : K.homologyπ 1 ≫ detector = K.iCycles 1 ≫ middle :=
  (K.homologyIsCokernel (i := 2) (j := 1) (ChainComplex.prev ℕ 1)).fac
    (CokernelCofork.ofπ (K.iCycles 1 ≫ middle) detector_boundary) WalkingParallelPair.one

private theorem middleClass_value : detector.hom middleClass = (1 : ℚ) := by
  let z : K.cycles 1 := (K.sc 1).cyclesMk middlePoint middle_cycle
  have hz : (K.iCycles 1).hom z = middlePoint :=
    moduleCat_iCycles_cyclesMk K 1 middlePoint middle_cycle
  have h := ConcreteCategory.congr_hom detector_projection z
  change detector.hom middleClass = middle.hom ((K.iCycles 1).hom z) at h
  exact h.trans (congrArg middle.hom hz)

example : boundaryPoint ≠ (0 : K.X 1) := by
  change ((1, (0, 0)) : ℚ × (ℚ × ℚ)) ≠ 0
  intro h
  exact one_ne_zero (congrArg Prod.fst h)

example : incoming.hom (1 : ℚ) = boundaryPoint := rfl

example : boundaryClass = 0 := boundaryClass_zero

example : detector.hom middleClass = (1 : ℚ) := middleClass_value

example : middleClass ≠ 0 := by
  intro h
  have hv := middleClass_value
  rw [h, map_zero] at hv
  exact (by decide : (0 : ℚ) ≠ 1) hv

example : middleClass ≠ boundaryClass := by
  rw [boundaryClass_zero]
  intro h
  have hv := middleClass_value
  rw [h, map_zero] at hv
  exact (by decide : (0 : ℚ) ≠ 1) hv

example : (K.sc 1).g noncyclePoint ≠ 0 := by
  change (K.d 1 ((ComplexShape.down ℕ).next 1)).hom noncyclePoint ≠ 0
  rw [show (ComplexShape.down ℕ).next 1 = 0 from ChainComplex.next_nat_succ 0, d10]
  change (1 : ℚ) ≠ 0
  exact one_ne_zero

example : detector.hom (moduleCatCycleClass K 1 ((2 : ℚ) • middlePoint)
    (((K.sc 1).g.hom.map_smul 2 middlePoint).trans (by rw [middle_cycle, smul_zero]))) = 2 := by
  have hc := moduleCatCycleClass_smul K 1 (2 : ℚ) middlePoint middle_cycle
  have hv : detector.hom (moduleCatCycleClass K 1 middlePoint middle_cycle) = 1 :=
    middleClass_value
  exact (congrArg detector.hom hc).trans
    ((detector.hom.map_smul 2 _).trans
      ((congrArg ((2 : ℚ) • ·) hv).trans (mul_one 2)))

end MathlibExtTest.ConcreteCycleClass
