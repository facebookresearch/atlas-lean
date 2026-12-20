/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ExactFourTermFamilyBoundary
public import MathlibExt.Algebra.Homology.ExactFourTermBoundaryColimits
public import MathlibExtTest.Algebra.Homology.FourTermTensorBoundaryLoss
public import Mathlib.CategoryTheory.Discrete.Basic

/-!
# Two independent colimit boundary coordinates

Two copies of the exact modulo-four row have separate boundary classes in their
discrete colimit. The universal cokernel provides coordinate readouts. Each unit
class has its own readout one and the other readout zero. Native exactness of module
coproducts makes the aggregate boundary comparison invertible.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

namespace DiscreteFourTermBoundaryCoordinates

abbrev M₂ := FourTermTensorBoundaryLoss.M₂
abbrev M₄ := FourTermTensorBoundaryLoss.M₄
abbrev S := FourTermTensorBoundaryLoss.S
abbrev q := FourTermTensorBoundaryLoss.q

/-- The two indexed rows are the same exact row, with independent diagram coordinates. -/
def Q : Discrete (Fin 2) ⥤ ComposableArrows (ModuleCat ℤ) 3 := Functor.const _ S

/-- Every component row is exact by the constructed modulo-four row. -/
theorem pointwise_exact (j : Discrete (Fin 2)) : (Q.obj j).Exact :=
  FourTermTensorBoundaryLoss.S_exact

abbrev h := ComposableArrows.exact_flip_of_pointwise Q pointwise_exact
abbrev H := colim (J := Discrete (Fin 2)) (C := ModuleCat ℤ)
abbrev u := Q.flip.map' 0 1

/-- The aggregate boundary has the canonical coefficient comparison for the discrete colimit. -/
def boundaryMap := h.fourTermBoundaryTransport H

/-- Exactness of module coproducts makes the aggregate boundary comparison invertible. -/
theorem boundaryMap_isIso : IsIso boundaryMap :=
  h.fourTermColimitBoundary_isIso_of_exact_colimits

/-- The elementary representative is injected into one of the two family coordinates. -/
def representative (i : Fin 2) : H.obj (Q.flip.obj' 1) :=
  (colimit.ι (Q.flip.obj' 1) (Discrete.mk i)) (1 : ZMod 4)

/-- The corresponding aggregate boundary class uses the actual first mapped cokernel. -/
def boundaryClass (i : Fin 2) : cokernel (H.map u) :=
  (cokernel.π (H.map u)) (representative i)

/-- A coordinate cocone reads modulo two at one object and zero at the other. -/
def coordinateCocone (i : Fin 2) : Cocone (Q.flip.obj' 1) where
  pt := M₂
  ι := Discrete.natTrans (fun j : Fin 2 => if j = i then q else 0)

/-- The coordinate functional is induced by the chosen colimit. -/
def coordinate (i : Fin 2) : H.obj (Q.flip.obj' 1) ⟶ M₂ :=
  colimit.desc _ (coordinateCocone i)

/-- The coordinate functional annihilates the first aggregate arrow. -/
theorem first_coordinate_zero (i : Fin 2) : H.map u ≫ coordinate i = 0 := by
  apply colimit.hom_ext
  intro j
  rw [← Category.assoc, colimit.ι_map, Category.assoc, colimit.ι_desc]
  change FourTermTensorBoundaryLoss.u ≫ (if j.as = i then q else 0) = 0
  split_ifs
  · exact FourTermTensorBoundaryLoss.u_q_zero
  · simp

/-- The coordinate readout descends to the aggregate boundary quotient. -/
def boundaryReadout (i : Fin 2) : cokernel (H.map u) ⟶ M₂ :=
  cokernel.desc _ (coordinate i) (first_coordinate_zero i)

/-- The universal boundary quotient retains the prescribed coordinate functional. -/
theorem boundaryReadout_π (i : Fin 2) :
    cokernel.π (H.map u) ≫ boundaryReadout i = coordinate i :=
  cokernel.π_desc _ _ _

/-- The two elementary boundary classes have independent unit coordinate readouts. -/
theorem boundaryReadout_class (i j : Fin 2) :
    (boundaryReadout i) (boundaryClass j) = if j = i then 1 else 0 := by
  change ((cokernel.π (H.map u) ≫ boundaryReadout i) (representative j)) = _
  rw [boundaryReadout_π]
  change ((colimit.ι (Q.flip.obj' 1) (Discrete.mk j) ≫ coordinate i) (1 : ZMod 4)) = _
  rw [colimit.ι_desc]
  change ((if j = i then q else 0) (1 : ZMod 4)) = _
  split_ifs <;> rfl

/-- Each aggregate boundary class is nonzero. -/
theorem boundaryClass_ne_zero (i : Fin 2) : boundaryClass i ≠ 0 := by
  intro hi
  have h₁ := boundaryReadout_class i i
  rw [hi, map_zero, if_pos rfl] at h₁
  norm_num at h₁

/-- The two boundary coordinates remain distinct in the colimit. -/
theorem boundaryClass_zero_ne_one : boundaryClass 0 ≠ boundaryClass 1 := by
  intro h₀₁
  have h₀ := congrArg (boundaryReadout 0) h₀₁
  rw [boundaryReadout_class, boundaryReadout_class] at h₀
  norm_num at h₀

/-- The actual invertible boundary comparison retains each nonzero class. -/
theorem mapped_boundaryClass_ne_zero (i : Fin 2) : boundaryMap (boundaryClass i) ≠ 0 := by
  letI : IsIso boundaryMap := boundaryMap_isIso
  have hinj := (ModuleCat.mono_iff_injective boundaryMap).1 inferInstance
  intro hi
  apply boundaryClass_ne_zero i
  apply hinj
  simpa only [map_zero] using hi

end DiscreteFourTermBoundaryCoordinates
