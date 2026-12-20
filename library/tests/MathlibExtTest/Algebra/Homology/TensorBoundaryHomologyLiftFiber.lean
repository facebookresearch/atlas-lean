/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.FourTermTensorBoundaryLoss
public import MathlibExt.Algebra.Homology.ModuleFourTermBoundaryLiftFibers

/-!
# The complete tensor boundary-kernel ambiguity

Tensoring the modulo-four exact row with modulo two kills both arrows of its first
interior short complex. Its native homology is therefore the entire mapped modulo-four
module. The universal boundary chart identifies this with the boundary kernel, and the
anchored zero-lift fiber has that same full module as its parameter space.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits FourTermTensorBoundaryLoss

namespace TensorBoundaryHomologyLiftFiber

/-- The first tensor homology is the full mapped middle module, from the two computed zero maps. -/
def firstTensorHomologyIso : ((S_exact.sc' 0 1 2).map T).homology ≅ T.obj M₄ :=
  ((S_exact.sc' 0 1 2).map T).asIsoHomologyι tensor_d_zero ≪≫
    ((S_exact.sc' 0 1 2).map T).opcyclesIsoX₂ tensor_u_zero

/-- The complete categorical tensor boundary kernel is the mapped modulo-four module. -/
def tensorBoundaryKernelIso :
    kernel (S_exact.fourTermBoundaryTransport T) ≅ T.obj M₄ :=
  (S_exact.firstMappedHomologyKernelIso T).symm ≪≫ firstTensorHomologyIso

/-- The unit elementary tensor defines a native first-homology class. -/
def unitHomologyClass : ((S_exact.sc' 0 1 2).map T).homology :=
  firstTensorHomologyIso.inv ((1 : ZMod 4) ⊗ₜ[ℤ] (1 : ZMod 2))

/-- Its full middle-module coordinate is the original unit tensor. -/
theorem unitHomologyClass_coordinate :
    firstTensorHomologyIso.hom unitHomologyClass =
      (1 : ZMod 4) ⊗ₜ[ℤ] (1 : ZMod 2) := by
  exact firstTensorHomologyIso.toLinearEquiv.apply_symm_apply _

/-- The native homology class is nonzero by the original tensor readout. -/
theorem unitHomologyClass_ne_zero : unitHomologyClass ≠ 0 := by
  intro h
  have he := congrArg firstTensorHomologyIso.hom h
  rw [unitHomologyClass_coordinate, map_zero] at he
  exact tensor_unit_ne_zero he

/-- The zero boundary-lift fiber is the full mapped middle module, with its actual zero anchor. -/
def tensorZeroLiftFiberEquiv :
    { z : cokernel (T.map u) // S_exact.fourTermBoundaryTransport T z = 0 } ≃ T.obj M₄ :=
  (S_exact.boundaryLiftFiberEquivHomology T 0 0 (map_zero _)).trans
    firstTensorHomologyIso.toLinearEquiv.toEquiv

/-- The tensor second homology is zero by the epic transported boundary. -/
theorem secondTensorHomology_isZero : IsZero ((S_exact.sc' 1 2 3).map T).homology := by
  let e := S_exact.secondMappedHomologyCokernelIso T
  letI : Epi (S_exact.fourTermBoundaryTransport T) := boundaryTransport_epi
  have hc : IsZero (cokernel (S_exact.fourTermBoundaryTransport T)) :=
    isZero_cokernel_of_epi _
  apply (IsZero.iff_id_eq_zero _).2
  have he : e.hom = 0 := hc.eq_of_tgt e.hom 0
  rw [← e.hom_inv_id, he, zero_comp]

end TensorBoundaryHomologyLiftFiber
