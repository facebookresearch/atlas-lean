/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.ExteriorPower.TwoTensorCoordinates
public import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Native exterior-basis coordinates of the signed tensor inclusion

The native exterior basis uses increasing two-element subsets and dual
determinants. Its coordinate at a subset is exactly the corresponding
ordered tensor coordinate after signed unshuffle. The determinant
normalization agrees with the signed generator formula, with coefficient
one and without division by two.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uI

namespace exteriorPower

open scoped TensorProduct

variable (R : Type uR) [CommRing R]
  {M : Type uM} [AddCommGroup M] [Module R M]
  {I : Type uI} [LinearOrder I] (b : Module.Basis I R M)

/-- An ordered tensor coordinate after signed inclusion is a native exterior-basis coordinate.

\(C_{s_0s_1}\circ\delta=(b^{\wedge2})_s^*\).

Source: derived here. -/
theorem tensorCoordinate_comp_unshuffle_eq_exteriorBasis
    (s : Set.powersetCard I 2) :
    ((b.tensorProduct b).coord
        (Set.powersetCard.ofFinEmbEquiv.symm s 0,
          Set.powersetCard.ofFinEmbEquiv.symm s 1)).comp (twoTensorUnshuffle R M) =
      (b.exteriorPower 2).coord s := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  change (b.tensorProduct b).repr (twoTensorUnshuffle R M (ιMulti R 2 v))
      (Set.powersetCard.ofFinEmbEquiv.symm s 0,
        Set.powersetCard.ofFinEmbEquiv.symm s 1) =
    (b.exteriorPower 2).repr (ιMulti R 2 v) s
  rw [twoTensorUnshuffle_coordinate_ιMulti, basis_repr_apply,
    ιMultiDual_apply_ιMulti, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Module.Basis.coord_apply, mul_comm]

/-- The two-element exterior coefficient equals the corresponding signed tensor coefficient.

\((b^{\wedge2})_s^*(a)=C_{s_0s_1}(\delta a)\).

Source: derived here. -/
theorem exteriorBasis_repr_eq_twoTensorUnshuffle_coordinate
    (a : ⋀[R]^2 M) (s : Set.powersetCard I 2) :
    (b.exteriorPower 2).repr a s =
      (b.tensorProduct b).repr (twoTensorUnshuffle R M a)
        (Set.powersetCard.ofFinEmbEquiv.symm s 0,
          Set.powersetCard.ofFinEmbEquiv.symm s 1) := by
  exact (LinearMap.congr_fun
    (tensorCoordinate_comp_unshuffle_eq_exteriorBasis R b s) a).symm

/-- A native exterior basis vector has its Kronecker coordinate after signed inclusion.

\(C_{s_0s_1}(\delta(b^{\wedge2}_t))=\mathbf1_{t=s}\).

Source: derived here. -/
theorem twoTensorUnshuffle_exteriorBasis_coordinate
    (s t : Set.powersetCard I 2) :
    (b.tensorProduct b).repr (twoTensorUnshuffle R M (b.exteriorPower 2 t))
      (Set.powersetCard.ofFinEmbEquiv.symm s 0,
        Set.powersetCard.ofFinEmbEquiv.symm s 1) = if t = s then 1 else 0 := by
  classical
  rw [← exteriorBasis_repr_eq_twoTensorUnshuffle_coordinate]
  simp only [Module.Basis.repr_self, Finsupp.single_apply]

/-- A native exterior basis vector has reversed signed coordinate minus one at its own subset.

\(C_{s_1s_0}(\delta(b^{\wedge2}_s))=-1\).

Source: derived here. -/
theorem twoTensorUnshuffle_exteriorBasis_reverse
    (s : Set.powersetCard I 2) :
    (b.tensorProduct b).repr (twoTensorUnshuffle R M (b.exteriorPower 2 s))
      (Set.powersetCard.ofFinEmbEquiv.symm s 1,
        Set.powersetCard.ofFinEmbEquiv.symm s 0) = -1 := by
  have h := twoTensorProjection_skew R b (twoTensorUnshuffle R M (b.exteriorPower 2 s))
    (Set.powersetCard.ofFinEmbEquiv.symm s 1)
    (Set.powersetCard.ofFinEmbEquiv.symm s 0)
  have hf := LinearMap.congr_fun (twoTensorProjection_comp_unshuffle R b)
    (b.exteriorPower 2 s)
  rw [hf, twoTensorUnshuffle_exteriorBasis_coordinate, if_pos rfl] at h
  calc
    (b.tensorProduct b).repr (twoTensorUnshuffle R M (b.exteriorPower 2 s))
        (Set.powersetCard.ofFinEmbEquiv.symm s 1,
          Set.powersetCard.ofFinEmbEquiv.symm s 0) =
        ((b.tensorProduct b).repr (twoTensorUnshuffle R M (b.exteriorPower 2 s))
          (Set.powersetCard.ofFinEmbEquiv.symm s 1,
            Set.powersetCard.ofFinEmbEquiv.symm s 0) + 1) - 1 := by
              rw [add_sub_cancel_right]
    _ = -1 := by rw [h, zero_sub]

/-- The ordered retraction has the upper tensor coefficients in the native exterior basis.

\((b^{\wedge2})_s^*(P_b t)=C_{s_0s_1}(t)\).

Source: derived here. -/
theorem exteriorBasis_repr_twoTensorRetraction
    (t : M ⊗[R] M) (s : Set.powersetCard I 2) :
    (b.exteriorPower 2).repr (twoTensorRetraction R b t) s =
      (b.tensorProduct b).repr t
        (Set.powersetCard.ofFinEmbEquiv.symm s 0,
          Set.powersetCard.ofFinEmbEquiv.symm s 1) := by
  have h : Set.powersetCard.ofFinEmbEquiv.symm s 0 <
      Set.powersetCard.ofFinEmbEquiv.symm s 1 :=
    (Set.powersetCard.ofFinEmbEquiv.symm s).strictMono (by decide : (0 : Fin 2) < 1)
  rw [exteriorBasis_repr_eq_twoTensorUnshuffle_coordinate]
  change (b.tensorProduct b).repr (twoTensorProjection R b t)
      (Set.powersetCard.ofFinEmbEquiv.symm s 0,
        Set.powersetCard.ofFinEmbEquiv.symm s 1) = _
  rw [twoTensorProjection_coordinate, if_pos h]

end exteriorPower
