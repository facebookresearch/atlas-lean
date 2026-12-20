/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.ExteriorPower.TwoTensorWedge
public import MathlibExt.LinearAlgebra.ExteriorPower.TwoUnshuffle
public import Mathlib.Tactic.Abel

/-!
# Composition and range of the signed degree-two tensor inclusion

Wedge multiplication followed by signed unshuffle is identity minus the
ordinary tensor flip. The reverse composite is multiplication by two,
and the flip negates the signed inclusion. Surjectivity of wedge
multiplication identifies its signed image with the range of identity
minus flip. These statements do not require a basis or division by two.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM

namespace exteriorPower

open scoped TensorProduct

variable (R : Type uR) [CommRing R]
  (M : Type uM) [AddCommGroup M] [Module R M]

/-- Reversing the two factors negates their wedge product.

\(\mu(y\otimes x)=-\mu(x\otimes y)\).

Source: derived here. -/
theorem twoTensorWedge_swap (x y : M) :
    twoTensorWedge R M (y ⊗ₜ[R] x) = -twoTensorWedge R M (x ⊗ₜ[R] y) := by
  have hv : (![x, y] : Fin 2 → M) ∘ Equiv.swap 0 1 = ![y, x] := by
    funext i
    fin_cases i <;> simp
  have h := (ιMulti R 2 (M := M)).map_swap ![x, y] (by decide : (0 : Fin 2) ≠ 1)
  rw [hv] at h
  simpa only [twoTensorWedge_tmul] using h

/-- A repeated vector has zero wedge product.

\(\mu(x\otimes x)=0\).

Source: derived here. -/
theorem twoTensorWedge_self (x : M) : twoTensorWedge R M (x ⊗ₜ[R] x) = 0 := by
  rw [twoTensorWedge_tmul]
  exact (ιMulti R 2 (M := M)).map_eq_zero_of_eq ![x, x]
    (by rfl) (by decide : (0 : Fin 2) ≠ 1)

/-- Signed unshuffle after wedge multiplication is identity minus the tensor flip.

\(\delta\circ\mu=1-\tau\).

Source: derived here. -/
theorem twoTensorUnshuffle_comp_wedge :
    (twoTensorUnshuffle R M).comp (twoTensorWedge R M) =
      LinearMap.id - (TensorProduct.comm R M M).toLinearMap := by
  apply LinearMap.ext
  intro z
  change twoTensorUnshuffle R M (twoTensorWedge R M z) =
    z - TensorProduct.comm R M M z
  refine TensorProduct.inductionOn z ?_ ?_
  · intro x y
    rw [twoTensorWedge_tmul, twoTensorUnshuffle_ιMulti, TensorProduct.comm_tmul]
  · intro x y hx hy
    simp only [map_add, hx, hy]
    abel

/-- The tensor flip negates every element in the signed exterior image.

\(\tau\circ\delta=-\delta\).

Source: derived here. -/
theorem comm_comp_twoTensorUnshuffle :
    (TensorProduct.comm R M M).toLinearMap.comp (twoTensorUnshuffle R M) =
      -twoTensorUnshuffle R M := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  change TensorProduct.comm R M M (twoTensorUnshuffle R M (ιMulti R 2 v)) =
    -twoTensorUnshuffle R M (ιMulti R 2 v)
  rw [twoTensorUnshuffle_ιMulti, map_sub, TensorProduct.comm_tmul,
    TensorProduct.comm_tmul]
  abel

/-- Wedge multiplication after signed unshuffle doubles the exterior element.

\(\mu\circ\delta=2\,1_{\wedge^2 M}\).

Source: derived here. -/
theorem twoTensorWedge_comp_unshuffle :
    (twoTensorWedge R M).comp (twoTensorUnshuffle R M) =
      (2 : R) • (LinearMap.id : ⋀[R]^2 M →ₗ[R] ⋀[R]^2 M) := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  change twoTensorWedge R M (twoTensorUnshuffle R M (ιMulti R 2 v)) =
    (2 : R) • ιMulti R 2 v
  have hswap : v ∘ Equiv.swap (0 : Fin 2) 1 = ![v 1, v 0] := by
    funext i
    fin_cases i <;> simp
  have hv : ![v 0, v 1] = v := by
    funext i
    fin_cases i <;> rfl
  have h := (ιMulti R 2 (M := M)).map_swap v (by decide : (0 : Fin 2) ≠ 1)
  rw [hswap] at h
  rw [twoTensorUnshuffle_ιMulti, map_sub, twoTensorWedge_tmul,
    twoTensorWedge_tmul, hv, h]
  simp only [sub_neg_eq_add, two_smul]

/-- The signed exterior image equals the range of identity minus the tensor flip.

\(\operatorname{im}\delta=\operatorname{im}(1-\tau)\).

Source: derived here. -/
theorem range_twoTensorUnshuffle :
    LinearMap.range (twoTensorUnshuffle R M) =
      LinearMap.range (LinearMap.id - (TensorProduct.comm R M M).toLinearMap) := by
  ext z
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨t, ht⟩ := twoTensorWedge_surjective R M a
    refine ⟨t, ?_⟩
    have h := LinearMap.congr_fun (twoTensorUnshuffle_comp_wedge R M) t
    change twoTensorUnshuffle R M (twoTensorWedge R M t) =
      (LinearMap.id - (TensorProduct.comm R M M).toLinearMap) t at h
    rw [ht] at h
    exact h.symm
  · rintro ⟨t, rfl⟩
    refine ⟨twoTensorWedge R M t, ?_⟩
    exact LinearMap.congr_fun (twoTensorUnshuffle_comp_wedge R M) t

/-- The signed exterior image is annihilated by identity plus the tensor flip.

\(\operatorname{im}\delta\subseteq\ker(1+\tau)\).

Source: derived here. -/
theorem range_twoTensorUnshuffle_le_ker_add_comm :
    LinearMap.range (twoTensorUnshuffle R M) ≤
      LinearMap.ker (LinearMap.id + (TensorProduct.comm R M M).toLinearMap) := by
  rintro z ⟨a, rfl⟩
  change twoTensorUnshuffle R M a +
    TensorProduct.comm R M M (twoTensorUnshuffle R M a) = 0
  have h := LinearMap.congr_fun (comm_comp_twoTensorUnshuffle R M) a
  change TensorProduct.comm R M M (twoTensorUnshuffle R M a) =
    -twoTensorUnshuffle R M a at h
  rw [h, add_neg_cancel]

end exteriorPower
