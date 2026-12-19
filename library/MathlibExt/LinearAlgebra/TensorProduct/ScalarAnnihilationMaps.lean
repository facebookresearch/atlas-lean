/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.ScalarAnnihilation
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# Vanishing of tensor images from range annihilators

A tensor coefficient functor sends a linear map to zero when one scalar
annihilates the coefficient module and another annihilates the map's
range, provided a linear combination of those scalars is one. Factor the
map through its range and apply the tensor annihilation criterion there.
-/

@[expose] public section

set_option autoImplicit false

universe uR uM uN uP

namespace TensorProduct

open scoped TensorProduct

variable {R : Type uR} [CommSemiring R]
  {M : Type uM} [AddCommMonoid M] [Module R M]
  {N : Type uN} [AddCommMonoid N] [Module R N]
  {P : Type uP} [AddCommMonoid P] [Module R P]

/-- An annihilating scalar combination on the coefficient module and map range kills its tensor map.

\(aM=0,\ b\operatorname{im}f=0,\ ua+vb=1\ \Longrightarrow\ 1_M\otimes f=0\).

Source: derived here. -/
theorem map_eq_zero_of_annihilating_range (f : N →ₗ[R] P) (a b u v : R)
    (h : u * a + v * b = 1) (hM : ∀ m : M, a • m = 0) (hf : ∀ n : N, b • f n = 0) :
    TensorProduct.map (LinearMap.id : M →ₗ[R] M) f = 0 := by
  have hRange : ∀ y : LinearMap.range f, b • y = 0 := by
    intro y
    apply Subtype.ext
    obtain ⟨x, hx⟩ := y.property
    change b • (y : P) = 0
    rw [← hx]
    exact hf x
  apply LinearMap.ext
  intro z
  change TensorProduct.map (LinearMap.id : M →ₗ[R] M) f z = 0
  refine TensorProduct.inductionOn z ?_ ?_
  · intro m n
    rw [TensorProduct.map_tmul, LinearMap.id_apply]
    have e := TensorProduct.eq_zero_of_annihilating_combination a b u v h hM hRange
      (m ⊗ₜ[R] (⟨f n, ⟨n, rfl⟩⟩ : LinearMap.range f))
    have e' := congrArg
      (TensorProduct.map (LinearMap.id : M →ₗ[R] M) (LinearMap.range f).subtype) e
    simpa only [TensorProduct.map_tmul, LinearMap.id_apply, map_zero] using e'
  · intro x y hx hy
    rw [map_add, hx, hy, add_zero]

end TensorProduct

namespace ModuleCat

open CategoryTheory CategoryTheory.MonoidalCategory

variable {R : Type uR} [CommRing R]

/-- A range annihilator and coefficient annihilator force the mapped module morphism to zero.

\(aV=0,\ bf=0,\ ua+vb=1\ \Longrightarrow\ (V\otimes_R-)(f)=0\).

Source: derived here. -/
theorem tensorLeft_map_eq_zero_of_annihilating_range (V X Y : ModuleCat.{uR} R)
    (f : X ⟶ Y) (a b u v : R) (h : u * a + v * b = 1)
    (hV : ∀ x : V, a • x = 0) (hf : b • f = 0) : (tensorLeft V).map f = 0 := by
  have hf' : ∀ x : X, b • f x = 0 := by
    intro x
    have e := congrArg (fun q : X ⟶ Y => q x) hf
    change b • f x = 0 at e
    exact e
  apply ModuleCat.hom_ext
  change TensorProduct.map (LinearMap.id : V →ₗ[R] V) f.hom = 0
  exact TensorProduct.map_eq_zero_of_annihilating_range f.hom a b u v h hV hf'

end ModuleCat
