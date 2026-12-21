/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.ExteriorPower.TwoTensorBasisSplit

/-!
# Ordered basis maps and the chosen degree-two splitting

A module map taking one basis to an order-embedded family in another
basis commutes with the ordered retraction and projection. The order
embedding is the precise compatibility used by the chosen upper-triangle
construction. It need not be surjective, and the basis index sets need
not be finite. The signed inclusion itself has arbitrary-map naturality.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uN uI uJ

namespace exteriorPower

open scoped TensorProduct

variable (R : Type uR) [CommRing R]
  {M : Type uM} [AddCommGroup M] [Module R M]
  {N : Type uN} [AddCommGroup N] [Module R N]
  {I : Type uI} [LinearOrder I] {J : Type uJ} [LinearOrder J]
  (b : Module.Basis I R M) (c : Module.Basis J R N)
  (e : I ↪o J) (f : M →ₗ[R] N) (hf : ∀ i, f (b i) = c (e i))

include e hf in
/-- An order-compatible basis map commutes with the chosen retractions.

\(P_c\circ(f\otimes f)=\wedge^2f\circ P_b\).

Source: derived here. -/
theorem twoTensorRetraction_ordered_naturality :
    (twoTensorRetraction R c).comp (TensorProduct.map f f) =
      (map 2 f).comp (twoTensorRetraction R b) := by
  apply (b.tensorProduct b).ext
  rintro ⟨i, j⟩
  rw [Module.Basis.tensorProduct_apply]
  change twoTensorRetraction R c (TensorProduct.map f f (b i ⊗ₜ[R] b j)) =
    map 2 f (twoTensorRetraction R b (b i ⊗ₜ[R] b j))
  rw [TensorProduct.map_tmul, hf i, hf j, twoTensorRetraction_basis,
    twoTensorRetraction_basis]
  by_cases hij : i < j
  · have he : e i < e j := e.strictMono hij
    simp only [hij, he, if_true]
    have h := LinearMap.congr_fun (twoTensorWedge_naturality R M f) (b i ⊗ₜ[R] b j)
    simpa only [LinearMap.comp_apply, TensorProduct.map_tmul, hf i, hf j] using h.symm
  · have he : ¬ e i < e j := by
      intro h
      exact hij (e.lt_iff_lt.mp h)
    simp only [hij, he, if_false, map_zero]

include e hf in
/-- The ordered tensor-square projections commute with an order-compatible basis map.

\((f\otimes f)\circ Q_b=Q_c\circ(f\otimes f)\).

Source: derived here. -/
theorem twoTensorProjection_ordered_naturality :
    (TensorProduct.map f f).comp (twoTensorProjection R b) =
      (twoTensorProjection R c).comp (TensorProduct.map f f) := by
  change (TensorProduct.map f f).comp
      ((twoTensorUnshuffle R M).comp (twoTensorRetraction R b)) =
    ((twoTensorUnshuffle R N).comp (twoTensorRetraction R c)).comp
      (TensorProduct.map f f)
  calc
    (TensorProduct.map f f).comp
        ((twoTensorUnshuffle R M).comp (twoTensorRetraction R b)) =
        ((TensorProduct.map f f).comp (twoTensorUnshuffle R M)).comp
          (twoTensorRetraction R b) := rfl
    _ = ((twoTensorUnshuffle R N).comp (map 2 f)).comp
          (twoTensorRetraction R b) := by rw [twoTensorUnshuffle_naturality]
    _ = (twoTensorUnshuffle R N).comp
          ((map 2 f).comp (twoTensorRetraction R b)) := rfl
    _ = (twoTensorUnshuffle R N).comp
          ((twoTensorRetraction R c).comp (TensorProduct.map f f)) := by
            rw [← twoTensorRetraction_ordered_naturality R b c e f hf]
    _ = ((twoTensorUnshuffle R N).comp (twoTensorRetraction R c)).comp
          (TensorProduct.map f f) := rfl

include e hf in
/-- An order-compatible basis map carries the complementary kernel into its target kernel.

\(P_b t=0\Longrightarrow P_c((f\otimes f)t)=0\).

Source: derived here. -/
theorem map_mem_ker_twoTensorRetraction {t : M ⊗[R] M}
    (ht : t ∈ LinearMap.ker (twoTensorRetraction R b)) :
    TensorProduct.map f f t ∈ LinearMap.ker (twoTensorRetraction R c) := by
  change twoTensorRetraction R b t = 0 at ht
  change twoTensorRetraction R c (TensorProduct.map f f t) = 0
  have h := LinearMap.congr_fun (twoTensorRetraction_ordered_naturality R b c e f hf) t
  change twoTensorRetraction R c (TensorProduct.map f f t) =
    map 2 f (twoTensorRetraction R b t) at h
  rw [ht, map_zero] at h
  exact h

end exteriorPower
