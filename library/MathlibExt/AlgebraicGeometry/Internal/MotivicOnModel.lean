/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicFibreEmbedding

/-!
# Equations of the cubic on field-valued points

Record the equations in the receiving field. An affine solution of `OnModel` with transcendental
first coordinate induces an embedding of the cubic field.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic

open WeierstrassCurve IntermediateField Elliptic

variable {k K F : Type} [Field k] [Field K] [Field F] {a : k} {x y : K}

/-- The affine equation in the scaled coordinates. -/
def OnModel (a x y : K) : Prop :=
  y ^ 2 + (1 + a) * x * y + a ^ 2 * y - (x ^ 3 + a * x ^ 2) = 0

/-- The equation is preserved by a field map. -/
theorem OnModel.map {a : K} (h : OnModel a x y) (f : K →+* F) : OnModel (f a) (f x) (f y) := by
  simpa only [OnModel, map_sub, map_mul, map_add, map_one, map_pow, map_zero] using
    congrArg f (show y ^ 2 + (1 + a) * x * y + a ^ 2 * y - (x ^ 3 + a * x ^ 2) = 0 from h)

/-- The weight polynomial commutes with arbitrary embeddings. -/
theorem weight_map (f : K →+* F) (a x y : K) :
    f (weight a x y) = weight (f a) (f x) (f y) := by
  simp only [weight, map_mul, map_pow, map_add, map_sub, map_one]

variable [Algebra k K]

/-- The scaled equation is the equation of the base-changed Weierstrass model. -/
theorem on_model_iff :
    ((model a).baseChange K).toAffine.Equation x y ↔ OnModel (algebraMap k K a) x y := by
  rw [Affine.equation_iff']
  let i := algebraMap k K
  change y ^ 2 + i (1 + a) * x * y + i (a ^ 2) * y -
    (x ^ 3 + i a * x ^ 2 + i 0 * x + i 0) = 0 ↔ _
  rw [map_add, map_one, map_pow, map_zero, zero_mul, add_zero, add_zero]
  rfl

/-- The coordinates of the image of the generic point satisfy the equation. -/
theorem image_model (i : CubicField a →ₐ[k] K) :
    OnModel (algebraMap k K a) (i (Xf (model a))) (i (Yf (model a))) :=
  on_model_iff.mp (Affine.Equation.baseChange (W := (model a).toAffine) i
    (WeierstrassCurve.Affine.generic_equation (model a) k))

/-- The image of the normalised weight `w a` is the weight polynomial in the two image coordinates
divided by `algebraMap k K a`. -/
theorem image_weight (i : CubicField a →ₐ[k] K) :
    i (w a) = weight (algebraMap k K a) (i (Xf (model a))) (i (Yf (model a))) /
      algebraMap k K a := by
  change i (weight (algebraMap k (CubicField a) a) (Xf (model a)) (Yf (model a)) /
    algebraMap k (CubicField a) a) = _
  rw [map_div₀, i.commutes]
  have h := weight_map i.toRingHom (algebraMap k (CubicField a) a) (Xf (model a)) (Yf (model a))
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, i.commutes] at h
  rw [h]

/-- An affine solution of `OnModel` with transcendental first coordinate induces an embedding of
the cubic field. -/
theorem map_of_model (he : OnModel (algebraMap k K a) x y) (hx : Transcendental k x) :
    ∃ i : CubicField a →ₐ[k] K, i (Xf (model a)) = x ∧ i (Yf (model a)) = y :=
  field_map (model a) hx (on_model_iff.mpr he)

/-- A subfield of `K` containing the image of `k` and the images of both generic coordinates
under `i : CubicField a →ₐ[k] K` contains the image of `i`. -/
theorem contains_model (L : IntermediateField k K) (i : CubicField a →ₐ[k] K)
    (hx : i (Xf (model a)) ∈ L) (hy : i (Yf (model a)) ∈ L) : ∀ z, i z ∈ L := by
  let M := L.comap i
  have h := generated (model a) M M.algebraMap_mem hx hy
  exact fun z => show z ∈ M from h.symm ▸ mem_top

/-- Generation with the coefficient field expressed by its image in the receiving field. -/
theorem Surface.generate {B : Type} [Field B] [Algebra k B] {i : B →ₐ[k] K} {t u : K}
    (h : Surface i t u) (L : IntermediateField k K) (hc : ∀ b, i b ∈ L) (ht : t ∈ L)
    (hu : u ∈ L) : L = ⊤ := by
  let alg := i.toRingHom.toAlgebra
  let M : IntermediateField B K := {
    carrier := L
    zero_mem' := L.zero_mem
    one_mem' := L.one_mem
    add_mem' := L.add_mem
    mul_mem' := L.mul_mem
    inv_mem' := fun _ h => L.inv_mem h
    algebraMap_mem' := hc }
  have he := h.2 M ht hu
  exact top_unique (fun z _ => show z ∈ M from he.symm ▸ mem_top)

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic
