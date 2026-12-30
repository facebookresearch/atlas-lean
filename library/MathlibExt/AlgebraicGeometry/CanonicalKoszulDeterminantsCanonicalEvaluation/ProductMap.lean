/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants

/-!
# The wedge map for the product projection

Over a commutative ring, the ordered wedge of two determinant elements is a determinant element
of the product module, independent of the chosen exterior lift of the quotient factor. For
finite projective factors with projective determinant sources, surjectivity of this wedge map
implies the normalized exact determinant comparison for the product projection.
-/

set_option autoImplicit false
@[expose] public noncomputable section

section

namespace MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction
open MathlibExt.AlgebraicGeometry ProjectiveDeterminantModules ExteriorAlgebra
open scoped TensorProduct
variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The exterior algebra endomorphism induced by negating every degree-one generator. -/
abbrev parity := ExteriorAlgebra.map (-LinearMap.id : M →ₗ[R] M)

/-- Moving a vector from right to left across an exterior element applies parity to that element.
-/
theorem move_vector (a : ExteriorAlgebra R M) (m : M) :
    a * ι R m = ι R m * parity a := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commutes r _
  | ι x =>
    rw [ExteriorAlgebra.map_apply_ι]
    simpa using eq_neg_of_add_eq_zero_left (ι_add_mul_swap x m)
  | mul a b ha hb => rw [map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | add a b ha hb => rw [map_add, add_mul, mul_add, ha, hb]

/-- A vector annihilates a determinant element by left exterior multiplication. -/
theorem ann_left (x : determinantModule R M) (m : M) : ι R m * x.val = 0 := by
  have hx := x.property
  simp only [determinantSubmodule, Submodule.mem_iInf, LinearMap.mem_ker] at hx
  exact hx m

private theorem ann_right (x : determinantModule R M) (m : M) : x.val * ι R m = 0 := by
  rw [move_vector]
  have hz := congrArg (parity (M := M)) (ann_left x m)
  simpa [parity] using hz

private theorem embed_mul_vector (f : M →ₗ[R] N) (x : determinantModule R M) (m : M) :
    ExteriorAlgebra.map f x.val * ι R (f m) = 0 := by
  simpa using congrArg (ExteriorAlgebra.map f) (ann_right x m)

/-- The image of a vector left-annihilates the exterior image of a determinant element under any
linear map. -/
theorem vector_embed_mul (f : M →ₗ[R] N) (x : determinantModule R M) (m : M) :
    ι R (f m) * ExteriorAlgebra.map f x.val = 0 := by
  simpa using congrArg (ExteriorAlgebra.map f) (ann_left x m)

/-- Moving a vector from left to right across an exterior element applies parity to that element.
-/
theorem move_vector' (a : ExteriorAlgebra R M) (m : M) :
    ι R m * a = parity a * ι R m := by
  have H : parity (parity a) = a := by
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
    simp
  exact (H ▸ move_vector (parity a) m).symm

/-- Wedging the two included determinant elements in order gives a determinant element of the
product module. -/
theorem pair_mem (x : determinantModule R M) (y : determinantModule R N) :
    ExteriorAlgebra.map (LinearMap.inl R M N) x.val * ExteriorAlgebra.map (LinearMap.inr R M
      N) y.val ∈
      determinantSubmodule R (M × N) := by
  simp only [determinantSubmodule, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.mulLeft_apply]
  rintro ⟨m, n⟩
  rw [show (m, n) = LinearMap.inl R M N m + LinearMap.inr R M N n by simp, map_add, add_mul,
    ← mul_assoc, vector_embed_mul, zero_mul, zero_add, ← mul_assoc, move_vector', mul_assoc,
    vector_embed_mul, mul_zero]

/-- Multiply exterior images of the two ordered determinant factors in the exterior algebra of the
product module. -/
abbrev productMapAux :=
  (LinearMap.mul' R (ExteriorAlgebra R (M × N))).comp <| TensorProduct.map
    ((ExteriorAlgebra.map (LinearMap.inl R M N)).toLinearMap.comp (determinantSubmodule R
      M).subtype)
    ((ExteriorAlgebra.map (LinearMap.inr R M N)).toLinearMap.comp (determinantSubmodule R
      N).subtype)

/-- The ordered wedge map on the determinant modules of the two product factors. -/
def productMap : determinantModule R M ⊗[R] determinantModule R N →ₗ[R] determinantModule R
    (M × N) :=
  productMapAux.codRestrict _ (fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul x y => exact pair_mem x y
    | add x y hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy)

private theorem replace_lift_aux (x : determinantModule R M) (z a : ExteriorAlgebra R (M × N)) :
    ExteriorAlgebra.map (LinearMap.inl R M N) x.val * a * z =
      ExteriorAlgebra.map (LinearMap.inl R M N) x.val * a *
        ExteriorAlgebra.map (LinearMap.inr R M N) (ExteriorAlgebra.map (LinearMap.snd R M N)
          z) := by
  let X := ExteriorAlgebra.map (LinearMap.inl R M N) x.val
  let π := ExteriorAlgebra.map (LinearMap.snd R M N)
  let j := ExteriorAlgebra.map (LinearMap.inr R M N)
  change X * a * z = X * a * j (π z)
  induction z using ExteriorAlgebra.induction generalizing a with
  | algebraMap r => rw [π.commutes, j.commutes]
  | ι u =>
    obtain ⟨m, n⟩ := u
    have hu : (m, n) = LinearMap.inl R M N m + LinearMap.inr R M N n := by simp
    have hm : X * a * ι R (LinearMap.inl R M N m) = 0 := by
      rw [mul_assoc, move_vector a, ← mul_assoc, embed_mul_vector, zero_mul]
    have hn : j (π (ι R (m, n))) = ι R (LinearMap.inr R M N n) := by simp [j, π]
    rw [hn]
    conv_lhs => rw [hu, map_add, mul_add, hm, zero_add]
  | add u v hu hv => rw [map_add, map_add, mul_add, mul_add, hu a, hv a]
  | mul u v hu hv =>
    calc
      X * a * (u * v) = X * a * j (π u) * v := by rw [← mul_assoc, hu a]
      _ = X * (a * j (π u)) * j (π v) := by rw [mul_assoc X a, hv]
      _ = _ := by simp [mul_assoc]

/-- Wedging a kernel determinant with a lift depends only on the exterior projection of that lift
to the second factor. -/
theorem productMap_normalized (x : determinantModule R M) (y : determinantModule R N)
    (z : ExteriorAlgebra R (M × N)) (hz : ExteriorAlgebra.map (LinearMap.snd R M N) z = y.val) :
    (productMap (x ⊗ₜ[R] y)).val = ExteriorAlgebra.map (LinearMap.inl R M N) x.val * z := by
  simpa [productMap, productMapAux, hz] using (replace_lift_aux x z 1).symm

/-- The exterior annihilator defining the determinant is also the annihilator for multiplication
by all vectors on the right. -/
theorem mem_iff_ann_right {a : ExteriorAlgebra R M} : a ∈ determinantSubmodule R M ↔ ∀ m : M,
    a * ι R m = 0 := by
  refine ⟨fun ha ↦ ann_right ⟨a, ha⟩, ?_⟩
  intro ha
  simp only [determinantSubmodule, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.mulLeft_apply]
  intro m
  rw [move_vector']
  simpa [parity] using congrArg (parity (M := M)) (ha m)

end MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction

end

section

namespace MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction
open CategoryTheory MathlibExt.AlgebraicGeometry BoundedProjectiveDeterminants
    CanonicalKoszulDeterminants
open ProjectiveDeterminantModules
open scoped TensorProduct

variable {R : Type} [CommRing R] [P : ProjectiveSources R] (M N : ModuleCat.{0} R)
  [Module.Finite R M] [Module.Projective R M] [Module.Finite R N] [Module.Projective R N]

/-- A surjective ordered product wedge between the invertible determinant lines gives the
normalized exact determinant comparison. -/
def exactOfProductSurjective (h : Function.Surjective (productMap (R := R) (M := M) (N := N))) :
    ShortExactDeterminant (LinearMap.snd R M N) (sndSurjective R M N) := by
  have hM := P.invertible M inferInstance inferInstance
  have hN := P.invertible N inferInstance inferInstance
  have hMN := P.invertible (ModuleCat.of R (M × N)) inferInstance inferInstance
  let e := fstKernelEquiv R M N
  let k := determinantEquiv e
  let u := k.symm.rTensor (determinantModule R N)
  let v := LinearEquiv.ofBijective productMap (Module.Invertible.bijective_of_surjective h)
  refine ⟨u.trans v, ?_⟩
  intro x y z hz
  obtain ⟨x, rfl⟩ := k.surjective x
  change (v (u (k x ⊗ₜ[R] y))).val = _
  have hv : u (k x ⊗ₜ[R] y) = x ⊗ₜ[R] y := by simp [u]
  rw [hv]
  change (productMap (x ⊗ₜ[R] y)).val = _
  rw [productMap_normalized x y z hz]
  congr 1
  change _ = ExteriorAlgebra.map _ (ExteriorAlgebra.map e.toLinearMap x.val)
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  rfl

end MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction

end
