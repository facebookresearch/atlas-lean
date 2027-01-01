/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Product
public import Mathlib.RingTheory.Finiteness.Projective
public import MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants
public import MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminantsCanonicalEvaluation.FiniteFrames
public import MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminantsCanonicalEvaluation.ProductMap

/-!
# The product determinant isomorphism

Over a commutative ring, the ordered determinant wedge map for a product is surjective if the
second factor is finite projective and the first determinant is invertible. For finite
projective factors with projective determinant sources, this gives the normalized exact
determinant isomorphisms for product projections of shifted subset terms.
-/

set_option autoImplicit false
@[expose] public noncomputable section

section

namespace MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction
open ExteriorAlgebra
open scoped TensorProduct
variable {R : Type} [CommRing R]

variable {A B : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

/-- Contract the second tensor factor by a scalar-valued linear functional. -/
def coeff (f : Module.Dual R B) : A ⊗[R] B →ₗ[R] A :=
  (TensorProduct.rid R A).toLinearMap.comp (f.lTensor A)

private theorem coeff_tmul (f : Module.Dual R B) (x : A) (y : B) : coeff f (x ⊗ₜ[R] y) =
    f y • x := rfl

/-- If all contractions land in a submodule, a tensor with finite projective second factor lifts
to the tensor of that submodule. -/
theorem lift_left_submodule (K : Submodule R A) [Module.Finite R B] [Module.Projective R B]
    (z : A ⊗[R] B) (h : ∀ f : Module.Dual R B, coeff f z ∈ K) :
    ∃ w : K ⊗[R] B, K.subtype.rTensor B w = z := by
  obtain ⟨n, v, l, hl⟩ := exists_frame R B
  refine ⟨∑ i, (⟨coeff (l i) z, h _⟩ : K) ⊗ₜ[R] v i, ?_⟩
  simp only [map_sum, LinearMap.rTensor_tmul, Submodule.subtype_apply]
  clear h
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp_rw [coeff_tmul, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum, hl]
  | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, hx, hy]

private theorem coeff_rTensor (f : A →ₗ[R] A) (l : Module.Dual R B) (z : A ⊗[R] B) :
    coeff l (f.rTensor B z) = f (coeff l z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [coeff_tmul]
  | add x y hx hy => simp [hx, hy]

/-- A tensor killed by a family of left-factor actions lifts through a submodule containing their
joint kernel when the other factor is finite projective. -/
theorem lift_left_kernel {ι : Type} (F : ι → A →ₗ[R] A) (K : Submodule R A)
    (hK : ∀ x, (∀ i, F i x = 0) → x ∈ K) [Module.Finite R B] [Module.Projective R B]
    (z : A ⊗[R] B) (hz : ∀ i, (F i).rTensor B z = 0) : ∃ w : K ⊗[R] B, K.subtype.rTensor B w =
      z := by
  apply lift_left_submodule K z
  intro f
  exact hK _ fun i ↦ by rw [← coeff_rTensor, hz i, map_zero]

/-- A tensor killed by a family of right-factor actions lifts through a submodule containing their
joint kernel when the other factor is finite projective. -/
theorem lift_right_kernel {ι : Type} (F : ι → B →ₗ[R] B) (K : Submodule R B)
    (hK : ∀ x, (∀ i, F i x = 0) → x ∈ K) [Module.Finite R A] [Module.Projective R A]
    (z : A ⊗[R] B) (hz : ∀ i, (F i).lTensor A z = 0) : ∃ w : A ⊗[R] K, K.subtype.lTensor A w =
      z := by
  obtain ⟨w, hw⟩ := lift_left_kernel F K hK (TensorProduct.comm R A B z) (fun i ↦ by rw
    [LinearMap.rTensor_comm, hz, map_zero])
  refine ⟨TensorProduct.comm R K A w, ?_⟩
  apply (TensorProduct.comm R A B).injective
  rw [← hw]
  clear hw hz
  induction w using TensorProduct.inductionOn with
  | tmul => simp
  | add _ _ hx hy => simp [hx, hy]

end MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction

end

section

namespace MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction
open CategoryTheory MathlibExt.AlgebraicGeometry BoundedProjectiveDeterminants
    CanonicalKoszulDeterminants
open ProjectiveDeterminantModules ExteriorAlgebra
open scoped TensorProduct
variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The exterior algebra of a finite projective module is finite projective as a module. -/
theorem ext_projective_finite (B : Type) [AddCommGroup B] [Module R B]
    [Module.Finite R B] [Module.Projective R B] :
    Module.Projective R (ExteriorAlgebra R B) ∧ Module.Finite R (ExteriorAlgebra R B) := by
  obtain ⟨n, f, g, _, _, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R B
  let b := (Pi.basisFun R (Fin n)).ExteriorAlgebra
  have free := Module.Free.of_basis b
  have finite := Module.Finite.of_basis b
  have eq : (ExteriorAlgebra.map f).toLinearMap.comp (ExteriorAlgebra.map g).toLinearMap =
      LinearMap.id := by
    apply LinearMap.ext
    intro a
    change (ExteriorAlgebra.map f) (ExteriorAlgebra.map g a) = a
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hfg, ExteriorAlgebra.map_id]
    rfl
  exact ⟨Module.Projective.of_split _ _ eq, Module.Finite.of_surjective _
    (LinearMap.surjective_of_comp_eq_id _ _ eq)⟩

/-- The linear equivalence from the tensor of the exterior algebras to the exterior algebra of the
product, with the first factor wedged first. -/
def exteriorProd : ExteriorAlgebra R M ⊗[R] ExteriorAlgebra R N ≃ₗ[R] ExteriorAlgebra R
    (M × N) :=
  (GradedTensorProduct.of R (fun i : ℕ ↦ ⋀[R]^i M) (fun j : ℕ ↦ ⋀[R]^j N)) ≪≫ₗ
    (ExteriorAlgebra.prodEquivTensor R M N).symm.toLinearEquiv

/-- The exterior product equivalence sends a simple tensor to the product of the two exterior
inclusions. -/
theorem exteriorProd_tmul (x : ExteriorAlgebra R M) (y : ExteriorAlgebra R N) :
    exteriorProd (x ⊗ₜ[R] y) = ExteriorAlgebra.map (LinearMap.inl R M N) x *
      ExteriorAlgebra.map (LinearMap.inr R M N) y := rfl

/-- Left multiplication by a vector in the first module corresponds to left exterior
multiplication in the product module. -/
theorem exteriorProd_left (m : M) (z : ExteriorAlgebra R M ⊗[R] ExteriorAlgebra R N) :
    exteriorProd ((LinearMap.mulLeft R (ι R m)).rTensor _ z) = ι R (m, (0 : N)) * exteriorProd
      z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [exteriorProd_tmul, mul_assoc]
  | add _ _ hx hy => simp [hx, hy, mul_add]

/-- Right multiplication by a vector in the second module corresponds to right exterior
multiplication in the product module. -/
theorem exteriorProd_right (n : N) (z : ExteriorAlgebra R M ⊗[R] ExteriorAlgebra R N) :
    exteriorProd ((LinearMap.mulRight R (ι R n)).lTensor _ z) = exteriorProd z * ι R
      ((0 : M), n) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [exteriorProd_tmul, mul_assoc]
  | add _ _ hx hy => simp [hx, hy, add_mul]

/-- The product wedge map is surjective when the second module is finite projective and the first
determinant is invertible. -/
theorem productMap_surjective [Module.Finite R N] [Module.Projective R N]
    [Module.Invertible R (determinantModule R M)] :
    Function.Surjective (productMap (R := R) (M := M) (N := N)) := by
  obtain ⟨proj, fin⟩ := ext_projective_finite (R := R) N
  intro x
  let E := exteriorProd (R := R) (M := M) (N := N)
  let z := E.symm x.val
  let F (m : M) := LinearMap.mulLeft R (ι R m)
  let G (n : N) := LinearMap.mulRight R (ι R n)
  have hL (m : M) : (F m).rTensor _ z = 0 := by
    apply E.injective
    rw [map_zero, exteriorProd_left]
    have hx := x.property
    simp only [determinantSubmodule, Submodule.mem_iInf, LinearMap.mem_ker] at hx
    change ι R (m, (0 : N)) * E (E.symm x.val) = 0
    rw [E.apply_symm_apply]
    exact hx _
  have hR (n : N) : (G n).lTensor _ z = 0 := by
    apply E.injective
    rw [map_zero, exteriorProd_right]
    change E (E.symm x.val) * ι R ((0 : M), n) = 0
    rw [E.apply_symm_apply]
    exact (mem_iff_ann_right (a := x.val)).mp x.property _
  let K := determinantSubmodule R M
  let L := determinantSubmodule R N
  obtain ⟨w, hw⟩ := lift_left_kernel F K (fun a ha ↦ by
    simpa only [K, determinantSubmodule, Submodule.mem_iInf, LinearMap.mem_ker] using ha) z hL
  obtain ⟨u, hu⟩ := lift_right_kernel G L (fun a ↦ (mem_iff_ann_right (a := a)).mpr) w (fun n ↦ by
    apply Module.Flat.rTensor_preserves_injective_linearMap K.subtype K.subtype_injective
      (M := ExteriorAlgebra R N)
    rw [map_zero]
    have he := (LinearMap.rTensor_comp_lTensor K K.subtype (G n)).trans
      (LinearMap.lTensor_comp_rTensor K K.subtype (G n)).symm
    exact (DFunLike.congr_fun he w).trans ((congrArg ((G n).lTensor _) hw).trans (hR n)))
  refine ⟨u, Subtype.ext ?_⟩
  have hex (u : K ⊗[R] L) : (productMap u).val = E (K.subtype.rTensor _ (L.subtype.lTensor _
      u)) := by
    induction u using TensorProduct.inductionOn with
    | tmul a b =>
      rw [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
      simpa only [exteriorProd_tmul, E, Submodule.subtype_apply] using productMap_normalized a b
        (ExteriorAlgebra.map (LinearMap.inr R M N) b.val) (by simp [← AlgHom.comp_apply,
          ExteriorAlgebra.map_comp_map])
    | add a b ha hb => simp only [map_add, Submodule.coe_add, ha, hb]
  rw [hex, hu, hw]
  exact E.apply_symm_apply _

/-- Normalized exact determinant comparisons for the product projections of all ordered lists of
shifted subset terms. -/
def exactSources (R : Type) [CommRing R] [P : ProjectiveSources R] {m : ℕ}
    (Q : Finset (Fin m) → Complex R) : SumExactSources R Q where
  exact i t ss := by
    let A := (Q t).cochain.X (i - subsetDegree t)
    have inv := P.invertible A inferInstance inferInstance
    exact exactOfProductSurjective A (sumTerms R Q i ss) productMap_surjective

end MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction

end
