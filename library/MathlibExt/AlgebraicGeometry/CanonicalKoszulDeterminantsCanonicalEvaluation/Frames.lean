/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants

/-!
# Generators and coordinates for lines

A generator of a module over a commutative ring and its normalized coordinate form a frame.
Frames transport across linear isomorphisms, duals and tensor products. A linear isomorphism
matching two generators is unchanged when both frames change by the same unit.
-/

set_option autoImplicit false
@[expose] public noncomputable section

section

open CategoryTheory MathlibExt.AlgebraicGeometry
open scoped TensorProduct
namespace MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction

variable {R : Type} [CommRing R]

/-- A generator of a line with its normalized scalar coordinate. -/
structure Frame (L : ModuleCat.{0} R) where
  /-- The chosen generator. -/
  vec : L
  /-- The scalar coordinate in the chosen generator. -/
  coord : Module.Dual R L
  /-- The coordinate of the generator is one. -/
  one : coord vec = 1
  /-- Every element is its coordinate times the generator. -/
  gen : ∀ x, coord x • vec = x

namespace Frame
variable {L P : ModuleCat.{0} R}

/-- On an invertible module, a vector and a functional pairing to one form a frame. -/
def ofLine [Module.Invertible R L] (v : L) (f : Module.Dual R L) (hf : f v = 1) : Frame L :=
  ⟨v, f, hf, fun x ↦ by
    let q := TensorProduct.lift (f.smulRight (LinearMap.id : L →ₗ[R] _))
    simpa [q, hf] using congrArg q (Module.Invertible.tmul_comm (m₁ := x) (m₂ := v))⟩

/-- The unit obtained by expressing the second frame generator in the first frame. -/
def ratio (a b : Frame L) : Rˣ where
  val := a.coord b.vec
  inv := b.coord a.vec
  val_inv := by simpa [mul_comm] using congrArg b.coord (a.gen b.vec) |>.trans b.one
  inv_val := by simpa [mul_comm] using congrArg a.coord (b.gen a.vec) |>.trans a.one

/-- The linear equivalence between framed modules taking the first generator to the second. -/
def iso (a : Frame L) (b : Frame P) : L ≃ₗ[R] P :=
  LinearEquiv.ofLinearMap (a.coord.smulRight b.vec) (b.coord.smulRight a.vec)
    (LinearMap.ext fun x ↦ by simp [a.one, b.gen]) (LinearMap.ext fun x ↦ by simp [b.one, a.gen])

/-- The scalar frame with generator one and identity coordinate. -/
def unit (R : Type) [CommRing R] : Frame (ModuleCat.of R R) :=
  ⟨1, LinearMap.id, rfl, fun _ ↦ mul_one _⟩

/-- Transport a frame through a module-category isomorphism. -/
def map (e : L ≅ P) (a : Frame L) : Frame P where
  vec := e.hom a.vec
  coord := a.coord.comp e.inv.hom
  one := by simp [a.one]
  gen x := by simp [← map_smul, a.gen]

/-- The dual frame has the original coordinate as generator and evaluation on the original vector
as coordinate. -/
def dual (a : Frame L) : Frame (ModuleCat.of R (Module.Dual R L)) where
  vec := a.coord
  coord := CanonicalKoszulDeterminants.dualCoordinate R a.vec
  one := a.one
  gen f := by
    ext x
    simpa [CanonicalKoszulDeterminants.dualCoordinate, mul_comm] using congrArg f (a.gen x)

/-- The tensor frame has the pure tensor of the generators and the tensor product coordinate. -/
def tensor (a : Frame L) (b : Frame P) : Frame (ModuleCat.of R (L ⊗[R] P)) where
  vec := a.vec ⊗ₜ[R] b.vec
  coord := TensorProduct.lift (a.coord.smulRight b.coord)
  one := by change a.coord a.vec * b.coord b.vec = 1; rw [a.one, b.one, one_mul]
  gen x := by
    induction x using TensorProduct.inductionOn with
    | tmul v w =>
      change (a.coord v * b.coord w) • (a.vec ⊗ₜ[R] b.vec) = v ⊗ₜ[R] w
      rw [mul_smul, ← TensorProduct.tmul_smul, TensorProduct.smul_tmul', a.gen, b.gen]
    | add x y hx hy => simp only [map_add, add_smul, hx, hy]

/-- Transporting two frames along the same isomorphism leaves their ratio unchanged. -/
@[simp] theorem ratio_map (e : L ≅ P) (a b : Frame L) : ratio (map e a) (map e b) = ratio a b := by
  apply Units.ext
  change a.coord (e.inv (e.hom b.vec)) = _
  rw [Iso.hom_inv_id_apply]
  rfl

/-- Dualizing two frames inverts their ratio. -/
@[simp] theorem ratio_dual (a b : Frame L) : ratio a.dual b.dual = (ratio a b)⁻¹ := rfl

/-- The ratio of tensor frames is the product of the two factor ratios. -/
@[simp] theorem ratio_tensor (a a' : Frame L) (b b' : Frame P) :
    ratio (a.tensor b) (a'.tensor b') = ratio a a' * ratio b b' := by apply Units.ext; rfl

/-- The ratio of a frame to itself is one. -/
@[simp] theorem ratio_self (a : Frame L) : ratio a a = 1 := Units.ext a.one

/-- Two generator-normalized isomorphisms agree when the changes of domain and codomain frames
have the same ratio. -/
theorem iso_eq_of_ratio {a a' : Frame L} {b b' : Frame P} (h : ratio a a' = ratio b b') :
    a.iso b = a'.iso b' := by
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.ext
  intro x
  have hv : a.iso b a'.vec = b'.vec := by
    change a.coord a'.vec • b.vec = _
    rw [show a.coord a'.vec = b.coord b'.vec from congrArg Units.val h, b.gen]
  conv_lhs => rw [← a'.gen x, LinearEquiv.coe_toLinearMap, map_smul, hv]
  rfl

end Frame
end MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction

end

section

namespace MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction

/-- A linear functional taking value one on a frame generator is the frame coordinate. -/
theorem Frame.coord_unique {K : Type} [CommRing K] {M : ModuleCat.{0} K} (a : Frame M)
    (f : Module.Dual K M) (hf : f a.vec = 1) : f = a.coord := by
  ext1 x
  simpa [hf] using (congrArg f (a.gen x)).symm

end MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction

end
