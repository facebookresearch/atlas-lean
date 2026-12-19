/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Equiv
public import Mathlib.CategoryTheory.Groupoid

/-!
# Morphisms of framed square-zero extensions

A morphism of framed extensions commutes with the projections and preserves the
identification of the kernels with the coefficient module. Such a morphism is
bijective: injectivity follows from the kernel framing, and surjectivity follows
by lifting the image in the base algebra and correcting the lift in the kernel.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace CommAlgCat.FramedSquareZeroExtension

variable {k : Type v} [CommRing k] {S : CommAlgCat.{u} k}
  {M : ModuleCat.{u} S}

/-- An algebra map over the base algebra that preserves the kernel framing. -/
structure Hom (e₁ e₂ : FramedSquareZeroExtension S M) where
  /-- The algebra map between the extending algebras. -/
  hom : e₁.E ⟶ e₂.E
  /-- Compatibility with the projections to the base algebra. -/
  comm : hom ≫ e₂.proj = e₁.proj
  /-- Compatibility with the prescribed identification of each kernel with `M`. -/
  frame : ∀ (x : e₁.ker) (hx : hom x.val ∈ e₂.ker),
    e₂.kerIso ⟨hom x.val, hx⟩ = e₁.kerIso x

namespace Hom

variable {e₁ e₂ e₃ : FramedSquareZeroExtension S M}

/-- A framed morphism is determined by its algebra map. -/
@[ext]
theorem ext {f g : Hom e₁ e₂} (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  cases h
  rfl

/-- The projection of a mapped element equals its original projection. -/
theorem map_proj (f : Hom e₁ e₂) (x : e₁.E) :
    e₂.proj.hom (f.hom x) = e₁.proj.hom x := by
  simpa using congrArg (fun h : e₁.E ⟶ S => h.hom x) f.comm

/-- An element lies in the kernel of a framed extension iff its projection vanishes. -/
private theorem _root_.CommAlgCat.FramedSquareZeroExtension.mem_ker_iff
    (e : FramedSquareZeroExtension S M) (x : e.E) : x ∈ e.ker ↔ e.proj.hom x = 0 := by
  rw [e.ker_eq, RingHom.mem_ker]
  rfl

/-- A framed morphism maps the kernel of its source into the target kernel. -/
theorem ker_mem (f : Hom e₁ e₂) (x : e₁.E) (hx : x ∈ e₁.ker) :
    f.hom x ∈ e₂.ker := by
  rw [e₂.mem_ker_iff, f.map_proj]
  exact (e₁.mem_ker_iff x).1 hx

/-- The identity algebra map defines the identity framed morphism. -/
def id (e : FramedSquareZeroExtension S M) : Hom e e where
  hom := 𝟙 e.E
  comm := Category.id_comp e.proj
  frame x hx := by
    change e.kerIso ⟨x.val, hx⟩ = e.kerIso x
    exact congrArg e.kerIso (Subtype.ext rfl)

/-- Composition of algebra maps defines composition of framed morphisms. -/
def comp (f : Hom e₁ e₂) (g : Hom e₂ e₃) : Hom e₁ e₃ where
  hom := f.hom ≫ g.hom
  comm := by rw [Category.assoc, g.comm, f.comm]
  frame x hx := by
    have hy := f.ker_mem x.val x.property
    change e₃.kerIso ⟨g.hom (f.hom x.val), hx⟩ = e₁.kerIso x
    exact (g.frame ⟨f.hom x.val, hy⟩ hx).trans (f.frame x hy)

/-- The algebra map underlying the identity framed morphism. -/
@[simp]
theorem id_hom (e : FramedSquareZeroExtension S M) : (id e).hom = 𝟙 e.E := rfl

/-- The algebra map underlying a composite framed morphism. -/
@[simp]
theorem comp_hom (f : Hom e₁ e₂) (g : Hom e₂ e₃) :
    (f.comp g).hom = f.hom ≫ g.hom := rfl

/-- On a kernel element `x`, a framed morphism agrees with the source framing of `x`
followed by the inverse of the target framing. -/
private theorem hom_ker (f : Hom e₁ e₂) (x : e₁.ker) :
    f.hom x.val = (e₂.kerIso.symm (e₁.kerIso x)).val := by
  rw [← f.frame x (f.ker_mem x.val x.property), LinearEquiv.symm_apply_apply]

/-- Every framed morphism is injective on the extending algebra. -/
theorem injective (f : Hom e₁ e₂) : Function.Injective f.hom := by
  intro x y hxy
  have hproj : e₁.proj.hom x = e₁.proj.hom y := by
    rw [← f.map_proj x, ← f.map_proj y, hxy]
  have hz : x - y ∈ e₁.ker := by
    rw [e₁.mem_ker_iff, map_sub, hproj, sub_self]
  have hmap : f.hom (x - y) = 0 := by
    change f.hom.hom (x - y) = 0
    rw [map_sub, hxy, sub_self]
  have hkernel : (⟨x - y, hz⟩ : e₁.ker) = 0 := by
    simpa [hmap] using (f.hom_ker ⟨x - y, hz⟩).symm
  exact sub_eq_zero.mp (congrArg Subtype.val hkernel)

/-- Every framed morphism is surjective on the extending algebra. -/
theorem surjective (f : Hom e₁ e₂) : Function.Surjective f.hom := by
  intro y
  obtain ⟨x, hx⟩ := e₁.proj_surj (e₂.proj.hom y)
  have hy : y - f.hom x ∈ e₂.ker := by
    rw [e₂.mem_ker_iff, map_sub, f.map_proj x, hx, sub_self]
  let t : e₂.ker := ⟨y - f.hom x, hy⟩
  let z : e₁.ker := e₁.kerIso.symm (e₂.kerIso t)
  have hvalue : f.hom z.val = y - f.hom x := by
    rw [f.hom_ker z, LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  refine ⟨x + z.val, ?_⟩
  change f.hom.hom (x + z.val) = y
  rw [map_add, hvalue]
  calc
    f.hom x + (y - f.hom x) = (f.hom x + y) - f.hom x :=
      (add_sub_assoc (f.hom x) y (f.hom x)).symm
    _ = (y + f.hom x) - f.hom x := by rw [add_comm (f.hom x) y]
    _ = y := add_sub_cancel_right y (f.hom x)

/-- Every framed morphism is bijective on the extending algebra. -/
theorem bijective (f : Hom e₁ e₂) : Function.Bijective f.hom :=
  ⟨f.injective, f.surjective⟩

/-- The algebra isomorphism determined by a framed morphism. -/
noncomputable def iso (f : Hom e₁ e₂) : e₁.E ≅ e₂.E :=
  CommAlgCat.isoMk (AlgEquiv.ofBijective f.hom.hom f.bijective)

/-- The isomorphism determined by a framed morphism has its original algebra map. -/
@[simp]
theorem iso_hom (f : Hom e₁ e₂) : f.iso.hom = f.hom := by
  apply CommAlgCat.hom_ext
  rfl

/-- A framed morphism witnesses equivalence of its source and target extensions. -/
theorem equiv (f : Hom e₁ e₂) : e₁.Equiv e₂ := by
  refine ⟨f.iso, ?_, ?_⟩
  · simpa only [f.iso_hom] using f.comm
  · intro x hx
    simpa only [f.iso_hom] using f.frame x (by simpa only [f.iso_hom] using hx)

/-- An isomorphism over the base that preserves the framing defines a framed morphism. -/
def ofIso (φ : e₁.E ≅ e₂.E) (hφ : φ.hom ≫ e₂.proj = e₁.proj)
    (hframe : ∀ (x : e₁.ker) (hx : φ.hom x.val ∈ e₂.ker),
      e₂.kerIso ⟨φ.hom x.val, hx⟩ = e₁.kerIso x) : Hom e₁ e₂ where
  hom := φ.hom
  comm := hφ
  frame := hframe

/-- The inverse algebra isomorphism preserves the projection and kernel framing. -/
noncomputable def inv (f : Hom e₁ e₂) : Hom e₂ e₁ :=
  ofIso f.iso.symm (by
    calc
      f.iso.inv ≫ e₁.proj = f.iso.inv ≫ (f.iso.hom ≫ e₂.proj) := by
        rw [f.iso_hom, f.comm]
      _ = e₂.proj := by
        rw [← Category.assoc, f.iso.inv_hom_id, Category.id_comp]) (by
    intro x hx
    have hxy : f.hom (f.iso.inv x.val) = x.val := by
      rw [← f.iso_hom]
      exact Iso.inv_hom_id_apply f.iso x.val
    have hframe := f.hom_ker ⟨f.iso.inv x.val, hx⟩
    rw [hxy, ← Subtype.ext_iff, LinearEquiv.eq_symm_apply] at hframe
    exact hframe.symm)

/-- The algebra map underlying the inverse framed morphism. -/
@[simp]
theorem inv_hom (f : Hom e₁ e₂) : f.inv.hom = f.iso.inv := rfl

/-- A framed morphism followed by its inverse is the identity. -/
@[simp]
theorem comp_inv (f : Hom e₁ e₂) : f.comp f.inv = id e₁ := by
  apply Hom.ext
  change f.hom ≫ f.iso.inv = 𝟙 e₁.E
  rw [← f.iso_hom]
  exact f.iso.hom_inv_id

/-- The inverse framed morphism followed by the original is the identity. -/
@[simp]
theorem inv_comp (f : Hom e₁ e₂) : f.inv.comp f = id e₂ := by
  apply Hom.ext
  change f.iso.inv ≫ f.hom = 𝟙 e₂.E
  rw [← f.iso_hom]
  exact f.iso.inv_hom_id

/-- A framed morphism exists precisely when the two framed extensions are equivalent. -/
theorem nonempty_iff_equiv : Nonempty (Hom e₁ e₂) ↔ e₁.Equiv e₂ := by
  constructor
  · rintro ⟨f⟩
    exact f.equiv
  · rintro ⟨φ, hφ, hframe⟩
    exact ⟨ofIso φ hφ hframe⟩

end Hom

/-- Framed square-zero extensions form a category under the framed algebra maps. -/
instance : Category (FramedSquareZeroExtension S M) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp f := by
    apply Hom.ext
    exact Category.id_comp f.hom
  comp_id f := by
    apply Hom.ext
    exact Category.comp_id f.hom
  assoc f g h := by
    apply Hom.ext
    exact Category.assoc f.hom g.hom h.hom

/-- Every morphism of framed square-zero extensions is invertible. -/
noncomputable instance : Groupoid (FramedSquareZeroExtension S M) :=
  { (inferInstance : Category (FramedSquareZeroExtension S M)) with
    inv := Hom.inv
    inv_comp := Hom.inv_comp
    comp_inv := Hom.comp_inv }

/-- Forget the projection and framing, retaining the extending commutative algebra. -/
def forget (S : CommAlgCat.{u} k) (M : ModuleCat.{u} S) :
    FramedSquareZeroExtension S M ⥤ CommAlgCat.{u} k where
  obj e := e.E
  map f := f.hom
  map_id e := rfl
  map_comp f g := rfl

/-- Forgetting the projection and framing is faithful on morphisms. -/
instance : (forget S M).Faithful where
  map_injective h := Hom.ext h

end CommAlgCat.FramedSquareZeroExtension
