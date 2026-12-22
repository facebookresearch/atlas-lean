/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Splitting
public import Mathlib.RingTheory.Derivation.ToSquareZero
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Tactic.Ring

/-!
# Derivations associated to framed extension endomorphisms

For a framed endomorphism of a square-zero extension, Mathlib's square-zero
lift construction gives the kernel-valued derivation on the extending algebra
whose value is the actual image difference. Its algebra tower is the identity
on the extending algebra. Preservation of the framing makes this derivation
vanish on the kernel, so its framed values descend through the projection.
The stored action by scalar lifts transports the native Leibniz identity to
the base algebra.

The descended map is a native ground-ring derivation into the coefficient
module. No algebra section or base-algebra structure on the extending
algebra is required, and the ground ring has an independent universe.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open scoped ModuleCat.Algebra

universe v u

namespace CommAlgCat.FramedSquareZeroExtension.Hom

variable {k : Type v} [CommRing k] {S : CommAlgCat.{u} k}
  {M : ModuleCat.{u} ↥S} {e : FramedSquareZeroExtension S M}

/-- A framed endomorphism fixes every element of the actual kernel. -/
theorem map_kernel_eq_self (h : e ⟶ e) (x : ↥e.ker) :
    h.hom.hom x.val = x.val := by
  have hx := h.ker_mem x.val x.property
  have hframe := h.frame x hx
  exact congrArg Subtype.val (e.kerIso.injective hframe)

/-- The difference of an element and its image belongs to the actual kernel. -/
theorem difference_mem (h : e ⟶ e) (x : ↥e.E) :
    h.hom.hom x - x ∈ e.ker := by
  rw [e.ker_eq, RingHom.mem_ker]
  change e.proj.hom (h.hom.hom x - x) = 0
  rw [map_sub, h.map_proj, sub_self]

/-- A framed endomorphism is a lift of the canonical map to the kernel quotient. -/
theorem quotient_comp_eq (h : e ⟶ e) :
    (Ideal.Quotient.mkₐ k e.ker).comp h.hom.hom =
      IsScalarTower.toAlgHom k ↥e.E (↥e.E ⧸ e.ker) := by
  apply AlgHom.ext
  intro x
  change Ideal.Quotient.mk e.ker (h.hom.hom x) = Ideal.Quotient.mk e.ker x
  exact Ideal.Quotient.eq.mpr (h.difference_mem x)

/-- The native square-zero lift difference over the identity extending-algebra tower. -/
def kernelDerivation (h : e ⟶ e) : Derivation k ↥e.E ↥e.ker :=
  derivationToSquareZeroOfLift e.ker (by simpa only [pow_two] using e.sqZero)
    h.hom.hom h.quotient_comp_eq

/-- The literal kernel difference of a framed endomorphism at an extending element. -/
def difference (h : e ⟶ e) (x : ↥e.E) : ↥e.ker :=
  h.kernelDerivation x

/-- The kernel difference has its literal value in the extending algebra. -/
@[simp]
theorem difference_val (h : e ⟶ e) (x : ↥e.E) :
    (h.difference x : ↥e.E) = h.hom.hom x - x := by
  exact derivationToSquareZeroOfLift_apply e.ker
    (by simpa only [pow_two] using e.sqZero) h.hom.hom h.quotient_comp_eq x

/-- Preservation of the framing makes the kernel difference vanish on the kernel. -/
@[simp]
theorem difference_kernel (h : e ⟶ e) (x : ↥e.ker) :
    h.difference x.val = 0 := by
  apply Subtype.ext
  change h.hom.hom x.val - x.val = 0
  rw [h.map_kernel_eq_self, sub_self]

/-- The actual kernel difference is additive before descent. -/
theorem difference_add (h : e ⟶ e) (x y : ↥e.E) :
    h.difference (x + y) = h.difference x + h.difference y :=
  h.kernelDerivation.map_add x y

/-- The actual kernel difference respects subtraction before descent. -/
theorem difference_sub (h : e ⟶ e) (x y : ↥e.E) :
    h.difference (x - y) = h.difference x - h.difference y :=
  h.kernelDerivation.map_sub x y

/-- The literal kernel difference is independent of a chosen projection lift. -/
theorem difference_independent_of_lift (h : e ⟶ e) (x y : ↥e.E)
    (hxy : e.proj.hom x = e.proj.hom y) :
    h.difference x = h.difference y := by
  have hmem : x - y ∈ e.ker := by
    rw [e.ker_eq, RingHom.mem_ker]
    change e.proj.hom (x - y) = 0
    rw [map_sub, hxy, sub_self]
  have hzero := h.difference_kernel ⟨x - y, hmem⟩
  change h.difference (x - y) = 0 at hzero
  rw [h.difference_sub] at hzero
  exact sub_eq_zero.mp hzero

/-- Ground-ring scaling of the difference uses the stored action by scalar lifts. -/
theorem difference_smul (h : e ⟶ e) (a : k) (x : ↥e.E) :
    letI := e.kerMod
    h.difference (a • x) = algebraMap k ↥S a • h.difference x := by
  letI := e.kerMod
  apply Subtype.ext
  change h.hom.hom (a • x) - a • x =
    ((algebraMap k ↥S a • h.difference x : ↥e.ker) : ↥e.E)
  rw [map_smul]
  rw [e.smul_eq_lift_mul (algebraMap k ↥S a) (h.difference x)
    (algebraMap k ↥e.E a) (e.proj.hom.commutes a)]
  simp only [difference_val, Algebra.smul_def, mul_sub]

/-- Framing the literal kernel difference gives a native ground-ring linear map. -/
def differenceLinearMap (h : e ⟶ e) : ↥e.E →ₗ[k] M.carrier := by
  letI := e.kerMod
  refine
    { toFun := fun x => e.kerIso (h.difference x)
      map_add' := ?_
      map_smul' := ?_ }
  · intro x y
    rw [h.difference_add, e.kerIso.map_add]
  · intro a x
    rw [h.difference_smul, e.kerIso.map_smul]
    rfl

/-- The linear map before descent evaluates to the framing of the actual difference. -/
@[simp]
theorem differenceLinearMap_apply (h : e ⟶ e) (x : ↥e.E) :
    h.differenceLinearMap x = e.kerIso (h.difference x) := rfl

/-- The kernel of the projection is killed by the framed difference linear map. -/
theorem ker_proj_le_ker_differenceLinearMap (h : e ⟶ e) :
    LinearMap.ker e.proj.hom.toLinearMap ≤ LinearMap.ker h.differenceLinearMap := by
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  have hmem : x ∈ e.ker := by
    rw [e.ker_eq, RingHom.mem_ker]
    exact hx
  change e.kerIso (h.difference x) = 0
  rw [h.difference_kernel ⟨x, hmem⟩, e.kerIso.map_zero]

/-- Descend the actual framed difference with Mathlib's surjective linear-map API. -/
def toDerivationLinearMap (h : e ⟶ e) : ↥S →ₗ[k] M.carrier :=
  e.proj.hom.toLinearMap.liftOfSurjective e.proj_surj
    ⟨h.differenceLinearMap, h.ker_proj_le_ker_differenceLinearMap⟩

/-- The descended linear map is evaluated using any literal projection lift. -/
@[simp]
theorem toDerivationLinearMap_apply_proj (h : e ⟶ e) (x : ↥e.E) :
    h.toDerivationLinearMap (e.proj.hom x) = e.kerIso (h.difference x) := by
  change (e.proj.hom.toLinearMap.liftOfSurjective e.proj_surj)
      ⟨h.differenceLinearMap, h.ker_proj_le_ker_differenceLinearMap⟩
      (e.proj.hom.toLinearMap x) = h.differenceLinearMap x
  exact LinearMap.equivOfSurjective_apply (f := e.proj.hom.toLinearMap)
    (g := h.differenceLinearMap) (m := x) e.proj_surj
    h.ker_proj_le_ker_differenceLinearMap

/-- Square-zero multiplication gives the Leibniz identity for literal kernel differences. -/
theorem difference_mul (h : e ⟶ e) (x y : ↥e.E) :
    letI := e.kerMod
    h.difference (x * y) =
      e.proj.hom x • h.difference y + e.proj.hom y • h.difference x := by
  letI := e.kerMod
  have hvalue := congrArg Subtype.val (h.kernelDerivation.leibniz x y)
  change (h.kernelDerivation (x * y) : ↥e.E) =
    x * (h.kernelDerivation y : ↥e.E) + y * (h.kernelDerivation x : ↥e.E) at hvalue
  apply Subtype.ext
  change (h.difference (x * y) : ↥e.E) =
    ((e.proj.hom x • h.difference y : ↥e.ker) : ↥e.E) +
      ((e.proj.hom y • h.difference x : ↥e.ker) : ↥e.E)
  rw [e.smul_eq_lift_mul (e.proj.hom x) (h.difference y) x rfl,
    e.smul_eq_lift_mul (e.proj.hom y) (h.difference x) y rfl]
  exact hvalue

/-- The descended native linear map satisfies the Leibniz rule on the base algebra. -/
theorem toDerivationLinearMap_leibniz (h : e ⟶ e) (s t : ↥S) :
    h.toDerivationLinearMap (s * t) =
      s • h.toDerivationLinearMap t + t • h.toDerivationLinearMap s := by
  letI := e.kerMod
  obtain ⟨x, rfl⟩ := e.proj_surj s
  obtain ⟨y, rfl⟩ := e.proj_surj t
  have hproj : e.proj.hom (x * y) = e.proj.hom x * e.proj.hom y :=
    map_mul e.proj.hom x y
  rw [← hproj]
  simpa only [toDerivationLinearMap_apply_proj, e.kerIso.map_add, e.kerIso.map_smul]
    using congrArg e.kerIso (h.difference_mul x y)

/-- The native ground-ring derivation determined by a framed extension endomorphism. -/
def toDerivation (h : e ⟶ e) : Derivation k ↥S M.carrier :=
  Derivation.mk' h.toDerivationLinearMap h.toDerivationLinearMap_leibniz

/-- The derivation retains the native linear map obtained by surjective descent. -/
@[simp]
theorem toDerivation_toLinearMap (h : e ⟶ e) :
    h.toDerivation.toLinearMap = h.toDerivationLinearMap := rfl

/-- The derivation at a projected element is the framing of its actual kernel difference. -/
@[simp]
theorem toDerivation_apply_proj (h : e ⟶ e) (x : ↥e.E) :
    h.toDerivation (e.proj.hom x) =
      e.kerIso ⟨h.hom.hom x - x, h.difference_mem x⟩ :=
  h.toDerivationLinearMap_apply_proj x

/-- Any lift of a base element computes the associated derivation. -/
theorem toDerivation_apply_lift (h : e ⟶ e) (s : ↥S) (x : ↥e.E)
    (hx : e.proj.hom x = s) :
    h.toDerivation s = e.kerIso ⟨h.hom.hom x - x, h.difference_mem x⟩ := by
  rw [← hx]
  exact h.toDerivation_apply_proj x

/-- Including the derivation in the actual kernel recovers the literal image difference. -/
theorem framingInclusion_toDerivation_apply_proj (h : e ⟶ e) (x : ↥e.E) :
    e.framingInclusion (h.toDerivation (e.proj.hom x)) = h.hom.hom x - x := by
  rw [h.toDerivation_apply_proj, framingInclusion_apply, e.kerIso.symm_apply_apply]

/-- A framed endomorphism is recovered pointwise by adding its associated kernel derivation. -/
theorem map_eq_add_toDerivation (h : e ⟶ e) (x : ↥e.E) :
    h.hom.hom x = x + e.framingInclusion (h.toDerivation (e.proj.hom x)) := by
  rw [h.framingInclusion_toDerivation_apply_proj]
  ring

end CommAlgCat.FramedSquareZeroExtension.Hom
