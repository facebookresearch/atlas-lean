/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Data.ZMod.Basic

/-!
# Original cokernel classes for integer multiplication by 3

The actual square from multiplication by 3 on ℤ to multiplication by 3
on ℤ/9 induces a native cokernel map. Its projection sends the original
class of n to the class of n modulo 9. The class of 1 survives, whereas
the class of 3 is zero. A reverse sign sends 1 to the class of −1,
which differs from the original class and detects the wrong map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace IntegerModNineCokernelClassTransport

open CategoryTheory CategoryTheory.Limits

/-- The original integer module A and restricted residue module B are
both objects of ModuleCat ℤ. The residue target retains its actual
integer scalar action on ZMod 9. -/
abbrev A : ModuleCat ℤ := ModuleCat.of ℤ ℤ

/-- The original target B is the integer module underlying ZMod 9.
No faithful scalar-extension or flatness assumption is attached to it. -/
abbrev B : ModuleCat ℤ := ModuleCat.of ℤ (ZMod 9)

/-- The original source map f is integer multiplication by 3. -/
def f : A ⟶ A := (3 : ℤ) • 𝟙 A

/-- The actual target map g is multiplication by 3 on ZMod 9,
viewed as an integer linear map. It has a nonzero kernel residue 3. -/
def g : B ⟶ B := (3 : ℤ) • 𝟙 B

/-- The original coefficient map is the integer cast p : ℤ → ZMod 9
as an integer linear map. It is the actual residue quotient map. -/
def p : A ⟶ B := ModuleCat.ofHom (Int.castAddHom (ZMod 9)).toIntLinearMap

/-- The original square commutes because integer cast respects scalar
multiplication by 3. This is primitive coefficient compatibility,
not an assumed equality of induced cokernel maps. -/
lemma square : f ≫ p = p ≫ g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro n
  change (Int.castAddHom (ZMod 9)) ((3 : ℤ) • n) =
    (3 : ℤ) • (Int.castAddHom (ZMod 9)) n
  exact (Int.castAddHom (ZMod 9)).map_zsmul (3 : ℤ) n

/-- The native actual cokernel map induced by the original square
sends coker f to coker g, retaining the coefficient cast p at both
endpoints. The class characteristic below specifies the actual map. -/
abbrev classMap : cokernel f ⟶ cokernel g := cokernel.map f g p p square

/-- The original class of n is sent to the actual residue class of n
in coker g. This is the native cokernel projection characteristic. -/
lemma classMap_projection (n : ℤ) :
    classMap (cokernel.π f n) = cokernel.π g (n : ZMod 9) := by
  have h := congrArg (fun a : A ⟶ cokernel g => a n)
    (cokernel.π_desc f (p ≫ cokernel.π g) (by simp [square]))
  simpa only [classMap, cokernel.map, ModuleCat.comp_apply] using h

private lemma target_class_zero_iff (x : ZMod 9) :
    cokernel.π g x = 0 ↔ ∃ y : ZMod 9, (3 : ℤ) • y = x := by
  have h := congrArg (fun a : B ⟶ ModuleCat.of ℤ (B ⧸ LinearMap.range g.hom) => a x)
    (ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom g)
  have hv : (ModuleCat.cokernelIsoRangeQuotient g).hom (cokernel.π g x) =
      (LinearMap.range g.hom).mkQ x := by
    simpa only [ModuleCat.comp_apply] using h
  constructor
  · intro hx
    rw [hx, map_zero] at hv
    exact Submodule.Quotient.mk_eq_zero.mp hv.symm
  · intro hx
    apply (ModuleCat.cokernelIsoRangeQuotient g).toLinearEquiv.injective
    rw [map_zero, hv]
    exact Submodule.Quotient.mk_eq_zero.mpr hx

/-- The original residue class of 1 survives in the actual target
cokernel. No residue y satisfies 3y=1 in ZMod 9, so the native range
quotient chart detects this class as nonzero. -/
lemma target_one_nonzero : cokernel.π g (1 : ZMod 9) ≠ 0 := by
  intro h
  have hex := (target_class_zero_iff 1).mp h
  exact (by decide : ¬ ∃ y : ZMod 9, (3 : ℤ) • y = 1) hex

/-- The original class of 3 is zero in the actual target cokernel,
because 3 is g(1). This control uses the original target range. -/
lemma target_three_zero : cokernel.π g (3 : ZMod 9) = 0 := by
  apply (target_class_zero_iff 3).mpr
  refine ⟨1, ?_⟩
  decide

/-- The actual coefficient-induced cokernel map sends the original
integer class of 1 to a nonzero target class. It therefore differs
from a zero or omitted coefficient map on this original input. -/
lemma classMap_one_nonzero : classMap (cokernel.π f 1) ≠ 0 := by
  rw [classMap_projection]
  exact target_one_nonzero

/-- The actual coefficient map sends the original integer class of 3
to zero. This records the original range relation without replacing
the coefficient map by an assumed cokernel isomorphism. -/
lemma classMap_three_zero : classMap (cokernel.π f 3) = 0 := by
  rw [classMap_projection]
  exact target_three_zero

/-- Reversing the coefficient sign changes the target class of 1 to
the class of −1. Equality would put 2 in the range of multiplication
by3, which is impossible in ZMod9. This detects a genuine wrong sign. -/
lemma target_one_ne_negative_one :
    cokernel.π g (1 : ZMod 9) ≠ cokernel.π g (-1 : ZMod 9) := by
  intro h
  have hz : cokernel.π g ((1 : ZMod 9) - (-1)) = 0 := by
    rw [map_sub, h, sub_self]
  have hex := (target_class_zero_iff (1 - (-1))).mp hz
  exact (by decide : ¬ ∃ y : ZMod 9, (3 : ℤ) • y = 1 - (-1)) hex

/-- The original target coefficient scaling by m : ℤ is an integer
linear endomorphism of B. It commutes with the target multiplication
by3 map by integer scalar associativity. -/
def targetScalar (m : ℤ) : B ⟶ B := m • 𝟙 B

private lemma targetScalar_square (m : ℤ) : g ≫ targetScalar m = targetScalar m ≫ g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change m • ((3 : ℤ) • x) = (3 : ℤ) • (m • x)
  exact smul_comm m (3 : ℤ) x

/-- The native target cokernel map induced by original scalar m is
formed from the actual commuting square. Its value law retains the
coefficient m, and does not assume a quotient model isomorphism. -/
abbrev targetClassScalar (m : ℤ) : cokernel g ⟶ cokernel g :=
  cokernel.map g g (targetScalar m) (targetScalar m) (targetScalar_square m)

/-- On the original target quotient class of x : ZMod9, the actual
scalar-induced map reads the original class of m • x. This is the
native cokernel projection characteristic. -/
lemma targetClassScalar_projection (m : ℤ) (x : ZMod 9) :
    targetClassScalar m (cokernel.π g x) = cokernel.π g (m • x) := by
  have h := congrArg (fun a : B ⟶ cokernel g => a x)
    (cokernel.π_desc g (targetScalar m ≫ cokernel.π g) (by simp [targetScalar_square]))
  simpa only [targetClassScalar, cokernel.map, ModuleCat.comp_apply, targetScalar] using h

/-- Scalar minus one reverses the actual target class of one. The
original coefficient classMap and this target map therefore give
different classes, detected by the preceding native quotient control. -/
lemma negative_target_scalar_changes_one :
    targetClassScalar (-1) (classMap (cokernel.π f 1)) ≠ classMap (cokernel.π f 1) := by
  rw [classMap_projection, targetClassScalar_projection]
  have h : (-1 : ℤ) • (1 : ZMod 9) = -1 := by decide
  rw [h]
  exact target_one_ne_negative_one.symm

/-- The original scalar3 target map kills every target cokernel class,
because scalar3 is exactly g and the native projection kills its range.
This distinguishes actual coefficient composition from the identity map. -/
lemma triple_target_scalar_zero : targetClassScalar 3 = 0 := by
  apply (cancel_epi (cokernel.π g)).1
  simp only [targetClassScalar, cokernel.map, cokernel.π_desc, comp_zero]
  change g ≫ cokernel.π g = 0
  exact cokernel.condition g

end IntegerModNineCokernelClassTransport
