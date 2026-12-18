/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.ModEightInvisibleModuleCoefficient
public import MathlibExt.Algebra.Homology.NativeInvisibleCoefficientClassification
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Native coimage-image classification detects the original invisible scalar-four coefficient

The original integral operators become their actual ModuleCat maps.
Scalar four induces zero on both scalar-two boundary objects,
but native coimage-image classification retains the nonzero ambient map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.ModEightInvisible

open CategoryTheory CategoryTheory.Limits MathlibExt.BoundaryInvisible

/-- **The original module is its actual native ModuleCat object.**
All native objects and morphisms here belong to \(\mathrm{ModuleCat}\,\mathbb Z\)
on the original \(\mathbb Z/8\) carrier. Kernels, cokernels, images
and coimages are the original native objects of these maps.

Let \(X=\mathrm{ModuleCat.of}_{\mathbb Z}(\mathbb Z/8)\), with the
original integral scalar action and residue carrier.

Source: derived here.
-/
def X : ModuleCat ℤ := ModuleCat.of ℤ (ZMod 8)

/-- **The original scalar-two operator is its actual native morphism.**
All native objects and morphisms here belong to \(\mathrm{ModuleCat}\,\mathbb Z\)
on the original \(\mathbb Z/8\) carrier. Kernels, cokernels, images
and coimages are the original native objects of these maps.

Let \(D:X\to X\) be ModuleCat.ofHom of the original integral \(d(x)=2x\).
No source operator or kernel object is replaced.

Source: derived here.
-/
def D : X ⟶ X := ModuleCat.ofHom d

/-- **The original scalar-four coefficient is its actual native morphism.**
All native objects and morphisms here belong to \(\mathrm{ModuleCat}\,\mathbb Z\)
on the original \(\mathbb Z/8\) carrier. Kernels, cokernels, images
and coimages are the original native objects of these maps.

Let \(F:X\to X\) be ModuleCat.ofHom of the original integral \(f(x)=4x\).
The original ambient coefficient remains the source of every boundary map.

Source: derived here.
-/
def F : X ⟶ X := ModuleCat.ofHom f

/-- **The original native coefficient is the actual selected-operator square.**
All native objects and morphisms here belong to \(\mathrm{ModuleCat}\,\mathbb Z\)
on the original \(\mathbb Z/8\) carrier. Kernels, cokernels, images
and coimages are the original native objects of these maps.

The native equation is \(F=D\gg D\), on the original ModuleCat object.
It retains actual categorical composition and the original residue values.

Source: derived here.
-/
theorem F_eq_square : F = D ≫ D := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (d_square_value x).symm

/-- **The original selected operator commutes with its actual coefficient.**
All native objects and morphisms here belong to \(\mathrm{ModuleCat}\,\mathbb Z\)
on the original \(\mathbb Z/8\) carrier. Kernels, cokernels, images
and coimages are the original native objects of these maps.

One has \(DF=FD\), by the actual square equation and native
categorical associativity. No commuting-operator assumption is introduced.

Source: derived here.
-/
theorem original_native_square : D ≫ F = F ≫ D := by
  rw [F_eq_square, Category.assoc]

/-- **The original native scalar-four coefficient is invisible at both boundaries.**
All native objects and morphisms here belong to \(\mathrm{ModuleCat}\,\mathbb Z\)
on the original \(\mathbb Z/8\) carrier. Kernels, cokernels, images
and coimages are the original native objects of these maps.

Since \(F=D^2\), the original equations \(\iota_{\ker D}F=0\)
and \(F\pi_{\mathrm{coker}\,D}=0\) follow from native kernel/cokernel conditions.
The original intertwiner \(DF=FD\) is retained in the actual subgroup.

Source: derived here.
-/
def nativeCoefficient : invisibleCoefficients D D := ⟨F, by
  refine ⟨original_native_square, ?_, ?_⟩
  · rw [F_eq_square, ← Category.assoc, kernel.condition, zero_comp]
  · rw [F_eq_square, Category.assoc, cokernel.condition, comp_zero]⟩

/-- **The original native boundary maps are both zero.**
All native objects and morphisms here belong to \(\mathrm{ModuleCat}\,\mathbb Z\)
on the original \(\mathbb Z/8\) carrier. Kernels, cokernels, images
and coimages are the original native objects of these maps.

For the actual original \(F\), \(K(F)=0\) and \(Q(F)=0\),
using its original \(DF=FD\) witness and native boundary objects.

Source: derived here.
-/
theorem actual_native_boundary_zero :
    kernel.map D D F F original_native_square = 0 ∧
      cokernel.map D D F F original_native_square = 0 :=
  (mem_invisibleCoefficients_iff D D F original_native_square).mp nativeCoefficient.property

/-- **The original native ambient coefficient is nonzero.**
All native objects and morphisms here belong to \(\mathrm{ModuleCat}\,\mathbb Z\)
on the original \(\mathbb Z/8\) carrier. Kernels, cokernels, images
and coimages are the original native objects of these maps.

The original unit has \(F(1)=4\ne0\) in \(\mathbb Z/8\), so
\(F\ne0\) as a native ModuleCat morphism despite its two zero boundary maps.

Source: derived here.
-/
theorem native_F_nonzero : F ≠ 0 := by
  intro h
  have hx := congrArg (fun q : X ⟶ X => q (1 : ZMod 8)) h
  change f 1 = 0 at hx
  rw [f_value, mul_one] at hx
  exact (by decide : (4 : ZMod 8) ≠ 0) hx

/-- **The actual original native middle coefficient detects the nonzero ambient map.**
All native objects and morphisms here belong to \(\mathrm{ModuleCat}\,\mathbb Z\)
on the original \(\mathbb Z/8\) carrier. Kernels, cokernels, images
and coimages are the original native objects of these maps.

The faithful native factor \(\Phi(F):\mathrm{coim}\,D\to\mathrm{im}\,D\)
is nonzero because its original projection/inclusion composite is \(F\ne0\).
No expected-isomorphism or support criterion is assumed.

Source: derived here.
-/
theorem native_middle_nonzero : invisibleMiddleAddMonoidHom D D nativeCoefficient ≠ 0 := by
  intro h
  have hf := invisibleMiddleAddMonoidHom_fac D D nativeCoefficient
  rw [h, comp_zero, zero_comp] at hf
  exact native_F_nonzero hf.symm

/-- **The actual additive classification recovers the original invisible native coefficient.**
All native objects and morphisms here belong to \(\mathrm{ModuleCat}\,\mathbb Z\)
on the original \(\mathbb Z/8\) carrier. Kernels, cokernels, images
and coimages are the original native objects of these maps.

The native inverse applied to the classified \(F\) returns this same original
subgroup element, with both zero boundary maps and nonzero ambient value retained.

Source: derived here.
-/
theorem native_classification_original :
    (invisibleCoefficientClassification D D).symm
      ((invisibleCoefficientClassification D D) nativeCoefficient) = nativeCoefficient :=
  (invisibleCoefficientClassification D D).symm_apply_apply nativeCoefficient

end MathlibExtTest.ModEightInvisible
