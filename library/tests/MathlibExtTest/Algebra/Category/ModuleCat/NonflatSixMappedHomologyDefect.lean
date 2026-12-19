/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.MappedCoefficientImageDefects
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Nonflat scalar extension and an actual nonzero mapped homology class

Let \(R=\mathbb Z/6\) and let \(F:\operatorname{Mod}_{\mathbb Z}\to
\operatorname{Mod}_R\) be the native scalar-extension functor.
The original integer short complex
\(\mathbb Z\xrightarrow0\mathbb Z\xrightarrow6\mathbb Z\) is exact.
The actual mapped arrows are both zero.

The tensor \(1\otimes1\) in \(F(\mathbb Z)\) is nonzero: the original native
adjunction sends an integer map with value \(1\) to an evaluation map detecting
this tensor. The native zero-arrow homology model therefore gives an actual
nonzero class in \(H(FS)\). The original multiplication-by-six map is monic,
whereas its scalar extension is zero on this nonzero module.

The coefficient module \(R\) is not flat over \(\mathbb Z\), witnessed by its
nonzero element \(1\) killed by the regular scalar \(6\). The individual
cokernel of the zero first arrow is preserved, and both kernel-of-descent and
kernel-of-image-inclusion models apply to this same original complex.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct ChangeOfRings

namespace MathlibExtTest.NonflatSixMappedHomologyDefect

/-- **The actual nonflat coefficient ring.** Let \(R=\mathbb Z/6\), with its
native integer scalar action and commutative ring structure.

Source: derived here. -/
abbrev R := ZMod 6

/-- **The original rank-one integer module.** The actual source module is
\(M=\mathbb Z\), regarded as a module over itself.

Source: derived here. -/
abbrev M : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

/-- **The actual coefficient homomorphism.** The ring map
\(\mathbb Z\to R\) is the original integer-cast homomorphism.

Source: derived here. -/
abbrev ringMap : ℤ →+* R := Int.castRingHom R

/-- **The actual scalar-extension coefficient functor.** The native functor
\(F:\operatorname{Mod}_{\mathbb Z}\to\operatorname{Mod}_R\) sends \(X\) to
\(R\otimes_{\mathbb Z}X\) using the displayed original ring map.

Source: derived here. -/
abbrev F : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} R := ModuleCat.extendScalars ringMap

/-- **The coefficient ring as an actual integer module.** The module \(A\)
is restriction of the native regular \(R\)-module along the same ring map.
Its carrier is \(R\), with the displayed integer action.

Source: derived here. -/
abbrev A : ModuleCat.{0} ℤ :=
  (ModuleCat.restrictScalars ringMap).obj (ModuleCat.of R R)

/-- **The original multiplication-by-six map.** On \(M=\mathbb Z\), this is
the actual endomorphism \(x\mapsto6x\).

Source: derived here. -/
abbrev six : M ⟶ M := (6 : ℕ) • 𝟙 M

/-- **The exact original integer short complex.** The three actual objects
are \(M=\mathbb Z\); the arrows are zero and multiplication by six.

Source: derived here. -/
def S : ShortComplex (ModuleCat.{0} ℤ) := ShortComplex.mk (0 : M ⟶ M) six (by simp)

private theorem source_exact : S.Exact := by
  apply S.moduleCat_exact_iff.mpr
  intro x hx
  change (6 : ℕ) • (x : ℤ) = 0 at hx
  rw [nsmul_eq_mul] at hx
  have hzero : (x : ℤ) = 0 := (mul_eq_zero.mp hx).resolve_left (by decide)
  refine ⟨0, ?_⟩
  change (0 : ℤ) = x
  exact hzero.symm

local instance scalarExtension_zero : F.PreservesZeroMorphisms := by
  constructor
  intro X Y
  apply ModuleCat.ExtendScalars.hom_ext (f := ringMap)
  intro x
  rw [ModuleCat.ExtendScalars.map_tmul]
  change (1 : R) ⊗ₜ[ℤ,ringMap] (0 : Y) = 0
  exact TensorProduct.tmul_zero _

local instance preserves_source_cokernel : PreservesColimit (parallelPair S.f 0) F := by
  change PreservesColimit (parallelPair (0 : M ⟶ M) 0) F
  infer_instance

/-- **The native scalar extension sends the original six map to zero.**
On a native generator \(1\otimes x\), the mapped arrow is
\(1\otimes6x=6\otimes x=0\), since \(6=0\) in \(R=\mathbb Z/6\).

Source: derived here. -/
theorem mapped_six_zero : F.map six = 0 := by
  apply ModuleCat.ExtendScalars.hom_ext (f := ringMap)
  intro x
  rw [ModuleCat.ExtendScalars.map_tmul]
  change (1 : A) ⊗ₜ[ℤ] ((6 : ℤ) • (x : ℤ)) = 0
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul',
    show (6 : ℤ) • (1 : A) = 0 by decide, TensorProduct.zero_tmul]

/-- **The actual original integer six map is monic.** The displayed
integer complex is exact with zero first map, so its second map is monic.

Source: derived here. -/
theorem source_six_mono : Mono six :=
  source_exact.mono_g rfl

/-- **The actual unit tensor.** The element \(u=1\otimes1\) belongs to the
native coefficient module \(F(M)=R\otimes_{\mathbb Z}\mathbb Z\).

Source: derived here. -/
def unitTensor : F.obj M := (1 : R) ⊗ₜ[ℤ,ringMap] (1 : ℤ)

/-- **The original integer map detecting the unit tensor.** The native
map \(M\to A\) sends \(m\) to \(m\cdot1_R\); in particular it sends \(1\) to \(1\).

Source: derived here. -/
def unitIntegerMap : M ⟶ A :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ A (1 : A))

/-- **The native adjunction supplies the actual coefficient evaluation.**
The original map \(M\to A\) gives an actual \(R\)-linear map
\(F(M)\to R\) by the scalar-extension/restriction adjunction.

Source: derived here. -/
def unitEvaluation : F.obj M ⟶ ModuleCat.of R R :=
  ((ModuleCat.extendRestrictScalarsAdj ringMap).homEquiv M (ModuleCat.of R R)).symm
    unitIntegerMap

/-- **The actual adjunction evaluation detects \(1\otimes1\).** The
original integer map has value \(1\) at \(1\), so
\(\operatorname{ev}(1\otimes1)=1_R\).

Source: derived here. -/
theorem unitEvaluation_unit : unitEvaluation.hom unitTensor = 1 := by
  let e := (ModuleCat.extendRestrictScalarsAdj ringMap).homEquiv M (ModuleCat.of R R)
  have h := e.apply_symm_apply unitIntegerMap
  have h1 := congrArg (fun g : M ⟶ A => g.hom (1 : ℤ)) h
  change ((ModuleCat.extendRestrictScalarsAdj ringMap).homEquiv M (ModuleCat.of R R)
    unitEvaluation) (1 : ℤ) = unitIntegerMap.hom (1 : ℤ) at h1
  rw [ModuleCat.extendRestrictScalarsAdj_homEquiv_apply] at h1
  simpa [unitIntegerMap, LinearMap.toSpanSingleton] using h1

/-- **The actual unit tensor is nonzero.** Its native evaluation is
\(1_R\ne0\), so \(1\otimes1\ne0\) in the actual coefficient module.

Source: derived here. -/
theorem unitTensor_ne_zero : unitTensor ≠ 0 := by
  intro h
  have hv := unitEvaluation_unit
  rw [h, map_zero] at hv
  exact (by decide : (0 : R) ≠ 1) hv

/-- **Scalar extension fails to preserve this original monomorphism.**
The mapped six arrow is zero on the actual module containing
\(1\otimes1\ne0\), so it is not monic.

Source: derived here. -/
theorem mapped_six_not_mono : ¬ Mono (F.map six) := by
  intro h
  letI := h
  have hid : 𝟙 (F.obj M) = 0 := by
    apply (cancel_mono (F.map six)).mp
    rw [mapped_six_zero, comp_zero, zero_comp]
  have hv := congrArg (fun m : F.obj M ⟶ F.obj M => m.hom unitTensor) hid
  change unitTensor = 0 at hv
  exact unitTensor_ne_zero hv

/-- **The same original complex becomes nonexact under scalar extension.**
Both actual mapped arrows are zero, while the middle coefficient module has
the nonzero element \(1\otimes1\). The native exactness test fails there.

Source: derived here. -/
theorem mapped_source_not_exact : ¬ (S.map F).Exact := by
  intro h
  have hv := (S.map F).moduleCat_exact_iff.mp h unitTensor
    (by change (F.map six).hom unitTensor = 0; rw [mapped_six_zero]; rfl)
  obtain ⟨x, hx⟩ := hv
  change (F.map (0 : M ⟶ M)).hom x = unitTensor at hx
  rw [F.map_zero] at hx
  change 0 = unitTensor at hx
  exact unitTensor_ne_zero hx.symm

/-- **The native homology model is the actual nonzero coefficient module.**
Both mapped arrows of this same original \(S\) are zero. The native
zero-arrow left-homology data gives \(H(S\circ F)\cong F(M)\).

Source: derived here. -/
def mappedHomologyIso : (S.map F).homology ≅ F.obj M :=
  (ShortComplex.LeftHomologyData.ofZeros (S.map F)
    (by change F.map (0 : M ⟶ M) = 0; exact F.map_zero)
    (by change F.map six = 0; exact mapped_six_zero)).homologyIso

/-- **The actual nonzero mapped homology class.** The inverse native
comparison sends \(1\otimes1\) to a class in \(H(S\circ F)\).

Source: derived here. -/
def coefficientClass : (S.map F).homology := mappedHomologyIso.inv.hom unitTensor

/-- **The actual mapped homology class is nonzero.** The forward native
comparison recovers the nonzero tensor \(1\otimes1\), so the displayed class
does not vanish.

Source: derived here. -/
theorem coefficientClass_ne_zero : coefficientClass ≠ 0 := by
  intro h
  have hv := congrArg (fun x : (S.map F).homology => mappedHomologyIso.hom.hom x) h
  simp only [map_zero] at hv
  change (mappedHomologyIso.inv ≫ mappedHomologyIso.hom).hom unitTensor = 0 at hv
  rw [Iso.inv_hom_id] at hv
  change unitTensor = 0 at hv
  exact unitTensor_ne_zero hv

/-- **The coefficient ring is genuinely nonflat over the integers.**
The integer \(6\) is regular, but its action on the nonzero element
\(1\in\mathbb Z/6\) is zero. The native regular-scalar property of flat
modules therefore rules out \(\operatorname{Flat}_{\mathbb Z}(R)\).

Source: derived here. -/
theorem coefficient_not_flat : ¬ Module.Flat ℤ R := by
  intro h
  letI := h
  have hr : IsRegular (6 : ℤ) :=
    ⟨fun x y hxy => mul_left_cancel₀ (by decide) hxy,
      fun x y hxy => mul_right_cancel₀ (by decide) hxy⟩
  have hi : Function.Injective (fun x : R => (6 : ℤ) • x) :=
    Module.Flat.isSMulRegular_of_isRegular (M := R) hr
  have hzero : (6 : ℤ) • (1 : R) = (6 : ℤ) • (0 : R) := by decide
  exact (by decide : (1 : R) ≠ 0) (hi hzero)

/-- **The individual-cokernel defect model applies to the same nonflat example.**
The zero original first arrow has its individual cokernel preserved. The
actual comparison gives \(H(S\circ F)\cong\ker(F e)\), with the original
cokernel descent \(e:\operatorname{coker}0\to M\).

Source: derived here. -/
def actualKernelDefectIso :
    (S.map F).homology ≅ kernel (F.map (ShortComplex.coefficientSourceDescent S)) :=
  ShortComplex.mappedHomologyKernelDefectIso S F

/-- **The original image-inclusion defect model applies to that same example.**
For the proved exact original pair, the actual comparison identifies its
nonzero mapped homology with the kernel of the mapped original image inclusion.

Source: derived here. -/
def actualImageKernelDefectIso :
    (S.map F).homology ≅ kernel (F.map (image.ι S.g)) :=
  ShortComplex.mappedHomologyImageKernelIso S source_exact F

/-- **The nonflat coefficient behavior retains one original complex.**
Its original six map is monic, its mapped six map is zero and nonmonic,
the mapped complex is nonexact, and its actual native homology class is nonzero.
All assertions use the same original \(S,F\).

Source: derived here. -/
theorem nonflat_original_complex_profile :
    Mono six ∧ F.map six = 0 ∧ ¬ Mono (F.map six) ∧
      ¬ (S.map F).Exact ∧ coefficientClass ≠ 0 ∧ ¬ Module.Flat ℤ R :=
  ⟨source_six_mono, mapped_six_zero, mapped_six_not_mono,
    mapped_source_not_exact, coefficientClass_ne_zero, coefficient_not_flat⟩

end MathlibExtTest.NonflatSixMappedHomologyDefect
