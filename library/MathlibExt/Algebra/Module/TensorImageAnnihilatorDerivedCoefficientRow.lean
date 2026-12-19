/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorImageAnnihilatorTensorReadout

/-!
# The original connecting coefficient row and its annihilator source map

Keep an original exact coefficient pair f,g with g surjective and
source i:M→N over an arbitrary commutative ring. Let D:K→T be the
original connecting map, A=T/range(D), q_D:T→A the native quotient and
I=Ann_R(C₂). All original worlds and the connecting height are independent.

The coefficient row D,q_D is exact with a surjective last map. For the
actual ideal inclusion j:I→R, its first tensor-image source map is zero:
every pure source value r⊗D(x) reads to rD(x)=0 through the native unit
tensor equivalence. This is earned from the original coefficient
annihilator, with no flatness or image comparison supplied.

Source: original quotient-zero membership, actual scalar boundary
annihilation and native tensor-unit values.
-/

public section

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace MathlibExt.TensorImageAnnihilatorDerivedCoefficientRow

open MathlibExt.TensorCoefficientImageRows
open MathlibExt.TensorCoefficientImageScalarObstructions
open MathlibExt.TensorImageAnnihilatorReadoutLinearFamily

universe uR uM uN u0 u1 u2 uH

variable {R : Type uR} [CommRing R]
variable {M : Type uM} {N : Type uN}
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable {C₀ : Type u0} {C₁ : Type u1} {C₂ : Type u2}
variable [AddCommGroup C₀] [Module R C₀] [AddCommGroup C₁] [Module R C₁]
variable [AddCommGroup C₂] [Module R C₂]
variable (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
variable (hfg : Function.Exact f g) (hg : Function.Surjective g) (i : M →ₗ[R] N)

/-- The actual original connecting map and its native range quotient
form an exact coefficient pair D,q_D. The row retains the original
kernel and quotient objects; no exactness outcome is assumed.

Source: native quotient-zero membership and original range representatives. -/
theorem tensorImageOriginalConnecting_rangeQuotient_exact :
    Function.Exact
      (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i)
      (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i).range.mkQ := by
  intro y
  constructor
  · exact Submodule.Quotient.mk_eq_zero.mp
  · rintro ⟨x, rfl⟩
    apply Submodule.Quotient.mk_eq_zero.mpr
    exact ⟨x, rfl⟩

/-- The original coefficient row's last map q_D is surjective, using
the actual native projection T→T/range(D).

Source: native quotient projection surjectivity. -/
theorem tensorImageOriginalConnecting_rangeQuotient_surjective :
    Function.Surjective
      (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i).range.mkQ :=
  Submodule.mkQ_surjective _

/-- For the actual inclusion j:I→R, the first image-source map of the
coefficient row D,q_D is zero. Its pure values reduce to rD(x)=0 through
native tensor-unit injectivity, retaining the original annihilator ideal.

Source: original boundary annihilation and native tensor image/source values. -/
theorem tensorImageAnnihilatorDerivedSourceImage_zero :
    tensorImageSourceMap
      (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i)
      (Module.annihilator R C₂).subtype = 0 := by
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  change (Module.annihilator R C₂).subtype.rTensor
      ((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) z.val = 0
  apply (TensorProduct.lid R
    ((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range)).injective
  rw [map_zero]
  obtain ⟨w, hw⟩ := z.property
  rw [← hw]
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul r x =>
      simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
      exact tensorImageOriginalConnecting_scalar_zero f g hfg hg i r.val
        (Module.mem_annihilator.mp r.property) x
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, add_zero]

end MathlibExt.TensorImageAnnihilatorDerivedCoefficientRow
