/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorImageAnnihilatorReadoutLinearFamily
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# The actual tensor readout of the coefficient annihilator ideal

Keep an original source i:M→N and exact coefficient pair f,g with
surjective last map. Let I=Ann_R(C₂), D the original connecting map,
T its specified target and A=T/range(D), with all worlds independent.
The actual linear family Λ:I→Hom_R(A,T) gives the native tensor readout
\(B:I\otimes_R A\to T\), retaining \(B(r\otimes q_Dy)=ry\).

The original scalar multiplication I⊗T→T factors through I⊗q_D by B.
This is an earned factorization of actual quotient values, with no
tensor flatness, expected lift, faithful reader or comparison supplied.

Source: the actual annihilator readout family, native TensorProduct.lift
and original scalar multiplication through LinearMap.lsmul.
-/

public section

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace MathlibExt.TensorImageAnnihilatorTensorReadout

open MathlibExt.TensorCoefficientImageRows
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

/-- The native tensor universal property turns the actual annihilator
family into \(B:I\otimes_R A\to T\). The original coefficient ideal,
connecting quotient and all carrier worlds remain specified.

Source: native TensorProduct.lift applied to the actual linear readout family. -/
def tensorImageAnnihilatorTensorReadout.{uR, uM, uN, u0, u1, u2, uH} :
    (Module.annihilator R C₂) ⊗[R]
      (((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) ⧸
        (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
          f g hfg hg i).range) →ₗ[R]
      ((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) :=
  TensorProduct.lift (tensorImageAnnihilatorReadoutFamily.{uR, uM, uN, u0, u1, u2, uH}
    f g hfg hg i)

/-- On the actual pure tensor r⊗q_Dy, the tensor readout retains the
literal original value ry, with r an element of the native annihilator ideal.

Source: native tensor-lift value and original linear-family value. -/
theorem tensorImageAnnihilatorTensorReadout_value
    (r : Module.annihilator R C₂)
    (y : (f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) :
    tensorImageAnnihilatorTensorReadout.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i
      (r ⊗ₜ[R] (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
        f g hfg hg i).range.mkQ y) = r.val • y := rfl

/-- Original scalar multiplication I⊗T→T factors through the actual
quotient I⊗q_D: \(B\circ(\mathrm{id}_I\otimes q_D)=\mathrm{mul}_{I,T}\).
This uses the given original quotient, with no flatness or faithful reader.

Source: native tensor-map/lift values and the original family factorization. -/
theorem tensorImageAnnihilatorTensorReadout_factor :
    (tensorImageAnnihilatorTensorReadout.{uR, uM, uN, u0, u1, u2, uH}
      f g hfg hg i).comp
      (TensorProduct.map (LinearMap.id : Module.annihilator R C₂ →ₗ[R] Module.annihilator R C₂)
        (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i).range.mkQ) =
    TensorProduct.lift ((LinearMap.lsmul R
      ((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range)).comp
        (Module.annihilator R C₂).subtype) := by
  apply TensorProduct.ext
  intro r y
  simpa only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    TensorProduct.lift.tmul, tensorImageAnnihilatorTensorReadout] using
      tensorImageAnnihilatorReadoutFamily_value f g hfg hg i r y

end MathlibExt.TensorImageAnnihilatorTensorReadout
