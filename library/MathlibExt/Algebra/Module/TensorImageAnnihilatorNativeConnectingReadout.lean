/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorImageAnnihilatorDerivedCoefficientRow
public import MathlibExt.Algebra.Module.TensorCoefficientImageConnectingLifts
public import MathlibExt.Algebra.Module.TensorCoefficientImageConnectingValues

/-!
# Actual native connecting readout of the coefficient-annihilator inclusion

Let I=Ann_R(C₂), D:K→T the original native connecting map, A=T/range(D),
and j:I→R the actual ideal inclusion. The coefficient pair D,q_D is
exact with surjective last map. Its original tensor image source map
for j is zero, earned from actual coefficient annihilation.

Native quotient lifting gives an actual target readout η for the
connecting map of j with coefficients D,q_D. It retains the original
tensor-unit value η([z])=lid_R,T(z). On the actual kernel of j⊗id_A,
\(\eta\delta_{j,D,q_D}=B|_{\ker(j\otimes\mathrm{id}_A)}\), where B
is the coefficient-annihilator tensor readout. Both original and this
new connecting height are independent. No chart isomorphism, desired
connecting equality, flatness or faithful reader is assumed.

Source: original individual lifts, native connecting values, the earned
zero image source map and actual tensor-unit factorization.
-/

public section

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace MathlibExt.TensorImageAnnihilatorNativeConnectingReadout

open MathlibExt.TensorCoefficientImageRows
open MathlibExt.TensorImageAnnihilatorTensorReadout
open MathlibExt.TensorImageAnnihilatorDerivedCoefficientRow

universe uR uM uN u0 u1 u2 uH uV

variable {R : Type uR} [CommRing R]
variable {M : Type uM} {N : Type uN}
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable {C₀ : Type u0} {C₁ : Type u1} {C₂ : Type u2}
variable [AddCommGroup C₀] [Module R C₀] [AddCommGroup C₁] [Module R C₁]
variable [AddCommGroup C₂] [Module R C₂]
variable (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
variable (hfg : Function.Exact f g) (hg : Function.Surjective g) (i : M →ₗ[R] N)

/-- Native quotient lifting gives η from the actual image quotient for
the coefficient row D,q_D and source j:I→R to the original target T.
Its containment is earned from the proved zero image-source map.

Source: native tensor-unit map, original image inclusion and Submodule.liftQ. -/
def tensorImageAnnihilatorNativeTargetReadout.{uR, uM, uN, u0, u1, u2, uH} :
    ((tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
      f g hfg hg i).lTensor R).range ⧸
      (tensorImageSourceMap
        (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i)
        (Module.annihilator R C₂).subtype).range →ₗ[R]
    ((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) :=
  (tensorImageSourceMap
    (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i)
    (Module.annihilator R C₂).subtype).range.liftQ
    ((TensorProduct.lid R
      ((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range)).toLinearMap.comp
        ((tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
          f g hfg hg i).lTensor R).range.subtype) (by
      rw [tensorImageAnnihilatorDerivedSourceImage_zero, LinearMap.range_zero]
      exact bot_le)

/-- The actual target readout retains η([z])=lid_R,T(z.val) on every
original image representative z. No inverse chart or chosen lift enters.

Source: native quotient-lift value and original tensor-unit evaluation. -/
theorem tensorImageAnnihilatorNativeTargetReadout_mkQ
    (z : ((tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
      f g hfg hg i).lTensor R).range) :
    tensorImageAnnihilatorNativeTargetReadout.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i
      ((tensorImageSourceMap
        (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i)
        (Module.annihilator R C₂).subtype).range.mkQ z) =
    TensorProduct.lid R ((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) z.val := rfl

/-- The actual tensor readout B factors the native source tensor map
through the unit reader:
\(B\circ(q_D)_I=\operatorname{lid}_{R,T}\circ j_T\).
The quotient q_D and ideal inclusion j are the specified original maps.

Source: native tensor values and the original annihilator tensor-readout formula. -/
theorem tensorImageAnnihilatorTensorReadout_unit_source :
    (tensorImageAnnihilatorTensorReadout.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i).comp
      (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
        f g hfg hg i).range.mkQ.lTensor (Module.annihilator R C₂) =
    (TensorProduct.lid R
      ((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range)).toLinearMap.comp
        ((Module.annihilator R C₂).subtype.rTensor
          ((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range)) := by
  apply TensorProduct.ext
  intro r y
  simpa only [LinearMap.comp_apply, LinearMap.lTensor_tmul,
    LinearMap.rTensor_tmul, TensorProduct.lid_tmul] using
      tensorImageAnnihilatorTensorReadout_value f g hfg hg i r y

/-- The original native connecting map for j with coefficients D,q_D
is read exactly by B on ker(j⊗id_A). The equality is earned from actual
individual lifts; original height uH and new height uV are independent.

Source: original connecting value formula and the proved unit-source factorization. -/
theorem tensorImageAnnihilatorNativeConnectingReadout_eq :
    (tensorImageAnnihilatorNativeTargetReadout.{uR, uM, uN, u0, u1, u2, uH}
      f g hfg hg i).comp
      (tensorImageOriginalConnecting.{uR, uR, uR, max uM u2, max uN u1, max uN u1, uV}
        (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i)
        (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i).range.mkQ
        (tensorImageOriginalConnecting_rangeQuotient_exact f g hfg hg i)
        (tensorImageOriginalConnecting_rangeQuotient_surjective f g hfg hg i)
        (Module.annihilator R C₂).subtype) =
    (tensorImageAnnihilatorTensorReadout.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i).domRestrict
      ((Module.annihilator R C₂).subtype.rTensor
        (((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) ⧸
          (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
            f g hfg hg i).range)).ker := by
  apply LinearMap.ext
  intro x
  obtain ⟨y, z, hy, hz⟩ := tensorImageOriginalConnecting_individual_lifts
    (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i)
    (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i).range.mkQ
    (tensorImageOriginalConnecting_rangeQuotient_exact f g hfg hg i)
    (tensorImageOriginalConnecting_rangeQuotient_surjective f g hfg hg i)
    (Module.annihilator R C₂).subtype x
  simp only [LinearMap.comp_apply, LinearMap.domRestrict_apply]
  rw [tensorImageOriginalConnecting_eq _ _ _ _ _ x y z hy hz,
    tensorImageAnnihilatorNativeTargetReadout_mkQ, hz]
  have hv := LinearMap.congr_fun
    (tensorImageAnnihilatorTensorReadout_unit_source f g hfg hg i) y
  exact hv.symm.trans (congrArg
    (tensorImageAnnihilatorTensorReadout.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i) hy)

end MathlibExt.TensorImageAnnihilatorNativeConnectingReadout
