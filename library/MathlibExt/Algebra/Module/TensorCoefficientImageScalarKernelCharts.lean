/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorCoefficientImageScalarObstructions
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Residual kernels and observed quotients of scalar boundary readouts

Let R be a commutative ring, i:M→N an original source, and f:C₀→C₁,
g:C₁→C₂ an exact coefficient pair with g surjective. The original connecting
map is D:ker(i⊗id_C₂)→T, where T is the specified image quotient. A scalar
r annihilating C₂ earns range(D)≤ker(r•id_T) and the native scalar readout
ℓ:T/range(D)→T. Every module world and the common lift height is independent.

The actual residual kernel of ℓ is the image of ker(r•id_T) under the
original quotient projection. Its range is exactly the original scalar
image. The native first isomorphism law therefore identifies the quotient
by this residual kernel with that scalar image, retaining [y]↦r•y. In
particular, ℓ is injective precisely when the original boundary exhausts
the scalar kernel. No faithful reader or desired chart is an input.

Common notation: \(D\) is the original boundary, \(T\) its target, and
\(A=T/\operatorname{range}D\), \(q_D:T\to A\), \(\ell(q_Dy)=ry\).
\(q_{\ker\ell}\) is the residual-kernel projection and \(\chi\) the earned observed chart.

Source: the earned original scalar readout, Submodule.ker_liftQ,
Submodule.range_liftQ, and LinearMap.quotKerEquivRange.
-/

public section

noncomputable section

set_option autoImplicit false

namespace MathlibExt.TensorCoefficientImageScalarKernelCharts

open MathlibExt.TensorCoefficientImageRows
open MathlibExt.TensorCoefficientImageScalarObstructions

universe uR uM uN u0 u1 u2 uH

variable {R : Type uR} [CommRing R]
variable {M : Type uM} {N : Type uN}
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable {C₀ : Type u0} {C₁ : Type u1} {C₂ : Type u2}
variable [AddCommGroup C₀] [Module R C₀] [AddCommGroup C₁] [Module R C₁]
variable [AddCommGroup C₂] [Module R C₂]
variable (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
variable (hfg : Function.Exact f g) (hg : Function.Surjective g) (i : M →ₗ[R] N)
variable (r : R) (hr : ∀ c : C₂, r • c = 0)

/-- For the original data and scalar witness, the residual kernel of
ℓ:T/range(D)→T is q(ker(r•id_T)), with q the specified original projection.
The equality uses the actual boundary range and neither enlarges the
quotient nor assumes an isomorphism.

\(\ker\ell=q_D\bigl(\ker(r\,\mathrm{id}_T)\bigr)\).

Source: the original readout and native quotient-lift kernel formula. -/
theorem tensorImageConnectingScalarReadout_kernel :
    (tensorImageConnectingScalarReadout.{uR, uM, uN, u0, u1, u2, uH}
      f g hfg hg i r hr).ker =
    (r • (LinearMap.id :
      ((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) →ₗ[R]
      ((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range))).ker.map
      (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
        f g hfg hg i).range.mkQ := by
  exact Submodule.ker_liftQ _ _ _

/-- The same actual scalar readout has precisely the scalar image
range(ℓ)=range(r•id_T). Original representatives survive this equality;
surjectivity of ℓ is not assumed.

\(\operatorname{range}\ell=\operatorname{range}(r\,\mathrm{id}_T)\).

Source: native quotient-lift range and the earned original readout. -/
theorem tensorImageConnectingScalarReadout_range :
    (tensorImageConnectingScalarReadout.{uR, uM, uN, u0, u1, u2, uH}
      f g hfg hg i r hr).range =
    (r • (LinearMap.id :
      ((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) →ₗ[R]
      ((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range))).range := by
  exact Submodule.range_liftQ _ _ _

/-- Native first isomorphism gives the actual observed quotient
(T/range(D))/ker(ℓ)≃range(r•id_T). The original boundary range, scalar
kernel, coefficient witnesses and all worlds remain specified.

\(\chi:A/\ker\ell\overset\sim\longrightarrow\operatorname{range}(r\,\mathrm{id}_T)\).

Source: LinearMap.quotKerEquivRange and the proved scalar-image equality. -/
def tensorImageConnectingScalarQuotKernelEquiv.{uR, uM, uN, u0, u1, u2, uH} :
    ((((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) ⧸
      (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
        f g hfg hg i).range) ⧸
      (tensorImageConnectingScalarReadout.{uR, uM, uN, u0, u1, u2, uH}
        f g hfg hg i r hr).ker) ≃ₗ[R]
      (r • (LinearMap.id :
        ((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) →ₗ[R]
        ((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range))).range :=
  (tensorImageConnectingScalarReadout.{uR, uM, uN, u0, u1, u2, uH}
    f g hfg hg i r hr).quotKerEquivRange.trans
      (LinearEquiv.ofEq _ _ (tensorImageConnectingScalarReadout_range f g hfg hg i r hr))

/-- At the two actual quotient projections of y∈T, the earned observed
quotient chart still reads the literal scalar value r•y in T. No inverse
representative or chosen lift enters the formula.

\(\chi(q_{\ker\ell}(q_Dy))=ry\) as an original value in \(T\).

Source: native first-isomorphism value and original scalar-readout value. -/
theorem tensorImageConnectingScalarQuotKernelEquiv_value
    (y : (f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) :
    (tensorImageConnectingScalarQuotKernelEquiv.{uR, uM, uN, u0, u1, u2, uH}
      f g hfg hg i r hr
        ((tensorImageConnectingScalarReadout.{uR, uM, uN, u0, u1, u2, uH}
          f g hfg hg i r hr).ker.mkQ
            ((tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
              f g hfg hg i).range.mkQ y))).val = r • y := by
  rfl

/-- The original scalar readout is injective exactly when
range(D)=ker(r•id_T). The forward direction recovers an actual D-preimage
of every scalar-kernel value through q(y)=0; the reverse direction uses
the original quotient kernel formula.

\(\ell\text{ injective}\iff\operatorname{range}D=\ker(r\,\mathrm{id}_T)\).

Source: native quotient-zero membership and earned range containment. -/
theorem tensorImageConnectingScalarReadout_injective_iff :
    Function.Injective (tensorImageConnectingScalarReadout.{uR, uM, uN, u0, u1, u2, uH}
      f g hfg hg i r hr) ↔
    (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i).range =
      (r • (LinearMap.id :
        ((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) →ₗ[R]
        ((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range))).ker := by
  constructor
  · intro h
    apply le_antisymm
    · exact tensorImageOriginalConnecting_range_le_scalar_kernel f g hfg hg i r hr
    · intro y hy
      have he : tensorImageConnectingScalarReadout.{uR, uM, uN, u0, u1, u2, uH}
          f g hfg hg i r hr
            ((tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
              f g hfg hg i).range.mkQ y) = 0 := by
        rw [tensorImageConnectingScalarReadout_mkQ]
        exact hy
      have hq : (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
          f g hfg hg i).range.mkQ y = 0 := h (by simpa only [map_zero] using he)
      exact Submodule.Quotient.mk_eq_zero.mp hq
  · intro h
    apply LinearMap.ker_eq_bot.mp
    exact Submodule.ker_liftQ_eq_bot _ _ _ h.ge

/-- Surjectivity of the original scalar readout is equivalent to
surjectivity of r•id_T on the original target. This criterion retains a
possibly noninvertible scalar and does not assume faithful tensor action.

\(\ell\text{ surjective}\iff r\,\mathrm{id}_T\text{ surjective}\).

Source: the proved equality of actual ranges and the native range-top criterion. -/
theorem tensorImageConnectingScalarReadout_surjective_iff :
    Function.Surjective (tensorImageConnectingScalarReadout.{uR, uM, uN, u0, u1, u2, uH}
      f g hfg hg i r hr) ↔
    Function.Surjective (r • (LinearMap.id :
      ((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) →ₗ[R]
      ((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range))) := by
  constructor
  · intro h
    apply LinearMap.range_eq_top.mp
    rw [← tensorImageConnectingScalarReadout_range f g hfg hg i r hr]
    exact LinearMap.range_eq_top.mpr h
  · intro h
    apply LinearMap.range_eq_top.mp
    rw [tensorImageConnectingScalarReadout_range f g hfg hg i r hr]
    exact LinearMap.range_eq_top.mpr h

end MathlibExt.TensorCoefficientImageScalarKernelCharts
