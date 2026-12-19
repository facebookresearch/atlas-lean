/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorCoefficientImageScalarKernelCharts

/-!
# Actual exact rows of original scalar boundary readouts

Let R be a commutative ring and f:C₀→C₁, g:C₁→C₂ an original exact
coefficient pair with g surjective. For the original source i:M→N and a
scalar r annihilating C₂, let D be the native original connecting map,
T its specified image quotient, and ℓ:T/range(D)→T the earned scalar
readout. The carrier worlds and common lift height remain independent.

Restrict the actual readout to range(r•id_T). Its value at [y] is r•y,
so it is surjective by original scalar-image representatives. The row
ker(ℓ) → T/range(D) → range(r•id_T) is exact with an injective first map.
This uses native restrictions rather than a second short-complex factory;
its original kernel is the residual kernel computed in the kernel chart.

Common notation: \(D\) is the original boundary, \(T\) its target, and
\(A=T/\operatorname{range}D\), \(q_D:T\to A\), \(\ell(q_Dy)=ry\).

Source: the original readout, its earned range equality, native codRestrict
and the two actual kernel/range universal properties.
-/

public section

noncomputable section

set_option autoImplicit false

namespace MathlibExt.TensorCoefficientImageScalarExactRows

open MathlibExt.TensorCoefficientImageRows
open MathlibExt.TensorCoefficientImageScalarObstructions
open MathlibExt.TensorCoefficientImageScalarKernelCharts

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

/-- The original scalar readout restricts to its earned scalar image,
T/range(D)→range(r•id_T). This map keeps original representatives and
supplies no separate range or exactness hypothesis.

\(\rho:A\to\operatorname{range}(r\,\mathrm{id}_T),\quad\rho(q_Dy)=ry\).

Source: native codRestrict and the proved original readout range equality. -/
def tensorImageConnectingScalarRangeReadout.{uR, uM, uN, u0, u1, u2, uH} :
    (((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) ⧸
      (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
        f g hfg hg i).range) →ₗ[R]
      (r • (LinearMap.id :
        ((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) →ₗ[R]
        ((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range))).range :=
  (tensorImageConnectingScalarReadout.{uR, uM, uN, u0, u1, u2, uH}
    f g hfg hg i r hr).codRestrict _ (by
      intro z
      obtain ⟨y, rfl⟩ := (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
        f g hfg hg i).range.mkQ_surjective z
      exact ⟨y, rfl⟩)

/-- At the actual original target y∈T, the range-restricted readout has
literal underlying value r•y. Its codomain remains the actual scalar image.

\((\rho(q_Dy))_{\rm val}=ry\).

Source: native codRestrict value and original scalar quotient readout. -/
theorem tensorImageConnectingScalarRangeReadout_value
    (y : (f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) :
    (tensorImageConnectingScalarRangeReadout.{uR, uM, uN, u0, u1, u2, uH}
      f g hfg hg i r hr
        ((tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
          f g hfg hg i).range.mkQ y)).val = r • y := rfl

/-- The actual range readout is surjective: for a scalar-image value r•y,
the original representative [y] is a preimage. This earns the final
surjectivity in the exact row without surjectivity of r•id_T on T.

\(\rho\text{ is surjective}\), with preimage \(q_Dy\) for the value \(ry\).

Source: original scalar-image membership and native quotient-readout values. -/
theorem tensorImageConnectingScalarRangeReadout_surjective :
    Function.Surjective (tensorImageConnectingScalarRangeReadout.{uR, uM, uN, u0, u1, u2, uH}
      f g hfg hg i r hr) := by
  intro z
  obtain ⟨y, hy⟩ := z.property
  refine ⟨(tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
    f g hfg hg i).range.mkQ y, ?_⟩
  apply Subtype.ext
  exact hy

/-- The actual residual-kernel inclusion followed by the scalar range
readout is exact. For an original cokernel class x, vanishing of its
readout is precisely membership in ker(ℓ), retaining that same x as a lift.

\(\ker\ell\longrightarrow A\overset\rho\longrightarrow\operatorname{range}(r\,\mathrm{id}_T)\) is exact.

Source: native kernel membership and the actual range-restricted map. -/
theorem tensorImageConnectingScalarRangeReadout_exact :
    Function.Exact
      (tensorImageConnectingScalarReadout.{uR, uM, uN, u0, u1, u2, uH}
        f g hfg hg i r hr).ker.subtype
      (tensorImageConnectingScalarRangeReadout.{uR, uM, uN, u0, u1, u2, uH}
        f g hfg hg i r hr) := by
  intro x
  constructor
  · intro hx
    refine ⟨⟨x, ?_⟩, rfl⟩
    exact congrArg Subtype.val hx
  · rintro ⟨y, rfl⟩
    apply Subtype.ext
    exact y.property

/-- The first map of the original scalar exact row is injective. Together
with earned exactness and the explicit range surjectivity, this gives the
actual algebraic short exact row at any common lift height.

\(\ker\ell\hookrightarrow A\) is the injective original subtype map.

Source: native injectivity of the actual residual-kernel subtype inclusion. -/
theorem tensorImageConnectingScalarResidualKernel_injective :
    Function.Injective
      (tensorImageConnectingScalarReadout.{uR, uM, uN, u0, u1, u2, uH}
        f g hfg hg i r hr).ker.subtype :=
  Subtype.val_injective

end MathlibExt.TensorCoefficientImageScalarExactRows
