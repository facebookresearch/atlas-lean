/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorCoefficientImageScalarKernelCharts

/-!
# Further cokernel obstructions of original scalar boundary readouts

For an arbitrary original exact coefficient pair f,g with g surjective,
source i:M→N and scalar r annihilating C₂, write D for the native original
connecting map and ℓ:T/range(D)→T for its scalar readout. All ring/module
worlds and the common lift height are independent.

An actual target annihilator s*r earns s•ℓ(z)=0 for every original class z.
Consequently a specified y∈T with s•y≠0 has no readout preimage and a
nonzero class in T/range(ℓ). This is a further genuine quotient obstruction,
distinct from the original connecting cokernel T/range(D).

Common notation: \(D\) is the original boundary, \(T\) its target, and
\(A=T/\operatorname{range}D\), \(q_D:T\to A\), \(\ell(q_Dy)=ry\).
\(q_{\operatorname{range}\ell}:T\to T/\operatorname{range}\ell\) is the further cokernel projection.

Source: original scalar-readout values, native scalar associativity and
quotient-zero membership. No faithful reader or desired range is assumed.
-/

public section

noncomputable section

set_option autoImplicit false

namespace MathlibExt.TensorCoefficientImageScalarReadoutObstructions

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

/-- An actual s*r-annihilator of the original target T kills every scalar
readout value after multiplication by s. The statement preserves the
specified original connecting quotient and its scalar r.

\((sr)T=0\Longrightarrow s\ell(z)=0\) for each original \(z\in A\).

Source: original readout values, quotient surjectivity and scalar associativity. -/
theorem tensorImageConnectingScalarReadout_value_annihilator
    (s : R) (hT : ∀ y : (f.lTensor N).range ⧸ (tensorImageSourceMap f i).range,
      (s * r) • y = 0)
    (z : ((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) ⧸
      (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
        f g hfg hg i).range) :
    s • tensorImageConnectingScalarReadout.{uR, uM, uN, u0, u1, u2, uH}
      f g hfg hg i r hr z = 0 := by
  obtain ⟨y, rfl⟩ := (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
    f g hfg hg i).range.mkQ_surjective z
  rw [tensorImageConnectingScalarReadout_mkQ, smul_smul]
  exact hT y

/-- Under the same actual target annihilator, a specified y∈T with
s•y≠0 has no scalar-readout preimage. This detects failure of surjectivity
without imposing an expected comparison or a faithful tensor action.

\((sr)T=0,\ sy\ne0\Longrightarrow y\notin\operatorname{range}\ell\).

Source: the earned readout-value annihilator and the literal nonzero witness. -/
theorem tensorImageConnectingScalarReadout_nonzero_no_preimage
    (s : R) (hT : ∀ y : (f.lTensor N).range ⧸ (tensorImageSourceMap f i).range,
      (s * r) • y = 0)
    (y : (f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) (hy : s • y ≠ 0) :
    ¬ ∃ z : ((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) ⧸
      (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
        f g hfg hg i).range,
      tensorImageConnectingScalarReadout.{uR, uM, uN, u0, u1, u2, uH}
        f g hfg hg i r hr z = y := by
  rintro ⟨z, hz⟩
  have he := tensorImageConnectingScalarReadout_value_annihilator f g hfg hg i r hr s hT z
  rw [hz] at he
  exact hy he

/-- The same literal target witness gives a nonzero class [y] in the
further cokernel T/range(ℓ). The quotient is the actual scalar-readout
cokernel, rather than an asserted abstract obstruction object.

\((sr)T=0,\ sy\ne0\Longrightarrow q_{\operatorname{range}\ell}(y)\ne0\).

Source: native quotient-zero membership and the proved absence of a readout preimage. -/
theorem tensorImageConnectingScalarReadout_nonzero_cokernel_class
    (s : R) (hT : ∀ y : (f.lTensor N).range ⧸ (tensorImageSourceMap f i).range,
      (s * r) • y = 0)
    (y : (f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) (hy : s • y ≠ 0) :
    (tensorImageConnectingScalarReadout.{uR, uM, uN, u0, u1, u2, uH}
      f g hfg hg i r hr).range.mkQ y ≠ 0 := by
  intro he
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_eq_zero.mp he
  exact tensorImageConnectingScalarReadout_nonzero_no_preimage f g hfg hg i r hr s hT y hy
    ⟨z, hz⟩

end MathlibExt.TensorCoefficientImageScalarReadoutObstructions
