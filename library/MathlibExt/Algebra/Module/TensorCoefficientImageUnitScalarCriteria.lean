/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorCoefficientImageScalarKernelCharts

/-!
# Unit-scalar criteria for original coefficient boundary readouts

Keep an original exact coefficient pair f,g with g surjective, source
i:M→N and scalar r annihilating C₂. Every ring/module world and the common
connecting height is independent. When r is an actual unit, the original
last tensor kernel vanishes and so does its native connecting map.

The scalar boundary readout T/range(D)→T is then bijective. Its injectivity
is earned from range(D)≤ker(r•id_T) and invertible scalar action; an actual
inverse scalar gives original quotient representatives for surjectivity.
This contrasts with the nonunit polynomial readout obstruction without
introducing an expected isomorphism or a new equivalence factory.

Common notation: \(D\) is the original boundary, \(T\) its target, and
\(A=T/\operatorname{range}D\), \(q_D:T\to A\), \(\ell(q_Dy)=ry\).

Source: actual coefficient annihilation, the sharp scalar-kernel criterion,
native unit identities and original quotient-readout values.
-/

public section

noncomputable section

set_option autoImplicit false

namespace MathlibExt.TensorCoefficientImageUnitScalarCriteria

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

/-- An actual unit scalar r annihilating C₂ forces each original last
tensor-kernel class x to be zero. Only the actual scalar witness and
unit identities enter; no tensor-flatness or reader faithfulness is assumed.

\(r\in R^\times,\ rC_2=0\Longrightarrow x=0\) for each original last kernel class.

Source: earned source tensor-kernel annihilation and the inverse unit action. -/
theorem sourceTensorKernel_eq_zero_of_unit (i : M →ₗ[R] N)
    (r : R) (hr : ∀ c : C₂, r • c = 0) (hu : IsUnit r)
    (x : (i.rTensor C₂).ker) : x = 0 := by
  obtain ⟨u, rfl⟩ := hu
  have he := sourceTensorKernel_scalar_annihilator i (u : R) hr x
  have hi := congrArg (fun z : (i.rTensor C₂).ker => ((u⁻¹ : Rˣ) : R) • z) he
  simpa [smul_smul] using hi

/-- Under the same unit scalar witness, every original connecting value
D(x) is zero. The assertion concerns the specified original target and
retains all exactness, last-surjectivity and carrier data.

\(r\in R^\times,\ rC_2=0\Longrightarrow D(x)=0\).

Source: the actual zero last kernel and original connecting linearity. -/
theorem tensorImageOriginalConnecting_zero_of_unit
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (i : M →ₗ[R] N)
    (r : R) (hr : ∀ c : C₂, r • c = 0) (hu : IsUnit r)
    (x : (i.rTensor C₂).ker) :
    tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i x = 0 := by
  rw [sourceTensorKernel_eq_zero_of_unit i r hr hu x, map_zero]

/-- The actual scalar readout is bijective when its annihilating scalar
r is a unit. Injectivity uses the sharp original scalar-kernel criterion;
for y∈T, the original class [u⁻¹•y] is a surjective preimage.

\(r\in R^\times,\ rC_2=0\Longrightarrow\ell\text{ is bijective}\).

Source: earned original range containment, unit identities and native quotient values. -/
theorem tensorImageConnectingScalarReadout_bijective_of_unit
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (i : M →ₗ[R] N)
    (r : R) (hr : ∀ c : C₂, r • c = 0) (hu : IsUnit r) :
    Function.Bijective (tensorImageConnectingScalarReadout.{uR, uM, uN, u0, u1, u2, uH}
      f g hfg hg i r hr) := by
  obtain ⟨u, rfl⟩ := hu
  constructor
  · apply (tensorImageConnectingScalarReadout_injective_iff f g hfg hg i (u : R) hr).mpr
    apply le_antisymm
    · exact tensorImageOriginalConnecting_range_le_scalar_kernel f g hfg hg i (u : R) hr
    · intro y hy
      have he : (u : R) • y = 0 := hy
      have hi := congrArg
        (fun z : (f.lTensor N).range ⧸ (tensorImageSourceMap f i).range =>
          ((u⁻¹ : Rˣ) : R) • z) he
      have hz : y = 0 := by simpa [smul_smul] using hi
      rw [hz]
      exact Submodule.zero_mem _
  · intro y
    refine ⟨(tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
      f g hfg hg i).range.mkQ (((u⁻¹ : Rˣ) : R) • y), ?_⟩
    rw [tensorImageConnectingScalarReadout_mkQ]
    simp [smul_smul]

end MathlibExt.TensorCoefficientImageUnitScalarCriteria
