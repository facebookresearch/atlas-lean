/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorSourceKernelCoefficientMaps
public import MathlibExt.Algebra.Module.TensorCoefficientImageOriginalConnecting
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Scalar readouts of original coefficient image boundaries

Let R be a commutative ring, M and N arbitrary R-modules, and C₀ → C₁ → C₂
an original exact coefficient pair with surjective last map. All carrier
universes are independent; the native boundary may use any common lift height.
For the original source i:M→N, write D for the earned connecting linear map
from ker(i⊗id_C₂) to T=range(f_N)/range(imageMap_i).

An actual scalar r that kills C₂ also kills every original last kernel class
and every D-value. Thus range(D) lies in the kernel of scalar multiplication
on T. Native quotient lifting gives a scalar readout T/range(D)→T. A target
class with nonzero r-value proves that its further quotient class is nonzero.
No projectivity, flatness, faithful reader, or desired comparison is assumed.

Common notation: \(D\) is the original boundary, \(T\) its target, and
\(A=T/\operatorname{range}D\), \(q_D:T\to A\), \(\ell(q_Dy)=ry\).

Source: the public coefficient-kernel identity/zero/scalar equations, the
original native connecting linear map, and Submodule.liftQ.
-/

public section

noncomputable section

set_option autoImplicit false

namespace MathlibExt.TensorCoefficientImageScalarObstructions

open MathlibExt.TensorSourceKernelCoefficients
open MathlibExt.TensorCoefficientImageRows

universe uR uM uN u0 u1 u2 uH

variable {R : Type uR} [CommRing R]
variable {M : Type uM} {N : Type uN}
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable {C₀ : Type u0} {C₁ : Type u1} {C₂ : Type u2}
variable [AddCommGroup C₀] [Module R C₀] [AddCommGroup C₁] [Module R C₁]
variable [AddCommGroup C₂] [Module R C₂]

/-- For the original map i:M→N and a scalar r killing every coefficient c∈C₂,
every actual tensor-kernel class x satisfies r•x=0. The original tensor values
and independent worlds remain fixed.

\(rC_2=0\Longrightarrow rx=0\) for each original tensor-kernel class \(x\).

Source: public kernel coefficient identity/zero/scalar laws applied to r•id_C₂. -/
theorem sourceTensorKernel_scalar_annihilator (i : M →ₗ[R] N) (r : R)
    (hr : ∀ c : C₂, r • c = 0) (x : (i.rTensor C₂).ker) : r • x = 0 := by
  have hc : r • (LinearMap.id : C₂ →ₗ[R] C₂) = 0 := by
    apply LinearMap.ext
    intro c
    exact hr c
  have hmap := sourceTensorKernelCoefficientMap_smul i r
    (LinearMap.id : C₂ →ₗ[R] C₂)
  rw [hc, sourceTensorKernelCoefficientMap_zero, sourceTensorKernelCoefficientMap_id] at hmap
  have he := congrArg (fun f : (i.rTensor C₂).ker →ₗ[R] (i.rTensor C₂).ker => f x) hmap
  change (0 : (i.rTensor C₂).ker) = r • x at he
  exact he.symm

/-- For the original exact pair f,g with g surjective and source i, a scalar r
killing C₂ kills every actual connecting value: r•D(x)=0 in the original target
T=range(f_N)/range(imageMap_i), at any common lift height uH.

\(rD(x)=0\) for every original last kernel class \(x\).

Source: actual kernel coefficient annihilation and native boundary linearity. -/
theorem tensorImageOriginalConnecting_scalar_zero
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (i : M →ₗ[R] N)
    (r : R) (hr : ∀ c : C₂, r • c = 0) (x : (i.rTensor C₂).ker) :
    r • tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
      f g hfg hg i x = 0 := by
  rw [← map_smul, sourceTensorKernel_scalar_annihilator i r hr, map_zero]

/-- With original data f,g,i and a scalar r killing C₂, the actual range of D
lies in ker(r•id_T). This is an earned containment in the original target T,
not an assumed short exact sequence or comparison isomorphism.

\(\operatorname{range}D\leq\ker(r\,\mathrm{id}_T)\).

Source: actual pointwise boundary annihilation and native linear-map range membership. -/
theorem tensorImageOriginalConnecting_range_le_scalar_kernel
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (i : M →ₗ[R] N)
    (r : R) (hr : ∀ c : C₂, r • c = 0) :
    (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i).range ≤
      (r • (LinearMap.id :
        ((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) →ₗ[R]
        ((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range))).ker := by
  rintro y ⟨x, rfl⟩
  change r • tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
    f g hfg hg i x = 0
  exact tensorImageOriginalConnecting_scalar_zero f g hfg hg i r hr x

/-- For original f,g,i and r killing C₂, native quotient lifting gives the
actual scalar readout T/range(D)→T, sending [y] to r•y. Kernel containment is
proved from the original boundary; no chosen quotient inverse is an input.

\(\ell:A\to T,\quad\ell(q_Dy)=ry\).

Source: earned range(D)≤ker(r•id_T) and native Submodule.liftQ. -/
def tensorImageConnectingScalarReadout.{uR, uM, uN, u0, u1, u2, uH}
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (i : M →ₗ[R] N)
    (r : R) (hr : ∀ c : C₂, r • c = 0) :
    (((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) ⧸
      (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i).range) →ₗ[R]
        ((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) :=
  (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i).range.liftQ
    (r • LinearMap.id)
    (tensorImageOriginalConnecting_range_le_scalar_kernel f g hfg hg i r hr)

/-- For an actual original target y∈T, the scalar readout retains the literal
value readout([y])=r•y. The first image quotient and the further range(D)
quotient remain the specified native quotients.

\(\ell(q_Dy)=ry\) for the specified original representative \(y\in T\).

Source: native quotient-lift value at the actual original representative. -/
theorem tensorImageConnectingScalarReadout_mkQ
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (i : M →ₗ[R] N)
    (r : R) (hr : ∀ c : C₂, r • c = 0)
    (y : (f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) :
    tensorImageConnectingScalarReadout.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i r hr
      ((tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i).range.mkQ y) =
        r • y := rfl

/-- If an actual target y has nonzero r-value, then y has no original native
connecting preimage. The scalar r kills C₂, so every D-value is killed by r.

\(ry\ne0\Longrightarrow y\notin\operatorname{range}D\).

Source: the earned scalar boundary equation and the specified target witness. -/
theorem tensorImageOriginalConnecting_scalar_nonzero_no_preimage
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (i : M →ₗ[R] N)
    (r : R) (hr : ∀ c : C₂, r • c = 0)
    (y : (f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) (hy : r • y ≠ 0) :
    ¬ ∃ x : (i.rTensor C₂).ker,
      tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i x = y := by
  rintro ⟨x, hx⟩
  have he := tensorImageOriginalConnecting_scalar_zero f g hfg hg i r hr x
  rw [hx] at he
  exact hy he

/-- For the same actual scalar witness r•y≠0, the original further quotient
class [y]∈T/range(D) is nonzero. The conclusion records a genuine cokernel
obstruction rather than a failure of an assumed faithful tensor reader.

\(ry\ne0\Longrightarrow q_Dy\ne0\).

Source: native quotient-zero membership and the earned no-preimage criterion. -/
theorem tensorImageOriginalConnecting_scalar_nonzero_cokernel_class
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (i : M →ₗ[R] N)
    (r : R) (hr : ∀ c : C₂, r • c = 0)
    (y : (f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) (hy : r • y ≠ 0) :
    (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i).range.mkQ y ≠ 0 := by
  intro h
  have hm := Submodule.Quotient.mk_eq_zero.mp h
  obtain ⟨x, hx⟩ := hm
  exact tensorImageOriginalConnecting_scalar_nonzero_no_preimage f g hfg hg i r hr y hy ⟨x, hx⟩

end MathlibExt.TensorCoefficientImageScalarObstructions
