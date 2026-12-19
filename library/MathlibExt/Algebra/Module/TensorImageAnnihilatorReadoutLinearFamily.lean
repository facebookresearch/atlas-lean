/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorCoefficientImageScalarObstructions
public import Mathlib.RingTheory.Ideal.Maps

/-!
# The actual linear family of annihilator scalar boundary readouts

Fix an original exact coefficient pair f:C₀→C₁, g:C₁→C₂ with g
surjective, and source i:M→N over an arbitrary commutative ring R. Let
D be the original connecting map, T its specified image quotient and
A=T/range(D). The native ideal I=Module.annihilator R C₂ supplies the
actual coefficient scalar witnesses, with all carrier worlds independent.

The original quotient readouts form an R-linear family
\(\Lambda:I\to\operatorname{Hom}_R(A,T)\), retaining
\(\Lambda(r)(q_Dy)=ry\). Its kernel is the restriction of the actual
target annihilator to I. Thus the family is zero precisely when every
coefficient-annihilator scalar also annihilates T. No faithful reader or
expected target annihilator is assumed.

Source: native Module.annihilator, the earned original scalar readouts,
their actual quotient values and native quotient surjectivity.
-/

public section

noncomputable section

set_option autoImplicit false

namespace MathlibExt.TensorImageAnnihilatorReadoutLinearFamily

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

/-- Native coefficient annihilators form the actual linear readout
family \(\Lambda:I\to\operatorname{Hom}_R(A,T)\). For r∈I its defining
scalar witness comes from native ideal membership, rather than an
independently supplied annihilator or desired factorization.

Source: original scalar readouts and native annihilator membership. -/
def tensorImageAnnihilatorReadoutFamily.{uR, uM, uN, u0, u1, u2, uH} :
    Module.annihilator R C₂ →ₗ[R]
      ((((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) ⧸
        (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
          f g hfg hg i).range) →ₗ[R]
        ((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range)) where
  toFun r := tensorImageConnectingScalarReadout.{uR, uM, uN, u0, u1, u2, uH}
    f g hfg hg i r.val (Module.mem_annihilator.mp r.property)
  map_add' r s := by
    apply LinearMap.ext
    intro z
    obtain ⟨y, rfl⟩ := (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
      f g hfg hg i).range.mkQ_surjective z
    change tensorImageConnectingScalarReadout.{uR, uM, uN, u0, u1, u2, uH}
        f g hfg hg i (r + s).val (Module.mem_annihilator.mp (r + s).property)
          ((tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
            f g hfg hg i).range.mkQ y) =
      tensorImageConnectingScalarReadout.{uR, uM, uN, u0, u1, u2, uH}
        f g hfg hg i r.val (Module.mem_annihilator.mp r.property)
          ((tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
            f g hfg hg i).range.mkQ y) +
      tensorImageConnectingScalarReadout.{uR, uM, uN, u0, u1, u2, uH}
        f g hfg hg i s.val (Module.mem_annihilator.mp s.property)
          ((tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
            f g hfg hg i).range.mkQ y)
    rw [tensorImageConnectingScalarReadout_mkQ, tensorImageConnectingScalarReadout_mkQ,
      tensorImageConnectingScalarReadout_mkQ]
    exact add_smul r.val s.val y
  map_smul' a r := by
    apply LinearMap.ext
    intro z
    obtain ⟨y, rfl⟩ := (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
      f g hfg hg i).range.mkQ_surjective z
    change tensorImageConnectingScalarReadout.{uR, uM, uN, u0, u1, u2, uH}
        f g hfg hg i (a • r).val (Module.mem_annihilator.mp (a • r).property)
          ((tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
            f g hfg hg i).range.mkQ y) =
      a • tensorImageConnectingScalarReadout.{uR, uM, uN, u0, u1, u2, uH}
        f g hfg hg i r.val (Module.mem_annihilator.mp r.property)
          ((tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
            f g hfg hg i).range.mkQ y)
    rw [tensorImageConnectingScalarReadout_mkQ, tensorImageConnectingScalarReadout_mkQ]
    exact (smul_smul a r.val y).symm

/-- For the actual r∈I and original target y∈T, the family retains its
literal value \(\Lambda(r)(q_Dy)=ry\). Both original quotients and the
independent connecting height remain specified.

Source: the defining scalar family and native quotient-readout value. -/
theorem tensorImageAnnihilatorReadoutFamily_value
    (r : Module.annihilator R C₂)
    (y : (f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) :
    tensorImageAnnihilatorReadoutFamily.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i r
      ((tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
        f g hfg hg i).range.mkQ y) = r.val • y := rfl

/-- The actual family kernel is
\(\ker\Lambda=\operatorname{Ann}_R(T)\operatorname{comap}(I\hookrightarrow R)\).
Every vanishing family value is tested on original quotient representatives,
so no faithful-reader or predetermined kernel hypothesis is required.

Source: original quotient surjectivity and native target-annihilator membership. -/
theorem tensorImageAnnihilatorReadoutFamily_kernel :
    (tensorImageAnnihilatorReadoutFamily.{uR, uM, uN, u0, u1, u2, uH}
      f g hfg hg i).ker =
    ((Module.annihilator R
      ((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range)) : Submodule R R).comap
        (Module.annihilator R C₂).subtype := by
  apply Submodule.ext
  intro r
  constructor
  · intro hr
    apply Module.mem_annihilator.mpr
    intro y
    have hv := LinearMap.congr_fun hr
      ((tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
        f g hfg hg i).range.mkQ y)
    simpa only [tensorImageAnnihilatorReadoutFamily_value, LinearMap.zero_apply] using hv
  · intro hr
    change tensorImageAnnihilatorReadoutFamily.{uR, uM, uN, u0, u1, u2, uH}
      f g hfg hg i r = 0
    apply LinearMap.ext
    intro z
    obtain ⟨y, rfl⟩ := (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
      f g hfg hg i).range.mkQ_surjective z
    rw [tensorImageAnnihilatorReadoutFamily_value]
    exact Module.mem_annihilator.mp hr y

/-- The actual family is zero precisely when all native coefficient
annihilators annihilate the original target:
\(\Lambda=0\iff\operatorname{Ann}_R(C_2)\leq\operatorname{Ann}_R(T)\).
The right side is a genuine algebraic criterion, not an assumed readout kernel.

Source: original family values and native annihilator membership. -/
theorem tensorImageAnnihilatorReadoutFamily_zero_iff :
    tensorImageAnnihilatorReadoutFamily.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i = 0 ↔
      Module.annihilator R C₂ ≤ Module.annihilator R
        ((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) := by
  constructor
  · intro h r hr
    apply Module.mem_annihilator.mpr
    intro y
    have hf : tensorImageAnnihilatorReadoutFamily.{uR, uM, uN, u0, u1, u2, uH}
        f g hfg hg i ⟨r, hr⟩ = 0 := by
      simpa only [LinearMap.zero_apply] using LinearMap.congr_fun h ⟨r, hr⟩
    have hv := LinearMap.congr_fun hf
      ((tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
        f g hfg hg i).range.mkQ y)
    simpa only [tensorImageAnnihilatorReadoutFamily_value, LinearMap.zero_apply] using hv
  · intro h
    apply LinearMap.ext
    intro r
    apply LinearMap.ext
    intro z
    obtain ⟨y, rfl⟩ := (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
      f g hfg hg i).range.mkQ_surjective z
    rw [tensorImageAnnihilatorReadoutFamily_value]
    exact Module.mem_annihilator.mp (h r.property) y

end MathlibExt.TensorImageAnnihilatorReadoutLinearFamily
