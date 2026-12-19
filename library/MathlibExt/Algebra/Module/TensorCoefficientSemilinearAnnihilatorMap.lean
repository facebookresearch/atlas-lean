/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorImageSemilinearScalarReadouts
public import Mathlib.RingTheory.Ideal.Maps

/-!
# Actual semilinear transport of coefficient annihilator ideals

Fix an arbitrary ring map σ:R→S between commutative rings and an actual
σ-semilinear last coefficient map a:C→D. The two coefficient modules
have independent worlds. If a is surjective, an original coefficient
annihilator rC=0 gives σ(r)D=0, earning a native semilinear map
\(\iota_\sigma:\operatorname{Ann}_R(C)\to_\sigma\operatorname{Ann}_S(D)\).

Its value is the original ring-map value σ(r), and its kernel is the
restriction of ker(σ) to the source coefficient ideal. No ring-map
surjectivity, scalar-regularity transport or faithful-reader premise
is supplied. Native ideal and module instances are reused.

Common notation: \(I_R=\operatorname{Ann}_R(C)\), \(I_S=\operatorname{Ann}_S(D)\),
\(j_R:I_R\hookrightarrow R\), and \(\iota_\sigma(r)_{\rm val}=\sigma(r_{\rm val})\).

Source: actual semilinear coefficient annihilation, native ideal
membership and the original ring-map scalar equations.
-/

public section

noncomputable section

set_option autoImplicit false

namespace MathlibExt.TensorCoefficientSemilinearAnnihilatorMap

open MathlibExt.TensorImageSemilinearScalarReadouts

universe uR uS uC uD

variable {R : Type uR} {S : Type uS} [CommRing R] [CommRing S]
variable (σ : R →+* S)
variable {C : Type uC} {D : Type uD}
variable [AddCommGroup C] [Module R C] [AddCommGroup D] [Module S D]

/-- The actual surjective coefficient map earns the semilinear map
\(\operatorname{Ann}_R(C)\to_\sigma\operatorname{Ann}_S(D)\), retaining
each original ring-map scalar value. No comparison ideal is assumed.

\(\iota_\sigma:I_R\to_\sigma I_S,\quad r\mapsto\sigma(r)\).

Source: native ideal membership and proved semilinear coefficient annihilation. -/
def coefficientSemilinearAnnihilatorMap (a : C →ₛₗ[σ] D) (ha : Function.Surjective a) :
    Module.annihilator R C →ₛₗ[σ] Module.annihilator S D where
  toFun r := ⟨σ r.val, Module.mem_annihilator.mpr
    (semilinear_coefficient_annihilator_of_surjective σ a ha r.val
      (Module.mem_annihilator.mp r.property))⟩
  map_add' r s := by
    apply Subtype.ext
    exact σ.map_add r.val s.val
  map_smul' r x := by
    apply Subtype.ext
    exact σ.map_mul r x.val

/-- The actual coefficient-ideal map retains the original scalar
value \(\iota_\sigma(r)_{\rm val}=\sigma(r_{\rm val})\).
The target membership is earned from the specified coefficient map.

\(\iota_\sigma(r)_{\rm val}=\sigma(r_{\rm val})\).

Source: the defining original ring-map value and native ideal subtype. -/
theorem coefficientSemilinearAnnihilatorMap_value
    (a : C →ₛₗ[σ] D) (ha : Function.Surjective a) (r : Module.annihilator R C) :
    (coefficientSemilinearAnnihilatorMap σ a ha r).val = σ r.val := rfl

/-- The actual ideal-map kernel is the restriction of the original
ring kernel:
\(\ker\iota_\sigma=\ker(\sigma)\operatorname{comap}(\operatorname{Ann}_R(C)\hookrightarrow R)\).
No injectivity of σ or expected annihilator comparison is assumed.

\(\ker\iota_\sigma=(\ker\sigma)\operatorname{comap}(j_R)\).

Source: native semilinear kernel membership and literal ideal-map values. -/
theorem coefficientSemilinearAnnihilatorMap_kernel
    (a : C →ₛₗ[σ] D) (ha : Function.Surjective a) :
    (coefficientSemilinearAnnihilatorMap σ a ha).ker =
      ((RingHom.ker σ : Ideal R) : Submodule R R).comap (Module.annihilator R C).subtype := by
  apply Submodule.ext
  intro r
  constructor
  · intro hr
    exact congrArg Subtype.val hr
  · intro hr
    apply Subtype.ext
    exact hr

/-- Any specified nonzero source ideal element killed by σ is an
actual noninjectivity witness for the coefficient-ideal map. The
witness stays in the original native annihilator ideal.

\(r\ne0,\ r\in I_R,\ \sigma(r)=0\Longrightarrow\iota_\sigma\text{ is noninjective}\).

Source: literal ideal-map values and native zero values. -/
theorem coefficientSemilinearAnnihilatorMap_not_injective_of_scalar
    (a : C →ₛₗ[σ] D) (ha : Function.Surjective a)
    (r : Module.annihilator R C) (hr : r ≠ 0) (hσ : σ r.val = 0) :
    ¬ Function.Injective (coefficientSemilinearAnnihilatorMap σ a ha) := by
  intro h
  have he : coefficientSemilinearAnnihilatorMap σ a ha r = 0 := by
    apply Subtype.ext
    exact hσ
  have hz : coefficientSemilinearAnnihilatorMap σ a ha r =
      coefficientSemilinearAnnihilatorMap σ a ha 0 := by
    simpa only [map_zero] using he
  exact hr (h hz)

end MathlibExt.TensorCoefficientSemilinearAnnihilatorMap
