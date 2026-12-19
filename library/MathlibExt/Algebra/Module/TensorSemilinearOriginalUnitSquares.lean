/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorCoefficientSemilinearAnnihilatorMap
public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Actual semilinear unit squares for original ring and annihilator sources

Fix σ:R→S between arbitrary commutative rings. An actual σ-semilinear
map B:R→S preserving1 must retain the original scalar values B(r)=σ(r).
No new ring-map-to-semilinear factory is required.

For any raw σ-semilinear module map φ:X→Y, the native tensor units
satisfy \(\operatorname{lid}_S(B\otimes\phi)=\phi\operatorname{lid}_R\).
For an actual surjective coefficient map, B also preserves the original
annihilator-ideal inclusion square. All ring and module worlds remain
independent, with no flatness or expected diagram supplied.

Common notation: \(B:R\to_\sigma S\) preserves one and \(\phi:X\to_\sigma Y\) is the raw map.
For \(a:C\to_\sigma D\), let \(I_R=\operatorname{Ann}_R(C)\), \(I_S=\operatorname{Ann}_S(D)\).
The maps \(j_R:I_R\hookrightarrow R\) and \(j_S:I_S\hookrightarrow S\) are native inclusions.

Source: actual unit-preserving semilinearity, native tensor map/unit
values and the earned coefficient annihilator map.
-/

public section

noncomputable section

set_option autoImplicit false

namespace MathlibExt.TensorSemilinearOriginalUnitSquares

open MathlibExt.TensorCoefficientSemilinearAnnihilatorMap

universe uR uS uX uY uC uD

variable {R : Type uR} {S : Type uS} [CommRing R] [CommRing S]
variable (σ : R →+* S)
variable {X : Type uX} {Y : Type uY}
variable [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module S Y]
variable {C : Type uC} {D : Type uD}
variable [AddCommGroup C] [Module R C] [AddCommGroup D] [Module S D]

/-- An actual σ-semilinear ring-module map preserving1 has the literal
scalar value B(r)=σ(r). The condition is original unit data, rather than
an assumed expected map or comparison isomorphism.

\(B(1)=1\Longrightarrow B(r)=\sigma(r)\).

Source: native semilinear scalar law evaluated at the original unit. -/
theorem semilinearOriginalUnitMap_value
    (B : R →ₛₗ[σ] S) (hB : B 1 = 1) (r : R) : B r = σ r := by
  calc
    B r = B (r • (1 : R)) := by rw [smul_eq_mul, mul_one]
    _ = σ r • B 1 := B.map_smulₛₗ r 1
    _ = σ r := by rw [hB, smul_eq_mul, mul_one]

/-- The actual raw module map and unit-preserving B earn the native
tensor-unit square. Both tensor rings and the original module worlds
remain fixed; no faithful-reader or desired tensor square is assumed.

\(\operatorname{lid}_S(B\otimes\phi)=\phi\operatorname{lid}_R\).

Source: actual semilinear scalar values and native pure tensor units. -/
theorem semilinearOriginalTensorUnit_square
    (B : R →ₛₗ[σ] S) (hB : B 1 = 1) (φ : X →ₛₗ[σ] Y) :
    (TensorProduct.lid S Y).toLinearMap.comp (TensorProduct.map B φ) =
      φ.comp (TensorProduct.lid R X).toLinearMap := by
  apply TensorProduct.ext'
  intro r x
  have hv := semilinearOriginalUnitMap_value σ B hB r
  have hs := φ.map_smulₛₗ r x
  simpa only [LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.lid_tmul, hv]
    using hs.symm

/-- The actual unit-preserving semilinear map B preserves the original
annihilator inclusions under a surjective coefficient map:
\(B\circ j_R=j_S\circ\iota_\sigma\).
Ideal transport membership is earned from that coefficient map.

\(Bj_R=j_S\iota_\sigma\).

Source: literal scalar values and the actual semilinear coefficient-ideal map. -/
theorem semilinearOriginalAnnihilatorInclusion_square
    (B : R →ₛₗ[σ] S) (hB : B 1 = 1)
    (a : C →ₛₗ[σ] D) (ha : Function.Surjective a) :
    B.comp (Module.annihilator R C).subtype =
      (Module.annihilator S D).subtype.comp (coefficientSemilinearAnnihilatorMap σ a ha) := by
  apply LinearMap.ext
  intro r
  change B r.val = (coefficientSemilinearAnnihilatorMap σ a ha r).val
  rw [semilinearOriginalUnitMap_value, coefficientSemilinearAnnihilatorMap_value]

end MathlibExt.TensorSemilinearOriginalUnitSquares
