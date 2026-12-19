/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OriginalIdealNativeGroupRestriction

/-!
# Actual original group restriction and ideal coefficients commute in native cohomology

Use one explicit common height for both original groups and coefficient rings.
The original ideal map commutes with group restriction through the identity
coefficient representation morphisms. Existing native group-cohomology
composition then gives the mixed square in every degree.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uH uG uR uS

namespace MathlibExt.UnitGroupLiftReconstruction.NativeBridge

open CategoryTheory
open MathlibExt.SquareZeroBoundary MathlibExt.UnitGroupLiftReconstruction

variable {H : Type uH} [Group H] {G : Type uG} [Group G]
variable {R : Type uR} [Ring R] {S : Type uS} [Ring S]

/-- **Actual original coefficient transport commutes with native group restriction.**
Fix groups \(H,G\), arbitrary rings \(R,S\), two-sided ideals \(I,J\),
an original group map \(k:H\to G\), an original \(f:R\to S\) with \(f(I)\subseteq J\),
and \(v:G\to R^\times\). Use \(R\times S\times G\times H\) as common height.
The two actual restricted representation morphisms satisfy
\[\mathrm{Res}(k)(\Phi_f)\,\Psi_S=\Psi_R\,\Phi_f^{\,H},\]
where \(\Psi_R,\Psi_S\) retain the original ideal coefficient by identity.
Both original paths have actual down value \(b\mapsto f_I(b)\).

Source: derived here.
-/
theorem originalIdealNativeGroupCoefficient_rep_square
    (I : Ideal R) [I.IsTwoSided] (J : Ideal S) [J.IsTwoSided]
    (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ) (k : H →* G) :
    (Rep.resFunctor (originalGroupMapAtIdealHeight (R × S × G × H) S k)).map
        (idealCoefficientNativeRepHomAtHeight (R × S × G × H) I J f h v) ≫
        originalIdealNativeRestrictionRepHom (R × S × G × H) J (mappedUnitGroupBase f v) k =
      originalIdealNativeRestrictionRepHom (R × S × G × H) I v k ≫
        idealCoefficientNativeRepHomAtHeight (R × S × G × H) I J f h (v.comp k) := by
  apply Rep.Hom.ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro b
  apply ULift.ext
  rfl

/-- **The original coefficient and group paths give the same actual native cohomology map.**
Fix \(H,G,R,S,I,J,f,v,k\) above. For each original degree \(n\),
\[H^n(\Phi_f)\,\mathrm{Res}(k)
 =\mathrm{Res}(k)\,H^n(\Phi_f^{\,H}).\]
The representations use one common height, and the existing native map composition
theorem compares the actual original group and ideal-coefficient data.
No naturality, exactness or desired cohomology outcome is assumed.

Source: derived here.
-/
theorem originalIdealNativeGroupCoefficient_cohomology_square
    (I : Ideal R) [I.IsTwoSided] (J : Ideal S) [J.IsTwoSided]
    (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ) (k : H →* G) (n : ℕ) :
    idealCoefficientNativeCohomologyMapAtHeight (R × S × G × H) I J f h v n ≫
        originalIdealNativeCohomologyRestriction (R × S × G × H) J
          (mappedUnitGroupBase f v) k n =
      originalIdealNativeCohomologyRestriction (R × S × G × H) I v k n ≫
        idealCoefficientNativeCohomologyMapAtHeight (R × S × G × H) I J f h (v.comp k) n := by
  unfold idealCoefficientNativeCohomologyMapAtHeight originalIdealNativeCohomologyRestriction
  change groupCohomology.map (MonoidHom.id _)
      (idealCoefficientNativeRepHomAtHeight (R × S × G × H) I J f h v) n ≫
      groupCohomology.map (originalGroupMapAtIdealHeight (R × S × G × H) S k)
        (originalIdealNativeRestrictionRepHom (R × S × G × H) J
          (mappedUnitGroupBase f v) k) n =
    groupCohomology.map (originalGroupMapAtIdealHeight (R × S × G × H) R k)
      (originalIdealNativeRestrictionRepHom (R × S × G × H) I v k) n ≫
      groupCohomology.map (MonoidHom.id _)
        (idealCoefficientNativeRepHomAtHeight (R × S × G × H) I J f h (v.comp k)) n
  rw [← groupCohomology.map_comp, ← groupCohomology.map_comp]
  apply groupCohomology.map_congr (by rfl)
  apply LinearMap.ext
  intro b
  apply ULift.ext
  rfl

/-- **The actual original mixed square retains the native H1 coefficient map.**
Fix \(H,G,R,S,I,J,f,v,k\) above. In degree one,
\[H^1(\Phi_f)\,\mathrm{Res}(k)
 =\mathrm{Res}(k)\,H^1(\Phi_f^{\,H}).\]
The original ideals, group map, native cocycles and actual H1 projections are unchanged.

Source: derived here.
-/
theorem originalIdealNativeGroupCoefficient_H1_square
    (I : Ideal R) [I.IsTwoSided] (J : Ideal S) [J.IsTwoSided]
    (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ) (k : H →* G) :
    idealCoefficientNativeH1MapAtHeight (R × S × G × H) I J f h v ≫
        originalIdealNativeCohomologyRestriction (R × S × G × H) J
          (mappedUnitGroupBase f v) k 1 =
      originalIdealNativeCohomologyRestriction (R × S × G × H) I v k 1 ≫
        idealCoefficientNativeH1MapAtHeight (R × S × G × H) I J f h (v.comp k) := by
  simpa only [idealCoefficientNativeCohomologyMapAtHeight_one] using
    originalIdealNativeGroupCoefficient_cohomology_square I J f h v k 1

end MathlibExt.UnitGroupLiftReconstruction.NativeBridge
