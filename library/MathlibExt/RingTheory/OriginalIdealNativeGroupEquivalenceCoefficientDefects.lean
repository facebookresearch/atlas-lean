/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OriginalIdealNativeGroupEquivalenceDetection
public import MathlibExt.RingTheory.OriginalIdealNativeGroupCoefficientSquare
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.EpiMono

/-!
# Original group equivalences preserve actual ideal-coefficient defects

The original coefficient map and the original group-equivalence restriction
form an earned native cohomology square. The native isomorphisms on its two
sides induce the existing native kernel and cokernel isomorphisms. These compare
actual coefficient defects in every degree, with no exactness or flatness premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uH uG uR uS

namespace MathlibExt.UnitGroupLiftReconstruction.NativeBridge

open CategoryTheory CategoryTheory.Limits
open MathlibExt.SquareZeroBoundary MathlibExt.UnitGroupLiftReconstruction

variable {H : Type uH} [Group H] {G : Type uG} [Group G]
variable {R : Type uR} [Ring R] {S : Type uS} [Ring S]

/-- **Original group equivalences commute with the actual native coefficient map.**
Fix groups (H,G), rings (R,S), two-sided ideals (I,J), an original
coefficient map \(f:R\to S\) with \(f(I)\subseteq J\), a representation
\(v:G\to R^\times\), and an actual equivalence \(e:H\simeq^*G\). Use the common
height \(X=R\times S\times G\times H\). Let \(C_f^G,C_f^H\) be the actual native
coefficient maps in degree (n), and \(E_I,E_J\) the native group-equivalence
isomorphisms on the original ideal representations. Then
\[C_f^G E_J=E_I C_f^H.\]
The square comes from the actual original group and ideal maps.

Source: derived here.
-/
theorem originalIdealNativeGroupEquivalenceCoefficient_square
    (I : Ideal R) [I.IsTwoSided] (J : Ideal S) [J.IsTwoSided]
    (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ) (e : H ≃* G) (n : ℕ) :
    idealCoefficientNativeCohomologyMapAtHeight (R × S × G × H) I J f h v n ≫
        (originalIdealNativeGroupCohomologyIso (R × S × G × H) J
          (mappedUnitGroupBase f v) e n).hom =
      (originalIdealNativeGroupCohomologyIso (R × S × G × H) I v e n).hom ≫
        idealCoefficientNativeCohomologyMapAtHeight (R × S × G × H) I J f h
          (v.comp e.toMonoidHom) n := by
  simpa only [originalIdealNativeGroupCohomologyIso_hom] using
    originalIdealNativeGroupCoefficient_cohomology_square I J f h v e.toMonoidHom n

/-- **The original coefficient kernels transport through native group equivalence.**
Fix (H,G,R,S,I,J,f,h,v,e,n) above, with actual coefficient maps \(C_f^G,C_f^H\)
on the common-height native integer ideal representations. Their categorical
kernels satisfy
\[\ker(C_f^G)\simeq\ker(C_f^H).\]
The forward map is the native kernel map induced by the actual group restrictions
\(E_I,E_J\) and their earned coefficient square.

Source: derived here.
-/
def originalIdealNativeGroupEquivalenceCoefficientKernelIso
    (I : Ideal R) [I.IsTwoSided] (J : Ideal S) [J.IsTwoSided]
    (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ) (e : H ≃* G) (n : ℕ) :
    kernel (idealCoefficientNativeCohomologyMapAtHeight (R × S × G × H) I J f h v n) ≅
      kernel (idealCoefficientNativeCohomologyMapAtHeight (R × S × G × H) I J f h
        (v.comp e.toMonoidHom) n) :=
  kernel.mapIso _ _ (originalIdealNativeGroupCohomologyIso (R × S × G × H) I v e n)
    (originalIdealNativeGroupCohomologyIso (R × S × G × H) J (mappedUnitGroupBase f v) e n)
    (originalIdealNativeGroupEquivalenceCoefficient_square I J f h v e n)

/-- **The original coefficient cokernels transport through native group equivalence.**
With (H,G,R,S,I,J,f,h,v,e,n) and \(C_f^G,C_f^H\) as above,
\[\operatorname{coker}(C_f^G)\simeq\operatorname{coker}(C_f^H).\]
This uses the existing native cokernel map of the actual group-restriction square.
No coefficient surjectivity, tensor exactness or desired quotient is assumed.

Source: derived here.
-/
def originalIdealNativeGroupEquivalenceCoefficientCokernelIso
    (I : Ideal R) [I.IsTwoSided] (J : Ideal S) [J.IsTwoSided]
    (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ) (e : H ≃* G) (n : ℕ) :
    cokernel (idealCoefficientNativeCohomologyMapAtHeight (R × S × G × H) I J f h v n) ≅
      cokernel (idealCoefficientNativeCohomologyMapAtHeight (R × S × G × H) I J f h
        (v.comp e.toMonoidHom) n) :=
  cokernel.mapIso _ _ (originalIdealNativeGroupCohomologyIso (R × S × G × H) I v e n)
    (originalIdealNativeGroupCohomologyIso (R × S × G × H) J (mappedUnitGroupBase f v) e n)
    (originalIdealNativeGroupEquivalenceCoefficient_square I J f h v e n)

/-- **Zero original coefficient kernels are detected after group equivalence.**
For the actual coefficient maps and original data fixed above,
\[\ker(C_f^G)\text{ is zero}\ \Longleftrightarrow
  \ker(C_f^H)\text{ is zero}.\]
The equivalence retains the original native kernel objects and both original maps.

Source: derived here.
-/
theorem originalIdealNativeGroupEquivalenceCoefficientKernel_isZero_iff
    (I : Ideal R) [I.IsTwoSided] (J : Ideal S) [J.IsTwoSided]
    (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ) (e : H ≃* G) (n : ℕ) :
    IsZero (kernel
      (idealCoefficientNativeCohomologyMapAtHeight (R × S × G × H) I J f h v n)) ↔
      IsZero (kernel (idealCoefficientNativeCohomologyMapAtHeight (R × S × G × H)
        I J f h (v.comp e.toMonoidHom) n)) :=
  (originalIdealNativeGroupEquivalenceCoefficientKernelIso I J f h v e n).isZero_iff

/-- **Zero original coefficient cokernels are detected after group equivalence.**
For (H,G,R,S,I,J,f,h,v,e,n) above, with the same actual native coefficient maps,
\[\operatorname{coker}(C_f^G)\text{ is zero}\ \Longleftrightarrow
  \operatorname{coker}(C_f^H)\text{ is zero}.\]
The statement uses the original cokernel objects of those maps in every degree.

Source: derived here.
-/
theorem originalIdealNativeGroupEquivalenceCoefficientCokernel_isZero_iff
    (I : Ideal R) [I.IsTwoSided] (J : Ideal S) [J.IsTwoSided]
    (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ) (e : H ≃* G) (n : ℕ) :
    IsZero (cokernel
      (idealCoefficientNativeCohomologyMapAtHeight (R × S × G × H) I J f h v n)) ↔
      IsZero (cokernel (idealCoefficientNativeCohomologyMapAtHeight (R × S × G × H)
        I J f h (v.comp e.toMonoidHom) n)) :=
  (originalIdealNativeGroupEquivalenceCoefficientCokernelIso I J f h v e n).isZero_iff

/-- **Original group equivalence detects coefficient monicity in every degree.**
Fix (H,G,R,S,I,J,f,h,v,e,n) above, with native ideal-coefficient maps
\(C_f^G,C_f^H\) and the actual group-restriction isomorphisms \(E_I,E_J\).
The original coefficient square gives
\[C_f^G\text{ is monic}\ \Longleftrightarrow\ C_f^H\text{ is monic}.\]
This detects the actual coefficient morphisms; no source-object monicity,
flatness or derived-functor exactness is assumed.

Source: derived here.
-/
theorem originalIdealNativeGroupEquivalenceCoefficient_mono_iff
    (I : Ideal R) [I.IsTwoSided] (J : Ideal S) [J.IsTwoSided]
    (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ) (e : H ≃* G) (n : ℕ) :
    Mono (idealCoefficientNativeCohomologyMapAtHeight (R × S × G × H) I J f h v n) ↔
      Mono (idealCoefficientNativeCohomologyMapAtHeight (R × S × G × H) I J f h
        (v.comp e.toMonoidHom) n) := by
  let a := idealCoefficientNativeCohomologyMapAtHeight (R × S × G × H) I J f h v n
  let b := idealCoefficientNativeCohomologyMapAtHeight (R × S × G × H) I J f h
    (v.comp e.toMonoidHom) n
  let p := originalIdealNativeGroupCohomologyIso (R × S × G × H) I v e n
  let q := originalIdealNativeGroupCohomologyIso (R × S × G × H) J
    (mappedUnitGroupBase f v) e n
  have hw : a ≫ q.hom = p.hom ≫ b :=
    originalIdealNativeGroupEquivalenceCoefficient_square I J f h v e n
  change Mono a ↔ Mono b
  calc
    Mono a ↔ Mono (a ≫ q.hom) := (mono_comp_iff_of_mono a q.hom).symm
    _ ↔ Mono (p.hom ≫ b) := by rw [hw]
    _ ↔ Mono b := mono_comp_iff_of_isIso p.hom b

/-- **Original group equivalence detects coefficient epicity in every degree.**
For the same original groups, coefficient rings, ideals, (f,h,v,e,n), the
actual maps \(C_f^G,C_f^H\) satisfy
\[C_f^G\text{ is epic}\ \Longleftrightarrow\ C_f^H\text{ is epic}.\]
The two earned native group isomorphisms compare the actual cohomology maps.
No surjectivity or exactness conclusion for the original ring map is assumed.

Source: derived here.
-/
theorem originalIdealNativeGroupEquivalenceCoefficient_epi_iff
    (I : Ideal R) [I.IsTwoSided] (J : Ideal S) [J.IsTwoSided]
    (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ) (e : H ≃* G) (n : ℕ) :
    Epi (idealCoefficientNativeCohomologyMapAtHeight (R × S × G × H) I J f h v n) ↔
      Epi (idealCoefficientNativeCohomologyMapAtHeight (R × S × G × H) I J f h
        (v.comp e.toMonoidHom) n) := by
  let a := idealCoefficientNativeCohomologyMapAtHeight (R × S × G × H) I J f h v n
  let b := idealCoefficientNativeCohomologyMapAtHeight (R × S × G × H) I J f h
    (v.comp e.toMonoidHom) n
  let p := originalIdealNativeGroupCohomologyIso (R × S × G × H) I v e n
  let q := originalIdealNativeGroupCohomologyIso (R × S × G × H) J
    (mappedUnitGroupBase f v) e n
  have hw : a ≫ q.hom = p.hom ≫ b :=
    originalIdealNativeGroupEquivalenceCoefficient_square I J f h v e n
  change Epi a ↔ Epi b
  calc
    Epi a ↔ Epi (a ≫ q.hom) := (epi_comp_iff_of_isIso a q.hom).symm
    _ ↔ Epi (p.hom ≫ b) := by rw [hw]
    _ ↔ Epi b := epi_comp_iff_of_epi p.hom b

end MathlibExt.UnitGroupLiftReconstruction.NativeBridge
